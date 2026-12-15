/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AJ09AutomataPolyBridgeCore
import PNP.AJ09HadamardNC2AndSearchCore
import PNP.CS63DyckAndCFGCore
import PNP.Nisan91ExpDetPermLowerBoundTheorem

/-!
# Acyclic CNF Grammars and Monotone Arithmetic Circuits (AJ09 Proposition 2)

This module formalizes Definition 5 and Proposition 2 of V. Arvind and Pushkar S. Joglekar,
*Arithmetic Circuit Size, Identity Testing, and Finite Automata* (*FCT* 2009 / *ECCC* `TR09-026`,
2009), establishing the polynomial-size equivalence between acyclic CNF context-free grammars
and monotone noncommutative arithmetic circuits over `ℚ`:

- Defines `IsAcyclicCNF` on `CS63DyckAndCFGCore.CNFGrammar` and constructs topological ranks
  via transitive-reachability cardinality (`cnfRank`).
- Compiles any monotone `NCCircuit ℚ n` into an acyclic `CNFGrammar` of size `O(C.size)` whose
  language equals the support of `C.evalOut` (`prop2_monotone_circuit_to_acyclic_cfg`).
- Compiles any acyclic `CNFGrammar` back into a monotone `NCCircuit ℚ n` of size `O(size(G))`
  whose coefficients count CNF derivation trees (`prop2_acyclic_cnf_to_monotone_circuit`).
- Exposes reusable `RawGate` builder primitives (`initBaseRawCirc`, `addGateList`, `rawToNCCircuit`).
-/

set_option autoImplicit false

namespace PNP.AJ09MonotoneProp2Core

open scoped BigOperators
open Matrix
open PNP.RS59FiniteAutomataCore
open PNP.CS63DyckAndCFGCore
open PNP.Nisan91NonCommABPCore
open PNP.NonCommutativeFormulaAndABP
open PNP.HWYNCStructureAndTensorDecompCore
open PNP.RazShpilkaDeterministicNCPIT
open PNP.Nisan91ExactRankCharCore
open PNP.Nisan91ExpDetPermLowerBoundTheorem
open PNP.AJ09AutomataPolyBridgeCore
open PNP.AJ09HadamardNC2AndSearchCore

/-! ## Section 1: Monotone Circuits, Acyclic CNF Grammars, and Proposition 2 -/

section MonotoneAndProp2

/-- Scalar evaluation of a single gate `k < C.size` of an `NCCircuit` at `x : Fin n → F`. -/
def circEvalPointGateAux {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) (x : Fin n → F) : (k : Nat) → (hk : k < C.size) → F
  | k, hk =>
      match C.gate ⟨k, hk⟩ with
      | .const c => c
      | .var i => x i
      | .add a b =>
          circEvalPointGateAux C x a.val (Nat.lt_trans a.isLt hk) +
            circEvalPointGateAux C x b.val (Nat.lt_trans b.isLt hk)
      | .mul a b =>
          circEvalPointGateAux C x a.val (Nat.lt_trans a.isLt hk) *
            circEvalPointGateAux C x b.val (Nat.lt_trans b.isLt hk)

/-- Scalar evaluation of `C.out` at `x : Fin n → F`. -/
def circEvalPoint {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) (x : Fin n → F) : F :=
  circEvalPointGateAux C x C.out.val C.out.isLt

/-- Evaluating `C.evalGate ⟨k, hk⟩` under `evalNCPolyAlg x` matches `circEvalPointGateAux C x k hk`. -/
theorem evalNCPolyAlg_evalGate {F : Type*} [CommSemiring F] {n : Nat}
    (C : NCCircuit F n) (x : Fin n → F) :
    ∀ (k : Nat) (hk : k < C.size),
      evalNCPolyAlg x (C.evalGate ⟨k, hk⟩) = circEvalPointGateAux C x k hk := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      rw [circEvalPointGateAux]
      cases hCg : C.gate ⟨k, hk⟩ with
      | const c =>
          rw [C.evalGate_const ⟨k, hk⟩ c hCg, ncConst, ncMonomial]
          simp [evalNCPolyAlg, MonoidAlgebra.lift_single, smul_eq_mul]
      | var i =>
          rw [C.evalGate_var ⟨k, hk⟩ i hCg, ncVar, ncMonomial]
          rw [evalNCPolyAlg, MonoidAlgebra.lift_single, smul_eq_mul, one_mul]
          change FreeMonoid.lift x (FreeMonoid.of i) = x i
          exact FreeMonoid.lift_eval_of x i
      | add a b =>
          rw [C.evalGate_add ⟨k, hk⟩ a b hCg, map_add]
          exact congrArg₂ (· + ·)
            (ih a.val a.isLt (Nat.lt_trans a.isLt hk))
            (ih b.val b.isLt (Nat.lt_trans b.isLt hk))
      | mul a b =>
          rw [C.evalGate_mul ⟨k, hk⟩ a b hCg, map_mul]
          exact congrArg₂ (· * ·)
            (ih a.val a.isLt (Nat.lt_trans a.isLt hk))
            (ih b.val b.isLt (Nat.lt_trans b.isLt hk))

/-- Evaluating `C.evalOut` under `evalNCPolyAlg x` equals `circEvalPoint C x`. -/
theorem evalNCPolyAlg_evalOut {F : Type*} [CommSemiring F] {n : Nat}
    (C : NCCircuit F n) (x : Fin n → F) :
    evalNCPolyAlg x C.evalOut = circEvalPoint C x :=
  evalNCPolyAlg_evalGate C x C.out.val C.out.isLt

/-- Every coefficient of every gate of a monotone circuit over a strict ordered semiring is
nonnegative. -/
theorem monotone_ncCoeff_gate_nonneg {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : Nat} (C : NCCircuit F n) (hmono : IsMonotoneCircuit C) :
    ∀ (k : Nat) (hk : k < C.size) (w : List (Fin n)),
      0 ≤ ncCoeff w (C.evalGate ⟨k, hk⟩) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk w
      have hgate := hmono ⟨k, hk⟩
      cases hCg : C.gate ⟨k, hk⟩ with
      | const c =>
          simp only [hCg] at hgate
          rw [C.evalGate_const ⟨k, hk⟩ c hCg, ncCoeff_ncConst]
          split_ifs
          · exact hgate
          · exact le_refl 0
      | var i =>
          rw [C.evalGate_var ⟨k, hk⟩ i hCg, ncCoeff_ncVar]
          split_ifs
          · exact zero_le_one
          · exact le_refl 0
      | add a b =>
          rw [C.evalGate_add ⟨k, hk⟩ a b hCg, ncCoeff_add]
          exact add_nonneg
            (ih a.val a.isLt (Nat.lt_trans a.isLt hk) w)
            (ih b.val b.isLt (Nat.lt_trans b.isLt hk) w)
      | mul a b =>
          rw [C.evalGate_mul ⟨k, hk⟩ a b hCg, ncCoeff_mul]
          apply Finset.sum_nonneg
          intro j _
          exact mul_nonneg
            (ih a.val a.isLt (Nat.lt_trans a.isLt hk) (w.take j.val))
            (ih b.val b.isLt (Nat.lt_trans b.isLt hk) (w.drop j.val))

/-- Every coefficient of `C.evalOut` for a monotone circuit is nonnegative. -/
theorem monotone_ncCoeff_nonneg {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : Nat} (C : NCCircuit F n) (hmono : IsMonotoneCircuit C) (w : List (Fin n)) :
    0 ≤ ncCoeff w C.evalOut :=
  monotone_ncCoeff_gate_nonneg C hmono C.out.val C.out.isLt w

/-- Evaluating a nonnegative-coefficient `NCPoly` at the all-ones vector yields `0` iff `f = 0`. -/
theorem nonneg_evalNCPolyAlg_ones_eq_zero_iff {F : Type*}
    [CommRing F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}
    {f : Nisan91NonCommABPCore.NCPoly F n} (hnn : ∀ w : List (Fin n), 0 ≤ ncCoeff w f) :
    evalNCPolyAlg (fun _ : Fin n => (1 : F)) f = 0 ↔ f = 0 := by
  have hlift : ∀ m : FreeMonoid (Fin n), FreeMonoid.lift (fun _ : Fin n => (1 : F)) m = 1 := by
    intro m
    induction m using FreeMonoid.recOn with
    | one => simp
    | of_mul i xs ih => rw [map_mul, FreeMonoid.lift_eval_of, ih, one_mul]
  have hf_sum : f = ∑ m ∈ f.coeff.support, MonoidAlgebra.single m (f.coeff m) := by
    simpa [Finsupp.sum] using (MonoidAlgebra.sum_coeff_single f).symm
  have heval : evalNCPolyAlg (fun _ : Fin n => (1 : F)) f = ∑ m ∈ f.coeff.support, f.coeff m := by
    conv_lhs => rw [hf_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [evalNCPolyAlg, MonoidAlgebra.lift_single, hlift m, smul_eq_mul, mul_one]
  rw [heval]
  constructor
  · intro hsum
    have hterm : ∀ m ∈ f.coeff.support, f.coeff m = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun m _ => hnn m.toList).mp hsum
    apply ncCoeff_ext
    intro w
    rw [ncCoeff_zero]
    let m := FreeMonoid.ofList w
    change f.coeff m = 0
    by_cases hm : m ∈ f.coeff.support
    · exact hterm m hm
    · exact Finsupp.notMem_support_iff.mp hm
  · intro h0
    subst h0
    simp

/-- For a monotone circuit over `ℚ` (or any strict ordered commutative ring), all-ones scalar
evaluation is `0` iff the formal polynomial `C.evalOut` is `0`. -/
theorem monotone_evalPoint_ones_eq_zero_iff {F : Type*}
    [CommRing F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}
    (C : NCCircuit F n) (hmono : IsMonotoneCircuit C) :
    circEvalPoint C (fun _ : Fin n => (1 : F)) = 0 ↔ C.evalOut = 0 := by
  rw [← evalNCPolyAlg_evalOut C (fun _ => 1)]
  exact nonneg_evalNCPolyAlg_ones_eq_zero_iff (monotone_ncCoeff_nonneg C hmono)

/-! ### Acyclic CNF Grammars and Topological Rank -/

/-- Direct binary nonterminal dependency edge `A → B` in a `CNFGrammar`. -/
def CNFDepEdge {T N : Type} (G : CNFGrammar T N) (A B : N) : Prop :=
  ∃ C : N, (A, B, C) ∈ G.binRules ∨ (A, C, B) ∈ G.binRules

/-- Decidability of `CNFDepEdge G` over finite decidable nonterminals. -/
instance instDecidableCNFDepEdge {T N : Type} [DecidableEq N] (G : CNFGrammar T N) :
    DecidableRel (CNFDepEdge G) := fun A B =>
  decidable_of_iff (∃ r ∈ G.binRules, r.1 = A ∧ (r.2.1 = B ∨ r.2.2 = B)) (by
    constructor
    · rintro ⟨⟨A', B', C'⟩, hr, rfl, hBC | hBC⟩
      · subst hBC; exact ⟨C', Or.inl hr⟩
      · subst hBC; exact ⟨B', Or.inr hr⟩
    · rintro ⟨C', hr | hr⟩
      · exact ⟨(A, B, C'), hr, rfl, Or.inl rfl⟩
      · exact ⟨(A, C', B), hr, rfl, Or.inr rfl⟩)

/-- **Definition 5 (Acyclic CNF CFG):** A `CNFGrammar` is acyclic iff no nonterminal `A` can
reach itself in one or more binary production steps (`¬ TransGen (CNFDepEdge G) A A`). -/
def IsAcyclicCNF {T N : Type} (G : CNFGrammar T N) : Prop :=
  ∀ A : N, ¬ Relation.TransGen (CNFDepEdge G) A A

-- Decidable `CNFDepEdge` transitive reachability check via classical finite filter.
private noncomputable def reachableNTs {T N : Type} [Fintype N] [DecidableEq N]
    (G : CNFGrammar T N) (A : N) : Finset N :=
  @Finset.filter N (fun B => Relation.TransGen (CNFDepEdge G) A B)
    (fun _ => Classical.propDecidable _) Finset.univ

/-- Topological depth rank `cnfRank G A = #{B | A →⁺ B} < Fintype.card N`. -/
noncomputable def cnfRank {T N : Type} [Fintype N] [DecidableEq N]
    (G : CNFGrammar T N) (A : N) : Nat :=
  (reachableNTs G A).card

/-- For any acyclic `CNFGrammar`, every binary rule `(A, B, C)` strictly decreases `cnfRank`. -/
theorem cnfRank_lt_of_binRule {T N : Type} [Fintype N] [DecidableEq N]
    {G : CNFGrammar T N} (hacyc : IsAcyclicCNF G) {A B C : N}
    (hr : (A, B, C) ∈ G.binRules) :
    cnfRank G B < cnfRank G A ∧ cnfRank G C < cnfRank G A := by
  have hstep : ∀ {X Y : N}, CNFDepEdge G X Y → cnfRank G Y < cnfRank G X := by
    intro X Y hXY
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨Y, ?_, ?_⟩
      · simp only [reachableNTs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Relation.TransGen.single hXY
      · simp only [reachableNTs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hacyc Y
    · intro Z hZ
      simp only [reachableNTs, Finset.mem_filter, Finset.mem_univ, true_and] at hZ ⊢
      exact Relation.TransGen.head hXY hZ
  exact ⟨hstep ⟨C, Or.inl hr⟩, hstep ⟨B, Or.inr hr⟩⟩

/-- Total rank upper bound `cnfRank G A ≤ Fintype.card N`. -/
theorem cnfRank_lt_card {T N : Type} [Fintype N] [DecidableEq N]
    (G : CNFGrammar T N) (A : N) : cnfRank G A ≤ Fintype.card N :=
  Finset.card_le_univ _

/-! ### Raw Monotone Circuit Builder (`RawGate` List) -/

-- Raw unindexed gate specification for incremental bottom-up circuit construction.
/-- Unchecked straight-line arithmetic gate list entry before `Fin` bounds wrapping. -/
inductive RawGate (F : Type*) (n : Nat) where
  | const (c : F)
  | var (i : Fin n)
  | add (a b : Nat)
  | mul (a b : Nat)

-- Raw gate well-formedness at index `k`: child wires strictly precede `k`.
/-- Acyclicity well-formedness invariant for a `RawGate` at index `k`. -/
def RawGate.wf {F : Type*} {n : Nat} (k : Nat) : RawGate F n → Prop
  | .const _ => True
  | .var _ => True
  | .add a b => a < k ∧ b < k
  | .mul a b => a < k ∧ b < k

-- Monotonicity predicate on a raw gate (`const c` has `0 ≤ c`).
/-- Monotonicity invariant requiring nonnegative constants in a `RawGate`. -/
def RawGate.mono {F : Type*} [Preorder F] [Zero F] {n : Nat} : RawGate F n → Prop
  | .const c => 0 ≤ c
  | _ => True

-- Well-formedness invariant on a reverse-stored raw gate list `R` (`R.reverse[k]` is gate `k`).
/-- Well-formedness invariant for a reverse-order `RawGate` list. -/
def RawCircWF {F : Type*} {n : Nat} (R : List (RawGate F n)) : Prop :=
  ∀ (k : Nat), k < R.length → ∀ g, R.reverse[k]? = some g → g.wf k

-- Monotonicity invariant on a reverse-stored raw gate list `R`.
/-- Monotonicity invariant requiring all entries of a `RawGate` list to satisfy `RawGate.mono`. -/
def RawCircMono {F : Type*} [Preorder F] [Zero F] {n : Nat} (R : List (RawGate F n)) : Prop :=
  ∀ g ∈ R, g.mono

/-- Empty `RawGate` list is vacuously well-formed. -/
theorem rawCircWF_nil {F : Type*} {n : Nat} : RawCircWF ([] : List (RawGate F n)) := by
  intro k hk; simp at hk

/-- Prepending a well-formed gate preserves `RawCircWF`. -/
theorem rawCircWF_cons {F : Type*} {n : Nat} {R : List (RawGate F n)}
    (hR : RawCircWF R) {g : RawGate F n} (hg : g.wf R.length) :
    RawCircWF (g :: R) := by
  intro k hk g' hg'
  simp only [List.length_cons] at hk
  rw [List.reverse_cons] at hg'
  by_cases hlt : k < R.length
  · have hleft : (R.reverse ++ [g])[k]? = R.reverse[k]? :=
      List.getElem?_append_left (by simp [hlt])
    rw [hleft] at hg'
    exact hR k hlt g' hg'
  · have heq : k = R.length := by omega
    subst heq
    have hright : (R.reverse ++ [g])[R.length]? = some g := by
      rw [List.getElem?_append_right (by simp)]
      simp
    rw [hright] at hg'
    cases hg'
    exact hg

/-- Prepending a monotone gate preserves `RawCircMono`. -/
theorem rawCircMono_cons {F : Type*} [Preorder F] [Zero F] {n : Nat} {R : List (RawGate F n)}
    (hR : RawCircMono R) {g : RawGate F n} (hg : g.mono) :
    RawCircMono (g :: R) := by
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact hg
  · exact hR x hx

/-- Formal noncommutative polynomial evaluated at gate index `k` of a `RawGate` list. -/
noncomputable def evalRawGate {F : Type*} [Semiring F] {n : Nat}
    (R : List (RawGate F n)) (k : Nat) : Nisan91NonCommABPCore.NCPoly F n :=
  match R.reverse[k]? with
  | some (.const c) => ncConst c
  | some (.var i) => ncVar F i
  | some (.add a b) =>
      if ha : a < k ∧ b < k then
        let _ := ha
        evalRawGate R a + evalRawGate R b
      else 0
  | some (.mul a b) =>
      if ha : a < k ∧ b < k then
        let _ := ha
        evalRawGate R a * evalRawGate R b
      else 0
  | none => 0
termination_by k
decreasing_by
  · exact ha.1
  · exact ha.2
  · exact ha.1
  · exact ha.2

/-- Prepending a new gate leaves `evalRawGate` unchanged at earlier indices. -/
theorem evalRawGate_cons_lt {F : Type*} [Semiring F] {n : Nat}
    (R : List (RawGate F n)) (g : RawGate F n) :
    ∀ k < R.length, evalRawGate (g :: R) k = evalRawGate R k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      rw [evalRawGate, evalRawGate]
      have hget : (g :: R).reverse[k]? = R.reverse[k]? := by
        rw [List.reverse_cons]
        exact List.getElem?_append_left (by simp [hk])
      rw [hget]
      cases hRg : R.reverse[k]? with
      | none => rfl
      | some gate =>
          cases gate with
          | const c => rfl
          | var i => rfl
          | add a b =>
              dsimp only
              split_ifs with ha
              · exact congrArg₂ (· + ·)
                  (ih a ha.1 (Nat.lt_trans ha.1 hk))
                  (ih b ha.2 (Nat.lt_trans ha.2 hk))
              · rfl
          | mul a b =>
              dsimp only
              split_ifs with ha
              · exact congrArg₂ (· * ·)
                  (ih a ha.1 (Nat.lt_trans ha.1 hk))
                  (ih b ha.2 (Nat.lt_trans ha.2 hk))
              · rfl

/-- `evalRawGate` is invariant under extending a `RawGate` suffix list. -/
theorem evalRawGate_suffix {F : Type*} [Semiring F] {n : Nat}
    {R₁ R₂ : List (RawGate F n)} (hsuf : R₁ <:+ R₂) (k : Nat) (hk : k < R₁.length) :
    evalRawGate R₂ k = evalRawGate R₁ k := by
  obtain ⟨pref, rfl⟩ := hsuf
  induction pref with
  | nil => rfl
  | cons g rest ih =>
      rw [List.cons_append, evalRawGate_cons_lt (rest ++ R₁) g k (by simp; omega)]
      exact ih

/-- Evaluating a newly pushed constant gate returns `ncConst c`. -/
theorem evalRawGate_cons_self_const {F : Type*} [Semiring F] {n : Nat}
    (R : List (RawGate F n)) (c : F) :
    evalRawGate (RawGate.const c :: R) R.length = ncConst c := by
  rw [evalRawGate]
  have hget : (RawGate.const c :: R).reverse[R.length]? = some (.const c) := by
    rw [List.reverse_cons, List.getElem?_append_right (by simp)]
    simp
  rw [hget]

/-- Evaluating a newly pushed variable gate returns `ncVar F i`. -/
theorem evalRawGate_cons_self_var {F : Type*} [Semiring F] {n : Nat}
    (R : List (RawGate F n)) (i : Fin n) :
    evalRawGate (RawGate.var i :: R) R.length = ncVar F i := by
  rw [evalRawGate]
  have hget : (RawGate.var i :: R).reverse[R.length]? = some (.var i) := by
    rw [List.reverse_cons, List.getElem?_append_right (by simp)]
    simp
  rw [hget]

/-- Evaluating a newly pushed addition gate sums its two children. -/
theorem evalRawGate_cons_self_add {F : Type*} [Semiring F] {n : Nat}
    (R : List (RawGate F n)) {a b : Nat} (ha : a < R.length) (hb : b < R.length) :
    evalRawGate (RawGate.add a b :: R) R.length = evalRawGate R a + evalRawGate R b := by
  rw [evalRawGate]
  have hget : (RawGate.add a b :: R).reverse[R.length]? = some (.add a b) := by
    rw [List.reverse_cons, List.getElem?_append_right (by simp)]
    simp
  simp only [hget, ha, hb, and_self, ↓reduceDIte]
  rw [evalRawGate_cons_lt R _ a ha, evalRawGate_cons_lt R _ b hb]

/-- Evaluating a newly pushed multiplication gate multiplies its two children. -/
theorem evalRawGate_cons_self_mul {F : Type*} [Semiring F] {n : Nat}
    (R : List (RawGate F n)) {a b : Nat} (ha : a < R.length) (hb : b < R.length) :
    evalRawGate (RawGate.mul a b :: R) R.length = evalRawGate R a * evalRawGate R b := by
  rw [evalRawGate]
  have hget : (RawGate.mul a b :: R).reverse[R.length]? = some (.mul a b) := by
    rw [List.reverse_cons, List.getElem?_append_right (by simp)]
    simp
  simp only [hget, ha, hb, and_self, ↓reduceDIte]
  rw [evalRawGate_cons_lt R _ a ha, evalRawGate_cons_lt R _ b hb]

/-- Package a well-formed `RawGate` list into a bundled `NCCircuit F n`. -/
def rawToNCCircuit {F : Type*} [Zero F] {n : Nat} (R : List (RawGate F n))
    (outIdx : Nat) (hout : outIdx < R.length) : NCCircuit F n where
  size := R.length
  gate := fun ⟨k, _⟩ =>
    match R.reverse[k]? with
    | some (.const c) => .const c
    | some (.var i) => .var i
    | some (.add a b) =>
        if hlt : a < k ∧ b < k then .add ⟨a, hlt.1⟩ ⟨b, hlt.2⟩ else .const 0
    | some (.mul a b) =>
        if hlt : a < k ∧ b < k then .mul ⟨a, hlt.1⟩ ⟨b, hlt.2⟩ else .const 0
    | none => .const 0
  out := ⟨outIdx, hout⟩

/-- `rawToNCCircuit.evalGate` agrees with `evalRawGate` on all gates. -/
theorem rawToNCCircuit_evalGate {F : Type*} [Semiring F] {n : Nat}
    (R : List (RawGate F n)) (outIdx : Nat) (hout : outIdx < R.length) :
    ∀ (k : Nat) (hk : k < R.length),
      (rawToNCCircuit R outIdx hout).evalGate ⟨k, hk⟩ = evalRawGate R k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      rw [evalRawGate]
      cases hRg : R.reverse[k]? with
      | none =>
          have hlt : k < R.reverse.length := by simp [hk]
          exact absurd hRg (ne_of_eq_of_ne (List.getElem?_eq_getElem hlt) (by simp))
      | some gate =>
          cases gate with
          | const c =>
              have hg : (rawToNCCircuit R outIdx hout).gate ⟨k, hk⟩ = .const c := by
                simp [rawToNCCircuit, hRg]
              rw [NCCircuit.evalGate_const _ _ _ hg]
          | var i =>
              have hg : (rawToNCCircuit R outIdx hout).gate ⟨k, hk⟩ = .var i := by
                simp [rawToNCCircuit, hRg]
              rw [NCCircuit.evalGate_var _ _ _ hg]
          | add a b =>
              by_cases hlt : a < k ∧ b < k
              · have hg : (rawToNCCircuit R outIdx hout).gate ⟨k, hk⟩ =
                    .add ⟨a, hlt.1⟩ ⟨b, hlt.2⟩ := by
                  simp [rawToNCCircuit, hRg, hlt]
                rw [(rawToNCCircuit R outIdx hout).evalGate_add ⟨k, hk⟩ ⟨a, hlt.1⟩ ⟨b, hlt.2⟩ hg]
                simp only [hlt]
                exact congrArg₂ (· + ·)
                  (ih a hlt.1 (Nat.lt_trans hlt.1 hk))
                  (ih b hlt.2 (Nat.lt_trans hlt.2 hk))
              · have hg : (rawToNCCircuit R outIdx hout).gate ⟨k, hk⟩ = .const 0 := by
                  simp [rawToNCCircuit, hRg, hlt]
                rw [NCCircuit.evalGate_const _ _ _ hg]
                simp only [hlt, ↓reduceDIte]
                apply ncCoeff_ext; simp
          | mul a b =>
              by_cases hlt : a < k ∧ b < k
              · have hg : (rawToNCCircuit R outIdx hout).gate ⟨k, hk⟩ =
                    .mul ⟨a, hlt.1⟩ ⟨b, hlt.2⟩ := by
                  simp [rawToNCCircuit, hRg, hlt]
                rw [(rawToNCCircuit R outIdx hout).evalGate_mul ⟨k, hk⟩ ⟨a, hlt.1⟩ ⟨b, hlt.2⟩ hg]
                simp only [hlt]
                exact congrArg₂ (· * ·)
                  (ih a hlt.1 (Nat.lt_trans hlt.1 hk))
                  (ih b hlt.2 (Nat.lt_trans hlt.2 hk))
              · have hg : (rawToNCCircuit R outIdx hout).gate ⟨k, hk⟩ = .const 0 := by
                  simp [rawToNCCircuit, hRg, hlt]
                rw [NCCircuit.evalGate_const _ _ _ hg]
                simp only [hlt, ↓reduceDIte]
                apply ncCoeff_ext; simp

/-- `rawToNCCircuit.evalOut` agrees with `evalRawGate` at the final gate. -/
theorem rawToNCCircuit_evalOut {F : Type*} [Semiring F] {n : Nat}
    (R : List (RawGate F n)) (outIdx : Nat) (hout : outIdx < R.length) :
    (rawToNCCircuit R outIdx hout).evalOut = evalRawGate R outIdx :=
  rawToNCCircuit_evalGate R outIdx hout outIdx hout

/-- `RawCircMono` transfers to `IsMonotoneCircuit` on `rawToNCCircuit`. -/
theorem rawToNCCircuit_monotone {F : Type*} [Preorder F] [Zero F] {n : Nat}
    (R : List (RawGate F n)) (outIdx : Nat) (hout : outIdx < R.length)
    (hmono : RawCircMono R) :
    IsMonotoneCircuit (rawToNCCircuit R outIdx hout) := by
  intro ⟨k, _⟩
  dsimp only [rawToNCCircuit]
  cases hRg : R.reverse[k]? with
  | none => exact le_refl 0
  | some gate =>
      cases gate with
      | const c =>
          have hmem : RawGate.const c ∈ R := by
            rw [← List.mem_reverse]
            exact List.mem_iff_getElem?.mpr ⟨k, hRg⟩
          exact hmono _ hmem
      | var _ => trivial
      | add a b =>
          by_cases hlt : a < k ∧ b < k
          · simp [hlt]
          · simp [hlt]
      | mul a b =>
          by_cases hlt : a < k ∧ b < k
          · simp [hlt]
          · simp [hlt]

/-! ### Proposition 2 (Forward): Monotone Circuit → Acyclic Pre-CFG & Acyclic CNF -/

/-- Decidable check whether gate `k < C.size` of a monotone circuit `C : NCCircuit ℚ n` has
nonzero constant term (`ncCoeff [] (C.evalGate ⟨k, hk⟩) ≠ 0`). -/
def circuitGateNullable {n : Nat} (C : NCCircuit ℚ n) : (k : Nat) → (k < C.size) → Bool
  | k, hk =>
      match C.gate ⟨k, hk⟩ with
      | .const c => decide (c ≠ 0)
      | .var _ => false
      | .add a b =>
          circuitGateNullable C a.val (Nat.lt_trans a.isLt hk) ||
            circuitGateNullable C b.val (Nat.lt_trans b.isLt hk)
      | .mul a b =>
          circuitGateNullable C a.val (Nat.lt_trans a.isLt hk) &&
            circuitGateNullable C b.val (Nat.lt_trans b.isLt hk)

/-- `circuitGateNullable` characterizes `ncCoeff [] (C.evalGate ⟨k, hk⟩) ≠ 0` for monotone
circuits over `ℚ`. -/
theorem circuitGateNullable_iff {n : Nat} (C : NCCircuit ℚ n) (hmono : IsMonotoneCircuit C) :
    ∀ (k : Nat) (hk : k < C.size),
      circuitGateNullable C k hk = true ↔ ncCoeff [] (C.evalGate ⟨k, hk⟩) ≠ 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      rw [circuitGateNullable]
      cases hCg : C.gate ⟨k, hk⟩ with
      | const c =>
          rw [C.evalGate_const ⟨k, hk⟩ c hCg, ncCoeff_ncConst]
          simp
      | var i =>
          rw [C.evalGate_var ⟨k, hk⟩ i hCg, ncCoeff_ncVar]
          simp
      | add a b =>
          rw [C.evalGate_add ⟨k, hk⟩ a b hCg, ncCoeff_add, Bool.or_eq_true,
            ih a.val a.isLt (Nat.lt_trans a.isLt hk),
            ih b.val b.isLt (Nat.lt_trans b.isLt hk)]
          have ha_nn := monotone_ncCoeff_gate_nonneg C hmono a.val (Nat.lt_trans a.isLt hk) []
          have hb_nn := monotone_ncCoeff_gate_nonneg C hmono b.val (Nat.lt_trans b.isLt hk) []
          constructor
          · rintro (ha | hb) h0
            · exact ha (le_antisymm (by linarith) ha_nn)
            · exact hb (le_antisymm (by linarith) hb_nn)
          · intro hab
            by_contra hnone
            push Not at hnone
            rw [hnone.1, hnone.2, add_zero] at hab
            exact hab rfl
      | mul a b =>
          rw [C.evalGate_mul ⟨k, hk⟩ a b hCg, ncCoeff_mul]
          simp only [List.length_nil, List.take_nil, List.drop_nil]
          rw [Fin.sum_univ_one]
          rw [Bool.and_eq_true,
            ih a.val a.isLt (Nat.lt_trans a.isLt hk),
            ih b.val b.isLt (Nat.lt_trans b.isLt hk)]
          exact ⟨fun h => mul_ne_zero h.1 h.2, mul_ne_zero_iff.mp⟩

-- Per-gate rule list used to define `circuitToAcyclicPreCFG`.
private def preCFGNodeRules {n : Nat} (C : NCCircuit ℚ n) (v : Fin (C.out.val + 1)) :
    List (Fin (C.out.val + 1) × List (CS63DyckAndCFGCore.Symbol (Fin n) (Fin (C.out.val + 1)))) :=
  have hv : v.val < C.size := Nat.lt_of_lt_of_le v.isLt (Nat.succ_le_of_lt C.out.isLt)
  match C.gate ⟨v.val, hv⟩ with
  | .const c => if c ≠ 0 then [(v, [])] else []
  | .var i => [(v, [Sum.inl i])]
  | .add a b =>
      have ha : a.val < v.val := a.isLt
      have hb : b.val < v.val := b.isLt
      [(v, [Sum.inr ⟨a.val, by have hv' := v.isLt; omega⟩]),
       (v, [Sum.inr ⟨b.val, by have hv' := v.isLt; omega⟩])]
  | .mul a b =>
      have ha : a.val < v.val := a.isLt
      have hb : b.val < v.val := b.isLt
      [(v, [Sum.inr ⟨a.val, by have hv' := v.isLt; omega⟩,
            Sum.inr ⟨b.val, by have hv' := v.isLt; omega⟩])]

private theorem preCFGNodeRules_length_le {n : Nat} (C : NCCircuit ℚ n)
    (v : Fin (C.out.val + 1)) : (preCFGNodeRules C v).length ≤ 2 := by
  dsimp only [preCFGNodeRules]
  cases C.gate ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.succ_le_of_lt C.out.isLt)⟩ with
  | const c => dsimp only; split_ifs <;> simp
  | var _ => simp
  | add _ _ => simp
  | mul _ _ => simp

/-- Direct `O(s)` acyclic pre-CNF `CS63CFG` built from a monotone circuit `C : NCCircuit ℚ n`
(Proposition 2 forward, preserving size `≤ 2 * C.size` rules). -/
def circuitToAcyclicPreCFG {n : Nat} (C : NCCircuit ℚ n) :
    CS63CFG (Fin n) (Fin (C.out.val + 1)) where
  start := ⟨C.out.val, Nat.lt_succ_self _⟩
  rules := (List.finRange (C.out.val + 1)).flatMap (preCFGNodeRules C)

/-- `circuitToAcyclicPreCFG C` has at most `2 * C.size` production rules and `≤ C.size`
nonterminals (`size(G) = O(C.size)`). -/
theorem circuitToAcyclicPreCFG_size_le {n : Nat} (C : NCCircuit ℚ n) :
    (circuitToAcyclicPreCFG C).rules.length ≤ 2 * C.size ∧
      Fintype.card (Fin (C.out.val + 1)) ≤ C.size := by
  constructor
  · have hlen : ∀ (l : List (Fin (C.out.val + 1))),
        (l.flatMap (preCFGNodeRules C)).length ≤ 2 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons v vs ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons]
          have h1 := preCFGNodeRules_length_le C v
          omega
    refine le_trans (hlen _) ?_
    simp only [List.length_finRange]
    have := C.out.isLt
    omega
  · simp only [Fintype.card_fin]
    have := C.out.isLt
    omega

/-- Every rule `(v, rhs)` in `circuitToAcyclicPreCFG C` strictly decreases nonterminal indices,
forcing acyclicity. -/
theorem circuitToAcyclicPreCFG_topological {n : Nat} (C : NCCircuit ℚ n)
    {v u : Fin (C.out.val + 1)}
    {rhs : List (CS63DyckAndCFGCore.Symbol (Fin n) (Fin (C.out.val + 1)))}
    (hr : (v, rhs) ∈ (circuitToAcyclicPreCFG C).rules) (hu : Sum.inr u ∈ rhs) :
    u.val < v.val := by
  simp only [circuitToAcyclicPreCFG, List.mem_flatMap, List.mem_finRange, true_and,
    preCFGNodeRules] at hr
  rcases hr with ⟨v', hv'⟩
  cases hCg : C.gate ⟨v'.val, Nat.lt_of_lt_of_le v'.isLt (Nat.succ_le_of_lt C.out.isLt)⟩ with
  | const c =>
      simp only [hCg] at hv'
      split_ifs at hv' with hc0
      · simp only [List.mem_singleton, Prod.mk.injEq] at hv'
        rcases hv' with ⟨rfl, rfl⟩
        simp at hu
      · simp at hv'
  | var i =>
      simp only [hCg, List.mem_singleton, Prod.mk.injEq] at hv'
      rcases hv' with ⟨rfl, rfl⟩
      simp at hu
  | add a b =>
      simp only [hCg, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv'
      rcases hv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hu
      · rw [hu]; exact a.isLt
      · rw [hu]; exact b.isLt
  | mul a b =>
      simp only [hCg, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv'
      rcases hv' with ⟨rfl, rfl⟩
      simp at hu
      rcases hu with rfl | rfl
      · exact a.isLt
      · exact b.isLt

/-- Exact semantic equivalence for `circuitToAcyclicPreCFG`: nonterminal `v` generates word `w`
iff `ncCoeff w (C.evalGate ⟨v.val, hv⟩) ≠ 0`. -/
theorem circuitToAcyclicPreCFG_generates_iff {n : Nat} (C : NCCircuit ℚ n)
    (hmono : IsMonotoneCircuit C) :
    ∀ (k : Nat) (hk : k ≤ C.out.val) (w : List (Fin n)),
      Generates (circuitToAcyclicPreCFG C) ⟨k, Nat.lt_succ_of_le hk⟩ w ↔
        ncCoeff w (C.evalGate ⟨k, Nat.lt_of_le_of_lt hk C.out.isLt⟩) ≠ 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk w
      let v : Fin (C.out.val + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
      have hv : k < C.size := Nat.lt_of_le_of_lt hk C.out.isLt
      constructor
      · intro hgen
        obtain ⟨rhs, hr, hrhs⟩ := generates_iff_exists_rule.mp hgen
        simp only [circuitToAcyclicPreCFG, List.mem_flatMap, List.mem_finRange, true_and,
          preCFGNodeRules] at hr
        rcases hr with ⟨v', hv'⟩
        cases hCg : C.gate ⟨v'.val, Nat.lt_of_lt_of_le v'.isLt (Nat.succ_le_of_lt C.out.isLt)⟩ with
        | const c =>
            simp only [hCg] at hv'
            split_ifs at hv' with hc0
            · simp only [List.mem_singleton, Prod.mk.injEq] at hv'
              rcases hv' with ⟨hv_eq, rfl⟩
              have hk_eq : v'.val = k := (congrArg Fin.val hv_eq).symm
              subst hk_eq
              rw [gen_nil_iff.mp hrhs, C.evalGate_const _ c hCg, ncCoeff_ncConst]
              simp [hc0]
            · simp at hv'
        | var i =>
            simp only [hCg, List.mem_singleton, Prod.mk.injEq] at hv'
            rcases hv' with ⟨hv_eq, rfl⟩
            have hk_eq : v'.val = k := (congrArg Fin.val hv_eq).symm
            subst hk_eq
            rw [gen_singleton_term_iff.mp hrhs, C.evalGate_var _ i hCg, ncCoeff_ncVar]
            simp
        | add a b =>
            simp only [hCg, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv'
            rcases hv' with ⟨hv_eq, rfl⟩ | ⟨hv_eq, rfl⟩
            · have ha_lt : a.val < v'.val := a.isLt
              have hv'' : v'.val < C.out.val + 1 := v'.isLt
              have hk_eq : v'.val = k := (congrArg Fin.val hv_eq).symm
              subst hk_eq
              have ha : Generates (circuitToAcyclicPreCFG C) ⟨a.val, by omega⟩ w := hrhs
              have hnz := (ih a.val ha_lt (by omega) w).mp ha
              rw [C.evalGate_add _ a b hCg, ncCoeff_add]
              have ha_nn := monotone_ncCoeff_gate_nonneg C hmono a.val
                (Nat.lt_trans a.isLt hv) w
              have hb_nn := monotone_ncCoeff_gate_nonneg C hmono b.val
                (Nat.lt_trans b.isLt hv) w
              intro h0
              exact hnz (le_antisymm (by linarith) ha_nn)
            · have hb_lt : b.val < v'.val := b.isLt
              have hv'' : v'.val < C.out.val + 1 := v'.isLt
              have hk_eq : v'.val = k := (congrArg Fin.val hv_eq).symm
              subst hk_eq
              have hb : Generates (circuitToAcyclicPreCFG C) ⟨b.val, by omega⟩ w := hrhs
              have hnz := (ih b.val hb_lt (by omega) w).mp hb
              rw [C.evalGate_add _ a b hCg, ncCoeff_add]
              have ha_nn := monotone_ncCoeff_gate_nonneg C hmono a.val
                (Nat.lt_trans a.isLt hv) w
              have hb_nn := monotone_ncCoeff_gate_nonneg C hmono b.val
                (Nat.lt_trans b.isLt hv) w
              intro h0
              exact hnz (le_antisymm (by linarith) hb_nn)
        | mul a b =>
            simp only [hCg, List.mem_singleton, Prod.mk.injEq] at hv'
            rcases hv' with ⟨hv_eq, rfl⟩
            have ha_lt : a.val < v'.val := a.isLt
            have hb_lt : b.val < v'.val := b.isLt
            have hk_eq : v'.val = k := (congrArg Fin.val hv_eq).symm
            subst hk_eq
            rcases gen_pair_nonterm_iff.mp hrhs with ⟨w₁, w₂, rfl, hw₁, hw₂⟩
            have hnz1 := (ih a.val ha_lt (by omega) w₁).mp hw₁
            have hnz2 := (ih b.val hb_lt (by omega) w₂).mp hw₂
            rw [C.evalGate_mul _ a b hCg, ncCoeff_mul]
            have hpos1 : 0 < ncCoeff w₁ (C.evalGate ⟨a.val, Nat.lt_trans a.isLt hv⟩) :=
              lt_of_le_of_ne (monotone_ncCoeff_gate_nonneg C hmono a.val (Nat.lt_trans a.isLt hv) w₁)
                (Ne.symm hnz1)
            have hpos2 : 0 < ncCoeff w₂ (C.evalGate ⟨b.val, Nat.lt_trans b.isLt hv⟩) :=
              lt_of_le_of_ne (monotone_ncCoeff_gate_nonneg C hmono b.val (Nat.lt_trans b.isLt hv) w₂)
                (Ne.symm hnz2)
            let idx : Fin ((w₁ ++ w₂).length + 1) := ⟨w₁.length, by simp⟩
            have hterm : 0 < ncCoeff ((w₁ ++ w₂).take idx.val) (C.evalGate ⟨a.val, Nat.lt_trans a.isLt hv⟩) *
                ncCoeff ((w₁ ++ w₂).drop idx.val) (C.evalGate ⟨b.val, Nat.lt_trans b.isLt hv⟩) := by
              have ht : (w₁ ++ w₂).take idx.val = w₁ := List.take_left
              have hd : (w₁ ++ w₂).drop idx.val = w₂ := List.drop_left
              rw [ht, hd]
              exact mul_pos hpos1 hpos2
            have hsum_pos : 0 < ∑ j : Fin ((w₁ ++ w₂).length + 1),
                ncCoeff ((w₁ ++ w₂).take j.val) (C.evalGate ⟨a.val, Nat.lt_trans a.isLt hv⟩) *
                  ncCoeff ((w₁ ++ w₂).drop j.val) (C.evalGate ⟨b.val, Nat.lt_trans b.isLt hv⟩) :=
              Finset.sum_pos' (fun j _ => mul_nonneg
                (monotone_ncCoeff_gate_nonneg C hmono a.val (Nat.lt_trans a.isLt hv) _)
                (monotone_ncCoeff_gate_nonneg C hmono b.val (Nat.lt_trans b.isLt hv) _))
                ⟨idx, Finset.mem_univ _, hterm⟩
            exact ne_of_gt hsum_pos
      · intro hnz
        cases hCg : C.gate ⟨k, hv⟩ with
        | const c =>
            rw [C.evalGate_const _ c hCg, ncCoeff_ncConst] at hnz
            split_ifs at hnz with hw
            · subst hw
              refine Generates.rule ?_ Gen.nil
              simp only [circuitToAcyclicPreCFG, List.mem_flatMap, List.mem_finRange, true_and,
                preCFGNodeRules]
              exact ⟨v, by dsimp only [v]; simp [hCg, hnz]⟩
            · exact absurd rfl hnz
        | var i =>
            rw [C.evalGate_var _ i hCg, ncCoeff_ncVar] at hnz
            split_ifs at hnz with hw
            · subst hw
              refine Generates.rule ?_ (Gen.cons_term Gen.nil)
              simp only [circuitToAcyclicPreCFG, List.mem_flatMap, List.mem_finRange, true_and,
                preCFGNodeRules]
              exact ⟨v, by dsimp only [v]; simp [hCg]⟩
            · exact absurd rfl hnz
        | add a b =>
            have ha_lt : a.val < k := a.isLt
            have hb_lt : b.val < k := b.isLt
            rw [C.evalGate_add _ a b hCg, ncCoeff_add] at hnz
            have hor : ncCoeff w (C.evalGate ⟨a.val, Nat.lt_trans a.isLt hv⟩) ≠ 0 ∨
                ncCoeff w (C.evalGate ⟨b.val, Nat.lt_trans b.isLt hv⟩) ≠ 0 := by
              by_contra hnone
              push Not at hnone
              rw [hnone.1, hnone.2, add_zero] at hnz
              exact hnz rfl
            rcases hor with ha | hb
            · refine Generates.rule ?_ ((ih a.val ha_lt (by omega) w).mpr ha)
              simp only [circuitToAcyclicPreCFG, List.mem_flatMap, List.mem_finRange, true_and,
                preCFGNodeRules]
              exact ⟨v, by dsimp only [v]; simp [hCg]⟩
            · refine Generates.rule ?_ ((ih b.val hb_lt (by omega) w).mpr hb)
              simp only [circuitToAcyclicPreCFG, List.mem_flatMap, List.mem_finRange, true_and,
                preCFGNodeRules]
              exact ⟨v, by dsimp only [v]; simp [hCg]⟩
        | mul a b =>
            have ha_lt : a.val < k := a.isLt
            have hb_lt : b.val < k := b.isLt
            rw [C.evalGate_mul _ a b hCg, ncCoeff_mul] at hnz
            have hex : ∃ j : Fin (w.length + 1),
                ncCoeff (w.take j.val) (C.evalGate ⟨a.val, Nat.lt_trans a.isLt hv⟩) *
                  ncCoeff (w.drop j.val) (C.evalGate ⟨b.val, Nat.lt_trans b.isLt hv⟩) ≠ 0 := by
              by_contra hall
              push Not at hall
              exact hnz (Finset.sum_eq_zero fun j _ => hall j)
            rcases hex with ⟨j, hj⟩
            rcases mul_ne_zero_iff.mp hj with ⟨hja, hjb⟩
            have ha := (ih a.val ha_lt (by omega) (w.take j.val)).mpr hja
            have hb := (ih b.val hb_lt (by omega) (w.drop j.val)).mpr hjb
            refine Generates.rule ?_ (gen_pair_nonterm_iff.mpr
              ⟨w.take j.val, w.drop j.val, (List.take_append_drop j.val w).symm, ha, hb⟩)
            simp only [circuitToAcyclicPreCFG, List.mem_flatMap, List.mem_finRange, true_and,
              preCFGNodeRules]
            exact ⟨v, by dsimp only [v]; simp [hCg]⟩

/-- Unit-closure reachability from gate `v` to gate `u` eliminating `ε`-rules and unit rules
while preserving topological ordering (`u ≤ v`). -/
def circuitUnitReach {n : Nat} (C : NCCircuit ℚ n) :
    (v : Nat) → (v < C.size) → (u : Nat) → Bool
  | v, hv, u =>
      if v = u then true
      else
        match C.gate ⟨v, hv⟩ with
        | .add a b =>
            circuitUnitReach C a.val (Nat.lt_trans a.isLt hv) u ||
              circuitUnitReach C b.val (Nat.lt_trans b.isLt hv) u
        | .mul a b =>
            (circuitGateNullable C b.val (Nat.lt_trans b.isLt hv) &&
                circuitUnitReach C a.val (Nat.lt_trans a.isLt hv) u) ||
              (circuitGateNullable C a.val (Nat.lt_trans a.isLt hv) &&
                circuitUnitReach C b.val (Nat.lt_trans b.isLt hv) u)
        | _ => false

/-- If `circuitUnitReach C v hv u = true`, then `u ≤ v`. -/
theorem circuitUnitReach_le {n : Nat} (C : NCCircuit ℚ n) :
    ∀ (v : Nat) (hv : v < C.size) (u : Nat), circuitUnitReach C v hv u = true → u ≤ v := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv u hu
      rw [circuitUnitReach] at hu
      by_cases hvu : v = u
      · omega
      · simp only [hvu, ↓reduceIte] at hu
        cases hCg : C.gate ⟨v, hv⟩ with
        | const _ => simp [hCg] at hu
        | var _ => simp [hCg] at hu
        | add a b =>
            simp only [hCg, Bool.or_eq_true] at hu
            rcases hu with ha | hb
            · exact le_trans (ih a.val a.isLt (Nat.lt_trans a.isLt hv) u ha) (Nat.le_of_lt a.isLt)
            · exact le_trans (ih b.val b.isLt (Nat.lt_trans b.isLt hv) u hb) (Nat.le_of_lt b.isLt)
        | mul a b =>
            simp only [hCg, Bool.or_eq_true, Bool.and_eq_true] at hu
            rcases hu with ⟨_, ha⟩ | ⟨_, hb⟩
            · exact le_trans (ih a.val a.isLt (Nat.lt_trans a.isLt hv) u ha) (Nat.le_of_lt a.isLt)
            · exact le_trans (ih b.val b.isLt (Nat.lt_trans b.isLt hv) u hb) (Nat.le_of_lt b.isLt)

-- Helper: `circuitUnitReach` transfers nonzero nonempty-word coefficients bottom-up.
private theorem circuitUnitReach_nonneg_prop {n : Nat} (C : NCCircuit ℚ n)
    (hmono : IsMonotoneCircuit C) :
    ∀ (v : Nat) (hv : v < C.size) (u : Nat) (hu : u < C.size) (w : List (Fin n)),
      circuitUnitReach C v hv u = true →
      ncCoeff w (C.evalGate ⟨u, hu⟩) ≠ 0 →
      ncCoeff w (C.evalGate ⟨v, hv⟩) ≠ 0 := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv u hu w hreach hnz
      rw [circuitUnitReach] at hreach
      by_cases hvu : v = u
      · subst hvu; exact hnz
      · simp only [hvu, ↓reduceIte] at hreach
        cases hCg : C.gate ⟨v, hv⟩ with
        | const _ => simp [hCg] at hreach
        | var _ => simp [hCg] at hreach
        | add a b =>
            simp only [hCg, Bool.or_eq_true] at hreach
            rw [C.evalGate_add ⟨v, hv⟩ a b hCg, ncCoeff_add]
            have ha_nn := monotone_ncCoeff_gate_nonneg C hmono a.val (Nat.lt_trans a.isLt hv) w
            have hb_nn := monotone_ncCoeff_gate_nonneg C hmono b.val (Nat.lt_trans b.isLt hv) w
            rcases hreach with ha | hb
            · have ha' := ih a.val a.isLt (Nat.lt_trans a.isLt hv) u hu w ha hnz
              intro h0; exact ha' (le_antisymm (by linarith) ha_nn)
            · have hb' := ih b.val b.isLt (Nat.lt_trans b.isLt hv) u hu w hb hnz
              intro h0; exact hb' (le_antisymm (by linarith) hb_nn)
        | mul a b =>
            simp only [hCg, Bool.or_eq_true, Bool.and_eq_true] at hreach
            rw [C.evalGate_mul ⟨v, hv⟩ a b hCg, ncCoeff_mul]
            rcases hreach with ⟨hb_null, ha⟩ | ⟨ha_null, hb⟩
            · have hnz_a := ih a.val a.isLt (Nat.lt_trans a.isLt hv) u hu w ha hnz
              have hnz_b := (circuitGateNullable_iff C hmono b.val (Nat.lt_trans b.isLt hv)).mp hb_null
              have hpos_a : 0 < ncCoeff w (C.evalGate ⟨a.val, Nat.lt_trans a.isLt hv⟩) :=
                lt_of_le_of_ne (monotone_ncCoeff_gate_nonneg C hmono a.val (Nat.lt_trans a.isLt hv) w)
                  (Ne.symm hnz_a)
              have hpos_b : 0 < ncCoeff [] (C.evalGate ⟨b.val, Nat.lt_trans b.isLt hv⟩) :=
                lt_of_le_of_ne (monotone_ncCoeff_gate_nonneg C hmono b.val (Nat.lt_trans b.isLt hv) [])
                  (Ne.symm hnz_b)
              let idx : Fin (w.length + 1) := ⟨w.length, Nat.lt_succ_self _⟩
              have hterm : 0 < ncCoeff (w.take idx.val) (C.evalGate ⟨a.val, Nat.lt_trans a.isLt hv⟩) *
                  ncCoeff (w.drop idx.val) (C.evalGate ⟨b.val, Nat.lt_trans b.isLt hv⟩) := by
                simp only [idx, List.take_length, List.drop_length]
                exact mul_pos hpos_a hpos_b
              exact ne_of_gt (Finset.sum_pos' (fun j _ => mul_nonneg
                (monotone_ncCoeff_gate_nonneg C hmono a.val (Nat.lt_trans a.isLt hv) _)
                (monotone_ncCoeff_gate_nonneg C hmono b.val (Nat.lt_trans b.isLt hv) _))
                ⟨idx, Finset.mem_univ _, hterm⟩)
            · have hnz_b := ih b.val b.isLt (Nat.lt_trans b.isLt hv) u hu w hb hnz
              have hnz_a := (circuitGateNullable_iff C hmono a.val (Nat.lt_trans a.isLt hv)).mp ha_null
              have hpos_a : 0 < ncCoeff [] (C.evalGate ⟨a.val, Nat.lt_trans a.isLt hv⟩) :=
                lt_of_le_of_ne (monotone_ncCoeff_gate_nonneg C hmono a.val (Nat.lt_trans a.isLt hv) [])
                  (Ne.symm hnz_a)
              have hpos_b : 0 < ncCoeff w (C.evalGate ⟨b.val, Nat.lt_trans b.isLt hv⟩) :=
                lt_of_le_of_ne (monotone_ncCoeff_gate_nonneg C hmono b.val (Nat.lt_trans b.isLt hv) w)
                  (Ne.symm hnz_b)
              let idx : Fin (w.length + 1) := ⟨0, Nat.zero_lt_succ _⟩
              have hterm : 0 < ncCoeff (w.take idx.val) (C.evalGate ⟨a.val, Nat.lt_trans a.isLt hv⟩) *
                  ncCoeff (w.drop idx.val) (C.evalGate ⟨b.val, Nat.lt_trans b.isLt hv⟩) := by
                simp only [idx, List.take_zero, List.drop_zero]
                exact mul_pos hpos_a hpos_b
              exact ne_of_gt (Finset.sum_pos' (fun j _ => mul_nonneg
                (monotone_ncCoeff_gate_nonneg C hmono a.val (Nat.lt_trans a.isLt hv) _)
                (monotone_ncCoeff_gate_nonneg C hmono b.val (Nat.lt_trans b.isLt hv) _))
                ⟨idx, Finset.mem_univ _, hterm⟩)

-- Helper: transitivity of `circuitUnitReach` across one `add` or `nullable-mul` step.
private theorem circuitUnitReach_trans_step {n : Nat} (C : NCCircuit ℚ n)
    {v : Nat} (hv : v < C.size) {u w : Nat} (hu : u < C.size)
    (hstep : (∃ a b, C.gate ⟨v, hv⟩ = .add a b ∧ (u = a.val ∨ u = b.val)) ∨
      (∃ a b, C.gate ⟨v, hv⟩ = .mul a b ∧
        ((circuitGateNullable C b.val (Nat.lt_trans b.isLt hv) = true ∧ u = a.val) ∨
         (circuitGateNullable C a.val (Nat.lt_trans a.isLt hv) = true ∧ u = b.val))))
    (hreach : circuitUnitReach C u hu w = true) :
    circuitUnitReach C v hv w = true := by
  rw [circuitUnitReach]
  by_cases hvw : v = w
  · simp [hvw]
  · simp only [hvw, ↓reduceIte]
    rcases hstep with ⟨a, b, hCg, rfl | rfl⟩ | ⟨a, b, hCg, ⟨hb, rfl⟩ | ⟨ha, rfl⟩⟩
    · simp only [hCg, Bool.or_eq_true]; exact Or.inl hreach
    · simp only [hCg, Bool.or_eq_true]; exact Or.inr hreach
    · simp only [hCg, Bool.or_eq_true, Bool.and_eq_true]; exact Or.inl ⟨hb, hreach⟩
    · simp only [hCg, Bool.or_eq_true, Bool.and_eq_true]; exact Or.inr ⟨ha, hreach⟩

/-- **Strict Acyclic CNF Grammar from Monotone Circuit (`circuitToAcyclicCNF`):**
Eliminates `ε`-rules and unit rules while keeping nonterminal type `Fin (C.out.val + 1)`
(so `card ≤ C.size`), guaranteeing `StartSeparated`, `IsCNF`, and `IsAcyclicCNF`. -/
def circuitToAcyclicCNF {n : Nat} (C : NCCircuit ℚ n) :
    CNFGrammar (Fin n) (Fin (C.out.val + 1)) where
  start := ⟨C.out.val, Nat.lt_succ_self _⟩
  binRules := (List.finRange (C.out.val + 1)).flatMap fun (v : Fin (C.out.val + 1)) =>
    have hv : v.val < C.size := Nat.lt_of_lt_of_le v.isLt (Nat.succ_le_of_lt C.out.isLt)
    (List.finRange (C.out.val + 1)).filterMap fun (u : Fin (C.out.val + 1)) =>
      have hu : u.val < C.size := Nat.lt_of_lt_of_le u.isLt (Nat.succ_le_of_lt C.out.isLt)
      if circuitUnitReach C v.val hv u.val then
        match C.gate ⟨u.val, hu⟩ with
        | .mul a b =>
            have ha : a.val < u.val := a.isLt
            have hb : b.val < u.val := b.isLt
            some (v, ⟨a.val, by have hu' := u.isLt; omega⟩,
                     ⟨b.val, by have hu' := u.isLt; omega⟩)
        | _ => none
      else none
  termRules := (List.finRange (C.out.val + 1)).flatMap fun (v : Fin (C.out.val + 1)) =>
    have hv : v.val < C.size := Nat.lt_of_lt_of_le v.isLt (Nat.succ_le_of_lt C.out.isLt)
    (List.finRange (C.out.val + 1)).filterMap fun (u : Fin (C.out.val + 1)) =>
      have hu : u.val < C.size := Nat.lt_of_lt_of_le u.isLt (Nat.succ_le_of_lt C.out.isLt)
      if circuitUnitReach C v.val hv u.val then
        match C.gate ⟨u.val, hu⟩ with
        | .var i => some (v, i)
        | _ => none
      else none
  acceptsEmpty := circuitGateNullable C C.out.val C.out.isLt

/-- Every binary rule `(v, a, b)` in `circuitToAcyclicCNF C` satisfies `a.val < v.val ∧ b.val < v.val`. -/
theorem circuitToAcyclicCNF_binRules_lt {n : Nat} (C : NCCircuit ℚ n)
    {v a b : Fin (C.out.val + 1)} (hr : (v, a, b) ∈ (circuitToAcyclicCNF C).binRules) :
    a.val < v.val ∧ b.val < v.val := by
  simp only [circuitToAcyclicCNF, List.mem_flatMap, List.mem_finRange, List.mem_filterMap,
    true_and] at hr
  rcases hr with ⟨v', u, hu⟩
  by_cases hreach : circuitUnitReach C v'.val
      (Nat.lt_of_lt_of_le v'.isLt (Nat.succ_le_of_lt C.out.isLt)) u.val = true
  · simp only [hreach, ↓reduceIte] at hu
    have hle := circuitUnitReach_le C _ _ _ hreach
    cases hCg : C.gate ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.succ_le_of_lt C.out.isLt)⟩ with
    | const _ => simp [hCg] at hu
    | var _ => simp [hCg] at hu
    | add _ _ => simp [hCg] at hu
    | mul ga gb =>
        simp only [hCg, Option.some.injEq, Prod.mk.injEq] at hu
        rcases hu with ⟨rfl, rfl, rfl⟩
        exact ⟨Nat.lt_of_lt_of_le ga.isLt hle, Nat.lt_of_lt_of_le gb.isLt hle⟩
  · simp [hreach] at hu

/-- `circuitToAcyclicCNF C` is `StartSeparated`, `IsCNF`, and `IsAcyclicCNF`. -/
theorem circuitToAcyclicCNF_wellFormed {n : Nat} (C : NCCircuit ℚ n) :
    (circuitToAcyclicCNF C).StartSeparated ∧
      IsCNF (circuitToAcyclicCNF C).toCFG ∧
      IsAcyclicCNF (circuitToAcyclicCNF C) := by
  have hsep : (circuitToAcyclicCNF C).StartSeparated := by
    intro ⟨v, a, b⟩ hr
    have hlt := circuitToAcyclicCNF_binRules_lt C hr
    constructor <;> intro heq <;>
      have hval := congrArg Fin.val heq <;> dsimp [circuitToAcyclicCNF] at hval <;> omega
  refine ⟨hsep, (circuitToAcyclicCNF C).toCFG_isCNF hsep, ?_⟩
  intro A hAA
  have hlt : ∀ X Y, Relation.TransGen (CNFDepEdge (circuitToAcyclicCNF C)) X Y → Y.val < X.val := by
    intro X Y hXY
    induction hXY with
    | single h =>
        rcases h with ⟨Z, hr | hr⟩
        · exact (circuitToAcyclicCNF_binRules_lt C hr).1
        · exact (circuitToAcyclicCNF_binRules_lt C hr).2
    | tail _ h ih =>
        rcases h with ⟨Z, hr | hr⟩
        · exact lt_trans (circuitToAcyclicCNF_binRules_lt C hr).1 ih
        · exact lt_trans (circuitToAcyclicCNF_binRules_lt C hr).2 ih
  exact Nat.lt_irrefl _ (hlt A A hAA)

-- Lift a derivation in `(circuitToAcyclicCNF C).nonemptyCFG` along a unit-reachability map.
private theorem circuitToAcyclicCNF_lift_gen {n : Nat} (C : NCCircuit ℚ n)
    {v c : Fin (C.out.val + 1)}
    (hstep : ∀ u : Fin (C.out.val + 1),
      circuitUnitReach C c.val (Nat.lt_of_lt_of_le c.isLt (Nat.succ_le_of_lt C.out.isLt)) u.val =
        true →
      circuitUnitReach C v.val (Nat.lt_of_lt_of_le v.isLt (Nat.succ_le_of_lt C.out.isLt)) u.val =
        true)
    {w : List (Fin n)} (hw : Generates (circuitToAcyclicCNF C).nonemptyCFG c w) :
    Generates (circuitToAcyclicCNF C).nonemptyCFG v w := by
  obtain ⟨rhs, hr, hrhs⟩ := generates_iff_exists_rule.mp hw
  refine Generates.rule ?_ hrhs
  simp only [CNFGrammar.nonemptyCFG, List.mem_append, List.mem_map] at hr ⊢
  rcases hr with ⟨⟨vc, x, y⟩, hbin, hEq⟩ | ⟨⟨vc, i⟩, hterm, hEq⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    left
    refine ⟨(v, x, y), ?_, rfl⟩
    simp only [circuitToAcyclicCNF, List.mem_flatMap, List.mem_finRange,
      List.mem_filterMap, true_and] at hbin ⊢
    rcases hbin with ⟨v'', u, hu⟩
    refine ⟨v, u, ?_⟩
    split_ifs at hu with hru
    · cases hCg : C.gate ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.succ_le_of_lt C.out.isLt)⟩ with
      | const _ | var _ | add _ _ => simp [hCg] at hu
      | mul a b =>
          simp only [hCg, Option.some.injEq, Prod.mk.injEq] at hu
          rcases hu with ⟨rfl, rfl, rfl⟩
          split_ifs with hrv
          · simp
          · exact absurd (hstep u hru) hrv
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    right
    refine ⟨(v, i), ?_, rfl⟩
    simp only [circuitToAcyclicCNF, List.mem_flatMap, List.mem_finRange,
      List.mem_filterMap, true_and] at hterm ⊢
    rcases hterm with ⟨v'', u, hu⟩
    refine ⟨v, u, ?_⟩
    split_ifs at hu with hru
    · cases hCg : C.gate ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.succ_le_of_lt C.out.isLt)⟩ with
      | const _ | add _ _ | mul _ _ => simp [hCg] at hu
      | var j =>
          simp only [hCg, Option.some.injEq, Prod.mk.injEq] at hu
          rcases hu with ⟨rfl, rfl⟩
          split_ifs with hrv
          · simp
          · exact absurd (hstep u hru) hrv

/-- Equivalence of nonempty-word generation in `(circuitToAcyclicCNF C).nonemptyCFG` with nonzero
monomial coefficient in `C.evalGate`. -/
theorem circuitToAcyclicCNF_nonempty_generates_iff {n : Nat} (C : NCCircuit ℚ n)
    (hmono : IsMonotoneCircuit C) :
    ∀ (k : Nat) (hk : k ≤ C.out.val) (w : List (Fin n)),
      Generates (circuitToAcyclicCNF C).nonemptyCFG ⟨k, Nat.lt_succ_of_le hk⟩ w ↔
        w ≠ [] ∧ ncCoeff w (C.evalGate ⟨k, Nat.lt_of_le_of_lt hk C.out.isLt⟩) ≠ 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk w
      let v : Fin (C.out.val + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
      have hv : k < C.size := Nat.lt_of_le_of_lt hk C.out.isLt
      constructor
      · intro hgen
        have hne : w ≠ [] := (circuitToAcyclicCNF C).nonemptyCFG_generates_ne_nil hgen
        refine ⟨hne, ?_⟩
        obtain ⟨rhs, hr, hrhs⟩ := generates_iff_exists_rule.mp hgen
        simp only [CNFGrammar.nonemptyCFG, List.mem_append, List.mem_map] at hr
        rcases hr with ⟨⟨v', a, b⟩, hr_bin, hEq⟩ | ⟨⟨v', i⟩, hr_term, hEq⟩
        · have hbin := hr_bin
          simp only [circuitToAcyclicCNF, List.mem_flatMap, List.mem_finRange, List.mem_filterMap,
            true_and] at hr_bin
          rcases hr_bin with ⟨v'', u, hu⟩
          by_cases hreach : circuitUnitReach C v''.val
              (Nat.lt_of_lt_of_le v''.isLt (Nat.succ_le_of_lt C.out.isLt)) u.val = true
          · simp only [hreach, ↓reduceIte] at hu
            cases hCg : C.gate ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.succ_le_of_lt C.out.isLt)⟩ with
            | const _ => simp [hCg] at hu
            | var _ => simp [hCg] at hu
            | add _ _ => simp [hCg] at hu
            | mul ga gb =>
                simp only [hCg, Option.some.injEq, Prod.mk.injEq] at hu
                rcases hu with ⟨rfl, rfl, rfl⟩
                cases hEq
                have hlt := circuitToAcyclicCNF_binRules_lt C hbin
                have ha_lt : ga.val < k := hlt.1
                have hb_lt : gb.val < k := hlt.2
                have hkle : u.val ≤ k := by
                  have := circuitUnitReach_le C _ _ _ hreach
                  simpa [v] using this
                rcases gen_pair_nonterm_iff.mp hrhs with ⟨w₁, w₂, rfl, hw₁, hw₂⟩
                have ha := ((ih ga.val ha_lt (by omega) w₁).mp hw₁).2
                have hb := ((ih gb.val hb_lt (by omega) w₂).mp hw₂).2
                have hu_nz : ncCoeff (w₁ ++ w₂)
                    (C.evalGate ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.succ_le_of_lt C.out.isLt)⟩) ≠ 0 := by
                  rw [C.evalGate_mul _ ga gb hCg, ncCoeff_mul]
                  have hga_lt : ga.val < C.size :=
                    Nat.lt_trans ga.isLt (Nat.lt_of_lt_of_le u.isLt (Nat.succ_le_of_lt C.out.isLt))
                  have hgb_lt : gb.val < C.size :=
                    Nat.lt_trans gb.isLt (Nat.lt_of_lt_of_le u.isLt (Nat.succ_le_of_lt C.out.isLt))
                  have hpa : 0 < ncCoeff w₁ (C.evalGate ⟨ga.val, hga_lt⟩) :=
                    lt_of_le_of_ne (monotone_ncCoeff_gate_nonneg C hmono ga.val hga_lt w₁) (Ne.symm ha)
                  have hpb : 0 < ncCoeff w₂ (C.evalGate ⟨gb.val, hgb_lt⟩) :=
                    lt_of_le_of_ne (monotone_ncCoeff_gate_nonneg C hmono gb.val hgb_lt w₂) (Ne.symm hb)
                  let idx : Fin ((w₁ ++ w₂).length + 1) := ⟨w₁.length, by simp⟩
                  have ht : 0 < ncCoeff ((w₁ ++ w₂).take idx.val) (C.evalGate ⟨ga.val, hga_lt⟩) *
                      ncCoeff ((w₁ ++ w₂).drop idx.val) (C.evalGate ⟨gb.val, hgb_lt⟩) := by
                    simp only [idx, List.take_left, List.drop_left]
                    exact mul_pos hpa hpb
                  exact ne_of_gt (Finset.sum_pos' (fun j _ => mul_nonneg
                    (monotone_ncCoeff_gate_nonneg C hmono _ _ _)
                    (monotone_ncCoeff_gate_nonneg C hmono _ _ _)) ⟨idx, Finset.mem_univ _, ht⟩)
                exact circuitUnitReach_nonneg_prop C hmono k hv u.val _ (w₁ ++ w₂) hreach hu_nz
          · simp [hreach] at hu
        · simp only [circuitToAcyclicCNF, List.mem_flatMap, List.mem_finRange, List.mem_filterMap,
            true_and] at hr_term
          rcases hr_term with ⟨v'', u, hu⟩
          by_cases hreach : circuitUnitReach C v''.val
              (Nat.lt_of_lt_of_le v''.isLt (Nat.succ_le_of_lt C.out.isLt)) u.val = true
          · simp only [hreach, ↓reduceIte] at hu
            cases hCg : C.gate ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.succ_le_of_lt C.out.isLt)⟩ with
            | const _ => simp [hCg] at hu
            | var j =>
                simp only [hCg, Option.some.injEq, Prod.mk.injEq] at hu
                rcases hu with ⟨rfl, rfl⟩
                cases hEq
                rw [gen_singleton_term_iff.mp hrhs]
                have hu_nz : ncCoeff [j]
                    (C.evalGate ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.succ_le_of_lt C.out.isLt)⟩) ≠ 0 := by
                  rw [C.evalGate_var _ j hCg, ncCoeff_ncVar]
                  simp
                exact circuitUnitReach_nonneg_prop C hmono k hv u.val _ [j] hreach hu_nz
            | add _ _ => simp [hCg] at hu
            | mul _ _ => simp [hCg] at hu
          · simp [hreach] at hu
      · rintro ⟨hne, hnz⟩
        cases hCg : C.gate ⟨k, hv⟩ with
        | const c =>
            rw [C.evalGate_const _ c hCg, ncCoeff_ncConst] at hnz
            split_ifs at hnz with hw
            · exact absurd hw hne
            · exact absurd rfl hnz
        | var i =>
            rw [C.evalGate_var _ i hCg, ncCoeff_ncVar] at hnz
            split_ifs at hnz with hw
            · subst hw
              refine Generates.rule ?_ (Gen.cons_term Gen.nil)
              simp only [CNFGrammar.nonemptyCFG, List.mem_append, List.mem_map]
              refine Or.inr ⟨(v, i), ?_, rfl⟩
              simp only [circuitToAcyclicCNF, List.mem_flatMap, List.mem_finRange,
                List.mem_filterMap, true_and]
              refine ⟨v, v, ?_⟩
              have hself : circuitUnitReach C k hv k = true := by rw [circuitUnitReach]; simp
              dsimp only [v]
              simp [hself, hCg]
            · exact absurd rfl hnz
        | add a b =>
            have ha_lt : a.val < k := a.isLt
            have hb_lt : b.val < k := b.isLt
            rw [C.evalGate_add _ a b hCg, ncCoeff_add] at hnz
            have hor : ncCoeff w (C.evalGate ⟨a.val, Nat.lt_trans a.isLt hv⟩) ≠ 0 ∨
                ncCoeff w (C.evalGate ⟨b.val, Nat.lt_trans b.isLt hv⟩) ≠ 0 := by
              by_contra hnone; push Not at hnone
              rw [hnone.1, hnone.2, add_zero] at hnz; exact hnz rfl
            rcases hor with ha | hb
            · refine circuitToAcyclicCNF_lift_gen C (fun u hru =>
                  circuitUnitReach_trans_step C hv (Nat.lt_trans a.isLt hv)
                    (Or.inl ⟨a, b, hCg, Or.inl rfl⟩) hru)
                ((ih a.val ha_lt (by omega) w).mpr ⟨hne, ha⟩)
            · refine circuitToAcyclicCNF_lift_gen C (fun u hru =>
                  circuitUnitReach_trans_step C hv (Nat.lt_trans b.isLt hv)
                    (Or.inl ⟨a, b, hCg, Or.inr rfl⟩) hru)
                ((ih b.val hb_lt (by omega) w).mpr ⟨hne, hb⟩)
        | mul a b =>
            have ha_lt : a.val < k := a.isLt
            have hb_lt : b.val < k := b.isLt
            rw [C.evalGate_mul _ a b hCg, ncCoeff_mul] at hnz
            have hex : ∃ j : Fin (w.length + 1),
                ncCoeff (w.take j.val) (C.evalGate ⟨a.val, Nat.lt_trans a.isLt hv⟩) *
                  ncCoeff (w.drop j.val) (C.evalGate ⟨b.val, Nat.lt_trans b.isLt hv⟩) ≠ 0 := by
              by_contra hall; push Not at hall
              exact hnz (Finset.sum_eq_zero fun j _ => hall j)
            rcases hex with ⟨j, hj⟩
            rcases mul_ne_zero_iff.mp hj with ⟨hja, hjb⟩
            by_cases hw1 : w.take j.val = []
            · have hw2_eq : w.drop j.val = w := by
                have := List.take_append_drop j.val w
                rw [hw1, List.nil_append] at this
                exact this
              have ha_null : circuitGateNullable C a.val (Nat.lt_trans a.isLt hv) = true :=
                (circuitGateNullable_iff C hmono a.val (Nat.lt_trans a.isLt hv)).mpr (hw1 ▸ hja)
              exact circuitToAcyclicCNF_lift_gen C (fun u hru =>
                  circuitUnitReach_trans_step C hv (Nat.lt_trans b.isLt hv)
                    (Or.inr ⟨a, b, hCg, Or.inr ⟨ha_null, rfl⟩⟩) hru)
                ((ih b.val hb_lt (by omega) w).mpr ⟨hne, hw2_eq ▸ hjb⟩)
            · by_cases hw2 : w.drop j.val = []
              · have hw1_eq : w.take j.val = w := by
                  have := List.take_append_drop j.val w
                  rw [hw2, List.append_nil] at this
                  exact this
                have hb_null : circuitGateNullable C b.val (Nat.lt_trans b.isLt hv) = true :=
                  (circuitGateNullable_iff C hmono b.val (Nat.lt_trans b.isLt hv)).mpr (hw2 ▸ hjb)
                exact circuitToAcyclicCNF_lift_gen C (fun u hru =>
                    circuitUnitReach_trans_step C hv (Nat.lt_trans a.isLt hv)
                      (Or.inr ⟨a, b, hCg, Or.inl ⟨hb_null, rfl⟩⟩) hru)
                  ((ih a.val ha_lt (by omega) w).mpr ⟨hne, hw1_eq ▸ hja⟩)
              · have ha := (ih a.val ha_lt (by omega) (w.take j.val)).mpr ⟨hw1, hja⟩
                have hb := (ih b.val hb_lt (by omega) (w.drop j.val)).mpr ⟨hw2, hjb⟩
                refine Generates.rule ?_ (gen_pair_nonterm_iff.mpr
                  ⟨w.take j.val, w.drop j.val, (List.take_append_drop j.val w).symm, ha, hb⟩)
                simp only [CNFGrammar.nonemptyCFG, List.mem_append, List.mem_map]
                refine Or.inl ⟨(v, ⟨a.val, by omega⟩, ⟨b.val, by omega⟩), ?_, rfl⟩
                simp only [circuitToAcyclicCNF, List.mem_flatMap, List.mem_finRange,
                  List.mem_filterMap, true_and]
                refine ⟨v, v, ?_⟩
                have hself : circuitUnitReach C k hv k = true := by rw [circuitUnitReach]; simp
                dsimp only [v]
                simp [hself, hCg]

/-- **Proposition 2 (Forward — Monotone Circuit to Acyclic CNF & Pre-CFG):**
Given any monotone circuit `C : NCCircuit ℚ n`, both `circuitToAcyclicPreCFG C` (of rule size
`≤ 2 * C.size`) and `circuitToAcyclicCNF C` (strict `IsCNF`, `StartSeparated`, `IsAcyclicCNF`,
`≤ C.size` nonterminals) generate the exact monomial support `mon(C.evalOut)`. -/
theorem prop2_monotone_circuit_to_acyclic_cfg {n : Nat} (C : NCCircuit ℚ n)
    (hmono : IsMonotoneCircuit C) :
    (circuitToAcyclicPreCFG C).rules.length ≤ 2 * C.size ∧
      (∀ w : List (Fin n), w ∈ (circuitToAcyclicPreCFG C).lang ↔ ncCoeff w C.evalOut ≠ 0) ∧
      (circuitToAcyclicCNF C).StartSeparated ∧
      IsCNF (circuitToAcyclicCNF C).toCFG ∧
      IsAcyclicCNF (circuitToAcyclicCNF C) ∧
      Fintype.card (Fin (C.out.val + 1)) ≤ C.size ∧
      (∀ w : List (Fin n), w ∈ (circuitToAcyclicCNF C).toCFG.lang ↔ ncCoeff w C.evalOut ≠ 0) := by
  have hpre := circuitToAcyclicPreCFG_size_le C
  have hwf := circuitToAcyclicCNF_wellFormed C
  refine ⟨hpre.1, fun w => ?_, hwf.1, hwf.2.1, hwf.2.2, hpre.2, fun w => ?_⟩
  · rw [mem_lang_iff_generates]
    have h0 := circuitToAcyclicPreCFG_generates_iff C hmono C.out.val (le_refl _) w
    simpa [circuitToAcyclicPreCFG, NCCircuit.evalOut] using h0
  · rw [mem_lang_iff_generates, (circuitToAcyclicCNF C).generates_toCFG_iff_nonempty hwf.1]
    have hne := circuitToAcyclicCNF_nonempty_generates_iff C hmono C.out.val (le_refl _) w
    have hne' : Generates (circuitToAcyclicCNF C).nonemptyCFG (circuitToAcyclicCNF C).start w ↔
        w ≠ [] ∧ ncCoeff w C.evalOut ≠ 0 := by
      simpa [circuitToAcyclicCNF, NCCircuit.evalOut] using hne
    dsimp only [CNFGrammar.toCFG]
    rw [hne']
    dsimp only [circuitToAcyclicCNF]
    rw [circuitGateNullable_iff C hmono C.out.val C.out.isLt]
    simp only [true_and, NCCircuit.evalOut]
    by_cases hw : w = []
    · subst hw; simp
    · simp [hw]

/-! ### Proposition 2 (Converse): Acyclic CNF Grammar → Monotone Circuit -/

/-- Exact derivation-tree multiplicity in `G.nonemptyCFG` for nonterminal `A` and word `w`,
defined by well-founded recursion on `cnfRank G A`. -/
noncomputable def cnfTreeCount {n : Nat} {N : Type} [Fintype N] [DecidableEq N]
    (G : CNFGrammar (Fin n) N) (hacyc : IsAcyclicCNF G) (A : N) (w : List (Fin n)) : Nat :=
  let termCnt := ((G.termRules.filter (fun r => r.1 = A)).map
    (fun r => if w = [r.2] then 1 else 0)).sum
  let binCnt := ((G.binRules.filter (fun rule => rule.1 = A)).attach.map
    (fun (r : {x : N × N × N // x ∈ G.binRules.filter (fun rule => rule.1 = A)}) =>
      have hm := List.mem_filter.mp r.2
      have hA : r.1.1 = A := by simpa using hm.2
      have hlt : cnfRank G r.1.2.1 < cnfRank G A ∧ cnfRank G r.1.2.2 < cnfRank G A := by
        simpa [hA] using cnfRank_lt_of_binRule hacyc hm.1
      ∑ j : Fin (w.length + 1),
        cnfTreeCount G hacyc r.1.2.1 (w.take j.val) *
          cnfTreeCount G hacyc r.1.2.2 (w.drop j.val))).sum
  termCnt + binCnt
termination_by cnfRank G A
decreasing_by
  · exact hlt.1
  · exact hlt.2

/-- Total CNF derivation-tree multiplicity for word `w` from `G.start` (including `acceptsEmpty`
when `w = []`). -/
noncomputable def cnfTotalTreeCount {n : Nat} {N : Type} [Fintype N] [DecidableEq N]
    (G : CNFGrammar (Fin n) N) (hacyc : IsAcyclicCNF G) (w : List (Fin n)) : Nat :=
  (if G.acceptsEmpty && w == [] then 1 else 0) + cnfTreeCount G hacyc G.start w

/-- `0 < cnfTreeCount G hacyc A w ↔ Generates G.nonemptyCFG A w`. -/
theorem cnfTreeCount_pos_iff_generates {n : Nat} {N : Type} [Fintype N] [DecidableEq N]
    (G : CNFGrammar (Fin n) N) (hacyc : IsAcyclicCNF G) :
    ∀ (r : Nat) (A : N), cnfRank G A ≤ r → ∀ (w : List (Fin n)),
      0 < cnfTreeCount G hacyc A w ↔ Generates G.nonemptyCFG A w := by
  intro r
  induction r with
  | zero =>
      intro A hr w
      have h0 : cnfRank G A = 0 := Nat.eq_zero_of_le_zero hr
      rw [cnfTreeCount]
      have hbin_zero : ((G.binRules.filter (fun rule => rule.1 = A)).attach.map
          (fun (r : {x : N × N × N // x ∈ G.binRules.filter (fun rule => rule.1 = A)}) =>
            have hm := List.mem_filter.mp r.2
            have hA : r.1.1 = A := by simpa using hm.2
            have hlt : cnfRank G r.1.2.1 < cnfRank G A ∧ cnfRank G r.1.2.2 < cnfRank G A := by
              simpa [hA] using cnfRank_lt_of_binRule hacyc hm.1
            ∑ j : Fin (w.length + 1),
              cnfTreeCount G hacyc r.1.2.1 (w.take j.val) *
                cnfTreeCount G hacyc r.1.2.2 (w.drop j.val))).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        simp only [List.mem_map] at hx
        rcases hx with ⟨⟨r', hr_mem⟩, _, _⟩
        have hm := List.mem_filter.mp hr_mem
        have hA : r'.1 = A := by simpa using hm.2
        have hlt := (cnfRank_lt_of_binRule hacyc hm.1).1
        rw [hA] at hlt
        omega
      rw [hbin_zero, add_zero]
      constructor
      · intro hpos
        by_contra hnot
        have hz : ∀ x ∈ (G.termRules.filter (fun r => r.1 = A)).map
            (fun r => if w = [r.2] then 1 else 0), x = 0 := by
          intro x hx
          simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
          rcases hx with ⟨⟨A', a⟩, ⟨hmem, rfl⟩, rfl⟩
          split_ifs with hw
          · subst hw
            exfalso
            apply hnot
            refine Generates.rule ?_ (Gen.cons_term Gen.nil)
            simp only [CNFGrammar.nonemptyCFG, List.mem_append, List.mem_map]
            exact Or.inr ⟨(A', a), hmem, rfl⟩
          · rfl
        have hsum0 : ((G.termRules.filter (fun r => r.1 = A)).map
            (fun r => if w = [r.2] then 1 else 0)).sum = 0 :=
          List.sum_eq_zero hz
        omega
      · intro hgen
        obtain ⟨rhs, hrG, hrhs⟩ := generates_iff_exists_rule.mp hgen
        simp only [CNFGrammar.nonemptyCFG, List.mem_append, List.mem_map] at hrG
        rcases hrG with ⟨⟨A', B, C⟩, hmem, hEq⟩ | ⟨⟨A', a⟩, hmem, hEq⟩
        · have hlt := cnfRank_lt_of_binRule hacyc hmem
          have hAeq : A' = A := (Prod.mk.inj hEq).1
          rw [hAeq] at hlt
          omega
        · have hAeq : A' = A := (Prod.mk.inj hEq).1
          have hrhsEq : [Sum.inl a] = rhs := (Prod.mk.inj hEq).2
          subst hrhsEq
          rw [hAeq] at hmem
          have hw : w = [a] := gen_singleton_term_iff.mp hrhs
          subst hw
          have hmem' : (1 : Nat) ∈ (G.termRules.filter (fun r => r.1 = A)).map
              (fun r => if [a] = [r.2] then 1 else 0) := by
            simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
            exact ⟨(A, a), ⟨hmem, rfl⟩, by simp⟩
          exact Nat.lt_of_lt_of_le Nat.zero_lt_one (List.le_sum_of_mem hmem')
  | succ r ih =>
      intro A hr w
      rw [cnfTreeCount]
      constructor
      · intro hpos
        change 0 < ((G.termRules.filter (fun r => r.1 = A)).map
            (fun r => if w = [r.2] then 1 else 0)).sum +
            ((G.binRules.filter (fun r => r.1 = A)).attach.map
              (fun r => ∑ j : Fin (w.length + 1),
                cnfTreeCount G hacyc r.1.2.1 (w.take j.val) *
                  cnfTreeCount G hacyc r.1.2.2 (w.drop j.val))).sum at hpos
        by_cases ht : 0 < ((G.termRules.filter (fun r => r.1 = A)).map
            (fun r => if w = [r.2] then 1 else 0)).sum
        · have hex : ∃ x ∈ (G.termRules.filter (fun r => r.1 = A)).map
              (fun r => if w = [r.2] then 1 else 0), x ≠ 0 := by
            by_contra hall; push Not at hall
            have : ((G.termRules.filter (fun r => r.1 = A)).map
                (fun r => if w = [r.2] then 1 else 0)).sum = 0 := List.sum_eq_zero hall
            omega
          rcases hex with ⟨x, hx, hx0⟩
          simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
          rcases hx with ⟨⟨A', a⟩, ⟨hmem, rfl⟩, rfl⟩
          split_ifs at hx0 with hw
          · subst hw
            refine Generates.rule ?_ (Gen.cons_term Gen.nil)
            simp only [CNFGrammar.nonemptyCFG, List.mem_append, List.mem_map]
            exact Or.inr ⟨(A', a), hmem, rfl⟩
          · exact absurd rfl hx0
        · have hbin_pos : 0 < ((G.binRules.filter (fun r => r.1 = A)).attach.map
              (fun r => ∑ j : Fin (w.length + 1),
                cnfTreeCount G hacyc r.1.2.1 (w.take j.val) *
                  cnfTreeCount G hacyc r.1.2.2 (w.drop j.val))).sum := by
            omega
          have hex : ∃ x ∈ (G.binRules.filter (fun r => r.1 = A)).attach.map
              (fun r => ∑ j : Fin (w.length + 1),
                cnfTreeCount G hacyc r.1.2.1 (w.take j.val) *
                  cnfTreeCount G hacyc r.1.2.2 (w.drop j.val)), x ≠ 0 := by
            by_contra hall; push Not at hall
            have : ((G.binRules.filter (fun r => r.1 = A)).attach.map
                (fun r => ∑ j : Fin (w.length + 1),
                  cnfTreeCount G hacyc r.1.2.1 (w.take j.val) *
                    cnfTreeCount G hacyc r.1.2.2 (w.drop j.val))).sum = 0 :=
              List.sum_eq_zero hall
            omega
          rcases hex with ⟨x, hx, hx0⟩
          simp only [List.mem_map] at hx
          rcases hx with ⟨⟨⟨A', B, C⟩, hmem_f⟩, _, rfl⟩
          have hm := List.mem_filter.mp hmem_f
          have hAeq : A' = A := by simpa using hm.2
          subst hAeq
          have hlt := cnfRank_lt_of_binRule hacyc hm.1
          have hj_ex : ∃ j : Fin (w.length + 1),
              0 < cnfTreeCount G hacyc B (w.take j.val) *
                cnfTreeCount G hacyc C (w.drop j.val) := by
            by_contra hall; push Not at hall
            have hz : ∑ j : Fin (w.length + 1),
                cnfTreeCount G hacyc B (w.take j.val) *
                  cnfTreeCount G hacyc C (w.drop j.val) = 0 :=
              Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
            exact hx0 hz
          rcases hj_ex with ⟨j, hj⟩
          have hB : 0 < cnfTreeCount G hacyc B (w.take j.val) := Nat.pos_of_mul_pos_right hj
          have hC : 0 < cnfTreeCount G hacyc C (w.drop j.val) := Nat.pos_of_mul_pos_left hj
          have hgB := (ih B (by have := hlt.1; omega) (w.take j.val)).mp hB
          have hgC := (ih C (by have := hlt.2; omega) (w.drop j.val)).mp hC
          refine Generates.rule ?_ (gen_pair_nonterm_iff.mpr
            ⟨w.take j.val, w.drop j.val, (List.take_append_drop j.val w).symm, hgB, hgC⟩)
          simp only [CNFGrammar.nonemptyCFG, List.mem_append, List.mem_map]
          exact Or.inl ⟨(A', B, C), hm.1, rfl⟩
      · intro hgen
        obtain ⟨rhs, hrG, hrhs⟩ := generates_iff_exists_rule.mp hgen
        simp only [CNFGrammar.nonemptyCFG, List.mem_append, List.mem_map] at hrG
        rcases hrG with ⟨⟨A', B, C⟩, hmem, hEq⟩ | ⟨⟨A', a⟩, hmem, hEq⟩
        · have hAeq : A' = A := (Prod.mk.inj hEq).1
          have hrhsEq : [Sum.inr B, Sum.inr C] = rhs := (Prod.mk.inj hEq).2
          subst hrhsEq
          rw [hAeq] at hmem
          rcases gen_pair_nonterm_iff.mp hrhs with ⟨w₁, w₂, rfl, hgB, hgC⟩
          have hlt := cnfRank_lt_of_binRule hacyc hmem
          have hB := (ih B (by have := hlt.1; omega) w₁).mpr hgB
          have hC := (ih C (by have := hlt.2; omega) w₂).mpr hgC
          let idx : Fin ((w₁ ++ w₂).length + 1) := ⟨w₁.length, by simp⟩
          have hprod : 0 < cnfTreeCount G hacyc B ((w₁ ++ w₂).take idx.val) *
              cnfTreeCount G hacyc C ((w₁ ++ w₂).drop idx.val) := by
            simp only [idx, List.take_left, List.drop_left]
            exact Nat.mul_pos hB hC
          have hsum_pos : 0 < ∑ j : Fin ((w₁ ++ w₂).length + 1),
              cnfTreeCount G hacyc B ((w₁ ++ w₂).take j.val) *
                cnfTreeCount G hacyc C ((w₁ ++ w₂).drop j.val) :=
            Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨idx, Finset.mem_univ _, hprod⟩
          have hmem_f : (A, B, C) ∈ G.binRules.filter (fun r => r.1 = A) :=
            List.mem_filter.mpr ⟨hmem, by simp⟩
          have hmem_map : (∑ j : Fin ((w₁ ++ w₂).length + 1),
              cnfTreeCount G hacyc B ((w₁ ++ w₂).take j.val) *
                cnfTreeCount G hacyc C ((w₁ ++ w₂).drop j.val)) ∈
              (G.binRules.filter (fun r => r.1 = A)).attach.map
                (fun r => ∑ j : Fin ((w₁ ++ w₂).length + 1),
                  cnfTreeCount G hacyc r.1.2.1 ((w₁ ++ w₂).take j.val) *
                    cnfTreeCount G hacyc r.1.2.2 ((w₁ ++ w₂).drop j.val)) := by
            simp only [List.mem_map]
            exact ⟨⟨(A, B, C), hmem_f⟩, List.mem_attach _ _, rfl⟩
          exact Nat.lt_of_lt_of_le hsum_pos (le_trans (List.le_sum_of_mem hmem_map) (Nat.le_add_left _ _))
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          have hw : w = [a] := gen_singleton_term_iff.mp hrhs
          subst hw
          have hmem' : (1 : Nat) ∈ (G.termRules.filter (fun r => r.1 = A')).map
              (fun r => if [a] = [r.2] then 1 else 0) := by
            simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
            exact ⟨(A', a), ⟨hmem, rfl⟩, by simp⟩
          exact Nat.lt_of_lt_of_le (by omega) (le_trans (List.le_sum_of_mem hmem') (Nat.le_add_right _ _))

-- Sum a list of gate indices into `R` using `zeroIdx` when empty.
/-- Fold helper chaining binary addition gates over a nonempty list of gate indices. -/
def addGateListAux {n : Nat} :
    List (RawGate ℚ n) → Nat → List Nat → List (RawGate ℚ n) × Nat
  | R, acc, [] => (R, acc)
  | R, acc, x :: xs =>
      let idx := R.length
      addGateListAux (.add acc x :: R) idx xs

/-- `addGateListAux` only prepends new gates onto `R`. -/
theorem addGateListAux_suffix {n : Nat}
    (R : List (RawGate ℚ n)) (acc : Nat) (xs : List Nat) :
    R <:+ (addGateListAux R acc xs).1 := by
  induction xs generalizing R acc with
  | nil => exact List.suffix_refl R
  | cons x xs ih =>
      exact List.IsSuffix.trans (List.suffix_cons _ _) (ih (.add acc x :: R) R.length)

/-- `addGateListAux` adds at most `xs.length` gates. -/
theorem addGateListAux_size {n : Nat}
    (R : List (RawGate ℚ n)) (acc : Nat) (xs : List Nat) :
    (addGateListAux R acc xs).1.length = R.length + xs.length := by
  induction xs generalizing R acc with
  | nil => simp [addGateListAux]
  | cons x xs ih =>
      dsimp only [addGateListAux]
      rw [ih (.add acc x :: R) R.length]
      simp [Nat.add_assoc, Nat.add_comm]

/-- Output gate index produced by `addGateListAux` is within bounds. -/
theorem addGateListAux_out_lt {n : Nat}
    (R : List (RawGate ℚ n)) (acc : Nat) (hacc : acc < R.length) (xs : List Nat) :
    (addGateListAux R acc xs).2 < (addGateListAux R acc xs).1.length := by
  induction xs generalizing R acc with
  | nil => exact hacc
  | cons x xs ih =>
      dsimp only [addGateListAux]
      exact ih (.add acc x :: R) R.length (by simp)

/-- `addGateListAux` preserves `RawCircWF`. -/
theorem addGateListAux_wf {n : Nat}
    (R : List (RawGate ℚ n)) (hR : RawCircWF R)
    (acc : Nat) (hacc : acc < R.length)
    (xs : List Nat) (hxs : ∀ x ∈ xs, x < R.length) :
    RawCircWF (addGateListAux R acc xs).1 := by
  induction xs generalizing R acc with
  | nil => exact hR
  | cons x xs ih =>
      have hx : x < R.length := hxs x List.mem_cons_self
      dsimp only [addGateListAux]
      refine ih (.add acc x :: R) (rawCircWF_cons hR ⟨hacc, hx⟩) R.length (by simp) ?_
      intro y hy
      simp only [List.length_cons]
      exact Nat.lt_succ_of_lt (hxs y (List.mem_cons_of_mem _ hy))

/-- `addGateListAux` preserves `RawCircMono`. -/
theorem addGateListAux_mono {n : Nat}
    (R : List (RawGate ℚ n)) (hR : RawCircMono R) (acc : Nat) (xs : List Nat) :
    RawCircMono (addGateListAux R acc xs).1 := by
  induction xs generalizing R acc with
  | nil => exact hR
  | cons x xs ih =>
      dsimp only [addGateListAux]
      exact ih (.add acc x :: R) (rawCircMono_cons hR trivial) R.length

/-- Output polynomial of `addGateListAux` equals the sum over `cur :: xs`. -/
theorem addGateListAux_eval {n : Nat}
    (R : List (RawGate ℚ n)) (acc : Nat) (hacc : acc < R.length)
    (xs : List Nat) (hxs : ∀ x ∈ xs, x < R.length) :
    evalRawGate (addGateListAux R acc xs).1 (addGateListAux R acc xs).2 =
      evalRawGate R acc + (xs.map (evalRawGate R)).sum := by
  induction xs generalizing R acc with
  | nil => simp [addGateListAux]
  | cons x xs ih =>
      have hx : x < R.length := hxs x List.mem_cons_self
      dsimp only [addGateListAux]
      rw [ih (.add acc x :: R) R.length (by simp)
        (fun y hy => Nat.lt_succ_of_lt (hxs y (List.mem_cons_of_mem _ hy)))]
      rw [evalRawGate_cons_self_add R hacc hx]
      have hmap : xs.map (evalRawGate (.add acc x :: R)) = xs.map (evalRawGate R) := by
        apply List.map_congr_left
        intro y hy
        exact evalRawGate_cons_lt R _ y (hxs y (List.mem_cons_of_mem _ hy))
      rw [hmap]
      simp only [List.map_cons, List.sum_cons]
      abel

/-- Build a raw addition tree over `xs`, returning `zeroIdx` when `xs` is empty. -/
def addGateList {n : Nat} (R : List (RawGate ℚ n)) (zeroIdx : Nat) :
    List Nat → List (RawGate ℚ n) × Nat
  | [] => (R, zeroIdx)
  | x :: xs => addGateListAux R x xs

/-- `addGateList` only prepends new gates onto `R`. -/
theorem addGateList_suffix {n : Nat} (R : List (RawGate ℚ n)) (z : Nat) (xs : List Nat) :
    R <:+ (addGateList R z xs).1 := by
  cases xs with
  | nil => exact List.suffix_refl R
  | cons x xs => exact addGateListAux_suffix R x xs

/-- `addGateList` adds at most `xs.length` gates. -/
theorem addGateList_size {n : Nat} (R : List (RawGate ℚ n)) (z : Nat) (xs : List Nat) :
    (addGateList R z xs).1.length ≤ R.length + xs.length := by
  cases xs with
  | nil => simp [addGateList]
  | cons x xs =>
      dsimp only [addGateList]
      rw [addGateListAux_size]
      simp

/-- Output gate index of `addGateList` lies within bounds. -/
theorem addGateList_out_lt {n : Nat} (R : List (RawGate ℚ n)) (z : Nat) (hz : z < R.length)
    (xs : List Nat) (hxs : ∀ x ∈ xs, x < R.length) :
    (addGateList R z xs).2 < (addGateList R z xs).1.length := by
  cases xs with
  | nil => exact hz
  | cons x xs => exact addGateListAux_out_lt R x (hxs x List.mem_cons_self) xs

/-- `addGateList` preserves `RawCircWF`. -/
theorem addGateList_wf {n : Nat} (R : List (RawGate ℚ n)) (hR : RawCircWF R)
    (z : Nat) (xs : List Nat) (hxs : ∀ x ∈ xs, x < R.length) :
    RawCircWF (addGateList R z xs).1 := by
  cases xs with
  | nil => exact hR
  | cons x xs =>
      exact addGateListAux_wf R hR x (hxs x List.mem_cons_self) xs
        (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

/-- `addGateList` preserves `RawCircMono`. -/
theorem addGateList_mono {n : Nat} (R : List (RawGate ℚ n)) (hR : RawCircMono R)
    (z : Nat) (xs : List Nat) :
    RawCircMono (addGateList R z xs).1 := by
  cases xs with
  | nil => exact hR
  | cons x xs => exact addGateListAux_mono R hR x xs

/-- Output polynomial of `addGateList` equals `(xs.map (evalRawGate R)).sum`. -/
theorem addGateList_eval {n : Nat} (R : List (RawGate ℚ n)) (z : Nat)
    (hz_eval : evalRawGate R z = 0) (xs : List Nat) (hxs : ∀ x ∈ xs, x < R.length) :
    evalRawGate (addGateList R z xs).1 (addGateList R z xs).2 = (xs.map (evalRawGate R)).sum := by
  cases xs with
  | nil => simp [addGateList, hz_eval]
  | cons x xs =>
      dsimp only [addGateList]
      rw [addGateListAux_eval R x (hxs x List.mem_cons_self) xs
        (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
      simp

/-- Base `RawGate` list `[const 0, const 1, var 0, ..., var (n - 1)]`. -/
def initBaseRawCirc (n : Nat) : List (RawGate ℚ n) :=
  (List.finRange n).foldl (fun R i => .var i :: R) [.const 1, .const 0]

private theorem initBaseRawCirc_fold_spec {n : Nat} (R : List (RawGate ℚ n))
    (hR_wf : RawCircWF R) (hR_mono : RawCircMono R) (l : List (Fin n)) :
    let R' := l.foldl (fun acc i => .var i :: acc) R
    R'.length = R.length + l.length ∧
      R <:+ R' ∧
      RawCircWF R' ∧
      RawCircMono R' ∧
      ∀ (j : Nat) (hj : j < l.length),
        evalRawGate R' (R.length + j) = ncVar ℚ (l[j]'hj) := by
  induction l generalizing R with
  | nil =>
      refine ⟨by simp, List.suffix_refl R, hR_wf, hR_mono, fun j hj => by simp at hj⟩
  | cons a t ih =>
      have hR1_wf : RawCircWF (.var a :: R) := rawCircWF_cons hR_wf trivial
      have hR1_mono : RawCircMono (.var a :: R) := rawCircMono_cons hR_mono trivial
      have hit := ih (.var a :: R) hR1_wf hR1_mono
      refine ⟨?_, ?_, hit.2.2.1, hit.2.2.2.1, ?_⟩
      · dsimp only [List.foldl_cons, List.length_cons]
        rw [hit.1]
        simp [Nat.add_assoc, Nat.add_comm]
      · exact List.IsSuffix.trans (List.suffix_cons _ _) hit.2.1
      · intro j hj
        cases j with
        | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero, List.foldl_cons]
            rw [evalRawGate_suffix hit.2.1 R.length (by simp)]
            exact evalRawGate_cons_self_var R a
        | succ j' =>
            simp only [List.getElem_cons_succ, List.foldl_cons]
            have hlt : j' < t.length := by simp at hj; omega
            have hgoal := hit.2.2.2.2 j' hlt
            simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hgoal

private theorem initBaseRawCirc_wf0 {n : Nat} :
    RawCircWF ([RawGate.const 1, RawGate.const 0] : List (RawGate ℚ n)) :=
  have h1 : RawCircWF ([RawGate.const 0] : List (RawGate ℚ n)) :=
    rawCircWF_cons rawCircWF_nil trivial
  rawCircWF_cons h1 trivial

private theorem initBaseRawCirc_mono0 {n : Nat} :
    RawCircMono ([RawGate.const 1, RawGate.const 0] : List (RawGate ℚ n)) :=
  have h1 : RawCircMono ([RawGate.const 0] : List (RawGate ℚ n)) :=
    rawCircMono_cons (fun _ h => by simp at h) (by norm_num [RawGate.mono])
  rawCircMono_cons h1 (by norm_num [RawGate.mono])

/-- `initBaseRawCirc n` has `2 + n` gates. -/
theorem initBaseRawCirc_size (n : Nat) : (initBaseRawCirc n).length = 2 + n := by
  dsimp only [initBaseRawCirc]
  have h := (initBaseRawCirc_fold_spec _ (initBaseRawCirc_wf0 (n := n))
    (initBaseRawCirc_mono0 (n := n)) (List.finRange n)).1
  simpa [List.length_finRange] using h

/-- `initBaseRawCirc n` satisfies `RawCircWF`. -/
theorem initBaseRawCirc_wf (n : Nat) : RawCircWF (initBaseRawCirc n) := by
  dsimp only [initBaseRawCirc]
  exact (initBaseRawCirc_fold_spec _ (initBaseRawCirc_wf0 (n := n))
    (initBaseRawCirc_mono0 (n := n)) (List.finRange n)).2.2.1

/-- `initBaseRawCirc n` satisfies `RawCircMono`. -/
theorem initBaseRawCirc_mono (n : Nat) : RawCircMono (initBaseRawCirc n) := by
  dsimp only [initBaseRawCirc]
  exact (initBaseRawCirc_fold_spec _ (initBaseRawCirc_wf0 (n := n))
    (initBaseRawCirc_mono0 (n := n)) (List.finRange n)).2.2.2.1

/-- `[.const 1, .const 0]` is a suffix of `initBaseRawCirc n`. -/
theorem initBaseRawCirc_suffix (n : Nat) :
    ([RawGate.const 1, RawGate.const 0] : List (RawGate ℚ n)) <:+ initBaseRawCirc n := by
  dsimp only [initBaseRawCirc]
  exact (initBaseRawCirc_fold_spec _ (initBaseRawCirc_wf0 (n := n))
    (initBaseRawCirc_mono0 (n := n)) (List.finRange n)).2.1

/-- Gate `0` of `initBaseRawCirc n` evaluates to `0`. -/
theorem initBaseRawCirc_eval_zero (n : Nat) :
    evalRawGate (initBaseRawCirc n) 0 = 0 := by
  rw [evalRawGate_suffix (initBaseRawCirc_suffix n) 0 (by simp)]
  rw [evalRawGate_cons_lt _ _ 0 (by simp)]
  have h0 : evalRawGate ([RawGate.const 0] : List (RawGate ℚ n)) 0 = ncConst (0 : ℚ) := by
    simpa using evalRawGate_cons_self_const ([] : List (RawGate ℚ n)) 0
  rw [h0]
  apply ncCoeff_ext; simp

/-- Gate `1` of `initBaseRawCirc n` evaluates to `1`. -/
theorem initBaseRawCirc_eval_one (n : Nat) :
    evalRawGate (initBaseRawCirc n) 1 = ncConst 1 := by
  rw [evalRawGate_suffix (initBaseRawCirc_suffix n) 1 (by simp)]
  exact evalRawGate_cons_self_const [RawGate.const 0] 1

/-- Gate `2 + i` of `initBaseRawCirc n` evaluates to `ncVar ℚ i`. -/
theorem initBaseRawCirc_eval_var {n : Nat} (i : Fin n) :
    evalRawGate (initBaseRawCirc n) (2 + i.val) = ncVar ℚ i := by
  dsimp only [initBaseRawCirc]
  have hspec := (initBaseRawCirc_fold_spec _ (initBaseRawCirc_wf0 (n := n))
    (initBaseRawCirc_mono0 (n := n)) (List.finRange n)).2.2.2.2
    i.val (by simp [i.isLt])
  simpa using hspec

private def pushBinGates {n : Nat} {N : Type} (gateOf : N → Nat) :
    List (RawGate ℚ n) → List (N × N × N) → List (RawGate ℚ n) × List Nat
  | R, [] => (R, [])
  | R, r :: rs =>
      let idx := R.length
      let tail := pushBinGates gateOf (.mul (gateOf r.2.1) (gateOf r.2.2) :: R) rs
      (tail.1, idx :: tail.2)

private theorem pushBinGates_suffix {n : Nat} {N : Type} (gateOf : N → Nat)
    (R : List (RawGate ℚ n)) (bs : List (N × N × N)) :
    R <:+ (pushBinGates gateOf R bs).1 := by
  induction bs generalizing R with
  | nil => exact List.suffix_refl R
  | cons r rs ih =>
      dsimp only [pushBinGates]
      exact List.IsSuffix.trans (List.suffix_cons _ _) (ih _)

private theorem pushBinGates_size {n : Nat} {N : Type} (gateOf : N → Nat)
    (R : List (RawGate ℚ n)) (bs : List (N × N × N)) :
    (pushBinGates gateOf R bs).1.length = R.length + bs.length := by
  induction bs generalizing R with
  | nil => simp [pushBinGates]
  | cons r rs ih =>
      dsimp only [pushBinGates]
      rw [ih]
      simp [Nat.add_assoc, Nat.add_comm]

private theorem pushBinGates_len {n : Nat} {N : Type} (gateOf : N → Nat)
    (R : List (RawGate ℚ n)) (bs : List (N × N × N)) :
    (pushBinGates gateOf R bs).2.length = bs.length := by
  induction bs generalizing R with
  | nil => simp [pushBinGates]
  | cons r rs ih => simp [pushBinGates, ih]

private theorem pushBinGates_mem_lt {n : Nat} {N : Type} (gateOf : N → Nat)
    (R : List (RawGate ℚ n)) (bs : List (N × N × N)) :
    ∀ p ∈ (pushBinGates gateOf R bs).2, p < (pushBinGates gateOf R bs).1.length := by
  induction bs generalizing R with
  | nil => intro p hp; simp [pushBinGates] at hp
  | cons r rs ih =>
      intro p hp
      dsimp only [pushBinGates] at hp ⊢
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · rw [pushBinGates_size]; simp; omega
      · exact ih _ p hp

private theorem pushBinGates_wf {n : Nat} {N : Type} (gateOf : N → Nat)
    (R : List (RawGate ℚ n)) (hR : RawCircWF R) (bs : List (N × N × N))
    (hbs : ∀ r ∈ bs, gateOf r.2.1 < R.length ∧ gateOf r.2.2 < R.length) :
    RawCircWF (pushBinGates gateOf R bs).1 := by
  induction bs generalizing R with
  | nil => exact hR
  | cons r rs ih =>
      have hbc := hbs r List.mem_cons_self
      dsimp only [pushBinGates]
      refine ih (.mul (gateOf r.2.1) (gateOf r.2.2) :: R)
        (rawCircWF_cons hR ⟨hbc.1, hbc.2⟩) ?_
      intro r' hr'
      have h' := hbs r' (List.mem_cons_of_mem _ hr')
      simp only [List.length_cons]
      omega

private theorem pushBinGates_mono {n : Nat} {N : Type} (gateOf : N → Nat)
    (R : List (RawGate ℚ n)) (hR : RawCircMono R) (bs : List (N × N × N)) :
    RawCircMono (pushBinGates gateOf R bs).1 := by
  induction bs generalizing R with
  | nil => exact hR
  | cons r rs ih =>
      dsimp only [pushBinGates]
      exact ih (.mul (gateOf r.2.1) (gateOf r.2.2) :: R) (rawCircMono_cons hR trivial)

private theorem pushBinGates_eval {n : Nat} {N : Type} (gateOf : N → Nat)
    (R : List (RawGate ℚ n)) (bs : List (N × N × N))
    (hbs : ∀ r ∈ bs, gateOf r.2.1 < R.length ∧ gateOf r.2.2 < R.length) :
    ∀ (j : Nat) (hj : j < bs.length),
      evalRawGate (pushBinGates gateOf R bs).1
        ((pushBinGates gateOf R bs).2[j]'(by rw [pushBinGates_len]; exact hj)) =
        evalRawGate R (gateOf (bs[j]'hj).2.1) *
          evalRawGate R (gateOf (bs[j]'hj).2.2) := by
  induction bs generalizing R with
  | nil => intro j hj; simp at hj
  | cons r rs ih =>
      intro j hj
      have hbc := hbs r List.mem_cons_self
      cases j with
      | zero =>
          have h0 : ((pushBinGates gateOf R (r :: rs)).2[0]'(by rw [pushBinGates_len]; exact hj)) =
              R.length := rfl
          rw [h0]
          dsimp only [pushBinGates]
          rw [evalRawGate_suffix (pushBinGates_suffix gateOf _ rs) R.length (by simp)]
          exact evalRawGate_cons_self_mul R hbc.1 hbc.2
      | succ j' =>
          have hj' : j' < rs.length := by simp at hj; omega
          have hs : ((pushBinGates gateOf R (r :: rs)).2[j' + 1]'(by rw [pushBinGates_len]; exact hj)) =
              ((pushBinGates gateOf (.mul (gateOf r.2.1) (gateOf r.2.2) :: R) rs).2[j']'(by
                rw [pushBinGates_len]; exact hj')) := rfl
          rw [hs]
          dsimp only [pushBinGates]
          have hgt := ih (.mul (gateOf r.2.1) (gateOf r.2.2) :: R)
            (fun r' hr' => by
              have h' := hbs r' (List.mem_cons_of_mem _ hr')
              simp only [List.length_cons]; omega) j' hj'
          rw [hgt]
          have hbc' := hbs (rs[j']'hj') (List.mem_cons_of_mem _ (List.getElem_mem hj'))
          rw [evalRawGate_cons_lt R _ _ hbc'.1, evalRawGate_cons_lt R _ _ hbc'.2]
          rfl

private def compileOneNT {n : Nat} {N : Type} [DecidableEq N]
    (G : CNFGrammar (Fin n) N) (R : List (RawGate ℚ n)) (gateOf : N → Nat) (A : N) :
    List (RawGate ℚ n) × Nat :=
  let bs := G.binRules.filter (fun rule => rule.1 = A)
  let ts := G.termRules.filter (fun rule => rule.1 = A)
  let bRes := pushBinGates gateOf R bs
  let tGates : List Nat := ts.map (fun r => 2 + r.2.val)
  addGateList bRes.1 0 (tGates ++ bRes.2)

private theorem compileOneNT_suffix {n : Nat} {N : Type} [DecidableEq N]
    (G : CNFGrammar (Fin n) N) (R : List (RawGate ℚ n)) (gateOf : N → Nat) (A : N) :
    R <:+ (compileOneNT G R gateOf A).1 := by
  dsimp only [compileOneNT]
  exact List.IsSuffix.trans (pushBinGates_suffix gateOf R _) (addGateList_suffix _ 0 _)

private theorem compileOneNT_size {n : Nat} {N : Type} [DecidableEq N]
    (G : CNFGrammar (Fin n) N) (R : List (RawGate ℚ n)) (gateOf : N → Nat) (A : N) :
    (compileOneNT G R gateOf A).1.length ≤
      R.length + 2 * (G.binRules.filter (fun rule => rule.1 = A)).length +
        (G.termRules.filter (fun rule => rule.1 = A)).length := by
  dsimp only [compileOneNT]
  have hs1 := pushBinGates_size gateOf R (G.binRules.filter (fun rule => rule.1 = A))
  have hs2 := addGateList_size (pushBinGates gateOf R (G.binRules.filter (fun rule => rule.1 = A))).1 0
    ((G.termRules.filter (fun rule => rule.1 = A)).map (fun r => 2 + r.2.val) ++
      (pushBinGates gateOf R (G.binRules.filter (fun rule => rule.1 = A))).2)
  rw [List.length_append, List.length_map, pushBinGates_len, hs1] at hs2
  omega

private theorem compileOneNT_out_lt {n : Nat} {N : Type} [DecidableEq N]
    (G : CNFGrammar (Fin n) N) (R : List (RawGate ℚ n)) (hn : 2 + n ≤ R.length)
    (gateOf : N → Nat) (A : N) :
    (compileOneNT G R gateOf A).2 < (compileOneNT G R gateOf A).1.length := by
  dsimp only [compileOneNT]
  refine addGateList_out_lt _ 0 ?_ _ ?_
  · rw [pushBinGates_size]; omega
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_map] at hp
      rcases hp with ⟨r, _, rfl⟩
      rw [pushBinGates_size]
      have := r.2.isLt
      omega
    · exact pushBinGates_mem_lt gateOf R _ p hp

private theorem compileOneNT_wf {n : Nat} {N : Type} [DecidableEq N]
    (G : CNFGrammar (Fin n) N) (R : List (RawGate ℚ n)) (hR : RawCircWF R)
    (hn : 2 + n ≤ R.length) (gateOf : N → Nat) (A : N)
    (hbin : ∀ r ∈ G.binRules.filter (fun rule => rule.1 = A),
      gateOf r.2.1 < R.length ∧ gateOf r.2.2 < R.length) :
    RawCircWF (compileOneNT G R gateOf A).1 := by
  dsimp only [compileOneNT]
  refine addGateList_wf _ (pushBinGates_wf gateOf R hR _ hbin) 0 _ ?_
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · simp only [List.mem_map] at hp
    rcases hp with ⟨r, _, rfl⟩
    rw [pushBinGates_size]
    have := r.2.isLt
    omega
  · exact pushBinGates_mem_lt gateOf R _ p hp

private theorem compileOneNT_mono {n : Nat} {N : Type} [DecidableEq N]
    (G : CNFGrammar (Fin n) N) (R : List (RawGate ℚ n)) (hR : RawCircMono R)
    (gateOf : N → Nat) (A : N) :
    RawCircMono (compileOneNT G R gateOf A).1 := by
  dsimp only [compileOneNT]
  exact addGateList_mono _ (pushBinGates_mono gateOf R hR _) 0 _

private theorem compileOneNT_eval {n : Nat} {N : Type} [Fintype N] [DecidableEq N]
    (G : CNFGrammar (Fin n) N) (hacyc : IsAcyclicCNF G) (A : N)
    (R : List (RawGate ℚ n)) (h01 : initBaseRawCirc n <:+ R) (gateOf : N → Nat)
    (hbin : ∀ r ∈ G.binRules.filter (fun rule => rule.1 = A),
      gateOf r.2.1 < R.length ∧ gateOf r.2.2 < R.length)
    (hchild : ∀ r ∈ G.binRules.filter (fun rule => rule.1 = A),
      (∀ w, ncCoeff w (evalRawGate R (gateOf r.2.1)) = (cnfTreeCount G hacyc r.2.1 w : ℚ)) ∧
      (∀ w, ncCoeff w (evalRawGate R (gateOf r.2.2)) = (cnfTreeCount G hacyc r.2.2 w : ℚ))) :
    ∀ w : List (Fin n),
      ncCoeff w (evalRawGate (compileOneNT G R gateOf A).1 (compileOneNT G R gateOf A).2) =
        (cnfTreeCount G hacyc A w : ℚ) := by
  intro w
  dsimp only [compileOneNT]
  let bs := G.binRules.filter (fun rule => rule.1 = A)
  let ts := G.termRules.filter (fun rule => rule.1 = A)
  let bRes := pushBinGates gateOf R bs
  let tGates : List Nat := ts.map (fun r => 2 + r.2.val)
  have hn : 2 + n ≤ R.length := by
    have := h01.length_le
    rw [initBaseRawCirc_size] at this
    exact this
  have hz_eval : evalRawGate bRes.1 0 = 0 := by
    rw [evalRawGate_suffix (pushBinGates_suffix gateOf R bs) 0 (by omega)]
    rw [evalRawGate_suffix h01 0 (by rw [initBaseRawCirc_size]; omega)]
    exact initBaseRawCirc_eval_zero n
  have hall : ∀ p ∈ tGates ++ bRes.2, p < bRes.1.length := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [tGates, List.mem_map] at hp
      rcases hp with ⟨r, _, rfl⟩
      rw [show bRes.1.length = R.length + bs.length from pushBinGates_size gateOf R bs]
      have := r.2.isLt
      omega
    · exact pushBinGates_mem_lt gateOf R bs p hp
  rw [addGateList_eval bRes.1 0 hz_eval (tGates ++ bRes.2) hall]
  rw [List.map_append, List.sum_append, ncCoeff_add]
  have hcoeff_list : ∀ (l : List (Nisan91NonCommABPCore.NCPoly ℚ n)),
      ncCoeff w l.sum = (l.map (ncCoeff w)).sum := by
    intro l; induction l with
    | nil => simp
    | cons a t ih => simp [ih]
  have ht_eq : ncCoeff w (tGates.map (evalRawGate bRes.1)).sum =
      ((ts.map fun r => if w = [r.2] then (1 : Nat) else 0).sum : ℚ) := by
    rw [hcoeff_list, List.map_map]
    dsimp only [tGates]
    rw [List.map_map, Nat.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro r _
    dsimp only [Function.comp_def]
    have hltR : 2 + r.2.val < R.length := lt_of_lt_of_le (by have := r.2.isLt; omega) hn
    rw [evalRawGate_suffix (pushBinGates_suffix gateOf R bs) _ hltR]
    rw [evalRawGate_suffix h01 _ (by rw [initBaseRawCirc_size]; have := r.2.isLt; omega)]
    rw [initBaseRawCirc_eval_var r.2, ncCoeff_ncVar]
    split_ifs <;> simp
  have hb_eq : ncCoeff w (bRes.2.map (evalRawGate bRes.1)).sum =
      (((G.binRules.filter (fun r => r.1 = A)).attach.map fun r =>
        ∑ j : Fin (w.length + 1),
          cnfTreeCount G hacyc r.1.2.1 (w.take j.val) *
            cnfTreeCount G hacyc r.1.2.2 (w.drop j.val)).sum : ℚ) := by
    rw [hcoeff_list, List.map_map]
    have hzip : bRes.2.map (ncCoeff w ∘ evalRawGate bRes.1) =
        (bs.attach.map fun r => ((∑ j : Fin (w.length + 1),
          cnfTreeCount G hacyc r.1.2.1 (w.take j.val) *
            cnfTreeCount G hacyc r.1.2.2 (w.drop j.val) : Nat) : ℚ)) := by
      apply List.ext_getElem
      · simp [bRes, pushBinGates_len]
      · intro j hj₁ hj₂
        simp only [List.getElem_map, Function.comp_apply]
        have hj : j < bs.length := by simp [bRes, pushBinGates_len] at hj₁; exact hj₁
        rw [pushBinGates_eval gateOf R bs hbin j hj, ncCoeff_mul]
        have hch := hchild (bs[j]'hj) (List.getElem_mem hj)
        simp only [List.getElem_attach, Nat.cast_sum, Nat.cast_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hch.1 (w.take k.val), hch.2 (w.drop k.val)]
    rw [hzip, Nat.cast_list_sum, List.map_map]
    rfl
  rw [ht_eq, hb_eq]
  conv_rhs => rw [cnfTreeCount]
  exact (Nat.cast_add _ _).symm

-- Compile a list of nonterminals `l` bottom-up, extending `(R, gateOf)`.
private def compileNTList {n : Nat} {N : Type} [DecidableEq N]
    (G : CNFGrammar (Fin n) N) :
    List N → List (RawGate ℚ n) → (N → Nat) → List (RawGate ℚ n) × (N → Nat)
  | [], R, gateOf => (R, gateOf)
  | A :: rest, R, gateOf =>
      let one := compileOneNT G R gateOf A
      compileNTList G rest one.1 (Function.update gateOf A one.2)

private theorem compileNTList_suffix {n : Nat} {N : Type} [DecidableEq N]
    (G : CNFGrammar (Fin n) N) (l : List N) (R : List (RawGate ℚ n)) (gateOf : N → Nat) :
    R <:+ (compileNTList G l R gateOf).1 := by
  induction l generalizing R gateOf with
  | nil => exact List.suffix_refl R
  | cons A rest ih =>
      dsimp only [compileNTList]
      exact List.IsSuffix.trans (compileOneNT_suffix G R gateOf A) (ih _ _)

private theorem compileNTList_size {n : Nat} {N : Type} [DecidableEq N]
    (G : CNFGrammar (Fin n) N) (l : List N) (R : List (RawGate ℚ n)) (gateOf : N → Nat) :
    (compileNTList G l R gateOf).1.length ≤ R.length +
      (l.map fun A =>
        2 * (G.binRules.filter (fun rule => rule.1 = A)).length +
          (G.termRules.filter (fun rule => rule.1 = A)).length).sum := by
  induction l generalizing R gateOf with
  | nil => simp [compileNTList]
  | cons A rest ih =>
      dsimp only [compileNTList]
      have h1 := compileOneNT_size G R gateOf A
      have h2 := ih (compileOneNT G R gateOf A).1 (Function.update gateOf A (compileOneNT G R gateOf A).2)
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem compileNTList_mono {n : Nat} {N : Type} [DecidableEq N]
    (G : CNFGrammar (Fin n) N) (l : List N) (R : List (RawGate ℚ n))
    (hR : RawCircMono R) (gateOf : N → Nat) :
    RawCircMono (compileNTList G l R gateOf).1 := by
  induction l generalizing R gateOf with
  | nil => exact hR
  | cons A rest ih =>
      dsimp only [compileNTList]
      exact ih _ (compileOneNT_mono G R hR gateOf A) _

private theorem compileNTList_not_mem {n : Nat} {N : Type} [DecidableEq N]
    (G : CNFGrammar (Fin n) N) (l : List N) (R : List (RawGate ℚ n)) (gateOf : N → Nat)
    {X : N} (hX : X ∉ l) :
    (compileNTList G l R gateOf).2 X = gateOf X := by
  induction l generalizing R gateOf with
  | nil => rfl
  | cons A rest ih =>
      dsimp only [compileNTList]
      have hne : X ≠ A := fun h => hX (by simp [h])
      have hrest : X ∉ rest := fun h => hX (List.mem_cons_of_mem _ h)
      rw [ih _ _ hrest, Function.update_of_ne hne]

private theorem compileNTList_spec {n : Nat} {N : Type} [Fintype N] [DecidableEq N]
    (G : CNFGrammar (Fin n) N) (hacyc : IsAcyclicCNF G) (done : Finset N) (l : List N) :
    ∀ (R : List (RawGate ℚ n)) (gateOf : N → Nat),
      RawCircWF R → initBaseRawCirc n <:+ R →
      (∀ B ∈ done, gateOf B < R.length ∧
        ∀ w, ncCoeff w (evalRawGate R (gateOf B)) = (cnfTreeCount G hacyc B w : ℚ)) →
      (∀ A ∈ l, ∀ r ∈ G.binRules.filter (fun rule => rule.1 = A),
        r.2.1 ∈ done ∧ r.2.2 ∈ done) →
      RawCircWF (compileNTList G l R gateOf).1 ∧
      (∀ B ∈ done, (compileNTList G l R gateOf).2 B < (compileNTList G l R gateOf).1.length ∧
        ∀ w, ncCoeff w (evalRawGate (compileNTList G l R gateOf).1
            ((compileNTList G l R gateOf).2 B)) =
          (cnfTreeCount G hacyc B w : ℚ)) ∧
      (∀ A ∈ l, (compileNTList G l R gateOf).2 A < (compileNTList G l R gateOf).1.length ∧
        ∀ w, ncCoeff w (evalRawGate (compileNTList G l R gateOf).1
            ((compileNTList G l R gateOf).2 A)) =
          (cnfTreeCount G hacyc A w : ℚ)) := by
  induction l with
  | nil =>
      intro R gateOf hwf _ hdone _
      exact ⟨hwf, hdone, fun _ h => by simp at h⟩
  | cons A rest ih =>
      intro R gateOf hwf h01 hdone hl
      have hn : 2 + n ≤ R.length := by
        have := h01.length_le; rw [initBaseRawCirc_size] at this; exact this
      have hA_deps := hl A List.mem_cons_self
      have hbin : ∀ r ∈ G.binRules.filter (fun rule => rule.1 = A),
          gateOf r.2.1 < R.length ∧ gateOf r.2.2 < R.length := fun r hr =>
        let hd := hA_deps r hr
        ⟨(hdone r.2.1 hd.1).1, (hdone r.2.2 hd.2).1⟩
      have hchild : ∀ r ∈ G.binRules.filter (fun rule => rule.1 = A),
          (∀ w, ncCoeff w (evalRawGate R (gateOf r.2.1)) = (cnfTreeCount G hacyc r.2.1 w : ℚ)) ∧
          (∀ w, ncCoeff w (evalRawGate R (gateOf r.2.2)) = (cnfTreeCount G hacyc r.2.2 w : ℚ)) :=
        fun r hr => let hd := hA_deps r hr; ⟨(hdone r.2.1 hd.1).2, (hdone r.2.2 hd.2).2⟩
      let one := compileOneNT G R gateOf A
      let gateOf' := Function.update gateOf A one.2
      have hone_wf := compileOneNT_wf G R hwf hn gateOf A hbin
      have hone_01 : initBaseRawCirc n <:+ one.1 :=
        List.IsSuffix.trans h01 (compileOneNT_suffix G R gateOf A)
      have hone_out_lt := compileOneNT_out_lt G R hn gateOf A
      have hdone' : ∀ B ∈ done, gateOf' B < one.1.length ∧
          ∀ w, ncCoeff w (evalRawGate one.1 (gateOf' B)) = (cnfTreeCount G hacyc B w : ℚ) := by
        intro B hB
        by_cases hBA : B = A
        · subst hBA
          refine ⟨by simp only [gateOf', Function.update_self]; exact hone_out_lt, fun w => ?_⟩
          simpa [gateOf'] using compileOneNT_eval G hacyc B R h01 gateOf hbin hchild w
        · obtain ⟨hltB, hevalB⟩ := hdone B hB
          have hgEq : gateOf' B = gateOf B := Function.update_of_ne hBA _ _
          refine ⟨by rw [hgEq]; exact lt_of_lt_of_le hltB (compileOneNT_suffix G R gateOf A).length_le,
            fun w => ?_⟩
          rw [hgEq, evalRawGate_suffix (compileOneNT_suffix G R gateOf A) _ hltB]
          exact hevalB w
      have htail := ih one.1 gateOf' hone_wf hone_01 hdone'
        (fun X hX => hl X (List.mem_cons_of_mem _ hX))
      refine ⟨htail.1, htail.2.1, fun X hX => ?_⟩
      simp only [List.mem_cons] at hX
      rcases hX with rfl | hX
      · by_cases hmem : X ∈ rest
        · exact htail.2.2 X hmem
        · have hpresX := compileNTList_not_mem G rest one.1 gateOf' hmem
          dsimp only [compileNTList]
          rw [hpresX]
          simp only [gateOf', Function.update_self]
          refine ⟨lt_of_lt_of_le hone_out_lt
            (compileNTList_suffix G rest one.1 gateOf').length_le, fun w => ?_⟩
          rw [evalRawGate_suffix (compileNTList_suffix G rest one.1 gateOf') _ hone_out_lt]
          exact compileOneNT_eval G hacyc X R h01 gateOf hbin hchild w
      · exact htail.2.2 X hX

private theorem sum_filter_bin_term {n : Nat} {N : Type} [Fintype N] [DecidableEq N]
    (G : CNFGrammar (Fin n) N) (S : Finset N) :
    (∑ A ∈ S, (2 * (G.binRules.filter (fun rule => rule.1 = A)).length +
      (G.termRules.filter (fun rule => rule.1 = A)).length)) ≤
      2 * G.binRules.length + G.termRules.length := by
  have hbin : ∑ A ∈ S, (G.binRules.filter (fun rule => rule.1 = A)).length ≤ G.binRules.length := by
    calc ∑ A ∈ S, (G.binRules.filter (fun rule => rule.1 = A)).length
        ≤ ∑ A : N, (G.binRules.filter (fun rule => rule.1 = A)).length :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = G.binRules.length := by
          clear S
          induction G.binRules with
          | nil => simp
          | cons r rs ih =>
              simp only [List.filter_cons, List.length_cons]
              have hsplit : (∑ A : N, (if r.1 = A then
                  (rs.filter (fun rule => rule.1 = A)).length + 1
                  else (rs.filter (fun rule => rule.1 = A)).length)) =
                  (∑ A : N, (rs.filter (fun rule => rule.1 = A)).length) +
                    ∑ A : N, (if r.1 = A then 1 else 0) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun A _ => ?_
                split_ifs <;> omega
              have heq : (fun A : N => ((if decide (r.1 = A) then r :: rs.filter (fun rule => rule.1 = A)
                  else rs.filter (fun rule => rule.1 = A)).length)) =
                  fun A : N => if r.1 = A then (rs.filter (fun rule => rule.1 = A)).length + 1
                    else (rs.filter (fun rule => rule.1 = A)).length := by
                funext A; by_cases h : r.1 = A <;> simp [h]
              simp only [heq]
              rw [hsplit, ih]
              simp
  have hterm : ∑ A ∈ S, (G.termRules.filter (fun rule => rule.1 = A)).length ≤ G.termRules.length := by
    calc ∑ A ∈ S, (G.termRules.filter (fun rule => rule.1 = A)).length
        ≤ ∑ A : N, (G.termRules.filter (fun rule => rule.1 = A)).length :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = G.termRules.length := by
          clear S hbin
          induction G.termRules with
          | nil => simp
          | cons r rs ih =>
              simp only [List.filter_cons, List.length_cons]
              have hsplit : (∑ A : N, (if r.1 = A then
                  (rs.filter (fun rule => rule.1 = A)).length + 1
                  else (rs.filter (fun rule => rule.1 = A)).length)) =
                  (∑ A : N, (rs.filter (fun rule => rule.1 = A)).length) +
                    ∑ A : N, (if r.1 = A then 1 else 0) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun A _ => ?_
                split_ifs <;> omega
              have heq : (fun A : N => ((if decide (r.1 = A) then r :: rs.filter (fun rule => rule.1 = A)
                  else rs.filter (fun rule => rule.1 = A)).length)) =
                  fun A : N => if r.1 = A then (rs.filter (fun rule => rule.1 = A)).length + 1
                    else (rs.filter (fun rule => rule.1 = A)).length := by
                funext A; by_cases h : r.1 = A <;> simp [h]
              simp only [heq]
              rw [hsplit, ih]
              simp
  calc ∑ A ∈ S, (2 * (G.binRules.filter (fun rule => rule.1 = A)).length +
        (G.termRules.filter (fun rule => rule.1 = A)).length)
      = 2 * (∑ A ∈ S, (G.binRules.filter (fun rule => rule.1 = A)).length) +
          (∑ A ∈ S, (G.termRules.filter (fun rule => rule.1 = A)).length) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * G.binRules.length + G.termRules.length := by omega

private theorem list_nodup_sum_eq_finset {α : Type*} [DecidableEq α] (f : α → Nat) :
    ∀ (l : List α), l.Nodup → (l.map f).sum = ∑ a ∈ l.toFinset, f a
  | [], _ => by simp
  | a :: t, hnd => by
      rw [List.nodup_cons] at hnd
      have hna : a ∉ t.toFinset := by simpa using hnd.1
      rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hna,
        list_nodup_sum_eq_finset f t hnd.2]

-- Compile all nonterminals of `cnfRank G A < r` recursively over `r`.
private noncomputable def compileUpToRank {n : Nat} {N : Type} [Fintype N] [DecidableEq N]
    (G : CNFGrammar (Fin n) N) : Nat → List (RawGate ℚ n) × (N → Nat)
  | 0 => (initBaseRawCirc n, fun _ => 0)
  | r + 1 =>
      let prev := compileUpToRank G r
      let layer := (Finset.univ.filter (fun A => cnfRank G A = r)).toList
      compileNTList G layer prev.1 prev.2

private theorem compileUpToRank_spec {n : Nat} {N : Type} [Fintype N] [DecidableEq N]
    (G : CNFGrammar (Fin n) N) (hacyc : IsAcyclicCNF G) (r : Nat) :
    let res := compileUpToRank G r
    initBaseRawCirc n <:+ res.1 ∧
    RawCircWF res.1 ∧
    RawCircMono res.1 ∧
    (∀ A : N, cnfRank G A < r →
      res.2 A < res.1.length ∧
      ∀ w, ncCoeff w (evalRawGate res.1 (res.2 A)) = (cnfTreeCount G hacyc A w : ℚ)) ∧
    res.1.length ≤ 2 + n +
      ∑ A ∈ Finset.univ.filter (fun A => cnfRank G A < r),
        (2 * (G.binRules.filter (fun rule => rule.1 = A)).length +
          (G.termRules.filter (fun rule => rule.1 = A)).length) := by
  induction r with
  | zero =>
      refine ⟨List.suffix_refl _, initBaseRawCirc_wf n, initBaseRawCirc_mono n,
        fun _ h => by omega, ?_⟩
      simp [compileUpToRank, initBaseRawCirc_size]
  | succ r ih =>
      rcases ih with ⟨ih01, ihwf, ihmono, ihcov, ihsize⟩
      let prev := compileUpToRank G r
      let done : Finset N := Finset.univ.filter (fun B => cnfRank G B < r)
      let layerSet : Finset N := Finset.univ.filter (fun A => cnfRank G A = r)
      let layer := layerSet.toList
      have hl_deps : ∀ A ∈ layer, ∀ rule ∈ G.binRules.filter (fun rule => rule.1 = A),
          rule.2.1 ∈ done ∧ rule.2.2 ∈ done := by
        intro A hA rule hrule
        have hmem := List.mem_filter.mp hrule
        rcases rule with ⟨A', B, C⟩
        have hAeq : A' = A := by simpa using hmem.2
        have hr_lt := cnfRank_lt_of_binRule hacyc (hAeq ▸ hmem.1)
        simp only [done, Finset.mem_filter, Finset.mem_univ, true_and]
        have hAr : cnfRank G A = r := by simpa [layer, layerSet] using hA
        rw [← hAr]
        exact ⟨hr_lt.1, hr_lt.2⟩
      have hlist := compileNTList_spec G hacyc done layer prev.1 prev.2 ihwf ih01
        (fun B hB => ihcov B (by simpa [done] using hB)) hl_deps
      have hdisj : Disjoint done layerSet := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [done, layerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        omega
      have hunion : Finset.univ.filter (fun A => cnfRank G A < r + 1) = done ∪ layerSet := by
        ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          done, layerSet]
        omega
      refine ⟨List.IsSuffix.trans ih01 (compileNTList_suffix G layer prev.1 prev.2),
        hlist.1, compileNTList_mono G layer prev.1 ihmono prev.2, ?_, ?_⟩
      · intro A hAr
        rcases Nat.lt_succ_iff_lt_or_eq.mp hAr with hlt | heq
        · exact hlist.2.1 A (by simp [done, hlt])
        · exact hlist.2.2 A (by simp [layer, layerSet, heq])
      · have hs2 := compileNTList_size G layerSet.toList (compileUpToRank G r).1
          (compileUpToRank G r).2
        have hlist_sum : (layerSet.toList.map fun A =>
            2 * (G.binRules.filter (fun rule => rule.1 = A)).length +
              (G.termRules.filter (fun rule => rule.1 = A)).length).sum =
            ∑ A ∈ layerSet, (2 * (G.binRules.filter (fun rule => rule.1 = A)).length +
              (G.termRules.filter (fun rule => rule.1 = A)).length) := by
          have h := list_nodup_sum_eq_finset (fun A =>
            2 * (G.binRules.filter (fun rule => rule.1 = A)).length +
              (G.termRules.filter (fun rule => rule.1 = A)).length)
            layerSet.toList layerSet.nodup_toList
          simp only [Finset.toList_toFinset] at h
          exact h
        dsimp only [compileUpToRank]
        rw [hunion, Finset.sum_union hdisj]
        change (compileNTList G layerSet.toList (compileUpToRank G r).1
            (compileUpToRank G r).2).1.length ≤
          2 + n + ((∑ A ∈ done, (2 * (G.binRules.filter (fun rule => rule.1 = A)).length +
            (G.termRules.filter (fun rule => rule.1 = A)).length)) +
            (∑ A ∈ layerSet, (2 * (G.binRules.filter (fun rule => rule.1 = A)).length +
            (G.termRules.filter (fun rule => rule.1 = A)).length)))
        rw [← hlist_sum]
        have hs1 : (compileUpToRank G r).1.length ≤ 2 + n +
            ∑ A ∈ done, (2 * (G.binRules.filter (fun rule => rule.1 = A)).length +
              (G.termRules.filter (fun rule => rule.1 = A)).length) := ihsize
        omega

-- Raw circuit + output index pair for `cnfToMonotoneCircuit`.
private noncomputable def cnfToRawPair {n : Nat} {N : Type} [Fintype N] [DecidableEq N]
    (G : CNFGrammar (Fin n) N) : List (RawGate ℚ n) × Nat :=
  let base := compileUpToRank G (Fintype.card N + 1)
  if G.acceptsEmpty = true then
    (RawGate.add 1 (base.2 G.start) :: base.1, base.1.length)
  else
    base.1 |> fun R => (R, base.2 G.start)

private theorem cnfToRawPair_out_lt {n : Nat} {N : Type} [Fintype N] [DecidableEq N]
    (G : CNFGrammar (Fin n) N) (hacyc : IsAcyclicCNF G) :
    (cnfToRawPair G).2 < (cnfToRawPair G).1.length := by
  have hspec := compileUpToRank_spec G hacyc (Fintype.card N + 1)
  have hstart := hspec.2.2.2.1 G.start (Nat.lt_succ_of_le (cnfRank_lt_card G G.start))
  dsimp only [cnfToRawPair]
  split_ifs
  · simp
  · exact hstart.1

/-- Explicit monotone arithmetic circuit compiling an acyclic `CNFGrammar` (whose monomial
coefficients equal the exact CNF derivation-tree multiplicity `cnfTotalTreeCount G hacyc w`). -/
noncomputable def cnfToMonotoneCircuit {n : Nat} {N : Type} [Fintype N] [DecidableEq N]
    (G : CNFGrammar (Fin n) N) (hacyc : IsAcyclicCNF G) : NCCircuit ℚ n :=
  rawToNCCircuit (cnfToRawPair G).1 (cnfToRawPair G).2 (cnfToRawPair_out_lt G hacyc)

/-- Every monomial coefficient of `(cnfToMonotoneCircuit G hacyc).evalOut` equals
`(cnfTotalTreeCount G hacyc w : ℚ)`. -/
theorem cnfToMonotoneCircuit_evalOut_ncCoeff {n : Nat} {N : Type} [Fintype N] [DecidableEq N]
    (G : CNFGrammar (Fin n) N) (hacyc : IsAcyclicCNF G) (w : List (Fin n)) :
    ncCoeff w (cnfToMonotoneCircuit G hacyc).evalOut = (cnfTotalTreeCount G hacyc w : ℚ) := by
  rw [cnfToMonotoneCircuit, rawToNCCircuit_evalOut]
  have hspec := compileUpToRank_spec G hacyc (Fintype.card N + 1)
  have hstart := hspec.2.2.2.1 G.start (Nat.lt_succ_of_le (cnfRank_lt_card G G.start))
  have hone_lt : 1 < (compileUpToRank G (Fintype.card N + 1)).1.length := by
    have := hspec.1.length_le; rw [initBaseRawCirc_size] at this; omega
  dsimp only [cnfToRawPair]
  by_cases hE : G.acceptsEmpty = true
  · simp only [hE, ↓reduceIte]
    rw [evalRawGate_cons_self_add _ hone_lt hstart.1, ncCoeff_add]
    rw [evalRawGate_suffix hspec.1 1 (by rw [initBaseRawCirc_size]; omega),
      initBaseRawCirc_eval_one, ncCoeff_ncConst, hstart.2 w]
    simp only [cnfTotalTreeCount, hE, Bool.true_and, beq_iff_eq]
    split_ifs with hw <;> simp [hw]
  · simp only [hE, Bool.false_eq_true, ↓reduceIte]
    rw [hstart.2 w]
    simp [cnfTotalTreeCount, hE]

/-- **Proposition 2 (Converse — Acyclic CNF Grammar to Monotone Circuit):**
Any acyclic `CNFGrammar` compiles to a monotone arithmetic circuit over `ℚ` of size at most
`3 + n + 2 * G.binRules.length + G.termRules.length` whose monomial coefficients match exact
derivation-tree multiplicity (and hence `mon(C.evalOut) = G.toCFG.lang`). -/
theorem prop2_acyclic_cnf_to_monotone_circuit {n : Nat} {N : Type} [Fintype N] [DecidableEq N]
    (G : CNFGrammar (Fin n) N) (hacyc : IsAcyclicCNF G) (hsep : G.StartSeparated) :
    let C := cnfToMonotoneCircuit G hacyc
    IsMonotoneCircuit C ∧
      C.size ≤ 3 + n + 2 * G.binRules.length + G.termRules.length ∧
      (∀ w : List (Fin n), ncCoeff w C.evalOut = (cnfTotalTreeCount G hacyc w : ℚ)) ∧
      (∀ w : List (Fin n), ncCoeff w C.evalOut ≠ 0 ↔ w ∈ G.toCFG.lang) := by
  intro C
  refine ⟨?_, ?_, cnfToMonotoneCircuit_evalOut_ncCoeff G hacyc, fun w => ?_⟩
  · apply rawToNCCircuit_monotone
    have hspec := compileUpToRank_spec G hacyc (Fintype.card N + 1)
    dsimp only [cnfToRawPair]
    split_ifs
    · exact rawCircMono_cons hspec.2.2.1 trivial
    · exact hspec.2.2.1
  · have hspec := compileUpToRank_spec G hacyc (Fintype.card N + 1)
    have hsum := sum_filter_bin_term G
      (Finset.univ.filter (fun A => cnfRank G A < Fintype.card N + 1))
    have hbs : (compileUpToRank G (Fintype.card N + 1)).1.length ≤
        2 + n + 2 * G.binRules.length + G.termRules.length :=
      le_trans hspec.2.2.2.2 (by omega)
    dsimp only [C, cnfToMonotoneCircuit, rawToNCCircuit, cnfToRawPair]
    split_ifs <;> simp <;> omega
  · rw [cnfToMonotoneCircuit_evalOut_ncCoeff G hacyc w]
    rw [mem_lang_iff_generates, G.generates_toCFG_iff_nonempty hsep]
    have hne := cnfTreeCount_pos_iff_generates G hacyc (Fintype.card N) G.start
      (cnfRank_lt_card G G.start) w
    simp only [cnfTotalTreeCount, ne_eq, Nat.cast_eq_zero]
    constructor
    · intro hpos
      have hgt : 0 < (if (G.acceptsEmpty && w == []) = true then 1 else 0) +
          cnfTreeCount G hacyc G.start w := Nat.pos_of_ne_zero hpos
      by_cases hE : G.acceptsEmpty = true ∧ w = []
      · exact Or.inr ⟨rfl, hE.2, hE.1⟩
      · have h0 : (if (G.acceptsEmpty && w == []) = true then 1 else 0) = 0 := by
          split_ifs with h
          · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hE h
          · rfl
        rw [h0, zero_add] at hgt
        exact Or.inl (hne.mp hgt)
    · intro hgen
      rcases hgen with hgen | ⟨_, hE, hw⟩
      · have hpos := hne.mpr hgen
        omega
      · simp [hE, hw]

end MonotoneAndProp2

end PNP.AJ09MonotoneProp2Core
