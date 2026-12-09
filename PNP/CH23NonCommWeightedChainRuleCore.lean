/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import PNP.Nisan91NonCommABPCore
import PNP.HWYNCStructureAndTensorDecompCore

/-!
# Homogeneous Non-Commutative DAG Circuits, Interval Measure, and Weighted Chain Rule

This module develops the foundational circuit model, interval-projection hardness measure,
and repaired weighted Baur–Strassen derivative compiler from Prerona Chatterjee and Pavel Hrubeš
(*New Lower Bounds Against Homogeneous Non-Commutative Circuits*, *CCC 2023*, LIPIcs **264**:13:1–10,
`https://doi.org/10.4230/LIPIcs.CCC.2023.13`) over **every** field `F` (arbitrary characteristic,
including `𝔽₂`):

1. **Straight-Line Non-Commutative DAG Circuits (`NCFlatGate`, `NCArithDAG`) & Live Bridges:**
   - Formalizes straight-line non-commutative arithmetic DAGs (`NCArithDAG F n`) over
     `PNP.Nisan91NonCommABPCore.NCPoly F n`, measuring `nonInputSize` (number of `.add`/`.mul` gates)
     and `nonScalarSize` (number of `.mul` gates whose both inputs compute non-constant polynomials).
   - Provides exact size-preserving and evaluation-preserving bridges to live
     `PNP.HWYNCStructureAndTensorDecompCore.NCCircuit` (`ofNCCircuit`, `toNCCircuit`) and
     `PNP.Nisan91NonCommABPCore.NCFormula` (`ofNCFormula`).

2. **Weighted Homogeneity (`IsWHomog`) & Zero-Gate Syntactic Normalization:**
   - Formalizes `w`-weighted degree `ncWordWeight w u` and `IsWHomogDeg w d f` / `IsWHomog w f`.
   - Proves that every semantically `w`-homogeneous DAG normalizes without increasing
     `nonInputSize` or `nonScalarSize` to a `SyntacticWHomogDAG` (`toSyntacticWHomogDAG`),
     eliminating zero-cancellation ambiguities on intermediate wires.

3. **First-Position Derivative `∂_{x_k}`, Zero-Weight Counterexample, & Repaired Claim 12 / Lemma 11:**
   - Defines the first-position partial derivative `firstDeriv k f`, proves the exact general
     product rule `firstDeriv k (p * q) = firstDeriv k p * q + ncCoeff [] p • firstDeriv k q`,
     and proves the substituted chain rule `firstDeriv_substVar0` whenever `ncCoeff [] vhat = 0`.
   - Formalizes the explicit counterexample (`claim12_zero_weight_chain_rule_counterexample`)
     showing that permitting `w_i = 0` breaks the published Claim 12 chain rule (`0 ≠ 1` on
     `w = (0, 1)`, `v̂ = x₁ + 1`, `f' = x₀ x₂`), together with the characteristic-2 leaf
     cancellation witness `x₁ + x₁ = 0` (`claim12_char2_leaf_cancellation_witness`).
   - Proves the repaired and tightened **Claim 12** (`claim12_wHomog_firstDeriv`: requiring
     `∀ i, 0 < w i` and folding constant leaf-children gates) and **Lemma 11**
     (`lemma11_homog_firstDeriv`), achieving `nonInputSize ≤ 3 * s` and `nonScalarSize ≤ 2 * s_×`
     over **every** field `F`.
-/

set_option autoImplicit false

namespace PNP.CH23NonCommWeightedChainRuleCore

open scoped BigOperators
open PNP.Nisan91NonCommABPCore
open PNP.HWYNCStructureAndTensorDecompCore

/-! ## Section 1: Straight-Line Non-Commutative DAG Circuits (`NCArithDAG`) & Live Bridges -/

/-- A single gate in a flat straight-line non-commutative arithmetic DAG circuit over `F`
in `n` variables, referencing earlier wires `a, b : Nat`. -/
inductive NCFlatGate (F : Type*) (n : Nat) : Type _ where
  -- Constant scalar leaf gate `c · 1`.
  | const (c : F)
  -- Input variable leaf gate `x_i`.
  | var (i : Fin n)
  -- Binary addition gate `eval a + eval b`.
  | add (a b : Nat)
  -- Binary non-commutative multiplication gate `eval a * eval b`.
  | mul (a b : Nat)
  deriving DecidableEq

namespace NCFlatGate

/-- Local acyclicity check at index `idx`: binary operands refer strictly to earlier gates `< idx`. -/
def valid {F : Type*} {n : Nat} (idx : Nat) : NCFlatGate F n → Bool
  | .const _ => true
  | .var _ => true
  | .add a b => decide (a < idx) && decide (b < idx)
  | .mul a b => decide (a < idx) && decide (b < idx)

/-- Indicator of non-input (internal `+` or `×`) gates counted in `nonInputSize`. -/
def isNonInput {F : Type*} {n : Nat} : NCFlatGate F n → Bool
  | .const _ => false
  | .var _ => false
  | .add _ _ => true
  | .mul _ _ => true

/-- Evaluate one `NCFlatGate` in `NCPoly F n` given the list of values of earlier wires. -/
noncomputable def evalStep {F : Type*} [Semiring F] {n : Nat}
    (vals : List (NCPoly F n)) : NCFlatGate F n → NCPoly F n
  | .const c => ncConst c
  | .var i => ncVar F i
  | .add a b => vals.getD a 0 + vals.getD b 0
  | .mul a b => vals.getD a 0 * vals.getD b 0

/-- Map a dependent `HWYNCStructureAndTensorDecompCore.NCGate F n k` to an `NCFlatGate F n`. -/
def ofNCGate {F : Type*} {n k : Nat} : NCGate F n k → NCFlatGate F n
  | .const c => .const c
  | .var i => .var i
  | .add a b => .add a.val b.val
  | .mul a b => .mul a.val b.val

end NCFlatGate

/-- Evaluate a list of flat gates sequentially starting from an initial wire-value list `vals`. -/
noncomputable def evalFlatGates {F : Type*} [Semiring F] {n : Nat} :
    List (NCPoly F n) → List (NCFlatGate F n) → List (NCPoly F n)
  | vals, [] => vals
  | vals, g :: gs => evalFlatGates (vals ++ [g.evalStep vals]) gs

/-- Length of `evalFlatGates vals gs` equals `vals.length + gs.length`. -/
@[simp] theorem evalFlatGates_length {F : Type*} [Semiring F] {n : Nat} :
    ∀ (gs : List (NCFlatGate F n)) (vals : List (NCPoly F n)),
      (evalFlatGates vals gs).length = vals.length + gs.length
  | [], vals => by simp [evalFlatGates]
  | g :: gs, vals => by
      rw [evalFlatGates, evalFlatGates_length gs]
      simp [Nat.add_assoc, Nat.add_comm]

/-- `evalFlatGates` distributes over list concatenation `gs₁ ++ gs₂`. -/
theorem evalFlatGates_append {F : Type*} [Semiring F] {n : Nat} :
    ∀ (gs₁ gs₂ : List (NCFlatGate F n)) (vals : List (NCPoly F n)),
      evalFlatGates vals (gs₁ ++ gs₂) = evalFlatGates (evalFlatGates vals gs₁) gs₂
  | [], _, vals => rfl
  | g :: gs₁, gs₂, vals => by
      simp only [List.cons_append, evalFlatGates]
      exact evalFlatGates_append gs₁ gs₂ _

/-- Appending gates preserves all previously computed wire values (`i < vals.length`). -/
theorem evalFlatGates_prefix_getD {F : Type*} [Semiring F] {n : Nat} :
    ∀ (gs : List (NCFlatGate F n)) (vals : List (NCPoly F n)) {i : Nat},
      i < vals.length → (evalFlatGates vals gs).getD i 0 = vals.getD i 0
  | [], _, _, _ => rfl
  | g :: gs, vals, i, hi => by
      rw [evalFlatGates, evalFlatGates_prefix_getD gs (vals ++ [g.evalStep vals])
        (by simp; omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Wire `vals.length` in `evalFlatGates vals (g :: gs)` equals `g.evalStep vals`. -/
theorem evalFlatGates_head_getD {F : Type*} [Semiring F] {n : Nat}
    (g : NCFlatGate F n) (gs : List (NCFlatGate F n)) (vals : List (NCPoly F n)) :
    (evalFlatGates vals (g :: gs)).getD vals.length 0 = g.evalStep vals := by
  rw [evalFlatGates, evalFlatGates_prefix_getD gs (vals ++ [g.evalStep vals]) (by simp)]
  simp [List.getD_eq_getElem?_getD]

/-- Acyclicity check for a gate list starting at wire index `idx`. -/
def flatGatesValid {F : Type*} {n : Nat} : Nat → List (NCFlatGate F n) → Bool
  | _, [] => true
  | idx, g :: gs => g.valid idx && flatGatesValid (idx + 1) gs

/-- Concatenation law for `flatGatesValid`. -/
theorem flatGatesValid_append {F : Type*} {n : Nat} :
    ∀ (gs₁ gs₂ : List (NCFlatGate F n)) (idx : Nat),
      flatGatesValid idx (gs₁ ++ gs₂) =
        (flatGatesValid idx gs₁ && flatGatesValid (idx + gs₁.length) gs₂)
  | [], gs₂, idx => by simp [flatGatesValid]
  | g :: gs₁, gs₂, idx => by
      simp only [List.cons_append, flatGatesValid, flatGatesValid_append gs₁ gs₂ (idx + 1),
        List.length_cons, Bool.and_assoc]
      congr 2; ring_nf

/-- Extraction of gate validity at any position `v` of a valid gate list. -/
theorem flatGatesValid_at {F : Type*} {n : Nat} :
    ∀ (gs : List (NCFlatGate F n)) (idx v : Nat),
      flatGatesValid idx gs = true → v < gs.length →
        ∀ g, gs[v]? = some g → g.valid (idx + v) = true
  | [], _, _, _, hv, _, _ => by simp at hv
  | g₀ :: gs, idx, 0, hval, _, g, hg => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
      subst hg
      simp only [flatGatesValid, Bool.and_eq_true] at hval
      simpa using hval.1
  | g₀ :: gs, idx, v + 1, hval, hv, g, hg => by
      simp only [flatGatesValid, Bool.and_eq_true] at hval
      simp only [List.getElem?_cons_succ] at hg
      have hrec := flatGatesValid_at gs (idx + 1) v hval.2 (by simp at hv; omega) g hg
      rwa [show idx + 1 + v = idx + (v + 1) by omega] at hrec

/-- A flat straight-line non-commutative arithmetic DAG circuit over `F` in `n` variables. -/
structure NCArithDAG (F : Type*) (n : Nat) : Type _ where
  -- Topologically ordered list of flat arithmetic gates.
  gates : List (NCFlatGate F n)

namespace NCArithDAG

/-- Decidable topological well-formedness of an `NCArithDAG`. -/
def WellFormed {F : Type*} {n : Nat} (C : NCArithDAG F n) : Bool :=
  flatGatesValid 0 C.gates

/-- The list of polynomials computed at every wire of `C`. -/
noncomputable def evalList {F : Type*} [Semiring F] {n : Nat}
    (C : NCArithDAG F n) : List (NCPoly F n) :=
  evalFlatGates [] C.gates

/-- Length of `C.evalList` equals `C.gates.length`. -/
@[simp] theorem evalList_length {F : Type*} [Semiring F] {n : Nat}
    (C : NCArithDAG F n) : C.evalList.length = C.gates.length := by
  simp [evalList]

/-- Polynomial evaluated at wire `v : Nat` (defaults to `0` if out of bounds). -/
noncomputable def evalWire {F : Type*} [Semiring F] {n : Nat}
    (C : NCArithDAG F n) (v : Nat) : NCPoly F n :=
  C.evalList.getD v 0

/-- Wire values depend only on the prefix of gates up to `v`. -/
theorem evalWire_append_left {F : Type*} [Semiring F] {n : Nat}
    (gs₁ gs₂ : List (NCFlatGate F n)) {v : Nat} (hv : v < gs₁.length) :
    (⟨gs₁ ++ gs₂⟩ : NCArithDAG F n).evalWire v = (⟨gs₁⟩ : NCArithDAG F n).evalWire v := by
  unfold evalWire evalList
  rw [evalFlatGates_append, evalFlatGates_prefix_getD gs₂ _ (by simpa using hv)]

/-- Unfolding lemma for `evalWire` at gate `v < C.gates.length`. -/
theorem evalWire_eq_evalStep {F : Type*} [Semiring F] {n : Nat}
    (C : NCArithDAG F n) {v : Nat} (hv : v < C.gates.length) :
    C.evalWire v = (C.gates[v]'hv).evalStep (evalFlatGates [] (C.gates.take v)) := by
  have hsplit : C.gates = C.gates.take v ++ (C.gates[v]'hv :: C.gates.drop (v + 1)) := by
    have ht := List.take_append_drop v C.gates
    have hd : C.gates.drop v = C.gates[v]'hv :: C.gates.drop (v + 1) :=
      List.drop_eq_getElem_cons hv
    rw [← hd]; exact ht.symm
  unfold evalWire evalList
  conv_lhs => rw [hsplit, evalFlatGates_append]
  have hlen : (evalFlatGates [] (C.gates.take v)).length = v := by
    simp [Nat.min_eq_left (Nat.le_of_lt hv)]
  simpa [hlen] using
    evalFlatGates_head_getD (C.gates[v]'hv) (C.gates.drop (v + 1)) (evalFlatGates [] (C.gates.take v))

/-- Unfolding lemma for `evalWire` when gate `v` is `.const c`. -/
theorem evalWire_const {F : Type*} [Semiring F] {n : Nat}
    (C : NCArithDAG F n) {v : Nat} (c : F) (hg : C.gates[v]? = some (.const c)) :
    C.evalWire v = ncConst c := by
  have hv : v < C.gates.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hg; cases hg
  have hget : C.gates[v]'hv = .const c := by
    rw [List.getElem?_eq_getElem hv] at hg; exact Option.some.inj hg
  rw [C.evalWire_eq_evalStep hv, hget]; rfl

/-- Unfolding lemma for `evalWire` when gate `v` is `.var i`. -/
theorem evalWire_var {F : Type*} [Semiring F] {n : Nat}
    (C : NCArithDAG F n) {v : Nat} (i : Fin n) (hg : C.gates[v]? = some (.var i)) :
    C.evalWire v = ncVar F i := by
  have hv : v < C.gates.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hg; cases hg
  have hget : C.gates[v]'hv = .var i := by
    rw [List.getElem?_eq_getElem hv] at hg; exact Option.some.inj hg
  rw [C.evalWire_eq_evalStep hv, hget]; rfl

/-- Unfolding lemma for `evalWire` when gate `v` is `.add a b` in a well-formed DAG. -/
theorem evalWire_add {F : Type*} [Semiring F] {n : Nat}
    (C : NCArithDAG F n) (hWF : C.WellFormed = true) {v a b : Nat}
    (hg : C.gates[v]? = some (.add a b)) :
    C.evalWire v = C.evalWire a + C.evalWire b := by
  have hv : v < C.gates.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hg; cases hg
  have hval := flatGatesValid_at C.gates 0 v hWF hv (.add a b) hg
  simp only [NCFlatGate.valid, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hval
  have hget : C.gates[v]'hv = .add a b := by
    rw [List.getElem?_eq_getElem hv] at hg; exact Option.some.inj hg
  rw [C.evalWire_eq_evalStep hv, hget, NCFlatGate.evalStep]
  have ha_len : a < (C.gates.take v).length := by simp; omega
  have hb_len : b < (C.gates.take v).length := by simp; omega
  have ha : (evalFlatGates [] (C.gates.take v)).getD a 0 = C.evalWire a := by
    have hsplit : C.gates = C.gates.take v ++ C.gates.drop v := (List.take_append_drop v C.gates).symm
    unfold evalWire evalList
    conv_rhs => rw [hsplit, evalFlatGates_append]
    rw [evalFlatGates_prefix_getD (C.gates.drop v) _ (by simpa using ha_len)]
  have hb : (evalFlatGates [] (C.gates.take v)).getD b 0 = C.evalWire b := by
    have hsplit : C.gates = C.gates.take v ++ C.gates.drop v := (List.take_append_drop v C.gates).symm
    unfold evalWire evalList
    conv_rhs => rw [hsplit, evalFlatGates_append]
    rw [evalFlatGates_prefix_getD (C.gates.drop v) _ (by simpa using hb_len)]
  rw [ha, hb]

/-- Unfolding lemma for `evalWire` when gate `v` is `.mul a b` in a well-formed DAG. -/
theorem evalWire_mul {F : Type*} [Semiring F] {n : Nat}
    (C : NCArithDAG F n) (hWF : C.WellFormed = true) {v a b : Nat}
    (hg : C.gates[v]? = some (.mul a b)) :
    C.evalWire v = C.evalWire a * C.evalWire b := by
  have hv : v < C.gates.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hg; cases hg
  have hval := flatGatesValid_at C.gates 0 v hWF hv (.mul a b) hg
  simp only [NCFlatGate.valid, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hval
  have hget : C.gates[v]'hv = .mul a b := by
    rw [List.getElem?_eq_getElem hv] at hg; exact Option.some.inj hg
  rw [C.evalWire_eq_evalStep hv, hget, NCFlatGate.evalStep]
  have ha_len : a < (C.gates.take v).length := by simp; omega
  have hb_len : b < (C.gates.take v).length := by simp; omega
  have ha : (evalFlatGates [] (C.gates.take v)).getD a 0 = C.evalWire a := by
    have hsplit : C.gates = C.gates.take v ++ C.gates.drop v := (List.take_append_drop v C.gates).symm
    unfold evalWire evalList
    conv_rhs => rw [hsplit, evalFlatGates_append]
    rw [evalFlatGates_prefix_getD (C.gates.drop v) _ (by simpa using ha_len)]
  have hb : (evalFlatGates [] (C.gates.take v)).getD b 0 = C.evalWire b := by
    have hsplit : C.gates = C.gates.take v ++ C.gates.drop v := (List.take_append_drop v C.gates).symm
    unfold evalWire evalList
    conv_rhs => rw [hsplit, evalFlatGates_append]
    rw [evalFlatGates_prefix_getD (C.gates.drop v) _ (by simpa using hb_len)]
  rw [ha, hb]

/-- Number of non-input (`+` and `×`) gates in `C` (the Chatterjee–Hrubeš total circuit size). -/
def nonInputSize {F : Type*} {n : Nat} (C : NCArithDAG F n) : Nat :=
  (C.gates.filter NCFlatGate.isNonInput).length

/-- Predicate asserting `f : NCPoly F n` is a constant polynomial `c · 1`. -/
def IsConstNCPoly {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) : Prop :=
  ∃ c : F, f = ncConst c

/-- Characterization of `IsConstNCPoly f` by vanishing on all nonempty words. -/
theorem isConstNCPoly_iff_forall_ne_nil {F : Type*} [Semiring F] {n : Nat}
    (f : NCPoly F n) :
    IsConstNCPoly f ↔ ∀ w : List (Fin n), w ≠ [] → ncCoeff w f = 0 := by
  constructor
  · rintro ⟨c, rfl⟩ w hw
    simp [hw]
  · intro h
    refine ⟨ncCoeff [] f, ncCoeff_ext fun w => ?_⟩
    by_cases hw : w = []
    · subst hw; simp
    · simp [hw, h w hw]

/-- `ncConst c` is constant. -/
theorem isConstNCPoly_ncConst {F : Type*} [Semiring F] {n : Nat} (c : F) :
    IsConstNCPoly (ncConst (n := n) c) :=
  ⟨c, rfl⟩

/-- `0` is constant. -/
theorem isConstNCPoly_zero {F : Type*} [Semiring F] {n : Nat} :
    IsConstNCPoly (0 : NCPoly F n) :=
  ⟨0, ncCoeff_ext fun w => by simp⟩

/-- `ncVar F i` is not constant (`1 ≠ 0` in a nontrivial semiring). -/
theorem not_isConstNCPoly_ncVar {F : Type*} [Semiring F] [Nontrivial F] {n : Nat}
    (i : Fin n) : ¬ IsConstNCPoly (ncVar F i) := by
  intro ⟨c, hc⟩
  have h := congrArg (ncCoeff [i]) hc
  simp at h

/-- Gate `v` is a non-scalar multiplication gate: `C.gates[v]? = some (.mul a b)` with both
inputs computing non-constant polynomials. -/
def isNonScalarAt {F : Type*} [Semiring F] {n : Nat}
    (C : NCArithDAG F n) (v : Nat) : Prop :=
  ∃ a b : Nat, C.gates[v]? = some (.mul a b) ∧
    ¬ IsConstNCPoly (C.evalWire a) ∧ ¬ IsConstNCPoly (C.evalWire b)

/-- Non-scalar size `s_×` of `C`: the number of non-scalar multiplication gates. -/
noncomputable def nonScalarSize {F : Type*} [Semiring F] {n : Nat}
    (C : NCArithDAG F n) : Nat := by
  classical
  exact ((List.range C.gates.length).filter (fun v => decide (C.isNonScalarAt v))).length

/-- Non-scalar size never exceeds non-input size. -/
theorem nonScalarSize_le_nonInputSize {F : Type*} [Semiring F] {n : Nat}
    (C : NCArithDAG F n) : C.nonScalarSize ≤ C.nonInputSize := by
  classical
  unfold nonScalarSize nonInputSize
  have hsub :
      ((List.range C.gates.length).filter (fun v => decide (C.isNonScalarAt v))).length ≤
      ((List.range C.gates.length).filter
        (fun v => (C.gates[v]?.map NCFlatGate.isNonInput).getD false)).length := by
    have hnodup : (List.range C.gates.length).Nodup := List.nodup_range
    have h1 : ((List.range C.gates.length).filter (fun v => decide (C.isNonScalarAt v))).Nodup :=
      hnodup.filter _
    have h2 : ((List.range C.gates.length).filter
        (fun v => (C.gates[v]?.map NCFlatGate.isNonInput).getD false)).Nodup :=
      hnodup.filter _
    rw [← List.toFinset_card_of_nodup h1, ← List.toFinset_card_of_nodup h2]
    refine Finset.card_le_card fun v hv => ?_
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hv ⊢
    rcases hv with ⟨hvlt, a, b, hg, _, _⟩
    exact ⟨hvlt, by simp [hg, NCFlatGate.isNonInput]⟩
  have heq :
      ((List.range C.gates.length).filter
        (fun v => (C.gates[v]?.map NCFlatGate.isNonInput).getD false)).length =
      (C.gates.filter NCFlatGate.isNonInput).length := by
      have hlen : ∀ (gs : List (NCFlatGate F n)),
          (gs.filter NCFlatGate.isNonInput).length =
          ((List.range gs.length).filter
            (fun v => (gs[v]?.map NCFlatGate.isNonInput).getD false)).length := by
        intro gs
        induction gs with
        | nil => simp
        | cons g gs ih =>
            rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_cons]
            simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some,
              List.filter_map, Function.comp_def, List.getElem?_cons_succ]
            cases hni : g.isNonInput <;> simp [ih, List.length_map]
      exact (hlen C.gates).symm
  omega

/-- `C` computes polynomial `f` if some wire in `C` evaluates to `f` (not necessarily the last). -/
def Computes {F : Type*} [Semiring F] {n : Nat}
    (C : NCArithDAG F n) (f : NCPoly F n) : Prop :=
  ∃ v : Nat, v < C.gates.length ∧ C.evalWire v = f

/-- `C` simultaneously computes every polynomial in family `S : ι → NCPoly F n`. -/
def ComputesFamily {F : Type*} [Semiring F] {n : Nat} {ι : Type*}
    (C : NCArithDAG F n) (S : ι → NCPoly F n) : Prop :=
  ∀ i : ι, C.Computes (S i)

/-- Convert an `HWYNCStructureAndTensorDecompCore.NCCircuit F n` to an `NCArithDAG F n`. -/
def ofNCCircuit {F : Type*} {n : Nat} (C : NCCircuit F n) : NCArithDAG F n where
  gates := List.ofFn fun v : Fin C.size => NCFlatGate.ofNCGate (C.gate v)

/-- Helper: `flatGatesValid k l = true` whenever every entry `l[j]` is valid at `k + j`. -/
private theorem flatGatesValid_of_forall {F : Type*} {n : Nat} :
    ∀ (k : Nat) (l : List (NCFlatGate F n)),
      (∀ (j : Nat) (hj : j < l.length), (l[j]'hj).valid (k + j) = true) →
      flatGatesValid k l = true
  | _, [], _ => rfl
  | k, g :: gs, h => by
      simp only [flatGatesValid, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · have h0 := h 0 (by simp)
        simpa using h0
      · refine flatGatesValid_of_forall (k + 1) gs fun j hj => ?_
        have hj' := h (j + 1) (by simp only [List.length_cons]; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hj'

/-- `ofNCCircuit C` is always well-formed. -/
theorem ofNCCircuit_wellFormed {F : Type*} {n : Nat} (C : NCCircuit F n) :
    (ofNCCircuit C).WellFormed = true := by
  unfold WellFormed
  refine flatGatesValid_of_forall 0 (ofNCCircuit C).gates fun j hj => ?_
  have hj' : j < C.size := by simpa [ofNCCircuit] using hj
  simp only [ofNCCircuit, List.getElem_ofFn, Nat.zero_add]
  cases C.gate ⟨j, hj'⟩ with
  | const _ => rfl
  | var _ => rfl
  | add a b =>
      simp only [NCFlatGate.ofNCGate, NCFlatGate.valid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨a.isLt, b.isLt⟩
  | mul a b =>
      simp only [NCFlatGate.ofNCGate, NCFlatGate.valid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨a.isLt, b.isLt⟩

/-- Wire evaluation of `ofNCCircuit C` agrees identically with `C.evalGate`. -/
theorem ofNCCircuit_evalWire {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) (v : Fin C.size) :
    (ofNCCircuit C).evalWire v.val = C.evalGate v := by
  have hWF := ofNCCircuit_wellFormed C
  rcases v with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
      have hg : (ofNCCircuit C).gates[k]? = some (NCFlatGate.ofNCGate (C.gate ⟨k, hk⟩)) := by
        simp [ofNCCircuit, hk]
      cases hcg : C.gate ⟨k, hk⟩ with
      | const c =>
          rw [hcg, NCFlatGate.ofNCGate] at hg
          rw [(ofNCCircuit C).evalWire_const c hg, C.evalGate_const ⟨k, hk⟩ c hcg]
      | var i =>
          rw [hcg, NCFlatGate.ofNCGate] at hg
          rw [(ofNCCircuit C).evalWire_var i hg, C.evalGate_var ⟨k, hk⟩ i hcg]
      | add a b =>
          rw [hcg, NCFlatGate.ofNCGate] at hg
          rw [(ofNCCircuit C).evalWire_add hWF hg, C.evalGate_add ⟨k, hk⟩ a b hcg]
          exact congrArg₂ (· + ·)
            (ih a.val a.isLt (Nat.lt_trans a.isLt hk))
            (ih b.val b.isLt (Nat.lt_trans b.isLt hk))
      | mul a b =>
          rw [hcg, NCFlatGate.ofNCGate] at hg
          rw [(ofNCCircuit C).evalWire_mul hWF hg, C.evalGate_mul ⟨k, hk⟩ a b hcg]
          exact congrArg₂ (· * ·)
            (ih a.val a.isLt (Nat.lt_trans a.isLt hk))
            (ih b.val b.isLt (Nat.lt_trans b.isLt hk))

/-- `ofNCCircuit C` computes `C.evalOut`. -/
theorem ofNCCircuit_computes_evalOut {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) : (ofNCCircuit C).Computes C.evalOut :=
  ⟨C.out.val, by simp [ofNCCircuit], ofNCCircuit_evalWire C C.out⟩

/-- Non-input gate count of an `HWYNCStructureAndTensorDecompCore.NCCircuit`. -/
def ncCircuitNonInputSize {F : Type*} {n : Nat} (C : NCCircuit F n) : Nat :=
  (ofNCCircuit C).nonInputSize

/-- Non-scalar multiplication gate count of an `HWYNCStructureAndTensorDecompCore.NCCircuit`. -/
noncomputable def ncCircuitNonScalarSize {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) : Nat :=
  (ofNCCircuit C).nonScalarSize

/-- `ncCircuitNonScalarSize C ≤ ncCircuitNonInputSize C ≤ C.size`. -/
theorem ncCircuitNonScalarSize_le_size {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) :
    ncCircuitNonScalarSize C ≤ ncCircuitNonInputSize C ∧ ncCircuitNonInputSize C ≤ C.size := by
  refine ⟨(ofNCCircuit C).nonScalarSize_le_nonInputSize, ?_⟩
  unfold ncCircuitNonInputSize nonInputSize ofNCCircuit
  calc
    ((List.ofFn fun v : Fin C.size => NCFlatGate.ofNCGate (C.gate v)).filter
        NCFlatGate.isNonInput).length
      ≤ (List.ofFn fun v : Fin C.size => NCFlatGate.ofNCGate (C.gate v)).length :=
          List.length_filter_le _ _
    _ = C.size := by simp

/-- Convert a valid `NCFlatGate F n` at index `idx` to an `NCGate F n idx`. -/
def toNCGate_of_valid {F : Type*} {n idx : Nat} :
    (g : NCFlatGate F n) → g.valid idx = true → NCGate F n idx
  | .const c, _ => .const c
  | .var i, _ => .var i
  | .add a b, h =>
      have hab : a < idx ∧ b < idx := by simpa [NCFlatGate.valid] using h
      .add ⟨a, hab.1⟩ ⟨b, hab.2⟩
  | .mul a b, h =>
      have hab : a < idx ∧ b < idx := by simpa [NCFlatGate.valid] using h
      .mul ⟨a, hab.1⟩ ⟨b, hab.2⟩

/-- Helper: `toNCGate_of_valid` respects gate equality cleanly without dependent casts. -/
private theorem toNCGate_eq_of_eq {F : Type*} {n idx : Nat}
    {g₁ g₂ : NCFlatGate F n} (heq : g₁ = g₂)
    {h1 : g₁.valid idx = true} {h2 : g₂.valid idx = true} :
    toNCGate_of_valid g₁ h1 = toNCGate_of_valid g₂ h2 := by
  subst heq; rfl

/-- Helper: every gate `C.gates[k]` in a well-formed DAG satisfies `valid k = true`. -/
private theorem dag_valid_at {F : Type*} {n : Nat} (C : NCArithDAG F n)
    (hWF : C.WellFormed = true) (k : Nat) (hk : k < C.gates.length) :
    (C.gates[k]'hk).valid k = true := by
  have h := flatGatesValid_at C.gates 0 k hWF hk (C.gates[k]'hk) (List.getElem?_eq_getElem hk)
  rwa [Nat.zero_add] at h

/-- Convert a well-formed `NCArithDAG` with designated output wire `out < C.gates.length` back to
a live `HWYNCStructureAndTensorDecompCore.NCCircuit F n`. -/
def toNCCircuit {F : Type*} {n : Nat} (C : NCArithDAG F n) (hWF : C.WellFormed = true)
    (out : Nat) (hout : out < C.gates.length) : NCCircuit F n where
  size := C.gates.length
  gate v := toNCGate_of_valid (C.gates[v.val]'v.isLt) (dag_valid_at C hWF v.val v.isLt)
  out := ⟨out, hout⟩

/-- `toNCCircuit` evaluates every gate identically to `C.evalWire`. -/
theorem toNCCircuit_evalGate {F : Type*} [Semiring F] {n : Nat}
    (C : NCArithDAG F n) (hWF : C.WellFormed = true)
    (out : Nat) (hout : out < C.gates.length) (v : Fin (C.toNCCircuit hWF out hout).size) :
    (C.toNCCircuit hWF out hout).evalGate v = C.evalWire v.val := by
  rcases v with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
      have hkC : k < C.gates.length := hk
      have hval0 := dag_valid_at C hWF k hkC
      have hgate_base : (C.toNCCircuit hWF out hout).gate ⟨k, hk⟩ =
          toNCGate_of_valid (C.gates[k]'hkC) hval0 := rfl
      cases hcg : C.gates[k]'hkC with
      | const c =>
          have h1 : (C.toNCCircuit hWF out hout).gate ⟨k, hk⟩ = .const c :=
            hgate_base.trans (@toNCGate_eq_of_eq F n k _ (.const c) hcg hval0 rfl)
          rw [(C.toNCCircuit hWF out hout).evalGate_const ⟨k, hk⟩ c h1,
            C.evalWire_const c (by rw [List.getElem?_eq_getElem hkC, hcg])]
      | var i =>
          have h1 : (C.toNCCircuit hWF out hout).gate ⟨k, hk⟩ = .var i :=
            hgate_base.trans (@toNCGate_eq_of_eq F n k _ (.var i) hcg hval0 rfl)
          rw [(C.toNCCircuit hWF out hout).evalGate_var ⟨k, hk⟩ i h1,
            C.evalWire_var i (by rw [List.getElem?_eq_getElem hkC, hcg])]
      | add a b =>
          have hval : (NCFlatGate.add (F := F) (n := n) a b).valid k = true := by
            simpa [hcg] using hval0
          have hab : a < k ∧ b < k := by simpa [NCFlatGate.valid] using hval
          have h1 : (C.toNCCircuit hWF out hout).gate ⟨k, hk⟩ =
              .add ⟨a, hab.1⟩ ⟨b, hab.2⟩ :=
            hgate_base.trans (@toNCGate_eq_of_eq F n k _ (.add a b) hcg hval0 hval)
          rw [(C.toNCCircuit hWF out hout).evalGate_add ⟨k, hk⟩ ⟨a, hab.1⟩ ⟨b, hab.2⟩ h1,
            C.evalWire_add hWF (by rw [List.getElem?_eq_getElem hkC, hcg])]
          exact congrArg₂ (· + ·)
            (ih a hab.1 (Nat.lt_trans hab.1 hk))
            (ih b hab.2 (Nat.lt_trans hab.2 hk))
      | mul a b =>
          have hval : (NCFlatGate.mul (F := F) (n := n) a b).valid k = true := by
            simpa [hcg] using hval0
          have hab : a < k ∧ b < k := by simpa [NCFlatGate.valid] using hval
          have h1 : (C.toNCCircuit hWF out hout).gate ⟨k, hk⟩ =
              .mul ⟨a, hab.1⟩ ⟨b, hab.2⟩ :=
            hgate_base.trans (@toNCGate_eq_of_eq F n k _ (.mul a b) hcg hval0 hval)
          rw [(C.toNCCircuit hWF out hout).evalGate_mul ⟨k, hk⟩ ⟨a, hab.1⟩ ⟨b, hab.2⟩ h1,
            C.evalWire_mul hWF (by rw [List.getElem?_eq_getElem hkC, hcg])]
          exact congrArg₂ (· * ·)
            (ih a hab.1 (Nat.lt_trans hab.1 hk))
            (ih b hab.2 (Nat.lt_trans hab.2 hk))

/-- `toNCCircuit` computes `C.evalWire out` at its output gate. -/
theorem toNCCircuit_evalOut {F : Type*} [Semiring F] {n : Nat}
    (C : NCArithDAG F n) (hWF : C.WellFormed = true)
    (out : Nat) (hout : out < C.gates.length) :
    (C.toNCCircuit hWF out hout).evalOut = C.evalWire out := by
  unfold NCCircuit.evalOut
  exact C.toNCCircuit_evalGate hWF out hout (C.toNCCircuit hWF out hout).out

/-- Helper: `NCFlatGate.ofNCGate` is a left inverse to `toNCGate_of_valid`. -/
private theorem ofNCGate_toNCGate_of_valid {F : Type*} {n idx : Nat}
    (g : NCFlatGate F n) (hv : g.valid idx = true) :
    NCFlatGate.ofNCGate (toNCGate_of_valid g hv) = g := by
  cases g <;> simp [toNCGate_of_valid, NCFlatGate.ofNCGate]

/-- `ofNCCircuit (C.toNCCircuit hWF out hout)` has the exact same gate list as `C`. -/
theorem ofNCCircuit_toNCCircuit_gates {F : Type*} {n : Nat}
    (C : NCArithDAG F n) (hWF : C.WellFormed = true)
    (out : Nat) (hout : out < C.gates.length) :
    (ofNCCircuit (C.toNCCircuit hWF out hout)).gates = C.gates := by
  apply List.ext_getElem
  · simp [ofNCCircuit, toNCCircuit]
  · intro i h1 h2
    simp only [ofNCCircuit, List.getElem_ofFn, toNCCircuit]
    exact ofNCGate_toNCGate_of_valid _ _

/-- `toNCCircuit` preserves `nonInputSize` and `nonScalarSize` identically. -/
theorem toNCCircuit_sizes {F : Type*} [Semiring F] {n : Nat}
    (C : NCArithDAG F n) (hWF : C.WellFormed = true)
    (out : Nat) (hout : out < C.gates.length) :
    ncCircuitNonInputSize (C.toNCCircuit hWF out hout) = C.nonInputSize ∧
    ncCircuitNonScalarSize (C.toNCCircuit hWF out hout) = C.nonScalarSize := by
  have heq : ofNCCircuit (C.toNCCircuit hWF out hout) = C := by
    cases C
    exact congrArg NCArithDAG.mk (ofNCCircuit_toNCCircuit_gates _ hWF out hout)
  exact ⟨by unfold ncCircuitNonInputSize; rw [heq],
    by unfold ncCircuitNonScalarSize; rw [heq]⟩

end NCArithDAG

/-! ## Section 2: Weighted Homogeneity (`IsWHomog`) & Zero-Gate Syntactic Normalization -/

/-- Weighted degree `∑ w(i)` of a word `u : List (Fin n)` under weight vector `w : Fin n → Nat`. -/
def ncWordWeight {n : Nat} (w : Fin n → Nat) (u : List (Fin n)) : Nat :=
  (u.map w).sum

/-- Empty word has weight `0`. -/
@[simp] theorem ncWordWeight_nil {n : Nat} (w : Fin n → Nat) :
    ncWordWeight w [] = 0 := rfl

/-- Singleton word `[i]` has weight `w i`. -/
@[simp] theorem ncWordWeight_singleton {n : Nat} (w : Fin n → Nat) (i : Fin n) :
    ncWordWeight w [i] = w i := by simp [ncWordWeight]

/-- Prepending a variable `a` adds `w a` to `ncWordWeight`. -/
@[simp] theorem ncWordWeight_cons {n : Nat} (w : Fin n → Nat) (a : Fin n) (u : List (Fin n)) :
    ncWordWeight w (a :: u) = w a + ncWordWeight w u := rfl

/-- Constant zero polynomial `ncConst 0` equals `0`. -/
@[simp] theorem ncConst_zero {F : Type*} [Semiring F] {n : Nat} :
    ncConst (n := n) (0 : F) = 0 :=
  ncCoeff_ext fun u => by simp [ncCoeff_ncConst]

/-- Constant unit polynomial `ncConst 1` equals `1`. -/
@[simp] theorem ncConst_one {F : Type*} [Semiring F] {n : Nat} :
    ncConst (n := n) (1 : F) = 1 := by
  rw [ncConst, ncMonomial, MonoidAlgebra.one_def]
  rfl

/-- Word coefficient of `1` in `NCPoly F n`. -/
@[simp] theorem ncCoeff_one {F : Type*} [Semiring F] {n : Nat} (u : List (Fin n)) :
    ncCoeff u (1 : NCPoly F n) = if u = [] then 1 else 0 := by
  rw [← ncConst_one, ncCoeff_ncConst]

/-- Weight of `u ++ v` is `ncWordWeight w u + ncWordWeight w v`. -/
@[simp] theorem ncWordWeight_append {n : Nat} (w : Fin n → Nat) (u v : List (Fin n)) :
    ncWordWeight w (u ++ v) = ncWordWeight w u + ncWordWeight w v := by
  simp [ncWordWeight]

/-- Under unit weights `fun _ => 1`, `ncWordWeight` equals `u.length`. -/
@[simp] theorem ncWordWeight_ones {n : Nat} (u : List (Fin n)) :
    ncWordWeight (fun _ => 1) u = u.length := by
  induction u with
  | nil => rfl
  | cons a t ih => simp [ncWordWeight] at ih ⊢; omega

/-- When every weight is positive (`∀ i, 0 < w i`), `ncWordWeight w u = 0 ↔ u = []`. -/
theorem ncWordWeight_eq_zero_iff {n : Nat} {w : Fin n → Nat} (hw : ∀ i, 0 < w i)
    (u : List (Fin n)) : ncWordWeight w u = 0 ↔ u = [] := by
  cases u with
  | nil => simp
  | cons a t =>
      have ha : 0 < w a := hw a
      simp [ncWordWeight]; omega

/-- A non-commutative polynomial `f` is `w`-homogeneous of weight `d` if every word with
nonzero coefficient in `f` has `w`-weight `d`. -/
def IsWHomogDeg {F : Type*} [Semiring F] {n : Nat}
    (w : Fin n → Nat) (d : Nat) (f : NCPoly F n) : Prop :=
  ∀ u : List (Fin n), ncCoeff u f ≠ 0 → ncWordWeight w u = d

/-- `IsWHomogDeg (fun _ => 1) d f ↔ IsHomogNCPoly d f`. -/
theorem isWHomogDeg_ones_iff {F : Type*} [Semiring F] {n : Nat} (d : Nat) (f : NCPoly F n) :
    IsWHomogDeg (fun _ => 1) d f ↔ IsHomogNCPoly d f := by
  simp [IsWHomogDeg, IsHomogNCPoly]

/-- `f` is `w`-homogeneous if it is `w`-homogeneous of some weight `d`. -/
def IsWHomog {F : Type*} [Semiring F] {n : Nat} (w : Fin n → Nat) (f : NCPoly F n) : Prop :=
  ∃ d : Nat, IsWHomogDeg w d f

/-- `0` is `w`-homogeneous of every weight `d`. -/
theorem isWHomogDeg_zero {F : Type*} [Semiring F] {n : Nat} (w : Fin n → Nat) (d : Nat) :
    IsWHomogDeg w d (0 : NCPoly F n) := by
  intro u hu; simp at hu

/-- `ncConst c` is `w`-homogeneous of weight `0`. -/
theorem isWHomogDeg_ncConst {F : Type*} [Semiring F] {n : Nat} (w : Fin n → Nat) (c : F) :
    IsWHomogDeg w 0 (ncConst c) := by
  intro u hu
  rw [ncCoeff_ncConst] at hu
  split_ifs at hu with h
  · simp [h]
  · exact absurd rfl hu

/-- `ncVar F i` is `w`-homogeneous of weight `w i`. -/
theorem isWHomogDeg_ncVar {F : Type*} [Semiring F] {n : Nat} (w : Fin n → Nat) (i : Fin n) :
    IsWHomogDeg w (w i) (ncVar F i) := by
  intro u hu
  rw [ncCoeff_ncVar] at hu
  split_ifs at hu with h
  · simp [h]
  · exact absurd rfl hu

/-- Sum of two `w`-homogeneous polynomials of the same weight `d` has weight `d`. -/
theorem isWHomogDeg_add {F : Type*} [Semiring F] {n : Nat} {w : Fin n → Nat} {d : Nat}
    {f g : NCPoly F n} (hf : IsWHomogDeg w d f) (hg : IsWHomogDeg w d g) :
    IsWHomogDeg w d (f + g) := by
  intro u hu
  rw [ncCoeff_add] at hu
  by_contra hne
  have h1 : ncCoeff u f = 0 := by by_contra h; exact hne (hf u h)
  have h2 : ncCoeff u g = 0 := by by_contra h; exact hne (hg u h)
  rw [h1, h2, add_zero] at hu
  exact hu rfl

/-- Finite sum of `w`-homogeneous polynomials of weight `d` has weight `d`. -/
theorem isWHomogDeg_sum {F : Type*} [Semiring F] {n : Nat} {w : Fin n → Nat} {d : Nat}
    {ι : Type*} {s : Finset ι} {g : ι → NCPoly F n}
    (h : ∀ i ∈ s, IsWHomogDeg w d (g i)) :
    IsWHomogDeg w d (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isWHomogDeg_zero w d
  | insert x s hx ih =>
      rw [Finset.sum_insert hx]
      exact isWHomogDeg_add (h x (Finset.mem_insert_self x s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Scalar multiple of a `w`-homogeneous polynomial of weight `d` has weight `d`. -/
theorem isWHomogDeg_smul {F : Type*} [Semiring F] {n : Nat} {w : Fin n → Nat} {d : Nat}
    (c : F) {f : NCPoly F n} (hf : IsWHomogDeg w d f) :
    IsWHomogDeg w d (c • f) := by
  intro u hu; rw [ncCoeff_smul] at hu
  exact hf u fun h0 => by rw [h0, mul_zero] at hu; exact hu rfl

/-- Product of `w`-homogeneous polynomials of weights `d₁, d₂` has weight `d₁ + d₂`. -/
theorem isWHomogDeg_mul {F : Type*} [Semiring F] {n : Nat} {w : Fin n → Nat} {d₁ d₂ : Nat}
    {f g : NCPoly F n} (hf : IsWHomogDeg w d₁ f) (hg : IsWHomogDeg w d₂ g) :
    IsWHomogDeg w (d₁ + d₂) (f * g) := by
  intro u hu
  rw [ncCoeff_mul] at hu
  by_contra hne
  apply hu
  apply Finset.sum_eq_zero
  intro k _
  by_cases h1 : ncCoeff (u.take k.val) f = 0
  · simp [h1]
  · by_cases h2 : ncCoeff (u.drop k.val) g = 0
    · simp [h2]
    · exfalso
      have hw1 := hf (u.take k.val) h1
      have hw2 := hg (u.drop k.val) h2
      have hcat : ncWordWeight w u = ncWordWeight w (u.take k.val) + ncWordWeight w (u.drop k.val) := by
        rw [← ncWordWeight_append, List.take_append_drop]
      omega

/-- Any nonzero polynomial `f` has a word with nonzero coefficient. -/
theorem exists_ncCoeff_ne_zero {F : Type*} [Semiring F] {n : Nat}
    {f : NCPoly F n} (hf : f ≠ 0) : ∃ u : List (Fin n), ncCoeff u f ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hf (ncCoeff_ext fun u => by simpa using hall u)

/-- A nonzero `w`-homogeneous polynomial has a unique weight. -/
theorem isWHomogDeg_unique {F : Type*} [Semiring F] {n : Nat} {w : Fin n → Nat} {d₁ d₂ : Nat}
    {f : NCPoly F n} (hf0 : f ≠ 0) (h1 : IsWHomogDeg w d₁ f) (h2 : IsWHomogDeg w d₂ f) :
    d₁ = d₂ := by
  obtain ⟨u, hu⟩ := exists_ncCoeff_ne_zero hf0
  rw [← h1 u hu, ← h2 u hu]

/-- If `f₁, f₂` are nonzero and `w`-homogeneous and `f₁ + f₂` is `w`-homogeneous, then
`f₁` and `f₂` share the same weight (`d₁ = d₂`); if `f₁ + f₂ ≠ 0`, both equal `d`. -/
theorem isWHomogDeg_add_eq {F : Type*} [Semiring F] {n : Nat} {w : Fin n → Nat}
    {d₁ d₂ d : Nat} {f₁ f₂ : NCPoly F n}
    (h1 : IsWHomogDeg w d₁ f₁) (h2 : IsWHomogDeg w d₂ f₂) (hs : IsWHomogDeg w d (f₁ + f₂))
    (hf1 : f₁ ≠ 0) (hf2 : f₂ ≠ 0) (hfs : f₁ + f₂ ≠ 0) :
    d₁ = d ∧ d₂ = d := by
  obtain ⟨u₁, hu₁⟩ := exists_ncCoeff_ne_zero hf1
  obtain ⟨u₂, hu₂⟩ := exists_ncCoeff_ne_zero hf2
  by_cases hd : d₁ = d₂
  · subst hd
    have hdeq : d₁ = d := isWHomogDeg_unique hfs (isWHomogDeg_add h1 h2) hs
    exact ⟨hdeq, hdeq⟩
  · exfalso
    have h2z : ncCoeff u₁ f₂ = 0 := by
      by_contra h
      exact hd ((h1 u₁ hu₁).symm.trans (h2 u₁ h))
    have hs1 : ncCoeff u₁ (f₁ + f₂) ≠ 0 := by
      rw [ncCoeff_add, h2z, add_zero]; exact hu₁
    have h1z : ncCoeff u₂ f₁ = 0 := by
      by_contra h
      exact hd ((h1 u₂ h).symm.trans (h2 u₂ hu₂))
    have hs2 : ncCoeff u₂ (f₁ + f₂) ≠ 0 := by
      rw [ncCoeff_add, h1z, zero_add]; exact hu₂
    exact hd ((h1 u₁ hu₁).symm.trans ((hs u₁ hs1).trans ((hs u₂ hs2).symm.trans (h2 u₂ hu₂))))

/-- When all weights are positive (`∀ i, 0 < w i`), `IsWHomogDeg w 0 f ↔ IsConstNCPoly f`. -/
theorem isWHomogDeg_zero_iff_isConst {F : Type*} [Semiring F] {n : Nat} {w : Fin n → Nat}
    (hw : ∀ i, 0 < w i) (f : NCPoly F n) :
    IsWHomogDeg w 0 f ↔ NCArithDAG.IsConstNCPoly f := by
  rw [NCArithDAG.isConstNCPoly_iff_forall_ne_nil]
  constructor
  · intro h u hu
    by_contra hne
    exact hu ((ncWordWeight_eq_zero_iff hw u).mp (h u hne))
  · intro h u hu
    have hu0 : u = [] := by
      by_contra hne
      exact hu (h u hne)
    simp [hu0]

/-- Any non-constant `w`-homogeneous polynomial over positive weights has zero constant term. -/
theorem isWHomog_coeff_nil_eq_zero {F : Type*} [Semiring F] {n : Nat} {w : Fin n → Nat}
    (hw : ∀ i, 0 < w i) {f : NCPoly F n} (hf : IsWHomog w f)
    (hnc : ¬ NCArithDAG.IsConstNCPoly f) :
    ncCoeff [] f = 0 := by
  obtain ⟨d, hd⟩ := hf
  have hd0 : d ≠ 0 := by
    intro h0; subst h0
    exact hnc ((isWHomogDeg_zero_iff_isConst hw f).mp hd)
  by_contra hnil
  exact hd0 ((hd [] hnil).symm.trans (ncWordWeight_nil w))

/-- Product of two nonzero `w`-homogeneous polynomials with nonzero product preserves weight sum. -/
theorem isWHomogDeg_mul_eq {F : Type*} [Semiring F] {n : Nat} {w : Fin n → Nat}
    {d₁ d₂ d : Nat} {f₁ f₂ : NCPoly F n}
    (h1 : IsWHomogDeg w d₁ f₁) (h2 : IsWHomogDeg w d₂ f₂) (hm : IsWHomogDeg w d (f₁ * f₂))
    (hmne : f₁ * f₂ ≠ 0) :
    d₁ + d₂ = d :=
  isWHomogDeg_unique hmne (isWHomogDeg_mul h1 h2) hm

/-- Semantically `w`-homogeneous circuit: every wire computes a `w`-homogeneous polynomial. -/
def NCArithDAG.IsWHomogCircuit {F : Type*} [Semiring F] {n : Nat}
    (w : Fin n → Nat) (C : NCArithDAG F n) : Prop :=
  ∀ v : Nat, v < C.gates.length → IsWHomog w (C.evalWire v)

/-- Standard semantically homogeneous circuit (`w = fun _ => 1`). -/
def NCArithDAG.IsHomogCircuit {F : Type*} [Semiring F] {n : Nat}
    (C : NCArithDAG F n) : Prop :=
  C.IsWHomogCircuit (fun _ => 1)

/-- Live `HWYNCStructureAndTensorDecompCore.HomogNCCircuit` yields a semantically homogeneous
`NCArithDAG`. -/
theorem ofNCCircuit_homog_isHomogCircuit {F : Type*} [Semiring F] {n d : Nat}
    (C : HomogNCCircuit F n d) : (NCArithDAG.ofNCCircuit C.toNCCircuit).IsHomogCircuit := by
  intro v hv
  have hv' : v < C.size := by simpa [NCArithDAG.ofNCCircuit] using hv
  refine ⟨C.deg ⟨v, hv'⟩, ?_⟩
  rw [isWHomogDeg_ones_iff, NCArithDAG.ofNCCircuit_evalWire C.toNCCircuit ⟨v, hv'⟩]
  exact C.evalGate_isHomog ⟨v, hv'⟩

/-- Syntactically `w`-homogeneous non-commutative DAG circuit: every wire carries an explicit
formal weight `wt.getD v 0`, with `.const 0` allowed at any weight and all other gates obeying
exact weight consistency. -/
structure SyntacticWHomogDAG (F : Type*) [Semiring F] (n : Nat) (w : Fin n → Nat) : Type _ where
  -- Underlying flat non-commutative arithmetic DAG.
  dag : NCArithDAG F n
  -- Explicit formal `w`-weight assigned to each wire.
  wt : List Nat
  -- Weight list matches gate count.
  wt_len : wt.length = dag.gates.length
  -- Underlying DAG is topologically well-formed.
  wf : dag.WellFormed = true
  -- Weight consistency at every gate `v`.
  wt_ok : ∀ (v : Nat) (hv : v < dag.gates.length),
    match dag.gates[v]'hv with
    | .const c => c = 0 ∨ wt.getD v 0 = 0
    | .var i => wt.getD v 0 = w i
    | .add a b => wt.getD a 0 = wt.getD v 0 ∧ wt.getD b 0 = wt.getD v 0
    | .mul a b => wt.getD a 0 + wt.getD b 0 = wt.getD v 0

namespace SyntacticWHomogDAG

/-- Every wire `v` of a `SyntacticWHomogDAG` computes a `w`-homogeneous polynomial of weight
`S.wt.getD v 0`. -/
theorem evalWire_isWHomogDeg {F : Type*} [Semiring F] {n : Nat} {w : Fin n → Nat}
    (S : SyntacticWHomogDAG F n w) :
    ∀ v : Nat, v < S.dag.gates.length → IsWHomogDeg w (S.wt.getD v 0) (S.dag.evalWire v) := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv
      have hok := S.wt_ok v hv
      have hg? : S.dag.gates[v]? = some (S.dag.gates[v]'hv) := List.getElem?_eq_getElem hv
      cases hcg : S.dag.gates[v]'hv with
      | const c =>
          rw [hcg] at hok hg?
          rw [S.dag.evalWire_const c hg?]
          rcases hok with rfl | hw0
          · have hz : ncConst (n := n) (0 : F) = 0 := ncCoeff_ext fun u => by simp
            rw [hz]; exact isWHomogDeg_zero w _
          · rw [hw0]; exact isWHomogDeg_ncConst w c
      | var i =>
          rw [hcg] at hok hg?
          rw [S.dag.evalWire_var i hg?, hok]
          exact isWHomogDeg_ncVar w i
      | add a b =>
          rw [hcg] at hok hg?
          have hval := flatGatesValid_at S.dag.gates 0 v S.wf hv (.add a b) hg?
          simp only [NCFlatGate.valid, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hval
          rw [S.dag.evalWire_add S.wf hg?]
          have ha := ih a hval.1 (Nat.lt_trans hval.1 hv)
          have hb := ih b hval.2 (Nat.lt_trans hval.2 hv)
          rw [hok.1] at ha; rw [hok.2] at hb
          exact isWHomogDeg_add ha hb
      | mul a b =>
          rw [hcg] at hok hg?
          have hval := flatGatesValid_at S.dag.gates 0 v S.wf hv (.mul a b) hg?
          simp only [NCFlatGate.valid, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hval
          rw [S.dag.evalWire_mul S.wf hg?]
          have ha := ih a hval.1 (Nat.lt_trans hval.1 hv)
          have hb := ih b hval.2 (Nat.lt_trans hval.2 hv)
          rw [← hok]
          exact isWHomogDeg_mul ha hb

/-- Every `SyntacticWHomogDAG` is semantically `w`-homogeneous. -/
theorem to_isWHomogCircuit {F : Type*} [Semiring F] {n : Nat} {w : Fin n → Nat}
    (S : SyntacticWHomogDAG F n w) : S.dag.IsWHomogCircuit w :=
  fun v hv => ⟨S.wt.getD v 0, S.evalWire_isWHomogDeg v hv⟩

end SyntacticWHomogDAG

private theorem list_getD_append_left {α : Type*} (l₁ l₂ : List α) {i : Nat}
    (hi : i < l₁.length) (d : α) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem list_getD_append_singleton {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  simp [List.getD_eq_getElem?_getD]

/-- Appending one valid gate `g` of weight `wg` to a `SyntacticWHomogDAG`. -/
private def appendGateSyn {F : Type*} [Semiring F] {n : Nat} {w : Fin n → Nat}
    (S : SyntacticWHomogDAG F n w) (g : NCFlatGate F n) (wg : Nat)
    (hval : g.valid S.dag.gates.length = true)
    (hok : match g with
      | .const c => c = 0 ∨ wg = 0
      | .var i => wg = w i
      | .add a b => S.wt.getD a 0 = wg ∧ S.wt.getD b 0 = wg
      | .mul a b => S.wt.getD a 0 + S.wt.getD b 0 = wg) :
    SyntacticWHomogDAG F n w where
  dag := ⟨S.dag.gates ++ [g]⟩
  wt := S.wt ++ [wg]
  wt_len := by simp [S.wt_len]
  wf := by
    have hSwf : flatGatesValid 0 S.dag.gates = true := S.wf
    unfold NCArithDAG.WellFormed
    rw [flatGatesValid_append, hSwf, Bool.true_and]
    simp [flatGatesValid, hval]
  wt_ok := by
    intro v hv
    simp only [List.length_append, List.length_cons, List.length_nil] at hv
    by_cases hlt : v < S.dag.gates.length
    · have hget : (S.dag.gates ++ [g])[v]'(by simp; omega) = S.dag.gates[v]'hlt :=
        List.getElem_append_left hlt
      have hwtv : (S.wt ++ [wg]).getD v 0 = S.wt.getD v 0 :=
        list_getD_append_left S.wt [wg] (S.wt_len ▸ hlt) 0
      have hold := S.wt_ok v hlt
      have hvg? : S.dag.gates[v]? = some (S.dag.gates[v]'hlt) := List.getElem?_eq_getElem hlt
      rw [hget, hwtv]
      cases hcg : S.dag.gates[v]'hlt with
      | const c => rw [hcg] at hold; exact hold
      | var i => rw [hcg] at hold; exact hold
      | add a b =>
          rw [hcg] at hold hvg?
          dsimp only at hold ⊢
          have hva := flatGatesValid_at S.dag.gates 0 v S.wf hlt (.add a b) hvg?
          simp only [NCFlatGate.valid, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hva
          rw [list_getD_append_left S.wt [wg] (by rw [S.wt_len]; omega) 0,
            list_getD_append_left S.wt [wg] (by rw [S.wt_len]; omega) 0]
          exact hold
      | mul a b =>
          rw [hcg] at hold hvg?
          dsimp only at hold ⊢
          have hva := flatGatesValid_at S.dag.gates 0 v S.wf hlt (.mul a b) hvg?
          simp only [NCFlatGate.valid, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hva
          rw [list_getD_append_left S.wt [wg] (by rw [S.wt_len]; omega) 0,
            list_getD_append_left S.wt [wg] (by rw [S.wt_len]; omega) 0]
          exact hold
    · have hveq : v = S.dag.gates.length := by omega
      subst hveq
      have hget : (S.dag.gates ++ [g])[S.dag.gates.length]'(by simp) = g := by simp
      have hwtv : (S.wt ++ [wg]).getD S.dag.gates.length 0 = wg := by
        simp [S.wt_len]
      rw [hget, hwtv]
      cases g with
      | const c => exact hok
      | var i => exact hok
      | add a b =>
          dsimp only at hok ⊢
          simp only [NCFlatGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
          rw [list_getD_append_left S.wt [wg] (S.wt_len ▸ hval.1) 0,
            list_getD_append_left S.wt [wg] (S.wt_len ▸ hval.2) 0]
          exact hok
      | mul a b =>
          dsimp only at hok ⊢
          simp only [NCFlatGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
          rw [list_getD_append_left S.wt [wg] (S.wt_len ▸ hval.1) 0,
            list_getD_append_left S.wt [wg] (S.wt_len ▸ hval.2) 0]
          exact hok

/-- Helper: appending one gate increases `nonInputSize` by `1` iff `g.isNonInput`. -/
theorem NCArithDAG.nonInputSize_append_singleton {F : Type*} {n : Nat}
    (C : NCArithDAG F n) (g : NCFlatGate F n) :
    (⟨C.gates ++ [g]⟩ : NCArithDAG F n).nonInputSize =
      C.nonInputSize + (if g.isNonInput then 1 else 0) := by
  unfold nonInputSize
  rw [List.filter_append, List.length_append]
  cases hg : g.isNonInput <;> simp [hg]

/-- Helper: appending a single gate to a well-formed DAG increases `nonScalarSize` by at most `1`,
and by `0` if `g` is not `.mul` or either input is constant. -/
theorem NCArithDAG.nonScalarSize_append_singleton {F : Type*} [Semiring F] {n : Nat}
    (C : NCArithDAG F n) (hWF : C.WellFormed = true) (g : NCFlatGate F n)
    (_hval : g.valid C.gates.length = true) :
    (⟨C.gates ++ [g]⟩ : NCArithDAG F n).nonScalarSize =
      C.nonScalarSize +
        (by classical exact if (⟨C.gates ++ [g]⟩ : NCArithDAG F n).isNonScalarAt C.gates.length
          then 1 else 0) := by
  classical
  let C' : NCArithDAG F n := ⟨C.gates ++ [g]⟩
  have hprefix : ∀ v : Nat, v < C.gates.length →
      (C'.isNonScalarAt v ↔ C.isNonScalarAt v) := by
    intro v hv
    have hg_eq : C'.gates[v]? = C.gates[v]? := List.getElem?_append_left hv
    constructor
    · rintro ⟨a, b, hgv, ha, hb⟩
      rw [hg_eq] at hgv
      have hva := flatGatesValid_at C.gates 0 v hWF hv (.mul a b) hgv
      simp only [NCFlatGate.valid, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hva
      rw [NCArithDAG.evalWire_append_left C.gates [g] (by omega)] at ha
      rw [NCArithDAG.evalWire_append_left C.gates [g] (by omega)] at hb
      exact ⟨a, b, hgv, ha, hb⟩
    · rintro ⟨a, b, hgv, ha, hb⟩
      have hva := flatGatesValid_at C.gates 0 v hWF hv (.mul a b) hgv
      simp only [NCFlatGate.valid, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hva
      refine ⟨a, b, ?_, ?_, ?_⟩
      · rwa [hg_eq]
      · rwa [NCArithDAG.evalWire_append_left C.gates [g] (by omega)]
      · rwa [NCArithDAG.evalWire_append_left C.gates [g] (by omega)]
  unfold nonScalarSize
  have hlen : C'.gates.length = C.gates.length + 1 := by simp [C']
  rw [hlen, List.range_succ, List.filter_append, List.length_append]
  congr 1
  have hcongr :
      (List.range C.gates.length).filter (fun v => decide (C'.isNonScalarAt v)) =
      (List.range C.gates.length).filter (fun v => decide (C.isNonScalarAt v)) := by
    refine List.filter_congr fun v hv => ?_
    simp only [List.mem_range] at hv
    simp [hprefix v hv]
  rw [hcongr]
  · by_cases hns : C'.isNonScalarAt C.gates.length <;> simp [C', hns]

/-- Convert any well-formed semantically `w`-homogeneous DAG into a `SyntacticWHomogDAG` with
zero-gate normalization (`evalWire v' = 0 → gates[v']? = some (.const 0)`), without increasing
`nonInputSize` or `nonScalarSize`. -/
theorem toSyntacticWHomogDAG {F : Type*} [Semiring F] {n : Nat} {w : Fin n → Nat}
    (C : NCArithDAG F n) (hWF : C.WellFormed = true) (hHom : C.IsWHomogCircuit w) :
    ∃ (S : SyntacticWHomogDAG F n w) (wireMap : Nat → Nat),
      S.dag.nonInputSize ≤ C.nonInputSize ∧
      S.dag.nonScalarSize ≤ C.nonScalarSize ∧
      (∀ v : Nat, v < C.gates.length →
        wireMap v < S.dag.gates.length ∧
        S.dag.evalWire (wireMap v) = C.evalWire v ∧
        (C.evalWire v = 0 → S.dag.gates[wireMap v]? = some (.const 0))) ∧
      (∀ v' : Nat, v' < S.dag.gates.length →
        S.dag.evalWire v' = 0 → S.dag.gates[v']? = some (.const 0)) := by
  classical
  let S0 : SyntacticWHomogDAG F n w :=
    { dag := ⟨[.const 0]⟩
      wt := [0]
      wt_len := rfl
      wf := rfl
      wt_ok := fun v hv => by
        have hv0 : v = 0 := by simp at hv; omega
        subst hv0; exact Or.inl rfl }
  have hpref : ∀ m : Nat, m ≤ C.gates.length →
      ∃ (S : SyntacticWHomogDAG F n w) (wireMap : Nat → Nat),
        0 < S.dag.gates.length ∧
        S.dag.gates[0]? = some (.const 0) ∧
        S.dag.nonInputSize ≤ (⟨C.gates.take m⟩ : NCArithDAG F n).nonInputSize ∧
        S.dag.nonScalarSize ≤ (⟨C.gates.take m⟩ : NCArithDAG F n).nonScalarSize ∧
        (∀ v : Nat, v < m →
          wireMap v < S.dag.gates.length ∧
          S.dag.evalWire (wireMap v) = C.evalWire v ∧
          (C.evalWire v = 0 → S.dag.gates[wireMap v]? = some (.const 0))) ∧
        (∀ v' : Nat, v' < S.dag.gates.length →
          S.dag.evalWire v' = 0 → S.dag.gates[v']? = some (.const 0)) := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨S0, fun _ => 0, by simp [S0], rfl,
          by simp [S0, NCArithDAG.nonInputSize, NCFlatGate.isNonInput],
          by simp [S0, NCArithDAG.nonScalarSize, NCArithDAG.isNonScalarAt],
          fun v hv => absurd hv (Nat.not_lt_zero _), fun v' hv' _ => ?_⟩
        have hv0 : v' = 0 := by simp [S0] at hv'; omega
        subst hv0; rfl
    | succ m ih =>
        intro hm
        obtain ⟨S, wireMap, hSpos, hS0g, hni, hns, hmap, hnz⟩ := ih (Nat.le_of_succ_le hm)
        have htake : C.gates.take (m + 1) = C.gates.take m ++ [C.gates[m]'hm] :=
          List.take_succ_eq_append_getElem hm
        have htake_wf : (⟨C.gates.take m⟩ : NCArithDAG F n).WellFormed = true := by
          unfold NCArithDAG.WellFormed
          have hsp : C.gates = C.gates.take m ++ C.gates.drop m :=
            (List.take_append_drop m C.gates).symm
          have hwf' := hWF
          unfold NCArithDAG.WellFormed at hwf'
          rw [hsp, flatGatesValid_append, Bool.and_eq_true] at hwf'
          exact hwf'.1
        have hm_val : (C.gates[m]'hm).valid (C.gates.take m).length = true := by
          have hm_len : (C.gates.take m).length = m := by simp; omega
          rw [hm_len]
          exact NCArithDAG.dag_valid_at C hWF m hm
        have hni_succ : (⟨C.gates.take (m + 1)⟩ : NCArithDAG F n).nonInputSize =
            (⟨C.gates.take m⟩ : NCArithDAG F n).nonInputSize +
              (if (C.gates[m]'hm).isNonInput then 1 else 0) := by
          rw [htake]; exact NCArithDAG.nonInputSize_append_singleton ⟨C.gates.take m⟩ _
        have hns_succ : (⟨C.gates.take (m + 1)⟩ : NCArithDAG F n).nonScalarSize =
            (⟨C.gates.take m⟩ : NCArithDAG F n).nonScalarSize +
              (if (⟨C.gates.take (m + 1)⟩ : NCArithDAG F n).isNonScalarAt m then 1 else 0) := by
          have hml : (C.gates.take m).length = m := by simp; omega
          have h := NCArithDAG.nonScalarSize_append_singleton ⟨C.gates.take m⟩ htake_wf
            (C.gates[m]'hm) hm_val
          rw [← htake, hml] at h
          exact h
        by_cases hm0 : C.evalWire m = 0
        · refine ⟨S, fun v => if v = m then 0 else wireMap v, hSpos, hS0g, ?_, ?_, ?_, hnz⟩
          · rw [hni_succ]; omega
          · rw [hns_succ]; omega
          · intro v hv
            by_cases hvm : v = m
            · subst hvm
              simp only [↓reduceIte, hSpos, true_and]
              have h0ev : S.dag.evalWire 0 = 0 := by
                rw [S.dag.evalWire_const (0 : F) hS0g]
                exact ncCoeff_ext fun u => by simp
              exact ⟨h0ev.trans hm0.symm, fun _ => hS0g⟩
            · simp only [hvm, ↓reduceIte]
              exact hmap v (by omega)
        · -- Helper to lift an appended gate `g'` into the full induction claim
          have finish_append : ∀ (g' : NCFlatGate F n) (wg : Nat)
              (hval' : g'.valid S.dag.gates.length = true)
              (hok' : match g' with
                | .const c => c = 0 ∨ wg = 0
                | .var i => wg = w i
                | .add a b => S.wt.getD a 0 = wg ∧ S.wt.getD b 0 = wg
                | .mul a b => S.wt.getD a 0 + S.wt.getD b 0 = wg)
              (hev' : (appendGateSyn S g' wg hval' hok').dag.evalWire S.dag.gates.length =
                C.evalWire m)
              (hni_le' : (if g'.isNonInput then 1 else 0) ≤
                (if (C.gates[m]'hm).isNonInput then 1 else 0))
              (hns_le' : (if (appendGateSyn S g' wg hval' hok').dag.isNonScalarAt S.dag.gates.length
                  then 1 else 0) ≤
                (if (⟨C.gates.take (m + 1)⟩ : NCArithDAG F n).isNonScalarAt m then 1 else 0)),
              ∃ (S' : SyntacticWHomogDAG F n w) (wireMap' : Nat → Nat),
                0 < S'.dag.gates.length ∧
                S'.dag.gates[0]? = some (.const 0) ∧
                S'.dag.nonInputSize ≤ (⟨C.gates.take (m + 1)⟩ : NCArithDAG F n).nonInputSize ∧
                S'.dag.nonScalarSize ≤ (⟨C.gates.take (m + 1)⟩ : NCArithDAG F n).nonScalarSize ∧
                (∀ v : Nat, v < m + 1 →
                  wireMap' v < S'.dag.gates.length ∧
                  S'.dag.evalWire (wireMap' v) = C.evalWire v ∧
                  (C.evalWire v = 0 → S'.dag.gates[wireMap' v]? = some (.const 0))) ∧
                (∀ v' : Nat, v' < S'.dag.gates.length →
                  S'.dag.evalWire v' = 0 → S'.dag.gates[v']? = some (.const 0)) := by
            intro g' wg hval' hok' hev' hni_le' hns_le'
            let S' := appendGateSyn S g' wg hval' hok'
            refine ⟨S', fun v => if v = m then S.dag.gates.length else wireMap v,
              by simp [S', appendGateSyn], ?_, ?_, ?_, ?_, ?_⟩
            · simp only [S', appendGateSyn]
              rw [List.getElem?_append_left hSpos]; exact hS0g
            · have hS'ni : S'.dag.nonInputSize = S.dag.nonInputSize + (if g'.isNonInput then 1 else 0) :=
                NCArithDAG.nonInputSize_append_singleton S.dag g'
              rw [hS'ni, hni_succ]; omega
            · have hS'ns : S'.dag.nonScalarSize = S.dag.nonScalarSize +
                  (if S'.dag.isNonScalarAt S.dag.gates.length then 1 else 0) :=
                NCArithDAG.nonScalarSize_append_singleton S.dag S.wf g' hval'
              dsimp only [S'] at hS'ns
              rw [hS'ns, hns_succ]; omega
            · intro v hv
              by_cases hvm : v = m
              · subst hvm
                simp only [↓reduceIte]
                exact ⟨by simp [S', appendGateSyn], hev', fun hz => absurd hz hm0⟩
              · simp only [hvm, ↓reduceIte]
                obtain ⟨hwlt, hwev, hwz⟩ := hmap v (by omega)
                refine ⟨by simp [S', appendGateSyn]; omega, ?_, ?_⟩
                · simpa [S', appendGateSyn,
                    NCArithDAG.evalWire_append_left S.dag.gates [g'] hwlt] using hwev
                · intro hzv
                  simp only [S', appendGateSyn, List.getElem?_append_left hwlt]
                  exact hwz hzv
            · intro v' hv' hzv'
              simp only [S', appendGateSyn, List.length_append, List.length_cons, List.length_nil] at hv'
              by_cases hlt : v' < S.dag.gates.length
              · have hev_eq : S'.dag.evalWire v' = S.dag.evalWire v' :=
                  NCArithDAG.evalWire_append_left S.dag.gates [g'] hlt
                rw [hev_eq] at hzv'
                simpa [S', appendGateSyn, List.getElem?_append_left hlt] using hnz v' hlt hzv'
              · have hveq : v' = S.dag.gates.length := by omega
                subst hveq
                exfalso; exact hm0 (hev'.symm.trans hzv')
          have hm? : C.gates[m]? = some (C.gates[m]'hm) := List.getElem?_eq_getElem hm
          cases hcg : C.gates[m]'hm with
          | const c =>
              rw [hcg] at hm?
              refine finish_append (.const c) 0 rfl (Or.inr rfl) ?_ (by simp [NCFlatGate.isNonInput])
                (by simp [NCArithDAG.isNonScalarAt, appendGateSyn])
              rw [(appendGateSyn S (.const c) 0 rfl (Or.inr rfl)).dag.evalWire_const c
                (by simp [appendGateSyn]), C.evalWire_const c hm?]
          | var i =>
              rw [hcg] at hm?
              refine finish_append (.var i) (w i) rfl rfl ?_ (by simp [NCFlatGate.isNonInput])
                (by simp [NCArithDAG.isNonScalarAt, appendGateSyn])
              rw [(appendGateSyn S (.var i) (w i) rfl rfl).dag.evalWire_var i
                (by simp [appendGateSyn]), C.evalWire_var i hm?]
          | add a b =>
              rw [hcg] at hm?
              have hva := flatGatesValid_at C.gates 0 m hWF hm (.add a b) hm?
              simp only [NCFlatGate.valid, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hva
              have hm_add : C.evalWire m = C.evalWire a + C.evalWire b := C.evalWire_add hWF hm?
              by_cases ha0 : C.evalWire a = 0
              · obtain ⟨wlt, wev, _⟩ := hmap b hva.2
                refine ⟨S, fun v => if v = m then wireMap b else wireMap v, hSpos, hS0g, ?_, ?_, ?_, hnz⟩
                · rw [hni_succ]; omega
                · rw [hns_succ]; omega
                · intro v hv
                  by_cases hvm : v = m
                  · subst hvm
                    simp only [↓reduceIte]
                    exact ⟨wlt, by rw [hm_add, ha0, zero_add]; exact wev, fun hz => absurd hz hm0⟩
                  · simp only [hvm, ↓reduceIte]
                    exact hmap v (by omega)
              · by_cases hb0 : C.evalWire b = 0
                · obtain ⟨wlt, wev, _⟩ := hmap a hva.1
                  refine ⟨S, fun v => if v = m then wireMap a else wireMap v, hSpos, hS0g, ?_, ?_, ?_, hnz⟩
                  · rw [hni_succ]; omega
                  · rw [hns_succ]; omega
                  · intro v hv
                    by_cases hvm : v = m
                    · subst hvm
                      simp only [↓reduceIte]
                      exact ⟨wlt, by rw [hm_add, hb0, add_zero]; exact wev, fun hz => absurd hz hm0⟩
                    · simp only [hvm, ↓reduceIte]
                      exact hmap v (by omega)
                · obtain ⟨wa_lt, wa_ev, _⟩ := hmap a hva.1
                  obtain ⟨wb_lt, wb_ev, _⟩ := hmap b hva.2
                  obtain ⟨dm, hdm⟩ := hHom m hm
                  have hwa_hom := S.evalWire_isWHomogDeg (wireMap a) wa_lt
                  have hwb_hom := S.evalWire_isWHomogDeg (wireMap b) wb_lt
                  rw [wa_ev] at hwa_hom
                  rw [wb_ev] at hwb_hom
                  have hsum_hom : IsWHomogDeg w dm (C.evalWire a + C.evalWire b) := hm_add ▸ hdm
                  have hdeq := isWHomogDeg_add_eq hwa_hom hwb_hom hsum_hom ha0 hb0 (hm_add ▸ hm0)
                  have hval' : (NCFlatGate.add (wireMap a) (wireMap b) : NCFlatGate F n).valid
                      S.dag.gates.length = true := by
                    simp [NCFlatGate.valid, wa_lt, wb_lt]
                  refine finish_append (.add (wireMap a) (wireMap b)) dm hval' hdeq ?_
                    (by simp [NCFlatGate.isNonInput, hcg])
                    (by
                      have hnot : ¬ (appendGateSyn S (.add (wireMap a) (wireMap b)) dm hval'
                          hdeq).dag.isNonScalarAt S.dag.gates.length := by
                        rintro ⟨_, _, hg, _⟩
                        simp [appendGateSyn] at hg
                      simp [hnot])
                  let S' := appendGateSyn S (.add (wireMap a) (wireMap b)) dm hval' hdeq
                  have hg_add : S'.dag.gates[S.dag.gates.length]? =
                      some (.add (wireMap a) (wireMap b)) := by
                    simp [S', appendGateSyn]
                  rw [S'.dag.evalWire_add S'.wf hg_add, hm_add]
                  have ha_l : S'.dag.evalWire (wireMap a) = C.evalWire a := by
                    simpa [S', appendGateSyn,
                      NCArithDAG.evalWire_append_left S.dag.gates _ wa_lt] using wa_ev
                  have hb_l : S'.dag.evalWire (wireMap b) = C.evalWire b := by
                    simpa [S', appendGateSyn,
                      NCArithDAG.evalWire_append_left S.dag.gates _ wb_lt] using wb_ev
                  rw [ha_l, hb_l]
          | mul a b =>
              rw [hcg] at hm?
              have hva := flatGatesValid_at C.gates 0 m hWF hm (.mul a b) hm?
              simp only [NCFlatGate.valid, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hva
              have hm_mul : C.evalWire m = C.evalWire a * C.evalWire b := C.evalWire_mul hWF hm?
              obtain ⟨wa_lt, wa_ev, _⟩ := hmap a hva.1
              obtain ⟨wb_lt, wb_ev, _⟩ := hmap b hva.2
              have hval' : (NCFlatGate.mul (wireMap a) (wireMap b) : NCFlatGate F n).valid
                  S.dag.gates.length = true := by
                simp [NCFlatGate.valid, wa_lt, wb_lt]
              let wg := S.wt.getD (wireMap a) 0 + S.wt.getD (wireMap b) 0
              let S' := appendGateSyn S (.mul (wireMap a) (wireMap b)) wg hval' rfl
              have ha_l : S'.dag.evalWire (wireMap a) = C.evalWire a := by
                simpa [S', appendGateSyn,
                  NCArithDAG.evalWire_append_left S.dag.gates _ wa_lt] using wa_ev
              have hb_l : S'.dag.evalWire (wireMap b) = C.evalWire b := by
                simpa [S', appendGateSyn,
                  NCArithDAG.evalWire_append_left S.dag.gates _ wb_lt] using wb_ev
              have hg_mul : S'.dag.gates[S.dag.gates.length]? =
                  some (.mul (wireMap a) (wireMap b)) := by
                simp [S', appendGateSyn]
              have hev' : S'.dag.evalWire S.dag.gates.length = C.evalWire m := by
                rw [S'.dag.evalWire_mul S'.wf hg_mul, hm_mul, ha_l, hb_l]
              have hns_le' : (if S'.dag.isNonScalarAt S.dag.gates.length then 1 else 0) ≤
                  (if (⟨C.gates.take (m + 1)⟩ : NCArithDAG F n).isNonScalarAt m then 1 else 0) := by
                by_cases hns1 : S'.dag.isNonScalarAt S.dag.gates.length
                · have hns2 : (⟨C.gates.take (m + 1)⟩ : NCArithDAG F n).isNonScalarAt m := by
                    rcases hns1 with ⟨p, q, hpq, hp, hq⟩
                    simp only [S', appendGateSyn, List.getElem?_append_right (le_refl _),
                      Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
                      NCFlatGate.mul.injEq] at hpq
                    rcases hpq with ⟨rfl, rfl⟩
                    rw [ha_l] at hp; rw [hb_l] at hq
                    have htake_get : (C.gates.take (m + 1))[m]? = some (.mul a b) := by
                      have hl : (C.gates.take m).length = m := by simp; omega
                      rw [htake, List.getElem?_append_right (by omega), hl, Nat.sub_self]
                      simp [hcg]
                    have hsplit : (⟨C.gates.take (m + 1) ++ C.gates.drop (m + 1)⟩ : NCArithDAG F n) = C := by
                      cases C; simp [List.take_append_drop]
                    have ha_take : (⟨C.gates.take (m + 1)⟩ : NCArithDAG F n).evalWire a = C.evalWire a := by
                      have := NCArithDAG.evalWire_append_left (C.gates.take (m + 1)) (C.gates.drop (m + 1))
                        (by simp only [List.length_take]; omega : a < (C.gates.take (m + 1)).length)
                      rw [hsplit] at this
                      exact this.symm
                    have hb_take : (⟨C.gates.take (m + 1)⟩ : NCArithDAG F n).evalWire b = C.evalWire b := by
                      have := NCArithDAG.evalWire_append_left (C.gates.take (m + 1)) (C.gates.drop (m + 1))
                        (by simp only [List.length_take]; omega : b < (C.gates.take (m + 1)).length)
                      rw [hsplit] at this
                      exact this.symm
                    exact ⟨a, b, htake_get, ha_take ▸ hp, hb_take ▸ hq⟩
                  simp [hns1, hns2]
                · simp [hns1]
              exact finish_append (.mul (wireMap a) (wireMap b)) wg hval' rfl hev'
                (by simp [NCFlatGate.isNonInput, hcg]) hns_le'
  obtain ⟨S, wireMap, _, _, hni, hns, hmap, hnz⟩ := hpref C.gates.length (le_refl _)
  have htake_all : (⟨C.gates.take C.gates.length⟩ : NCArithDAG F n) = C := by
    cases C; simp
  rw [htake_all] at hni hns
  exact ⟨S, wireMap, hni, hns, hmap, hnz⟩

/-! ## Section 3: First-Position Derivatives, `[CH23-E1]` Counterexamples, Claim 12 & Lemma 11 -/

/-- Every polynomial `f` expands as a finite sum over `f.coeff.support`. -/
theorem ncPoly_eq_sum_support {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) :
    f = ∑ m ∈ f.coeff.support, ncMonomial (FreeMonoid.toList m) (f.coeff m) := by
  apply ncCoeff_ext
  intro w
  rw [ncCoeff_sum]
  by_cases hmem : FreeMonoid.ofList w ∈ f.coeff.support
  · rw [Finset.sum_eq_single (FreeMonoid.ofList w)]
    · rw [ncCoeff_ncMonomial]
      simp [ncCoeff]
    · intro m _ hm
      rw [ncCoeff_ncMonomial]
      have hne : FreeMonoid.toList m ≠ w := fun h => hm (by rw [← h]; rfl)
      simp [hne]
    · intro h; exact absurd hmem h
  · have hz : ncCoeff w f = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro m hm
    rw [ncCoeff_ncMonomial]
    have hne : FreeMonoid.toList m ≠ w := fun h => hmem (by rw [← h]; exact hm)
    simp [hne]

/-- First-position non-commutative derivative `∂_k f`: maps each monomial `x_k * w` to `w` and
kills every word not starting with `x_k` (including constants). -/
noncomputable def firstDeriv {F : Type*} [Semiring F] {n : Nat}
    (k : Fin n) (f : NCPoly F n) : NCPoly F n :=
  f.coeff.sum fun m c =>
    match FreeMonoid.toList m with
    | a :: u => if a = k then ncMonomial u c else 0
    | [] => 0

/-- Exact coefficient characterization of `firstDeriv`: `ncCoeff w (∂_k f) = ncCoeff (k :: w) f`. -/
@[simp] theorem ncCoeff_firstDeriv {F : Type*} [Semiring F] {n : Nat}
    (k : Fin n) (f : NCPoly F n) (w : List (Fin n)) :
    ncCoeff w (firstDeriv k f) = ncCoeff (k :: w) f := by
  classical
  unfold firstDeriv
  change ncCoeff w (∑ m ∈ f.coeff.support,
    match FreeMonoid.toList m with
    | a :: u => if a = k then ncMonomial u (f.coeff m) else 0
    | [] => 0) = _
  rw [ncCoeff_sum]
  have hterm : ∀ m : FreeMonoid (Fin n),
      ncCoeff w (match FreeMonoid.toList m with
        | a :: u => if a = k then ncMonomial u (f.coeff m) else 0
        | [] => 0) =
      if FreeMonoid.toList m = k :: w then f.coeff m else 0 := by
    intro m
    cases h : FreeMonoid.toList m with
    | nil => simp
    | cons a u =>
        by_cases hak : a = k
        · subst hak
          simp only [↓reduceIte, ncCoeff_ncMonomial, List.cons.injEq, true_and, eq_comm]
        · simp [hak]
  simp_rw [hterm]
  by_cases hmem : FreeMonoid.ofList (k :: w) ∈ f.coeff.support
  · rw [Finset.sum_eq_single (FreeMonoid.ofList (k :: w))]
    · simp [ncCoeff]
    · intro m _ hm
      have hne : FreeMonoid.toList m ≠ k :: w := fun h => hm (by rw [← h]; rfl)
      simp [hne]
    · intro h; exact absurd hmem h
  · have hz : ncCoeff (k :: w) f = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hz]
    apply Finset.sum_eq_zero
    intro m hm
    have hne : FreeMonoid.toList m ≠ k :: w := fun h => hmem (by rw [← h]; exact hm)
    simp [hne]

/-- `firstDeriv` of `0` is `0`. -/
@[simp] theorem firstDeriv_zero {F : Type*} [Semiring F] {n : Nat} (k : Fin n) :
    firstDeriv k (0 : NCPoly F n) = 0 :=
  ncCoeff_ext fun w => by simp

/-- `firstDeriv` is additive. -/
@[simp] theorem firstDeriv_add {F : Type*} [Semiring F] {n : Nat}
    (k : Fin n) (f g : NCPoly F n) :
    firstDeriv k (f + g) = firstDeriv k f + firstDeriv k g :=
  ncCoeff_ext fun w => by simp [ncCoeff_add]

/-- `firstDeriv` distributes over subtraction. -/
@[simp] theorem firstDeriv_sub {F : Type*} [Ring F] {n : Nat}
    (k : Fin n) (f g : NCPoly F n) :
    firstDeriv k (f - g) = firstDeriv k f - firstDeriv k g :=
  ncCoeff_ext fun w => by simp [ncCoeff_sub]

/-- `firstDeriv` commutes with left scalar multiplication. -/
@[simp] theorem firstDeriv_smul {F : Type*} [Semiring F] {n : Nat}
    (k : Fin n) (c : F) (f : NCPoly F n) :
    firstDeriv k (c • f) = c • firstDeriv k f :=
  ncCoeff_ext fun w => by
    change ncCoeff w (firstDeriv k (c • f)) = c * ncCoeff w (firstDeriv k f)
    simp only [ncCoeff_firstDeriv]
    rfl

/-- `firstDeriv` distributes over finite sums. -/
theorem firstDeriv_finset_sum {F : Type*} [Semiring F] {n : Nat} {ι : Type*}
    (k : Fin n) (s : Finset ι) (g : ι → NCPoly F n) :
    firstDeriv k (∑ i ∈ s, g i) = ∑ i ∈ s, firstDeriv k (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, firstDeriv_add, ih]

/-- `firstDeriv` of any constant `ncConst c` is `0`. -/
@[simp] theorem firstDeriv_ncConst {F : Type*} [Semiring F] {n : Nat}
    (k : Fin n) (c : F) :
    firstDeriv k (ncConst (n := n) c) = 0 :=
  ncCoeff_ext fun w => by simp [ncCoeff_ncConst]

/-- `firstDeriv` of `1` is `0`. -/
@[simp] theorem firstDeriv_one {F : Type*} [Semiring F] {n : Nat} (k : Fin n) :
    firstDeriv k (1 : NCPoly F n) = 0 := by
  rw [← ncConst_one, firstDeriv_ncConst]

/-- `firstDeriv` of `ncVar F i` is `1` if `i = k`, else `0`. -/
@[simp] theorem firstDeriv_ncVar {F : Type*} [Semiring F] {n : Nat}
    (k i : Fin n) :
    firstDeriv k (ncVar F i) = if i = k then 1 else 0 := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_firstDeriv, ncCoeff_ncVar]
  by_cases hik : i = k
  · subst hik
    by_cases hw : w = [] <;> simp [hw]
  · simp [hik, List.cons.injEq, Ne.symm hik]

/-- `firstDeriv` of a single monomial `ncMonomial u c`. -/
@[simp] theorem firstDeriv_ncMonomial {F : Type*} [Semiring F] {n : Nat}
    (k : Fin n) (u : List (Fin n)) (c : F) :
    firstDeriv k (ncMonomial u c) =
      match u with
      | a :: t => if a = k then ncMonomial t c else 0
      | [] => 0 := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_firstDeriv, ncCoeff_ncMonomial]
  cases u with
  | nil => simp
  | cons a t =>
      by_cases hak : a = k
      · subst hak; simp [ncCoeff_ncMonomial, List.cons.injEq]
      · simp [hak, List.cons.injEq]

/-- **First-position Leibniz product rule (`firstDeriv_mul`)**:
over every semiring `F`, `∂_k (p * q) = (∂_k p) * q + ncCoeff [] p • (∂_k q)`. -/
theorem firstDeriv_mul {F : Type*} [Semiring F] {n : Nat}
    (k : Fin n) (p q : NCPoly F n) :
    firstDeriv k (p * q) = firstDeriv k p * q + ncCoeff [] p • firstDeriv k q := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_firstDeriv, ncCoeff_mul, ncCoeff_add, ncCoeff_mul]
  change (∑ j : Fin (w.length + 2),
      ncCoeff ((k :: w).take j.val) p * ncCoeff ((k :: w).drop j.val) q) =
    (∑ j : Fin (w.length + 1), ncCoeff (w.take j.val) (firstDeriv k p) * ncCoeff (w.drop j.val) q) +
    ncCoeff [] p * ncCoeff w (firstDeriv k q)
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, List.take_zero, List.drop_zero, Fin.val_succ,
    List.take_succ_cons, List.drop_succ_cons, ncCoeff_firstDeriv]
  rw [add_comm]

/-- `firstDeriv` maps `w`-homogeneous polynomials of weight `d` into weight `d - w k`. -/
theorem firstDeriv_isWHomogDeg {F : Type*} [Semiring F] {n : Nat}
    {w : Fin n → Nat} {d : Nat} (k : Fin n) {f : NCPoly F n}
    (hf : IsWHomogDeg w d f) :
    IsWHomogDeg w (d - w k) (firstDeriv k f) := by
  intro u hu
  rw [ncCoeff_firstDeriv] at hu
  have hku := hf (k :: u) hu
  simp only [ncWordWeight_cons] at hku
  omega

/-- Variable substitution `x_0 ↦ vhat, x_{i+1} ↦ x_i` on words over `Fin (n + 1)`. -/
noncomputable def substVar0Word {F : Type*} [Semiring F] {n : Nat}
    (vhat : NCPoly F n) : List (Fin (n + 1)) → NCPoly F n
  | [] => 1
  | a :: u => Fin.cases vhat (fun i => ncVar F i) a * substVar0Word vhat u

/-- `substVar0Word` converts word concatenation to polynomial multiplication. -/
theorem substVar0Word_append {F : Type*} [Semiring F] {n : Nat}
    (vhat : NCPoly F n) (u v : List (Fin (n + 1))) :
    substVar0Word vhat (u ++ v) = substVar0Word vhat u * substVar0Word vhat v := by
  induction u with
  | nil => simp [substVar0Word]
  | cons a u ih => simp [substVar0Word, ih, mul_assoc]

/-- Ring-homomorphic substitution `substVar0 vhat : NCPoly F (n + 1) → NCPoly F n`
replacing `x_0` by `vhat` and `x_{i+1}` by `x_i`. -/
noncomputable def substVar0 {F : Type*} [Semiring F] {n : Nat}
    (vhat : NCPoly F n) (f : NCPoly F (n + 1)) : NCPoly F n :=
  f.coeff.sum fun m c => c • substVar0Word vhat (FreeMonoid.toList m)

/-- `substVar0` of `0` is `0`. -/
@[simp] theorem substVar0_zero {F : Type*} [Semiring F] {n : Nat} (vhat : NCPoly F n) :
    substVar0 vhat 0 = 0 := by
  simp [substVar0]

/-- `substVar0` of a single monomial `ncMonomial u c`. -/
@[simp] theorem substVar0_ncMonomial {F : Type*} [Semiring F] {n : Nat}
    (vhat : NCPoly F n) (u : List (Fin (n + 1))) (c : F) :
    substVar0 vhat (ncMonomial u c) = c • substVar0Word vhat u := by
  unfold substVar0
  by_cases hc : c = 0
  · subst hc
    have h0 : ncMonomial (F := F) (n := n + 1) u 0 = 0 := ncCoeff_ext fun v => by simp
    rw [h0]
    simp
  · unfold ncMonomial
    simp [Finsupp.sum_single_index]

/-- `substVar0` of `ncConst c`. -/
@[simp] theorem substVar0_ncConst {F : Type*} [Semiring F] {n : Nat}
    (vhat : NCPoly F n) (c : F) :
    substVar0 vhat (ncConst c) = ncConst c := by
  rw [ncConst, substVar0_ncMonomial, substVar0Word]
  apply ncCoeff_ext; intro w
  rw [ncCoeff_smul, ncCoeff_one, ncCoeff_ncConst]
  by_cases hw : w = [] <;> simp [hw]

/-- `substVar0` of `ncVar F 0`. -/
@[simp] theorem substVar0_ncVar_zero {F : Type*} [Semiring F] {n : Nat}
    (vhat : NCPoly F n) :
    substVar0 vhat (ncVar F 0) = vhat := by
  rw [ncVar, substVar0_ncMonomial, substVar0Word, substVar0Word, mul_one, Fin.cases_zero,
    one_smul]

/-- `substVar0` of `ncVar F i.succ`. -/
@[simp] theorem substVar0_ncVar_succ {F : Type*} [Semiring F] {n : Nat}
    (vhat : NCPoly F n) (i : Fin n) :
    substVar0 vhat (ncVar F i.succ) = ncVar F i := by
  rw [ncVar, substVar0_ncMonomial, substVar0Word, substVar0Word, mul_one, Fin.cases_succ,
    one_smul]

/-- `substVar0` distributes over addition. -/
@[simp] theorem substVar0_add {F : Type*} [Semiring F] {n : Nat}
    (vhat : NCPoly F n) (f g : NCPoly F (n + 1)) :
    substVar0 vhat (f + g) = substVar0 vhat f + substVar0 vhat g := by
  unfold substVar0
  rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index']
  · intro _; simp
  · intro m c₁ c₂; exact add_smul c₁ c₂ _

/-- `substVar0` distributes over finite sums. -/
theorem substVar0_finset_sum {F : Type*} [Semiring F] {n : Nat} {ι : Type*}
    (vhat : NCPoly F n) (s : Finset ι) (g : ι → NCPoly F (n + 1)) :
    substVar0 vhat (∑ i ∈ s, g i) = ∑ i ∈ s, substVar0 vhat (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, substVar0_add, ih]

/-- `substVar0` commutes with scalar multiplication over a commutative semiring. -/
@[simp] theorem substVar0_smul {F : Type*} [CommSemiring F] {n : Nat}
    (vhat : NCPoly F n) (c : F) (f : NCPoly F (n + 1)) :
    substVar0 vhat (c • f) = c • substVar0 vhat f := by
  classical
  unfold substVar0
  have hsub : (c • f.coeff).support ⊆ f.coeff.support := Finsupp.support_smul
  have h1 :
      (c • f).coeff.sum (fun m r => r • substVar0Word vhat (FreeMonoid.toList m)) =
      ∑ m ∈ f.coeff.support, (c * f.coeff m) • substVar0Word vhat (FreeMonoid.toList m) := by
    change ∑ m ∈ (c • f.coeff).support,
        (c • f.coeff) m • substVar0Word vhat (FreeMonoid.toList m) = _
    rw [Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun _ _ => rfl
    · intro m _ hmnot
      have hz : (c • f.coeff) m = 0 := Finsupp.notMem_support_iff.mp hmnot
      rw [hz, zero_smul]
  rw [h1]
  have h2 : ∀ m : FreeMonoid (Fin (n + 1)),
      (c * f.coeff m) • substVar0Word vhat (FreeMonoid.toList m) =
      c • (f.coeff m • substVar0Word vhat (FreeMonoid.toList m)) := fun m => mul_smul c _ _
  simp_rw [h2, ← Finset.smul_sum]
  rfl

/-- `substVar0` is multiplicative over a commutative semiring. -/
@[simp] theorem substVar0_mul {F : Type*} [CommSemiring F] {n : Nat}
    (vhat : NCPoly F n) (p q : NCPoly F (n + 1)) :
    substVar0 vhat (p * q) = substVar0 vhat p * substVar0 vhat q := by
  classical
  have hp := ncPoly_eq_sum_support p
  have hq := ncPoly_eq_sum_support q
  conv_lhs => rw [hp, hq, Finset.sum_mul]
  simp_rw [Finset.mul_sum, substVar0_finset_sum]
  have hterm : ∀ m₁ ∈ p.coeff.support,
      ∑ m₂ ∈ q.coeff.support,
        substVar0 vhat (ncMonomial (FreeMonoid.toList m₁) (p.coeff m₁) *
          ncMonomial (FreeMonoid.toList m₂) (q.coeff m₂)) =
      (p.coeff m₁ • substVar0Word vhat (FreeMonoid.toList m₁)) * substVar0 vhat q := by
    intro m₁ _
    have hinner : ∀ m₂ ∈ q.coeff.support,
        substVar0 vhat (ncMonomial (FreeMonoid.toList m₁) (p.coeff m₁) *
          ncMonomial (FreeMonoid.toList m₂) (q.coeff m₂)) =
        (p.coeff m₁ • substVar0Word vhat (FreeMonoid.toList m₁)) *
          (q.coeff m₂ • substVar0Word vhat (FreeMonoid.toList m₂)) := by
      intro m₂ _
      rw [ncMonomial_mul_ncMonomial, substVar0_ncMonomial, substVar0Word_append,
        smul_mul_assoc, mul_smul_comm, ← mul_smul]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    rfl
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  rfl

/-- Weight preservation for `substVar0Word`. -/
private theorem substVar0Word_isWHomogDeg {F : Type*} [Semiring F] {n : Nat}
    {w : Fin n → Nat} {dw : Nat} {vhat : NCPoly F n}
    (hv : IsWHomogDeg w dw vhat) :
    ∀ u : List (Fin (n + 1)),
      IsWHomogDeg w (ncWordWeight (Fin.cases dw w) u) (substVar0Word vhat u)
  | [] => by simp [substVar0Word, ncWordWeight, ← ncConst_one]; exact isWHomogDeg_ncConst w 1
  | a :: u => by
      simp only [substVar0Word, ncWordWeight_cons]
      refine isWHomogDeg_mul ?_ (substVar0Word_isWHomogDeg hv u)
      refine Fin.cases ?_ ?_ a
      · simpa using hv
      · intro i; simpa using isWHomogDeg_ncVar w i

/-- `substVar0 vhat` maps `(Fin.cases dw w)`-homogeneous polynomials of weight `d` to
`w`-homogeneous polynomials of weight `d`, provided `vhat` is `w`-homogeneous of weight `dw`. -/
theorem substVar0_isWHomogDeg {F : Type*} [Semiring F] {n : Nat}
    {w : Fin n → Nat} {dw d : Nat} {vhat : NCPoly F n} {f : NCPoly F (n + 1)}
    (hv : IsWHomogDeg w dw vhat) (hf : IsWHomogDeg (Fin.cases dw w) d f) :
    IsWHomogDeg w d (substVar0 vhat f) := by
  classical
  unfold substVar0
  change IsWHomogDeg w d
    (∑ m ∈ f.coeff.support, f.coeff m • substVar0Word vhat (FreeMonoid.toList m))
  refine isWHomogDeg_sum fun m hm => ?_
  have hw := hf (FreeMonoid.toList m) (Finsupp.mem_support_iff.mp hm)
  rw [← hw]
  exact isWHomogDeg_smul (f.coeff m) (substVar0Word_isWHomogDeg hv _)

/-- `substVar0 vhat` maps any constant `ncConst c` to itself, preserving `IsConstNCPoly`. -/
theorem substVar0_isConstNCPoly {F : Type*} [Semiring F] {n : Nat}
    (vhat : NCPoly F n) {f : NCPoly F (n + 1)} (hf : NCArithDAG.IsConstNCPoly f) :
    NCArithDAG.IsConstNCPoly (substVar0 vhat f) := by
  rcases hf with ⟨c, rfl⟩
  exact ⟨c, substVar0_ncConst vhat c⟩

/-- **Weighted First-Position Chain Rule (`firstDeriv_substVar0`)**:
whenever `ncCoeff [] vhat = 0`, over every commutative semiring `F`,
`∂_k (substVar0 vhat f') = substVar0 vhat (∂_{k+1} f') + ∂_k vhat * substVar0 vhat (∂_0 f')`. -/
theorem firstDeriv_substVar0 {F : Type*} [CommSemiring F] {n : Nat}
    {vhat : NCPoly F n} (hv0 : ncCoeff [] vhat = 0)
    (k : Fin n) (f' : NCPoly F (n + 1)) :
    firstDeriv k (substVar0 vhat f') =
      substVar0 vhat (firstDeriv k.succ f') +
        firstDeriv k vhat * substVar0 vhat (firstDeriv 0 f') := by
  classical
  have hword : ∀ u : List (Fin (n + 1)),
      firstDeriv k (substVar0Word vhat u) =
        substVar0 vhat (firstDeriv k.succ (ncMonomial u (1 : F))) +
          firstDeriv k vhat * substVar0 vhat (firstDeriv 0 (ncMonomial u (1 : F))) := by
    intro u
    cases u with
    | nil => simp [substVar0Word]
    | cons a t =>
        simp only [substVar0Word]
        refine Fin.cases ?_ ?_ a
        · simp only [Fin.cases_zero, firstDeriv_mul, hv0, zero_smul, add_zero]
          simp only [firstDeriv_ncMonomial, show (0 : Fin (n + 1)) ≠ k.succ from (Fin.succ_ne_zero k).symm,
            ↓reduceIte, substVar0_zero, zero_add, substVar0_ncMonomial, one_smul]
        · intro i
          simp only [Fin.cases_succ, firstDeriv_mul, firstDeriv_ncVar]
          have hnc : ncCoeff [] (ncVar F i) = 0 := by simp [ncCoeff_ncVar]
          rw [hnc, zero_smul, add_zero]
          have hne0 : i.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero i
          simp only [firstDeriv_ncMonomial, hne0, ↓reduceIte, substVar0_zero, mul_zero, add_zero]
          by_cases hik : i = k
          · subst hik
            simp [substVar0_ncMonomial]
          · have hik' : i.succ ≠ k.succ := fun h => hik (Fin.succ_inj.mp h)
            simp [hik, hik']
  have hf := ncPoly_eq_sum_support f'
  conv_lhs => rw [hf]
  conv_rhs => rw [hf]
  simp only [substVar0_finset_sum, substVar0_ncMonomial,
    firstDeriv_finset_sum, firstDeriv_smul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hword (FreeMonoid.toList m), smul_add, ← mul_smul_comm]
  congr 1
  · rw [← substVar0_smul]
    exact congrArg (substVar0 vhat) ((firstDeriv_smul k.succ (f'.coeff m) _).symm.trans
      (congrArg (firstDeriv k.succ) (by apply ncCoeff_ext; intro u; simp)))
  · rw [← substVar0_smul]
    exact congrArg (firstDeriv k vhat * ·) (congrArg (substVar0 vhat)
      ((firstDeriv_smul 0 (f'.coeff m) _).symm.trans
        (congrArg (firstDeriv 0) (by apply ncCoeff_ext; intro u; simp))))

/-- Any non-constant `w`-homogeneous polynomial `f` under strictly positive weights (`∀ i, 0 < w i`)
has positive weight and constant term `ncCoeff [] f = 0`. -/
theorem ncCoeff_nil_eq_zero_of_isWHomogDeg_pos {F : Type*} [Semiring F] {n : Nat}
    {w : Fin n → Nat} (hw : ∀ i, 0 < w i) {d : Nat} {f : NCPoly F n}
    (hf : IsWHomogDeg w d f) (hnc : ¬ NCArithDAG.IsConstNCPoly f) :
    0 < d ∧ ncCoeff [] f = 0 := by
  by_cases hd : d = 0
  · exfalso; apply hnc
    refine ⟨ncCoeff [] f, ncCoeff_ext fun u => ?_⟩
    by_cases hu : u = []
    · subst hu; simp [ncCoeff_ncConst]
    · have hzero : ncCoeff u f = 0 := by
        by_contra hne
        have hwt := hf u hne
        cases u with
        | nil => exact hu rfl
        | cons a t =>
            simp only [ncWordWeight_cons] at hwt
            have ha := hw a
            omega
      simp [ncCoeff_ncConst, hu, hzero]
  · refine ⟨Nat.pos_of_ne_zero hd, ?_⟩
    by_contra hne
    have h0 := hf [] hne
    simp [ncWordWeight] at h0
    exact hd h0.symm

/-- **`[CH23-E1]` Counterexample Witness 1 (Zero-Weight Failure of Unrepaired Claim 12):**
Over **every** field `F`, with weights `w = ![0, 1]`, `w' = ![0, 0, 1]`, `v̂ = x_0 + 1` (which is
`w`-homogeneous of weight `0`) and `f' = x_0 * x_2` (`w'`-homogeneous of weight `1`, computed by a
`1`-gate circuit `C'`), the substituted polynomial `f = (x_0 + 1) * x_1` is `w`-homogeneous of
weight `1`, yet `∂_1 f = 1` whereas the naive chain rule predicts `0` (`1 ≠ 0` in `F`). -/
theorem claim12_zero_weight_chain_rule_counterexample (F : Type*) [Field F] :
    let w : Fin 2 → Nat := ![0, 1]
    let w' : Fin 3 → Nat := Fin.cases 0 w
    let vhat : NCPoly F 2 := ncVar F 0 + 1
    let f' : NCPoly F 3 := ncVar F 0 * ncVar F 2
    IsWHomogDeg w 0 vhat ∧
    IsWHomogDeg w' 1 f' ∧
    IsWHomogDeg w 1 (substVar0 vhat f') ∧
    firstDeriv (1 : Fin 2) (substVar0 vhat f') ≠
      substVar0 vhat (firstDeriv (2 : Fin 3) f') +
        firstDeriv (1 : Fin 2) vhat * substVar0 vhat (firstDeriv (0 : Fin 3) f') := by
  intro w w' vhat f'
  have hv_hom : IsWHomogDeg w 0 vhat := by
    refine isWHomogDeg_add ?_ ?_
    · simpa [w] using isWHomogDeg_ncVar w 0
    · rw [← ncConst_one]; exact isWHomogDeg_ncConst w 1
  have hf'_hom : IsWHomogDeg w' 1 f' := by
    have h0 : IsWHomogDeg w' 0 (ncVar F 0) := by simpa [w', w] using isWHomogDeg_ncVar w' 0
    have hw2 : w' (2 : Fin 3) = 1 := by decide
    have h2 : IsWHomogDeg w' 1 (ncVar F 2) := hw2 ▸ isWHomogDeg_ncVar w' (2 : Fin 3)
    simpa using isWHomogDeg_mul h0 h2
  have hsub_hom : IsWHomogDeg w 1 (substVar0 vhat f') :=
    substVar0_isWHomogDeg hv_hom hf'_hom
  refine ⟨hv_hom, hf'_hom, hsub_hom, ?_⟩
  intro heq
  have hLHS : firstDeriv (1 : Fin 2) (substVar0 vhat f') = 1 := by
    dsimp only [f']
    rw [substVar0_mul, substVar0_ncVar_zero,
      show (2 : Fin 3) = Fin.succ 1 from rfl, substVar0_ncVar_succ, firstDeriv_mul]
    have hd1v : firstDeriv (1 : Fin 2) vhat = 0 := by
      dsimp only [vhat]; rw [firstDeriv_add, firstDeriv_ncVar, firstDeriv_one]; simp
    have hnil : ncCoeff [] vhat = 1 := by
      dsimp only [vhat]
      change ncCoeff [] (ncVar F 0 + ncConst 1) = 1
      rw [ncCoeff_add, ncCoeff_ncVar, ncCoeff_ncConst]
      simp
    rw [hd1v, zero_mul, zero_add, hnil, one_smul, firstDeriv_ncVar]
    simp
  have hRHS :
      substVar0 vhat (firstDeriv (2 : Fin 3) f') +
        firstDeriv (1 : Fin 2) vhat * substVar0 vhat (firstDeriv (0 : Fin 3) f') = 0 := by
    have hd1v : firstDeriv (1 : Fin 2) vhat = 0 := by
      dsimp only [vhat]; rw [firstDeriv_add, firstDeriv_ncVar, firstDeriv_one]; simp
    have hd2f : firstDeriv (2 : Fin 3) f' = 0 := by
      dsimp only [f']; rw [firstDeriv_mul, firstDeriv_ncVar]
      have h0nil : ncCoeff [] (ncVar F 0 : NCPoly F 3) = 0 := by simp [ncCoeff_ncVar]
      rw [h0nil, zero_smul, add_zero]; simp
    rw [hd2f, substVar0_zero, hd1v, zero_mul, add_zero]
  rw [hLHS, hRHS] at heq
  exact one_ne_zero heq

/-- **`[CH23-E1]` Counterexample Witness 2 (Characteristic-2 Leaf Cancellation):**
Over `F = ZMod 2`, the non-input addition gate `x_0 + x_0` has positive homogeneous degree `1` at
every input leaf yet evaluates identically to the constant `0`, showing syntactic `.const` tests
miss constant sub-circuits in characteristic `2`. -/
theorem claim12_char2_leaf_cancellation_witness :
    let C : NCArithDAG (ZMod 2) 2 := ⟨[.var 0, .var 0, .add 0 1]⟩
    C.WellFormed = true ∧ C.IsHomogCircuit ∧
    C.gates[2]? = some (.add 0 1) ∧ C.evalWire 2 = 0 ∧ NCArithDAG.IsConstNCPoly (C.evalWire 2) := by
  intro C
  have hWF : C.WellFormed = true := rfl
  have h00 : (ncVar (ZMod 2) 0 + ncVar (ZMod 2) 0 : NCPoly (ZMod 2) 2) = 0 := by
    apply ncCoeff_ext; intro u
    rw [ncCoeff_add, ncCoeff_ncVar, ncCoeff_zero]
    split_ifs
    · exact CharTwo.add_self_eq_zero 1
    · simp
  refine ⟨hWF, fun v hv => ?_, rfl, ?_, ⟨0, by
    rw [C.evalWire_add hWF (rfl : C.gates[2]? = some (.add 0 1)),
      C.evalWire_var 0 rfl, C.evalWire_var 0 rfl, h00, ncConst_zero]⟩⟩
  · have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by simp [C] at hv; omega
    rcases hv' with rfl | rfl | rfl
    · refine ⟨1, ?_⟩
      rw [C.evalWire_var 0 rfl]; exact isWHomogDeg_ncVar _ 0
    · refine ⟨1, ?_⟩
      rw [C.evalWire_var 0 rfl]; exact isWHomogDeg_ncVar _ 0
    · refine ⟨1, ?_⟩
      rw [C.evalWire_add hWF (rfl : C.gates[2]? = some (.add 0 1)),
        C.evalWire_var 0 rfl, C.evalWire_var 0 rfl, h00]
      exact isWHomogDeg_zero _ _
  · rw [C.evalWire_add hWF (rfl : C.gates[2]? = some (.add 0 1)),
      C.evalWire_var 0 rfl, C.evalWire_var 0 rfl, h00]

/-- Multi-output computation predicate for all `n` first-position derivatives `(∂_0 f, …, ∂_{n-1} f)`. -/
def ComputesFirstDerivs {F : Type*} [Semiring F] {n : Nat}
    (C : NCArithDAG F n) (f : NCPoly F n) (outs : Fin n → Nat) : Prop :=
  ∀ k : Fin n, outs k < C.gates.length ∧ C.evalWire (outs k) = firstDeriv k f

/-- Constant-gate folding helper: replacing gate `v₀` (whose output equals `ncConst c`) with
`.const c` preserves `WellFormed`, every `evalWire`, and reduces `nonInputSize` by `1` whenever `v₀`
was a non-input gate with constant inputs (so `nonScalarSize` does not increase). -/
private theorem foldConstGate_constChildren {F : Type*} [Semiring F] {n : Nat}
    (C : NCArithDAG F n) (hWF : C.WellFormed = true) (v₀ : Nat) (hv₀ : v₀ < C.gates.length)
    (hni₀ : (C.gates[v₀]'hv₀).isNonInput = true) (c : F)
    (hceval : C.evalWire v₀ = ncConst c) (hns₀ : ¬ C.isNonScalarAt v₀) :
    let C₁ : NCArithDAG F n := ⟨C.gates.set v₀ (.const c)⟩
    C₁.WellFormed = true ∧
    C₁.nonInputSize < C.nonInputSize ∧
    C₁.nonScalarSize ≤ C.nonScalarSize ∧
    (∀ u : Nat, u < C.gates.length → C₁.evalWire u = C.evalWire u) := by
  classical
  let C₁ : NCArithDAG F n := ⟨C.gates.set v₀ (.const c)⟩
  have hWF1 : C₁.WellFormed = true := by
    unfold NCArithDAG.WellFormed
    refine NCArithDAG.flatGatesValid_of_forall 0 C₁.gates fun j hj => ?_
    have hjC : j < C.gates.length := by simpa [C₁] using hj
    by_cases hjv : j = v₀
    · subst hjv
      simp [C₁, List.getElem_set_self, NCFlatGate.valid]
    · simp only [C₁, List.getElem_set_ne (Ne.symm hjv), Nat.zero_add]
      exact NCArithDAG.dag_valid_at C hWF j hjC
  have heval : ∀ u : Nat, u < C.gates.length → C₁.evalWire u = C.evalWire u := by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
        intro hu
        by_cases huv : u = v₀
        · subst huv
          rw [C₁.evalWire_const c (by simp [C₁, hv₀]), hceval]
        · have hgC : C.gates[u]? = some (C.gates[u]'hu) := List.getElem?_eq_getElem hu
          have hg1 : C₁.gates[u]? = some (C.gates[u]'hu) := by
            simp [C₁, List.getElem?_set_ne (Ne.symm huv), hgC]
          cases hcu : C.gates[u]'hu with
          | const d => rw [hcu] at hgC hg1; rw [C₁.evalWire_const d hg1, C.evalWire_const d hgC]
          | var i => rw [hcu] at hgC hg1; rw [C₁.evalWire_var i hg1, C.evalWire_var i hgC]
          | add a b =>
              rw [hcu] at hgC hg1
              have hva := NCArithDAG.dag_valid_at C hWF u hu
              rw [hcu] at hva
              simp only [NCFlatGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hva
              rw [C₁.evalWire_add hWF1 hg1, C.evalWire_add hWF hgC,
                ih a hva.1 (Nat.lt_trans hva.1 hu), ih b hva.2 (Nat.lt_trans hva.2 hu)]
          | mul a b =>
              rw [hcu] at hgC hg1
              have hva := NCArithDAG.dag_valid_at C hWF u hu
              rw [hcu] at hva
              simp only [NCFlatGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hva
              rw [C₁.evalWire_mul hWF1 hg1, C.evalWire_mul hWF hgC,
                ih a hva.1 (Nat.lt_trans hva.1 hu), ih b hva.2 (Nat.lt_trans hva.2 hu)]
  have hsplit_ni : ∀ (p : NCFlatGate F n → Bool) (l : List (NCFlatGate F n))
      (k : Nat) (hk : k < l.length) (x : NCFlatGate F n),
      (p x = false) → (p (l[k]'hk) = true) →
      ((l.set k x).filter p).length < (l.filter p).length := by
    intro p l k hk x hpx hpk
    induction l generalizing k with
    | nil => simp at hk
    | cons a t ih =>
        cases k with
        | zero =>
            simp only [List.getElem_cons_zero] at hpk
            simp [List.set_cons_zero, hpx, hpk]
        | succ m =>
            have hm : m < t.length := by simpa using hk
            have ih' := ih m hm (by simpa using hpk)
            simp only [List.set_cons_succ, List.filter_cons]
            split_ifs <;> simp <;> omega
  have hni1 : C₁.nonInputSize < C.nonInputSize :=
    hsplit_ni NCFlatGate.isNonInput C.gates v₀ hv₀ (.const c) rfl hni₀
  have hns1 : C₁.nonScalarSize ≤ C.nonScalarSize := by
    unfold NCArithDAG.nonScalarSize
    have hlen : C₁.gates.length = C.gates.length := by simp [C₁]
    rw [hlen]
    refine Nat.le_trans ?_ (le_refl _)
    clear hlen
    have hpt : ∀ u : Nat, u ∈ List.range C.gates.length →
        (decide (C₁.isNonScalarAt u) = true → decide (C.isNonScalarAt u) = true) := by
      intro u hu hdec
      simp only [List.mem_range] at hu
      simp only [decide_eq_true_eq] at hdec ⊢
      by_cases huv : u = v₀
      · subst huv
        rcases hdec with ⟨a, b, hg, _⟩
        simp [C₁, hv₀] at hg
      · rcases hdec with ⟨a, b, hg, ha, hb⟩
        have hg' : C.gates[u]? = some (.mul a b) := by
          simpa [C₁, List.getElem?_set_ne (Ne.symm huv)] using hg
        have hva := NCArithDAG.dag_valid_at C hWF u hu
        have hg_eq : C.gates[u]'hu = .mul a b := by
          rw [← Option.some.injEq, ← List.getElem?_eq_getElem hu]; exact hg'
        rw [hg_eq] at hva
        simp only [NCFlatGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hva
        rw [heval a (Nat.lt_trans hva.1 hu)] at ha
        rw [heval b (Nat.lt_trans hva.2 hu)] at hb
        exact ⟨a, b, hg', ha, hb⟩
    have hfilter_le : ∀ (L : List Nat) (p q : Nat → Bool),
        (∀ x ∈ L, p x = true → q x = true) → (L.filter p).length ≤ (L.filter q).length := by
      intro L p q hpq
      induction L with
      | nil => simp
      | cons a t ih =>
          have h1 := hpq a (by simp)
          have h2 := ih fun x hx => hpq x (by simp [hx])
          simp only [List.filter_cons]
          by_cases hpa : p a = true <;> by_cases hqa : q a = true <;>
            simp [hpa, hqa] at h1 ⊢ <;> omega
    exact hfilter_le (List.range C.gates.length) _ _ hpt
  exact ⟨hWF1, hni1, hns1, heval⟩

/-- Remap variables in an `NCFlatGate` via `f : Fin n → Fin m`. -/
private def mapGateVar {F : Type*} {n m : Nat} (f : Fin n → Fin m) :
    NCFlatGate F n → NCFlatGate F m
  | .const c => .const c
  | .var i => .var (f i)
  | .add a b => .add a b
  | .mul a b => .mul a b

private theorem mapGateVar_valid {F : Type*} {n m idx : Nat} (f : Fin n → Fin m)
    (g : NCFlatGate F n) : (mapGateVar f g).valid idx = g.valid idx := by
  cases g <;> rfl

/-- Lift a well-formed DAG over `Fin n` to `Fin (n + 1)` by shifting variables `i ↦ i.succ` and
replacing gate `v₀` with variable `0`. -/
private def liftVar0DAG {F : Type*} {n : Nat} (C : NCArithDAG F n) (v₀ : Nat) :
    NCArithDAG F (n + 1) :=
  ⟨C.gates.mapIdx fun u g => if u = v₀ then .var 0 else mapGateVar Fin.succ g⟩

private theorem liftVar0DAG_wellFormed {F : Type*} {n : Nat} (C : NCArithDAG F n)
    (hWF : C.WellFormed = true) (v₀ : Nat) :
    (liftVar0DAG C v₀).WellFormed = true := by
  unfold NCArithDAG.WellFormed
  refine NCArithDAG.flatGatesValid_of_forall 0 (liftVar0DAG C v₀).gates fun j hj => ?_
  have hjC : j < C.gates.length := by simpa [liftVar0DAG] using hj
  simp only [liftVar0DAG, List.getElem_mapIdx, Nat.zero_add]
  split_ifs
  · rfl
  · rw [mapGateVar_valid]; exact NCArithDAG.dag_valid_at C hWF j hjC

private theorem liftVar0DAG_evalWire {F : Type*} [CommSemiring F] {n : Nat}
    (C : NCArithDAG F n) (hWF : C.WellFormed = true) (v₀ : Nat) :
    let C' := liftVar0DAG C v₀
    let vhat := C.evalWire v₀
    ∀ u : Nat, u < C.gates.length → substVar0 vhat (C'.evalWire u) = C.evalWire u := by
  intro C' vhat u
  have hWF' := liftVar0DAG_wellFormed C hWF v₀
  induction u using Nat.strong_induction_on with
  | h u ih =>
      intro hu
      have hg? : C'.gates[u]? = some (if u = v₀ then .var 0
          else mapGateVar Fin.succ (C.gates[u]'hu)) := by
        simp [C', liftVar0DAG, hu]
      by_cases huv : u = v₀
      · subst huv
        simp only [↓reduceIte] at hg?
        rw [C'.evalWire_var 0 hg?, substVar0_ncVar_zero]
      · simp only [huv, ↓reduceIte] at hg?
        have hgC : C.gates[u]? = some (C.gates[u]'hu) := List.getElem?_eq_getElem hu
        cases hcu : C.gates[u]'hu with
        | const c =>
            rw [hcu, mapGateVar] at hg?; rw [hcu] at hgC
            rw [C'.evalWire_const c hg?, C.evalWire_const c hgC, substVar0_ncConst]
        | var i =>
            rw [hcu, mapGateVar] at hg?; rw [hcu] at hgC
            rw [C'.evalWire_var i.succ hg?, C.evalWire_var i hgC, substVar0_ncVar_succ]
        | add a b =>
            rw [hcu, mapGateVar] at hg?; rw [hcu] at hgC
            have hva := NCArithDAG.dag_valid_at C hWF u hu
            rw [hcu] at hva
            simp only [NCFlatGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hva
            rw [C'.evalWire_add hWF' hg?, C.evalWire_add hWF hgC, substVar0_add,
              ih a hva.1 (Nat.lt_trans hva.1 hu), ih b hva.2 (Nat.lt_trans hva.2 hu)]
        | mul a b =>
            rw [hcu, mapGateVar] at hg?; rw [hcu] at hgC
            have hva := NCArithDAG.dag_valid_at C hWF u hu
            rw [hcu] at hva
            simp only [NCFlatGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hva
            rw [C'.evalWire_mul hWF' hg?, C.evalWire_mul hWF hgC, substVar0_mul,
              ih a hva.1 (Nat.lt_trans hva.1 hu), ih b hva.2 (Nat.lt_trans hva.2 hu)]

private theorem liftVar0DAG_isWHomogDeg {F : Type*} [Semiring F] {n : Nat}
    {w : Fin n → Nat} (S : SyntacticWHomogDAG F n w) (v₀ : Nat) :
    let C' := liftVar0DAG S.dag v₀
    let w' : Fin (n + 1) → Nat := Fin.cases (S.wt.getD v₀ 0) w
    ∀ u : Nat, u < S.dag.gates.length → IsWHomogDeg w' (S.wt.getD u 0) (C'.evalWire u) := by
  intro C' w' u
  have hWF' := liftVar0DAG_wellFormed S.dag S.wf v₀
  induction u using Nat.strong_induction_on with
  | h u ih =>
      intro hu
      have hg? : C'.gates[u]? = some (if u = v₀ then .var 0
          else mapGateVar Fin.succ (S.dag.gates[u]'hu)) := by
        simp [C', liftVar0DAG, hu]
      by_cases huv : u = v₀
      · subst huv
        simp only [↓reduceIte] at hg?
        rw [C'.evalWire_var 0 hg?]
        simpa [w'] using isWHomogDeg_ncVar w' 0
      · simp only [huv, ↓reduceIte] at hg?
        have hok := S.wt_ok u hu
        have hva := NCArithDAG.dag_valid_at S.dag S.wf u hu
        cases hcu : S.dag.gates[u]'hu with
        | const c =>
            rw [hcu, mapGateVar] at hg?; rw [hcu] at hok
            rw [C'.evalWire_const c hg?]
            rcases hok with rfl | hw0
            · have hz : ncConst (n := n + 1) (0 : F) = 0 := ncCoeff_ext fun t => by simp
              rw [hz]; exact isWHomogDeg_zero w' _
            · rw [hw0]; exact isWHomogDeg_ncConst w' c
        | var i =>
            rw [hcu, mapGateVar] at hg?; rw [hcu] at hok
            rw [C'.evalWire_var i.succ hg?, hok]
            simpa [w'] using isWHomogDeg_ncVar w' i.succ
        | add a b =>
            rw [hcu, mapGateVar] at hg?; rw [hcu] at hok hva
            dsimp only at hok
            simp only [NCFlatGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hva
            rw [C'.evalWire_add hWF' hg?]
            have ha := ih a hva.1 (Nat.lt_trans hva.1 hu)
            have hb := ih b hva.2 (Nat.lt_trans hva.2 hu)
            rw [hok.1] at ha; rw [hok.2] at hb
            exact isWHomogDeg_add ha hb
        | mul a b =>
            rw [hcu, mapGateVar] at hg?; rw [hcu] at hok hva
            dsimp only at hok
            simp only [NCFlatGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hva
            rw [C'.evalWire_mul hWF' hg?]
            have ha := ih a hva.1 (Nat.lt_trans hva.1 hu)
            have hb := ih b hva.2 (Nat.lt_trans hva.2 hu)
            rw [← hok]
            exact isWHomogDeg_mul ha hb

private theorem take_filter_length_eq_range {α : Type*} (l : List α) (p : α → Bool) :
    ∀ m : Nat, m ≤ l.length →
      ((l.take m).filter p).length =
      ((List.range m).filter (fun i => match l[i]? with | some x => p x | none => false)).length
  | 0, _ => rfl
  | m + 1, hm => by
      rw [List.take_succ_eq_append_getElem hm, List.filter_append, List.length_append,
        take_filter_length_eq_range l p m (Nat.le_of_succ_le hm),
        List.range_succ, List.filter_append, List.length_append]
      congr 1
      simp only [List.filter_cons, List.filter_nil, List.getElem?_eq_getElem hm]
      cases p (l[m]'hm) <;> rfl

private theorem range_filter_le (L : Nat) (p q : Nat → Bool)
    (himp : ∀ u : Nat, u < L → p u = true → q u = true) :
    ((List.range L).filter p).length ≤ ((List.range L).filter q).length := by
  induction L with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append,
        List.filter_append, List.length_append]
      have ih' := ih fun u hu => himp u (by omega)
      have hm := himp m (by omega)
      simp only [List.filter_cons, List.filter_nil]
      by_cases hpm : p m = true <;> by_cases hqm : q m = true <;>
        simp [hpm, hqm] at hm ⊢ <;> omega

private theorem range_filter_lt (L : Nat) (p q : Nat → Bool)
    (himp : ∀ u : Nat, u < L → p u = true → q u = true)
    (v₀ : Nat) (hv₀ : v₀ < L) (hp0 : p v₀ = false) (hq0 : q v₀ = true) :
    ((List.range L).filter p).length + 1 ≤ ((List.range L).filter q).length := by
  induction L with
  | zero => omega
  | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append,
        List.filter_append, List.length_append]
      by_cases hvm : v₀ = m
      · subst hvm
        have hle := range_filter_le v₀ p q fun u hu => himp u (by omega)
        simp only [List.filter_cons, List.filter_nil, hp0, hq0, Bool.false_eq_true, ↓reduceIte,
          List.length_nil, List.length_cons]
        omega
      · have ih' := ih (fun u hu => himp u (by omega)) (by omega)
        have hm := himp m (by omega)
        simp only [List.filter_cons, List.filter_nil]
        by_cases hpm : p m = true <;> by_cases hqm : q m = true <;>
          simp [hpm, hqm] at hm ⊢ <;> omega

private theorem liftVar0DAG_sizes {F : Type*} [CommSemiring F] {n : Nat} {w : Fin n → Nat}
    (S : SyntacticWHomogDAG F n w) (hw : ∀ i, 0 < w i) (v₀ : Nat) (hv₀ : v₀ < S.dag.gates.length)
    (hni₀ : (S.dag.gates[v₀]'hv₀).isNonInput = true) (hwt₀ : 0 < S.wt.getD v₀ 0)
    (hnz : ∀ u : Nat, u < S.dag.gates.length →
      S.dag.evalWire u = 0 → S.dag.gates[u]? = some (.const 0)) :
    (liftVar0DAG S.dag v₀).nonInputSize < S.dag.nonInputSize ∧
    (liftVar0DAG S.dag v₀).nonScalarSize ≤
      S.dag.nonScalarSize - (by classical exact if S.dag.isNonScalarAt v₀ then 1 else 0) := by
  classical
  let C' := liftVar0DAG S.dag v₀
  let w' : Fin (n + 1) → Nat := Fin.cases (S.wt.getD v₀ 0) w
  have hw' : ∀ j : Fin (n + 1), 0 < w' j := fun j => Fin.cases hwt₀ hw j
  have hlen : C'.gates.length = S.dag.gates.length := by simp [C', liftVar0DAG]
  have hni_lt : C'.nonInputSize < S.dag.nonInputSize := by
    unfold NCArithDAG.nonInputSize
    have h1 := take_filter_length_eq_range C'.gates NCFlatGate.isNonInput C'.gates.length (le_refl _)
    have h2 := take_filter_length_eq_range S.dag.gates NCFlatGate.isNonInput S.dag.gates.length (le_refl _)
    rw [List.take_length] at h1 h2
    rw [h1, h2, hlen]
    refine range_filter_lt S.dag.gates.length _ _ (fun u hu hpu => ?_) v₀ hv₀ ?_ ?_
    · by_cases huv : u = v₀
      · subst huv; simp [C', liftVar0DAG, hu, NCFlatGate.isNonInput] at hpu
      · simp only [C', liftVar0DAG, List.getElem?_mapIdx, List.getElem?_eq_getElem hu,
          Option.map_some, huv, ↓reduceIte] at hpu ⊢
        cases hgu : S.dag.gates[u]'hu <;>
          simp [hgu, mapGateVar, NCFlatGate.isNonInput] at hpu ⊢
    · simp [hv₀, C', liftVar0DAG, NCFlatGate.isNonInput]
    · simp [hv₀, hni₀]
  have hconst_back : ∀ u : Nat, u < S.dag.gates.length →
      NCArithDAG.IsConstNCPoly (S.dag.evalWire u) → NCArithDAG.IsConstNCPoly (C'.evalWire u) := by
    intro u hu ⟨c, hce⟩
    by_cases hc0 : c = 0
    · subst hc0
      have hu0 : S.dag.evalWire u = 0 := by rw [hce, ncConst_zero]
      have hg0 := hnz u hu hu0
      have huv : u ≠ v₀ := by
        intro heq
        subst u
        rw [List.getElem?_eq_getElem hv₀] at hg0
        cases hgv : S.dag.gates[v₀]'hv₀ <;>
          simp [hgv, NCFlatGate.isNonInput] at hni₀ hg0
      have hgu : S.dag.gates[u]'hu = .const 0 := by
        rw [← Option.some.injEq, ← List.getElem?_eq_getElem hu]; exact hg0
      have hg0' : C'.gates[u]? = some (.const 0) := by
        simp [C', liftVar0DAG, hu, huv, hgu, mapGateVar]
      exact ⟨0, C'.evalWire_const 0 hg0'⟩
    · have hunz : S.dag.evalWire u ≠ 0 := fun hz => by
        have hce' := congrArg (ncCoeff ([] : List (Fin n))) (hce.symm.trans hz)
        simp [ncCoeff_ncConst] at hce'
        exact hc0 hce'
      have hwt_u : S.wt.getD u 0 = 0 :=
        isWHomogDeg_unique hunz (S.evalWire_isWHomogDeg u hu) (hce ▸ isWHomogDeg_ncConst w c)
      have hCu := liftVar0DAG_isWHomogDeg S v₀ u hu
      rw [hwt_u] at hCu
      exact (isWHomogDeg_zero_iff_isConst hw' (C'.evalWire u)).mp hCu
  have hns_imp : ∀ u : Nat, u < S.dag.gates.length →
      C'.isNonScalarAt u → (u ≠ v₀ ∧ S.dag.isNonScalarAt u) := by
    intro u hu ⟨a, b, hgu, ha, hb⟩
    have huv : u ≠ v₀ := fun heq => by subst heq; simp [C', liftVar0DAG, hu] at hgu
    refine ⟨huv, ?_⟩
    have hguS : S.dag.gates[u]? = some (.mul a b) := by
      simp only [C', liftVar0DAG, List.getElem?_mapIdx, List.getElem?_eq_getElem hu, Option.map_some,
        huv, ↓reduceIte, Option.some.injEq] at hgu
      cases hcg : S.dag.gates[u]'hu with
      | const _ => simp [hcg, mapGateVar] at hgu
      | var _ => simp [hcg, mapGateVar] at hgu
      | add _ _ => simp [hcg, mapGateVar] at hgu
      | mul a' b' =>
          simp only [hcg, mapGateVar, NCFlatGate.mul.injEq] at hgu
          rw [List.getElem?_eq_getElem hu, hcg, hgu.1, hgu.2]
    have hva := NCArithDAG.dag_valid_at S.dag S.wf u hu
    have hge : S.dag.gates[u]'hu = .mul a b := by
      rw [← Option.some.injEq, ← List.getElem?_eq_getElem hu]; exact hguS
    rw [hge] at hva
    simp only [NCFlatGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hva
    exact ⟨a, b, hguS,
      fun hca => ha (hconst_back a (Nat.lt_trans hva.1 hu) hca),
      fun hcb => hb (hconst_back b (Nat.lt_trans hva.2 hu) hcb)⟩
  have hns_le : C'.nonScalarSize ≤
      S.dag.nonScalarSize - (if S.dag.isNonScalarAt v₀ then 1 else 0) := by
    unfold NCArithDAG.nonScalarSize
    rw [hlen]
    by_cases hns0 : S.dag.isNonScalarAt v₀
    · simp only [hns0, ↓reduceIte]
      have hlt := range_filter_lt S.dag.gates.length
        (fun u => decide (C'.isNonScalarAt u)) (fun u => decide (S.dag.isNonScalarAt u))
        (fun u hu h => by simp only [decide_eq_true_eq] at h ⊢; exact (hns_imp u hu h).2)
        v₀ hv₀
        (by simp only [decide_eq_false_iff_not]; intro h; exact (hns_imp v₀ hv₀ h).1 rfl)
        (by simp [hns0])
      omega
    · simp only [hns0, ↓reduceIte, Nat.sub_zero]
      exact range_filter_le S.dag.gates.length
        (fun u => decide (C'.isNonScalarAt u)) (fun u => decide (S.dag.isNonScalarAt u))
        fun u hu h => by simp only [decide_eq_true_eq] at h ⊢; exact (hns_imp u hu h).2
  exact ⟨hni_lt, hns_le⟩

/-- Predicate testing whether a gate over `Fin (n + 1)` is `.var 0`. -/
private def isVar0Gate {F : Type*} {n : Nat} : NCFlatGate F (n + 1) → Bool
  | .var j => j == 0
  | _ => false

/-- Wire-remapping substitution `D' → C_sub`: redirects `.var 0` gates in `D'` directly to
`vhatWire` without adding any non-input gates. -/
private def targetWire {F : Type*} {n : Nat} (gList : List (NCFlatGate F (n + 1)))
    (prefixLen vhatWire p : Nat) : Nat :=
  if (gList[p]?.map isVar0Gate).getD false then vhatWire else prefixLen + p

private def mapSubstGate {F : Type*} [Semiring F] {n : Nat}
    (gList : List (NCFlatGate F (n + 1))) (prefixLen vhatWire : Nat) :
    NCFlatGate F (n + 1) → NCFlatGate F n
  | .const c => .const c
  | .var j => Fin.cases (.const 0) (fun i => .var i) j
  | .add a b => .add (targetWire gList prefixLen vhatWire a) (targetWire gList prefixLen vhatWire b)
  | .mul a b => .mul (targetWire gList prefixLen vhatWire a) (targetWire gList prefixLen vhatWire b)

private theorem mapSubstGate_isNonInput {F : Type*} [Semiring F] {n : Nat}
    (gList : List (NCFlatGate F (n + 1))) (prefixLen vhatWire : Nat) (g : NCFlatGate F (n + 1)) :
    (mapSubstGate gList prefixLen vhatWire g).isNonInput = g.isNonInput := by
  cases g with
  | const _ => rfl
  | var j => refine Fin.cases rfl (fun _ => rfl) j
  | add _ _ => rfl
  | mul _ _ => rfl

private theorem substBlock_wellFormed_and_eval {F : Type*} [CommSemiring F] {n : Nat}
    (P : NCArithDAG F n) (hPwf : P.WellFormed = true)
    (vhatWire : Nat) (hvhat : vhatWire < P.gates.length)
    (D' : NCArithDAG F (n + 1)) (hDwf : D'.WellFormed = true) :
    let vhat := P.evalWire vhatWire
    let Csub : NCArithDAG F n :=
      ⟨P.gates ++ D'.gates.map (mapSubstGate D'.gates P.gates.length vhatWire)⟩
    Csub.WellFormed = true ∧
    Csub.nonInputSize = P.nonInputSize + D'.nonInputSize ∧
    Csub.nonScalarSize ≤ P.nonScalarSize + D'.nonScalarSize ∧
    (∀ u : Nat, u < P.gates.length → Csub.evalWire u = P.evalWire u) ∧
    (∀ p : Nat, p < D'.gates.length →
      Csub.evalWire (targetWire D'.gates P.gates.length vhatWire p) = substVar0 vhat (D'.evalWire p)) := by
  classical
  intro vhat Csub
  have hCsub_len : Csub.gates.length = P.gates.length + D'.gates.length := by simp [Csub]
  have hWF : Csub.WellFormed = true := by
    unfold NCArithDAG.WellFormed
    have hPwf' : flatGatesValid 0 P.gates = true := hPwf
    rw [flatGatesValid_append, hPwf', Bool.true_and]
    refine NCArithDAG.flatGatesValid_of_forall _ _ fun p hp => ?_
    have hpD : p < D'.gates.length := by simpa using hp
    have hvalD := NCArithDAG.dag_valid_at D' hDwf p hpD
    simp only [List.getElem_map, Nat.zero_add]
    have htw_lt : ∀ x : Nat, x < p →
        targetWire D'.gates P.gates.length vhatWire x < P.gates.length + p := by
      intro x hxp
      unfold targetWire
      split_ifs <;> omega
    cases hgd : D'.gates[p]'hpD with
    | const c => rfl
    | var j => refine Fin.cases rfl (fun _ => rfl) j
    | add a b =>
        rw [hgd] at hvalD
        simp only [NCFlatGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalD
        simp [mapSubstGate, NCFlatGate.valid, htw_lt a hvalD.1, htw_lt b hvalD.2]
    | mul a b =>
        rw [hgd] at hvalD
        simp only [NCFlatGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalD
        simp [mapSubstGate, NCFlatGate.valid, htw_lt a hvalD.1, htw_lt b hvalD.2]
  have hni : Csub.nonInputSize = P.nonInputSize + D'.nonInputSize := by
    unfold NCArithDAG.nonInputSize
    rw [List.filter_append, List.length_append, List.filter_map]
    have hcomp : NCFlatGate.isNonInput ∘ mapSubstGate D'.gates P.gates.length vhatWire =
        NCFlatGate.isNonInput := funext (mapSubstGate_isNonInput D'.gates P.gates.length vhatWire)
    rw [hcomp, List.length_map]
  have hpref_eval : ∀ u : Nat, u < P.gates.length → Csub.evalWire u = P.evalWire u :=
    fun u hu => NCArithDAG.evalWire_append_left P.gates _ hu
  have hsub_eval : ∀ p : Nat, p < D'.gates.length →
      Csub.evalWire (targetWire D'.gates P.gates.length vhatWire p) =
        substVar0 vhat (D'.evalWire p) := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
        intro hp
        have hgD : D'.gates[p]? = some (D'.gates[p]'hp) := List.getElem?_eq_getElem hp
        have hgSub : Csub.gates[P.gates.length + p]? =
            some (mapSubstGate D'.gates P.gates.length vhatWire (D'.gates[p]'hp)) := by
          simp [Csub, hp]
        cases hdp : D'.gates[p]'hp with
        | const c =>
            rw [hdp] at hgD hgSub
            have htw : targetWire D'.gates P.gates.length vhatWire p = P.gates.length + p := by
              simp [targetWire, hgD, isVar0Gate]
            rw [htw, Csub.evalWire_const c hgSub, D'.evalWire_const c hgD, substVar0_ncConst]
        | var j =>
            rw [hdp] at hgD hgSub
            cases j using Fin.cases with
            | zero =>
                have htw : targetWire D'.gates P.gates.length vhatWire p = vhatWire := by
                  simp [targetWire, hgD, isVar0Gate]
                rw [htw, hpref_eval vhatWire hvhat, D'.evalWire_var 0 hgD, substVar0_ncVar_zero]
            | succ i =>
                have htw : targetWire D'.gates P.gates.length vhatWire p = P.gates.length + p := by
                  simp [targetWire, hgD, isVar0Gate, Fin.succ_ne_zero]
                simp only [mapSubstGate, Fin.cases_succ] at hgSub
                rw [htw, Csub.evalWire_var i hgSub, D'.evalWire_var i.succ hgD, substVar0_ncVar_succ]
        | add a b =>
            rw [hdp] at hgD hgSub
            have htw : targetWire D'.gates P.gates.length vhatWire p = P.gates.length + p := by
              simp [targetWire, hgD, isVar0Gate]
            have hva := NCArithDAG.dag_valid_at D' hDwf p hp
            rw [hdp] at hva
            simp only [NCFlatGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hva
            rw [htw, Csub.evalWire_add hWF hgSub, D'.evalWire_add hDwf hgD, substVar0_add,
              ih a hva.1 (Nat.lt_trans hva.1 hp), ih b hva.2 (Nat.lt_trans hva.2 hp)]
        | mul a b =>
            rw [hdp] at hgD hgSub
            have htw : targetWire D'.gates P.gates.length vhatWire p = P.gates.length + p := by
              simp [targetWire, hgD, isVar0Gate]
            have hva := NCArithDAG.dag_valid_at D' hDwf p hp
            rw [hdp] at hva
            simp only [NCFlatGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hva
            rw [htw, Csub.evalWire_mul hWF hgSub, D'.evalWire_mul hDwf hgD, substVar0_mul,
              ih a hva.1 (Nat.lt_trans hva.1 hp), ih b hva.2 (Nat.lt_trans hva.2 hp)]
  have hns : Csub.nonScalarSize ≤ P.nonScalarSize + D'.nonScalarSize := by
    unfold NCArithDAG.nonScalarSize
    rw [hCsub_len, List.range_add, List.filter_append, List.length_append]
    refine Nat.add_le_add ?_ ?_
    · have hcongr : (List.range P.gates.length).filter (fun v => decide (Csub.isNonScalarAt v)) =
          (List.range P.gates.length).filter (fun v => decide (P.isNonScalarAt v)) := by
        refine List.filter_congr fun u hu => ?_
        simp only [List.mem_range] at hu
        have heq : Csub.isNonScalarAt u ↔ P.isNonScalarAt u := by
          have hg? : Csub.gates[u]? = P.gates[u]? := List.getElem?_append_left hu
          constructor
          · rintro ⟨a, b, hgu, ha, hb⟩
            rw [hg?] at hgu
            have hva := NCArithDAG.dag_valid_at P hPwf u hu
            have hge : P.gates[u]'hu = .mul a b := by
              rw [← Option.some.injEq, ← List.getElem?_eq_getElem hu]; exact hgu
            rw [hge] at hva
            simp only [NCFlatGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hva
            rw [hpref_eval a (Nat.lt_trans hva.1 hu)] at ha
            rw [hpref_eval b (Nat.lt_trans hva.2 hu)] at hb
            exact ⟨a, b, hgu, ha, hb⟩
          · rintro ⟨a, b, hgu, ha, hb⟩
            have hva := NCArithDAG.dag_valid_at P hPwf u hu
            have hge : P.gates[u]'hu = .mul a b := by
              rw [← Option.some.injEq, ← List.getElem?_eq_getElem hu]; exact hgu
            rw [hge] at hva
            simp only [NCFlatGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hva
            refine ⟨a, b, hg?.symm ▸ hgu, ?_, ?_⟩
            · rwa [hpref_eval a (Nat.lt_trans hva.1 hu)]
            · rwa [hpref_eval b (Nat.lt_trans hva.2 hu)]
        simp only [heq]
      rw [hcongr]
    · rw [List.filter_map, List.length_map]
      have hsub_ns : ∀ p : Nat, p < D'.gates.length →
          (Csub.isNonScalarAt (P.gates.length + p) → D'.isNonScalarAt p) := by
        intro p hp ⟨a', b', hgSub, ha', hb'⟩
        have hget : Csub.gates[P.gates.length + p]? =
            some (mapSubstGate D'.gates P.gates.length vhatWire (D'.gates[p]'hp)) := by
          simp [Csub, hp]
        rw [hget, Option.some.injEq] at hgSub
        cases hdp : D'.gates[p]'hp with
        | const _ => simp [hdp, mapSubstGate] at hgSub
        | var j =>
            cases j using Fin.cases with
            | zero => simp [hdp, mapSubstGate] at hgSub
            | succ i => simp [hdp, mapSubstGate] at hgSub
        | add _ _ => simp [hdp, mapSubstGate] at hgSub
        | mul a b =>
            simp only [hdp, mapSubstGate, NCFlatGate.mul.injEq] at hgSub
            rcases hgSub with ⟨rfl, rfl⟩
            have hva := NCArithDAG.dag_valid_at D' hDwf p hp
            rw [hdp] at hva
            simp only [NCFlatGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hva
            rw [hsub_eval a (Nat.lt_trans hva.1 hp)] at ha'
            rw [hsub_eval b (Nat.lt_trans hva.2 hp)] at hb'
            refine ⟨a, b, by rw [List.getElem?_eq_getElem hp, hdp], ?_, ?_⟩
            · exact fun hc => ha' (substVar0_isConstNCPoly vhat hc)
            · exact fun hc => hb' (substVar0_isConstNCPoly vhat hc)
      have hfilter_le : ∀ (L : List Nat),
          (∀ x ∈ L, x < D'.gates.length) →
          (L.filter (fun p => decide (Csub.isNonScalarAt (P.gates.length + p)))).length ≤
            (L.filter (fun p => decide (D'.isNonScalarAt p))).length := by
        intro L hL
        induction L with
        | nil => simp
        | cons x t ih =>
            have hx := hsub_ns x (hL x (by simp))
            have ht := ih fun y hy => hL y (by simp [hy])
            simp only [List.filter_cons]
            by_cases h1 : Csub.isNonScalarAt (P.gates.length + x) <;>
              by_cases h2 : D'.isNonScalarAt x
            · simp [h1, h2]; omega
            · exact absurd (hx h1) h2
            · simp [h1, h2]; omega
            · simp [h1, h2]; omega
      exact hfilter_le (List.range D'.gates.length) fun x hx => by simpa using hx
  exact ⟨hWF, hni, hns, hpref_eval, hsub_eval⟩

private theorem append_leaf_gate {F : Type*} [Semiring F] {n : Nat} {w : Fin n → Nat}
    (D : NCArithDAG F n) (hDwf : D.WellFormed = true) (hDhom : D.IsWHomogCircuit w)
    (g : NCFlatGate F n) (hg : (∃ c : F, g = .const c) ∨ ∃ j : Fin n, g = .var j) :
    let D' : NCArithDAG F n := ⟨D.gates ++ [g]⟩
    D'.WellFormed = true ∧ D'.IsWHomogCircuit w ∧
    D'.nonInputSize = D.nonInputSize ∧ D'.nonScalarSize = D.nonScalarSize ∧
    (∀ u < D.gates.length, D'.evalWire u = D.evalWire u) := by
  intro D'
  have hgni : g.isNonInput = false := by rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hgVal : g.valid D.gates.length = true := by rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hWF : D'.WellFormed = true := by
    unfold NCArithDAG.WellFormed; rw [flatGatesValid_append]
    have h0 : flatGatesValid 0 D.gates = true := hDwf
    simp [h0, flatGatesValid, hgVal]
  have hPref : ∀ u < D.gates.length, D'.evalWire u = D.evalWire u :=
    fun u hu => NCArithDAG.evalWire_append_left D.gates [g] hu
  have hghom : IsWHomog w (D'.evalWire D.gates.length) := by
    have hg? : D'.gates[D.gates.length]? = some g := by simp [D']
    rcases hg with ⟨c, rfl⟩ | ⟨j, rfl⟩
    · rw [D'.evalWire_const c hg?]; exact ⟨0, isWHomogDeg_ncConst w c⟩
    · rw [D'.evalWire_var j hg?]; exact ⟨w j, isWHomogDeg_ncVar w j⟩
  have hHom : D'.IsWHomogCircuit w := fun u hu => by
    have hu' : u < D.gates.length + 1 := by simpa [D'] using hu
    by_cases hlt : u < D.gates.length
    · rw [hPref u hlt]; exact hDhom u hlt
    · have : u = D.gates.length := by omega
      subst this; exact hghom
  have hni : D'.nonInputSize = D.nonInputSize := by
    rw [NCArithDAG.nonInputSize_append_singleton, hgni]; simp
  have hns : D'.nonScalarSize = D.nonScalarSize := by
    rw [NCArithDAG.nonScalarSize_append_singleton D hDwf g hgVal]
    have hnot : ¬ D'.isNonScalarAt D.gates.length := by
      rintro ⟨p, q, hpq, _⟩
      simp only [D', List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hpq
      rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpq
    simp [D', hnot]
  exact ⟨hWF, hHom, hni, hns, hPref⟩

private theorem append_add_gate {F : Type*} [Semiring F] {n : Nat} {w : Fin n → Nat}
    (D : NCArithDAG F n) (hDwf : D.WellFormed = true) (hDhom : D.IsWHomogCircuit w)
    (a b : Nat) (ha : a < D.gates.length) (hb : b < D.gates.length)
    (hsumHom : IsWHomog w (D.evalWire a + D.evalWire b)) :
    let D' : NCArithDAG F n := ⟨D.gates ++ [.add a b]⟩
    D'.WellFormed = true ∧ D'.IsWHomogCircuit w ∧
    D'.nonInputSize = D.nonInputSize + 1 ∧ D'.nonScalarSize = D.nonScalarSize ∧
    (∀ u < D.gates.length, D'.evalWire u = D.evalWire u) ∧
    D'.evalWire D.gates.length = D.evalWire a + D.evalWire b := by
  intro D'
  have hgVal : (NCFlatGate.add (F := F) (n := n) a b).valid D.gates.length = true := by
    simp [NCFlatGate.valid, ha, hb]
  have hWF : D'.WellFormed = true := by
    unfold NCArithDAG.WellFormed; rw [flatGatesValid_append]
    have h0 : flatGatesValid 0 D.gates = true := hDwf
    simp [h0, flatGatesValid, hgVal]
  have hPref : ∀ u < D.gates.length, D'.evalWire u = D.evalWire u :=
    fun u hu => NCArithDAG.evalWire_append_left D.gates [.add a b] hu
  have hEv : D'.evalWire D.gates.length = D.evalWire a + D.evalWire b := by
    rw [D'.evalWire_add hWF (a := a) (b := b) (by simp [D']), hPref a ha, hPref b hb]
  have hHom : D'.IsWHomogCircuit w := fun u hu => by
    have hu' : u < D.gates.length + 1 := by simpa [D'] using hu
    by_cases hlt : u < D.gates.length
    · rw [hPref u hlt]; exact hDhom u hlt
    · have : u = D.gates.length := by omega
      subst this; rwa [hEv]
  have hni : D'.nonInputSize = D.nonInputSize + 1 := by
    rw [NCArithDAG.nonInputSize_append_singleton]; rfl
  have hns : D'.nonScalarSize = D.nonScalarSize := by
    rw [NCArithDAG.nonScalarSize_append_singleton D hDwf (.add a b) hgVal]
    have hnot : ¬ D'.isNonScalarAt D.gates.length := by
      rintro ⟨p, q, hpq, _⟩; simp [D'] at hpq
    simp [D', hnot]
  exact ⟨hWF, hHom, hni, hns, hPref, hEv⟩

private theorem append_mul_gate {F : Type*} [Semiring F] {n : Nat} {w : Fin n → Nat}
    (D : NCArithDAG F n) (hDwf : D.WellFormed = true) (hDhom : D.IsWHomogCircuit w)
    (a b : Nat) (ha : a < D.gates.length) (hb : b < D.gates.length) :
    let D' : NCArithDAG F n := ⟨D.gates ++ [.mul a b]⟩
    D'.WellFormed = true ∧ D'.IsWHomogCircuit w ∧
    D'.nonInputSize = D.nonInputSize + 1 ∧
    D'.nonScalarSize ≤ D.nonScalarSize +
      (by classical exact if NCArithDAG.IsConstNCPoly (D.evalWire a) then 0 else 1) ∧
    (∀ u < D.gates.length, D'.evalWire u = D.evalWire u) ∧
    D'.evalWire D.gates.length = D.evalWire a * D.evalWire b := by
  intro D'
  have hgVal : (NCFlatGate.mul (F := F) (n := n) a b).valid D.gates.length = true := by
    simp [NCFlatGate.valid, ha, hb]
  have hWF : D'.WellFormed = true := by
    unfold NCArithDAG.WellFormed; rw [flatGatesValid_append]
    have h0 : flatGatesValid 0 D.gates = true := hDwf
    simp [h0, flatGatesValid, hgVal]
  have hPref : ∀ u < D.gates.length, D'.evalWire u = D.evalWire u :=
    fun u hu => NCArithDAG.evalWire_append_left D.gates [.mul a b] hu
  have hEv : D'.evalWire D.gates.length = D.evalWire a * D.evalWire b := by
    rw [D'.evalWire_mul hWF (a := a) (b := b) (by simp [D']), hPref a ha, hPref b hb]
  have hHom : D'.IsWHomogCircuit w := fun u hu => by
    have hu' : u < D.gates.length + 1 := by simpa [D'] using hu
    by_cases hlt : u < D.gates.length
    · rw [hPref u hlt]; exact hDhom u hlt
    · have : u = D.gates.length := by omega
      subst this; rw [hEv]
      obtain ⟨da, hda⟩ := hDhom a ha
      obtain ⟨db, hdb⟩ := hDhom b hb
      exact ⟨da + db, isWHomogDeg_mul hda hdb⟩
  have hni : D'.nonInputSize = D.nonInputSize + 1 := by
    rw [NCArithDAG.nonInputSize_append_singleton]; rfl
  have hns : D'.nonScalarSize ≤ D.nonScalarSize +
      (by classical exact if NCArithDAG.IsConstNCPoly (D.evalWire a) then 0 else 1) := by
    classical
    rw [NCArithDAG.nonScalarSize_append_singleton D hDwf (.mul a b) hgVal]
    by_cases hca : NCArithDAG.IsConstNCPoly (D.evalWire a)
    · have hnot : ¬ D'.isNonScalarAt D.gates.length := by
        rintro ⟨p, q, hpq, hp, _⟩
        simp only [D', List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, NCFlatGate.mul.injEq] at hpq
        rcases hpq with ⟨rfl, rfl⟩
        rw [hPref a ha] at hp
        exact hp hca
      simp [D', hca, hnot]
    · simp only [hca, ↓reduceIte]; split_ifs <;> omega
  exact ⟨hWF, hHom, hni, hns, hPref, hEv⟩

private abbrev ChainRuleGoal {F : Type*} [Semiring F] {n : Nat}
    (C : NCArithDAG F n) (w : Fin n → Nat) (out : Nat) : Prop :=
  ∃ (C' : NCArithDAG F n) (outs : Fin n → Nat),
    C'.WellFormed = true ∧ C'.IsWHomogCircuit w ∧
    C'.nonInputSize ≤ 3 * C.nonInputSize ∧
    C'.nonScalarSize ≤ 2 * C.nonScalarSize ∧
    ComputesFirstDerivs C' (C.evalWire out) outs

private theorem claim12_ind {F : Type*} [Field F] :
    ∀ (N : Nat) {n : Nat} (w : Fin n → Nat), (∀ i, 0 < w i) →
      ∀ (C : NCArithDAG F n), C.WellFormed = true → C.IsWHomogCircuit w →
      C.nonInputSize ≤ N → ∀ out : Nat, out < C.gates.length →
      ¬ NCArithDAG.IsConstNCPoly (C.evalWire out) → ChainRuleGoal C w out := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      intro n w hw C hWF hHom hCN out hout hnc
      classical
      obtain ⟨S, wireMap, hSni, hSns, hmap, hnz⟩ := toSyntacticWHomogDAG C hWF hHom
      let outS := wireMap out
      have houtS : outS < S.dag.gates.length := (hmap out hout).1
      have hevalS : S.dag.evalWire outS = C.evalWire out := (hmap out hout).2.1
      have hncS : ¬ NCArithDAG.IsConstNCPoly (S.dag.evalWire outS) := hevalS.symm ▸ hnc
      have lift_bounds : ∀ (D : NCArithDAG F n) (outs : Fin n → Nat),
          D.WellFormed = true → D.IsWHomogCircuit w →
          D.nonInputSize ≤ 3 * S.dag.nonInputSize →
          D.nonScalarSize ≤ 2 * S.dag.nonScalarSize →
          ComputesFirstDerivs D (S.dag.evalWire outS) outs → ChainRuleGoal C w out := by
        intro D outs hDwf hDhom hDni hDns hDcomp
        refine ⟨D, outs, hDwf, hDhom, by omega, by omega, ?_⟩
        rwa [← hevalS]
      by_cases hni0 : S.dag.nonInputSize = 0
      · have hAllInput : ∀ (v : Nat) (hv : v < S.dag.gates.length),
            (S.dag.gates[v]'hv).isNonInput = false := by
          intro v hv
          by_contra htrue
          have hnin : S.dag.gates[v]'hv ∈ S.dag.gates.filter NCFlatGate.isNonInput := by
            rw [List.mem_filter]; exact ⟨List.getElem_mem hv, Bool.eq_true_of_not_eq_false htrue⟩
          have hpos : 0 < S.dag.nonInputSize := List.length_pos_of_mem hnin
          omega
        have hout_in := hAllInput outS houtS
        have hg_out : ∃ i₀ : Fin n, S.dag.gates[outS]? = some (.var i₀) := by
          cases hgo : S.dag.gates[outS]'houtS with
          | const c =>
              exfalso; apply hncS
              exact ⟨c, S.dag.evalWire_const c (by rw [List.getElem?_eq_getElem houtS, hgo])⟩
          | var i₀ => exact ⟨i₀, by rw [List.getElem?_eq_getElem houtS, hgo]⟩
          | add _ _ => simp [hgo, NCFlatGate.isNonInput] at hout_in
          | mul _ _ => simp [hgo, NCFlatGate.isNonInput] at hout_in
        rcases hg_out with ⟨i₀, hi₀⟩
        have heval_var : S.dag.evalWire outS = ncVar F i₀ := S.dag.evalWire_var i₀ hi₀
        let D0 : NCArithDAG F n := ⟨[.const 0, .const 1]⟩
        have hD0ni : D0.nonInputSize = 0 := by simp [D0, NCArithDAG.nonInputSize, NCFlatGate.isNonInput]
        have hD0ns : D0.nonScalarSize = 0 :=
          Nat.eq_zero_of_le_zero (hD0ni ▸ D0.nonScalarSize_le_nonInputSize)
        refine lift_bounds D0 (fun k => if k = i₀ then 1 else 0) rfl ?_ (by omega) (by omega) ?_
        · intro v hv
          have hv' : v = 0 ∨ v = 1 := by simp [D0] at hv; omega
          rcases hv' with rfl | rfl
          · rw [D0.evalWire_const 0 rfl]; exact ⟨0, isWHomogDeg_ncConst w 0⟩
          · rw [D0.evalWire_const 1 rfl]; exact ⟨0, isWHomogDeg_ncConst w 1⟩
        · intro k
          by_cases hk : k = i₀
          · subst hk; simp only [↓reduceIte, heval_var, firstDeriv_ncVar]
            exact ⟨by simp [D0], by rw [D0.evalWire_const 1 rfl, ncConst_one]⟩
          · have hk' : i₀ ≠ k := Ne.symm hk
            simp only [hk, hk', ↓reduceIte, heval_var, firstDeriv_ncVar]
            exact ⟨by simp [D0], by rw [D0.evalWire_const 0 rfl, ncConst_zero]⟩
      · have hni_pos : 0 < S.dag.nonInputSize := Nat.pos_of_ne_zero hni0
        have hfind : ∃ v₀ : Nat, ∃ hv₀ : v₀ < S.dag.gates.length,
            (S.dag.gates[v₀]'hv₀).isNonInput = true ∧
            ∀ (u : Nat) (hu : u < v₀),
              (S.dag.gates[u]'(Nat.lt_trans hu hv₀)).isNonInput = false := by
          have hex : ∃ v : Nat, ∃ hv : v < S.dag.gates.length, (S.dag.gates[v]'hv).isNonInput = true := by
            obtain ⟨g, hg⟩ := List.exists_mem_of_length_pos hni_pos
            rw [List.mem_filter, List.mem_iff_getElem] at hg
            rcases hg with ⟨⟨v, hv, rfl⟩, hni⟩
            exact ⟨v, hv, hni⟩
          let v₀ := Nat.find hex
          obtain ⟨hv₀, hni₀⟩ := Nat.find_spec hex
          refine ⟨v₀, hv₀, hni₀, fun u hu => ?_⟩
          by_contra hnot
          have hu_pos : Nat.find hex ≤ u := Nat.find_le ⟨Nat.lt_trans hu hv₀, Bool.eq_true_of_not_eq_false hnot⟩
          omega
        rcases hfind with ⟨v₀, hv₀, hni₀, hmin₀⟩
        have hlt_isConstOrVar : ∀ u : Nat, u < v₀ →
            (∃ c : F, S.dag.gates[u]? = some (.const c)) ∨
            (∃ i : Fin n, S.dag.gates[u]? = some (.var i)) := by
          intro u hu
          have hu_len := Nat.lt_trans hu hv₀
          have hu_in := hmin₀ u hu
          cases hgu : S.dag.gates[u]'hu_len with
          | const c => exact Or.inl ⟨c, by rw [List.getElem?_eq_getElem hu_len, hgu]⟩
          | var i => exact Or.inr ⟨i, by rw [List.getElem?_eq_getElem hu_len, hgu]⟩
          | add _ _ => simp [hgu, NCFlatGate.isNonInput] at hu_in
          | mul _ _ => simp [hgu, NCFlatGate.isNonInput] at hu_in
        have hv₀? : S.dag.gates[v₀]? = some (S.dag.gates[v₀]'hv₀) := List.getElem?_eq_getElem hv₀
        have hv₀_val := NCArithDAG.dag_valid_at S.dag S.wf v₀ hv₀
        have get_hv0nil : 0 < S.wt.getD v₀ 0 → ncCoeff [] (S.dag.evalWire v₀) = 0 := fun hwp =>
          (ncCoeff_nil_eq_zero_of_isWHomogDeg_pos hw (S.evalWire_isWHomogDeg v₀ hv₀) fun ⟨c, hc⟩ => by
            have hnz0 : S.dag.evalWire v₀ ≠ 0 := fun hz => by
              have := hnz v₀ hv₀ hz; rw [hv₀?] at this
              cases hgx : S.dag.gates[v₀]'hv₀ with
              | const _ => simp [hgx, NCFlatGate.isNonInput] at hni₀
              | var _ => simp [hgx, NCFlatGate.isNonInput] at hni₀
              | add _ _ => simp [hgx] at this
              | mul _ _ => simp [hgx] at this
            have h0 := isWHomogDeg_unique hnz0 (S.evalWire_isWHomogDeg v₀ hv₀) (hc ▸ isWHomogDeg_ncConst w c)
            omega).2
        have use_folded_const : ∀ (c : F), S.dag.evalWire v₀ = ncConst c →
            ¬ S.dag.isNonScalarAt v₀ → ChainRuleGoal C w out := by
          intro c hceval hns₀
          obtain ⟨h1WF, h1ni, h1ns, h1ev⟩ :=
            foldConstGate_constChildren S.dag S.wf v₀ hv₀ hni₀ c hceval hns₀
          let S₁ : NCArithDAG F n := ⟨S.dag.gates.set v₀ (.const c)⟩
          have h1hom : S₁.IsWHomogCircuit w := fun v hv => by
            have hvS : v < S.dag.gates.length := by simpa [S₁] using hv
            rw [h1ev v hvS]; exact S.to_isWHomogCircuit v hvS
          have h1nc : ¬ NCArithDAG.IsConstNCPoly (S₁.evalWire outS) := by
            rw [h1ev outS houtS]; exact hncS
          obtain ⟨C₁, outs₁, hC₁wf, hC₁hom, hC₁ni, hC₁ns, hC₁comp⟩ :=
            ih S₁.nonInputSize (by dsimp only [S₁]; omega) w hw S₁ h1WF h1hom (le_refl _) outS
              (by simpa [S₁] using houtS) h1nc
          rw [h1ev outS houtS] at hC₁comp
          exact lift_bounds C₁ outs₁ hC₁wf hC₁hom (by dsimp only [S₁] at *; omega)
            (by dsimp only [S₁] at *; omega) hC₁comp
        let substTarget (P Csub : NCArithDAG F n) (d0 : Nat) (d_map : Fin n → Nat) : Prop :=
          Csub.WellFormed = true ∧ Csub.IsWHomogCircuit w ∧
          Csub.nonInputSize ≤ P.nonInputSize + 3 * (S.dag.nonInputSize - 1) ∧
          Csub.nonScalarSize ≤ P.nonScalarSize +
            2 * (S.dag.nonScalarSize - if S.dag.isNonScalarAt v₀ then 1 else 0) ∧
          d0 < Csub.gates.length ∧
          Csub.evalWire d0 = substVar0 (S.dag.evalWire v₀)
            (firstDeriv 0 ((liftVar0DAG S.dag v₀).evalWire outS)) ∧
          (∀ k : Fin n, d_map k < Csub.gates.length ∧
            Csub.evalWire (d_map k) = substVar0 (S.dag.evalWire v₀)
              (firstDeriv k.succ ((liftVar0DAG S.dag v₀).evalWire outS)))
        have subst_step : 0 < S.wt.getD v₀ 0 →
            ∀ P : NCArithDAG F n, ∀ vhatWire < P.gates.length,
              P.evalWire vhatWire = S.dag.evalWire v₀ → P.WellFormed = true → P.IsWHomogCircuit w →
              (∀ Csub d0 d_map, substTarget P Csub d0 d_map → ChainRuleGoal C w out) →
              ChainRuleGoal C w out := by
          intro hwt_pos P vhatWire hvhat hPev hPwf hPhom hfinish
          let vhat := S.dag.evalWire v₀
          have hvhat_hom : IsWHomogDeg w (S.wt.getD v₀ 0) vhat := S.evalWire_isWHomogDeg v₀ hv₀
          let C' := liftVar0DAG S.dag v₀
          let w' : Fin (n + 1) → Nat := Fin.cases (S.wt.getD v₀ 0) w
          have hw' : ∀ j : Fin (n + 1), 0 < w' j := fun j => Fin.cases hwt_pos hw j
          have hC'wf : C'.WellFormed = true := liftVar0DAG_wellFormed S.dag S.wf v₀
          have hC'hom : C'.IsWHomogCircuit w' := fun u hu =>
            ⟨S.wt.getD u 0, liftVar0DAG_isWHomogDeg S v₀ u (by simpa [C', liftVar0DAG] using hu)⟩
          have hC'nc : ¬ NCArithDAG.IsConstNCPoly (C'.evalWire outS) := fun hc =>
            hncS (liftVar0DAG_evalWire S.dag S.wf v₀ outS houtS ▸ substVar0_isConstNCPoly _ hc)
          obtain ⟨hC'ni, hC'ns⟩ := liftVar0DAG_sizes S hw v₀ hv₀ hni₀ hwt_pos hnz
          have houtS' : outS < C'.gates.length := by simpa [C', liftVar0DAG] using houtS
          obtain ⟨D', outs', hDwf, hDhom, hDni, hDns, hDcomp⟩ :=
            ih C'.nonInputSize (by dsimp only [C']; omega) w' hw' C' hC'wf hC'hom (le_refl _)
              outS houtS' hC'nc
          obtain ⟨hSubWF, hSubni, hSubns, hPrefEv, hSubEv⟩ :=
            substBlock_wellFormed_and_eval P hPwf vhatWire hvhat D' hDwf
          let Csub : NCArithDAG F n :=
            ⟨P.gates ++ D'.gates.map (mapSubstGate D'.gates P.gates.length vhatWire)⟩
          have hSubHom : Csub.IsWHomogCircuit w := fun u hu => by
            have hu' : u < P.gates.length + D'.gates.length := by simpa [Csub] using hu
            by_cases hlt : u < P.gates.length
            · rw [hPrefEv u hlt]; exact hPhom u hlt
            · let p := u - P.gates.length
              have hp : p < D'.gates.length := by omega
              have hup : u = P.gates.length + p := by omega
              rw [hup]
              by_cases hv0p : D'.gates[p]? = some (.var 0)
              · have hg0 : Csub.gates[P.gates.length + p]? = some (.const 0) := by
                  have hgp : D'.gates[p]'hp = .var 0 := by
                    rw [← Option.some.injEq, ← List.getElem?_eq_getElem hp]; exact hv0p
                  simp [Csub, hp, hgp, mapSubstGate]
                rw [Csub.evalWire_const 0 hg0]; exact ⟨0, isWHomogDeg_ncConst w 0⟩
              · have htw : targetWire D'.gates P.gates.length vhatWire p = P.gates.length + p := by
                  unfold targetWire
                  have hnot : (D'.gates[p]?.map isVar0Gate).getD false = false := by
                    rw [List.getElem?_eq_getElem hp]
                    cases hgp : D'.gates[p]'hp with
                    | const _ | add _ _ | mul _ _ => rfl
                    | var j =>
                        cases j using Fin.cases with
                        | zero => exfalso; exact hv0p (by rw [List.getElem?_eq_getElem hp, hgp])
                        | succ i => simp [isVar0Gate, Fin.succ_ne_zero]
                  simp [hnot]
                rw [← htw, hSubEv p hp]
                obtain ⟨dp, hdp⟩ := hDhom p hp
                exact ⟨dp, substVar0_isWHomogDeg (hPev ▸ hvhat_hom) hdp⟩
          let d0 := targetWire D'.gates P.gates.length vhatWire (outs' 0)
          let d_map : Fin n → Nat := fun k => targetWire D'.gates P.gates.length vhatWire (outs' k.succ)
          have htw_lt : ∀ p : Nat, p < D'.gates.length →
              targetWire D'.gates P.gates.length vhatWire p < Csub.gates.length := by
            intro p hp
            have hlen : Csub.gates.length = P.gates.length + D'.gates.length := by simp [Csub]
            unfold targetWire; split_ifs <;> omega
          refine hfinish Csub d0 d_map ⟨hSubWF, hSubHom,
            (by dsimp only [C', Csub] at *; omega), (by dsimp only [C', Csub] at *; omega),
            htw_lt (outs' 0) (hDcomp 0).1,
            by rw [hSubEv (outs' 0) (hDcomp 0).1, (hDcomp 0).2, hPev],
            fun k => ⟨htw_lt (outs' k.succ) (hDcomp k.succ).1,
              by rw [hSubEv (outs' k.succ) (hDcomp k.succ).1, (hDcomp k.succ).2, hPev]⟩⟩
        have append_coeff_mul_add : ∀ (P Csub : NCArithDAG F n) (d0 : Nat) (d_map : Fin n → Nat),
            substTarget P Csub d0 d_map → P.nonInputSize ≤ 1 →
            ncCoeff [] (S.dag.evalWire v₀) = 0 → ∀ (i₀ : Fin n)
            (gCoeff : NCFlatGate F n) (gCoeffVal : NCPoly F n),
            ((∃ c : F, gCoeff = .const c) ∨ ∃ j : Fin n, gCoeff = .var j) →
            (∀ D : NCArithDAG F n, D.gates[Csub.gates.length]? = some gCoeff →
              D.evalWire Csub.gates.length = gCoeffVal) →
            (∀ k : Fin n, firstDeriv k (S.dag.evalWire v₀) = if k = i₀ then gCoeffVal else 0) →
            Csub.nonScalarSize + (if ∃ j : Fin n, gCoeff = .var j then 1 else 0) ≤
              2 * S.dag.nonScalarSize →
            ChainRuleGoal C w out := by
          rintro P Csub d0 d_map ⟨hWF0, hHom0, hNI0, _, hd0, hEd0, hEdm⟩ hPni hv0nil i₀
            gCoeff gCoeffVal hgShape hgEval hDerivV0 hNS0
          let len := Csub.gates.length
          obtain ⟨h1WF, h1Hom, h1ni, h1ns, h1Pref⟩ :=
            append_leaf_gate Csub hWF0 hHom0 gCoeff hgShape
          let C1 : NCArithDAG F n := ⟨Csub.gates ++ [gCoeff]⟩
          have h1Ev : C1.evalWire len = gCoeffVal := hgEval C1 (by simp [C1])
          have h1const : ¬ (∃ j : Fin n, gCoeff = .var j) →
              NCArithDAG.IsConstNCPoly (C1.evalWire len) := by
            intro hnvar
            rcases hgShape with ⟨c, rfl⟩ | ⟨j, rfl⟩
            · exact ⟨c, C1.evalWire_const c (by simp [C1, len])⟩
            · exact absurd ⟨j, rfl⟩ hnvar
          obtain ⟨h2WF, h2Hom, h2ni, h2ns, h2Pref, h2Ev⟩ :=
            append_mul_gate C1 h1WF h1Hom len d0 (by simp [C1, len]) (by simp [C1]; omega)
          let C2 : NCArithDAG F n := ⟨C1.gates ++ [.mul len d0]⟩
          have h2Ev' : C2.evalWire (len + 1) = gCoeffVal * Csub.evalWire d0 := by
            have h1len : C1.gates.length = len + 1 := by simp [C1, len]
            rw [← h1len, h2Ev, h1Ev, h1Pref d0 hd0]
          have hSumEq : C2.evalWire (d_map i₀) + C2.evalWire (len + 1) =
              firstDeriv i₀ (S.dag.evalWire outS) := by
            have h1len : C1.gates.length = len + 1 := by simp [C1, len]
            rw [h2Pref _ (by simp [C1]; have := (hEdm i₀).1; omega), h1Pref _ (hEdm i₀).1,
              h2Ev', (hEdm i₀).2, hEd0]
            have hcr := firstDeriv_substVar0 hv0nil i₀ ((liftVar0DAG S.dag v₀).evalWire outS)
            rw [liftVar0DAG_evalWire S.dag S.wf v₀ outS houtS] at hcr
            rw [hcr, hDerivV0 i₀]; simp only [↓reduceIte]
          have hSumHom : IsWHomog w (C2.evalWire (d_map i₀) + C2.evalWire (len + 1)) := by
            rw [hSumEq]
            exact ⟨S.wt.getD outS 0 - w i₀,
              firstDeriv_isWHomogDeg i₀ (S.evalWire_isWHomogDeg outS houtS)⟩
          obtain ⟨h3WF, h3Hom, h3ni, h3ns, h3Pref, h3Ev⟩ :=
            append_add_gate C2 h2WF h2Hom (d_map i₀) (len + 1)
              (by simp [C2, C1, len]; have := (hEdm i₀).1; omega)
              (by simp [C2, C1, len]) hSumHom
          let C' : NCArithDAG F n := ⟨C2.gates ++ [.add (d_map i₀) (len + 1)]⟩
          have h3len : C'.gates.length = len + 3 := by simp [C', C2, C1, len]
          have h2ns_le1 : C2.nonScalarSize ≤ C1.nonScalarSize + 1 := by
            dsimp only [C2]; refine le_trans h2ns ?_; split_ifs <;> omega
          have hns_bound : C'.nonScalarSize ≤ 2 * S.dag.nonScalarSize := by
            rw [show C'.nonScalarSize = C2.nonScalarSize from h3ns]
            by_cases hvar : ∃ j : Fin n, gCoeff = .var j
            · simp only [hvar, ↓reduceIte] at hNS0
              dsimp only [C2, C1] at *; omega
            · have hc : NCArithDAG.IsConstNCPoly (C1.evalWire len) := h1const hvar
              simp only [hvar, ↓reduceIte, Nat.add_zero] at hNS0
              simp only [hc, ↓reduceIte, Nat.add_zero] at h2ns
              dsimp only [C2, C1] at *; omega
          refine lift_bounds C' (fun k => if k = i₀ then len + 2 else d_map k) h3WF h3Hom
            (by dsimp only [C', C2, C1] at *; omega) hns_bound fun k => ?_
          by_cases hk : k = i₀
          · subst hk; simp only [↓reduceIte]
            refine ⟨by omega, ?_⟩
            have h2len : C2.gates.length = len + 2 := by simp [C2, C1, len]
            rw [← h2len, h3Ev, hSumEq]
          · simp only [hk, ↓reduceIte]
            refine ⟨by have := (hEdm k).1; omega, ?_⟩
            rw [h3Pref _ (by simp [C2, C1]; have := (hEdm k).1; omega),
              h2Pref _ (by simp [C1]; have := (hEdm k).1; omega),
              h1Pref _ (hEdm k).1, (hEdm k).2]
            have hcr := firstDeriv_substVar0 hv0nil k ((liftVar0DAG S.dag v₀).evalWire outS)
            rw [liftVar0DAG_evalWire S.dag S.wf v₀ outS houtS] at hcr
            rw [hcr, hDerivV0 k]; simp only [hk, ↓reduceIte, zero_mul, add_zero]
        have append_one_add : ∀ (P Csub : NCArithDAG F n) (d0 : Nat) (d_map : Fin n → Nat),
            substTarget P Csub d0 d_map → P.nonInputSize ≤ 1 → P.nonScalarSize = 0 →
            ¬ S.dag.isNonScalarAt v₀ → ncCoeff [] (S.dag.evalWire v₀) = 0 → ∀ (i₀ : Fin n),
            (∀ k : Fin n, firstDeriv k (S.dag.evalWire v₀) = if k = i₀ then 1 else 0) →
            ChainRuleGoal C w out := by
          rintro P Csub d0 d_map ⟨hWF0, hHom0, hNI0, hNS0, hd0, hEd0, hEdm⟩ hPni hPns hnotNS hv0nil i₀ hDv0
          have hSumEq : Csub.evalWire (d_map i₀) + Csub.evalWire d0 =
              firstDeriv i₀ (S.dag.evalWire outS) := by
            rw [(hEdm i₀).2, hEd0]
            have hcr := firstDeriv_substVar0 hv0nil i₀ ((liftVar0DAG S.dag v₀).evalWire outS)
            rw [liftVar0DAG_evalWire S.dag S.wf v₀ outS houtS] at hcr
            rw [hcr, hDv0 i₀]; simp only [↓reduceIte, one_mul]
          obtain ⟨h1WF, h1Hom, h1ni, h1ns, h1Pref, h1Ev⟩ :=
            append_add_gate Csub hWF0 hHom0 (d_map i₀) d0 (hEdm i₀).1 hd0
              ⟨_, by rw [hSumEq]; exact firstDeriv_isWHomogDeg i₀ (S.evalWire_isWHomogDeg outS houtS)⟩
          let C' : NCArithDAG F n := ⟨Csub.gates ++ [.add (d_map i₀) d0]⟩
          simp only [hPns, hnotNS, ↓reduceIte, Nat.zero_add, Nat.sub_zero] at hNS0
          refine lift_bounds C' (fun k => if k = i₀ then Csub.gates.length else d_map k)
            h1WF h1Hom (by dsimp only [C'] at *; omega) (by dsimp only [C'] at *; omega) fun k => ?_
          by_cases hk : k = i₀
          · subst hk; simp only [↓reduceIte]
            exact ⟨by simp [C'], by rw [h1Ev, hSumEq]⟩
          · simp only [hk, ↓reduceIte]
            refine ⟨by simp [C']; have := (hEdm k).1; omega, ?_⟩
            rw [h1Pref _ (hEdm k).1, (hEdm k).2]
            have hcr := firstDeriv_substVar0 hv0nil k ((liftVar0DAG S.dag v₀).evalWire outS)
            rw [liftVar0DAG_evalWire S.dag S.wf v₀ outS houtS] at hcr
            rw [hcr, hDv0 k]; simp only [hk, ↓reduceIte, zero_mul, add_zero]
        have append_two_adds : ∀ (P Csub : NCArithDAG F n) (d0 : Nat) (d_map : Fin n → Nat),
            substTarget P Csub d0 d_map → P.nonInputSize ≤ 1 → P.nonScalarSize = 0 →
            ¬ S.dag.isNonScalarAt v₀ → ncCoeff [] (S.dag.evalWire v₀) = 0 → ∀ (i j : Fin n),
            i ≠ j → (∀ k : Fin n, firstDeriv k (S.dag.evalWire v₀) =
              (if k = i then 1 else 0) + (if k = j then 1 else 0)) → ChainRuleGoal C w out := by
          rintro P Csub d0 d_map ⟨hWF0, hHom0, hNI0, hNS0, hd0, hEd0, hEdm⟩ hPni hPns hnotNS hv0nil i j hij hDv0
          let len := Csub.gates.length
          have hSumI : Csub.evalWire (d_map i) + Csub.evalWire d0 =
              firstDeriv i (S.dag.evalWire outS) := by
            rw [(hEdm i).2, hEd0]
            have hcr := firstDeriv_substVar0 hv0nil i ((liftVar0DAG S.dag v₀).evalWire outS)
            rw [liftVar0DAG_evalWire S.dag S.wf v₀ outS houtS] at hcr
            rw [hcr, hDv0 i]; simp only [↓reduceIte, hij, add_zero, one_mul]
          obtain ⟨h1WF, h1Hom, h1ni, h1ns, h1Pref, h1Ev⟩ :=
            append_add_gate Csub hWF0 hHom0 (d_map i) d0 (hEdm i).1 hd0
              ⟨_, by rw [hSumI]; exact firstDeriv_isWHomogDeg i (S.evalWire_isWHomogDeg outS houtS)⟩
          let C1 : NCArithDAG F n := ⟨Csub.gates ++ [.add (d_map i) d0]⟩
          have hSumJ : C1.evalWire (d_map j) + C1.evalWire d0 =
              firstDeriv j (S.dag.evalWire outS) := by
            rw [h1Pref _ (hEdm j).1, h1Pref _ hd0, (hEdm j).2, hEd0]
            have hcr := firstDeriv_substVar0 hv0nil j ((liftVar0DAG S.dag v₀).evalWire outS)
            rw [liftVar0DAG_evalWire S.dag S.wf v₀ outS houtS] at hcr
            rw [hcr, hDv0 j]; simp only [hij.symm, ↓reduceIte, zero_add, one_mul]
          obtain ⟨h2WF, h2Hom, h2ni, h2ns, h2Pref, h2Ev⟩ :=
            append_add_gate C1 h1WF h1Hom (d_map j) d0
              (by simp [C1]; have := (hEdm j).1; omega) (by simp [C1]; omega)
              ⟨_, by rw [hSumJ]; exact firstDeriv_isWHomogDeg j (S.evalWire_isWHomogDeg outS houtS)⟩
          let C' : NCArithDAG F n := ⟨C1.gates ++ [.add (d_map j) d0]⟩
          have h2len : C'.gates.length = len + 2 := by simp [C', C1, len]
          simp only [hPns, hnotNS, ↓reduceIte, Nat.zero_add, Nat.sub_zero] at hNS0
          refine lift_bounds C' (fun k => if k = i then len else if k = j then len + 1 else d_map k)
            h2WF h2Hom (by dsimp only [C', C1] at *; omega)
            (by dsimp only [C', C1] at *; omega) fun k => ?_
          by_cases hki : k = i
          · subst hki; simp only [↓reduceIte]
            refine ⟨by dsimp only [C', C1, len] at *; omega, ?_⟩
            rw [h2Pref len (by simp [C1, len]), h1Ev, hSumI]
          · by_cases hkj : k = j
            · subst hkj; simp only [hki, ↓reduceIte]
              refine ⟨by dsimp only [C', C1, len] at *; omega, ?_⟩
              have h1len : C1.gates.length = len + 1 := by simp [C1, len]
              rw [← h1len, h2Ev, hSumJ]
            · simp only [hki, hkj, ↓reduceIte]
              refine ⟨by dsimp only [C', C1, len] at *; have := (hEdm k).1; omega, ?_⟩
              rw [h2Pref _ (by simp [C1]; have := (hEdm k).1; omega),
                h1Pref _ (hEdm k).1, (hEdm k).2]
              have hcr := firstDeriv_substVar0 hv0nil k ((liftVar0DAG S.dag v₀).evalWire outS)
              rw [liftVar0DAG_evalWire S.dag S.wf v₀ outS houtS] at hcr
              rw [hcr, hDv0 k]; simp only [hki, hkj, ↓reduceIte, add_zero, zero_mul]
        have leaf_hom : ∀ (P : NCArithDAG F n) (u : Nat) (g : NCFlatGate F n),
            ((∃ c, g = .const c) ∨ ∃ i, g = .var i) → P.gates[u]? = some g → IsWHomog w (P.evalWire u) := by
          rintro P u g (⟨c, rfl⟩ | ⟨i, rfl⟩) hu
          · rw [P.evalWire_const c hu]; exact ⟨0, isWHomogDeg_ncConst w c⟩
          · rw [P.evalWire_var i hu]; exact ⟨w i, isWHomogDeg_ncVar w i⟩
        have mk_P_add : ∀ (ga gb : NCFlatGate F n),
            ((∃ c, ga = .const c) ∨ ∃ i, ga = .var i) →
            ((∃ c, gb = .const c) ∨ ∃ j, gb = .var j) →
            (⟨[ga, gb, .add 0 1]⟩ : NCArithDAG F n).evalWire 0 +
              (⟨[ga, gb, .add 0 1]⟩ : NCArithDAG F n).evalWire 1 = S.dag.evalWire v₀ →
            let P : NCArithDAG F n := ⟨[ga, gb, .add 0 1]⟩
            P.WellFormed = true ∧ P.IsWHomogCircuit w ∧
            P.nonInputSize = 1 ∧ P.nonScalarSize = 0 ∧ P.evalWire 2 = S.dag.evalWire v₀ := by
          intro ga gb hga hgb hevP
          let P : NCArithDAG F n := ⟨[ga, gb, .add 0 1]⟩
          have hga_ni : ga.isNonInput = false := by rcases hga with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
          have hgb_ni : gb.isNonInput = false := by rcases hgb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
          have hga_v : ga.valid 0 = true := by rcases hga with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
          have hgb_v : gb.valid 1 = true := by rcases hgb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
          have hPwf : P.WellFormed = true := by
            refine NCArithDAG.flatGatesValid_of_forall 0 P.gates fun u hu => ?_
            rcases u with _ | _ | _ | u
            · simpa [P] using hga_v
            · simpa [P] using hgb_v
            · rfl
            · simp [P] at hu; omega
          have hPev : P.evalWire 2 = S.dag.evalWire v₀ := by
            rw [P.evalWire_add hPwf (rfl : P.gates[2]? = some (.add 0 1))]; exact hevP
          have hPhom : P.IsWHomogCircuit w := fun u hu => by
            have hu' : u = 0 ∨ u = 1 ∨ u = 2 := by simp [P] at hu; omega
            rcases hu' with rfl | rfl | rfl
            · exact leaf_hom P 0 ga hga rfl
            · exact leaf_hom P 1 gb hgb rfl
            · rw [hPev]; exact ⟨S.wt.getD v₀ 0, S.evalWire_isWHomogDeg v₀ hv₀⟩
          have hPni : P.nonInputSize = 1 := by
            unfold NCArithDAG.nonInputSize
            rw [List.filter_cons, hga_ni, List.filter_cons, hgb_ni]; rfl
          have hPns : P.nonScalarSize = 0 := by
            unfold NCArithDAG.nonScalarSize
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro x _; simp only [decide_eq_true_eq]
            rintro ⟨p, q, hpx, _⟩
            match x with
            | 0 => simp [P] at hpx; rcases hga with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpx
            | 1 => simp [P] at hpx; rcases hgb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpx
            | 2 => simp [P] at hpx
            | x + 3 => simp [P] at hpx
          exact ⟨hPwf, hPhom, hPni, hPns, hPev⟩
        have mk_P_mul : ∀ (ga gb : NCFlatGate F n),
            ((∃ c, ga = .const c) ∨ ∃ i, ga = .var i) →
            ((∃ c, gb = .const c) ∨ ∃ j, gb = .var j) →
            (⟨[ga, gb, .mul 0 1]⟩ : NCArithDAG F n).evalWire 0 *
              (⟨[ga, gb, .mul 0 1]⟩ : NCArithDAG F n).evalWire 1 = S.dag.evalWire v₀ →
            let P : NCArithDAG F n := ⟨[ga, gb, .mul 0 1]⟩
            P.WellFormed = true ∧ P.IsWHomogCircuit w ∧ P.nonInputSize = 1 ∧ P.nonScalarSize ≤ 1 ∧
            ((∃ c, ga = .const c) ∨ (∃ c, gb = .const c) → P.nonScalarSize = 0) ∧
            P.evalWire 2 = S.dag.evalWire v₀ := by
          intro ga gb hga hgb hevP
          let P : NCArithDAG F n := ⟨[ga, gb, .mul 0 1]⟩
          have hga_ni : ga.isNonInput = false := by rcases hga with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
          have hgb_ni : gb.isNonInput = false := by rcases hgb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
          have hga_v : ga.valid 0 = true := by rcases hga with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
          have hgb_v : gb.valid 1 = true := by rcases hgb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
          have hPwf : P.WellFormed = true := by
            refine NCArithDAG.flatGatesValid_of_forall 0 P.gates fun u hu => ?_
            rcases u with _ | _ | _ | u
            · simpa [P] using hga_v
            · simpa [P] using hgb_v
            · rfl
            · simp [P] at hu; omega
          have hPev : P.evalWire 2 = S.dag.evalWire v₀ := by
            rw [P.evalWire_mul hPwf (rfl : P.gates[2]? = some (.mul 0 1))]; exact hevP
          have hPhom : P.IsWHomogCircuit w := fun u hu => by
            have hu' : u = 0 ∨ u = 1 ∨ u = 2 := by simp [P] at hu; omega
            rcases hu' with rfl | rfl | rfl
            · exact leaf_hom P 0 ga hga rfl
            · exact leaf_hom P 1 gb hgb rfl
            · rw [hPev]; exact ⟨S.wt.getD v₀ 0, S.evalWire_isWHomogDeg v₀ hv₀⟩
          have hPni : P.nonInputSize = 1 := by
            unfold NCArithDAG.nonInputSize
            rw [List.filter_cons, hga_ni, List.filter_cons, hgb_ni]; rfl
          have hPns_c : (∃ c, ga = .const c) ∨ (∃ c, gb = .const c) → P.nonScalarSize = 0 := by
            intro hc
            unfold NCArithDAG.nonScalarSize
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro x _; simp only [decide_eq_true_eq]
            rintro ⟨p, q, hpx, hp, hq⟩
            match x with
            | 0 => simp [P] at hpx; rcases hga with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpx
            | 1 => simp [P] at hpx; rcases hgb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpx
            | 2 =>
                simp only [P, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.some.injEq, NCFlatGate.mul.injEq] at hpx
                rcases hpx with ⟨rfl, rfl⟩
                rcases hc with ⟨c, rfl⟩ | ⟨c, rfl⟩
                · exact hp ⟨c, P.evalWire_const c rfl⟩
                · exact hq ⟨c, P.evalWire_const c rfl⟩
            | x + 3 => simp [P] at hpx
          exact ⟨hPwf, hPhom, hPni, le_trans P.nonScalarSize_le_nonInputSize (le_of_eq hPni),
            hPns_c, hPev⟩
        have hok₀ := S.wt_ok v₀ hv₀
        cases hcg : S.dag.gates[v₀]'hv₀ with
        | const _ => simp [hcg, NCFlatGate.isNonInput] at hni₀
        | var _ => simp [hcg, NCFlatGate.isNonInput] at hni₀
        | add a b =>
            rw [hcg] at hv₀? hv₀_val hok₀; dsimp only at hok₀
            simp only [NCFlatGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv₀_val
            have hev₀ : S.dag.evalWire v₀ = S.dag.evalWire a + S.dag.evalWire b :=
              S.dag.evalWire_add S.wf hv₀?
            have hnot_ns : ¬ S.dag.isNonScalarAt v₀ := by
              rintro ⟨_, _, hpq, _⟩; rw [hv₀?] at hpq; simp at hpq
            rcases hlt_isConstOrVar a hv₀_val.1 with ⟨ca, hga⟩ | ⟨i, hga⟩ <;>
              rcases hlt_isConstOrVar b hv₀_val.2 with ⟨cb, hgb⟩ | ⟨j, hgb⟩
            · refine use_folded_const (ca + cb) ?_ hnot_ns
              rw [hev₀, S.dag.evalWire_const ca hga, S.dag.evalWire_const cb hgb]
              apply ncCoeff_ext; intro u; simp [ncCoeff_add, ncCoeff_ncConst]; split_ifs <;> simp
            · have hwt_pos : 0 < S.wt.getD v₀ 0 := by
                have hokb := S.wt_ok b (Nat.lt_trans hv₀_val.2 hv₀)
                have hgb' : S.dag.gates[b]'(Nat.lt_trans hv₀_val.2 hv₀) = .var j := by
                  rw [← Option.some.injEq, ← List.getElem?_eq_getElem _]; exact hgb
                rw [hgb'] at hokb; dsimp only at hokb; rw [← hok₀.2, hokb]; exact hw j
              obtain ⟨hPwf, hPhom, hPni, hPns, hPev⟩ := mk_P_add (.const ca) (.var j)
                (Or.inl ⟨ca, rfl⟩) (Or.inr ⟨j, rfl⟩) (by
                  rw [NCArithDAG.evalWire_const _ ca rfl, NCArithDAG.evalWire_var _ j rfl,
                    hev₀, S.dag.evalWire_const ca hga, S.dag.evalWire_var j hgb])
              refine subst_step hwt_pos _ 2 (by simp) hPev hPwf hPhom fun Csub d0 d_map ht =>
                append_one_add _ Csub d0 d_map ht (by omega) hPns hnot_ns (get_hv0nil hwt_pos) j fun k => by
                  rw [hev₀, S.dag.evalWire_const ca hga, S.dag.evalWire_var j hgb,
                    firstDeriv_add, firstDeriv_ncConst, zero_add, firstDeriv_ncVar]
                  by_cases hkj : k = j <;> simp [hkj, Ne.symm]
            · have hwt_pos : 0 < S.wt.getD v₀ 0 := by
                have hoka := S.wt_ok a (Nat.lt_trans hv₀_val.1 hv₀)
                have hga' : S.dag.gates[a]'(Nat.lt_trans hv₀_val.1 hv₀) = .var i := by
                  rw [← Option.some.injEq, ← List.getElem?_eq_getElem _]; exact hga
                rw [hga'] at hoka; dsimp only at hoka; rw [← hok₀.1, hoka]; exact hw i
              obtain ⟨hPwf, hPhom, hPni, hPns, hPev⟩ := mk_P_add (.var i) (.const cb)
                (Or.inr ⟨i, rfl⟩) (Or.inl ⟨cb, rfl⟩) (by
                  rw [NCArithDAG.evalWire_var _ i rfl, NCArithDAG.evalWire_const _ cb rfl,
                    hev₀, S.dag.evalWire_var i hga, S.dag.evalWire_const cb hgb])
              refine subst_step hwt_pos _ 2 (by simp) hPev hPwf hPhom fun Csub d0 d_map ht =>
                append_one_add _ Csub d0 d_map ht (by omega) hPns hnot_ns (get_hv0nil hwt_pos) i fun k => by
                  rw [hev₀, S.dag.evalWire_var i hga, S.dag.evalWire_const cb hgb,
                    firstDeriv_add, firstDeriv_ncVar, firstDeriv_ncConst, add_zero]
                  by_cases hki : k = i <;> simp [hki, Ne.symm]
            · have hwt_pos : 0 < S.wt.getD v₀ 0 := by
                have hoka := S.wt_ok a (Nat.lt_trans hv₀_val.1 hv₀)
                have hga' : S.dag.gates[a]'(Nat.lt_trans hv₀_val.1 hv₀) = .var i := by
                  rw [← Option.some.injEq, ← List.getElem?_eq_getElem _]; exact hga
                rw [hga'] at hoka; dsimp only at hoka; rw [← hok₀.1, hoka]; exact hw i
              obtain ⟨hPwf, hPhom, hPni, hPns, hPev⟩ := mk_P_add (.var i) (.var j)
                (Or.inr ⟨i, rfl⟩) (Or.inr ⟨j, rfl⟩) (by
                  rw [NCArithDAG.evalWire_var _ i rfl, NCArithDAG.evalWire_var _ j rfl,
                    hev₀, S.dag.evalWire_var i hga, S.dag.evalWire_var j hgb])
              refine subst_step hwt_pos _ 2 (by simp) hPev hPwf hPhom fun Csub d0 d_map ht => by
                by_cases hij : i = j
                · subst hij
                  refine append_coeff_mul_add _ Csub d0 d_map ht (by omega) (get_hv0nil hwt_pos)
                    i (.const (1 + 1)) (ncConst (1 + 1)) (Or.inl ⟨1 + 1, rfl⟩)
                    (fun D hD => D.evalWire_const (1 + 1) hD) (fun k => by
                      rw [hev₀, S.dag.evalWire_var i hga, S.dag.evalWire_var i hgb,
                        firstDeriv_add, firstDeriv_ncVar]
                      by_cases hki : k = i
                      · subst hki; simp only [↓reduceIte]
                        apply ncCoeff_ext; intro u; by_cases hu : u = [] <;> simp [hu]
                      · simp [hki, Ne.symm hki]) ?_
                  have hnv : ¬ ∃ x : Fin n, NCFlatGate.const (1 + 1 : F) = NCFlatGate.var x := by
                    rintro ⟨x, hx⟩; cases hx
                  have hns := ht.2.2.2.1
                  simp only [hnv, ↓reduceIte, hPns, hnot_ns, Nat.zero_add, Nat.sub_zero, Nat.add_zero] at hns ⊢
                  exact hns
                · exact append_two_adds _ Csub d0 d_map ht (by omega) hPns hnot_ns (get_hv0nil hwt_pos)
                    i j hij fun k => by
                      rw [hev₀, S.dag.evalWire_var i hga, S.dag.evalWire_var j hgb,
                        firstDeriv_add, firstDeriv_ncVar, firstDeriv_ncVar]
                      congr 1
                      · by_cases h : i = k
                        · subst h; rfl
                        · simp [h, Ne.symm h]
                      · by_cases h : j = k
                        · subst h; rfl
                        · simp [h, Ne.symm h]
        | mul a b =>
            rw [hcg] at hv₀? hv₀_val hok₀; dsimp only at hok₀
            simp only [NCFlatGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv₀_val
            have hev₀ : S.dag.evalWire v₀ = S.dag.evalWire a * S.dag.evalWire b :=
              S.dag.evalWire_mul S.wf hv₀?
            rcases hlt_isConstOrVar a hv₀_val.1 with ⟨ca, hga⟩ | ⟨i, hga⟩ <;>
              rcases hlt_isConstOrVar b hv₀_val.2 with ⟨cb, hgb⟩ | ⟨j, hgb⟩
            · have hnot_ns : ¬ S.dag.isNonScalarAt v₀ := by
                rintro ⟨p, q, hpq, hp, _⟩
                rw [hv₀?] at hpq; simp only [Option.some.injEq, NCFlatGate.mul.injEq] at hpq
                rcases hpq with ⟨rfl, rfl⟩; exact hp ⟨ca, S.dag.evalWire_const ca hga⟩
              refine use_folded_const (ca * cb) ?_ hnot_ns
              rw [hev₀, S.dag.evalWire_const ca hga, S.dag.evalWire_const cb hgb]
              apply ncCoeff_ext; intro u; rw [ncCoeff_mul, ncCoeff_ncConst]
              by_cases hu : u = []
              · subst hu; simp [ncCoeff_ncConst]
              · simp only [hu, ↓reduceIte]
                apply Finset.sum_eq_zero; intro t _
                by_cases ht0 : t.val = 0
                · simp [ncCoeff_ncConst, ht0, hu]
                · have hne : u.take t.val ≠ [] := fun hd => by
                    have hlen := congrArg List.length hd
                    have hlt := t.isLt
                    rw [List.length_take, List.length_nil] at hlen
                    omega
                  simp [ncCoeff_ncConst, hne]
            · have hnot_ns : ¬ S.dag.isNonScalarAt v₀ := by
                rintro ⟨p, q, hpq, hp, _⟩
                rw [hv₀?] at hpq; simp only [Option.some.injEq, NCFlatGate.mul.injEq] at hpq
                rcases hpq with ⟨rfl, rfl⟩; exact hp ⟨ca, S.dag.evalWire_const ca hga⟩
              have hwt_pos : 0 < S.wt.getD v₀ 0 := by
                have hokb := S.wt_ok b (Nat.lt_trans hv₀_val.2 hv₀)
                have hgb' : S.dag.gates[b]'(Nat.lt_trans hv₀_val.2 hv₀) = .var j := by
                  rw [← Option.some.injEq, ← List.getElem?_eq_getElem _]; exact hgb
                rw [hgb'] at hokb; dsimp only at hokb; have := hw j; omega
              obtain ⟨hPwf, hPhom, hPni, _, hPns_c, hPev⟩ := mk_P_mul (.const ca) (.var j)
                (Or.inl ⟨ca, rfl⟩) (Or.inr ⟨j, rfl⟩) (by
                  rw [NCArithDAG.evalWire_const _ ca rfl, NCArithDAG.evalWire_var _ j rfl,
                    hev₀, S.dag.evalWire_const ca hga, S.dag.evalWire_var j hgb])
              have hPns : _ := hPns_c (Or.inl ⟨ca, rfl⟩)
              refine subst_step hwt_pos _ 2 (by simp) hPev hPwf hPhom fun Csub d0 d_map ht =>
                append_coeff_mul_add _ Csub d0 d_map ht (by omega) (get_hv0nil hwt_pos)
                  j (.const ca) (ncConst ca) (Or.inl ⟨ca, rfl⟩)
                  (fun D hD => D.evalWire_const ca hD) (fun k => by
                    rw [hev₀, S.dag.evalWire_const ca hga, S.dag.evalWire_var j hgb,
                      firstDeriv_mul, firstDeriv_ncConst, zero_mul, zero_add, ncCoeff_ncConst]
                    simp only [↓reduceIte, firstDeriv_ncVar]
                    by_cases hkj : k = j
                    · subst hkj; simp only [↓reduceIte]; apply ncCoeff_ext; intro u
                      by_cases hu : u = [] <;> simp [hu]
                    · simp [hkj, Ne.symm hkj]) ?_
              have hnv : ¬ ∃ x : Fin n, NCFlatGate.const ca = NCFlatGate.var x := by
                rintro ⟨x, hx⟩; cases hx
              have hns := ht.2.2.2.1
              simp only [hnv, ↓reduceIte, hPns, hnot_ns, Nat.zero_add, Nat.sub_zero, Nat.add_zero] at hns ⊢
              exact hns
            · have hnot_ns : ¬ S.dag.isNonScalarAt v₀ := by
                rintro ⟨p, q, hpq, _, hq⟩
                rw [hv₀?] at hpq; simp only [Option.some.injEq, NCFlatGate.mul.injEq] at hpq
                rcases hpq with ⟨rfl, rfl⟩; exact hq ⟨cb, S.dag.evalWire_const cb hgb⟩
              have hwt_pos : 0 < S.wt.getD v₀ 0 := by
                have hoka := S.wt_ok a (Nat.lt_trans hv₀_val.1 hv₀)
                have hga' : S.dag.gates[a]'(Nat.lt_trans hv₀_val.1 hv₀) = .var i := by
                  rw [← Option.some.injEq, ← List.getElem?_eq_getElem _]; exact hga
                rw [hga'] at hoka; dsimp only at hoka; have := hw i; omega
              obtain ⟨hPwf, hPhom, hPni, _, hPns_c, hPev⟩ := mk_P_mul (.var i) (.const cb)
                (Or.inr ⟨i, rfl⟩) (Or.inl ⟨cb, rfl⟩) (by
                  rw [NCArithDAG.evalWire_var _ i rfl, NCArithDAG.evalWire_const _ cb rfl,
                    hev₀, S.dag.evalWire_var i hga, S.dag.evalWire_const cb hgb])
              have hPns : _ := hPns_c (Or.inr ⟨cb, rfl⟩)
              refine subst_step hwt_pos _ 2 (by simp) hPev hPwf hPhom fun Csub d0 d_map ht =>
                append_coeff_mul_add _ Csub d0 d_map ht (by omega) (get_hv0nil hwt_pos)
                  i (.const cb) (ncConst cb) (Or.inl ⟨cb, rfl⟩)
                  (fun D hD => D.evalWire_const cb hD) (fun k => by
                    rw [hev₀, S.dag.evalWire_var i hga, S.dag.evalWire_const cb hgb,
                      firstDeriv_mul, firstDeriv_ncVar, firstDeriv_ncConst, smul_zero, add_zero]
                    by_cases hki : k = i
                    · subst hki; simp
                    · simp [hki, Ne.symm hki]) ?_
              have hnv : ¬ ∃ x : Fin n, NCFlatGate.const cb = NCFlatGate.var x := by
                rintro ⟨x, hx⟩; cases hx
              have hns := ht.2.2.2.1
              simp only [hnv, ↓reduceIte, hPns, hnot_ns, Nat.zero_add, Nat.sub_zero, Nat.add_zero] at hns ⊢
              exact hns
            · have h_is_ns : S.dag.isNonScalarAt v₀ := by
                refine ⟨a, b, hv₀?, fun ⟨c, hc⟩ => ?_, fun ⟨c, hc⟩ => ?_⟩
                · rw [S.dag.evalWire_var i hga] at hc
                  have := congrArg (ncCoeff [i]) hc; simp [ncCoeff_ncVar, ncCoeff_ncConst] at this
                · rw [S.dag.evalWire_var j hgb] at hc
                  have := congrArg (ncCoeff [j]) hc; simp [ncCoeff_ncVar, ncCoeff_ncConst] at this
              have h1leNS : 1 ≤ S.dag.nonScalarSize := by
                unfold NCArithDAG.nonScalarSize
                refine List.length_pos_of_mem (a := v₀) ?_
                rw [List.mem_filter]; exact ⟨List.mem_range.mpr hv₀, by simp [h_is_ns]⟩
              have hwt_pos : 0 < S.wt.getD v₀ 0 := by
                have hoka := S.wt_ok a (Nat.lt_trans hv₀_val.1 hv₀)
                have hga' : S.dag.gates[a]'(Nat.lt_trans hv₀_val.1 hv₀) = .var i := by
                  rw [← Option.some.injEq, ← List.getElem?_eq_getElem _]; exact hga
                rw [hga'] at hoka; dsimp only at hoka; have := hw i; omega
              obtain ⟨hPwf, hPhom, hPni, hPns, _, hPev⟩ := mk_P_mul (.var i) (.var j)
                (Or.inr ⟨i, rfl⟩) (Or.inr ⟨j, rfl⟩) (by
                  rw [NCArithDAG.evalWire_var _ i rfl, NCArithDAG.evalWire_var _ j rfl,
                    hev₀, S.dag.evalWire_var i hga, S.dag.evalWire_var j hgb])
              refine subst_step hwt_pos _ 2 (by simp) hPev hPwf hPhom fun Csub d0 d_map ht =>
                append_coeff_mul_add _ Csub d0 d_map ht (by omega) (get_hv0nil hwt_pos)
                  i (.var j) (ncVar F j) (Or.inr ⟨j, rfl⟩)
                  (fun D hD => D.evalWire_var j hD) (fun k => by
                    rw [hev₀, S.dag.evalWire_var i hga, S.dag.evalWire_var j hgb,
                      firstDeriv_mul, firstDeriv_ncVar]
                    have h0i : ncCoeff [] (ncVar F i : NCPoly F n) = 0 := by simp [ncCoeff_ncVar]
                    rw [h0i, zero_smul, add_zero]
                    by_cases hki : k = i
                    · subst hki; simp
                    · simp [hki, Ne.symm hki]) ?_
              have hexj : ∃ x : Fin n, NCFlatGate.var (F := F) j = NCFlatGate.var x := ⟨j, rfl⟩
              have hns := ht.2.2.2.1
              simp only [hexj, ↓reduceIte, h_is_ns] at hns ⊢
              omega

/-- **Repaired Weighted First-Position Derivative Theorem (Claim 12, `[CH23-E1]`):**
Over **every** field `F` (including characteristic `2`) and for every strictly positive weight
function `w : Fin n → Nat` (`∀ i, 0 < w i`), every well-formed `w`-homogeneous DAG `C` with
output gate `out` compiles to a `w`-homogeneous DAG `C'` computing `(∂_0 f, …, ∂_{n-1} f)` with
`C'.nonInputSize ≤ 3 * C.nonInputSize` and `C'.nonScalarSize ≤ 2 * C.nonScalarSize`. -/
theorem claim12_wHomog_firstDeriv {F : Type*} [Field F] {n : Nat}
    (w : Fin n → Nat) (hw : ∀ i, 0 < w i) (C : NCArithDAG F n) (hWF : C.WellFormed = true)
    (hHom : C.IsWHomogCircuit w) (out : Nat) (hout : out < C.gates.length) :
    ∃ (C' : NCArithDAG F n) (outs : Fin n → Nat),
      C'.WellFormed = true ∧ C'.IsWHomogCircuit w ∧
      C'.nonInputSize ≤ 3 * C.nonInputSize ∧
      C'.nonScalarSize ≤ 2 * C.nonScalarSize ∧
      ComputesFirstDerivs C' (C.evalWire out) outs := by
  by_cases hc : NCArithDAG.IsConstNCPoly (C.evalWire out)
  · rcases hc with ⟨c, hce⟩
    let D0 : NCArithDAG F n := ⟨[.const 0]⟩
    have hD0ni : D0.nonInputSize = 0 := by
      simp [D0, NCArithDAG.nonInputSize, NCFlatGate.isNonInput]
    have hD0ns : D0.nonScalarSize = 0 :=
      Nat.eq_zero_of_le_zero (hD0ni ▸ D0.nonScalarSize_le_nonInputSize)
    refine ⟨D0, fun _ => 0, rfl, ?_, by omega, by omega, fun k => ?_⟩
    · intro v hv
      have hv0 : v = 0 := by simp [D0] at hv; omega
      subst hv0; rw [D0.evalWire_const 0 rfl]; exact ⟨0, isWHomogDeg_ncConst w 0⟩
    · refine ⟨by simp [D0], ?_⟩
      rw [D0.evalWire_const 0 rfl, hce, firstDeriv_ncConst, ncConst_zero]
  · exact claim12_ind C.nonInputSize w hw C hWF hHom (le_refl _) out hout hc

/-- **Standard-Weight First-Position Derivative Theorem (Lemma 11, `[CH23-E1]`):**
Over **every** field `F`, every well-formed homogeneous DAG `C` with output wire `out` compiles to
a homogeneous DAG `C'` computing `(∂_0 f, …, ∂_{n-1} f)` with
`C'.nonInputSize ≤ 3 * C.nonInputSize` and `C'.nonScalarSize ≤ 2 * C.nonScalarSize`. -/
theorem lemma11_homog_firstDeriv {F : Type*} [Field F] {n : Nat}
    (C : NCArithDAG F n) (hWF : C.WellFormed = true)
    (hHom : C.IsHomogCircuit) (out : Nat) (hout : out < C.gates.length) :
    ∃ (C' : NCArithDAG F n) (outs : Fin n → Nat),
      C'.WellFormed = true ∧ C'.IsHomogCircuit ∧
      C'.nonInputSize ≤ 3 * C.nonInputSize ∧
      C'.nonScalarSize ≤ 2 * C.nonScalarSize ∧
      ComputesFirstDerivs C' (C.evalWire out) outs :=
  claim12_wHomog_firstDeriv (fun _ => 1) (fun _ => Nat.zero_lt_one) C hWF hHom out hout

/-- Direct bridge of Lemma 11 to live `HWY.HomogNCCircuit` circuits. -/
theorem lemma11_homogNCCircuit_firstDeriv {F : Type*} [Field F] {n d : Nat}
    (C : HomogNCCircuit F n d) :
    ∃ (C' : NCArithDAG F n) (outs : Fin n → Nat),
      C'.WellFormed = true ∧ C'.IsHomogCircuit ∧
      C'.nonInputSize ≤ 3 * NCArithDAG.ncCircuitNonInputSize C.toNCCircuit ∧
      C'.nonScalarSize ≤ 2 * NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit ∧
      ComputesFirstDerivs C' C.toNCCircuit.evalOut outs := by
  have hWF := NCArithDAG.ofNCCircuit_wellFormed C.toNCCircuit
  have hHom := ofNCCircuit_homog_isHomogCircuit C
  have hout : C.toNCCircuit.out.val < (NCArithDAG.ofNCCircuit C.toNCCircuit).gates.length := by
    simp [NCArithDAG.ofNCCircuit]
  obtain ⟨C', outs, h1, h2, h3, h4, h5⟩ :=
    lemma11_homog_firstDeriv (NCArithDAG.ofNCCircuit C.toNCCircuit) hWF hHom
      C.toNCCircuit.out.val hout
  have hev : (NCArithDAG.ofNCCircuit C.toNCCircuit).evalWire C.toNCCircuit.out.val =
      C.toNCCircuit.evalOut := NCArithDAG.ofNCCircuit_evalWire C.toNCCircuit C.toNCCircuit.out
  rw [hev] at h5
  exact ⟨C', outs, h1, h2, h3, h4, h5⟩

end PNP.CH23NonCommWeightedChainRuleCore

