/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PseudoBooleanDominanceCore
import PNP.ERPLSSimulatesG1Theorem
import PNP.PudlakRealMonotoneCore

/-!
# Pseudo-Boolean Cutting Planes & Appendix A.4 Redundance Compiler Core

This module builds the constructive Cutting Planes compilation infrastructure powering the Linear
Dominance equivalence (`LinDom ≡_p ER-PLS ≡_p G₁`) and weak/symmetry collapse theorems, following
Kołodziejczyk and Thapen (*SAT '24*, `doi:10.4230/LIPIcs.SAT.2024.20`, §§6, Appendices A.1 & A.4).

## Main Components

1. **Bit-Adder Cutting Planes Compiler (`KT '24 App A.1 Lemma 24`):**
   - `cpDerivMapVars`: lifts `CPDeriv` along arbitrary (even non-injective) variable maps.
   - `cpDeriv_pLt_to_lLt` (`Lemma 24`): derives `L_<(x, y)` (`∑ 2^i y_i - ∑ 2^i x_i ≥ 1`) from
     `P_<(x, y)^*` in `≤ 50 * r + 12` Cutting Planes steps by bit-carry telescoping and top-carry
     elimination.
2. **Appendix A.4 Redundance Block Compiler (`KT '24 App A.4`):**
   - `linDom_add_extKind` and `linDom_add_extBlock`: compile every `ERExtKind` (`andGate`,
     `copyLit`, `constBit`) and arbitrary topological `ExtAxiomBlock` into CP-guarded
     `DomStep.redundance` steps preserving `IsWeakLinear` and `IsLinear`.
   - `linDom_p_simulates_weakLinDom`: unconditional `WeakLinDom ≤_p LinDom`.
3. **Trace-Based `DAGResDeriv → CPDeriv`, Clause Negation, & Cut-Elimination:**
   - `PBCPTrace`: trace builder for polynomial-size Cutting Planes derivations.
   - `cpDeriv_negClause_to_units`: compiles `cpNeg (clauseToCPLineq C)` into unit clauses of `¬C`.
   - `dagResDeriv_to_cpDeriv`: compiles general multi-output `DAGResDeriv F G` into
     `CPDeriv (cnfToPB F) (cnfToPB G)` of size `≤ (d.steps.length + G.length) * (6 * n + 4)`.
   - `cpDerivCompose` and `linDom_implicational_list`: cut-elimination and batch implicational
     steps for `DomChain`.

## Relation to Other Formalizations

The `PseudoBoolean` modules of `cslib-frontier` (`c9ebd6c91d`) verify single-proof VeriPB checker
soundness only and do not formalize `Lemma 12`, `Lemma 24`, Appendix A.4 extension compilation, or
the `LinDom ≡_p ER-PLS ≡_p G₁` proof-complexity equivalence proved here.

## References

- L. A. Kołodziejczyk & N. Thapen (2024), *The Strength of the Dominance Rule*, *SAT '24*,
  LIPIcs Vol. 305, pp. 20:1–20:22 (`doi:10.4230/LIPIcs.SAT.2024.20`).
- B. Bogaerts, S. Gocht, C. McCreesh, & J. Nordström (2023), *Certified Dominance and Symmetry
  Breaking for Combinatorial Optimisation*, *JAIR* 77:1539–1589 (`doi:10.1613/jair.1.14296`).
- V. Chvátal (1973), *Edmonds Polytopes and a Hierarchy of Combinatorial Problems*, *Discrete
  Mathematics* 4:305–337 (`doi:10.1016/0012-365X(73)90167-2`).
-/

set_option autoImplicit false

namespace PNP.PseudoBooleanCPCompilerCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.ExtendedResAndPR
open PNP.PudlakRealMonotoneCore
open PNP.ThresholdAndNaturalProofsFrontier
  (intSum intSum_nil intSum_cons intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left
    intSum_const intSum_comm)
open PNP.PseudoBooleanDominanceCore
open PNP.ERPLSSimulatesG1Theorem

/-! ## Section 1: Bit-Adder Cutting Planes Compiler (`KT '24 App A.1 Lemma 24`) & Diagonal Guard -/


/-- Extensionality for `CPLineq n`: equal coefficients and `rhs` imply equal inequalities. -/
theorem cpLineq_ext {n : Nat} {A B : CPLineq n}
    (hc : ∀ v : Fin n, A.coeffs v = B.coeffs v) (hr : A.rhs = B.rhs) : A = B := by
  cases A; cases B; congr 1; funext v; exact hc v

/-- Decidable syntactic equality test for `CPLineq n` comparing all `n` coefficients and `rhs`. -/
def cpLineqBEq {n : Nat} (A B : CPLineq n) : Bool :=
  (List.finRange n).all (fun v => A.coeffs v == B.coeffs v) && (A.rhs == B.rhs)

/-- `cpLineqBEq A B = true` iff `A = B`. -/
theorem cpLineqBEq_eq_true_iff {n : Nat} (A B : CPLineq n) :
    cpLineqBEq A B = true ↔ A = B := by
  dsimp only [cpLineqBEq]
  rw [Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hc, hr⟩
    cases A; cases B; congr 1
    funext v; exact of_decide_eq_true (by simpa [BEq.beq] using hc v (List.mem_finRange v))
  · rintro rfl
    exact ⟨fun v _ => by simp, rfl⟩

private def findPremiseIdx {n : Nat} :
    (F : PBFormula n) → (C : CPLineq n) → C ∈ F → { idx : Nat // idx < F.length ∧ F[idx]? = some C }
  | [], _, h => False.elim (by cases h)
  | x :: xs, C, h =>
      if heq : cpLineqBEq x C = true then
        ⟨0, Nat.zero_lt_succ _, by simp [(cpLineqBEq_eq_true_iff x C).mp heq]⟩
      else
        have hmem : C ∈ xs := by
          rcases List.mem_cons.mp h with rfl | hrest
          · exact False.elim (heq ((cpLineqBEq_eq_true_iff C C).mpr rfl))
          · exact hrest
        let r := findPremiseIdx xs C hmem
        ⟨r.1 + 1, Nat.succ_lt_succ r.2.1, r.2.2⟩

/-- Derive any member `C ∈ F` in a single `.axiomPremise` step. -/
def cpDerivOfMem {n : Nat} (F : PBFormula n) (C : CPLineq n) (hC : C ∈ F) : CPDeriv F [C] :=
  let r := findPremiseIdx F C hC
  { steps := [.axiomPremise r.1]
    valid := by simp [pbCPStepsValid, PBCPStep.isValid, r.2.1]
    targets := [0]
    targets_len := rfl
    targets_ok := fun k hk => by
      have hk0 : k = 0 := by simp at hk; exact hk
      subst hk0
      refine ⟨by simp, ?_⟩
      simp [pbCPRun, PBCPStep.ineq, List.getD_eq_getElem?_getD, r.2.2] }

/-- Single-step derivation of `0 ≥ 0`. -/
def cpDerivOfZero {n : Nat} (F : PBFormula n) : CPDeriv F [.zero n] where
  steps := [.axiomZero]
  valid := rfl
  targets := [0]
  targets_len := rfl
  targets_ok := fun k hk => by
    have hk0 : k = 0 := by simp at hk; exact hk
    subst hk0; exact ⟨by simp, rfl⟩

/-- Single-step derivation of `x_v ≥ 0`. -/
def cpDerivOfNonneg {n : Nat} (F : PBFormula n) (v : Fin n) :
    CPDeriv F [⟨fun w => if w == v then 1 else 0, 0⟩] where
  steps := [.axiomNonneg v]
  valid := rfl
  targets := [0]
  targets_len := rfl
  targets_ok := fun k hk => by
    have hk0 : k = 0 := by simp at hk; exact hk
    subst hk0; exact ⟨by simp, rfl⟩

/-- Single-step derivation of `-x_v ≥ -1`. -/
def cpDerivOfUpper {n : Nat} (F : PBFormula n) (v : Fin n) :
    CPDeriv F [⟨fun w => if w == v then -1 else 0, -1⟩] where
  steps := [.axiomUpper v]
  valid := rfl
  targets := [0]
  targets_len := rfl
  targets_ok := fun k hk => by
    have hk0 : k = 0 := by simp at hk; exact hk
    subst hk0; exact ⟨by simp, rfl⟩

/-- Transport the conclusion formula of a `CPDeriv` along a syntactic equality. -/
def cpDerivCastTarget {n : Nat} {F G₁ G₂ : PBFormula n} (h : G₁ = G₂) (d : CPDeriv F G₁) :
    CPDeriv F G₂ := h ▸ d

/-- `CPDeriv.castTarget` preserves step count. -/
theorem cpDerivCastTarget_steps_length {n : Nat} {F G₁ G₂ : PBFormula n} (h : G₁ = G₂)
    (d : CPDeriv F G₁) : (cpDerivCastTarget h d).steps.length = d.steps.length := by
  cases h; rfl

/-- Combine `F ⊢_CP [C₁]` and `F ⊢_CP [C₂]` into `F ⊢_CP [C₁ + k · C₂]` with `+2` steps. -/
def cpDerivAddScaled {n : Nat} {F : PBFormula n} {C₁ C₂ : CPLineq n}
    (d₁ : CPDeriv F [C₁]) (d₂ : CPDeriv F [C₂]) (k : Nat) :
    CPDeriv F [C₁.add (C₂.scale k)] :=
  let comb := d₁.combine d₂
  let t1 := comb.targets.getD 0 0
  let t2 := comb.targets.getD 1 0
  let m := comb.steps.length
  let extra : List (PBCPStep n) := [.scale k t2, .add t1 m]
  have ht1 := comb.targets_ok 0 (by simp)
  have ht2 := comb.targets_ok 1 (by simp)
  have hlen : (pbCPRun F [] comb.steps).length = m := by
    rw [pbCPRun_length, List.length_nil, Nat.zero_add]
  have hval_extra : pbCPStepsValid F (pbCPRun F [] comb.steps) extra = true := by
    simp only [extra, pbCPStepsValid, PBCPStep.isValid, Bool.and_eq_true, Bool.and_true,
      decide_eq_true_eq, List.length_append, List.length_singleton, hlen]
    exact ⟨ht2.1, Nat.lt_succ_of_lt ht1.1, Nat.lt_succ_self m⟩
  { steps := comb.steps ++ extra
    valid := by rw [pbCPStepsValid_append, comb.valid, Bool.true_and]; exact hval_extra
    targets := [m + 1]
    targets_len := rfl
    targets_ok := fun j hj => by
      have hj0 : j = 0 := by simp at hj; exact hj
      subst hj0
      refine ⟨by simp [extra, m], ?_⟩
      dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some, List.getElem_cons_zero]
      rw [pbCPRun_append]
      dsimp only [extra, pbCPRun, PBCPStep.ineq]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [List.length_append, List.length_singleton, hlen]),
        List.length_append, List.length_singleton, hlen, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
      have h1 : (pbCPRun F [] comb.steps ++
          [CPLineq.scale k ((pbCPRun F [] comb.steps).getD t2 (.zero n))]).getD t1 (.zero n) = C₁ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen]; exact ht1.1),
          ← List.getD_eq_getElem?_getD]
        exact ht1.2
      have h2 : (pbCPRun F [] comb.steps ++
          [CPLineq.scale k ((pbCPRun F [] comb.steps).getD t2 (.zero n))]).getD m (.zero n) =
          CPLineq.scale k C₂ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]), hlen,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        exact congrArg (CPLineq.scale k) ht2.2
      rw [← List.getD_eq_getElem?_getD, h1, h2] }

/-- Step count of `cpDerivAddScaled`. -/
theorem cpDerivAddScaled_steps_length {n : Nat} {F : PBFormula n} {C₁ C₂ : CPLineq n}
    (d₁ : CPDeriv F [C₁]) (d₂ : CPDeriv F [C₂]) (k : Nat) :
    (cpDerivAddScaled d₁ d₂ k).steps.length = d₁.steps.length + d₂.steps.length + 2 := by
  dsimp only [cpDerivAddScaled, CPDeriv.combine]
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]

/-- Append law for `intSum`. -/
theorem intSum_append {α : Type} (xs ys : List α) (f : α → Int) :
    intSum (xs ++ ys) f = intSum xs f + intSum ys f := by
  induction xs with
  | nil => simp [intSum_nil]
  | cons x rest ih => rw [List.cons_append, intSum_cons, intSum_cons, ih, Int.add_assoc]

/-- Map law for `intSum`. -/
theorem intSum_map {α β : Type} (xs : List α) (g : α → β) (f : β → Int) :
    intSum (xs.map g) f = intSum xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => rw [List.map_cons, intSum_cons, intSum_cons, ih]

/-- `intSum` vanishes when every summand is zero. -/
theorem intSum_zero_of_all_loc {α : Type} {xs : List α} {f : α → Int}
    (h : ∀ x ∈ xs, f x = 0) : intSum xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      rw [PNP.ThresholdAndNaturalProofsFrontier.intSum_cons, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      rfl

/-- Single-element extraction from `intSum` on a `Nodup` list. -/
theorem intSum_single_of_nodup_loc {α : Type} {xs : List α} (hnd : xs.Nodup)
    {a : α} (ha : a ∈ xs) {f : α → Int} (hzero : ∀ x ∈ xs, x ≠ a → f x = 0) :
    intSum xs f = f a := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
      rw [List.nodup_cons] at hnd
      rw [PNP.ThresholdAndNaturalProofsFrontier.intSum_cons]
      rcases List.mem_cons.mp ha with rfl | hmem
      · have hr : intSum rest f = 0 :=
          intSum_zero_of_all_loc fun y hy => hzero y (List.mem_cons_of_mem _ hy)
            (fun h => hnd.1 (h ▸ hy))
        rw [hr, Int.add_zero]
      · have hne : x ≠ a := fun h => hnd.1 (h ▸ hmem)
        rw [hzero x List.mem_cons_self hne, Int.zero_add]
        exact ih hnd.2 hmem (fun y hy hne' => hzero y (List.mem_cons_of_mem _ hy) hne')

/-- Embed a `CPLineq m` into `CPLineq n` along a variable map `f : Fin m → Fin n`. -/
def embedCPLineq {m n : Nat} (f : Fin m → Fin n) (C : CPLineq m) : CPLineq n where
  coeffs := fun u => intSum (List.finRange m) (fun i => if f i == u then C.coeffs i else 0)
  rhs := C.rhs

/-- On the image `f i` of an injective embedding `f`, `(embedCPLineq f C).coeffs (f i) = C.coeffs i`. -/
theorem embedCPLineq_coeffs_apply {m n : Nat} {f : Fin m → Fin n} (hf : Function.Injective f)
    (C : CPLineq m) (i : Fin m) :
    (embedCPLineq f C).coeffs (f i) = C.coeffs i := by
  dsimp only [embedCPLineq]
  have h1 := intSum_single_of_nodup_loc (List.nodup_finRange m) (List.mem_finRange i)
    (f := fun j => if f j == f i then C.coeffs j else 0) (fun j _ hne => by
      have hbf : (f j == f i) = false := decide_eq_false (fun heq => hne (hf heq))
      simp only [hbf, Bool.false_eq_true, ↓reduceIte])
  rw [h1]; simp

/-- Outside the range of `f`, `(embedCPLineq f C).coeffs u = 0`. -/
theorem embedCPLineq_coeffs_other {m n : Nat} (f : Fin m → Fin n) (C : CPLineq m)
    {u : Fin n} (hu : ∀ i : Fin m, f i ≠ u) :
    (embedCPLineq f C).coeffs u = 0 := by
  dsimp only [embedCPLineq]
  exact intSum_zero_of_all_loc fun i _ => by
    have hbf : (f i == u) = false := decide_eq_false (hu i)
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]

/-- `embedCPLineq f` commutes with `CPLineq.zero`, `add`, `scale`, `div`, and `clauseToCPLineq`. -/
theorem embedCPLineq_zero {m n : Nat} (f : Fin m → Fin n) :
    embedCPLineq f (.zero m) = .zero n := by
  dsimp only [embedCPLineq, CPLineq.zero]; congr 1
  funext u; exact intSum_zero_of_all_loc fun i _ => by by_cases h : (f i == u) = true <;> simp [h]

/-- `embedCPLineq f` commutes with `CPLineq.add`. -/
theorem embedCPLineq_add {m n : Nat} (f : Fin m → Fin n) (A B : CPLineq m) :
    embedCPLineq f (A.add B) = (embedCPLineq f A).add (embedCPLineq f B) := by
  dsimp only [embedCPLineq, CPLineq.add]; congr 1
  funext u
  rw [← PNP.ThresholdAndNaturalProofsFrontier.intSum_add]
  refine intSum_congr fun i _ => ?_
  by_cases h : (f i == u) = true <;> simp [h]

/-- `embedCPLineq f` commutes with `CPLineq.scale`. -/
theorem embedCPLineq_scale {m n : Nat} (f : Fin m → Fin n) (k : Nat) (A : CPLineq m) :
    embedCPLineq f (A.scale k) = (embedCPLineq f A).scale k := by
  dsimp only [embedCPLineq, CPLineq.scale]; congr 1
  funext u
  rw [intSum_mul_left (List.finRange m) (k : Int) (fun i => if f i == u then A.coeffs i else 0)]
  refine intSum_congr fun i _ => ?_
  by_cases h : (f i == u) = true <;> simp [h]

private theorem intSum_ediv_of_dvd {α : Type} (xs : List α) (f : α → Int) (d : Nat) (hd : 0 < d)
    (h : ∀ x ∈ xs, f x % (d : Int) = 0) :
    (intSum xs f) % (d : Int) = 0 ∧ (intSum xs f) / (d : Int) = intSum xs (fun x => f x / (d : Int)) := by
  induction xs with
  | nil => simp [intSum_nil]
  | cons x rest ih =>
      have hx := h x List.mem_cons_self
      have hrec := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      have hdne : (d : Int) ≠ 0 := by omega
      have ha : f x = (d : Int) * (f x / (d : Int)) :=
        (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hx)).symm
      have hb : intSum rest f = (d : Int) * (intSum rest f / (d : Int)) :=
        (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hrec.1)).symm
      rw [intSum_cons, intSum_cons]
      have hsum : f x + intSum rest f = (d : Int) * (f x / (d : Int) + intSum rest f / (d : Int)) := by
        rw [Int.mul_add, ← ha, ← hb]
      rw [hsum, Int.mul_emod_right, Int.mul_ediv_cancel_left _ hdne, hrec.2]
      exact ⟨rfl, rfl⟩

/-- `embedCPLineq f` commutes with `CPLineq.div d` for ANY map `f : Fin m → Fin n` whenever
`d > 0` divides every coefficient of `A`. -/
theorem embedCPLineq_div_any {m n : Nat} (f : Fin m → Fin n) (d : Nat) (hd : 0 < d)
    (A : CPLineq m) (hdvd : ∀ i : Fin m, A.coeffs i % (d : Int) = 0) :
    embedCPLineq f (A.div d) = (embedCPLineq f A).div d := by
  refine cpLineq_ext (fun u => ?_) rfl
  dsimp only [embedCPLineq, CPLineq.div]
  have hmem : ∀ i ∈ List.finRange m, (if f i == u then A.coeffs i else 0) % (d : Int) = 0 := by
    intro i _; by_cases h : (f i == u) = true
    · simp only [h, ↓reduceIte]; exact hdvd i
    · simp [h]
  rw [(intSum_ediv_of_dvd (List.finRange m) _ d hd hmem).2]
  refine intSum_congr fun i _ => ?_
  by_cases h : (f i == u) = true <;> simp [h]

/-- `embedCPLineq f` commutes with `clauseToCPLineq` and `mapClause f` for ANY map `f : Fin m → Fin n`. -/
theorem embedCPLineq_clauseToCPLineq_any {m n : Nat} (f : Fin m → Fin n) (c : Clause m) :
    embedCPLineq f (clauseToCPLineq c) = clauseToCPLineq (mapClause f c) := by
  refine cpLineq_ext (fun u => ?_) ?_
  · dsimp only [embedCPLineq, clauseToCPLineq, mapClause]
    rw [intSum_map]
    have hsplit : intSum (List.finRange m) (fun i => if f i == u then
        intSum c (fun l => if l.var == i then (if l.sign then (1 : Int) else -1) else 0) else 0) =
      intSum (List.finRange m) (fun i =>
        intSum c (fun l => if f i == u then
          (if l.var == i then (if l.sign then (1 : Int) else -1) else 0) else 0)) := by
      refine intSum_congr fun i _ => ?_
      by_cases h : (f i == u) = true
      · simp only [h, ↓reduceIte]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact (intSum_zero_of_all_loc fun _ _ => rfl).symm
    rw [hsplit, intSum_comm]
    refine intSum_congr fun l _ => ?_
    have h1 := intSum_single_of_nodup_loc (List.nodup_finRange m) (List.mem_finRange l.var)
      (f := fun i => if f i == u then
        (if l.var == i then (if l.sign then (1 : Int) else -1) else 0) else 0)
      (fun i _ hne => by
        have hbf : (l.var == i) = false := decide_eq_false (fun e => hne e.symm)
        by_cases hf : (f i == u) = true <;> simp [hf, hbf])
    rw [h1]; simp
  · dsimp only [embedCPLineq, clauseToCPLineq, mapClause]
    rw [intSum_map]

/-- Map a `PBCPStep m` along a variable map `f : Fin m → Fin n`. -/
def PBCPStep.embedVars {m n : Nat} (f : Fin m → Fin n) : PBCPStep m → PBCPStep n
  | .axiomZero => .axiomZero
  | .axiomNonneg v => .axiomNonneg (f v)
  | .axiomUpper v => .axiomUpper (f v)
  | .axiomPremise idx => .axiomPremise idx
  | .add i j => .add i j
  | .scale k i => .scale k i
  | .div d i => .div d i

private theorem pbCPRun_mapVars {m n : Nat} (f : Fin m → Fin n)
    (F : PBFormula m) (ss : List (PBCPStep m)) :
    ∀ (prev : List (CPLineq m)),
      pbCPStepsValid F prev ss = true →
      pbCPStepsValid (F.map (embedCPLineq f)) (prev.map (embedCPLineq f))
        (ss.map (PBCPStep.embedVars f)) = true ∧
      pbCPRun (F.map (embedCPLineq f)) (prev.map (embedCPLineq f))
        (ss.map (PBCPStep.embedVars f)) =
        (pbCPRun F prev ss).map (embedCPLineq f) := by
  induction ss with
  | nil => intro prev _; exact ⟨rfl, rfl⟩
  | cons s sr ih =>
      intro prev hv
      simp only [pbCPStepsValid, Bool.and_eq_true] at hv
      have hget : ∀ (xs : List (CPLineq m)) (i : Nat),
          (xs.map (embedCPLineq f)).getD i (.zero n) = embedCPLineq f (xs.getD i (.zero m)) := by
        intro xs i
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases xs[i]? with
        | none => exact (embedCPLineq_zero f).symm
        | some x => rfl
      have hstep : (PBCPStep.embedVars f s).isValid (F.map (embedCPLineq f)) (prev.map (embedCPLineq f)) = true ∧
          (PBCPStep.embedVars f s).ineq (F.map (embedCPLineq f)) (prev.map (embedCPLineq f)) =
            embedCPLineq f (s.ineq F prev) := by
        cases s with
        | axiomZero => exact ⟨rfl, (embedCPLineq_zero f).symm⟩
        | axiomNonneg v =>
            refine ⟨rfl, cpLineq_ext (fun u => ?_) rfl⟩
            dsimp only [PBCPStep.embedVars, PBCPStep.ineq, embedCPLineq]
            have h1 := intSum_single_of_nodup_loc (List.nodup_finRange m) (List.mem_finRange v)
              (f := fun i => if f i == u then (if i == v then (1 : Int) else 0) else 0)
              (fun i _ hne => by
                have hbf : (i == v) = false := decide_eq_false hne
                by_cases hf : (f i == u) = true <;> simp [hf, hbf])
            rw [h1]
            by_cases h : u = f v
            · subst h; simp
            · have h' : ¬(f v = u) := fun e => h e.symm; simp [h, h']
        | axiomUpper v =>
            refine ⟨rfl, cpLineq_ext (fun u => ?_) rfl⟩
            dsimp only [PBCPStep.embedVars, PBCPStep.ineq, embedCPLineq]
            have h1 := intSum_single_of_nodup_loc (List.nodup_finRange m) (List.mem_finRange v)
              (f := fun i => if f i == u then (if i == v then (-1 : Int) else 0) else 0)
              (fun i _ hne => by
                have hbf : (i == v) = false := decide_eq_false hne
                by_cases hf : (f i == u) = true <;> simp [hf, hbf])
            rw [h1]
            by_cases h : u = f v
            · subst h; simp
            · have h' : ¬(f v = u) := fun e => h e.symm; simp [h, h']
        | axiomPremise idx =>
            have hidx : idx < F.length := of_decide_eq_true hv.1
            exact ⟨by dsimp only [PBCPStep.embedVars, PBCPStep.isValid]; simp [hidx], hget F idx⟩
        | add i j =>
            simp only [PBCPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            exact ⟨by dsimp only [PBCPStep.embedVars, PBCPStep.isValid]; simp [hv.1.1, hv.1.2],
              by dsimp only [PBCPStep.embedVars, PBCPStep.ineq]; rw [hget prev i, hget prev j, embedCPLineq_add]⟩
        | scale k i =>
            have hi : i < prev.length := of_decide_eq_true hv.1
            exact ⟨by dsimp only [PBCPStep.embedVars, PBCPStep.isValid]; simp [hi],
              by dsimp only [PBCPStep.embedVars, PBCPStep.ineq]; rw [hget prev i, embedCPLineq_scale]⟩
        | div d i =>
            simp only [PBCPStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true, beq_iff_eq] at hv
            have hdvd : ∀ j : Fin m, (prev.getD i (.zero m)).coeffs j % (d : Int) = 0 :=
              fun j => hv.1.2 j (List.mem_finRange j)
            refine ⟨?_, by
              dsimp only [PBCPStep.embedVars, PBCPStep.ineq]
              rw [hget prev i, embedCPLineq_div_any f d hv.1.1.2 _ hdvd]⟩
            simp only [PBCPStep.embedVars, PBCPStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true, beq_iff_eq, List.length_map]
            refine ⟨⟨hv.1.1.1, hv.1.1.2⟩, fun u _ => ?_⟩
            rw [hget prev i]; dsimp only [embedCPLineq]
            exact (intSum_ediv_of_dvd (List.finRange m) _ d hv.1.1.2 (fun j _ => by
              by_cases h : (f j == u) = true
              · simp only [h, ↓reduceIte]; exact hdvd j
              · simp [h])).1
      have hnext := ih (prev ++ [s.ineq F prev]) hv.2
      simp only [List.map_cons, pbCPStepsValid, pbCPRun, Bool.and_eq_true, hstep.1, hstep.2]
      have hmap_app : prev.map (embedCPLineq f) ++ [embedCPLineq f (s.ineq F prev)] =
          (prev ++ [s.ineq F prev]).map (embedCPLineq f) := by simp
      rw [hmap_app]
      exact ⟨⟨trivial, hnext.1⟩, hnext.2⟩

/-- Lift a `CPDeriv F G` along ANY variable map `f : Fin m → Fin n` (even non-injective!) with
identical step count. -/
def cpDerivMapVars {m n : Nat} (f : Fin m → Fin n) {F G : PBFormula m} (π : CPDeriv F G) :
    CPDeriv (F.map (embedCPLineq f)) (G.map (embedCPLineq f)) where
  steps := π.steps.map (PBCPStep.embedVars f)
  valid := by simpa using (pbCPRun_mapVars f F π.steps [] π.valid).1
  targets := π.targets
  targets_len := by simp [π.targets_len]
  targets_ok := fun k hk => by
    have hk' : k < G.length := by simpa using hk
    have htk := π.targets_ok k hk'
    have hrun := (pbCPRun_mapVars f F π.steps [] π.valid).2
    refine ⟨by simpa using htk.1, ?_⟩
    rw [show pbCPRun (F.map (embedCPLineq f)) [] (π.steps.map (PBCPStep.embedVars f)) =
      (pbCPRun F [] π.steps).map (embedCPLineq f) by simpa using hrun]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [pbCPRun_length, List.length_nil, Nat.zero_add]; exact htk.1),
      Option.map_some, Option.getD_some, List.getElem_map]
    have hget : (pbCPRun F [] π.steps).getD (π.targets.getD k 0) (.zero m) = G[k] := htk.2
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [pbCPRun_length, List.length_nil, Nat.zero_add]; exact htk.1),
      Option.getD_some] at hget
    rw [hget]

/-- Remap a `CPDeriv F G` into any superset premise list `F'` with identical step count. -/
def cpDerivWeakenSub {n : Nat} {F F' G : PBFormula n} (hsub : ∀ C ∈ F, C ∈ F')
    (d : CPDeriv F G) : CPDeriv F' G :=
  let pmap : Nat → Nat := fun idx =>
    if h : idx < F.length then (findPremiseIdx F' (F[idx]'h) (hsub _ (List.getElem_mem h))).1 else 0
  have hpmap : ∀ idx < F.length, pmap idx < F'.length ∧
      F'.getD (pmap idx) (.zero n) = F.getD idx (.zero n) := by
    intro idx hi
    dsimp only [pmap]; rw [dite_eq_left hi]
    let r := findPremiseIdx F' (F[idx]'hi) (hsub _ (List.getElem_mem hi))
    refine ⟨r.2.1, ?_⟩
    rw [List.getD_eq_getElem?_getD, r.2.2, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  d.remap pmap hpmap

/-- Target inequality `-x + y - z + 2 c_out ≥ 0` for the bit-0 adder cell (`c_in = 0`). -/
def bitEqNoneTarget : CPLineq 4 where
  coeffs := fun i => match i.val with | 0 => -1 | 1 => 1 | 2 => -1 | _ => 2
  rhs := 0

/-- Exact 16-step Cutting Planes derivation of `-x + y - z + 2 c_out ≥ 0` from the bit-0 adder
clauses `bitEqClauses 0 1 2 3 none` (`KT '24 App A.1 Lemma 24` base gadget). -/
def cpDeriv_bitEq_none_neg_fin4 :
    CPDeriv (cnfToPB (bitEqClauses (0 : Fin 4) 1 2 3 none)) [bitEqNoneTarget] where
  steps :=
    [.axiomPremise 2, .axiomPremise 3, .axiomPremise 4,
     .axiomNonneg ⟨1, by omega⟩, .axiomNonneg ⟨3, by omega⟩,
     .add 3 4, .add 2 0, .add 6 5, .div 2 7,
     .add 2 1, .add 9 5, .div 2 10, .add 8 11,
     .add 2 4, .add 12 13, .div 2 14]
  valid := by decide
  targets := [15]
  targets_len := rfl
  targets_ok := fun k hk => by
    have hk0 : k = 0 := by simp at hk; exact hk
    subst hk0
    refine ⟨by decide, ?_⟩
    dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some, List.getElem_cons_zero]
    exact (cpLineqBEq_eq_true_iff _ _).mp (by decide)

/-- Target inequality `-x + y - z + 2 c_out - c_in ≥ 0` for a general full-adder cell (`i ≥ 1`). -/
def bitEqSomeTarget : CPLineq 5 where
  coeffs := fun i => match i.val with | 0 => -1 | 1 => 1 | 2 => -1 | 3 => 2 | _ => -1
  rhs := 0

/-- Exact 42-step Cutting Planes derivation of `-x + y - z + 2 c_out - c_in ≥ 0` from the full-adder
clauses `bitEqClauses 0 1 2 3 (some 4)` (`KT '24 App A.1 Lemma 24` inductive gadget). -/
def cpDeriv_bitEq_some_neg_fin5 :
    CPDeriv (cnfToPB (bitEqClauses (0 : Fin 5) 1 2 3 (some 4))) [bitEqSomeTarget] where
  steps :=
    [.axiomPremise 4, .axiomPremise 5, .axiomPremise 6, .axiomPremise 7,
     .axiomPremise 8, .axiomPremise 9, .axiomPremise 10,
     .axiomNonneg (1 : Fin 5), .axiomNonneg (3 : Fin 5),
     .axiomNonneg (4 : Fin 5), .axiomUpper (4 : Fin 5),
     .add 7 8, .add 11 9, .add 4 0, .add 13 12, .div 2 14,
     .add 4 1, .add 16 12, .div 2 17, .add 15 18, .add 4 8,
     .add 19 20, .div 2 21, .add 5 6, .add 23 7, .add 3 10,
     .add 25 24, .div 2 26, .add 2 10, .add 28 24, .div 2 29,
     .add 27 30, .add 23 31, .div 2 32, .add 22 33, .div 2 34,
     .add 22 35, .div 2 36, .add 33 35, .div 2 38, .add 37 39, .div 2 40]
  valid := by decide
  targets := [41]
  targets_len := rfl
  targets_ok := fun k hk => by
    have hk0 : k = 0 := by simp at hk; exact hk
    subst hk0
    refine ⟨by decide, ?_⟩
    dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some, List.getElem_cons_zero]
    exact (cpLineqBEq_eq_true_iff _ _).mp (by decide)

/-- Strict linear reverse-lexicographic inequality `L_<(x, y)`:
`∑_{i=0}^{r-1} 2^i y_i - ∑_{i=0}^{r-1} 2^i x_i ≥ 1` on the `4 * r + 1` bit-adder layout. -/
def lLtIneq (r : Nat) : CPLineq (4 * r + 1) where
  coeffs := fun v =>
    if v.val < r then -(2 ^ v.val : Int)
    else if v.val < 2 * r then (2 ^ (v.val - r) : Int)
    else 0
  rhs := 1

/-- Inductive telescoping inequality `E⁻_j` (`Y_j - X_j - Z_j + 2^j · c_j ≥ 0`) for `0 ≤ j ≤ r`. -/
def adderPrefixNegIneq (r j : Nat) : CPLineq (4 * r + 1) where
  coeffs := fun v =>
    if v.val < j ∧ v.val < r then -(2 ^ v.val : Int)
    else if r ≤ v.val ∧ v.val < r + j ∧ v.val < 2 * r then (2 ^ (v.val - r) : Int)
    else if 2 * r ≤ v.val ∧ v.val < 2 * r + j ∧ v.val < 3 * r + 1 then -(2 ^ (v.val - 2 * r) : Int)
    else if 0 < j ∧ j ≤ r ∧ v.val = 3 * r + 1 + (j - 1) then (2 ^ j : Int)
    else 0
  rhs := 0

private theorem cpDeriv_adderPrefixNeg_ind (r : Nat) :
    ∀ j ≤ r, ∃ d : CPDeriv (cnfToPB (adderDeltaCNF r)) [adderPrefixNegIneq r j],
      d.steps.length ≤ 45 * j + 1 := by
  intro j; induction j with
  | zero =>
      intro _
      have hz : CPLineq.zero (4 * r + 1) = adderPrefixNegIneq r 0 :=
        cpLineq_ext (fun v => by dsimp only [CPLineq.zero, adderPrefixNegIneq]; split_ifs <;> first | rfl | omega) rfl
      exact ⟨cpDerivCastTarget (by rw [hz]) (cpDerivOfZero _), by rw [cpDerivCastTarget_steps_length]; rfl⟩
  | succ j ih =>
      intro hj; obtain ⟨dPrev, hPrevLen⟩ := ih (by omega); have hjr : j < r := by omega
      have hcell_sub : ∀ (vci : Option (Fin (4 * r + 1)))
          (hvci : vci = if h : j = 0 then none else some (adderC r ⟨j - 1, by omega⟩)),
          ∀ c ∈ bitEqClauses (adderX r ⟨j, hjr⟩) (adderY r ⟨j, hjr⟩)
              (adderZ r ⟨j, by omega⟩) (adderC r ⟨j, hjr⟩) vci, c ∈ adderDeltaCNF r := fun vci hvci c hc =>
        List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨⟨j, hjr⟩, List.mem_finRange _, by simpa [hvci] using hc⟩))
      let bitTgt : CPLineq (4 * r + 1) :=
        ⟨fun v => if v.val = j then -1 else if v.val = r + j then 1 else if v.val = 2 * r + j then -1
          else if v.val = 3 * r + 1 + j then 2 else if 0 < j ∧ v.val = 3 * r + 1 + (j - 1) then -1 else 0, 0⟩
      have hbit_ex : ∃ dBit : CPDeriv (cnfToPB (adderDeltaCNF r)) [bitTgt], dBit.steps.length ≤ 42 := by
        by_cases hj0 : j = 0
        · subst hj0
          let f : Fin 4 → Fin (4 * r + 1) := fun i => match i with
            | ⟨0, _⟩ => adderX r ⟨0, hjr⟩ | ⟨1, _⟩ => adderY r ⟨0, hjr⟩
            | ⟨2, _⟩ => adderZ r ⟨0, by omega⟩ | ⟨3, _⟩ => adderC r ⟨0, hjr⟩
          have hf : Function.Injective f := fun ⟨a, _⟩ ⟨b, _⟩ hab => by
            have hval := congrArg Fin.val hab
            interval_cases a <;> interval_cases b <;> dsimp only [f, adderX, adderY, adderZ, adderC] at hval <;>
              first | rfl | omega
          have hmem : ∀ C ∈ (cnfToPB (bitEqClauses (0 : Fin 4) 1 2 3 none)).map (embedCPLineq f),
              C ∈ cnfToPB (adderDeltaCNF r) := by
            intro C hC; rcases List.mem_map.mp hC with ⟨_, hC', rfl⟩
            rcases List.mem_map.mp hC' with ⟨c, hc, rfl⟩
            rw [embedCPLineq_clauseToCPLineq_any f c]
            exact List.mem_map.mpr ⟨mapClause f c, hcell_sub none rfl _ (List.mem_map.mpr ⟨c, hc, rfl⟩), rfl⟩
          have htarg : [embedCPLineq f bitEqNoneTarget] = [bitTgt] := by
            refine congrArg (· :: []) (cpLineq_ext (fun v => ?_) rfl)
            by_cases hex : ∃ i : Fin 4, f i = v
            · rcases hex with ⟨⟨i, hi⟩, rfl⟩
              rw [embedCPLineq_coeffs_apply hf bitEqNoneTarget ⟨i, hi⟩]
              interval_cases i <;> dsimp only [bitEqNoneTarget, bitTgt, f, adderX, adderY, adderZ, adderC] <;>
                split_ifs <;> first | rfl | omega
            · have hout : ∀ i : Fin 4, f i ≠ v := fun i hi => hex ⟨i, hi⟩
              rw [embedCPLineq_coeffs_other f _ hout]; dsimp only [bitTgt]
              have hne : v.val ≠ 0 ∧ v.val ≠ r ∧ v.val ≠ 2 * r ∧ v.val ≠ 3 * r + 1 :=
                ⟨fun e => hout 0 (Fin.ext (by dsimp [f, adderX]; omega)),
                 fun e => hout 1 (Fin.ext (by dsimp [f, adderY]; omega)),
                 fun e => hout 2 (Fin.ext (by dsimp [f, adderZ]; omega)),
                 fun e => hout 3 (Fin.ext (by dsimp [f, adderC]; omega))⟩
              split_ifs <;> first | rfl | omega
          exact ⟨cpDerivCastTarget htarg (cpDerivWeakenSub hmem (cpDerivMapVars f cpDeriv_bitEq_none_neg_fin4)),
            by rw [cpDerivCastTarget_steps_length]; simp [cpDerivWeakenSub, CPDeriv.remap, cpDerivMapVars,
              cpDeriv_bitEq_none_neg_fin4]⟩
        · let f : Fin 5 → Fin (4 * r + 1) := fun i => match i with
            | ⟨0, _⟩ => adderX r ⟨j, hjr⟩ | ⟨1, _⟩ => adderY r ⟨j, hjr⟩ | ⟨2, _⟩ => adderZ r ⟨j, by omega⟩
            | ⟨3, _⟩ => adderC r ⟨j, hjr⟩ | ⟨4, _⟩ => adderC r ⟨j - 1, by omega⟩
          have hf : Function.Injective f := fun ⟨a, _⟩ ⟨b, _⟩ hab => by
            have hval := congrArg Fin.val hab
            interval_cases a <;> interval_cases b <;> dsimp only [f, adderX, adderY, adderZ, adderC] at hval <;>
              first | rfl | omega
          have hmem : ∀ C ∈ (cnfToPB (bitEqClauses (0 : Fin 5) 1 2 3 (some 4))).map (embedCPLineq f),
              C ∈ cnfToPB (adderDeltaCNF r) := by
            intro C hC; rcases List.mem_map.mp hC with ⟨_, hC', rfl⟩
            rcases List.mem_map.mp hC' with ⟨c, hc, rfl⟩
            rw [embedCPLineq_clauseToCPLineq_any f c]
            exact List.mem_map.mpr ⟨mapClause f c, hcell_sub (some (adderC r ⟨j - 1, by omega⟩)) (by simp [hj0]) _
              (List.mem_map.mpr ⟨c, hc, rfl⟩), rfl⟩
          have htarg : [embedCPLineq f bitEqSomeTarget] = [bitTgt] := by
            refine congrArg (· :: []) (cpLineq_ext (fun v => ?_) rfl)
            by_cases hex : ∃ i : Fin 5, f i = v
            · rcases hex with ⟨⟨i, hi⟩, rfl⟩
              rw [embedCPLineq_coeffs_apply hf bitEqSomeTarget ⟨i, hi⟩]
              interval_cases i <;> dsimp only [bitEqSomeTarget, bitTgt, f, adderX, adderY, adderZ, adderC] <;>
                split_ifs <;> first | rfl | omega
            · have hout : ∀ i : Fin 5, f i ≠ v := fun i hi => hex ⟨i, hi⟩
              rw [embedCPLineq_coeffs_other f _ hout]; dsimp only [bitTgt]
              have hne : v.val ≠ j ∧ v.val ≠ r + j ∧ v.val ≠ 2 * r + j ∧
                  v.val ≠ 3 * r + 1 + j ∧ v.val ≠ 3 * r + 1 + (j - 1) :=
                ⟨fun e => hout 0 (Fin.ext (by dsimp [f, adderX]; omega)),
                 fun e => hout 1 (Fin.ext (by dsimp [f, adderY]; omega)),
                 fun e => hout 2 (Fin.ext (by dsimp [f, adderZ]; omega)),
                 fun e => hout 3 (Fin.ext (by dsimp [f, adderC]; omega)),
                 fun e => hout 4 (Fin.ext (by dsimp [f, adderC]; omega))⟩
              split_ifs <;> first | rfl | omega
          exact ⟨cpDerivCastTarget htarg (cpDerivWeakenSub hmem (cpDerivMapVars f cpDeriv_bitEq_some_neg_fin5)),
            by rw [cpDerivCastTarget_steps_length]; simp [cpDerivWeakenSub, CPDeriv.remap, cpDerivMapVars,
              cpDeriv_bitEq_some_neg_fin5]⟩
      obtain ⟨dBit, hBitLen⟩ := hbit_ex
      have htarget_eq : [CPLineq.add (adderPrefixNegIneq r j) (CPLineq.scale (2 ^ j) bitTgt)] =
          [adderPrefixNegIneq r (j + 1)] := by
        refine congrArg (· :: []) (cpLineq_ext (fun v => ?_)
          (by simp [CPLineq.add, CPLineq.scale, adderPrefixNegIneq, bitTgt]))
        dsimp only [CPLineq.add, CPLineq.scale, adderPrefixNegIneq, bitTgt]
        have hpow : (2 ^ (j + 1) : Int) = (2 ^ j : Int) * 2 := pow_succ (2 : Int) j
        have hpart : v.val < j ∨ v.val = j ∨ (r ≤ v.val ∧ v.val < r + j) ∨ v.val = r + j ∨
            (2 * r ≤ v.val ∧ v.val < 2 * r + j) ∨ v.val = 2 * r + j ∨ v.val = 3 * r + 1 + j ∨
            (0 < j ∧ v.val = 3 * r + 1 + (j - 1)) ∨
            (¬v.val < j + 1 ∧ ¬(r ≤ v.val ∧ v.val < r + (j + 1)) ∧
             ¬(2 * r ≤ v.val ∧ v.val < 2 * r + (j + 1)) ∧ v.val ≠ 3 * r + 1 + j ∧
             ¬(0 < j ∧ v.val = 3 * r + 1 + (j - 1))) := by omega
        rcases hpart with h | h | h | h | h | h | h | h | h
        · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; push_cast; ring
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left h, ite_eq_left (by omega), h]; push_cast; ring
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega)]; push_cast; ring
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left h, ite_eq_right (by omega), ite_eq_left (by omega),
            show v.val - r = j by omega]; push_cast; ring
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; push_cast; ring
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega), show v.val - 2 * r = j by omega]; push_cast; ring
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h,
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          push_cast; rw [hpow]; ring
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]; push_cast; ring
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]; push_cast; ring
      refine ⟨cpDerivCastTarget htarget_eq (cpDerivAddScaled dPrev dBit (2 ^ j)), ?_⟩
      rw [cpDerivCastTarget_steps_length, cpDerivAddScaled_steps_length]; omega

/-- **`KT '24 Appendix A.1 Lemma 24` (`P_<(x, y)^* ⊢_CP L_<(x, y)`):**
for every bit-width `r : Nat`, Cutting Planes derives the strict linear reverse-lexicographic
inequality `L_<(x, y)` (`∑_{i<r} 2^i y_i - ∑_{i<r} 2^i x_i ≥ 1`) from the bit-adder CNF
`cnfToPB (pLtCNF r)` in at most `50 * r + 12` steps! -/
theorem cpDeriv_pLt_to_lLt (r : Nat) :
    ∃ d : CPDeriv (cnfToPB (pLtCNF r)) [lLtIneq r], d.size ≤ 50 * r + 12 := by
  cases r with
  | zero =>
      have hmem : clauseToCPLineq (adderStrictDisjClause 0) ∈ cnfToPB (pLtCNF 0) :=
        List.mem_map.mpr ⟨adderStrictDisjClause 0, List.mem_append.mpr (Or.inr (by simp)), rfl⟩
      have heq : [clauseToCPLineq (adderStrictDisjClause 0)] = [lLtIneq 0] :=
        congrArg (· :: []) (cpLineq_ext (fun v => by simp [clauseToCPLineq, adderStrictDisjClause, lLtIneq, intSum_nil])
          (by simp [clauseToCPLineq, adderStrictDisjClause, lLtIneq, intSum_nil]))
      exact ⟨cpDerivCastTarget heq (cpDerivOfMem _ _ hmem),
        by dsimp only [CPDeriv.size]; rw [cpDerivCastTarget_steps_length]; simp [cpDerivOfMem]⟩
  | succ r' =>
      let r := r' + 1
      obtain ⟨dPref0, hPrefLen⟩ := cpDeriv_adderPrefixNeg_ind r r (Nat.le_refl r)
      let dPref : CPDeriv (cnfToPB (pLtCNF r)) [adderPrefixNegIneq r r] :=
        cpDerivWeakenSub (fun C hC => by
          rcases List.mem_map.mp hC with ⟨c, hc, rfl⟩
          exact List.mem_map.mpr ⟨c, List.mem_append.mpr (Or.inl hc), rfl⟩) dPref0
      let zr : Fin (4 * r + 1) := adderZ r ⟨r, by omega⟩
      let cr : Fin (4 * r + 1) := adderC r ⟨r', by omega⟩
      have htop_mem : clauseToCPLineq [⟨zr, false⟩, ⟨cr, false⟩] ∈ cnfToPB (pLtCNF r) :=
        List.mem_map.mpr ⟨_, List.mem_append.mpr (Or.inl (List.mem_append.mpr
          (Or.inr (by simp [adderTopClauses, r, zr, cr])))), rfl⟩
      have hzr_mem : clauseToCPLineq [⟨zr, true⟩] ∈ cnfToPB (pLtCNF r) :=
        List.mem_map.mpr ⟨_, List.mem_append.mpr (Or.inr (by simp [zr])), rfl⟩
      have hdisj_mem : clauseToCPLineq (adderStrictDisjClause r) ∈ cnfToPB (pLtCNF r) :=
        List.mem_map.mpr ⟨_, List.mem_append.mpr (Or.inr (by simp)), rfl⟩
      let d3 := cpDerivAddScaled (cpDerivAddScaled (cpDerivAddScaled dPref
        (cpDerivOfMem _ _ htop_mem) (2 ^ r)) (cpDerivOfMem _ _ hzr_mem) (2 ^ r))
        (cpDerivOfMem _ _ hdisj_mem) 1
      let remIneq (m : Nat) : CPLineq (4 * r + 1) :=
        { coeffs := fun v => if v.val < r then -(2 ^ v.val : Int)
            else if v.val < 2 * r then (2 ^ (v.val - r) : Int)
            else if 2 * r + m ≤ v.val ∧ v.val < 3 * r then -(2 ^ (v.val - 2 * r) : Int) + 1 else 0
          rhs := 1 }
      have hd3_eq : [CPLineq.add (CPLineq.add (CPLineq.add (adderPrefixNegIneq r r)
          (CPLineq.scale (2 ^ r) (clauseToCPLineq [⟨zr, false⟩, ⟨cr, false⟩])))
          (CPLineq.scale (2 ^ r) (clauseToCPLineq [⟨zr, true⟩])))
          (CPLineq.scale 1 (clauseToCPLineq (adderStrictDisjClause r)))] = [remIneq 0] := by
        have hdisj_c : ∀ v : Fin (4 * r + 1), (clauseToCPLineq (adderStrictDisjClause r)).coeffs v =
            if 2 * r ≤ v.val ∧ v.val < 3 * r then 1 else 0 := fun v => by
          dsimp only [clauseToCPLineq, adderStrictDisjClause]; rw [intSum_map]; simp only [↓reduceIte]
          by_cases hv : 2 * r ≤ v.val ∧ v.val < 3 * r
          · let j : Fin r := ⟨v.val - 2 * r, by omega⟩
            rw [intSum_single_of_nodup_loc (List.nodup_finRange r) (List.mem_finRange j) (fun i _ hne => by
              have hbf : (adderZ r ⟨i.val, by omega⟩ == v) = false := beq_eq_false_iff_ne.mpr fun e =>
                hne (Fin.ext (by have := congrArg Fin.val e; dsimp [adderZ] at this; dsimp [j]; omega))
              simp [hbf])]
            have hbe : (adderZ r ⟨j.val, by omega⟩ == v) = true :=
              beq_iff_eq.mpr (Fin.ext (by dsimp [adderZ, j]; omega))
            simp [hbe, hv]
          · rw [intSum_zero_of_all_loc fun i _ => by
              have hbf : (adderZ r ⟨i.val, by omega⟩ == v) = false := beq_eq_false_iff_ne.mpr fun e => by
                have := congrArg Fin.val e; dsimp [adderZ] at this; omega
              simp [hbf]]; simp [hv]
        have hdisj_r : (clauseToCPLineq (adderStrictDisjClause r)).rhs = 1 := by
          dsimp only [clauseToCPLineq, adderStrictDisjClause]; rw [intSum_map]
          simp only [↓reduceIte]; rw [intSum_zero_of_all_loc (fun _ _ => rfl)]; rfl
        refine congrArg (· :: []) (cpLineq_ext (fun v => ?_) ?_)
        · dsimp only [CPLineq.add, CPLineq.scale, remIneq]; rw [hdisj_c v]
          dsimp only [clauseToCPLineq, adderPrefixNegIneq]
          rw [intSum_cons, intSum_cons, intSum_nil, intSum_cons, intSum_nil]
          have hzrv : zr.val = 3 * r := by dsimp [zr, adderZ]; omega
          have hcrv : cr.val = 3 * r + 1 + r' := rfl
          have hbz : (zr == v) = true ↔ v.val = 3 * r := by rw [beq_iff_eq, Fin.ext_iff, hzrv]; omega
          have hbc : (cr == v) = true ↔ v.val = 3 * r + 1 + r' := by rw [beq_iff_eq, Fin.ext_iff, hcrv]; omega
          simp only [hbz, hbc, Bool.false_eq_true, ↓reduceIte]
          have hpart : v.val < r ∨ (r ≤ v.val ∧ v.val < 2 * r) ∨ (2 * r ≤ v.val ∧ v.val < 3 * r) ∨
              v.val = 3 * r ∨ v.val = 3 * r + 1 + r' ∨
              (3 * r < v.val ∧ v.val ≠ 3 * r + 1 + r') := by omega
          rcases hpart with h | h | h | h | h | h
          · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left h]; push_cast; ring
          · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
            push_cast; ring
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h, ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left (by omega)]; push_cast; ring
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_left h, ite_eq_right (by omega), ite_eq_left h, ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; push_cast; ring
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
              ite_eq_right (by omega), ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; push_cast; ring
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; push_cast; ring
        · dsimp only [CPLineq.add, CPLineq.scale, remIneq]; rw [hdisj_r]
          simp only [clauseToCPLineq, adderPrefixNegIneq, intSum_cons, intSum_nil]; push_cast; ring
      let dRem0 : CPDeriv (cnfToPB (pLtCNF r)) [remIneq 0] := cpDerivCastTarget hd3_eq d3
      have hclear : ∀ m ≤ r, ∃ d : CPDeriv (cnfToPB (pLtCNF r)) [remIneq m],
          d.steps.length ≤ dRem0.steps.length + 3 * m := by
        intro m; induction m with
        | zero => intro _; exact ⟨dRem0, by omega⟩
        | succ m ih =>
            intro hm; obtain ⟨dm, hdm⟩ := ih (by omega)
            let zm : Fin (4 * r + 1) := adderZ r ⟨m, by omega⟩
            have heqm : [CPLineq.add (remIneq m)
                (CPLineq.scale (2 ^ m - 1) ⟨fun w => if w == zm then 1 else 0, 0⟩)] = [remIneq (m + 1)] := by
              refine congrArg (· :: []) (cpLineq_ext (fun v => ?_) (by simp [CPLineq.add, CPLineq.scale, remIneq]))
              dsimp only [CPLineq.add, CPLineq.scale, remIneq]
              have hzm : (v == zm) = true ↔ v.val = 2 * r + m := by
                rw [beq_iff_eq, Fin.ext_iff]; dsimp [zm, adderZ]; omega
              simp only [hzm]
              have hcast : ((2 ^ m - 1 : Nat) : Int) = (2 ^ m : Int) - 1 := by
                rw [Nat.cast_sub (Nat.one_le_pow m 2 (by omega))]; simp
              have hpart : v.val < r ∨ (r ≤ v.val ∧ v.val < 2 * r) ∨ v.val = 2 * r + m ∨
                  (2 * r + (m + 1) ≤ v.val ∧ v.val < 3 * r) ∨
                  (2 * r ≤ v.val ∧ v.val < 2 * r + m) ∨ 3 * r ≤ v.val := by omega
              rcases hpart with h | h | h | h | h | h
              · simp only [h, show ¬(v.val = 2 * r + m) by omega, ↓reduceIte, Int.mul_zero, Int.add_zero]
              · simp only [show ¬(v.val < r) by omega, show v.val < 2 * r by omega,
                  show ¬(v.val = 2 * r + m) by omega, ↓reduceIte, Int.mul_zero, Int.add_zero]
              · rw [h]; simp only [show ¬(2 * r + m < r) by omega, show ¬(2 * r + m < 2 * r) by omega,
                  show 2 * r + m ≤ 2 * r + m by omega, show 2 * r + m < 3 * r by omega,
                  show ¬(2 * r + (m + 1) ≤ 2 * r + m) by omega, and_self, false_and, ↓reduceIte,
                  show 2 * r + m - 2 * r = m by omega, hcast]; ring
              · simp only [show ¬(v.val < r) by omega, show ¬(v.val < 2 * r) by omega,
                  show 2 * r + m ≤ v.val ∧ v.val < 3 * r by omega,
                  show ¬(v.val = 2 * r + m) by omega, h, ↓reduceIte, Int.mul_zero, Int.add_zero]
              · simp only [show ¬(v.val < r) by omega, show ¬(v.val < 2 * r) by omega,
                  show ¬(2 * r + m ≤ v.val ∧ v.val < 3 * r) by omega,
                  show ¬(v.val = 2 * r + m) by omega,
                  show ¬(2 * r + (m + 1) ≤ v.val ∧ v.val < 3 * r) by omega,
                  ↓reduceIte, Int.mul_zero, Int.add_zero]
              · simp only [show ¬(v.val < r) by omega, show ¬(v.val < 2 * r) by omega,
                  show ¬(2 * r + m ≤ v.val ∧ v.val < 3 * r) by omega,
                  show ¬(v.val = 2 * r + m) by omega,
                  show ¬(2 * r + (m + 1) ≤ v.val ∧ v.val < 3 * r) by omega,
                  ↓reduceIte, Int.mul_zero, Int.add_zero]
            refine ⟨cpDerivCastTarget heqm (cpDerivAddScaled dm (cpDerivOfNonneg _ zm) (2 ^ m - 1)), ?_⟩
            rw [cpDerivCastTarget_steps_length, cpDerivAddScaled_steps_length]
            simp only [cpDerivOfNonneg, List.length_singleton]; omega
      obtain ⟨dFinal, hdFinalLen⟩ := hclear r (Nat.le_refl r)
      have hfinal_eq : [remIneq r] = [lLtIneq r] :=
        congrArg (· :: []) (cpLineq_ext
          (fun v => by dsimp only [remIneq, lLtIneq]; split_ifs <;> first | rfl | omega) rfl)
      refine ⟨cpDerivCastTarget hfinal_eq dFinal, ?_⟩
      dsimp only [CPDeriv.size]; rw [cpDerivCastTarget_steps_length]
      have hdRem0Len : dRem0.steps.length = dPref0.steps.length + 9 := by
        dsimp only [dRem0, d3, dPref]
        rw [cpDerivCastTarget_steps_length, cpDerivAddScaled_steps_length,
          cpDerivAddScaled_steps_length, cpDerivAddScaled_steps_length]
        simp [cpDerivOfMem, cpDerivWeakenSub, CPDeriv.remap]
      omega

/-! ## Section 3: Appendix A.4 Redundance Compiler, `WeakLinDom`, & `LinDom` Simulates `ER-PLS` -/

/-- Derive every constraint of a subset `G ⊆ F` in `G.length` premise steps. -/
def cpDerivOfSub {n : Nat} (F : PBFormula n) :
    (G : PBFormula n) → (∀ C ∈ G, C ∈ F) → CPDeriv F G
  | [], _ => CPDeriv.empty F
  | C :: rest, hsub =>
      (cpDerivOfMem F C (hsub C List.mem_cons_self)).combine
        (cpDerivOfSub F rest fun D hD => hsub D (List.mem_cons_of_mem C hD))

/-- Exact step count of `cpDerivOfSub`. -/
theorem cpDerivOfSub_steps_length {n : Nat} (F G : PBFormula n) (hsub : ∀ C ∈ G, C ∈ F) :
    (cpDerivOfSub F G hsub).steps.length = G.length := by
  induction G with
  | nil => rfl
  | cons C rest ih =>
      dsimp only [cpDerivOfSub]
      rw [CPDeriv.combine_steps_length, ih]
      simp [cpDerivOfMem]; omega

/-! ### Appendix A.4 Redundance Compiler (`linDom_add_extKind`, `linDom_add_extBlock`) -/

/-- Split `List.finRange (a + b)` into `castAdd` and `natAdd` halves. -/
theorem finRange_split_loc (a b : Nat) :
    List.finRange (a + b) =
      (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
  apply List.ext_getElem
  · simp [List.length_finRange]
  · intro i h1 h2
    simp only [List.getElem_finRange]
    by_cases h : i < a
    · rw [List.getElem_append_left (by simp [List.length_finRange]; exact h)]
      simp [Fin.castAdd]
    · rw [List.getElem_append_right (by simp [List.length_finRange]; omega)]
      simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
      apply Fin.ext; dsimp [Fin.natAdd]; omega

/-- Single-variable constant substitution `ω_{z ↦ b}` fixing every other variable. -/
def setVarSubst {N : Nat} (z : Fin N) (b : Bool) : PBSubst N :=
  fun v => if v == z then .ofBool b else .ofLit ⟨v, true⟩

/-- If variable `z` has coefficient `0` in `C`, then `setVarSubst z b` fixes `C`. -/
theorem setVarSubst_applyCPLineq_of_zero {N : Nat} (z : Fin N) (b : Bool) {C : CPLineq N}
    (hz : C.coeffs z = 0) : (setVarSubst z b).applyCPLineq C = C := by
  refine cpLineq_ext (fun u => ?_) ?_
  · dsimp only [PBSubst.applyCPLineq]
    by_cases huz : u = z
    · subst huz
      rw [hz]
      refine intSum_zero_of_all_loc fun v _ => ?_
      dsimp only [setVarSubst]
      by_cases hv : v = u
      · subst hv; simp
      · simp [beq_eq_false_iff_ne.mpr hv]
    · refine (intSum_single_of_nodup_loc (List.nodup_finRange N) (List.mem_finRange u)
        (f := fun v => match setVarSubst z b v with
          | .ofLit l => if l.var == u then (if l.sign then C.coeffs v else -C.coeffs v) else 0
          | .ofBool _ => 0)
        (fun v _ hne => by
          dsimp only [setVarSubst]
          by_cases hvz : v = z
          · subst hvz; simp
          · simp [hvz, hne])).trans ?_
      dsimp only [setVarSubst]; simp [huz]
  · dsimp only [PBSubst.applyCPLineq]
    have h0 : intSum (List.finRange N) (fun v =>
        match setVarSubst z b v with
        | .ofLit l => if l.sign then 0 else C.coeffs v
        | .ofBool true => C.coeffs v
        | .ofBool false => 0) = 0 := by
      refine intSum_zero_of_all_loc fun v _ => ?_
      dsimp only [setVarSubst]
      by_cases hvz : v = z
      · subst hvz; cases b <;> simp [hz]
      · simp [hvz]
    exact (congrArg (C.rhs - ·) h0).trans (Int.sub_zero C.rhs)

/-- If `z` has coefficient `0` in every constraint of `F`, then `setVarSubst z b` fixes `F`. -/
theorem setVarSubst_applyPB_of_zero {N : Nat} (z : Fin N) (b : Bool) {F : PBFormula N}
    (hz : ∀ C ∈ F, C.coeffs z = 0) : (setVarSubst z b).applyPB F = F := by
  induction F with
  | nil => rfl
  | cons C rest ih =>
      dsimp only [PBSubst.applyPB] at ih ⊢
      rw [List.map_cons, setVarSubst_applyCPLineq_of_zero z b (hz C List.mem_cons_self),
        ih (fun D hD => hz D (List.mem_cons_of_mem C hD))]

/-- Configuration uses either the trivial preorder or a multilinear `LinearOrderSpec`. -/
def IsLinOrTrivCfg {N : Nat} (cfg : DomConfig N) : Prop :=
  (∃ h : cfg.orderArity = 0, cfg.order = h ▸ trivialPreorder) ∨
  (∃ f : LinearOrderSpec cfg.orderArity, cfg.order = f.toPreorder)

/-- For any `IsLinOrTriv` configuration whose `orderVars` do not mention `z`, the order pullback
`cfg.orderPullback (setVarSubst z b)` is derived from any premise list in `≤ 1` CP step. -/
theorem cpDeriv_orderPullback_setVar {N : Nat} (cfg : DomConfig N) (hlin : IsLinOrTrivCfg cfg)
    (z : Fin N) (hord : ∀ i : Fin cfg.orderArity, cfg.orderVars i ≠ z) (b : Bool)
    (prem : PBFormula N) :
    ∃ d : CPDeriv prem (cfg.orderPullback (setVarSubst z b)), d.steps.length ≤ 1 := by
  rcases hlin with ⟨h0, htriv⟩ | ⟨f, hlinf⟩
  · have hcons : cfg.order.formula = [] := by
      have hsub : ∀ {a : Nat} (heq : a = 0) (o : PBPreorder a),
          o = heq ▸ trivialPreorder → o.formula = [] := by
        intro a heq o ho; subst heq; subst ho; rfl
      exact hsub h0 cfg.order htriv
    have hemp : cfg.orderPullback (setVarSubst z b) = [] := by
      dsimp only [DomConfig.orderPullback, PBPreorder.instantiate]; rw [hcons]; rfl
    exact ⟨cpDerivCastTarget hemp.symm (CPDeriv.empty prem),
      by rw [cpDerivCastTarget_steps_length]; exact Nat.zero_le 1⟩
  · have hzero : cfg.orderPullback (setVarSubst z b) = [.zero N] := by
      dsimp only [DomConfig.orderPullback, PBPreorder.instantiate]
      rw [hlinf]
      dsimp only [LinearOrderSpec.toPreorder, List.map_cons, List.map_nil]
      refine congrArg (· :: []) (cpLineq_ext (fun u => ?_) ?_)
      · dsimp only [instantiateLineq, CPLineq.zero]
        have hfix : ∀ i : Fin cfg.orderArity,
            setVarSubst z b (cfg.orderVars i) = SubstTarget.ofLit ⟨cfg.orderVars i, true⟩ := fun i => by
          dsimp only [setVarSubst]; simp [hord i]
        have hcon : instantiateLineq (fun i => setVarSubst z b (cfg.orderVars i))
            (fun i => SubstTarget.ofLit ⟨cfg.orderVars i, true⟩) f.leLineq =
            instantiateLineq (fun i => SubstTarget.ofLit ⟨cfg.orderVars i, true⟩)
            (fun i => SubstTarget.ofLit ⟨cfg.orderVars i, true⟩) f.leLineq := by
          congr 1; funext i; exact hfix i
        have hself : (instantiateLineq (fun i => SubstTarget.ofLit ⟨cfg.orderVars i, true⟩)
            (fun i => SubstTarget.ofLit ⟨cfg.orderVars i, true⟩) f.leLineq).coeffs u = 0 := by
          dsimp only [instantiateLineq, LinearOrderSpec.leLineq]
          rw [finRange_split_loc cfg.orderArity cfg.orderArity, intSum_append, intSum_map, intSum_map]
          have hcast : intSum (List.finRange cfg.orderArity) (fun i =>
              match (if h : (Fin.castAdd cfg.orderArity i).val < cfg.orderArity then
                SubstTarget.ofLit ⟨cfg.orderVars ⟨(Fin.castAdd cfg.orderArity i).val, h⟩, true⟩
              else SubstTarget.ofLit
                ⟨cfg.orderVars ⟨(Fin.castAdd cfg.orderArity i).val - cfg.orderArity, by omega⟩, true⟩) with
              | .ofLit l => if l.var == u then (if l.sign then
                  (if h : (Fin.castAdd cfg.orderArity i).val < cfg.orderArity then
                    -(f.weights ⟨(Fin.castAdd cfg.orderArity i).val, h⟩ : Int)
                   else (f.weights ⟨(Fin.castAdd cfg.orderArity i).val - cfg.orderArity, by omega⟩ : Int))
                  else -(if h : (Fin.castAdd cfg.orderArity i).val < cfg.orderArity then
                    -(f.weights ⟨(Fin.castAdd cfg.orderArity i).val, h⟩ : Int)
                   else (f.weights ⟨(Fin.castAdd cfg.orderArity i).val - cfg.orderArity, by omega⟩ : Int))) else 0
              | .ofBool _ => 0) =
              intSum (List.finRange cfg.orderArity) (fun i =>
                if cfg.orderVars i == u then -(f.weights i : Int) else 0) :=
            intSum_congr fun i _ => by simp [Fin.val_castAdd, i.isLt]
          have hnat : intSum (List.finRange cfg.orderArity) (fun i =>
              match (if h : (Fin.natAdd cfg.orderArity i).val < cfg.orderArity then
                SubstTarget.ofLit ⟨cfg.orderVars ⟨(Fin.natAdd cfg.orderArity i).val, h⟩, true⟩
              else SubstTarget.ofLit
                ⟨cfg.orderVars ⟨(Fin.natAdd cfg.orderArity i).val - cfg.orderArity, by omega⟩, true⟩) with
              | .ofLit l => if l.var == u then (if l.sign then
                  (if h : (Fin.natAdd cfg.orderArity i).val < cfg.orderArity then
                    -(f.weights ⟨(Fin.natAdd cfg.orderArity i).val, h⟩ : Int)
                   else (f.weights ⟨(Fin.natAdd cfg.orderArity i).val - cfg.orderArity, by omega⟩ : Int))
                  else -(if h : (Fin.natAdd cfg.orderArity i).val < cfg.orderArity then
                    -(f.weights ⟨(Fin.natAdd cfg.orderArity i).val, h⟩ : Int)
                   else (f.weights ⟨(Fin.natAdd cfg.orderArity i).val - cfg.orderArity, by omega⟩ : Int))) else 0
              | .ofBool _ => 0) =
              intSum (List.finRange cfg.orderArity) (fun i =>
                if cfg.orderVars i == u then (f.weights i : Int) else 0) :=
            intSum_congr fun i _ => by simp
          have hsum_eq :
              intSum (List.finRange cfg.orderArity) (fun i =>
                if cfg.orderVars i == u then -(f.weights i : Int) else 0) +
              intSum (List.finRange cfg.orderArity) (fun i =>
                if cfg.orderVars i == u then (f.weights i : Int) else 0) = 0 := by
            rw [← intSum_add]
            exact intSum_zero_of_all_loc fun i _ => by by_cases h : (cfg.orderVars i == u) = true <;> simp [h]
          exact (congrArg₂ (· + ·) hcast hnat).trans hsum_eq
        have heq_c := congrArg (fun X => X.coeffs u) hcon
        exact heq_c.trans hself
      · dsimp only [instantiateLineq, LinearOrderSpec.leLineq, CPLineq.zero]
        have h0 : intSum (List.finRange (cfg.orderArity + cfg.orderArity)) (fun i =>
            match (if h : i.val < cfg.orderArity then setVarSubst z b (cfg.orderVars ⟨i.val, h⟩)
              else SubstTarget.ofLit ⟨cfg.orderVars ⟨i.val - cfg.orderArity, by omega⟩, true⟩) with
            | .ofLit l => if l.sign then 0 else
                (if h : i.val < cfg.orderArity then -(f.weights ⟨i.val, h⟩ : Int)
                 else (f.weights ⟨i.val - cfg.orderArity, by omega⟩ : Int))
            | .ofBool true =>
                (if h : i.val < cfg.orderArity then -(f.weights ⟨i.val, h⟩ : Int)
                 else (f.weights ⟨i.val - cfg.orderArity, by omega⟩ : Int))
            | .ofBool false => 0) = 0 := by
          refine intSum_zero_of_all_loc fun i _ => ?_
          by_cases h : i.val < cfg.orderArity
          · simp only [h, ↓reduceDIte, setVarSubst, beq_eq_false_iff_ne.mpr (hord ⟨i.val, h⟩),
              Bool.false_eq_true, ↓reduceIte]
          · simp [h]
        exact (congrArg (0 - ·) h0).trans rfl
    exact ⟨cpDerivCastTarget hzero.symm (cpDerivOfZero prem), by rw [cpDerivCastTarget_steps_length]; rfl⟩

/-- Single-literal nonnegativity axiom (`x ≥ 0` for positive `l`, `-x ≥ -1` for negative `l`). -/
def litAxNonneg {N : Nat} (l : Lit N) : CPLineq N :=
  if l.sign then ⟨fun w => if w == l.var then 1 else 0, 0⟩
  else ⟨fun w => if w == l.var then -1 else 0, -1⟩

/-- Single-literal upper-bound axiom (`-x ≥ -1` for positive `l`, `x ≥ 0` for negative `l`). -/
def litAxUpper {N : Nat} (l : Lit N) : CPLineq N := litAxNonneg l.neg

/-- 1-step CP derivation of `litAxNonneg l`. -/
def cpDerivLitAxNonneg {N : Nat} (F : PBFormula N) (l : Lit N) : CPDeriv F [litAxNonneg l] :=
  match l with
  | ⟨v, true⟩ => cpDerivOfNonneg F v
  | ⟨v, false⟩ => cpDerivOfUpper F v

/-- 1-step CP derivation of `litAxUpper l`. -/
def cpDerivLitAxUpper {N : Nat} (F : PBFormula N) (l : Lit N) : CPDeriv F [litAxUpper l] :=
  cpDerivLitAxNonneg F l.neg

private theorem applyCPLineq_setVar_clause {N : Nat} (z : Fin N) (b : Bool) (c : Clause N) :
    (setVarSubst z b).applyCPLineq (clauseToCPLineq c) =
      { coeffs := fun u =>
          if u == z then 0 else (clauseToCPLineq c).coeffs u
        rhs := (clauseToCPLineq c).rhs -
          if b then (clauseToCPLineq c).coeffs z else 0 } := by
  refine cpLineq_ext (fun u => ?_) ?_
  · dsimp only [PBSubst.applyCPLineq]
    by_cases huz : u = z
    · subst huz; simp only [beq_self_eq_true, ↓reduceIte]
      refine intSum_zero_of_all_loc fun v _ => ?_
      dsimp only [setVarSubst]
      by_cases hv : v = u
      · subst hv; simp
      · simp [beq_eq_false_iff_ne.mpr hv]
    · have hne : (u == z) = false := beq_eq_false_iff_ne.mpr huz
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      refine (intSum_single_of_nodup_loc (List.nodup_finRange N) (List.mem_finRange u)
        (f := fun v => match setVarSubst z b v with
          | .ofLit l => if l.var == u then (if l.sign then (clauseToCPLineq c).coeffs v
              else -(clauseToCPLineq c).coeffs v) else 0
          | .ofBool _ => 0)
        (fun v _ hnev => by
          dsimp only [setVarSubst]
          by_cases hvz : v = z
          · subst hvz; simp
          · simp [hvz, hnev])).trans ?_
      dsimp only [setVarSubst]; simp [hne]
  · dsimp only [PBSubst.applyCPLineq]
    congr 1
    refine (intSum_single_of_nodup_loc (List.nodup_finRange N) (List.mem_finRange z)
      (f := fun v => match setVarSubst z b v with
        | .ofLit l => if l.sign then 0 else (clauseToCPLineq c).coeffs v
        | .ofBool true => (clauseToCPLineq c).coeffs v
        | .ofBool false => 0)
      (fun v _ hne => by dsimp only [setVarSubst]; simp [hne])).trans ?_
    dsimp only [setVarSubst]; cases b <;> simp

/-- **`KT '24 Appendix A.4` (Single Extension Gate via `≤ 3` Redundance Steps):**
given an `IsLinOrTriv` configuration `cfg` and a fresh variable `z : Fin N` not occurring in
`cfg.core`, `cfg.derived`, `cfg.orderVars`, or the inputs of `kd : ERExtKind N`, compiles `kd` on
`z` into `≤ 3` `DomStep.redundance` steps preserving `IsWeakLinear` (hence `IsLinear`), leaving
`core` and the preorder unchanged and adding every clause of `kd.clauses z` to `derived`. -/
theorem linDom_add_extKind {N : Nat} (cfg : DomConfig N) (hlin : IsLinOrTrivCfg cfg)
    (z : Fin N) (kd : ERExtKind N)
    (hcore : ∀ C ∈ cfg.core, C.coeffs z = 0)
    (hder : ∀ C ∈ cfg.derived, C.coeffs z = 0)
    (hord : ∀ i : Fin cfg.orderArity, cfg.orderVars i ≠ z)
    (hin : match kd with
      | .andGate l₁ l₂ => l₁.var ≠ z ∧ l₂.var ≠ z
      | .copyLit l => l.var ≠ z
      | .constBit _ => True) :
    ∃ (Dnew : PBFormula N) (ch : DomChain cfg { cfg with derived := Dnew ++ cfg.derived }),
      ch.IsWeakLinear ∧
      (∀ c ∈ kd.clauses z, clauseToCPLineq c ∈ Dnew) ∧
      (∀ C ∈ Dnew, ∀ w : Fin N, w ≠ z →
        (match kd with
          | .andGate l₁ l₂ => w ≠ l₁.var ∧ w ≠ l₂.var
          | .copyLit l => w ≠ l.var
          | .constBit _ => True) → C.coeffs w = 0) ∧
      Dnew.length ≤ 3 ∧
      ch.size ≤ 3 * (cfg.core.length + cfg.derived.length) + 60 := by
  have hCD : ∀ C ∈ cfg.core ++ cfg.derived, C.coeffs z = 0 := fun C hC =>
    (List.mem_append.mp hC).elim (hcore C) (hder C)
  have hunit_z : ∀ (l : Lit N), l.var ≠ z →
      (setVarSubst z false).applyCPLineq (clauseToCPLineq [⟨z, false⟩, l]) = litAxNonneg l := by
    rintro ⟨lv, ls⟩ hne
    dsimp only at hne
    rw [applyCPLineq_setVar_clause]
    refine cpLineq_ext (fun u => ?_) ?_
    · dsimp only [clauseToCPLineq, litAxNonneg]
      rw [intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
      by_cases huz : u = z
      · subst u; cases ls <;> simp [hne.symm]
      · simp only [beq_eq_false_iff_ne.mpr huz, Bool.false_eq_true, ↓reduceIte]
        have hzu : (z == u) = false := beq_eq_false_iff_ne.mpr (Ne.symm huz)
        by_cases hul : u = lv
        · subst u; cases ls <;> simp [hzu]
        · cases ls <;> simp [hzu, hul, Ne.symm hul]
    · dsimp only [clauseToCPLineq, litAxNonneg]
      rw [intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
      cases ls <;> simp
  cases kd with
  | constBit b =>
      let C0 := clauseToCPLineq [⟨z, b⟩]
      let ω := setVarSubst z b
      let prem := cfg.core ++ cfg.derived ++ [cpNeg C0]
      obtain ⟨dOrd, hOrdLen⟩ := cpDeriv_orderPullback_setVar cfg hlin z hord b prem
      have hC0_sub : ω.applyCPLineq C0 = .zero N := by
        dsimp only [ω, C0]; rw [applyCPLineq_setVar_clause]
        refine cpLineq_ext (fun u => ?_) ?_
        · dsimp only [clauseToCPLineq, CPLineq.zero]
          rw [intSum_cons, intSum_nil, Int.add_zero]
          by_cases huz : u = z
          · subst huz; simp
          · simp [beq_eq_false_iff_ne.mpr huz, beq_eq_false_iff_ne.mpr (Ne.symm huz)]
        · dsimp only [clauseToCPLineq, CPLineq.zero]
          rw [intSum_cons, intSum_nil, Int.add_zero]
          cases b <;> simp
      have htarg_eq : ω.applyPB (cfg.core ++ cfg.derived ++ [C0]) ++ cfg.orderPullback ω =
          (cfg.core ++ cfg.derived) ++ [.zero N] ++ cfg.orderPullback ω := by
        dsimp only [PBSubst.applyPB]; rw [List.map_append]
        change ω.applyPB (cfg.core ++ cfg.derived) ++ [ω.applyCPLineq C0] ++ cfg.orderPullback ω = _
        rw [setVarSubst_applyPB_of_zero z b hCD, hC0_sub]
      let dMain : CPDeriv prem (ω.applyPB (cfg.core ++ cfg.derived ++ [C0]) ++ cfg.orderPullback ω) :=
        cpDerivCastTarget htarg_eq.symm
          (((cpDerivOfSub prem (cfg.core ++ cfg.derived) (fun C hC => List.mem_append.mpr (Or.inl hC))).combine
            (cpDerivOfZero prem)).combine dOrd)
      let st : DomStep cfg { cfg with derived := C0 :: cfg.derived } :=
        DomStep.redundance cfg C0 ω dMain
      refine ⟨[C0], .cons st (.nil _), ⟨trivial, trivial⟩, ?_, ?_, by simp, ?_⟩
      · intro c hc; simp [ERExtKind.clauses] at hc; subst hc; exact List.mem_singleton.mpr rfl
      · intro C hC w hw _
        simp only [List.mem_singleton] at hC; subst hC
        dsimp only [C0, clauseToCPLineq]; rw [intSum_cons, intSum_nil, Int.add_zero]
        simp [beq_eq_false_iff_ne.mpr hw.symm]
      · dsimp only [st]; dsimp only [DomChain.size, DomStep.size, CPDeriv.size, dMain]
        rw [cpDerivCastTarget_steps_length, CPDeriv.combine_steps_length,
          CPDeriv.combine_steps_length, cpDerivOfSub_steps_length]
        simp only [List.length_append, cpDerivOfZero, List.length_singleton]; omega
  | copyLit l =>
      let C1 := clauseToCPLineq [⟨z, false⟩, l]
      let C0 := clauseToCPLineq [l.neg, ⟨z, true⟩]
      let cfg1 : DomConfig N := { cfg with derived := C1 :: cfg.derived }
      -- Step 1: add C1 with ω₀ = {z ↦ 0}
      let ω0 := setVarSubst z false
      let prem1 := cfg.core ++ cfg.derived ++ [cpNeg C1]
      obtain ⟨dOrd1, hOrd1⟩ := cpDeriv_orderPullback_setVar cfg hlin z hord false prem1
      have ht1 : ω0.applyPB (cfg.core ++ cfg.derived ++ [C1]) ++ cfg.orderPullback ω0 =
          (cfg.core ++ cfg.derived) ++ [litAxNonneg l] ++ cfg.orderPullback ω0 := by
        dsimp only [PBSubst.applyPB]; rw [List.map_append]
        change ω0.applyPB (cfg.core ++ cfg.derived) ++ [ω0.applyCPLineq C1] ++ cfg.orderPullback ω0 = _
        rw [setVarSubst_applyPB_of_zero z false hCD, hunit_z l hin]
      let d1 : CPDeriv prem1 (ω0.applyPB (cfg.core ++ cfg.derived ++ [C1]) ++ cfg.orderPullback ω0) :=
        cpDerivCastTarget ht1.symm
          (((cpDerivOfSub prem1 (cfg.core ++ cfg.derived) (fun C hC => List.mem_append.mpr (Or.inl hC))).combine
            (cpDerivLitAxNonneg prem1 l)).combine dOrd1)
      let st1 : DomStep cfg cfg1 := DomStep.redundance cfg C1 ω0 d1
      -- Step 2: add C0 with ω₁ = {z ↦ 1}
      let ω1 := setVarSubst z true
      let prem2 := cfg1.core ++ cfg1.derived ++ [cpNeg C0]
      obtain ⟨dOrd2, hOrd2⟩ := cpDeriv_orderPullback_setVar cfg1 hlin z hord true prem2
      have hC1_ω1 : ω1.applyCPLineq C1 = (cpNeg C0).add (⟨fun w => if w == z then 1 else 0, 0⟩) := by
        rcases l with ⟨lv, ls⟩; dsimp only [ω1, C1, C0] at hin ⊢; rw [applyCPLineq_setVar_clause]
        refine cpLineq_ext (fun u => ?_) ?_
        · dsimp only [CPLineq.add, cpNeg, clauseToCPLineq, Lit.neg]
          rw [intSum_cons, intSum_cons, intSum_nil, Int.add_zero,
            intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
          by_cases huz : u = z
          · subst u; cases ls <;> simp [beq_eq_false_iff_ne.mpr hin]
          · simp only [beq_eq_false_iff_ne.mpr huz, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
            have hzu : (z == u) = false := beq_eq_false_iff_ne.mpr (Ne.symm huz)
            by_cases hul : u = lv
            · subst u; cases ls <;> simp [hzu]
            · have hlu : (lv == u) = false := beq_eq_false_iff_ne.mpr (Ne.symm hul)
              cases ls <;> simp [hzu, hlu]
        · dsimp only [CPLineq.add, cpNeg, clauseToCPLineq, Lit.neg]
          rw [intSum_cons, intSum_cons, intSum_nil, Int.add_zero,
            intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
          have hlz : (lv == z) = false := beq_eq_false_iff_ne.mpr hin
          cases ls <;> simp [hlz]
      have hC0_ω1 : ω1.applyCPLineq C0 = litAxUpper l := by
        rcases l with ⟨lv, ls⟩; dsimp only [ω1, C0] at hin ⊢; rw [applyCPLineq_setVar_clause]
        refine cpLineq_ext (fun u => ?_) ?_
        · dsimp only [clauseToCPLineq, litAxUpper, litAxNonneg, Lit.neg]
          rw [intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
          by_cases huz : u = z
          · subst u; cases ls <;> simp [hin.symm]
          · simp only [beq_eq_false_iff_ne.mpr huz, Bool.false_eq_true, ↓reduceIte]
            have hzu : (z == u) = false := beq_eq_false_iff_ne.mpr (Ne.symm huz)
            by_cases hul : u = lv
            · subst u; cases ls <;> simp [hzu]
            · cases ls <;> simp [hzu, hul, Ne.symm hul]
        · dsimp only [clauseToCPLineq, litAxUpper, litAxNonneg, Lit.neg]
          rw [intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
          cases ls <;> simp [hin]
      have hscale1 : ∀ X : CPLineq N, X.scale 1 = X := fun X =>
        cpLineq_ext (fun v => by simp [CPLineq.scale]) (by simp [CPLineq.scale])
      let dC1_ω1 : CPDeriv prem2 [ω1.applyCPLineq C1] :=
        cpDerivCastTarget (by rw [hC1_ω1, hscale1])
          (cpDerivAddScaled (cpDerivOfMem prem2 (cpNeg C0) (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))))
            (cpDerivOfNonneg prem2 z) 1)
      let dC0_ω1 : CPDeriv prem2 [ω1.applyCPLineq C0] :=
        cpDerivCastTarget (by rw [hC0_ω1]) (cpDerivLitAxUpper prem2 l)
      have ht2 : ω1.applyPB (cfg1.core ++ cfg1.derived ++ [C0]) ++ cfg1.orderPullback ω1 =
          cfg.core ++ ([ω1.applyCPLineq C1] ++ cfg.derived) ++ [ω1.applyCPLineq C0] ++ cfg1.orderPullback ω1 := by
        dsimp only [PBSubst.applyPB, cfg1]
        rw [List.map_append, List.map_append, List.map_cons, List.map_cons, List.map_nil]
        change ω1.applyPB cfg.core ++ (ω1.applyCPLineq C1 :: ω1.applyPB cfg.derived) ++ [ω1.applyCPLineq C0] ++ _ = _
        rw [setVarSubst_applyPB_of_zero z true hcore, setVarSubst_applyPB_of_zero z true hder]
        rfl
      let d2 : CPDeriv prem2 (ω1.applyPB (cfg1.core ++ cfg1.derived ++ [C0]) ++ cfg1.orderPullback ω1) :=
        cpDerivCastTarget ht2.symm
          ((((cpDerivOfSub prem2 cfg.core (fun C hC =>
              List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hC))))).combine
            (dC1_ω1.combine (cpDerivOfSub prem2 cfg.derived (fun C hC =>
              List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem C1 hC)))))))).combine
            dC0_ω1).combine dOrd2)
      let st2 : DomStep cfg1 { cfg with derived := C0 :: C1 :: cfg.derived } :=
        DomStep.redundance cfg1 C0 ω1 d2
      refine ⟨[C0, C1], .cons st1 (.cons st2 (.nil _)), ⟨trivial, trivial, trivial⟩, ?_, ?_, by simp, ?_⟩
      · intro c hc; simp [ERExtKind.clauses] at hc
        rcases hc with rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self
      · intro C hC w hw hwl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with rfl | rfl
        · dsimp only [C0, clauseToCPLineq, Lit.neg]
          rw [intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
          simp [beq_eq_false_iff_ne.mpr hwl.symm, beq_eq_false_iff_ne.mpr hw.symm]
        · dsimp only [C1, clauseToCPLineq]
          rw [intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
          simp [beq_eq_false_iff_ne.mpr hwl.symm, beq_eq_false_iff_ne.mpr hw.symm]
      · have hd1 : d1.steps.length ≤ cfg.core.length + cfg.derived.length + 2 := by
          dsimp only [d1]
          rw [cpDerivCastTarget_steps_length, CPDeriv.combine_steps_length,
            CPDeriv.combine_steps_length, cpDerivOfSub_steps_length, List.length_append]
          have hln : (cpDerivLitAxNonneg prem1 l).steps.length = 1 := by cases l with | mk _ s => cases s <;> rfl
          omega
        have hd2 : d2.steps.length ≤ cfg.core.length + cfg.derived.length + 8 := by
          dsimp only [d2, dC1_ω1, dC0_ω1]
          have hlu : (cpDerivLitAxUpper prem2 l).steps.length = 1 := by cases l with | mk _ s => cases s <;> rfl
          simp only [cpDerivCastTarget_steps_length, CPDeriv.combine_steps_length,
            cpDerivOfSub_steps_length, cpDerivAddScaled_steps_length,
            cpDerivOfMem, cpDerivOfNonneg, List.length_singleton, hlu]
          omega
        have hst1 : st1.size = d1.steps.length + 2 := rfl
        have hst2 : st2.size = d2.steps.length + 2 := rfl
        dsimp only [DomChain.size]
        omega
  | andGate l₁ l₂ =>
      let C1 := clauseToCPLineq [⟨z, false⟩, l₁]
      let C2 := clauseToCPLineq [⟨z, false⟩, l₂]
      let C0 := clauseToCPLineq [l₁.neg, l₂.neg, ⟨z, true⟩]
      let cfg1 : DomConfig N := { cfg with derived := C1 :: cfg.derived }
      let cfg2 : DomConfig N := { cfg with derived := C2 :: C1 :: cfg.derived }
      -- Step 1: add C1 with ω₀ = {z ↦ 0}
      let ω0 := setVarSubst z false
      let prem1 := cfg.core ++ cfg.derived ++ [cpNeg C1]
      obtain ⟨dOrd1, hOrd1⟩ := cpDeriv_orderPullback_setVar cfg hlin z hord false prem1
      have ht1 : ω0.applyPB (cfg.core ++ cfg.derived ++ [C1]) ++ cfg.orderPullback ω0 =
          (cfg.core ++ cfg.derived) ++ [litAxNonneg l₁] ++ cfg.orderPullback ω0 := by
        dsimp only [PBSubst.applyPB]; rw [List.map_append]
        change ω0.applyPB (cfg.core ++ cfg.derived) ++ [ω0.applyCPLineq C1] ++ cfg.orderPullback ω0 = _
        rw [setVarSubst_applyPB_of_zero z false hCD, hunit_z l₁ hin.1]
      let d1 : CPDeriv prem1 (ω0.applyPB (cfg.core ++ cfg.derived ++ [C1]) ++ cfg.orderPullback ω0) :=
        cpDerivCastTarget ht1.symm
          (((cpDerivOfSub prem1 (cfg.core ++ cfg.derived) (fun C hC => List.mem_append.mpr (Or.inl hC))).combine
            (cpDerivLitAxNonneg prem1 l₁)).combine dOrd1)
      let st1 : DomStep cfg cfg1 := DomStep.redundance cfg C1 ω0 d1
      -- Step 2: add C2 with ω₀ = {z ↦ 0}
      let prem2 := cfg1.core ++ cfg1.derived ++ [cpNeg C2]
      obtain ⟨dOrd2, hOrd2⟩ := cpDeriv_orderPullback_setVar cfg1 hlin z hord false prem2
      have ht2 : ω0.applyPB (cfg1.core ++ cfg1.derived ++ [C2]) ++ cfg1.orderPullback ω0 =
          cfg.core ++ ([litAxNonneg l₁] ++ cfg.derived) ++ [litAxNonneg l₂] ++ cfg1.orderPullback ω0 := by
        dsimp only [PBSubst.applyPB, cfg1]
        rw [List.map_append, List.map_append, List.map_cons, List.map_cons, List.map_nil]
        change ω0.applyPB cfg.core ++ (ω0.applyCPLineq C1 :: ω0.applyPB cfg.derived) ++ [ω0.applyCPLineq C2] ++ _ = _
        rw [setVarSubst_applyPB_of_zero z false hcore, setVarSubst_applyPB_of_zero z false hder,
          hunit_z l₁ hin.1, hunit_z l₂ hin.2]; rfl
      let d2 : CPDeriv prem2 (ω0.applyPB (cfg1.core ++ cfg1.derived ++ [C2]) ++ cfg1.orderPullback ω0) :=
        cpDerivCastTarget ht2.symm
          ((((cpDerivOfSub prem2 cfg.core (fun C hC =>
              List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hC))))).combine
            ((cpDerivLitAxNonneg prem2 l₁).combine (cpDerivOfSub prem2 cfg.derived (fun C hC =>
              List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem C1 hC)))))))).combine
            (cpDerivLitAxNonneg prem2 l₂)).combine dOrd2)
      let st2 : DomStep cfg1 cfg2 := DomStep.redundance cfg1 C2 ω0 d2
      -- Step 3: add C0 with ω₁ = {z ↦ 1}
      let ω1 := setVarSubst z true
      let prem3 := cfg2.core ++ cfg2.derived ++ [cpNeg C0]
      obtain ⟨dOrd3, hOrd3⟩ := cpDeriv_orderPullback_setVar cfg2 hlin z hord true prem3
      have hscale1 : ∀ X : CPLineq N, X.scale 1 = X := fun X =>
        cpLineq_ext (fun v => by simp [CPLineq.scale]) (by simp [CPLineq.scale])
      have hAnd_side : ∀ (la lb : Lit N), la.var ≠ z → lb.var ≠ z →
          ω1.applyCPLineq (clauseToCPLineq [⟨z, false⟩, la]) =
            ((cpNeg (clauseToCPLineq [la.neg, lb.neg, ⟨z, true⟩])).add
              ⟨fun w => if w == z then 1 else 0, 0⟩).add (litAxUpper lb) := by
        rintro ⟨va, sa⟩ ⟨vb, sb⟩ hva hvb
        dsimp only [ω1] at hva hvb ⊢; rw [applyCPLineq_setVar_clause]
        refine cpLineq_ext (fun u => ?_) ?_
        · dsimp only [CPLineq.add, cpNeg, clauseToCPLineq, litAxUpper, litAxNonneg, Lit.neg]
          rw [intSum_cons, intSum_cons, intSum_nil, Int.add_zero,
            intSum_cons, intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
          by_cases huz : u = z
          · subst u; cases sa <;> cases sb <;> simp [hva, hvb, hvb.symm]
          · have huz' : (u == z) = false := beq_eq_false_iff_ne.mpr huz
            have hzu : (z == u) = false := beq_eq_false_iff_ne.mpr (Ne.symm huz)
            simp only [huz', hzu, Bool.false_eq_true, ↓reduceIte, Int.add_zero, Int.zero_add]
            by_cases h1 : u = va <;> by_cases h2 : u = vb
            · subst u; rw [h2]; cases sa <;> cases sb <;> simp
            · subst u; cases sa <;> cases sb <;> simp [h2, Ne.symm h2]
            · subst u; cases sa <;> cases sb <;> simp [Ne.symm h1]
            · cases sa <;> cases sb <;> simp [Ne.symm h1, h2, Ne.symm h2]
        · dsimp only [CPLineq.add, cpNeg, clauseToCPLineq, litAxUpper, litAxNonneg, Lit.neg]
          rw [intSum_cons, intSum_cons, intSum_nil, Int.add_zero,
            intSum_cons, intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
          cases sa <;> cases sb <;> simp [hva]
      have hC0_comm : clauseToCPLineq [l₂.neg, l₁.neg, ⟨z, true⟩] = C0 :=
        cpLineq_ext (fun u => by
          dsimp only [C0, clauseToCPLineq]
          rw [intSum_cons, intSum_cons, intSum_cons, intSum_nil,
            intSum_cons, intSum_cons, intSum_cons, intSum_nil]; omega)
          (by dsimp only [C0, clauseToCPLineq]
              rw [intSum_cons, intSum_cons, intSum_cons, intSum_nil,
                intSum_cons, intSum_cons, intSum_cons, intSum_nil]; omega)
      have hC1_ω1 : ω1.applyCPLineq C1 =
          ((cpNeg C0).add ⟨fun w => if w == z then 1 else 0, 0⟩).add (litAxUpper l₂) :=
        hAnd_side l₁ l₂ hin.1 hin.2
      have hC2_ω1 : ω1.applyCPLineq C2 =
          ((cpNeg C0).add ⟨fun w => if w == z then 1 else 0, 0⟩).add (litAxUpper l₁) := by
        rw [← hC0_comm]; exact hAnd_side l₂ l₁ hin.2 hin.1
      have hC0_ω1 : ω1.applyCPLineq C0 = (litAxUpper l₁).add (litAxUpper l₂) := by
        rcases l₁ with ⟨v1, s1⟩; rcases l₂ with ⟨v2, s2⟩
        dsimp only [ω1, C0] at hin ⊢; rw [applyCPLineq_setVar_clause]
        refine cpLineq_ext (fun u => ?_) ?_
        · dsimp only [CPLineq.add, clauseToCPLineq, litAxUpper, litAxNonneg, Lit.neg]
          rw [intSum_cons, intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
          by_cases huz : u = z
          · subst u; cases s1 <;> cases s2 <;> simp [hin.1.symm, hin.2.symm]
          · have huz' : (u == z) = false := beq_eq_false_iff_ne.mpr huz
            have hzu : (z == u) = false := beq_eq_false_iff_ne.mpr (Ne.symm huz)
            simp only [huz', hzu, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
            by_cases h1 : u = v1 <;> by_cases h2 : u = v2
            · subst u; rw [h2]; cases s1 <;> cases s2 <;> simp
            · subst u; cases s1 <;> cases s2 <;> simp [h2, Ne.symm h2]
            · subst u; cases s1 <;> cases s2 <;> simp [h1, Ne.symm h1]
            · cases s1 <;> cases s2 <;> simp [h1, Ne.symm h1, h2, Ne.symm h2]
        · dsimp only [CPLineq.add, clauseToCPLineq, litAxUpper, litAxNonneg, Lit.neg]
          rw [intSum_cons, intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
          cases s1 <;> cases s2 <;> simp [hin.1, hin.2]
      let dNegZ := cpDerivAddScaled
        (cpDerivOfMem prem3 (cpNeg C0) (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))))
        (cpDerivOfNonneg prem3 z) 1
      let dC1_ω1 : CPDeriv prem3 [ω1.applyCPLineq C1] :=
        cpDerivCastTarget (by rw [hC1_ω1, hscale1, hscale1])
          (cpDerivAddScaled dNegZ (cpDerivLitAxUpper prem3 l₂) 1)
      let dC2_ω1 : CPDeriv prem3 [ω1.applyCPLineq C2] :=
        cpDerivCastTarget (by rw [hC2_ω1, hscale1, hscale1])
          (cpDerivAddScaled dNegZ (cpDerivLitAxUpper prem3 l₁) 1)
      let dC0_ω1 : CPDeriv prem3 [ω1.applyCPLineq C0] :=
        cpDerivCastTarget (by rw [hC0_ω1, hscale1])
          (cpDerivAddScaled (cpDerivLitAxUpper prem3 l₁) (cpDerivLitAxUpper prem3 l₂) 1)
      have ht3 : ω1.applyPB (cfg2.core ++ cfg2.derived ++ [C0]) ++ cfg2.orderPullback ω1 =
          cfg.core ++ ([ω1.applyCPLineq C2] ++ ([ω1.applyCPLineq C1] ++ cfg.derived)) ++
            [ω1.applyCPLineq C0] ++ cfg2.orderPullback ω1 := by
        dsimp only [PBSubst.applyPB, cfg2]
        rw [List.map_append, List.map_append, List.map_cons, List.map_cons, List.map_cons, List.map_nil]
        change ω1.applyPB cfg.core ++ (ω1.applyCPLineq C2 :: ω1.applyCPLineq C1 :: ω1.applyPB cfg.derived) ++
          [ω1.applyCPLineq C0] ++ _ = _
        rw [setVarSubst_applyPB_of_zero z true hcore, setVarSubst_applyPB_of_zero z true hder]; rfl
      let d3 : CPDeriv prem3 (ω1.applyPB (cfg2.core ++ cfg2.derived ++ [C0]) ++ cfg2.orderPullback ω1) :=
        cpDerivCastTarget ht3.symm
          ((((cpDerivOfSub prem3 cfg.core (fun C hC =>
              List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hC))))).combine
            (dC2_ω1.combine (dC1_ω1.combine (cpDerivOfSub prem3 cfg.derived (fun C hC =>
              List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
                (List.mem_cons_of_mem C2 (List.mem_cons_of_mem C1 hC)))))))))).combine
            dC0_ω1).combine dOrd3)
      let st3 : DomStep cfg2 { cfg with derived := C0 :: C2 :: C1 :: cfg.derived } :=
        DomStep.redundance cfg2 C0 ω1 d3
      refine ⟨[C0, C2, C1], .cons st1 (.cons st2 (.cons st3 (.nil _))), ⟨trivial, trivial, trivial, trivial⟩,
        ?_, ?_, by simp, ?_⟩
      · intro c hc; simp [ERExtKind.clauses] at hc
        rcases hc with rfl | rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact List.mem_cons_of_mem _ List.mem_cons_self
      · intro C hC w hw hwl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with rfl | rfl | rfl
        · dsimp only [C0, clauseToCPLineq, Lit.neg]
          rw [intSum_cons, intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
          simp [beq_eq_false_iff_ne.mpr hwl.1.symm, beq_eq_false_iff_ne.mpr hwl.2.symm,
            beq_eq_false_iff_ne.mpr hw.symm]
        · dsimp only [C2, clauseToCPLineq]
          rw [intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
          simp [beq_eq_false_iff_ne.mpr hwl.2.symm, beq_eq_false_iff_ne.mpr hw.symm]
        · dsimp only [C1, clauseToCPLineq]
          rw [intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
          simp [beq_eq_false_iff_ne.mpr hwl.1.symm, beq_eq_false_iff_ne.mpr hw.symm]
      · have hd1 : d1.steps.length ≤ cfg.core.length + cfg.derived.length + 2 := by
          dsimp only [d1]
          rw [cpDerivCastTarget_steps_length, CPDeriv.combine_steps_length,
            CPDeriv.combine_steps_length, cpDerivOfSub_steps_length, List.length_append]
          have h1 : (cpDerivLitAxNonneg prem1 l₁).steps.length = 1 := by cases l₁ with | mk _ s => cases s <;> rfl
          omega
        have hd2 : d2.steps.length ≤ cfg.core.length + cfg.derived.length + 3 := by
          dsimp only [d2]
          repeat rw [cpDerivCastTarget_steps_length]
          repeat rw [CPDeriv.combine_steps_length]
          repeat rw [cpDerivOfSub_steps_length]
          have h2 : (cpDerivLitAxNonneg prem2 l₁).steps.length = 1 := by cases l₁ with | mk _ s => cases s <;> rfl
          have h3 : (cpDerivLitAxNonneg prem2 l₂).steps.length = 1 := by cases l₂ with | mk _ s => cases s <;> rfl
          omega
        have hd3 : d3.steps.length ≤ cfg.core.length + cfg.derived.length + 20 := by
          dsimp only [d3, dC1_ω1, dC2_ω1, dC0_ω1, dNegZ]
          have h4 : (cpDerivLitAxUpper prem3 l₁).steps.length = 1 := by cases l₁ with | mk _ s => cases s <;> rfl
          have h5 : (cpDerivLitAxUpper prem3 l₂).steps.length = 1 := by cases l₂ with | mk _ s => cases s <;> rfl
          simp only [cpDerivCastTarget_steps_length, CPDeriv.combine_steps_length,
            cpDerivOfSub_steps_length, cpDerivAddScaled_steps_length,
            cpDerivOfMem, cpDerivOfNonneg, List.length_singleton, h4, h5]
          omega
        have hst1 : st1.size = d1.steps.length + 2 := rfl
        have hst2 : st2.size = d2.steps.length + 2 := rfl
        have hst3 : st3.size = d3.steps.length + 2 := rfl
        dsimp only [DomChain.size]
        omega

/-- Map `Fin (n + k) → Fin N` placing existing variables via `φ : Fin n → Fin N` (all `< used`)
and fresh extension variables at `used .. used + k - 1`. -/
def extBlockMap {n k N : Nat} (used : Nat) (φ : Fin n → Fin N) (hN : used + k ≤ N) :
    Fin (n + k) → Fin N := fun v =>
  if hv : v.val < n then φ ⟨v.val, hv⟩ else ⟨used + (v.val - n), by omega⟩

/-- **Appendix A.4 Block Compiler (`linDom_add_extBlock`):**
compiles an entire `ExtAxiomBlock n k` embedded into `N ≥ used + k` variables via `extBlockMap`
into `≤ 3 * k` `DomStep.redundance` steps preserving `IsWeakLinear` (hence `IsLinear`), leaving
`cfg.core` and the preorder unchanged and adding every mapped clause of `B.clauses` to `derived`. -/
theorem linDom_add_extBlock {n k used N : Nat} (φ : Fin n → Fin N)
    (hφ : ∀ i : Fin n, (φ i).val < used) (hN : used + k ≤ N)
    (cfg : DomConfig N) (hlin : IsLinOrTrivCfg cfg)
    (B : ExtAxiomBlock n k)
    (hcore : ∀ C ∈ cfg.core, ∀ v : Fin N, used ≤ v.val → C.coeffs v = 0)
    (hder : ∀ C ∈ cfg.derived, ∀ v : Fin N, used ≤ v.val → C.coeffs v = 0)
    (hord : ∀ i : Fin cfg.orderArity, (cfg.orderVars i).val < used) :
    ∃ (Dnew : PBFormula N) (ch : DomChain cfg { cfg with derived := Dnew ++ cfg.derived }),
      ch.IsWeakLinear ∧
      (∀ c ∈ mapCNF (extBlockMap used φ hN) B.clauses, clauseToCPLineq c ∈ Dnew) ∧
      (∀ C ∈ Dnew, ∀ v : Fin N, used + k ≤ v.val → C.coeffs v = 0) ∧
      Dnew.length ≤ 3 * k ∧
      ch.size ≤ 3 * k * (cfg.core.length + cfg.derived.length + 3 * k + 20) + 1 := by
  let emb : Fin (n + k) → Fin N := extBlockMap used φ hN
  have hemb_lt : ∀ (idx : Nat) (v : Fin (n + k)), v.val < n + idx → (emb v).val < used + idx := by
    intro idx v hv
    dsimp only [emb, extBlockMap]
    split_ifs with hvn
    · have := hφ ⟨v.val, hvn⟩; omega
    · dsimp only; omega
  have hgo : ∀ (idx : Nat) (ds : List (ERExtKind (n + k))) (hidx : idx + ds.length ≤ k)
      (hval : extKindsValid n k idx ds = true)
      (curD : PBFormula N)
      (hcurD : ∀ C ∈ curD, ∀ v : Fin N, used + idx ≤ v.val → C.coeffs v = 0),
      ∃ (Dadd : PBFormula N)
        (ch : DomChain { cfg with derived := curD } { cfg with derived := Dadd ++ curD }),
        ch.IsWeakLinear ∧
        (∀ c ∈ mapCNF emb (extKindsClauses n k idx ds), clauseToCPLineq c ∈ Dadd) ∧
        (∀ C ∈ Dadd, ∀ v : Fin N, used + idx + ds.length ≤ v.val → C.coeffs v = 0) ∧
        Dadd.length ≤ 3 * ds.length ∧
        ch.size ≤ 3 * ds.length * (cfg.core.length + curD.length + 3 * ds.length + 20) + 1 := by
    intro idx ds; induction ds generalizing idx with
    | nil =>
        intro _ _ curD _
        exact ⟨[], .nil _, trivial,
          (fun _ h => by simp [extKindsClauses, mapCNF] at h),
          (fun _ h => by cases h),
          by simp, by simp [DomChain.size]⟩
    | cons d rest ih =>
        intro hidx hval curD hcurD
        simp only [extKindsValid, Bool.and_eq_true] at hval
        let z : Fin N := ⟨used + idx, by rw [List.length_cons] at hidx; omega⟩
        let kdN : ERExtKind N := d.mapVars emb
        have hin : match kdN with
            | .andGate l₁ l₂ => l₁.var ≠ z ∧ l₂.var ≠ z
            | .copyLit l => l.var ≠ z
            | .constBit _ => True := by
          cases d with
          | andGate l₁ l₂ =>
              simp only [ERExtKind.varsBelow, Bool.and_eq_true, decide_eq_true_eq] at hval
              have h1 := hemb_lt idx l₁.var hval.1.1
              have h2 := hemb_lt idx l₂.var hval.1.2
              exact ⟨fun e => by have := congrArg Fin.val e; dsimp [z] at this; omega,
                     fun e => by have := congrArg Fin.val e; dsimp [z] at this; omega⟩
          | copyLit l =>
              have h1 := hemb_lt idx l.var (of_decide_eq_true hval.1)
              exact fun e => by have := congrArg Fin.val e; dsimp [z] at this; omega
          | constBit _ => trivial
        obtain ⟨D1, ch1, hwl1, hcl1, hzero1, hD1_len, hsz1⟩ := linDom_add_extKind
          { cfg with derived := curD } hlin z kdN
          (fun C hC => hcore C hC z (by dsimp [z]; omega))
          (fun C hC => hcurD C hC z (by dsimp [z]; omega))
          (fun i e => by have := hord i; have := congrArg Fin.val e; dsimp [z] at this; omega)
          hin
        have hcurD1 : ∀ C ∈ D1 ++ curD, ∀ v : Fin N, used + (idx + 1) ≤ v.val → C.coeffs v = 0 := by
          intro C hC v hv
          rcases List.mem_append.mp hC with h1 | h2
          · refine hzero1 C h1 v (fun e => by have := congrArg Fin.val e; dsimp [z] at this; omega) ?_
            cases d with
            | andGate l₁ l₂ =>
                simp only [ERExtKind.varsBelow, Bool.and_eq_true, decide_eq_true_eq] at hval
                have hl1 := hemb_lt idx l₁.var hval.1.1
                have hl2 := hemb_lt idx l₂.var hval.1.2
                exact ⟨fun e => by have := congrArg Fin.val e; dsimp [kdN, ERExtKind.mapVars] at this; omega,
                       fun e => by have := congrArg Fin.val e; dsimp [kdN, ERExtKind.mapVars] at this; omega⟩
            | copyLit l =>
                have hl := hemb_lt idx l.var (of_decide_eq_true hval.1)
                exact fun e => by have := congrArg Fin.val e; dsimp [kdN, ERExtKind.mapVars] at this; omega
            | constBit _ => trivial
          · exact hcurD C h2 v (by omega)
        obtain ⟨D2, ch2, hwl2, hcl2, hzero2, hD2_len, hsz2⟩ :=
          ih (idx + 1) (by rw [List.length_cons] at hidx; omega) hval.2 (D1 ++ curD) hcurD1
        have hwl_app : ∀ {c₁ c₂ c₃ : DomConfig N} (p₁ : DomChain c₁ c₂) (p₂ : DomChain c₂ c₃),
            p₁.IsWeakLinear → p₂.IsWeakLinear → (p₁.append p₂).IsWeakLinear := by
          intro _ _ _ p₁; induction p₁ with
          | nil _ => intro _ _ h2; exact h2
          | cons s _ ihr => intro p₂ h1 h2; exact ⟨h1.1, ihr p₂ h1.2 h2⟩
        have hcfg_eq : ({ cfg with derived := D2 ++ (D1 ++ curD) } : DomConfig N) =
            { cfg with derived := (D2 ++ D1) ++ curD } := by rw [List.append_assoc]
        let chComb : DomChain { cfg with derived := curD } { cfg with derived := (D2 ++ D1) ++ curD } :=
          hcfg_eq ▸ ch1.append ch2
        have hwl_comb : chComb.IsWeakLinear := by
          have hc : ∀ {c₁ c₂ c₃ : DomConfig N} (h : c₂ = c₃) (p : DomChain c₁ c₂),
              p.IsWeakLinear → (h ▸ p).IsWeakLinear := by intro _ _ _ h _ hp; cases h; exact hp
          exact hc hcfg_eq (ch1.append ch2) (hwl_app ch1 ch2 hwl1 hwl2)
        have hsz_comb : chComb.size ≤ ch1.size + ch2.size := by
          have hc : ∀ {c₁ c₂ c₃ : DomConfig N} (h : c₂ = c₃) (p : DomChain c₁ c₂),
              (h ▸ p).size = p.size := by intro _ _ _ h _; cases h; rfl
          rw [hc hcfg_eq]; exact DomChain.append_size ch1 ch2
        refine ⟨D2 ++ D1, chComb, hwl_comb, ?_, ?_, ?_, ?_⟩
        · intro c hc
          have hlt0 : n + idx < n + k := by rw [List.length_cons] at hidx; omega
          dsimp only [extKindsClauses, mapCNF] at hc
          simp only [hlt0, ↓reduceDIte, List.map_append] at hc
          rcases List.mem_append.mp hc with h1 | h2
          · refine List.mem_append.mpr (Or.inr (hcl1 c ?_))
            have hz_emb : emb ⟨n + idx, hlt0⟩ = z := by
              apply Fin.ext; dsimp only [emb, extBlockMap, z]
              rw [dite_eq_right (by omega)]; dsimp only; omega
            have heq : mapCNF emb (d.clauses ⟨n + idx, hlt0⟩) = kdN.clauses z := by
              cases d <;> simp [ERExtKind.clauses, ERExtKind.mapVars, mapCNF, mapClause,
                kdN, hz_emb, Lit.neg]
            rw [← heq]; exact h1
          · exact List.mem_append.mpr (Or.inl (hcl2 c h2))
        · intro C hC v hv
          rw [List.length_cons] at hv
          rcases List.mem_append.mp hC with h2 | h1
          · exact hzero2 C h2 v (by omega)
          · exact hcurD1 C (List.mem_append.mpr (Or.inl h1)) v (by omega)
        · rw [List.length_append, List.length_cons]; omega
        · dsimp only at hsz1
          rw [List.length_append] at hsz2
          rw [List.length_cons]
          have hmul : 3 * rest.length * (cfg.core.length + (D1.length + curD.length) + 3 * rest.length + 20) ≤
              3 * rest.length * (cfg.core.length + curD.length + 3 * (rest.length + 1) + 20) :=
            Nat.mul_le_mul_left _ (by omega)
          have hstep_le : 3 * (cfg.core.length + curD.length) + 60 ≤
              3 * (cfg.core.length + curD.length + 3 * (rest.length + 1) + 20) := by omega
          have hexp : 3 * (rest.length + 1) * (cfg.core.length + curD.length + 3 * (rest.length + 1) + 20) =
              3 * rest.length * (cfg.core.length + curD.length + 3 * (rest.length + 1) + 20) +
              3 * (cfg.core.length + curD.length + 3 * (rest.length + 1) + 20) := by ring
          omega
  obtain ⟨Dnew, ch, hwl, hcl, hzero, hDlen, hsz⟩ :=
    hgo 0 B.defs (by rw [B.defs_len]; omega) B.valid cfg.derived (fun C hC v hv => hder C hC v (by omega))
  rw [B.defs_len] at hzero hDlen hsz
  exact ⟨Dnew, ch, hwl, by simpa [ExtAxiomBlock.clauses] using hcl,
    by simpa using hzero, hDlen, hsz⟩

/-! ### `CPProof` to `CPDeriv`, `ER ≤_p WeakLinDom`, & `WeakLinDom ≤_p LinDom` -/

/-- Every `IsWeakLinear` dominance chain is automatically `IsLinear`. -/
theorem domChain_isWeakLinear_imp_isLinear {n : Nat} {c₁ c₂ : DomConfig n}
    (ch : DomChain c₁ c₂) (hwl : ch.IsWeakLinear) : ch.IsLinear := by
  induction ch with
  | nil _ => trivial
  | cons step _ ih =>
      refine ⟨?_, ih hwl.2⟩
      cases step with
      | orderChange _ _ _ _ _ => exact hwl.1
      | _ => trivial

/-- **`WeakLinDom ≤_p LinDom` (`linDom_p_simulates_weakLinDom`):**
every `WeakLinDom` refutation is immediately a `LinDom` refutation of identical size. -/
theorem linDom_p_simulates_weakLinDom : PSimulates linDomSystem weakLinDomSystem := by
  refine ⟨1, 1, fun {n} {cnf} π => ?_⟩
  refine ⟨⟨π.ref, domChain_isWeakLinear_imp_isLinear π.ref.chain π.isWeakLinear⟩, ?_⟩
  dsimp only [linDomSystem, weakLinDomSystem]
  simp only [Nat.pow_one, Nat.one_mul]; omega

/-- Computable index lookup of a clause in a `CNF` list. -/
def locateClauseIdx {n : Nat} : (F : CNF n) → (c : Clause n) → c ∈ F →
    { idx : Nat // idx < F.length ∧ F[idx]? = some c }
  | [], _, h => absurd h (List.not_mem_nil)
  | x :: xs, c, h =>
      if hEq : x = c then ⟨0, Nat.zero_lt_succ _, by simp [hEq]⟩
      else
        let hmem : c ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm hEq)
        let r := locateClauseIdx xs c hmem
        ⟨r.1 + 1, Nat.succ_lt_succ r.2.1, r.2.2⟩

/-! ### Section 3B: `PBCPTrace`, `DAGResDeriv → CPDeriv`, Adder Gadgets, & `ER-PLS ≤_p LinDom` -/

/-- Incremental Cutting Planes proof trace over premise formula `prem`, supporting `O(1)`
step appends without re-copying prior steps. -/
structure PBCPTrace {n : Nat} (prem : PBFormula n) where
  steps : List (PBCPStep n)
  valid : pbCPStepsValid prem [] steps = true

/-- Sequence of inequalities produced by `tr`. -/
def PBCPTrace.run {n : Nat} {prem : PBFormula n} (tr : PBCPTrace prem) : List (CPLineq n) :=
  pbCPRun prem [] tr.steps

private theorem PBCPTrace.run_length {n : Nat} {prem : PBFormula n} (tr : PBCPTrace prem) :
    tr.run.length = tr.steps.length := by
  dsimp only [PBCPTrace.run]; rw [pbCPRun_length, List.length_nil, Nat.zero_add]

/-- Append a single valid `PBCPStep` to a `PBCPTrace`. -/
def PBCPTrace.push {n : Nat} {prem : PBFormula n} (tr : PBCPTrace prem) (s : PBCPStep n)
    (hs : s.isValid prem tr.run = true) : PBCPTrace prem where
  steps := tr.steps ++ [s]
  valid := by
    rw [pbCPStepsValid_append, tr.valid, Bool.true_and]
    simp only [pbCPStepsValid, Bool.and_true]; exact hs

private theorem PBCPTrace.push_getD_lt {n : Nat} {prem : PBFormula n} (tr : PBCPTrace prem)
    (s : PBCPStep n) (hs : s.isValid prem tr.run = true) {j : Nat} (hj : j < tr.steps.length) :
    (tr.push s hs).run.getD j (.zero n) = tr.run.getD j (.zero n) := by
  have hrl : (pbCPRun prem [] tr.steps).length = tr.steps.length := tr.run_length
  dsimp only [PBCPTrace.run, PBCPTrace.push]
  rw [pbCPRun_append]; dsimp only [pbCPRun]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hrl]; exact hj),
    ← List.getD_eq_getElem?_getD]

private theorem PBCPTrace.push_getD_last {n : Nat} {prem : PBFormula n} (tr : PBCPTrace prem)
    (s : PBCPStep n) (hs : s.isValid prem tr.run = true) :
    (tr.push s hs).run.getD tr.steps.length (.zero n) = s.ineq prem tr.run := by
  have hrl : (pbCPRun prem [] tr.steps).length = tr.steps.length := tr.run_length
  dsimp only [PBCPTrace.run, PBCPTrace.push]
  rw [pbCPRun_append]; dsimp only [pbCPRun]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hrl]),
    hrl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Add `∑_{v ∈ vs} (wP v · (x_v ≥ 0) + wN v · (-x_v ≥ -1))` to line `idx` of `tr` in `6 * vs.length`
Cutting Planes steps, preserving all existing lines. -/
private def PBCPTrace.addLitList {n : Nat} {prem : PBFormula n} (tr : PBCPTrace prem) (idx : Nat)
    (hidx : idx < tr.steps.length) (wP wN : Fin n → Nat) :
    (vs : List (Fin n)) → vs.Nodup →
    { r : PBCPTrace prem × Nat //
      r.2 < r.1.steps.length ∧ r.1.steps.length = tr.steps.length + 6 * vs.length ∧
      (∀ j < tr.steps.length, r.1.run.getD j (.zero n) = tr.run.getD j (.zero n)) ∧
      r.1.run.getD r.2 (.zero n) =
        { coeffs := fun u => (tr.run.getD idx (.zero n)).coeffs u +
            if u ∈ vs then (wP u : Int) - (wN u : Int) else 0
          rhs := (tr.run.getD idx (.zero n)).rhs - intSum vs (fun u => (wN u : Int)) } }
  | [], _ =>
      ⟨(tr, idx), hidx, by simp, fun _ _ => rfl,
        cpLineq_ext (fun _ => by simp) (by simp [intSum_nil])⟩
  | v :: rest, hnd => by
      rw [List.nodup_cons] at hnd
      let r1 := tr.addLitList idx hidx wP wN rest hnd.2
      let tr1 := r1.1.1; let i1 := r1.1.2
      have hi1 : i1 < tr1.steps.length := r1.2.1
      let a := tr1.steps.length
      let tr2 := tr1.push (.axiomNonneg v) rfl
      have hlen2 : tr2.steps.length = a + 1 := by simp [tr2, PBCPTrace.push, a]
      let sa := tr2.steps.length
      have hv3 : (PBCPStep.scale (wP v) a).isValid prem tr2.run = true := by
        simp only [PBCPStep.isValid, decide_eq_true_eq, tr2.run_length, hlen2]; omega
      let tr3 := tr2.push (.scale (wP v) a) hv3
      have hlen3 : tr3.steps.length = a + 2 := by simp [tr3, PBCPTrace.push, hlen2]
      let c1 := tr3.steps.length
      have hv4 : (PBCPStep.add i1 sa).isValid prem tr3.run = true := by
        simp only [PBCPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, tr3.run_length, hlen3, sa, hlen2]
        exact ⟨by omega, by omega⟩
      let tr4 := tr3.push (.add i1 sa) hv4
      have hlen4 : tr4.steps.length = a + 3 := by simp [tr4, PBCPTrace.push, hlen3]
      let b := tr4.steps.length
      let tr5 := tr4.push (.axiomUpper v) rfl
      have hlen5 : tr5.steps.length = a + 4 := by simp [tr5, PBCPTrace.push, hlen4]
      let sb := tr5.steps.length
      have hv6 : (PBCPStep.scale (wN v) b).isValid prem tr5.run = true := by
        simp only [PBCPStep.isValid, decide_eq_true_eq, tr5.run_length, hlen5, b, hlen4]; omega
      let tr6 := tr5.push (.scale (wN v) b) hv6
      have hlen6 : tr6.steps.length = a + 5 := by simp [tr6, PBCPTrace.push, hlen5]
      let c2 := tr6.steps.length
      have hv7 : (PBCPStep.add c1 sb).isValid prem tr6.run = true := by
        simp only [PBCPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, tr6.run_length, hlen6, c1, sb, hlen3, hlen5]
        exact ⟨by omega, by omega⟩
      let tr7 := tr6.push (.add c1 sb) hv7
      have hlen7 : tr7.steps.length = r1.1.1.steps.length + 6 := by simp [tr7, PBCPTrace.push, hlen6, a, tr1]
      have hpres : ∀ j < tr1.steps.length, tr7.run.getD j (.zero n) = tr1.run.getD j (.zero n) := by
        intro j hj
        have hja : j < a := hj
        have h7 := tr6.push_getD_lt (.add c1 sb) hv7
          (by rw [hlen6]; exact Nat.lt_of_lt_of_le hja (Nat.le_add_right a 5))
        have h6 := tr5.push_getD_lt (.scale (wN v) b) hv6
          (by rw [hlen5]; exact Nat.lt_of_lt_of_le hja (Nat.le_add_right a 4))
        have h5 := tr4.push_getD_lt (.axiomUpper v) rfl
          (by rw [hlen4]; exact Nat.lt_of_lt_of_le hja (Nat.le_add_right a 3))
        have h4 := tr3.push_getD_lt (.add i1 sa) hv4
          (by rw [hlen3]; exact Nat.lt_of_lt_of_le hja (Nat.le_add_right a 2))
        have h3 := tr2.push_getD_lt (.scale (wP v) a) hv3
          (by rw [hlen2]; exact Nat.lt_of_lt_of_le hja (Nat.le_add_right a 1))
        have h2 := tr1.push_getD_lt (.axiomNonneg v) rfl hj
        exact h7.trans (h6.trans (h5.trans (h4.trans (h3.trans h2))))
      refine ⟨(tr7, c2), by simp [tr7, PBCPTrace.push, c2], by rw [hlen7, r1.2.2.1, List.length_cons]; omega,
        fun j hj => (hpres j (by dsimp only [tr1]; rw [r1.2.2.1]; omega)).trans (r1.2.2.2.1 j hj), ?_⟩
      have ha : tr2.run.getD a (.zero n) = ⟨fun w => if w == v then 1 else 0, 0⟩ :=
        tr1.push_getD_last (.axiomNonneg v) rfl
      have hsa : tr3.run.getD sa (.zero n) =
          CPLineq.scale (wP v) ⟨fun w => if w == v then 1 else 0, 0⟩ := by
        dsimp only [tr3, sa]; rw [tr2.push_getD_last]; dsimp only [PBCPStep.ineq]; rw [ha]
      have hc1 : tr4.run.getD c1 (.zero n) =
          (tr1.run.getD i1 (.zero n)).add
            (CPLineq.scale (wP v) ⟨fun w => if w == v then 1 else 0, 0⟩) := by
        dsimp only [tr4, c1]; rw [tr3.push_getD_last]; dsimp only [PBCPStep.ineq]
        have hi1_3 : tr3.run.getD i1 (.zero n) = tr1.run.getD i1 (.zero n) :=
          (tr2.push_getD_lt _ _ (by rw [hlen2]; omega)).trans (tr1.push_getD_lt _ _ hi1)
        rw [hi1_3, hsa]
      have hb : tr5.run.getD b (.zero n) = ⟨fun w => if w == v then -1 else 0, -1⟩ :=
        tr4.push_getD_last (.axiomUpper v) rfl
      have hsb : tr6.run.getD sb (.zero n) =
          CPLineq.scale (wN v) ⟨fun w => if w == v then -1 else 0, -1⟩ := by
        dsimp only [tr6, sb]; rw [tr5.push_getD_last]; dsimp only [PBCPStep.ineq]; rw [hb]
      have hc2 : tr7.run.getD c2 (.zero n) =
          ((tr1.run.getD i1 (.zero n)).add
            (CPLineq.scale (wP v) ⟨fun w => if w == v then 1 else 0, 0⟩)).add
            (CPLineq.scale (wN v) ⟨fun w => if w == v then -1 else 0, -1⟩) := by
        dsimp only [tr7, c2]; rw [tr6.push_getD_last]; dsimp only [PBCPStep.ineq]
        have hc1_6 : tr6.run.getD c1 (.zero n) = tr4.run.getD c1 (.zero n) :=
          (tr5.push_getD_lt _ _ (by dsimp only [c1]; rw [hlen5, hlen3]; omega)).trans
            (tr4.push_getD_lt _ _ (by dsimp only [c1]; rw [hlen4, hlen3]; omega))
        rw [hc1_6, hc1, hsb]
      rw [hc2, r1.2.2.2.2]
      refine cpLineq_ext (fun u => ?_) ?_
      · dsimp only [CPLineq.add, CPLineq.scale]
        by_cases huv : u = v
        · subst huv; simp [hnd.1]; omega
        · simp [huv, beq_eq_false_iff_ne.mpr huv]
      · dsimp only [CPLineq.add, CPLineq.scale]; rw [intSum_cons]; omega

/-- Multiplicity of positive literal `⟨u, true⟩` in clause `c`. -/
private def posMult {n : Nat} (c : Clause n) (u : Fin n) : Nat :=
  (c.filter fun l => l == ⟨u, true⟩).length

/-- Multiplicity of negative literal `⟨u, false⟩` in clause `c`. -/
private def negMult {n : Nat} (c : Clause n) (u : Fin n) : Nat :=
  (c.filter fun l => l == ⟨u, false⟩).length

private theorem posMult_pos_iff {n : Nat} (c : Clause n) (u : Fin n) :
    0 < posMult c u ↔ ⟨u, true⟩ ∈ c := by
  simp [posMult, List.length_pos_iff_exists_mem, List.mem_filter]

private theorem negMult_pos_iff {n : Nat} (c : Clause n) (u : Fin n) :
    0 < negMult c u ↔ ⟨u, false⟩ ∈ c := by
  simp [negMult, List.length_pos_iff_exists_mem, List.mem_filter]

private theorem clauseToCPLineq_coeffs_mult {n : Nat} (c : Clause n) (u : Fin n) :
    (clauseToCPLineq c).coeffs u = (posMult c u : Int) - (negMult c u : Int) := by
  induction c with
  | nil => simp [clauseToCPLineq, posMult, negMult, intSum_nil]
  | cons l rest ih =>
      rcases l with ⟨v, s⟩
      dsimp only [clauseToCPLineq, posMult, negMult] at ih ⊢
      rw [intSum_cons, List.filter_cons, List.filter_cons, ih]
      by_cases hvu : v = u
      · subst hvu; cases s <;> simp <;> omega
      · have h1 : (Lit.mk v s == ⟨u, true⟩) = false := beq_eq_false_iff_ne.mpr (by intro e; cases e; exact hvu rfl)
        have h2 : (Lit.mk v s == ⟨u, false⟩) = false := beq_eq_false_iff_ne.mpr (by intro e; cases e; exact hvu rfl)
        simp [beq_eq_false_iff_ne.mpr hvu, h1, h2]

private theorem intSum_const_mul_loc {α : Type} (c : Int) (xs : List α) (f : α → Int) :
    c * intSum xs f = intSum xs (fun x => c * f x) := by
  induction xs with
  | nil => simp [intSum_nil]
  | cons x rest ih => rw [intSum_cons, intSum_cons, Int.mul_add, ih]

private theorem clauseToCPLineq_rhs_mult {n : Nat} (c : Clause n) :
    (clauseToCPLineq c).rhs = 1 - intSum (List.finRange n) (fun u => (negMult c u : Int)) := by
  induction c with
  | nil =>
      dsimp only [clauseToCPLineq, negMult]
      rw [intSum_nil]
      exact congrArg (1 - ·) (intSum_zero_of_all_loc fun _ _ => rfl).symm
  | cons l rest ih =>
      rcases l with ⟨v, s⟩
      dsimp only [clauseToCPLineq] at ih ⊢
      rw [intSum_cons]; dsimp only
      have hstep : intSum (List.finRange n) (fun u => (negMult (⟨v, s⟩ :: rest) u : Int)) =
          (if s then 0 else 1) + intSum (List.finRange n) (fun u => (negMult rest u : Int)) := by
        have hpt : ∀ u ∈ List.finRange n,
            (negMult (⟨v, s⟩ :: rest) u : Int) =
              (if u = v ∧ s = false then (1 : Int) else 0) + (negMult rest u : Int) := by
          intro u _
          dsimp only [negMult]; rw [List.filter_cons]
          by_cases huv : u = v
          · subst huv; cases s
            · simp; omega
            · simp
          · have hne : (Lit.mk v s == ⟨u, false⟩) = false :=
              beq_eq_false_iff_ne.mpr (by intro e; cases e; exact huv rfl)
            simp [hne, huv]
        rw [intSum_congr hpt, intSum_add]
        congr 1
        rw [intSum_single_of_nodup_loc (List.nodup_finRange n) (List.mem_finRange v)
          (fun u _ hne => by simp [hne])]
        cases s <;> simp
      rw [hstep]; omega

/-- Derive all unit negations `cnfToPB (clauseNegCNF C)` from `[cpNeg (clauseToCPLineq C)]`
in `≤ C.length * (6 * n + 2)` Cutting Planes steps (valid even with duplicate literals or
tautological clauses). -/
theorem cpDeriv_negClause_to_units {n : Nat} (C : Clause n) :
    ∃ d : CPDeriv [cpNeg (clauseToCPLineq C)] (cnfToPB (clauseNegCNF C)),
      d.steps.length ≤ C.length * (6 * n + 2) := by
  let prem : PBFormula n := [cpNeg (clauseToCPLineq C)]
  have hgo : ∀ (ls : List (Lit n)), (∀ l ∈ ls, l ∈ C) →
      ∃ (tr : PBCPTrace prem) (tgts : List Nat),
        tgts.length = ls.length ∧
        tr.steps.length ≤ ls.length * (6 * n + 2) ∧
        ∀ k (hk : k < ls.length),
          tgts.getD k 0 < tr.steps.length ∧
          tr.run.getD (tgts.getD k 0) (.zero n) = clauseToCPLineq [(ls[k]'hk).neg] := by
    intro ls; induction ls with
    | nil => intro _; exact ⟨⟨[], rfl⟩, [], rfl, by simp, fun _ hk => by simp at hk⟩
    | cons l rest ih =>
        intro hsub
        obtain ⟨tr0, tgts0, hlen0, hsz0, hok0⟩ := ih (fun x hx => hsub x (List.mem_cons_of_mem l hx))
        have hlC : l ∈ C := hsub l List.mem_cons_self
        let i0 := tr0.steps.length
        let tr1 := tr0.push (.axiomPremise 0) (by simp [PBCPStep.isValid, prem])
        have hi0 : i0 < tr1.steps.length := by simp [tr1, PBCPTrace.push, i0]
        rcases l with ⟨v, s⟩
        let wP : Fin n → Nat := fun u => if s && (u == v) then 0 else posMult C u
        let wN : Fin n → Nat := fun u => if (!s) && (u == v) then 0 else negMult C u
        let rA := tr1.addLitList i0 hi0 wP wN (List.finRange n) (List.nodup_finRange n)
        let tr2 := rA.1.1; let i2 := rA.1.2
        let dv : Nat := if s then posMult C v else negMult C v
        have hdv : 0 < dv := by
          cases s
          · exact (negMult_pos_iff C v).mpr hlC
          · exact (posMult_pos_iff C v).mpr hlC
        have hi2_eq : tr2.run.getD i2 (.zero n) =
            { coeffs := fun u => if u == v then (if s then -(dv : Int) else (dv : Int)) else 0
              rhs := if s then 0 else (dv : Int) } := by
          rw [rA.2.2.2.2, tr0.push_getD_last]
          dsimp only [PBCPStep.ineq, List.getD, List.getElem?_cons_zero, Option.getD_some,
            cpNeg, prem]
          refine cpLineq_ext (fun u => ?_) ?_
          · simp only [List.mem_finRange, ↓reduceIte, clauseToCPLineq_coeffs_mult]
            by_cases huv : u = v
            · subst huv; cases s
              · simp [wP, wN, dv]
              · simp [wP, wN, dv]; omega
            · have hne : (u == v) = false := beq_eq_false_iff_ne.mpr huv
              cases s <;> simp [wP, wN, hne] <;> omega
          · rw [clauseToCPLineq_rhs_mult]
            cases s
            · have hsubN : intSum (List.finRange n) (fun u => (wN u : Int)) + (negMult C v : Int) =
                  intSum (List.finRange n) (fun u => (negMult C u : Int)) := by
                have hpt : ∀ u ∈ List.finRange n, (negMult C u : Int) =
                    (wN u : Int) + (if u = v then (negMult C v : Int) else 0) := by
                  intro u _; dsimp only [wN]; by_cases huv : u = v
                  · subst huv; simp
                  · simp [huv]
                rw [intSum_congr hpt, intSum_add]
                congr 1
                rw [intSum_single_of_nodup_loc (List.nodup_finRange n) (List.mem_finRange v)
                  (fun u _ hne => ite_eq_right hne)]
                simp
              dsimp only [dv]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · have heqN : intSum (List.finRange n) (fun u => (wN u : Int)) =
                  intSum (List.finRange n) (fun u => (negMult C u : Int)) :=
                intSum_congr fun u _ => by dsimp only [wN]; simp
              rw [heqN]; simp only [↓reduceIte]; omega
        have hdvd_val : (PBCPStep.div dv i2).isValid prem tr2.run = true := by
          simp only [PBCPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            beq_iff_eq, tr2.run_length]
          refine ⟨⟨rA.2.1, hdv⟩, fun u _ => ?_⟩
          rw [hi2_eq]
          by_cases huv : u = v
          · subst huv; cases s
            · simp
            · simp [Int.neg_emod_self]
          · simp [beq_eq_false_iff_ne.mpr huv]
        let i3 := tr2.steps.length
        let tr3 := tr2.push (.div dv i2) hdvd_val
        have hi3_eq : tr3.run.getD i3 (.zero n) = clauseToCPLineq [(Lit.mk v s).neg] := by
          rw [tr2.push_getD_last]; dsimp only [PBCPStep.ineq]; rw [hi2_eq]
          refine cpLineq_ext (fun u => ?_) ?_
          · dsimp only [CPLineq.div, clauseToCPLineq, Lit.neg]
            rw [intSum_cons, intSum_nil, Int.add_zero]
            have hne0 : (dv : Int) ≠ 0 := by omega
            by_cases huv : u = v
            · subst huv
              have hneg : -(dv : Int) / (dv : Int) = -1 := by
                have h1 : -(dv : Int) = (dv : Int) * (-1) := by ring
                rw [h1, Int.mul_ediv_cancel_left _ hne0]
              cases s <;> simp [hneg, Int.ediv_self hne0]
            · simp [beq_eq_false_iff_ne.mpr huv, beq_eq_false_iff_ne.mpr (Ne.symm huv)]
          · dsimp only [CPLineq.div, clauseToCPLineq, Lit.neg, ceilDiv]
            rw [intSum_cons, intSum_nil, Int.add_zero]
            have hne0 : (dv : Int) ≠ 0 := by omega
            have hneg : -(dv : Int) / (dv : Int) = -1 := by
              have h1 : -(dv : Int) = (dv : Int) * (-1) := by ring
              rw [h1, Int.mul_ediv_cancel_left _ hne0]
            cases s <;> simp [hneg]
        have hlen3 : tr3.steps.length = tr0.steps.length + (6 * n + 2) := by
          have := rA.2.2.1
          simp only [tr3, tr2, tr1, PBCPTrace.push, List.length_append, List.length_singleton,
            List.length_finRange] at this ⊢; omega
        refine ⟨tr3, i3 :: tgts0, by simp [hlen0], by rw [hlen3, List.length_cons]; nlinarith, ?_⟩
        intro k hk
        cases k with
        | zero =>
            refine ⟨by simp [tr3, PBCPTrace.push, i3], ?_⟩
            simpa using hi3_eq
        | succ k' =>
            have hk' : k' < rest.length := by simp at hk; omega
            have hprev := hok0 k' hk'
            refine ⟨by simp only [List.getD, List.getElem?_cons_succ]; rw [← List.getD_eq_getElem?_getD]; omega, ?_⟩
            simp only [List.getD, List.getElem?_cons_succ, List.getElem_cons_succ]
            rw [← List.getD_eq_getElem?_getD]
            have hlt2 : tgts0.getD k' 0 < tr2.steps.length := by
              rw [rA.2.2.1]; simp only [tr1, PBCPTrace.push, List.length_append, List.length_singleton]; omega
            have h3 := tr2.push_getD_lt (.div dv i2) hdvd_val hlt2
            have h2 := rA.2.2.2.1 (tgts0.getD k' 0) (by
              simp only [tr1, PBCPTrace.push, List.length_append, List.length_singleton]
              exact Nat.lt_succ_of_lt hprev.1)
            have h1 := tr0.push_getD_lt (.axiomPremise 0) (by simp [PBCPStep.isValid, prem]) hprev.1
            exact h3.trans (h2.trans (h1.trans hprev.2))
  obtain ⟨tr, tgts, hlen, hsz, hok⟩ := hgo C (fun _ h => h)
  refine ⟨⟨tr.steps, tr.valid, tgts, by simp [cnfToPB, clauseNegCNF, hlen], fun k hk => ?_⟩, hsz⟩
  have hk' : k < C.length := by simpa [cnfToPB, clauseNegCNF] using hk
  refine ⟨(hok k hk').1, ?_⟩
  let xs := cnfToPB (clauseNegCNF C)
  have hget : xs[k]'hk = clauseToCPLineq [(C[k]'hk').neg] := by
    simp [xs, cnfToPB, clauseNegCNF]
  exact (hok k hk').2.trans hget.symm

/-- Canonical tautology check for a clause. -/
private def isTautClause {n : Nat} (c : Clause n) : Bool :=
  (List.finRange n).any fun v => decide (⟨v, true⟩ ∈ c ∧ ⟨v, false⟩ ∈ c)

/-- Canonical clamped Cutting Planes encoding of a clause (`0 ≥ 0` if tautological). -/
private def canonClauseIneq {n : Nat} (c : Clause n) : CPLineq n :=
  if isTautClause c then .zero n
  else
    { coeffs := fun v => if ⟨v, true⟩ ∈ c then 1 else if ⟨v, false⟩ ∈ c then -1 else 0
      rhs := 1 - intSum (List.finRange n) (fun v => if ⟨v, false⟩ ∈ c then 1 else 0) }

private theorem ceilDiv_one_sub_mul (d : Nat) (hd : 0 < d) (q : Int) :
    ceilDiv (1 - (d : Int) * q) d = 1 - q := by
  dsimp only [ceilDiv]
  have hdne : (d : Int) ≠ 0 := by omega
  have h1 : -(1 - (d : Int) * q) = (d : Int) * (q - 1) + ((d : Int) - 1) := by ring
  have h2 : ((d : Int) - 1) / (d : Int) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [h1, Int.mul_add_ediv_left _ _ hdne, h2]; omega

/-- **Polynomial Compilation of General `DAGResDeriv` to `CPDeriv` (`dagResDeriv_to_cpDeriv`):**
every multi-output DAG Resolution derivation `F ⊢ G` compiles into a `CPDeriv (cnfToPB F) (cnfToPB G)`
of size `≤ (d.steps.length + G.length) * (6 * n + 4)`. -/
theorem dagResDeriv_to_cpDeriv {n : Nat} {F G : CNF n} (d : DAGResDeriv F G) :
    ∃ d' : CPDeriv (cnfToPB F) (cnfToPB G),
      d'.steps.length ≤ (d.steps.length + G.length) * (6 * n + 4) := by
  let prem := cnfToPB F
  -- Helper 1: weaken `canonClauseIneq c₀` to `canonClauseIneq c` when `c₀ ⊆ c`
  have hweaken : ∀ (tr : PBCPTrace prem) (i0 : Nat) (hi0 : i0 < tr.steps.length)
      (c₀ c : Clause n), tr.run.getD i0 (.zero n) = canonClauseIneq c₀ →
      (∀ lt ∈ c₀, lt ∈ c) →
      ∃ (tr' : PBCPTrace prem) (idx : Nat),
        idx < tr'.steps.length ∧ tr.steps.length ≤ tr'.steps.length ∧
        tr'.steps.length ≤ tr.steps.length + 6 * n + 1 ∧
        (∀ j < tr.steps.length, tr'.run.getD j (.zero n) = tr.run.getD j (.zero n)) ∧
        tr'.run.getD idx (.zero n) = canonClauseIneq c := by
    intro tr i0 hi0 c₀ c h0 hsub
    by_cases ht : isTautClause c = true
    · refine ⟨tr.push .axiomZero rfl, tr.steps.length, by simp [PBCPTrace.push],
        by simp [PBCPTrace.push], by simp [PBCPTrace.push],
        fun j hj => tr.push_getD_lt _ _ hj, ?_⟩
      exact (tr.push_getD_last .axiomZero rfl).trans (by simp [canonClauseIneq, ht, PBCPStep.ineq])
    · have ht0 : isTautClause c₀ = false := by
        cases h : isTautClause c₀
        · rfl
        · simp only [isTautClause, List.any_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨v, hv, hp, hn⟩
          have : isTautClause c = true := by
            simp only [isTautClause, List.any_eq_true, decide_eq_true_eq]
            exact ⟨v, hv, hsub _ hp, hsub _ hn⟩
          exact absurd this ht
      have hnt : ∀ v : Fin n, ¬(⟨v, true⟩ ∈ c ∧ ⟨v, false⟩ ∈ c) := by
        intro v hv; apply ht
        simp only [isTautClause, List.any_eq_true, decide_eq_true_eq]
        exact ⟨v, List.mem_finRange v, hv⟩
      let wP : Fin n → Nat := fun v => if ⟨v, true⟩ ∈ c ∧ ⟨v, true⟩ ∉ c₀ then 1 else 0
      let wN : Fin n → Nat := fun v => if ⟨v, false⟩ ∈ c ∧ ⟨v, false⟩ ∉ c₀ then 1 else 0
      let r := tr.addLitList i0 hi0 wP wN (List.finRange n) (List.nodup_finRange n)
      refine ⟨r.1.1, r.1.2, r.2.1, by rw [r.2.2.1]; omega, by rw [r.2.2.1]; simp, r.2.2.2.1, ?_⟩
      rw [r.2.2.2.2, h0]
      simp only [canonClauseIneq, ht, ht0, Bool.false_eq_true, ↓reduceIte]
      refine cpLineq_ext (fun v => ?_) ?_
      · simp only [List.mem_finRange, ↓reduceIte]
        have hnv := hnt v
        by_cases hp0 : ⟨v, true⟩ ∈ c₀ <;> by_cases hn0 : ⟨v, false⟩ ∈ c₀
        · exact absurd ⟨hsub _ hp0, hsub _ hn0⟩ hnv
        · have hn : ⟨v, false⟩ ∉ c := fun h => hnv ⟨hsub _ hp0, h⟩
          simp [hp0, hn0, hsub _ hp0, hn, wP, wN]
        · have hp : ⟨v, true⟩ ∉ c := fun h => hnv ⟨h, hsub _ hn0⟩
          simp [hp0, hn0, hsub _ hn0, hp, wP, wN]
        · by_cases hp : ⟨v, true⟩ ∈ c <;> by_cases hn : ⟨v, false⟩ ∈ c
          · exact absurd ⟨hp, hn⟩ hnv
          · simp [hp0, hn0, hp, hn, wP, wN]
          · simp [hp0, hn0, hp, hn, wP, wN]
          · simp [hp0, hn0, hp, hn, wP, wN]
      · dsimp only
        have hsum : intSum (List.finRange n) (fun v => if ⟨v, false⟩ ∈ c₀ then (1 : Int) else 0) +
            intSum (List.finRange n) (fun v => (wN v : Int)) =
            intSum (List.finRange n) (fun v => if ⟨v, false⟩ ∈ c then (1 : Int) else 0) := by
          rw [← intSum_add]
          refine intSum_congr fun v _ => ?_
          by_cases hn0 : ⟨v, false⟩ ∈ c₀
          · simp [hn0, hsub _ hn0, wN]
          · by_cases hn : ⟨v, false⟩ ∈ c <;> simp [hn0, hn, wN]
        omega
  -- Helper 2: compile one `DAGResStep`
  have hstep : ∀ (prev : List (Clause n)) (tr : PBCPTrace prem) (idxMap : List Nat)
      (hlen : idxMap.length = prev.length)
      (hinv : ∀ j < prev.length, idxMap.getD j 0 < tr.steps.length ∧
        tr.run.getD (idxMap.getD j 0) (.zero n) = canonClauseIneq (prev.getD j []))
      (s : DAGResStep n) (hs : s.isValid F prev = true),
      ∃ (tr' : PBCPTrace prem) (idx : Nat),
        idx < tr'.steps.length ∧ tr.steps.length ≤ tr'.steps.length ∧
        tr'.steps.length ≤ tr.steps.length + 6 * n + 4 ∧
        (∀ j < tr.steps.length, tr'.run.getD j (.zero n) = tr.run.getD j (.zero n)) ∧
        tr'.run.getD idx (.zero n) = canonClauseIneq s.clause := by
    intro prev tr idxMap hlen hinv s hs
    cases s with
    | axiomClause c =>
        have hcF : c ∈ F := of_decide_eq_true hs
        by_cases ht : isTautClause c = true
        · refine ⟨tr.push .axiomZero rfl, tr.steps.length, by simp [PBCPTrace.push],
            by simp [PBCPTrace.push], by simp [PBCPTrace.push]; omega,
            fun j hj => tr.push_getD_lt _ _ hj, ?_⟩
          exact (tr.push_getD_last .axiomZero rfl).trans
            (by simp [DAGResStep.clause, canonClauseIneq, ht, PBCPStep.ineq])
        · have hnt : ∀ v : Fin n, ¬(⟨v, true⟩ ∈ c ∧ ⟨v, false⟩ ∈ c) := by
            intro v hv; apply ht
            simp only [isTautClause, List.any_eq_true, decide_eq_true_eq]
            exact ⟨v, List.mem_finRange v, hv⟩
          let rLoc := locateClauseIdx F c hcF
          have hlt : rLoc.1 < prem.length := by
            dsimp only [prem, cnfToPB]; rw [List.length_map]; exact rLoc.2.1
          let i0 := tr.steps.length
          let tr1 := tr.push (.axiomPremise rLoc.1) (by simp [PBCPStep.isValid, hlt])
          let M := c.length + 1
          let wP : Fin n → Nat := fun v => if ⟨v, true⟩ ∈ c then M - posMult c v else 0
          let wN : Fin n → Nat := fun v => if ⟨v, false⟩ ∈ c then M - negMult c v else 0
          let rA := tr1.addLitList i0 (by simp [tr1, PBCPTrace.push, i0]) wP wN
            (List.finRange n) (List.nodup_finRange n)
          let tr2 := rA.1.1; let i2 := rA.1.2
          have hi2 : tr2.run.getD i2 (.zero n) =
              { coeffs := fun v => if ⟨v, true⟩ ∈ c then (M : Int) else if ⟨v, false⟩ ∈ c then -(M : Int) else 0
                rhs := 1 - (M : Int) * intSum (List.finRange n) (fun v => if ⟨v, false⟩ ∈ c then 1 else 0) } := by
            rw [rA.2.2.2.2, tr.push_getD_last]
            have hprem0 : prem.getD rLoc.1 (.zero n) = clauseToCPLineq c := by
              simp [prem, cnfToPB, List.getD_eq_getElem?_getD, List.getElem?_map, rLoc.2.2]
            dsimp only [PBCPStep.ineq]; rw [hprem0]
            refine cpLineq_ext (fun v => ?_) ?_
            · simp only [List.mem_finRange, ↓reduceIte, clauseToCPLineq_coeffs_mult]
              have hple : posMult c v ≤ c.length := List.length_filter_le _ _
              have hnle : negMult c v ≤ c.length := List.length_filter_le _ _
              by_cases hp : ⟨v, true⟩ ∈ c
              · have hn : ⟨v, false⟩ ∉ c := fun h => hnt v ⟨hp, h⟩
                have hq0 : negMult c v = 0 := by
                  by_contra hne; exact hn ((negMult_pos_iff c v).mp (by omega))
                simp [hp, hn, hq0, wP, wN, M]; omega
              · have hp0 : posMult c v = 0 := by
                  by_contra hne; exact hp ((posMult_pos_iff c v).mp (by omega))
                by_cases hn : ⟨v, false⟩ ∈ c
                · simp [hp, hn, hp0, wP, wN, M]; omega
                · have hq0 : negMult c v = 0 := by
                    by_contra hne; exact hn ((negMult_pos_iff c v).mp (by omega))
                  simp [hp, hn, hp0, hq0, wP, wN]
            · dsimp only; rw [clauseToCPLineq_rhs_mult]
              have hsum : intSum (List.finRange n) (fun v => (negMult c v : Int)) +
                  intSum (List.finRange n) (fun v => (wN v : Int)) =
                  (M : Int) * intSum (List.finRange n) (fun v => if ⟨v, false⟩ ∈ c then 1 else 0) := by
                rw [← intSum_add, intSum_const_mul_loc]
                refine intSum_congr fun v _ => ?_
                have hnle : negMult c v ≤ c.length := List.length_filter_le _ _
                by_cases hn : ⟨v, false⟩ ∈ c
                · simp [hn, wN, M]; omega
                · have hq0 : negMult c v = 0 := by
                    by_contra hne; exact hn ((negMult_pos_iff c v).mp (by omega))
                  simp [hn, hq0, wN]
              omega
          have hdvd : (PBCPStep.div M i2).isValid prem tr2.run = true := by
            simp only [PBCPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
              beq_iff_eq, tr2.run_length]
            refine ⟨⟨rA.2.1, by omega⟩, fun v _ => ?_⟩
            rw [hi2]; by_cases hp : ⟨v, true⟩ ∈ c
            · simp [hp]
            · by_cases hn : ⟨v, false⟩ ∈ c <;> simp [hp, hn, Int.neg_emod_self]
          let tr3 := tr2.push (.div M i2) hdvd
          have hlen2 : tr2.steps.length = tr.steps.length + 1 + 6 * n := by
            have := rA.2.2.1; simp [tr2, tr1, PBCPTrace.push] at this ⊢; omega
          refine ⟨tr3, tr2.steps.length, by simp [tr3, PBCPTrace.push],
            by simp only [tr3, PBCPTrace.push, List.length_append, List.length_singleton, hlen2]; omega,
            by simp only [tr3, PBCPTrace.push, List.length_append, List.length_singleton, hlen2]; omega,
            fun j hj => (tr2.push_getD_lt _ _ (by omega)).trans
              ((rA.2.2.2.1 j (by simp [tr1, PBCPTrace.push]; omega)).trans (tr.push_getD_lt _ _ hj)), ?_⟩
          rw [tr2.push_getD_last]; dsimp only [PBCPStep.ineq]; rw [hi2]
          simp only [DAGResStep.clause, canonClauseIneq, ht, Bool.false_eq_true, ↓reduceIte]
          have hMne : (M : Int) ≠ 0 := by omega
          have hnegM : -(M : Int) / (M : Int) = -1 := by
            have h1 : -(M : Int) = (M : Int) * (-1) := by ring
            rw [h1, Int.mul_ediv_cancel_left _ hMne]
          refine cpLineq_ext (fun v => ?_) (by dsimp only [CPLineq.div]; exact ceilDiv_one_sub_mul M (by omega) _)
          dsimp only [CPLineq.div]
          by_cases hp : ⟨v, true⟩ ∈ c
          · simp [hp, Int.ediv_self hMne]
          · by_cases hn : ⟨v, false⟩ ∈ c <;> simp [hp, hn, hnegM]
    | weaken idx c =>
        dsimp only [DAGResStep.isValid] at hs
        cases hget : prev[idx]? with
        | none => rw [hget] at hs; simp at hs
        | some c₀ =>
            rw [hget] at hs
            have hlt : idx < prev.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
            have hinv0 := hinv idx hlt
            have hgetD : prev.getD idx [] = c₀ := by rw [List.getD_eq_getElem?_getD, hget]; rfl
            rw [hgetD] at hinv0
            have hsub : ∀ lt ∈ c₀, lt ∈ c := fun lt hlt => of_decide_eq_true (List.all_eq_true.mp hs lt hlt)
            obtain ⟨tr', i', hi', hge', hlen', hpres', heq'⟩ := hweaken tr (idxMap.getD idx 0) hinv0.1 c₀ c hinv0.2 hsub
            exact ⟨tr', i', hi', hge', by omega, hpres', heq'⟩
    | resolve v iL iR c =>
        dsimp only [DAGResStep.isValid] at hs
        cases hL : prev[iL]? with
        | none => rw [hL] at hs; simp at hs
        | some cL =>
            cases hR : prev[iR]? with
            | none => rw [hL, hR] at hs; simp at hs
            | some cR =>
                rw [hL, hR] at hs
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hs
                have hltL : iL < prev.length := by
                  by_contra hge; rw [List.getElem?_eq_none (by omega)] at hL; cases hL
                have hltR : iR < prev.length := by
                  by_contra hge; rw [List.getElem?_eq_none (by omega)] at hR; cases hR
                have hinvL := hinv iL hltL; have hinvR := hinv iR hltR
                rw [show prev.getD iL [] = cL by rw [List.getD_eq_getElem?_getD, hL]; rfl] at hinvL
                rw [show prev.getD iR [] = cR by rw [List.getD_eq_getElem?_getD, hR]; rfl] at hinvR
                have hpL : ⟨v, true⟩ ∈ cL := hs.1.1.1
                have hnR : ⟨v, false⟩ ∈ cR := hs.1.1.2
                have hsubL : ∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ c := hs.1.2
                have hsubR : ∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ c := hs.2
                by_cases ht : isTautClause c = true
                · refine ⟨tr.push .axiomZero rfl, tr.steps.length, by simp [PBCPTrace.push],
                    by simp [PBCPTrace.push], by simp [PBCPTrace.push]; omega,
                    fun j hj => tr.push_getD_lt _ _ hj, ?_⟩
                  exact (tr.push_getD_last .axiomZero rfl).trans
                    (by simp [DAGResStep.clause, canonClauseIneq, ht, PBCPStep.ineq])
                · have hnt : ∀ u : Fin n, ¬(⟨u, true⟩ ∈ c ∧ ⟨u, false⟩ ∈ c) := by
                    intro u hu; apply ht
                    simp only [isTautClause, List.any_eq_true, decide_eq_true_eq]
                    exact ⟨u, List.mem_finRange u, hu⟩
                  by_cases htL : isTautClause cL = true
                  · simp only [isTautClause, List.any_eq_true, decide_eq_true_eq] at htL
                    rcases htL with ⟨u, _, huP, huN⟩
                    have huv : u = v := by
                      by_contra hne
                      exact hnt u ⟨(hsubL _ huP).resolve_left (by intro e; cases e; exact hne rfl),
                        (hsubL _ huN).resolve_left (by intro e; cases e)⟩
                    subst huv
                    have hnv_c : ⟨u, false⟩ ∈ c := (hsubL _ huN).resolve_left (by intro e; cases e)
                    have hRsub : ∀ lt ∈ cR, lt ∈ c := fun lt hlt =>
                      (hsubR lt hlt).elim (fun e => e ▸ hnv_c) id
                    obtain ⟨tr', i', hi', hge', hlen', hpres', heq'⟩ :=
                      hweaken tr (idxMap.getD iR 0) hinvR.1 cR c hinvR.2 hRsub
                    exact ⟨tr', i', hi', hge', by omega, hpres', heq'⟩
                  · by_cases htR : isTautClause cR = true
                    · simp only [isTautClause, List.any_eq_true, decide_eq_true_eq] at htR
                      rcases htR with ⟨u, _, huP, huN⟩
                      have huv : u = v := by
                        by_contra hne
                        exact hnt u ⟨(hsubR _ huP).resolve_left (by intro e; cases e),
                          (hsubR _ huN).resolve_left (by intro e; cases e; exact hne rfl)⟩
                      subst huv
                      have hpv_c : ⟨u, true⟩ ∈ c := (hsubR _ huP).resolve_left (by intro e; cases e)
                      have hLsub : ∀ lt ∈ cL, lt ∈ c := fun lt hlt =>
                        (hsubL lt hlt).elim (fun e => e ▸ hpv_c) id
                      obtain ⟨tr', i', hi', hge', hlen', hpres', heq'⟩ :=
                        hweaken tr (idxMap.getD iL 0) hinvL.1 cL c hinvL.2 hLsub
                      exact ⟨tr', i', hi', hge', by omega, hpres', heq'⟩
                    · have htLf : isTautClause cL = false := Bool.eq_false_iff.mpr htL
                      have htRf : isTautClause cR = false := Bool.eq_false_iff.mpr htR
                      have hntL : ∀ u : Fin n, ¬(⟨u, true⟩ ∈ cL ∧ ⟨u, false⟩ ∈ cL) := fun u hu => htL (by
                        simp only [isTautClause, List.any_eq_true, decide_eq_true_eq]
                        exact ⟨u, List.mem_finRange u, hu⟩)
                      have hntR : ∀ u : Fin n, ¬(⟨u, true⟩ ∈ cR ∧ ⟨u, false⟩ ∈ cR) := fun u hu => htR (by
                        simp only [isTautClause, List.any_eq_true, decide_eq_true_eq]
                        exact ⟨u, List.mem_finRange u, hu⟩)
                      let iAdd := tr.steps.length
                      let tr1 := tr.push (.add (idxMap.getD iL 0) (idxMap.getD iR 0)) (by
                        simp only [PBCPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, tr.run_length]
                        exact ⟨hinvL.1, hinvR.1⟩)
                      let wP : Fin n → Nat := fun u =>
                        if ⟨u, true⟩ ∈ c then
                          (2 - ((canonClauseIneq cL).coeffs u + (canonClauseIneq cR).coeffs u)).toNat
                        else 0
                      let wN : Fin n → Nat := fun u =>
                        if ⟨u, false⟩ ∈ c then
                          (2 + ((canonClauseIneq cL).coeffs u + (canonClauseIneq cR).coeffs u)).toNat
                        else 0
                      let rA := tr1.addLitList iAdd (by simp [tr1, PBCPTrace.push, iAdd]) wP wN
                        (List.finRange n) (List.nodup_finRange n)
                      let tr2 := rA.1.1; let i2 := rA.1.2
                      have hpt_c : ∀ u : Fin n,
                          ((canonClauseIneq cL).coeffs u + (canonClauseIneq cR).coeffs u) +
                            ((wP u : Int) - (wN u : Int)) =
                            if ⟨u, true⟩ ∈ c then 2 else if ⟨u, false⟩ ∈ c then -2 else 0 := by
                        intro u
                        simp only [canonClauseIneq, htLf, htRf, Bool.false_eq_true, ↓reduceIte, wP, wN]
                        by_cases huv : u = v
                        · subst huv
                          have hpR : ⟨u, true⟩ ∉ cR := fun h => hntR u ⟨h, hnR⟩
                          by_cases hp : ⟨u, true⟩ ∈ c
                          · have hn : ⟨u, false⟩ ∉ c := fun h => hnt u ⟨hp, h⟩
                            simp [hpL, hpR, hnR, hp, hn]
                          · by_cases hn : ⟨u, false⟩ ∈ c <;> simp [hpL, hpR, hnR, hp, hn]
                        · have hL_to_P : ⟨u, true⟩ ∈ cL → ⟨u, true⟩ ∈ c := fun h =>
                            (hsubL _ h).resolve_left (by intro e; cases e; exact huv rfl)
                          have hL_to_N : ⟨u, false⟩ ∈ cL → ⟨u, false⟩ ∈ c := fun h =>
                            (hsubL _ h).resolve_left (by intro e; cases e)
                          have hR_to_P : ⟨u, true⟩ ∈ cR → ⟨u, true⟩ ∈ c := fun h =>
                            (hsubR _ h).resolve_left (by intro e; cases e)
                          have hR_to_N : ⟨u, false⟩ ∈ cR → ⟨u, false⟩ ∈ c := fun h =>
                            (hsubR _ h).resolve_left (by intro e; cases e; exact huv rfl)
                          by_cases hp : ⟨u, true⟩ ∈ c
                          · have hn : ⟨u, false⟩ ∉ c := fun h => hnt u ⟨hp, h⟩
                            have hnL : ⟨u, false⟩ ∉ cL := fun h => hn (hL_to_N h)
                            have hnR' : ⟨u, false⟩ ∉ cR := fun h => hn (hR_to_N h)
                            by_cases hpL' : ⟨u, true⟩ ∈ cL <;> by_cases hpR' : ⟨u, true⟩ ∈ cR <;>
                              simp [hp, hn, hpL', hnL, hpR', hnR']
                          · by_cases hn : ⟨u, false⟩ ∈ c
                            · have hpL' : ⟨u, true⟩ ∉ cL := fun h => hp (hL_to_P h)
                              have hpR' : ⟨u, true⟩ ∉ cR := fun h => hp (hR_to_P h)
                              by_cases hnL : ⟨u, false⟩ ∈ cL <;> by_cases hnR' : ⟨u, false⟩ ∈ cR <;>
                                simp [hp, hn, hpL', hnL, hpR', hnR']
                            · have hpL' : ⟨u, true⟩ ∉ cL := fun h => hp (hL_to_P h)
                              have hnL : ⟨u, false⟩ ∉ cL := fun h => hn (hL_to_N h)
                              have hpR' : ⟨u, true⟩ ∉ cR := fun h => hp (hR_to_P h)
                              have hnR' : ⟨u, false⟩ ∉ cR := fun h => hn (hR_to_N h)
                              simp [hp, hn, hpL', hnL, hpR', hnR']
                      have hi2 : tr2.run.getD i2 (.zero n) =
                          { coeffs := fun u => if ⟨u, true⟩ ∈ c then 2 else if ⟨u, false⟩ ∈ c then -2 else 0
                            rhs := 1 - 2 * intSum (List.finRange n) (fun u => if ⟨u, false⟩ ∈ c then 1 else 0) } := by
                        rw [rA.2.2.2.2, tr.push_getD_last]
                        dsimp only [PBCPStep.ineq]; rw [hinvL.2, hinvR.2]
                        refine cpLineq_ext (fun u => by
                          dsimp only [CPLineq.add]; simp only [List.mem_finRange, ↓reduceIte]
                          have := hpt_c u; omega) ?_
                        dsimp only [CPLineq.add, canonClauseIneq]
                        simp only [htLf, htRf, Bool.false_eq_true, ↓reduceIte]
                        have hrhs_id :
                            intSum (List.finRange n) (fun u => if ⟨u, false⟩ ∈ cL then (1 : Int) else 0) +
                            intSum (List.finRange n) (fun u => if ⟨u, false⟩ ∈ cR then (1 : Int) else 0) +
                            intSum (List.finRange n) (fun u => (wN u : Int)) =
                            1 + 2 * intSum (List.finRange n) (fun u => if ⟨u, false⟩ ∈ c then (1 : Int) else 0) := by
                          rw [← intSum_add, ← intSum_add, intSum_const_mul_loc]
                          have h1 : (1 : Int) = intSum (List.finRange n) (fun u => if u = v then (1 : Int) else 0) := by
                            rw [intSum_single_of_nodup_loc (List.nodup_finRange n) (List.mem_finRange v)
                              (fun u _ hne => by simp [hne])]; simp
                          rw [h1, ← intSum_add]
                          refine intSum_congr fun u _ => ?_
                          dsimp only [wN, canonClauseIneq]; simp only [htLf, htRf, Bool.false_eq_true, ↓reduceIte]
                          by_cases huv : u = v
                          · subst huv
                            have hnL : ⟨u, false⟩ ∉ cL := fun h => hntL u ⟨hpL, h⟩
                            have hpR : ⟨u, true⟩ ∉ cR := fun h => hntR u ⟨h, hnR⟩
                            by_cases hn : ⟨u, false⟩ ∈ c <;> simp [hpL, hnL, hpR, hnR, hn] <;> omega
                          · have hL_to_N : ⟨u, false⟩ ∈ cL → ⟨u, false⟩ ∈ c := fun h =>
                              (hsubL _ h).resolve_left (by intro e; cases e)
                            have hR_to_N : ⟨u, false⟩ ∈ cR → ⟨u, false⟩ ∈ c := fun h =>
                              (hsubR _ h).resolve_left (by intro e; cases e; exact huv rfl)
                            have hL_to_P : ⟨u, true⟩ ∈ cL → ⟨u, true⟩ ∈ c := fun h =>
                              (hsubL _ h).resolve_left (by intro e; cases e; exact huv rfl)
                            have hR_to_P : ⟨u, true⟩ ∈ cR → ⟨u, true⟩ ∈ c := fun h =>
                              (hsubR _ h).resolve_left (by intro e; cases e)
                            by_cases hn : ⟨u, false⟩ ∈ c
                            · have hp : ⟨u, true⟩ ∉ c := fun h => hnt u ⟨h, hn⟩
                              have hpL' : ⟨u, true⟩ ∉ cL := fun h => hp (hL_to_P h)
                              have hpR' : ⟨u, true⟩ ∉ cR := fun h => hp (hR_to_P h)
                              by_cases hnL : ⟨u, false⟩ ∈ cL <;> by_cases hnR' : ⟨u, false⟩ ∈ cR <;>
                                simp [huv, hn, hpL', hnL, hpR', hnR'] <;> omega
                            · have hnL : ⟨u, false⟩ ∉ cL := fun h => hn (hL_to_N h)
                              have hnR' : ⟨u, false⟩ ∉ cR := fun h => hn (hR_to_N h)
                              simp [huv, hn, hnL, hnR']
                        omega
                      have hdvd : (PBCPStep.div 2 i2).isValid prem tr2.run = true := by
                        simp only [PBCPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                          beq_iff_eq, tr2.run_length]
                        refine ⟨⟨rA.2.1, by omega⟩, fun u _ => ?_⟩
                        rw [hi2]; by_cases hp : ⟨u, true⟩ ∈ c
                        · simp [hp]
                        · by_cases hn : ⟨u, false⟩ ∈ c <;> simp [hp, hn]
                      let tr3 := tr2.push (.div 2 i2) hdvd
                      have hlen2 : tr2.steps.length = tr.steps.length + 1 + 6 * n := by
                        have := rA.2.2.1; simp [tr2, tr1, PBCPTrace.push] at this ⊢; omega
                      refine ⟨tr3, tr2.steps.length, by simp [tr3, PBCPTrace.push],
                        by simp only [tr3, PBCPTrace.push, List.length_append, List.length_singleton, hlen2]; omega,
                        by simp only [tr3, PBCPTrace.push, List.length_append, List.length_singleton, hlen2]; omega,
                        fun j hj => (tr2.push_getD_lt _ _ (by omega)).trans
                          ((rA.2.2.2.1 j (by simp [tr1, PBCPTrace.push]; omega)).trans (tr.push_getD_lt _ _ hj)), ?_⟩
                      rw [tr2.push_getD_last]; dsimp only [PBCPStep.ineq]; rw [hi2]
                      simp only [DAGResStep.clause, canonClauseIneq, ht, Bool.false_eq_true, ↓reduceIte]
                      refine cpLineq_ext (fun u => ?_)
                        (by dsimp only [CPLineq.div]; exact ceilDiv_one_sub_mul 2 (by omega) _)
                      dsimp only [CPLineq.div]
                      by_cases hp : ⟨u, true⟩ ∈ c
                      · simp [hp]
                      · by_cases hn : ⟨u, false⟩ ∈ c <;> simp [hp, hn]
  -- Helper 3: convert `canonClauseIneq c` back to `clauseToCPLineq c`
  have htoClause : ∀ (tr : PBCPTrace prem) (ic : Nat) (hic : ic < tr.steps.length) (c : Clause n),
      tr.run.getD ic (.zero n) = canonClauseIneq c →
      ∃ (tr' : PBCPTrace prem) (idx : Nat),
        idx < tr'.steps.length ∧ tr.steps.length ≤ tr'.steps.length ∧
        tr'.steps.length ≤ tr.steps.length + 6 * n + 1 ∧
        (∀ j < tr.steps.length, tr'.run.getD j (.zero n) = tr.run.getD j (.zero n)) ∧
        tr'.run.getD idx (.zero n) = clauseToCPLineq c := by
    intro tr ic hic c hceq
    by_cases ht : isTautClause c = true
    · simp only [isTautClause, List.any_eq_true, decide_eq_true_eq] at ht
      rcases ht with ⟨v₀, _, hp0, hn0⟩
      have hpp0 : 0 < posMult c v₀ := (posMult_pos_iff c v₀).mpr hp0
      have hnp0 : 0 < negMult c v₀ := (negMult_pos_iff c v₀).mpr hn0
      let i0 := tr.steps.length
      let tr1 := tr.push .axiomZero rfl
      let wP : Fin n → Nat := fun u => if u == v₀ then posMult c v₀ - 1 else posMult c u
      let wN : Fin n → Nat := fun u => if u == v₀ then negMult c v₀ - 1 else negMult c u
      let r := tr1.addLitList i0 (by simp [tr1, PBCPTrace.push, i0]) wP wN
        (List.finRange n) (List.nodup_finRange n)
      refine ⟨r.1.1, r.1.2, r.2.1, by rw [r.2.2.1]; simp [tr1, PBCPTrace.push]; omega,
        by rw [r.2.2.1]; simp [tr1, PBCPTrace.push]; omega,
        fun j hj => (r.2.2.2.1 j (by simp [tr1, PBCPTrace.push]; omega)).trans (tr.push_getD_lt _ _ hj), ?_⟩
      rw [r.2.2.2.2]
      have hi0_eq : tr1.run.getD i0 (.zero n) = .zero n := tr.push_getD_last .axiomZero rfl
      rw [hi0_eq]
      refine cpLineq_ext (fun u => ?_) ?_
      · dsimp only [CPLineq.zero]
        simp only [List.mem_finRange, ↓reduceIte, clauseToCPLineq_coeffs_mult]
        by_cases huv : u = v₀
        · subst huv; simp [wP, wN]; omega
        · simp [wP, wN, huv]
      · dsimp only [CPLineq.zero]
        rw [clauseToCPLineq_rhs_mult]
        have hsum : intSum (List.finRange n) (fun u => (wN u : Int)) + 1 =
            intSum (List.finRange n) (fun u => (negMult c u : Int)) := by
          have h1 : (1 : Int) = intSum (List.finRange n) (fun u => if u = v₀ then (1 : Int) else 0) := by
            rw [intSum_single_of_nodup_loc (List.nodup_finRange n) (List.mem_finRange v₀)
              (fun u _ hne => ite_eq_right hne)]; simp
          rw [h1, ← intSum_add]
          refine intSum_congr fun u _ => ?_
          by_cases huv : u = v₀
          · subst huv; simp [wN]; omega
          · simp [wN, huv]
        omega
    · have hnt : ∀ v : Fin n, ¬(⟨v, true⟩ ∈ c ∧ ⟨v, false⟩ ∈ c) := fun v hv => ht (by
        simp only [isTautClause, List.any_eq_true, decide_eq_true_eq]; exact ⟨v, List.mem_finRange v, hv⟩)
      let wP : Fin n → Nat := fun u => posMult c u - 1
      let wN : Fin n → Nat := fun u => negMult c u - 1
      let r := tr.addLitList ic hic wP wN (List.finRange n) (List.nodup_finRange n)
      refine ⟨r.1.1, r.1.2, r.2.1, by rw [r.2.2.1]; omega, by rw [r.2.2.1]; simp, r.2.2.2.1, ?_⟩
      rw [r.2.2.2.2, hceq]
      simp only [canonClauseIneq, ht, Bool.false_eq_true, ↓reduceIte]
      refine cpLineq_ext (fun u => ?_) ?_
      · simp only [List.mem_finRange, ↓reduceIte, clauseToCPLineq_coeffs_mult]
        by_cases hp : ⟨u, true⟩ ∈ c
        · have hn : ⟨u, false⟩ ∉ c := fun h => hnt u ⟨hp, h⟩
          have hpp : 0 < posMult c u := (posMult_pos_iff c u).mpr hp
          have hnp0 : negMult c u = 0 := by by_contra hne; exact hn ((negMult_pos_iff c u).mp (by omega))
          simp [hp, hnp0, wP, wN]; omega
        · have hpp0 : posMult c u = 0 := by by_contra hne; exact hp ((posMult_pos_iff c u).mp (by omega))
          by_cases hn : ⟨u, false⟩ ∈ c
          · have hnp : 0 < negMult c u := (negMult_pos_iff c u).mpr hn
            simp [hp, hn, hpp0, wP, wN]; omega
          · have hnp0 : negMult c u = 0 := by by_contra hne; exact hn ((negMult_pos_iff c u).mp (by omega))
            simp [hp, hn, hpp0, hnp0, wP, wN]
      · dsimp only; rw [clauseToCPLineq_rhs_mult]
        have hsum : intSum (List.finRange n) (fun u => if ⟨u, false⟩ ∈ c then (1 : Int) else 0) +
            intSum (List.finRange n) (fun u => (wN u : Int)) =
            intSum (List.finRange n) (fun u => (negMult c u : Int)) := by
          rw [← intSum_add]; refine intSum_congr fun u _ => ?_
          by_cases hn : ⟨u, false⟩ ∈ c
          · have hnp : 0 < negMult c u := (negMult_pos_iff c u).mpr hn
            simp [hn, wN]; omega
          · have hnp0 : negMult c u = 0 := by by_contra hne; exact hn ((negMult_pos_iff c u).mp (by omega))
            simp [hn, hnp0, wN]
        omega
  -- Run all `d.steps`
  have hrunSteps : ∀ (ss : List (DAGResStep n)) (prev : List (Clause n))
      (tr : PBCPTrace prem) (idxMap : List Nat),
      idxMap.length = prev.length →
      (∀ j < prev.length, idxMap.getD j 0 < tr.steps.length ∧
        tr.run.getD (idxMap.getD j 0) (.zero n) = canonClauseIneq (prev.getD j [])) →
      dagStepsValid F prev ss = true →
      ∃ (tr' : PBCPTrace prem) (idxMap' : List Nat),
        idxMap'.length = prev.length + ss.length ∧
        tr'.steps.length ≤ tr.steps.length + ss.length * (6 * n + 4) ∧
        ∀ j < prev.length + ss.length,
          idxMap'.getD j 0 < tr'.steps.length ∧
          tr'.run.getD (idxMap'.getD j 0) (.zero n) =
            canonClauseIneq ((prev ++ ss.map DAGResStep.clause).getD j []) := by
    intro ss; induction ss with
    | nil =>
        intro prev tr idxMap hlen hinv _
        exact ⟨tr, idxMap, by simpa using hlen, by simp, fun j hj => by simpa using hinv j (by simpa using hj)⟩
    | cons s sr ih =>
        intro prev tr idxMap hlen hinv hv
        simp only [dagStepsValid, Bool.and_eq_true] at hv
        obtain ⟨tr1, i1, hi1, hge1, hsz1, hpres1, heq1⟩ := hstep prev tr idxMap hlen hinv s hv.1
        have hinv1 : ∀ j < (prev ++ [s.clause]).length,
            (idxMap ++ [i1]).getD j 0 < tr1.steps.length ∧
            tr1.run.getD ((idxMap ++ [i1]).getD j 0) (.zero n) =
              canonClauseIneq ((prev ++ [s.clause]).getD j []) := by
          intro j hj
          rw [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < prev.length
          · have hltm : j < idxMap.length := hlen ▸ hlt
            have hm1 : (idxMap ++ [i1]).getD j 0 = idxMap.getD j 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hltm, ← List.getD_eq_getElem?_getD]
            have hm2 : (prev ++ [s.clause]).getD j [] = prev.getD j [] := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
            rw [hm1, hm2]
            have h0 := hinv j hlt
            exact ⟨by omega, (hpres1 _ h0.1).trans h0.2⟩
          · have heqj : j = prev.length := by omega
            subst heqj
            have hm1 : (idxMap ++ [i1]).getD prev.length 0 = i1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
                hlen, Nat.sub_self, List.getElem?_cons_zero]; rfl
            have hm2 : (prev ++ [s.clause]).getD prev.length [] = s.clause := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem?_cons_zero]; rfl
            rw [hm1, hm2]; exact ⟨hi1, heq1⟩
        obtain ⟨tr2, idxMap2, hlen2, hsz2, hinv2⟩ :=
          ih (prev ++ [s.clause]) tr1 (idxMap ++ [i1]) (by simp [hlen]) hinv1 hv.2
        refine ⟨tr2, idxMap2, by rw [hlen2]; simp; omega,
          by rw [List.length_cons]; nlinarith, ?_⟩
        intro j hj
        have hj' : j < (prev ++ [s.clause]).length + sr.length := by
          rw [List.length_append, List.length_singleton]; rw [List.length_cons] at hj; omega
        have h2 := hinv2 j hj'
        simpa only [List.map_cons, List.append_assoc, List.singleton_append] using h2
  obtain ⟨trBase, idxMap, hlenM, hszM, hinvM⟩ :=
    hrunSteps d.steps [] ⟨[], rfl⟩ [] rfl (fun _ h => by simp at h) d.valid
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at hlenM hszM hinvM
  -- Convert each target clause in `G` from `canonClauseIneq` to `clauseToCPLineq`
  have hfin : ∀ (m : Nat) (hm : m ≤ G.length),
      ∃ (tr : PBCPTrace prem) (tgts : List Nat),
        tgts.length = m ∧
        trBase.steps.length ≤ tr.steps.length ∧
        tr.steps.length ≤ trBase.steps.length + m * (6 * n + 1) ∧
        (∀ j < trBase.steps.length, tr.run.getD j (.zero n) = trBase.run.getD j (.zero n)) ∧
        ∀ k < m, tgts.getD k 0 < tr.steps.length ∧
          tr.run.getD (tgts.getD k 0) (.zero n) = clauseToCPLineq (G.getD k []) := by
    intro m; induction m with
    | zero => intro _; exact ⟨trBase, [], rfl, Nat.le_refl _, by simp, fun _ _ => rfl, fun _ h => by omega⟩
    | succ m' ih =>
        intro hm
        obtain ⟨tr1, tgts1, hlen1, hge1, hsz1, hpres1, hok1⟩ := ih (by omega)
        have hokm := d.targets_ok m' (by omega)
        have hm_lt : d.targets.getD m' 0 < d.steps.length := hokm.1
        have hbm := hinvM (d.targets.getD m' 0) hm_lt
        have heq_m : tr1.run.getD (idxMap.getD (d.targets.getD m' 0) 0) (.zero n) =
            canonClauseIneq (G.getD m' []) := by
          rw [hpres1 _ hbm.1, hbm.2]
          have hgget : G.getD m' [] = G[m']'(by omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
          rw [hgget]; exact congrArg canonClauseIneq hokm.2
        obtain ⟨tr2, ic, hic, hge2, hsz2, hpres2, heqc⟩ :=
          htoClause tr1 (idxMap.getD (d.targets.getD m' 0) 0) (by omega) (G.getD m' []) heq_m
        refine ⟨tr2, tgts1 ++ [ic], by simp [hlen1], by omega, by nlinarith,
          fun j hj => (hpres2 j (by omega)).trans (hpres1 j hj), ?_⟩
        intro k hk
        by_cases hlt : k < m'
        · have hk1 : (tgts1 ++ [ic]).getD k 0 = tgts1.getD k 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
          rw [hk1]
          have h1 := hok1 k hlt
          exact ⟨by omega, (hpres2 _ h1.1).trans h1.2⟩
        · have heqk : k = m' := by omega
          subst heqk
          have hk2 : (tgts1 ++ [ic]).getD k 0 = ic := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              hlen1, Nat.sub_self, List.getElem?_cons_zero]; rfl
          rw [hk2]; exact ⟨hic, heqc⟩
  obtain ⟨trFinal, tgtsFinal, hlenF, _, hszF, _, hokF⟩ := hfin G.length (Nat.le_refl _)
  refine ⟨⟨trFinal.steps, trFinal.valid, tgtsFinal, by simp [cnfToPB, hlenF], fun k hk => ?_⟩,
    by nlinarith⟩
  have hk' : k < G.length := by simpa [cnfToPB] using hk
  refine ⟨(hokF k hk').1, ?_⟩
  let xs := cnfToPB G
  have hget : xs[k]'hk = clauseToCPLineq (G.getD k []) := by
    have hgget : G.getD k [] = G[k]'hk' := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']; rfl
    rw [hgget]; simp [xs, cnfToPB]
  exact (hokF k hk').2.trans hget.symm


/-! ### Cut-Elimination (`cpDerivCompose`), Preorder Proof, & Compact Adder-Block Compiler -/

/-- Project a single target constraint out of a multi-output `CPDeriv` without copying steps. -/
def cpDerivProj {n : Nat} {F G : PBFormula n} (d : CPDeriv F G) (k : Nat) (hk : k < G.length) :
    CPDeriv F [G[k]'hk] where
  steps := d.steps
  valid := d.valid
  targets := [d.targets.getD k 0]
  targets_len := rfl
  targets_ok := fun j hj => by
    have hj0 : j = 0 := by simp at hj; exact hj
    subst hj0
    have hok := d.targets_ok k hk
    exact ⟨hok.1, hok.2⟩

/-- **Cut-Elimination for `CPDeriv` (`cpDerivCompose`):**
composes `d₁ : CPDeriv F G` and `d₂ : CPDeriv G H` into `CPDeriv F H` of exact length
`d₁.steps.length + d₂.steps.length` by replacing `.axiomPremise idx` with `.scale 1 (d₁.targets[idx])`. -/
def cpDerivCompose {n : Nat} {F G H : PBFormula n} (d₁ : CPDeriv F G) (d₂ : CPDeriv G H) :
    CPDeriv F H :=
  let m := d₁.steps.length
  let trStep : PBCPStep n → PBCPStep n
    | .axiomPremise idx => .scale 1 (d₁.targets.getD idx 0)
    | .axiomNonneg v => .axiomNonneg v
    | .axiomUpper v => .axiomUpper v
    | .axiomZero => .axiomZero
    | .add i j => .add (i + m) (j + m)
    | .scale k i => .scale k (i + m)
    | .div d i => .div d (i + m)
  let base := pbCPRun F [] d₁.steps
  have hbase_len : base.length = m := by dsimp only [base, m]; rw [pbCPRun_length, List.length_nil, Nat.zero_add]
  have hscale1 : ∀ X : CPLineq n, X.scale 1 = X := fun X =>
    cpLineq_ext (fun _ => by simp [CPLineq.scale]) (by simp [CPLineq.scale])
  have hgo : ∀ (ss : List (PBCPStep n)) (prev : List (CPLineq n)),
      pbCPStepsValid G prev ss = true →
      pbCPStepsValid F (base ++ prev) (ss.map trStep) = true ∧
      pbCPRun F (base ++ prev) (ss.map trStep) = base ++ pbCPRun G prev ss := by
    intro ss; induction ss with
    | nil => intro _ _; exact ⟨rfl, rfl⟩
    | cons s sr ih =>
        intro prev hv
        simp only [pbCPStepsValid, Bool.and_eq_true] at hv
        have hget : ∀ j, (base ++ prev).getD (j + m) (.zero n) = prev.getD j (.zero n) := fun j => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hbase_len,
            Nat.add_sub_cancel, ← List.getD_eq_getElem?_getD]
        have hs : (trStep s).isValid F (base ++ prev) = true ∧
            (trStep s).ineq F (base ++ prev) = s.ineq G prev := by
          cases s with
          | axiomPremise idx =>
              have hidx : idx < G.length := of_decide_eq_true hv.1
              have hok := d₁.targets_ok idx hidx
              have hok1 : d₁.targets[idx]?.getD 0 < d₁.steps.length := by
                rw [← List.getD_eq_getElem?_getD]; exact hok.1
              refine ⟨by simp [trStep, PBCPStep.isValid, hbase_len]; omega, ?_⟩
              dsimp only [trStep, PBCPStep.ineq]
              rw [hscale1, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
                ← List.getD_eq_getElem?_getD, hok.2, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hidx]; rfl
          | axiomNonneg v => exact ⟨rfl, rfl⟩
          | axiomUpper v => exact ⟨rfl, rfl⟩
          | axiomZero => exact ⟨rfl, rfl⟩
          | add i j =>
              simp only [PBCPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
              exact ⟨by simp [trStep, PBCPStep.isValid, hbase_len]; omega,
                by dsimp only [trStep, PBCPStep.ineq]; rw [hget, hget]⟩
          | scale k i =>
              have hi : i < prev.length := of_decide_eq_true hv.1
              exact ⟨by simp [trStep, PBCPStep.isValid, hbase_len]; omega,
                by dsimp only [trStep, PBCPStep.ineq]; rw [hget]⟩
          | div d i =>
              simp only [PBCPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                beq_iff_eq] at hv
              refine ⟨?_, by dsimp only [trStep, PBCPStep.ineq]; rw [hget]⟩
              simp only [trStep, PBCPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                beq_iff_eq, List.length_append, hbase_len, hget]
              exact ⟨⟨by omega, hv.1.1.2⟩, hv.1.2⟩
        have hnext := ih (prev ++ [s.ineq G prev]) hv.2
        simp only [List.map_cons, pbCPStepsValid, pbCPRun, Bool.and_eq_true, hs.1, hs.2, List.append_assoc]
        exact ⟨⟨trivial, hnext.1⟩, hnext.2⟩
  have hmain : pbCPStepsValid F base (d₂.steps.map trStep) = true ∧
      pbCPRun F base (d₂.steps.map trStep) = base ++ pbCPRun G [] d₂.steps := by
    simpa only [List.append_nil] using hgo d₂.steps [] d₂.valid
  { steps := d₁.steps ++ d₂.steps.map trStep
    valid := by rw [pbCPStepsValid_append, d₁.valid, Bool.true_and]; exact hmain.1
    targets := d₂.targets.map (· + m)
    targets_len := by simp [d₂.targets_len]
    targets_ok := fun k hk => by
      have hok := d₂.targets_ok k hk
      have htg : (d₂.targets.map (· + m)).getD k 0 = d₂.targets.getD k 0 + m := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by rw [d₂.targets_len]; exact hk), Option.map_some, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [d₂.targets_len]; exact hk)]; rfl
      refine ⟨by rw [htg, List.length_append, List.length_map]; have := hok.1; dsimp only [m]; omega, ?_⟩
      rw [htg, pbCPRun_append, hmain.2, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hbase_len, Nat.add_sub_cancel,
        ← List.getD_eq_getElem?_getD]
      exact hok.2 }

/-- Exact step-length additivity of `cpDerivCompose`. -/
theorem cpDerivCompose_steps_length {n : Nat} {F G H : PBFormula n}
    (d₁ : CPDeriv F G) (d₂ : CPDeriv G H) :
    (cpDerivCompose d₁ d₂).steps.length = d₁.steps.length + d₂.steps.length := by
  simp [cpDerivCompose]

/-- Append an entire list `Gs` of derived constraints via `DomStep.implicational`, preserving
`IsWeakLinear` and keeping `core` and the preorder unchanged. -/
theorem linDom_implicational_list {N : Nat} (cfg : DomConfig N) (Gs : PBFormula N)
    (d : CPDeriv (cfg.core ++ cfg.derived) Gs) :
    ∃ (Dnew : PBFormula N) (ch : DomChain cfg { cfg with derived := Dnew ++ cfg.derived }),
      ch.IsWeakLinear ∧ (∀ C ∈ Gs, C ∈ Dnew) ∧ (∀ C ∈ Dnew, C ∈ Gs) ∧
      Dnew.length = Gs.length ∧ ch.size ≤ Gs.length * (d.steps.length + 3) + 1 := by
  have hgo : ∀ (m : Nat) (hm : m ≤ Gs.length),
      ∃ (Dadd : PBFormula N) (ch : DomChain cfg { cfg with derived := Dadd ++ cfg.derived }),
        ch.IsWeakLinear ∧ (∀ k (hk : k < m), Gs[k]'(by omega) ∈ Dadd) ∧
        (∀ C ∈ Dadd, C ∈ Gs) ∧ Dadd.length = m ∧ ch.size ≤ m * (d.steps.length + 3) + 1 := by
    intro m; induction m with
    | zero =>
        intro _
        exact ⟨[], .nil _, trivial, (fun _ h => by omega), (fun _ h => by cases h), rfl,
          by simp [DomChain.size]⟩
    | succ m' ih =>
        intro hm
        obtain ⟨D1, ch1, hwl1, hmem1, hsub1, hlen1, hsz1⟩ := ih (by omega)
        let C := Gs[m']'(by omega)
        let dC : CPDeriv (cfg.core ++ (D1 ++ cfg.derived)) [C] :=
          cpDerivWeakenSub (fun X hX => by
            rcases List.mem_append.mp hX with h1 | h2
            · exact List.mem_append.mpr (Or.inl h1)
            · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr h2))))
            (cpDerivProj d m' (by omega))
        let st : DomStep { cfg with derived := D1 ++ cfg.derived }
            { cfg with derived := C :: (D1 ++ cfg.derived) } :=
          DomStep.implicational { cfg with derived := D1 ++ cfg.derived } C dC
        have hwl_app : ∀ {c₁ c₂ c₃ : DomConfig N} (p₁ : DomChain c₁ c₂) (p₂ : DomChain c₂ c₃),
            p₁.IsWeakLinear → p₂.IsWeakLinear → (p₁.append p₂).IsWeakLinear := by
          intro _ _ _ p₁; induction p₁ with
          | nil _ => intro _ _ h2; exact h2
          | cons _ _ ihr => intro p₂ h1 h2; exact ⟨h1.1, ihr p₂ h1.2 h2⟩
        refine ⟨C :: D1, ch1.append (.cons st (.nil _)),
          hwl_app ch1 (.cons st (.nil _)) hwl1 ⟨trivial, trivial⟩, ?_, ?_,
          by simp [hlen1], ?_⟩
        · intro k hk
          by_cases hlt : k < m'
          · exact List.mem_cons_of_mem C (hmem1 k hlt)
          · have heqk : k = m' := by omega
            subst heqk; exact List.mem_cons_self
        · intro X hX
          rcases List.mem_cons.mp hX with rfl | hrest
          · exact List.getElem_mem (by omega)
          · exact hsub1 X hrest
        · have h1 := DomChain.append_size ch1 (.cons st (.nil _))
          have h2 : (DomChain.cons st (.nil _)).size = d.steps.length + 3 := by
            dsimp only [DomChain.size, DomStep.size, st, CPDeriv.size, dC, cpDerivWeakenSub,
              CPDeriv.remap, cpDerivProj]
            rw [List.length_map]
          have hmul : (m' + 1) * (d.steps.length + 3) =
              m' * (d.steps.length + 3) + (d.steps.length + 3) := by ring
          omega
  obtain ⟨Dnew, ch, hwl, hmem, hsub, hlen, hsz⟩ := hgo Gs.length (Nat.le_refl _)
  refine ⟨Dnew, ch, hwl, fun C hC => ?_, hsub, hlen, hsz⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hC
  exact hmem k hk

/-- Evaluate `instantiateLineq` on `f.leLineq` for positive-literal maps. -/
theorem instantiate_leLineq_pos {k N : Nat} (f : LinearOrderSpec k)
    (lhs rhs : Fin k → Fin N) :
    instantiateLineq (fun i => .ofLit ⟨lhs i, true⟩) (fun i => .ofLit ⟨rhs i, true⟩) f.leLineq =
      { coeffs := fun u =>
          intSum (List.finRange k) (fun i =>
            (if rhs i == u then (f.weights i : Int) else 0) -
            (if lhs i == u then (f.weights i : Int) else 0))
        rhs := 0 } := by
  refine cpLineq_ext (fun u => ?_) ?_
  · dsimp only [instantiateLineq, LinearOrderSpec.leLineq]
    rw [finRange_split_loc k k, intSum_append, intSum_map, intSum_map, ← intSum_add]
    refine intSum_congr fun i _ => ?_
    have hge : ¬(k + i.val < k) := by omega
    simp only [Fin.val_castAdd, Fin.val_natAdd, i.isLt, hge, ↓reduceDIte, ↓reduceIte,
      Nat.add_sub_cancel_left, Fin.eta]
    split_ifs <;> omega
  · dsimp only [instantiateLineq, LinearOrderSpec.leLineq]
    have h0 : intSum (List.finRange (k + k)) (fun i =>
        match (if h : i.val < k then SubstTarget.ofLit ⟨lhs ⟨i.val, h⟩, true⟩
          else SubstTarget.ofLit ⟨rhs ⟨i.val - k, by omega⟩, true⟩) with
        | .ofLit l => if l.sign then 0 else
            (if h : i.val < k then -(f.weights ⟨i.val, h⟩ : Int) else (f.weights ⟨i.val - k, by omega⟩ : Int))
        | .ofBool true =>
            (if h : i.val < k then -(f.weights ⟨i.val, h⟩ : Int) else (f.weights ⟨i.val - k, by omega⟩ : Int))
        | .ofBool false => 0) = 0 :=
      intSum_zero_of_all_loc fun i _ => by by_cases h : i.val < k <;> simp [h]
    exact (congrArg (0 - ·) h0).trans rfl

end PNP.PseudoBooleanCPCompilerCore
