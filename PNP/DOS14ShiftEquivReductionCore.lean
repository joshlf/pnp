/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DOS14TaylorShiftKernelCore
import PNP.VSBRDepthReductionCore
import PNP.SchwartzZippelAndPITCore
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Rat.Cast.Order

/-!
# Polynomial Shift-Equivalence Reductions, AD, & Repaired Algorithm 1 (`DOS14` §1–§4)

This module formalizes the algorithmic reductions and circuit constructions of Zeev Dvir, Rafael
Oliveira, and Amir Shpilka, *"Testing Equivalence of Polynomials under Shifts"*
(`ECCC TR14-003` Rev. 2, `https://eccc.weizmann.ac.il/report/2014/003/`,
`https://arxiv.org/abs/1401.3714`, `https://doi.org/10.1007/978-3-662-43948-7_35`):

1. **Computable Verified Linear System Solver (`Section 1`):**
   - Implements `solveLinearSystem` by exact Gaussian elimination over any `[Field F] [DecidableEq F]`
     and proves `solveLinearSystem_spec` (soundness and completeness).
2. **Homogeneous Component Extraction & Black-Box Linear Systems (`Section 2`, `Lem 2.1`, `Lem 2.4`):**
   - Implements computable univariate Lagrange interpolation (`interpCoeff`) over any injective
     degree-`D + 1` node grid, proving `bbHomogEval_spec` (`Lemma 2.1`), `bbDirDerivHomogEval_spec`
     (combining `Lemma 2.1` and `Observation 3.6`), and `bbHittingSetSolve_spec` (`Lemma 2.4`).
3. **White-Box & Randomized Linear System Solvers (`Section 3`, `Lem 2.2`, `Lem 2.3`, `Lem 2.5`):**
   - Implements deterministic PIT-guided nonzero witness search `wbFindNonzeroPoint` (`Lemma 2.2`),
     counterexample-guided Schur/nullspace solver `wbSchurSolve` (`Lemma 2.3`, `≤ n + 2` rounds via
     `Module.finrank` kernel drops), and amplified randomized solver `randSchurSolve` (`Lemma 2.5`,
     using `O(d log(d/ε))` independent repetitions per check whenever `|F| ≥ d + 1`).
4. **Inline Forward-Mode AD & Strassen Homogenization (`Section 4`, `Thm 3.7`, `Cor 3.8`):**
   - Replaces Baur–Strassen (`[BS83]`) with inline dual-number forward-mode algorithmic
     differentiation `dirDerivAlgCircuit` (`numGates ≤ 3 + 4 * C.numGates`, `formalDegree ≤ C.formalDegree`)
     over any commutative ring, plus `strassenHomogCircuit` (`Theorem 3.7`) and
     `higherDirDerivAlgCircuit` (`Corollary 3.8`).
5. **Repaired Algorithm 1 (`Section 5`, `Thm 1.5`, `Thm 1.6`, `[DOS14-E1..E4]`):**
   - Implements degree-`D`-parameterized `dos14BlackBoxSET`, `dos14WhiteBoxSET`, and
     `dos14RandomizedSET`, proves bidirectional symmetry `a ∈ shiftCoset f g ↔ -a ∈ shiftCoset g f`
     and `Option (Fin n → F)` completeness (`some 0` allowed when `f = g`), proves `Theorem 1.5`
     (both white-box `WhiteBoxPIT` and black-box `ExplicitHSG`), and proves two-sided error bounds
     for `Theorem 1.6`.
-/

set_option autoImplicit false

namespace PNP.DOS14ShiftEquivReductionCore

open scoped BigOperators
open PNP.AlgebraicNisanWigdersonHSG
open PNP.DOS14TaylorShiftKernelCore
open PNP.IdealProofSystem
open PNP.VSBRDepthReduction
open PNP.SchwartzZippelPIT

/-! ## Section 1: Computable Verified Linear System Solver -/

section LinearSolver

/-- Dot product of a coefficient row `row` with a variable assignment `a` over `Fin n → R`. -/
def dotRow {R : Type} [CommSemiring R] {n : Nat} (row a : Fin n → R) : R :=
  ∑ j : Fin n, row j * a j

/-- `dotRow row 0` equals `0`. -/
@[simp] theorem dotRow_zero {R : Type} [CommSemiring R] {n : Nat} (row : Fin n → R) :
    dotRow row 0 = 0 := by
  simp [dotRow]

/-- `dotRow` distributes over vector subtraction `a - b`. -/
theorem dotRow_sub {R : Type} [CommRing R] {n : Nat} (row a b : Fin n → R) :
    dotRow row (a - b) = dotRow row a - dotRow row b := by
  unfold dotRow
  simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Splitting `dotRow` along `Fin.cons a0 tail` separates coordinate `0` from the tail. -/
theorem dotRow_succ {R : Type} [CommSemiring R] {n : Nat} (row : Fin (n + 1) → R)
    (a0 : R) (tail : Fin n → R) :
    dotRow row (Fin.cons a0 tail) = row 0 * a0 + dotRow (fun j => row j.succ) tail := by
  unfold dotRow
  rw [Fin.sum_univ_succ]
  simp

/-- Computable Gaussian-elimination solver returning `some a` solving all equations
`dotRow e.1 a = e.2`, or `none` if the linear system is inconsistent. -/
def solveLinearSystem {F : Type} [Field F] [DecidableEq F] :
    (n : Nat) → List ((Fin n → F) × F) → Option (Fin n → F)
  | 0, eqns =>
      if eqns.all (fun e => decide (e.2 = 0)) then some Fin.elim0 else none
  | n + 1, eqns =>
      match eqns.find? (fun e => decide (e.1 0 ≠ 0)) with
      | none =>
          let eqns' := eqns.map fun e => (fun j : Fin n => e.1 j.succ, e.2)
          match solveLinearSystem n eqns' with
          | none => none
          | some tail => some (Fin.cons 0 tail)
      | some piv =>
          let eqns' := eqns.map fun e =>
            (fun j : Fin n => e.1 j.succ - (e.1 0 / piv.1 0) * piv.1 j.succ,
              e.2 - (e.1 0 / piv.1 0) * piv.2)
          match solveLinearSystem n eqns' with
          | none => none
          | some tail =>
              let a0 := (piv.2 - dotRow (fun j : Fin n => piv.1 j.succ) tail) / piv.1 0
              some (Fin.cons a0 tail)

/-- Soundness and completeness of `solveLinearSystem` over any decidable field `F`. -/
theorem solveLinearSystem_spec {F : Type} [Field F] [DecidableEq F] :
    ∀ (n : Nat) (eqns : List ((Fin n → F) × F)),
      (∀ a, solveLinearSystem n eqns = some a → ∀ e ∈ eqns, dotRow e.1 a = e.2) ∧
      (solveLinearSystem n eqns = none → ¬ ∃ a, ∀ e ∈ eqns, dotRow e.1 a = e.2)
  | 0, eqns => by
      simp only [solveLinearSystem]
      by_cases hall : eqns.all (fun e => decide (e.2 = 0))
      · simp only [hall, ↓reduceIte]
        refine ⟨fun a ha e he => ?_, fun hnone => by cases hnone⟩
        have ha0 := (Option.some.inj ha).symm; subst ha0
        simp [dotRow, decide_eq_true_eq.mp ((List.all_eq_true.mp hall) e he)]
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        exact ⟨(fun _ h => by cases h), fun _ ⟨a, ha⟩ => hall (List.all_eq_true.mpr fun e he =>
          decide_eq_true_eq.mpr (by simpa [dotRow] using (ha e he).symm))⟩
  | n + 1, eqns => by
      unfold solveLinearSystem
      cases hpiv : eqns.find? (fun e => decide (e.1 0 ≠ 0)) with
      | none =>
          dsimp only
          have h0_zero : ∀ e ∈ eqns, e.1 0 = 0 := fun e he => by
            by_contra hne; have hf := List.find?_eq_none.mp hpiv e he; simp [hne] at hf
          have ih := solveLinearSystem_spec n (eqns.map fun e => (fun j : Fin n => e.1 j.succ, e.2))
          cases hrec : solveLinearSystem n (eqns.map fun e => (fun j : Fin n => e.1 j.succ, e.2)) with
          | none =>
              dsimp only; refine ⟨(fun _ hs => by cases hs), fun _ ⟨a, ha⟩ => ?_⟩
              refine ih.2 hrec ⟨fun j => a j.succ, fun e' he' => ?_⟩
              obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'; have hs := ha e he
              unfold dotRow at hs ⊢; rwa [Fin.sum_univ_succ, h0_zero e he, zero_mul, zero_add] at hs
          | some tail =>
              dsimp only; refine ⟨fun a ha e he => ?_, fun hnone => by cases hnone⟩
              rw [← Option.some.inj ha, dotRow_succ, h0_zero e he, zero_mul, zero_add]
              exact ih.1 tail hrec _ (List.mem_map.mpr ⟨e, he, rfl⟩)
      | some piv =>
          dsimp only
          have hpiv_mem : piv ∈ eqns := List.mem_of_find?_eq_some hpiv
          have hpiv_ne : piv.1 0 ≠ 0 := by simpa [decide_eq_true_eq] using List.find?_some hpiv
          have ih := solveLinearSystem_spec n (eqns.map fun e =>
            (fun j : Fin n => e.1 j.succ - (e.1 0 / piv.1 0) * piv.1 j.succ, e.2 - (e.1 0 / piv.1 0) * piv.2))
          have hcomb : ∀ (e : (Fin (n + 1) → F) × F) (tail : Fin n → F),
              dotRow (fun j : Fin n => e.1 j.succ - (e.1 0 / piv.1 0) * piv.1 j.succ) tail =
              dotRow (fun j => e.1 j.succ) tail -
                (e.1 0 / piv.1 0) * dotRow (fun j => piv.1 j.succ) tail := fun e tail => by
            unfold dotRow; simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
          cases hrec : solveLinearSystem n (eqns.map fun e =>
              (fun j : Fin n => e.1 j.succ - (e.1 0 / piv.1 0) * piv.1 j.succ, e.2 - (e.1 0 / piv.1 0) * piv.2)) with
          | none =>
              dsimp only; refine ⟨(fun _ hs => by cases hs), fun _ ⟨a, ha⟩ => ?_⟩
              refine ih.2 hrec ⟨fun j => a j.succ, fun e' he' => ?_⟩
              obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'; dsimp only; rw [hcomb]
              have heq1 := ha e he; have heq2 := ha piv hpiv_mem
              unfold dotRow at heq1 heq2 ⊢; rw [Fin.sum_univ_succ] at heq1 heq2
              calc (∑ j : Fin n, e.1 j.succ * a j.succ) - (e.1 0 / piv.1 0) * ∑ j : Fin n, piv.1 j.succ * a j.succ
                  = (e.2 - e.1 0 * a 0) - (e.1 0 / piv.1 0) * (piv.2 - piv.1 0 * a 0) := by rw [← heq1, ← heq2]; ring
                _ = e.2 - (e.1 0 / piv.1 0) * piv.2 := by field_simp [hpiv_ne]; ring
          | some tail =>
              dsimp only; refine ⟨fun a ha e he => ?_, fun hnone => by cases hnone⟩
              rw [← Option.some.inj ha, dotRow_succ]
              have hrec_e := ih.1 tail hrec _ (List.mem_map.mpr ⟨e, he, rfl⟩)
              dsimp only at hrec_e; rw [hcomb] at hrec_e
              calc e.1 0 * ((piv.2 - dotRow (fun j => piv.1 j.succ) tail) / piv.1 0) +
                    dotRow (fun j => e.1 j.succ) tail
                  = e.1 0 * ((piv.2 - dotRow (fun j => piv.1 j.succ) tail) / piv.1 0) +
                      ((e.2 - (e.1 0 / piv.1 0) * piv.2) +
                        (e.1 0 / piv.1 0) * dotRow (fun j => piv.1 j.succ) tail) := by rw [← hrec_e]; ring
                _ = e.2 := by field_simp [hpiv_ne]; ring

end LinearSolver

/-! ## Section 2: Lagrange Interpolation & Black-Box Component Extraction (`Lem 2.1`, `Lem 2.4`) -/

section LagrangeAndBlackBox

/-- Canonical degree-`D + 1` integer-cast node grid `0, 1, ..., D` in a semiring `F`. -/
def natCastNodes (F : Type) [CommSemiring F] (D : Nat) : Fin (D + 1) → F :=
  fun j => (j.val : F)

/-- Under `CharZero F ∨ D < ringChar F`, `natCastNodes F D` is injective (`|T| = D + 1`). -/
theorem natCastNodes_inj_of_charGuard {F : Type} [Field F] {D : Nat}
    (hchar : CharZero F ∨ D < ringChar F) :
    Function.Injective (natCastNodes F D) := by
  intro i j hij
  exact Fin.ext (natCast_inj_of_charGuard hchar (Nat.lt_succ_iff.mp i.isLt)
    (Nat.lt_succ_iff.mp j.isLt) hij)

private def listPolyAdd {F : Type} [Add F] : List F → List F → List F
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: listPolyAdd p q

private def listPolyMulLin {F : Type} [CommRing F] (c a : F) (p : List F) : List F :=
  listPolyAdd (0 :: p.map (fun x => c * x)) (p.map (fun x => -(c * a) * x))

private def computableLagrangeCoeffs {F : Type} [Field F] [DecidableEq F] {D : Nat}
    (nodes : Fin (D + 1) → F) (j : Fin (D + 1)) : List F :=
  ((List.finRange (D + 1)).filter (fun l => decide (l ≠ j))).foldl
    (fun p l => listPolyMulLin ((nodes j - nodes l)⁻¹) (nodes l) p) [1]

/-- Computable Lagrange coefficient for extracting coefficient `k` from evaluations on `nodes`. -/
def interpCoeff {F : Type} [Field F] [DecidableEq F] {D : Nat}
    (nodes : Fin (D + 1) → F) (k : Nat) (j : Fin (D + 1)) : F :=
  (computableLagrangeCoeffs nodes j).getD k 0

private noncomputable def toUnivPoly {F : Type} [CommRing F] : List F → Polynomial F
  | [] => 0
  | a :: p => Polynomial.C a + Polynomial.X * toUnivPoly p

private theorem toUnivPoly_coeff {F : Type} [CommRing F] :
    ∀ (p : List F) (k : Nat), (toUnivPoly p).coeff k = p.getD k 0
  | [], k => by simp [toUnivPoly]
  | a :: p, 0 => by simp [toUnivPoly]
  | a :: p, k + 1 => by
      simp [toUnivPoly, toUnivPoly_coeff p k, List.getD_eq_getElem?_getD]

private theorem toUnivPoly_add {F : Type} [CommRing F] :
    ∀ (p q : List F), toUnivPoly (listPolyAdd p q) = toUnivPoly p + toUnivPoly q
  | [], q => by simp [listPolyAdd, toUnivPoly]
  | a :: p, [] => by simp [listPolyAdd, toUnivPoly]
  | a :: p, b :: q => by
      simp only [listPolyAdd, toUnivPoly, toUnivPoly_add p q, map_add]
      ring

private theorem toUnivPoly_map {F : Type} [CommRing F] (s : F) :
    ∀ (p : List F), toUnivPoly (p.map (fun x => s * x)) = Polynomial.C s * toUnivPoly p
  | [] => by simp [toUnivPoly]
  | a :: p => by
      simp only [List.map_cons, toUnivPoly, toUnivPoly_map s p, map_mul]
      ring

private theorem toUnivPoly_mulLin {F : Type} [CommRing F] (c a : F) (p : List F) :
    toUnivPoly (listPolyMulLin c a p) =
      Polynomial.C c * (Polynomial.X - Polynomial.C a) * toUnivPoly p := by
  rw [listPolyMulLin, toUnivPoly_add]
  dsimp [toUnivPoly]
  rw [toUnivPoly_map c p, toUnivPoly_map (-(c * a)) p]
  simp only [map_neg, map_mul, map_zero, zero_add]
  ring

private noncomputable def lagrangeBasis {F : Type} [Field F] [DecidableEq F] {D : Nat}
    (nodes : Fin (D + 1) → F) (j : Fin (D + 1)) : Polynomial F :=
  ∏ l ∈ Finset.univ.erase j,
    Polynomial.C ((nodes j - nodes l)⁻¹) * (Polynomial.X - Polynomial.C (nodes l))

private theorem toUnivPoly_computableLagrange {F : Type} [Field F] [DecidableEq F] {D : Nat}
    (nodes : Fin (D + 1) → F) (j : Fin (D + 1)) :
    toUnivPoly (computableLagrangeCoeffs nodes j) = lagrangeBasis nodes j := by
  have hfold : ∀ (ls : List (Fin (D + 1))) (acc : List F),
      toUnivPoly (ls.foldl (fun p l => listPolyMulLin ((nodes j - nodes l)⁻¹) (nodes l) p) acc) =
        toUnivPoly acc *
          (ls.map fun l =>
            Polynomial.C ((nodes j - nodes l)⁻¹) * (Polynomial.X - Polynomial.C (nodes l))).prod := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons l ls ih =>
        intro acc
        simp only [List.foldl_cons, ih, toUnivPoly_mulLin, List.map_cons, List.prod_cons]
        ring
  unfold computableLagrangeCoeffs lagrangeBasis
  rw [hfold, show toUnivPoly ([1] : List F) = 1 from by simp [toUnivPoly], one_mul]
  let ls := (List.finRange (D + 1)).filter (fun l => decide (l ≠ j))
  have hnodup : ls.Nodup := (List.nodup_finRange (D + 1)).filter _
  have hs_eq : (⟨↑ls, hnodup⟩ : Finset (Fin (D + 1))) = Finset.univ.erase j := by
    ext l; simp [ls, Finset.mem_erase]
  have hs_val : (↑ls : Multiset (Fin (D + 1))) = (Finset.univ.erase j).val :=
    congrArg Finset.val hs_eq
  rw [← Multiset.prod_coe, ← Multiset.map_coe, hs_val, ← Finset.prod_eq_multiset_prod]

private theorem lagrangeBasis_natDegree_le {F : Type} [Field F] [DecidableEq F] {D : Nat}
    (nodes : Fin (D + 1) → F) (j : Fin (D + 1)) :
    (lagrangeBasis nodes j).natDegree ≤ D := by
  unfold lagrangeBasis
  have hterm : ∀ l ∈ Finset.univ.erase j,
      (Polynomial.C ((nodes j - nodes l)⁻¹) *
        (Polynomial.X - Polynomial.C (nodes l))).natDegree ≤ 1 := fun l _ =>
    (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le (nodes l))
  calc (∏ l ∈ Finset.univ.erase j,
          Polynomial.C ((nodes j - nodes l)⁻¹) * (Polynomial.X - Polynomial.C (nodes l))).natDegree
      ≤ ∑ l ∈ Finset.univ.erase j,
          (Polynomial.C ((nodes j - nodes l)⁻¹) *
            (Polynomial.X - Polynomial.C (nodes l))).natDegree :=
        Polynomial.natDegree_prod_le (Finset.univ.erase j) fun l =>
          Polynomial.C ((nodes j - nodes l)⁻¹) * (Polynomial.X - Polynomial.C (nodes l))
    _ ≤ ∑ _l ∈ Finset.univ.erase j, 1 := Finset.sum_le_sum (f := fun l =>
          (Polynomial.C ((nodes j - nodes l)⁻¹) *
            (Polynomial.X - Polynomial.C (nodes l))).natDegree) hterm
    _ = (Finset.univ.erase j).card := by simp
    _ = D := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, Nat.add_sub_cancel]

private theorem lagrangeBasis_eval {F : Type} [Field F] [DecidableEq F] {D : Nat}
    {nodes : Fin (D + 1) → F} (hinj : Function.Injective nodes) (i j : Fin (D + 1)) :
    (lagrangeBasis nodes j).eval (nodes i) = if i = j then 1 else 0 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun l hl => ?_
    have hne : l ≠ i := (Finset.mem_erase.mp hl).1
    have hsub : nodes i - nodes l ≠ 0 := sub_ne_zero.mpr (hinj.ne hne.symm)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    exact inv_mul_cancel₀ hsub
  · simp only [hij, ↓reduceIte]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) ?_
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]

private theorem poly_eq_sum_lagrangeBasis {F : Type} [Field F] [DecidableEq F] {D : Nat}
    {nodes : Fin (D + 1) → F} (hinj : Function.Injective nodes)
    {p : Polynomial F} (hp : p.natDegree ≤ D) :
    p = ∑ j : Fin (D + 1), Polynomial.C (p.eval (nodes j)) * lagrangeBasis nodes j := by
  let q := p - ∑ j : Fin (D + 1), Polynomial.C (p.eval (nodes j)) * lagrangeBasis nodes j
  suffices hq : q = 0 from sub_eq_zero.mp hq
  by_contra hqnz
  have hsum_deg : (∑ j : Fin (D + 1),
      Polynomial.C (p.eval (nodes j)) * lagrangeBasis nodes j).natDegree ≤ D := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le D, fun j _ => ?_⟩
    exact (Polynomial.natDegree_C_mul_le _ _).trans (lagrangeBasis_natDegree_le nodes j)
  have hq_deg : q.natDegree ≤ D := (Polynomial.natDegree_sub_le _ _).trans (max_le hp hsum_deg)
  let S : Finset F := Finset.univ.image nodes
  have hS_card : S.card = D + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hsub : S ⊆ q.roots.toFinset := by
    intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqnz).mpr ?_)
    rw [Polynomial.IsRoot.def]
    dsimp [q]
    rw [Polynomial.eval_sub, Polynomial.eval_finsetSum]
    simp_rw [Polynomial.eval_mul, Polynomial.eval_C, lagrangeBasis_eval hinj i]
    simp [sub_self]
  have hle := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le q.roots).trans (Polynomial.card_roots' q))
  rw [hS_card] at hle
  omega

/-- Correctness of computable Lagrange coefficient extraction `interpCoeff`. -/
theorem interpCoeff_spec {F : Type} [Field F] [DecidableEq F] {D : Nat}
    {nodes : Fin (D + 1) → F} (hinj : Function.Injective nodes)
    {p : Polynomial F} (hp : p.natDegree ≤ D) (k : Nat) :
    ∑ j : Fin (D + 1), interpCoeff nodes k j * p.eval (nodes j) = p.coeff k := by
  conv_rhs => rw [poly_eq_sum_lagrangeBasis hinj hp]
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul, mul_comm, ← toUnivPoly_computableLagrange, toUnivPoly_coeff]
  rfl

private theorem eval_smul_of_isHomogeneous {F : Type} [CommSemiring F] {n d : Nat}
    {h : MvPolynomial (Fin n) F} (hh : h.IsHomogeneous d) (t : F) (x : Fin n → F) :
    MvPolynomial.eval (fun v => t * x v) h = t ^ d * MvPolynomial.eval x h := by
  conv_lhs => rw [MvPolynomial.as_sum h]
  conv_rhs => rw [MvPolynomial.as_sum h]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hdeg : ∑ v : Fin n, μ v = d := by
    have hm := hh (MvPolynomial.mem_support_iff.mp hμ)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hm
    simpa using hm
  simp only [MvPolynomial.eval_monomial]
  have hprod : (μ.prod fun v e => (t * x v) ^ e) =
      t ^ d * (μ.prod fun v e => x v ^ e) := by
    unfold Finsupp.prod
    have heq : ∏ v ∈ μ.support, (t * x v) ^ μ v =
        ∏ v ∈ μ.support, (t ^ μ v * x v ^ μ v) :=
      Finset.prod_congr rfl fun v _ => mul_pow t (x v) (μ v)
    rw [heq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ v ∈ μ.support, μ v = d := by
      rw [← hdeg]
      refine Finset.sum_subset (Finset.subset_univ μ.support) fun v _ hv => ?_
      exact Finsupp.notMem_support_iff.mp hv
    rw [hsum]
  rw [hprod]; ring

private noncomputable def scalePoly {F : Type} [CommRing F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (x : Fin n → F) : Polynomial F :=
  ∑ i ∈ Finset.range (f.totalDegree + 1),
    Polynomial.C (MvPolynomial.eval x (MvPolynomial.homogeneousComponent i f)) * Polynomial.X ^ i

private theorem scalePoly_natDegree_le {F : Type} [CommRing F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (x : Fin n → F) :
    (scalePoly f x).natDegree ≤ f.totalDegree := by
  unfold scalePoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i hi => ?_⟩
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_X_pow_le i).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

private theorem scalePoly_eval {F : Type} [CommRing F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (x : Fin n → F) (t : F) :
    (scalePoly f x).eval t = MvPolynomial.eval (fun v => t * x v) f := by
  unfold scalePoly
  rw [Polynomial.eval_finsetSum]
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent f, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous i f), mul_comm]

private theorem scalePoly_coeff {F : Type} [CommRing F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (x : Fin n → F) (k : Nat) :
    (scalePoly f x).coeff k = MvPolynomial.eval x (MvPolynomial.homogeneousComponent k f) := by
  unfold scalePoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ f.totalDegree
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
  · have hlt : f.totalDegree < k := by omega
    rw [MvPolynomial.homogeneousComponent_eq_zero k f hlt, map_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i < k := lt_of_lt_of_le (Finset.mem_range.mp hi) hlt
    simp [Ne.symm (Nat.ne_of_lt hi')]

/-- Black-box extraction of `(H^k f)(x)` (`Lemma 2.1`) from evaluations `eval_f (nodes j • x)`. -/
def bbHomogEval {F : Type} [Field F] [DecidableEq F] {n D : Nat}
    (eval_f : (Fin n → F) → F) (nodes : Fin (D + 1) → F) (k : Nat) (x : Fin n → F) : F :=
  ∑ j : Fin (D + 1), interpCoeff nodes k j * eval_f (fun v => nodes j * x v)

/-- **`Lemma 2.1` (Black-Box Homogeneous Extraction):**
For any `f` of `totalDegree ≤ D` and injective `nodes : Fin (D + 1) → F` (works in any field
with `|F| ≥ D + 1`), `bbHomogEval` recovers `MvPolynomial.eval x (H^k f)` for all `k`. -/
theorem bbHomogEval_spec {F : Type} [Field F] [DecidableEq F] {n D : Nat}
    {eval_f : (Fin n → F) → F} {f : MvPolynomial (Fin n) F}
    (heval : ∀ y, eval_f y = MvPolynomial.eval y f)
    {nodes : Fin (D + 1) → F} (hinj : Function.Injective nodes)
    (hdeg : f.totalDegree ≤ D) (k : Nat) (x : Fin n → F) :
    bbHomogEval eval_f nodes k x = MvPolynomial.eval x (MvPolynomial.homogeneousComponent k f) := by
  unfold bbHomogEval
  have h1 : ∀ j : Fin (D + 1),
      interpCoeff nodes k j * eval_f (fun v => nodes j * x v) =
      interpCoeff nodes k j * (scalePoly f x).eval (nodes j) := fun j => by
    rw [heval, scalePoly_eval]
  simp_rw [h1]
  rw [interpCoeff_spec hinj ((scalePoly_natDegree_le f x).trans hdeg) k, scalePoly_coeff]

/-- Black-box extraction of `(dirDerivHomog (Pi.single t 1) 1 (i + 1) (shiftHom a f))(x)`
combining `Lemma 2.1` with `Observation 3.6`. -/
def bbDirDerivHomogEval {F : Type} [Field F] [DecidableEq F] {n D : Nat}
    (eval_f : (Fin n → F) → F) (nodes : Fin (D + 1) → F)
    (a : Fin n → F) (t : Fin n) (i : Nat) (x : Fin n → F) : F :=
  ∑ m : Fin (D + 1), interpCoeff nodes i m *
    bbHomogEval (fun y => eval_f (fun v => y v + a v)) nodes (i + 1)
      (fun v => nodes m * x v + Pi.single (M := fun _ => F) t 1 v)

/-- Soundness of `bbDirDerivHomogEval` for `i < D` under `CharZero F ∨ D < ringChar F`. -/
theorem bbDirDerivHomogEval_spec {F : Type} [Field F] [DecidableEq F] {n D : Nat}
    (hchar : CharZero F ∨ D < ringChar F)
    {eval_f : (Fin n → F) → F} {f : MvPolynomial (Fin n) F}
    (heval : ∀ y, eval_f y = MvPolynomial.eval y f)
    {nodes : Fin (D + 1) → F} (hinj : Function.Injective nodes)
    (hdeg : f.totalDegree ≤ D) (a : Fin n → F) (t : Fin n) {i : Nat} (hi : i < D)
    (x : Fin n → F) :
    bbDirDerivHomogEval eval_f nodes a t i x =
      MvPolynomial.eval x (dirDerivHomog (Pi.single (M := fun _ => F) t 1) 1 (i + 1)
        (shiftHom a f)) := by
  unfold bbDirDerivHomogEval
  let fa := shiftHom a f
  have hfa_deg : fa.totalDegree ≤ D := (totalDegree_shiftHom_le a f).trans hdeg
  have heval_fa : ∀ y, eval_f (fun v => y v + a v) = MvPolynomial.eval y fa := fun y => by
    rw [heval, eval_shiftHom]
  have hinner : ∀ m : Fin (D + 1),
      bbHomogEval (fun y => eval_f (fun v => y v + a v)) nodes (i + 1)
        (fun v => nodes m * x v + Pi.single (M := fun _ => F) t 1 v) =
      MvPolynomial.eval (fun v => nodes m * x v)
        (shiftHom (Pi.single (M := fun _ => F) t 1)
          (MvPolynomial.homogeneousComponent (i + 1) fa)) := by
    intro m
    rw [bbHomogEval_spec heval_fa hinj hfa_deg (i + 1), eval_shiftHom]
  conv_lhs => arg 2; ext m; rw [hinner m]
  let hshift := shiftHom (Pi.single (M := fun _ => F) t 1)
    (MvPolynomial.homogeneousComponent (i + 1) fa)
  have hh_deg : hshift.totalDegree ≤ D := by
    have h1 := totalDegree_shiftHom_le (Pi.single (M := fun _ => F) t 1)
      (MvPolynomial.homogeneousComponent (i + 1) fa)
    have h2 := (MvPolynomial.homogeneousComponent_isHomogeneous (i + 1) fa).totalDegree_le
    exact h1.trans (h2.trans (Nat.succ_le_of_lt hi))
  have hbb := bbHomogEval_spec (eval_f := fun y => MvPolynomial.eval y hshift)
    (fun _ => rfl) hinj hh_deg i x
  unfold bbHomogEval at hbb
  rw [hbb]
  have hchar_i1 : CharZero F ∨ (i + 1) < ringChar F :=
    hchar.imp id (fun h => lt_of_le_of_lt (Nat.succ_le_of_lt hi) h)
  have hobs := observation_3_6 hchar_i1 (by omega : 1 ≤ i + 1) (Pi.single (M := fun _ => F) t 1) fa
  simp only [Nat.factorial_one, Nat.cast_one, one_smul, Nat.add_sub_cancel] at hobs
  rw [hobs]

/-- **`Lemma 2.4` (Black-Box Hitting-Set Linear System Solver):**
Given evaluation functions `P i t` and `Q i`, solves the scalar system formed across `idx × H`. -/
def bbHittingSetSolve {F : Type} [Field F] [DecidableEq F] {ι : Type} {n m : Nat}
    (P : ι → Fin n → (Fin m → F) → F) (Q : ι → (Fin m → F) → F)
    (idx : List ι) (H : List (Fin m → F)) : Option (Fin n → F) :=
  let eqns : List ((Fin n → F) × F) :=
    idx.flatMap fun i => H.map fun x => (fun t => P i t x, Q i x)
  solveLinearSystem n eqns

/-- Soundness and completeness of `bbHittingSetSolve` whenever `H` hits all residual linear
combinations `∑ t, u t • Ppoly i t - Qpoly i`. -/
theorem bbHittingSetSolve_spec {F : Type} [Field F] [DecidableEq F] {ι : Type} {n m : Nat}
    {P : ι → Fin n → (Fin m → F) → F} {Q : ι → (Fin m → F) → F}
    {Ppoly : ι → Fin n → MvPolynomial (Fin m) F} {Qpoly : ι → MvPolynomial (Fin m) F}
    {idx : List ι} {H : List (Fin m → F)}
    (hP : ∀ i ∈ idx, ∀ t x, P i t x = MvPolynomial.eval x (Ppoly i t))
    (hQ : ∀ i ∈ idx, ∀ x, Q i x = MvPolynomial.eval x (Qpoly i))
    (hhits : ∀ i ∈ idx, ∀ u : Fin n → F,
      (∀ x ∈ H, MvPolynomial.eval x ((∑ t : Fin n, u t • Ppoly i t) - Qpoly i) = 0) →
      (∑ t : Fin n, u t • Ppoly i t) - Qpoly i = 0) :
    (∀ u, bbHittingSetSolve P Q idx H = some u →
      ∀ i ∈ idx, (∑ t : Fin n, u t • Ppoly i t) = Qpoly i) ∧
    (bbHittingSetSolve P Q idx H = none →
      ¬ ∃ u : Fin n → F, ∀ i ∈ idx, (∑ t : Fin n, u t • Ppoly i t) = Qpoly i) := by
  let eqns : List ((Fin n → F) × F) :=
    idx.flatMap fun i => H.map fun x => (fun t => P i t x, Q i x)
  have heval_iff : ∀ (u : Fin n → F) (i : ι), i ∈ idx → ∀ (x : Fin m → F),
      dotRow (fun t => P i t x) u = Q i x ↔
      MvPolynomial.eval x ((∑ t : Fin n, u t • Ppoly i t) - Qpoly i) = 0 := by
    intro u i hi x
    simp only [dotRow, map_sub, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
      hP i hi, hQ i hi, mul_comm (u _), sub_eq_zero]
  have hspec := solveLinearSystem_spec n eqns
  constructor
  · intro u hu i hi
    apply sub_eq_zero.mp
    apply hhits i hi u
    intro x hx
    rw [← heval_iff u i hi x]
    exact hspec.1 u hu (fun t => P i t x, Q i x)
      (List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨x, hx, rfl⟩⟩)
  · intro hnone ⟨u, hu⟩
    apply hspec.2 hnone
    refine ⟨u, fun e he => ?_⟩
    obtain ⟨i, hi, he'⟩ := List.mem_flatMap.mp he
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp he'
    rw [heval_iff u i hi x, hu i hi, sub_self, map_zero]

end LagrangeAndBlackBox

/-! ## Section 3: White-Box & Randomized Linear System Solvers (`Lem 2.2`, `Lem 2.3`, `Lem 2.5`) -/

section WhiteBoxAndRandomized

/-- Specialize variable `v` of `C` to constant `c`. -/
def fixVar {F : Type} [CommRing F] {n : Nat} (C : AlgCircuit F n) (v : Fin n) (c : F) :
    AlgCircuit F n :=
  C.subst (Function.update (AlgCircuit.var F) v (AlgCircuit.const n c))

private theorem formalDegree_var {R : Type} {n : Nat} (v : Fin n) :
    (AlgCircuit.var R v).formalDegree ≤ 1 := by
  simp [AlgCircuit.var, AlgCircuit.formalDegree, evalGateDegs, evalGateDeg]

private theorem formalDegree_const {R : Type} {n : Nat} (c : R) :
    (AlgCircuit.const n c).formalDegree ≤ 1 := by
  simp [AlgCircuit.const, AlgCircuit.formalDegree, evalGateDegs, evalGateDeg]

/-- Soundness and degree bound for coordinate specialization `fixVar C v c`. -/
theorem fixVar_spec {F : Type} [CommRing F] {n : Nat}
    (C : AlgCircuit F n) (v : Fin n) (c : F) :
    (fixVar C v c).formalDegree ≤ C.formalDegree ∧
    (∀ x : Fin n → F, (fixVar C v c).eval x = C.eval (Function.update x v c)) := by
  constructor
  · refine (C.formalDegree_subst_le _ 1 fun w => ?_).trans (by rw [Nat.mul_one])
    by_cases hw : w = v
    · subst hw; simpa [Function.update_self] using formalDegree_const (R := F) (n := n) c
    · simpa [Function.update_of_ne hw] using formalDegree_var (R := F) w
  · intro x
    change (fixVar C v c).evalHom (RingHom.id F) x = _
    unfold fixVar
    rw [AlgCircuit.evalHom_subst]
    congr 1
    ext w
    by_cases hw : w = v
    · subst hw; simp [Function.update_self, AlgCircuit.const, AlgCircuit.evalHom, evalAlgGates,
        evalAlgGate]
    · simp [Function.update_of_ne hw, AlgCircuit.var, AlgCircuit.evalHom, evalAlgGates,
        evalAlgGate]

private noncomputable def evalUpdatePoly {F : Type} [CommRing F] {n : Nat}
    (p : MvPolynomial (Fin n) F) (y : Fin n → F) (v : Fin n) : Polynomial F :=
  MvPolynomial.eval₂ Polynomial.C
    (Function.update (fun j => Polynomial.C (y j)) v Polynomial.X) p

private theorem eval_evalUpdatePoly {F : Type} [CommRing F] {n : Nat}
    (p : MvPolynomial (Fin n) F) (y : Fin n → F) (v : Fin n) (c : F) :
    (evalUpdatePoly p y v).eval c = MvPolynomial.eval (Function.update y v c) p := by
  unfold evalUpdatePoly
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add a b ha hb => simp [MvPolynomial.eval₂_add, ha, hb]
  | mul_X a j ha =>
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval_mul,
        MvPolynomial.eval_X, Polynomial.eval_mul, ha]
      congr 1
      by_cases hj : j = v
      · subst hj; simp
      · simp [Function.update_of_ne hj]

private theorem natDegree_evalUpdatePoly_le {F : Type} [CommRing F] {n : Nat}
    (p : MvPolynomial (Fin n) F) (y : Fin n → F) (v : Fin n) :
    (evalUpdatePoly p y v).natDegree ≤ p.totalDegree := by
  unfold evalUpdatePoly
  have hp := MvPolynomial.as_sum p
  conv_lhs => rw [hp]
  rw [MvPolynomial.eval₂_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun μ hμ => ?_⟩
  dsimp only [Function.comp_def]
  rw [MvPolynomial.eval₂_monomial]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Finsupp.prod]
  refine (Polynomial.natDegree_prod_le μ.support fun j =>
    (Function.update (fun k => Polynomial.C (y k)) v Polynomial.X j) ^ μ j).trans ?_
  have hterm : ∀ j ∈ μ.support,
      ((Function.update (fun k => Polynomial.C (y k)) v Polynomial.X j) ^ μ j).natDegree ≤
        μ j := by
    intro j _
    by_cases hj : j = v
    · subst hj
      rw [Function.update_self]
      exact Polynomial.natDegree_X_pow_le (μ j)
    · rw [Function.update_of_ne hj, ← Polynomial.C_pow, Polynomial.natDegree_C]
      exact Nat.zero_le _
  calc ∑ j ∈ μ.support,
        ((Function.update (fun k => Polynomial.C (y k)) v Polynomial.X j) ^ μ j).natDegree
      ≤ ∑ j ∈ μ.support, μ j := Finset.sum_le_sum fun j hj => hterm j hj
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hμ

private def wbFindRec {F : Type} [Field F] {n : Nat}
    (pit : WhiteBoxPIT F) (nodes : List F) :
    (k : Nat) → k ≤ n → AlgCircuit F n → (Fin n → F) → Fin n → F
  | 0, _, _, acc => acc
  | k + 1, hk, C, acc =>
      let v : Fin n := ⟨k, hk⟩
      let c := (nodes.find? fun r => !pit.decideZero (fixVar C v r)).getD 0
      wbFindRec pit nodes k (Nat.le_of_lt hk) (fixVar C v c) (Function.update acc v c)

/-- **`Lemma 2.2` (Deterministic PIT-Guided Nonzero Evaluation):**
Given a `WhiteBoxPIT F` oracle, a list `nodes` of `≥ D + 1` distinct field elements, and a
circuit `C` of `formalDegree ≤ D` with `¬ C.IsZeroPoly`, deterministically constructs `x` with
`C.eval x ≠ 0` using at most `n * nodes.length` oracle calls. -/
def wbFindNonzeroPoint {F : Type} [Field F] {n : Nat}
    (pit : WhiteBoxPIT F) (nodes : List F) (C : AlgCircuit F n) : Fin n → F :=
  wbFindRec pit nodes n (le_refl n) C 0

private theorem exists_eval_ne_zero_of_nodes {F : Type} [Field F] [DecidableEq F] {n D : Nat}
    {nodes : List F} (hnodup : nodes.Nodup) (hlen : D + 1 ≤ nodes.length)
    {C : AlgCircuit F n} (hnz : ¬ C.IsZeroPoly) (hdeg : C.formalDegree ≤ D) :
    ∃ y : Fin n → F, C.eval y ≠ 0 := by
  have hmv_nz : C.toMvPoly ≠ 0 := fun h0 =>
    hnz ((AlgCircuit.isZeroPoly_iff_toMvPoly_eq_zero C).mpr h0)
  have hmv_deg : C.toMvPoly.totalDegree ≤ D := C.totalDegree_toMvPoly_le.trans hdeg
  cases n with
  | zero =>
      refine ⟨Fin.elim0, fun hev => hmv_nz ?_⟩
      change C.evalHom (RingHom.id F) Fin.elim0 = 0 at hev
      rw [← AlgCircuit.eval₂Hom_toMvPoly] at hev
      change MvPolynomial.eval Fin.elim0 C.toMvPoly = 0 at hev
      have hsum : C.toMvPoly = MvPolynomial.C (C.toMvPoly.coeff 0) := by
        ext ν; rw [Subsingleton.elim ν 0]; simp
      rw [hsum, MvPolynomial.eval_C] at hev
      rw [hsum, hev, map_zero]
  | succ n' =>
      let S : Finset F := nodes.toFinset
      have hS : D + 1 ≤ S.card := by rw [List.toFinset_card_of_nodup hnodup]; exact hlen
      have hlt : (gridZeros C.toMvPoly S).card < (gridPoints (n' + 1) S).card := by
        have hsz := schwartz_zippel_deg_bound hmv_nz hmv_deg S
        have hpt : (gridPoints (n' + 1) S).card = S.card * S.card ^ n' := by
          simp [gridPoints, Fintype.card_piFinset, pow_succ']
        have hpow_pos : 0 < S.card ^ n' := pow_pos (by omega) n'
        calc (gridZeros C.toMvPoly S).card
            ≤ D * S.card ^ n' := by simpa using hsz
          _ < S.card * S.card ^ n' := (Nat.mul_lt_mul_right hpow_pos).mpr (by omega)
          _ = (gridPoints (n' + 1) S).card := hpt.symm
      have hex : ∃ y ∈ gridPoints (n' + 1) S, y ∉ gridZeros C.toMvPoly S := by
        by_contra hnone
        push Not at hnone
        have := Finset.card_le_card (show gridPoints (n' + 1) S ⊆ gridZeros C.toMvPoly S from hnone)
        omega
      obtain ⟨y, hy_pt, hy_not⟩ := hex
      refine ⟨y, fun hev => hy_not (Finset.mem_filter.mpr ⟨hy_pt, ?_⟩)⟩
      change C.evalHom (RingHom.id F) y = 0 at hev
      rw [← AlgCircuit.eval₂Hom_toMvPoly] at hev
      exact hev

private theorem wbFindRec_spec {F : Type} [Field F] [DecidableEq F] {n D : Nat}
    (pit : WhiteBoxPIT F) {nodes : List F} (hnodup : nodes.Nodup) (hlen : D + 1 ≤ nodes.length) :
    ∀ (k : Nat) (hk : k ≤ n) (C_orig C_cur : AlgCircuit F n) (acc : Fin n → F),
      ¬ C_cur.IsZeroPoly →
      C_cur.formalDegree ≤ D →
      (∀ x : Fin n → F, C_cur.eval x = C_orig.eval (fun j => if j.val < k then x j else acc j)) →
      C_orig.eval (wbFindRec pit nodes k hk C_cur acc) ≠ 0
  | 0, _, C_orig, C_cur, acc, hnz, hdeg, hinv => by
      simp only [wbFindRec]
      obtain ⟨y, hy⟩ := exists_eval_ne_zero_of_nodes hnodup hlen hnz hdeg
      have hy0 := hinv y; simp only [Nat.not_lt_zero, ↓reduceIte] at hy0; rwa [← hy0]
  | k + 1, hk, C_orig, C_cur, acc, hnz, hdeg, hinv => by
      let v : Fin n := ⟨k, hk⟩
      obtain ⟨y, hy⟩ := exists_eval_ne_zero_of_nodes hnodup hlen hnz hdeg
      let p : Polynomial F := evalUpdatePoly C_cur.toMvPoly y v
      have hp_eval : ∀ r : F, p.eval r = C_cur.eval (Function.update y v r) := fun r => by
        rw [eval_evalUpdatePoly]; change _ = C_cur.evalHom (RingHom.id F) (Function.update y v r)
        rw [← AlgCircuit.eval₂Hom_toMvPoly]; simp
      have hp_nz : p ≠ 0 := fun hp0 => hy (by
        have h := hp_eval (y v); rw [hp0, Polynomial.eval_zero, Function.update_eq_self] at h; exact h.symm)
      have hp_deg : p.natDegree ≤ D :=
        (natDegree_evalUpdatePoly_le _ y v).trans (C_cur.totalDegree_toMvPoly_le.trans hdeg)
      have hzeros := card_filter_poly_eval_zero_le p hp_nz nodes.toFinset
      have hcard_nodes : nodes.toFinset.card = nodes.length := List.toFinset_card_of_nodup hnodup
      have hex_c : ∃ r ∈ nodes, !pit.decideZero (fixVar C_cur v r) = true := by
        by_contra hnone; push Not at hnone
        have hsub : nodes.toFinset ⊆ {r ∈ nodes.toFinset | p.eval r = 0} := fun r hr =>
          Finset.mem_filter.mpr ⟨hr, by
            have hpit : pit.decideZero (fixVar C_cur v r) = true := by simpa using hnone r (List.mem_toFinset.mp hr)
            rw [hp_eval, ← (fixVar_spec C_cur v r).2 y]
            exact (WhiteBoxPIT.sound_complete pit _).mp hpit (RingHom.id F) y⟩
        have hle := (Finset.card_le_card hsub).trans (hzeros.trans hp_deg); rw [hcard_nodes] at hle; omega
      obtain ⟨c_wit, hc_wit⟩ := hex_c
      cases hfind : nodes.find? (fun r => !pit.decideZero (fixVar C_cur v r)) with
      | none => exact False.elim ((List.find?_eq_none.mp hfind c_wit hc_wit.1) (by simpa using hc_wit.2))
      | some c =>
          have hc_pred : pit.decideZero (fixVar C_cur v c) = false := by simpa using List.find?_some hfind
          have hnext_nz : ¬ (fixVar C_cur v c).IsZeroPoly := fun hz => by
            have ht := (pit.sound_complete (fixVar C_cur v c)).mpr hz; simp [ht] at hc_pred
          have hnext_inv : ∀ x : Fin n → F, (fixVar C_cur v c).eval x =
              C_orig.eval (fun j => if j.val < k then x j else Function.update acc v c j) := fun x => by
            rw [(fixVar_spec C_cur v c).2 x, hinv]; congr 1; ext j
            by_cases hj : j.val < k
            · have hjne : j ≠ v := fun h => by have := congrArg Fin.val h; dsimp [v] at this; omega
              simp [hj, show j.val < k + 1 by omega, Function.update_of_ne hjne]
            · by_cases hj_eq : j = v
              · subst hj_eq; simp [v, show v.val < k + 1 by dsimp [v]; omega, Function.update_self]
              · have hj_ge : ¬ j.val < k + 1 := fun hc => hj_eq (Fin.ext (by dsimp [v]; omega))
                simp [hj, hj_ge, Function.update_of_ne hj_eq]
          dsimp only [v] at hfind; simp only [wbFindRec, hfind]
          exact wbFindRec_spec pit hnodup hlen k (Nat.le_of_lt hk) C_orig (fixVar C_cur v c)
            (Function.update acc v c) hnext_nz ((fixVar_spec C_cur v c).1.trans hdeg) hnext_inv

/-- Correctness of `wbFindNonzeroPoint`: if `¬ C.IsZeroPoly` and `C.formalDegree ≤ D`,
then `C.eval (wbFindNonzeroPoint pit nodes C) ≠ 0`. -/
theorem wbFindNonzeroPoint_spec {F : Type} [Field F] [DecidableEq F] {n D : Nat}
    (pit : WhiteBoxPIT F) {nodes : List F} (hnodup : nodes.Nodup) (hlen : D + 1 ≤ nodes.length)
    {C : AlgCircuit F n} (hnz : ¬ C.IsZeroPoly) (hdeg : C.formalDegree ≤ D) :
    C.eval (wbFindNonzeroPoint pit nodes C) ≠ 0 :=
  wbFindRec_spec pit hnodup hlen n (le_refl n) C C 0 hnz hdeg (fun x => by
    congr 1; ext j; simp [j.isLt])

private def algAdd2 (R : Type) : AlgCircuit R 2 :=
  ⟨[.var 0, .var 1, .add 0 1], 2⟩

private def algSub2 (R : Type) [CommRing R] : AlgCircuit R 2 :=
  ⟨[.const (-1), .var 0, .var 1, .mul 0 2, .add 1 3], 4⟩

private def algSmul1 (R : Type) (c : R) : AlgCircuit R 1 :=
  ⟨[.const c, .var 0, .mul 0 1], 2⟩

/-- Combine two circuits by addition `C₁ + C₂` while preserving `formalDegree ≤ max`. -/
def algCircuitAdd {R : Type} [CommRing R] {n : Nat} (C₁ C₂ : AlgCircuit R n) : AlgCircuit R n :=
  (algAdd2 R).subst ![C₁, C₂]

/-- Combine two circuits by subtraction `C₁ - C₂` while preserving `formalDegree ≤ max`. -/
def algCircuitSub {R : Type} [CommRing R] {n : Nat} (C₁ C₂ : AlgCircuit R n) : AlgCircuit R n :=
  (algSub2 R).subst ![C₁, C₂]

/-- Scale a circuit by scalar `c : R`, preserving `formalDegree ≤ C.formalDegree`. -/
def algCircuitSmul {R : Type} [CommRing R] {n : Nat} (c : R) (C : AlgCircuit R n) :
    AlgCircuit R n :=
  (algSmul1 R c).subst (fun _ => C)

/-- Linear combination `∑ t : Fin k, u t • C t` minus `Q`, preserving `formalDegree ≤ D`. -/
def algResidCircuit {R : Type} [CommRing R] {k m : Nat}
    (u : Fin k → R) (P : Fin k → AlgCircuit R m) (Q : AlgCircuit R m) : AlgCircuit R m :=
  let sumC : AlgCircuit R m :=
    (List.finRange k).foldr (fun t acc => algCircuitAdd (algCircuitSmul (u t) (P t)) acc)
      (AlgCircuit.const m 0)
  algCircuitSub sumC Q

private theorem max_le_max_nat {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) :
    max a c ≤ max b d :=
  Nat.max_le.mpr ⟨le_trans h1 (le_max_left _ _), le_trans h2 (le_max_right _ _)⟩

/-- Soundness, formal degree bound, and size bound for `algCircuitAdd`. -/
theorem algCircuitAdd_spec {R : Type} [CommRing R] {n : Nat} (C₁ C₂ : AlgCircuit R n) :
    (∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      (algCircuitAdd C₁ C₂).evalHom ι x = C₁.evalHom ι x + C₂.evalHom ι x) ∧
    (algCircuitAdd C₁ C₂).toMvPoly = C₁.toMvPoly + C₂.toMvPoly ∧
    (algCircuitAdd C₁ C₂).formalDegree ≤ max C₁.formalDegree C₂.formalDegree ∧
    (algCircuitAdd C₁ C₂).size ≤ C₁.size + C₂.size + n + 7 := by
  have hdeg2 : (algAdd2 R).formalDegree ≤ 1 := by
    simp [algAdd2, AlgCircuit.formalDegree, evalGateDegs, evalGateDeg]
  have hev : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      (algCircuitAdd C₁ C₂).evalHom ι x = C₁.evalHom ι x + C₂.evalHom ι x := by
    intro S _ ι x
    unfold algCircuitAdd
    rw [AlgCircuit.evalHom_subst]
    simp [algAdd2, AlgCircuit.evalHom, evalAlgGates, evalAlgGate]
  refine ⟨hev, hev MvPolynomial.C MvPolynomial.X, ?_, ?_⟩
  · refine (AlgCircuit.formalDegree_subst_le (algAdd2 R) ![C₁, C₂]
      (max C₁.formalDegree C₂.formalDegree) fun i => ?_).trans ?_
    · fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact Nat.le_trans (Nat.mul_le_mul_right _ hdeg2) (by simp)
  · have hsz := AlgCircuit.size_subst_le (algAdd2 R) ![C₁, C₂]
    have hsub : sumSubNumGates (R := R) (n := 2) (m := n) ![C₁, C₂] =
        C₁.gates.length + C₂.gates.length := by
      simp [sumSubNumGates, List.finRange_succ, AlgCircuit.numGates]
    have h1 : (algAdd2 R).gates.length = 3 := rfl
    dsimp only [algCircuitAdd]
    simp only [AlgCircuit.size] at hsz ⊢
    rw [hsub, h1] at hsz
    omega

/-- Soundness and formal degree bound for `algCircuitSub`. -/
theorem algCircuitSub_spec {R : Type} [CommRing R] {n : Nat} (C₁ C₂ : AlgCircuit R n) :
    (∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      (algCircuitSub C₁ C₂).evalHom ι x = C₁.evalHom ι x - C₂.evalHom ι x) ∧
    (algCircuitSub C₁ C₂).toMvPoly = C₁.toMvPoly - C₂.toMvPoly ∧
    (algCircuitSub C₁ C₂).formalDegree ≤ max C₁.formalDegree C₂.formalDegree := by
  have hdeg2 : (algSub2 R).formalDegree ≤ 1 := by
    simp [algSub2, AlgCircuit.formalDegree, evalGateDegs, evalGateDeg]
  have hev : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      (algCircuitSub C₁ C₂).evalHom ι x = C₁.evalHom ι x - C₂.evalHom ι x := by
    intro S _ ι x
    unfold algCircuitSub
    rw [AlgCircuit.evalHom_subst]
    simp only [algSub2, AlgCircuit.evalHom, evalAlgGates, evalAlgGate]
    simp [sub_eq_add_neg]
  refine ⟨hev, hev MvPolynomial.C MvPolynomial.X, ?_⟩
  refine (AlgCircuit.formalDegree_subst_le (algSub2 R) ![C₁, C₂]
    (max C₁.formalDegree C₂.formalDegree) fun i => ?_).trans ?_
  · fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact Nat.le_trans (Nat.mul_le_mul_right _ hdeg2) (by simp)

/-- Soundness and formal degree bound for scalar circuit scaling `algCircuitSmul`. -/
theorem algCircuitSmul_spec {R : Type} [CommRing R] {n : Nat} (c : R) (C : AlgCircuit R n) :
    (∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      (algCircuitSmul c C).evalHom ι x = ι c * C.evalHom ι x) ∧
    (algCircuitSmul c C).toMvPoly = c • C.toMvPoly ∧
    (algCircuitSmul c C).formalDegree ≤ C.formalDegree := by
  have hdeg1 : (algSmul1 R c).formalDegree ≤ 1 := by
    simp [algSmul1, AlgCircuit.formalDegree, evalGateDegs, evalGateDeg]
  have hev : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      (algCircuitSmul c C).evalHom ι x = ι c * C.evalHom ι x := by
    intro S _ ι x
    unfold algCircuitSmul
    rw [AlgCircuit.evalHom_subst]
    simp [algSmul1, AlgCircuit.evalHom, evalAlgGates, evalAlgGate]
  refine ⟨hev, ?_, ?_⟩
  · change (algCircuitSmul c C).evalHom MvPolynomial.C MvPolynomial.X = _
    rw [hev, MvPolynomial.smul_eq_C_mul]; rfl
  · refine (AlgCircuit.formalDegree_subst_le (algSmul1 R c) (fun _ => C)
      C.formalDegree fun _ => le_refl _).trans ?_
    exact Nat.le_trans (Nat.mul_le_mul_right _ hdeg1) (by simp)

/-- Soundness and degree bound for linear residual circuit `algResidCircuit`. -/
theorem algResidCircuit_spec {F : Type} [CommRing F] {k m : Nat}
    (u : Fin k → F) (P : Fin k → AlgCircuit F m) (Q : AlgCircuit F m) :
    (algResidCircuit u P Q).toMvPoly = (∑ t : Fin k, u t • (P t).toMvPoly) - Q.toMvPoly ∧
    (∀ {D : Nat}, (∀ t, (P t).formalDegree ≤ D) → Q.formalDegree ≤ D →
      (algResidCircuit u P Q).formalDegree ≤ D) := by
  unfold algResidCircuit
  set sumC := (List.finRange k).foldr
    (fun t acc => algCircuitAdd (algCircuitSmul (u t) (P t)) acc) (AlgCircuit.const m 0)
  have hfold : ∀ (ts : List (Fin k)),
      let f := ts.foldr (fun t acc => algCircuitAdd (algCircuitSmul (u t) (P t)) acc)
        (AlgCircuit.const m 0)
      f.toMvPoly = (ts.map fun t => u t • (P t).toMvPoly).sum ∧
      (∀ {D : Nat}, (∀ t, (P t).formalDegree ≤ D) → f.formalDegree ≤ D) := by
    intro ts
    induction ts with
    | nil =>
        refine ⟨?_, fun _ => ?_⟩
        · simp [AlgCircuit.toMvPoly, AlgCircuit.const, AlgCircuit.evalHom, evalAlgGates,
            evalAlgGate]
        · simp [AlgCircuit.const, AlgCircuit.formalDegree, evalGateDegs, evalGateDeg]
    | cons t ts ih =>
        have hadd := algCircuitAdd_spec (algCircuitSmul (u t) (P t))
          (ts.foldr (fun t acc => algCircuitAdd (algCircuitSmul (u t) (P t)) acc)
            (AlgCircuit.const m 0))
        have hsm := algCircuitSmul_spec (u t) (P t)
        refine ⟨?_, ?_⟩
        · simp only [List.foldr_cons, hadd.2.1, hsm.2.1, ih.1, List.map_cons, List.sum_cons]
        · intro D hPD
          exact hadd.2.2.1.trans (max_le (hsm.2.2.trans (hPD t)) (ih.2 hPD))
  have hf := hfold (List.finRange k)
  have hsub := algCircuitSub_spec sumC Q
  refine ⟨?_, fun hPD hQD => hsub.2.2.trans (max_le (hf.2 hPD) hQD)⟩
  rw [hsub.2.1, hf.1]
  have hsum : ((List.finRange k).map fun t => u t • (P t).toMvPoly).sum =
      ∑ t : Fin k, u t • (P t).toMvPoly := by
    simp [Fin.sum_univ_def]
  rw [hsum]

private def eqnsKernelSubmodule {F : Type} [Field F] {n : Nat}
    (eqns : List ((Fin n → F) × F)) : Submodule F (Fin n → F) where
  carrier := {w : Fin n → F | ∀ e ∈ eqns, dotRow e.1 w = 0}
  zero_mem' := fun e _ => by simp
  add_mem' := fun {a b} ha hb e he => by
    have hae := ha e he
    have hbe := hb e he
    unfold dotRow at hae hbe ⊢
    simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib, hae, hbe, add_zero]
  smul_mem' := fun c {a} ha e he => by
    have hae := ha e he
    unfold dotRow at hae ⊢
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, hae, mul_zero]

private theorem eqnsKernel_strict_of_new {F : Type} [Field F] {n : Nat}
    (eqns : List ((Fin n → F) × F)) (row : Fin n → F) (rhs : F)
    {u u' : Fin n → F} (hu : ∀ e ∈ eqns, dotRow e.1 u = e.2) (hne : dotRow row u ≠ rhs)
    (hu' : (∀ e ∈ eqns, dotRow e.1 u' = e.2) ∧ dotRow row u' = rhs) :
    eqnsKernelSubmodule (eqns ++ [(row, rhs)]) < eqnsKernelSubmodule eqns := by
  refine lt_of_le_of_ne ?_ ?_
  · intro w hw e he
    exact hw e (List.mem_append_left _ he)
  · intro heq
    let w := u' - u
    have hw1 : w ∈ eqnsKernelSubmodule eqns := by
      intro e he
      rw [dotRow_sub, hu'.1 e he, hu e he, sub_self]
    rw [← heq] at hw1
    have hw2 := hw1 (row, rhs) (List.mem_append_right _ (by simp))
    rw [dotRow_sub, hu'.2, sub_eq_zero] at hw2
    exact hne hw2.symm

private def wbSchurRec {F : Type} [Field F] [DecidableEq F] {ι : Type} {n m : Nat}
    (pit : WhiteBoxPIT F) (nodes : List F)
    (P : ι → Fin n → AlgCircuit F m) (Q : ι → AlgCircuit F m) (idx : List ι) :
    Nat → List ((Fin n → F) × F) → Option (Fin n → F)
  | 0, _ => none
  | fuel + 1, eqns =>
      match solveLinearSystem n eqns with
      | none => none
      | some u =>
          match idx.find? (fun i => !pit.decideZero (algResidCircuit u (P i) (Q i))) with
          | none => some u
          | some iStar =>
              let R := algResidCircuit u (P iStar) (Q iStar)
              let xStar := wbFindNonzeroPoint pit nodes R
              let newEqns : List ((Fin n → F) × F) :=
                eqns ++ [(fun t => (P iStar t).eval xStar, (Q iStar).eval xStar)]
              wbSchurRec pit nodes P Q idx fuel newEqns

/-- **`Lemma 2.3` (White-Box Counterexample-Guided Schur Solver):**
Deterministically solves a polynomial linear system `∑ t, u t • P i t = Q i` (`i ∈ idx`) in at
most `n + 2` rounds using a `WhiteBoxPIT F` oracle and `wbFindNonzeroPoint`. -/
def wbSchurSolve {F : Type} [Field F] [DecidableEq F] {ι : Type} {n m : Nat}
    (pit : WhiteBoxPIT F) (nodes : List F)
    (P : ι → Fin n → AlgCircuit F m) (Q : ι → AlgCircuit F m) (idx : List ι) :
    Option (Fin n → F) :=
  wbSchurRec pit nodes P Q idx (n + 2) []

private theorem wbSchurRec_spec {F : Type} [Field F] [DecidableEq F] {ι : Type} {n m D : Nat}
    (pit : WhiteBoxPIT F) {nodes : List F} (hnodup : nodes.Nodup) (hlen : D + 1 ≤ nodes.length)
    (P : ι → Fin n → AlgCircuit F m) (Q : ι → AlgCircuit F m) (idx : List ι)
    (hPD : ∀ i ∈ idx, ∀ t, (P i t).formalDegree ≤ D) (hQD : ∀ i ∈ idx, (Q i).formalDegree ≤ D) :
    ∀ (fuel : Nat) (eqns : List ((Fin n → F) × F)),
      (solveLinearSystem n eqns = none ∨
        Module.finrank F (eqnsKernelSubmodule eqns) + 2 ≤ fuel) →
      (∀ u, wbSchurRec pit nodes P Q idx fuel eqns = some u →
        ∀ i ∈ idx, (∑ t : Fin n, u t • (P i t).toMvPoly) = (Q i).toMvPoly) ∧
      (wbSchurRec pit nodes P Q idx fuel eqns = none →
        ¬ ∃ u : Fin n → F,
          (∀ e ∈ eqns, dotRow e.1 u = e.2) ∧
          (∀ i ∈ idx, (∑ t : Fin n, u t • (P i t).toMvPoly) = (Q i).toMvPoly))
  | 0, eqns, hinv => by
      rcases hinv with hnone | hge
      · refine ⟨(fun u hs => by cases hs), fun _ ⟨u, ⟨he, _⟩⟩ => (solveLinearSystem_spec n eqns).2 hnone ⟨u, he⟩⟩
      · omega
  | fuel + 1, eqns, hinv => by
      unfold wbSchurRec
      cases hsol : solveLinearSystem n eqns with
      | none =>
          dsimp only
          refine ⟨(fun u hs => by cases hs), fun _ ⟨u, ⟨he, _⟩⟩ => (solveLinearSystem_spec n eqns).2 hsol ⟨u, he⟩⟩
      | some u =>
          dsimp only
          have hfin_ge : Module.finrank F (eqnsKernelSubmodule eqns) + 2 ≤ fuel + 1 := by
            rcases hinv with hnone | hge
            · rw [hsol] at hnone; cases hnone
            · exact hge
          have hu_eqns := (solveLinearSystem_spec n eqns).1 u hsol
          cases hfind : idx.find? (fun i => !pit.decideZero (algResidCircuit u (P i) (Q i))) with
          | none =>
              dsimp only; refine ⟨fun u' hs i hi => ?_, fun hnone => by cases hnone⟩
              have hu_eq := Option.some.inj hs; subst hu_eq
              let Ri := algResidCircuit u (P i) (Q i)
              have hz : Ri.IsZeroPoly := (WhiteBoxPIT.sound_complete pit Ri).mp (by
                simpa using List.find?_eq_none.mp hfind i hi)
              dsimp only [Ri] at hz
              rw [AlgCircuit.isZeroPoly_iff_toMvPoly_eq_zero, (algResidCircuit_spec u (P i) (Q i)).1, sub_eq_zero] at hz
              exact hz
          | some iStar =>
              dsimp only
              have hiStar_mem : iStar ∈ idx := List.mem_of_find?_eq_some hfind
              have hdec : pit.decideZero (algResidCircuit u (P iStar) (Q iStar)) = false := by
                simpa using List.find?_some hfind
              let R := algResidCircuit u (P iStar) (Q iStar)
              have hR_nz : ¬ R.IsZeroPoly := fun hz => by
                have ht := (pit.sound_complete R).mpr hz; simp [R, ht] at hdec
              have hx_nz : R.eval (wbFindNonzeroPoint pit nodes R) ≠ 0 := wbFindNonzeroPoint_spec pit hnodup hlen hR_nz
                ((algResidCircuit_spec u (P iStar) (Q iStar)).2 (hPD iStar hiStar_mem) (hQD iStar hiStar_mem))
              let xStar := wbFindNonzeroPoint pit nodes R
              let row : Fin n → F := fun t => (P iStar t).eval xStar; let rhs : F := (Q iStar).eval xStar
              have hrow_ne : dotRow row u ≠ rhs := fun heq => hx_nz (by
                change R.evalHom (RingHom.id F) xStar = 0; rw [← AlgCircuit.eval₂Hom_toMvPoly]
                change MvPolynomial.eval xStar R.toMvPoly = 0
                rw [(algResidCircuit_spec u (P iStar) (Q iStar)).1]
                simp only [map_sub, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, sub_eq_zero]
                have hP_ev : ∀ t, (P iStar t).eval xStar = MvPolynomial.eval xStar (P iStar t).toMvPoly :=
                  fun t => (AlgCircuit.eval₂Hom_toMvPoly (RingHom.id F) (P iStar t) xStar).symm
                have hQ_ev : (Q iStar).eval xStar = MvPolynomial.eval xStar (Q iStar).toMvPoly :=
                  (AlgCircuit.eval₂Hom_toMvPoly (RingHom.id F) (Q iStar) xStar).symm
                simp_rw [← hP_ev, ← hQ_ev]; simpa [dotRow, row, rhs, mul_comm] using heq)
              let newEqns := eqns ++ [(row, rhs)]
              have hnew_inv : solveLinearSystem n newEqns = none ∨
                  Module.finrank F (eqnsKernelSubmodule newEqns) + 2 ≤ fuel := by
                cases hsol2 : solveLinearSystem n newEqns with
                | none => exact Or.inl rfl
                | some u' =>
                    right; have hu'_mem := (solveLinearSystem_spec n newEqns).1 u' hsol2
                    have hlt_sub := eqnsKernel_strict_of_new eqns row rhs hu_eqns hrow_ne
                      ⟨fun e he => hu'_mem e (List.mem_append_left _ he),
                       hu'_mem (row, rhs) (List.mem_append_right _ (by simp))⟩
                    have hlt_rank := Submodule.finrank_strictMono hlt_sub
                    exact Nat.le_of_lt_succ (lt_of_lt_of_le (Nat.add_lt_add_right hlt_rank 2) hfin_ge)
              have ih := wbSchurRec_spec pit hnodup hlen P Q idx hPD hQD fuel newEqns hnew_inv
              refine ⟨ih.1, fun hnone ⟨u', ⟨hu'_eq, hu'_poly⟩⟩ => ?_⟩
              apply ih.2 hnone
              refine ⟨u', fun e he => ?_, hu'_poly⟩
              rcases List.mem_append.mp he with he1 | he2
              · exact hu'_eq e he1
              · have he_eq : e = (row, rhs) := by simpa using he2
                subst he_eq
                have hp := congrArg (MvPolynomial.eval xStar) (hu'_poly iStar hiStar_mem)
                simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C] at hp
                simpa [dotRow, row, rhs, mul_comm, AlgCircuit.eval,
                  ← AlgCircuit.eval₂Hom_toMvPoly] using hp

/-- Soundness and completeness of `wbSchurSolve` (`Lemma 2.3`) with `nodes` of `≥ D + 1`
distinct points. -/
theorem wbSchurSolve_spec {F : Type} [Field F] [DecidableEq F] {ι : Type} {n m D : Nat}
    (pit : WhiteBoxPIT F) {nodes : List F} (hnodup : nodes.Nodup) (hlen : D + 1 ≤ nodes.length)
    (P : ι → Fin n → AlgCircuit F m) (Q : ι → AlgCircuit F m) (idx : List ι)
    (hPD : ∀ i ∈ idx, ∀ t, (P i t).formalDegree ≤ D) (hQD : ∀ i ∈ idx, (Q i).formalDegree ≤ D) :
    (∀ u, wbSchurSolve pit nodes P Q idx = some u →
      ∀ i ∈ idx, (∑ t : Fin n, u t • (P i t).toMvPoly) = (Q i).toMvPoly) ∧
    (wbSchurSolve pit nodes P Q idx = none →
      ¬ ∃ u : Fin n → F, ∀ i ∈ idx, (∑ t : Fin n, u t • (P i t).toMvPoly) = (Q i).toMvPoly) := by
  have hinv : solveLinearSystem n ([] : List ((Fin n → F) × F)) = none ∨
      Module.finrank F (eqnsKernelSubmodule ([] : List ((Fin n → F) × F))) + 2 ≤ n + 2 := by
    right
    have hle := Submodule.finrank_le (eqnsKernelSubmodule (F := F) ([] : List ((Fin n → F) × F)))
    rw [Module.finrank_fin_fun] at hle
    omega
  have h := wbSchurRec_spec pit hnodup hlen P Q idx hPD hQD (n + 2) [] hinv
  exact ⟨h.1, fun hn ⟨u, hu⟩ => h.2 hn ⟨u, fun _ he => by simp at he, hu⟩⟩

/-- Randomized amplified Schur solver (`Lemma 2.5`) drawing `t`-sample blocks from `S`
at consecutive static tape slots starting from `slotBase`. -/
def randSchurRec {F : Type} [Field F] [DecidableEq F] {ι : Type} {n m t : Nat}
    (P : ι → Fin n → (Fin m → F) → F) (Q : ι → (Fin m → F) → F) (idx : List ι)
    (tape : Nat → Fin t → (Fin m → F)) (slotBase : Nat) :
    Nat → Nat → List ((Fin n → F) × F) → Option (Fin n → F)
  | 0, _, _ => none
  | fuel + 1, roundIdx, eqns =>
      match solveLinearSystem n eqns with
      | none => none
      | some u =>
          let resid (i : ι) (x : Fin m → F) : F := (∑ j : Fin n, u j * P i j x) - Q i x
          let indexed := idx.zipIdx
          match indexed.find? fun ip =>
              (List.finRange t).any fun r =>
                decide (resid ip.1 (tape (slotBase + roundIdx * idx.length + ip.2) r) ≠ 0) with
          | none => some u
          | some (iStar, pos) =>
              let slot := slotBase + roundIdx * idx.length + pos
              match (List.finRange t).find? fun r =>
                  decide (resid iStar (tape slot r) ≠ 0) with
              | none => none
              | some rStar =>
                  let xStar := tape slot rStar
                  let newEqns := eqns ++ [(fun j => P iStar j xStar, Q iStar xStar)]
                  randSchurRec P Q idx tape slotBase fuel (roundIdx + 1) newEqns

/-- **`Lemma 2.5` (Amplified Randomized Polynomial Linear System Solver):**
Runs `n + 2` rounds using `t` samples per polynomial check (`O(d log(d/ε))` when `|F| ≥ d + 1`). -/
def randSchurSolve {F : Type} [Field F] [DecidableEq F] {ι : Type} {n m t : Nat}
    (P : ι → Fin n → (Fin m → F) → F) (Q : ι → (Fin m → F) → F) (idx : List ι)
    (tape : Nat → Fin t → (Fin m → F)) (slotBase : Nat) : Option (Fin n → F) :=
  randSchurRec P Q idx tape slotBase (n + 2) 0 []

/-- Bernoulli amplification bound: for any `D ≥ 1`, `(D / (D + 1) : ℚ) ^ D ≤ 1 / 2`. -/
theorem frac_pow_le_half {D : Nat} (hD : 1 ≤ D) :
    ((D : ℚ) / (D + 1 : ℚ)) ^ D ≤ (1 / 2 : ℚ) := by
  have hDpos : (0 : ℚ) < D := Nat.cast_pos.mpr (by omega)
  have hinv_nn : (0 : ℚ) ≤ (1 : ℚ) / D := div_nonneg zero_le_one (le_of_lt hDpos)
  have hbern := one_add_mul_le_pow (by linarith : (-2 : ℚ) ≤ (1 : ℚ) / D) D
  have h1 : (1 : ℚ) + (D : ℚ) * ((1 : ℚ) / D) = 2 := by
    field_simp [ne_of_gt hDpos]; ring
  have h2 : (1 : ℚ) + (1 : ℚ) / D = ((D + 1 : ℚ) / D) := by
    field_simp [ne_of_gt hDpos]
  rw [h1, h2] at hbern
  have hpow_pos : (0 : ℚ) < ((D + 1 : ℚ) / D) ^ D := by positivity
  have hinv : (((D + 1 : ℚ) / D) ^ D)⁻¹ ≤ (2 : ℚ)⁻¹ :=
    (inv_le_inv₀ hpow_pos (by norm_num)).mpr hbern
  rw [← inv_pow, inv_div] at hinv
  simpa using hinv

end WhiteBoxAndRandomized

/-! ## Section 4: Dual-Number AD & Strassen Homogenization (`Thm 3.7`, `Cor 3.8`) -/

section DualNumberADAndStrassen

private theorem algGatesValid_append {R : Type} {n : Nat} :
    ∀ (b : Nat) (gs₁ gs₂ : List (AlgGate R n)),
      algGatesValid b (gs₁ ++ gs₂) =
        (algGatesValid b gs₁ && algGatesValid (b + gs₁.length) gs₂)
  | _, [], gs₂ => by simp [algGatesValid]
  | b, g :: gs₁, gs₂ => by
      simp only [List.cons_append, algGatesValid, List.length_cons]
      rw [algGatesValid_append (b + 1) gs₁ gs₂, Bool.and_assoc, Nat.add_assoc, Nat.add_comm 1]

private theorem algGatesValid_push {R : Type} {n : Nat} (b : AlgBuilder R n) (g : AlgGate R n)
    (hb : algGatesValid 0 b.gates = true) (hg : g.valid b.gates.length = true) :
    algGatesValid 0 (b.push g).1.gates = true := by
  change algGatesValid 0 (b.gates ++ [g]) = true
  rw [algGatesValid_append, hb, Bool.true_and, Nat.zero_add]
  simpa [algGatesValid] using hg

private theorem seed_base_valid (R : Type) [CommRing R] (n : Nat) :
    algGatesValid 0 (AlgBuilder.init R n).gates = true := by
  simp [AlgBuilder.init, algGatesValid, AlgGate.valid]

private theorem gate_valid_add {R : Type} {n : Nat} {bound i j : Nat}
    (hi : i < bound) (hj : j < bound) :
    (AlgGate.add i j : AlgGate R n).valid bound = true := by
  simp only [AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hi, hj⟩

private theorem gate_valid_mul {R : Type} {n : Nat} {bound i j : Nat}
    (hi : i < bound) (hj : j < bound) :
    (AlgGate.mul i j : AlgGate R n).valid bound = true := by
  simp only [AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hi, hj⟩

private theorem getD_snoc {α : Type} (xs : List α) (x d : α) :
    (xs ++ [x]).getD xs.length d = x := by
  rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
  rfl

private def dirDerivStep {R : Type} {n : Nat} (a : Fin n → R)
    (st : AlgBuilder R n × List (Nat × Nat)) (g : AlgGate R n) :
    AlgBuilder R n × List (Nat × Nat) :=
  let b := st.1
  let pairs := st.2
  match g with
  | .const c =>
      let r₁ := b.emitConst c
      (r₁.1, pairs ++ [(r₁.2, 0)])
  | .var v =>
      let r₁ := b.emitVar v
      let r₂ := r₁.1.emitConst (a v)
      (r₂.1, pairs ++ [(r₁.2, r₂.2)])
  | .add i j =>
      let pi := pairs.getD i (0, 0)
      let pj := pairs.getD j (0, 0)
      let r₁ := b.emitAdd pi.1 pj.1
      let r₂ := r₁.1.emitAdd pi.2 pj.2
      (r₂.1, pairs ++ [(r₁.2, r₂.2)])
  | .mul i j =>
      let pi := pairs.getD i (0, 0)
      let pj := pairs.getD j (0, 0)
      let r₁ := b.emitMul pi.1 pj.1
      let r₂ := r₁.1.emitMul pi.2 pj.1
      let r₃ := r₂.1.emitMul pi.1 pj.2
      let r₄ := r₃.1.emitAdd r₂.2 r₃.2
      (r₄.1, pairs ++ [(r₁.2, r₄.2)])

private theorem dirDerivStep_gates_spec {R : Type} [CommRing R] {n : Nat}
    (a : Fin n → R) (g : AlgGate R n)
    (b : AlgBuilder R n) (pairs : List (Nat × Nat))
    (hseed : b.Seeded) (hval : algGatesValid 0 b.gates = true)
    (hpairs_len : ∀ k < pairs.length,
      (pairs.getD k (0, 0)).1 < b.gates.length ∧
      (pairs.getD k (0, 0)).2 < b.gates.length) :
    let step := dirDerivStep a (b, pairs) g
    b.IsPrefix step.1 ∧
    step.1.Seeded ∧
    algGatesValid 0 step.1.gates = true ∧
    step.1.gates.length ≤ b.gates.length + 4 ∧
    step.2.length = pairs.length + 1 ∧
    (∀ k < step.2.length,
      (step.2.getD k (0, 0)).1 < step.1.gates.length ∧
      (step.2.getD k (0, 0)).2 < step.1.gates.length) := by
  have hb0 : 0 < b.gates.length := by
    have := (AlgBuilder.Seeded.base_wires (S := R) hseed (RingHom.id R) 0).1; omega
  have hget_lt : ∀ idx : Nat, (pairs.getD idx (0, 0)).1 < b.gates.length ∧
      (pairs.getD idx (0, 0)).2 < b.gates.length := fun idx => by
    by_cases h : idx < pairs.length
    · exact hpairs_len idx h
    · have hge : pairs.length ≤ idx := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]; exact ⟨hb0, hb0⟩
  have htail : ∀ (b' : AlgBuilder R n) (vw dw : Nat), b.IsPrefix b' → vw < b'.gates.length →
      dw < b'.gates.length → ∀ k < (pairs ++ [(vw, dw)]).length,
        ((pairs ++ [(vw, dw)]).getD k (0, 0)).1 < b'.gates.length ∧
        ((pairs ++ [(vw, dw)]).getD k (0, 0)).2 < b'.gates.length := by
    intro b' vw dw hpref hvw hdw k hk
    rw [List.length_append, List.length_singleton] at hk; have hlen := hpref.length_le
    by_cases hkp : k < pairs.length
    · have hget := hpairs_len k hkp
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hkp] at hget ⊢
      exact ⟨lt_of_lt_of_le hget.1 hlen, lt_of_lt_of_le hget.2 hlen⟩
    · have hkeq : k = pairs.length := by omega
      subst hkeq; simp [List.getD_eq_getElem?_getD, hvw, hdw]
  cases g with
  | const c =>
      have s1 := b.emitConst_spec c MvPolynomial.C MvPolynomial.X
      have hv1 := algGatesValid_push b (.const c) hval (by simp [AlgGate.valid])
      dsimp only [dirDerivStep]
      refine ⟨s1.1, hseed.mono s1.1, hv1, by rw [s1.2.1]; omega, by simp,
        htail _ _ _ s1.1 s1.2.2.1 (lt_of_lt_of_le hb0 s1.1.length_le)⟩
  | var v =>
      have s1 := b.emitVar_spec v MvPolynomial.C MvPolynomial.X
      have hv1 := algGatesValid_push b (.var v) hval (by simp [AlgGate.valid])
      have s2 := (b.emitVar v).1.emitConst_spec (a v) MvPolynomial.C MvPolynomial.X
      have hv2 := algGatesValid_push _ (.const (a v)) hv1 (by simp [AlgGate.valid])
      dsimp only [dirDerivStep]
      refine ⟨s1.1.trans s2.1, hseed.mono (s1.1.trans s2.1), hv2, by rw [s2.2.1, s1.2.1]; omega, by simp,
        htail _ _ _ (s1.1.trans s2.1) (lt_of_lt_of_le s1.2.2.1 s2.1.length_le) s2.2.2.1⟩
  | add i j =>
      have hi := hget_lt i; have hj := hget_lt j
      have s1 := b.emitAdd_spec (pairs.getD i (0, 0)).1 (pairs.getD j (0, 0)).1 MvPolynomial.C MvPolynomial.X
      have hv1 := algGatesValid_push b (.add (pairs.getD i (0, 0)).1 (pairs.getD j (0, 0)).1) hval
        (gate_valid_add hi.1 hj.1)
      have s2 := (b.emitAdd (pairs.getD i (0, 0)).1 (pairs.getD j (0, 0)).1).1.emitAdd_spec
        (pairs.getD i (0, 0)).2 (pairs.getD j (0, 0)).2 MvPolynomial.C MvPolynomial.X
      have hv2 := algGatesValid_push _ (.add (pairs.getD i (0, 0)).2 (pairs.getD j (0, 0)).2) hv1
        (gate_valid_add (lt_of_lt_of_le hi.2 s1.1.length_le) (lt_of_lt_of_le hj.2 s1.1.length_le))
      dsimp only [dirDerivStep]
      refine ⟨s1.1.trans s2.1, hseed.mono (s1.1.trans s2.1), hv2, by rw [s2.2.1, s1.2.1]; omega, by simp,
        htail _ _ _ (s1.1.trans s2.1) (lt_of_lt_of_le s1.2.2.1 s2.1.length_le) s2.2.2.1⟩
  | mul i j =>
      have hi := hget_lt i; have hj := hget_lt j
      let r1 := b.emitMul (pairs.getD i (0, 0)).1 (pairs.getD j (0, 0)).1
      let r2 := r1.1.emitMul (pairs.getD i (0, 0)).2 (pairs.getD j (0, 0)).1
      let r3 := r2.1.emitMul (pairs.getD i (0, 0)).1 (pairs.getD j (0, 0)).2
      let r4 := r3.1.emitAdd r2.2 r3.2
      have s1 := b.emitMul_spec (pairs.getD i (0, 0)).1 (pairs.getD j (0, 0)).1 MvPolynomial.C MvPolynomial.X
      have hv1 := algGatesValid_push b (.mul (pairs.getD i (0, 0)).1 (pairs.getD j (0, 0)).1) hval
        (gate_valid_mul hi.1 hj.1)
      have s2 := r1.1.emitMul_spec (pairs.getD i (0, 0)).2 (pairs.getD j (0, 0)).1 MvPolynomial.C MvPolynomial.X
      have hv2 := algGatesValid_push r1.1 (.mul (pairs.getD i (0, 0)).2 (pairs.getD j (0, 0)).1) hv1
        (gate_valid_mul (lt_of_lt_of_le hi.2 s1.1.length_le) (lt_of_lt_of_le hj.1 s1.1.length_le))
      have p12 := s1.1.trans s2.1
      have s3 := r2.1.emitMul_spec (pairs.getD i (0, 0)).1 (pairs.getD j (0, 0)).2 MvPolynomial.C MvPolynomial.X
      have hv3 := algGatesValid_push r2.1 (.mul (pairs.getD i (0, 0)).1 (pairs.getD j (0, 0)).2) hv2
        (gate_valid_mul (lt_of_lt_of_le hi.1 p12.length_le) (lt_of_lt_of_le hj.2 p12.length_le))
      have s4 := r3.1.emitAdd_spec r2.2 r3.2 MvPolynomial.C MvPolynomial.X
      have hv4 := algGatesValid_push r3.1 (.add r2.2 r3.2) hv3
        (gate_valid_add (lt_of_lt_of_le s2.2.2.1 s3.1.length_le) s3.2.2.1)
      have pAll := p12.trans (s3.1.trans s4.1); have p234 := s2.1.trans (s3.1.trans s4.1)
      dsimp only [dirDerivStep]
      refine ⟨pAll, hseed.mono pAll, hv4, ?_, by simp,
        htail _ _ _ pAll (lt_of_lt_of_le s1.2.2.1 p234.length_le) s4.2.2.1⟩
      dsimp only [r1, r2, r3, r4] at s1 s2 s3 s4 ⊢; rw [s4.2.1, s3.2.1, s2.2.1, s1.2.1]

/-- **Inline Dual-Number Forward-Mode Algorithmic Differentiation (`[DOS14-E4]`):**
Given any circuit `C : AlgCircuit R n` and direction `a : Fin n → R` over any commutative ring `R`,
constructs a `WellFormed` circuit computing `dirDeriv a 1 C.toMvPoly` (`dirDeriv1 a C.toMvPoly`)
in size `≤ 4 + 4 * C.numGates` (`numGates ≤ 3 + 4 * C.numGates`) and `formalDegree ≤ C.formalDegree`.
Replaces external Baur–Strassen oracle (`[BS83]`). -/
def dirDerivAlgCircuit {R : Type} [CommRing R] {n : Nat}
    (C : AlgCircuit R n) (a : Fin n → R) : AlgCircuit R n :=
  let st := C.gates.foldl (dirDerivStep a) (AlgBuilder.init R n, [])
  st.1.toCircuit (st.2.getD C.out (0, 0)).2

private theorem dirDerivFold_spec {R : Type} [CommRing R] {n : Nat} (a : Fin n → R) :
    ∀ (gs : List (AlgGate R n)) (b : AlgBuilder R n) (pairs : List (Nat × Nat))
      (vals : List (MvPolynomial (Fin n) R)) (degs : List Nat),
      b.Seeded →
      algGatesValid 0 b.gates = true →
      pairs.length = vals.length →
      pairs.length = degs.length →
      (∀ k < pairs.length,
        (pairs.getD k (0, 0)).1 < b.gates.length ∧
        (pairs.getD k (0, 0)).2 < b.gates.length ∧
        b.evalWire MvPolynomial.C MvPolynomial.X (pairs.getD k (0, 0)).1 = vals.getD k 0 ∧
        b.evalWire MvPolynomial.C MvPolynomial.X (pairs.getD k (0, 0)).2 =
          dirDeriv1 a (vals.getD k 0) ∧
        b.wireDeg (pairs.getD k (0, 0)).1 ≤ degs.getD k 0 ∧
        b.wireDeg (pairs.getD k (0, 0)).2 ≤ degs.getD k 0) →
      let st := gs.foldl (dirDerivStep a) (b, pairs)
      let outVals := evalAlgGates MvPolynomial.C MvPolynomial.X vals gs
      let outDegs := evalGateDegs degs gs
      st.1.Seeded ∧
      algGatesValid 0 st.1.gates = true ∧
      st.1.gates.length ≤ b.gates.length + 4 * gs.length ∧
      st.2.length = outVals.length ∧
      st.2.length = outDegs.length ∧
      (∀ k < st.2.length,
        (st.2.getD k (0, 0)).1 < st.1.gates.length ∧
        (st.2.getD k (0, 0)).2 < st.1.gates.length ∧
        st.1.evalWire MvPolynomial.C MvPolynomial.X (st.2.getD k (0, 0)).1 = outVals.getD k 0 ∧
        st.1.evalWire MvPolynomial.C MvPolynomial.X (st.2.getD k (0, 0)).2 =
          dirDeriv1 a (outVals.getD k 0) ∧
        st.1.wireDeg (st.2.getD k (0, 0)).1 ≤ outDegs.getD k 0 ∧
        st.1.wireDeg (st.2.getD k (0, 0)).2 ≤ outDegs.getD k 0)
  | [], b, pairs, vals, degs, hs, hv, hl1, hl2, hinv => by
      refine ⟨hs, hv, by simp, hl1, hl2, hinv⟩
  | g :: gs, b, pairs, vals, degs, hs, hv, hl1, hl2, hinv => by
      have hst := dirDerivStep_gates_spec a g b pairs hs hv
        (fun k hk => ⟨(hinv k hk).1, (hinv k hk).2.1⟩)
      dsimp only [List.foldl_cons, evalAlgGates, evalGateDegs]
      let st1 := dirDerivStep a (b, pairs) g
      have hb0_raw := AlgBuilder.Seeded.base_wires (S := R) hs (RingHom.id R) 0
      have hb0_lt : 0 < b.gates.length := Nat.lt_of_lt_of_le (by omega) hb0_raw.1
      have hb0_ev := (AlgBuilder.Seeded.base_wires hs MvPolynomial.C MvPolynomial.X).2
      have hget : ∀ idx : Nat, (pairs.getD idx (0, 0)).1 < b.gates.length ∧
          (pairs.getD idx (0, 0)).2 < b.gates.length ∧
          b.evalWire MvPolynomial.C MvPolynomial.X (pairs.getD idx (0, 0)).1 = vals.getD idx 0 ∧
          b.evalWire MvPolynomial.C MvPolynomial.X (pairs.getD idx (0, 0)).2 = dirDeriv1 a (vals.getD idx 0) ∧
          b.wireDeg (pairs.getD idx (0, 0)).1 ≤ degs.getD idx 0 ∧
          b.wireDeg (pairs.getD idx (0, 0)).2 ≤ degs.getD idx 0 := fun idx => by
        by_cases h : idx < pairs.length
        · exact hinv idx h
        · have hge1 : vals.length ≤ idx := by omega
          have hge2 : degs.length ≤ idx := by omega
          have hge3 : pairs.length ≤ idx := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1,
            List.getElem?_eq_none hge2, List.getElem?_eq_none hge3, Option.getD_none]
          exact ⟨hb0_lt, hb0_lt, hb0_ev.1, by rw [hb0_ev.1, dirDeriv1_zero_poly],
            by rw [hb0_ev.2.2.2.1], by rw [hb0_ev.2.2.2.1]⟩
      have hnew_eval :
          st1.1.evalWire MvPolynomial.C MvPolynomial.X (st1.2.getD pairs.length (0, 0)).1 =
            evalAlgGate MvPolynomial.C MvPolynomial.X vals g ∧
          st1.1.evalWire MvPolynomial.C MvPolynomial.X (st1.2.getD pairs.length (0, 0)).2 =
            dirDeriv1 a (evalAlgGate MvPolynomial.C MvPolynomial.X vals g) ∧
          st1.1.wireDeg (st1.2.getD pairs.length (0, 0)).1 ≤ evalGateDeg degs g ∧
          st1.1.wireDeg (st1.2.getD pairs.length (0, 0)).2 ≤ evalGateDeg degs g := by
        cases g with
        | const c =>
            have s1 := b.emitConst_spec c MvPolynomial.C MvPolynomial.X
            have hgd : st1.2.getD pairs.length (0, 0) = ((b.emitConst c).2, 0) := by
              dsimp [st1, dirDerivStep]; exact getD_snoc _ _ _
            dsimp only [st1, dirDerivStep] at *; rw [hgd]; dsimp only
            exact ⟨s1.2.2.2.1, by rw [s1.1.evalWire_eq hb0_lt, hb0_ev.1]; exact (dirDeriv1_C a c).symm,
              by rw [s1.2.2.2.2]; exact Nat.zero_le _,
              by rw [s1.1.wireDeg_eq hb0_lt, hb0_ev.2.2.2.1]; exact Nat.zero_le _⟩
        | var v =>
            have s1 := b.emitVar_spec v MvPolynomial.C MvPolynomial.X
            have s2 := (b.emitVar v).1.emitConst_spec (a v) MvPolynomial.C MvPolynomial.X
            have hgd : st1.2.getD pairs.length (0, 0) = ((b.emitVar v).2, ((b.emitVar v).1.emitConst (a v)).2) := by
              dsimp [st1, dirDerivStep]; exact getD_snoc _ _ _
            dsimp only [st1, dirDerivStep] at *; rw [hgd]; dsimp only [evalAlgGate, evalGateDeg]
            exact ⟨by rw [s2.1.evalWire_eq s1.2.2.1, s1.2.2.2.1], by rw [s2.2.2.2.1, dirDeriv1_X],
              by rw [s2.1.wireDeg_eq s1.2.2.1, s1.2.2.2.2], by rw [s2.2.2.2.2]; exact Nat.zero_le _⟩
        | add i j =>
            have hi := hget i; have hj := hget j
            let r1 := b.emitAdd (pairs.getD i (0, 0)).1 (pairs.getD j (0, 0)).1
            have s1 := b.emitAdd_spec (pairs.getD i (0, 0)).1 (pairs.getD j (0, 0)).1 MvPolynomial.C MvPolynomial.X
            have s2 := r1.1.emitAdd_spec (pairs.getD i (0, 0)).2 (pairs.getD j (0, 0)).2 MvPolynomial.C MvPolynomial.X
            have hgd : st1.2.getD pairs.length (0, 0) =
                (r1.2, (r1.1.emitAdd (pairs.getD i (0, 0)).2 (pairs.getD j (0, 0)).2).2) := by
              dsimp [st1, dirDerivStep]; exact getD_snoc _ _ _
            dsimp only [st1, dirDerivStep] at *; rw [hgd]; dsimp only [evalAlgGate, evalGateDeg]
            exact ⟨by rw [s2.1.evalWire_eq s1.2.2.1, s1.2.2.2.1, hi.2.2.1, hj.2.2.1],
              by rw [s2.2.2.2.1, s1.1.evalWire_eq hi.2.1, s1.1.evalWire_eq hj.2.1, hi.2.2.2.1, hj.2.2.2.1,
                dirDeriv1_add],
              by rw [s2.1.wireDeg_eq s1.2.2.1, s1.2.2.2.2]; exact max_le_max_nat hi.2.2.2.2.1 hj.2.2.2.2.1,
              by rw [s2.2.2.2.2, s1.1.wireDeg_eq hi.2.1, s1.1.wireDeg_eq hj.2.1]
                 exact max_le_max_nat hi.2.2.2.2.2 hj.2.2.2.2.2⟩
        | mul i j =>
            have hi := hget i; have hj := hget j
            let r1 := b.emitMul (pairs.getD i (0, 0)).1 (pairs.getD j (0, 0)).1
            let r2 := r1.1.emitMul (pairs.getD i (0, 0)).2 (pairs.getD j (0, 0)).1
            let r3 := r2.1.emitMul (pairs.getD i (0, 0)).1 (pairs.getD j (0, 0)).2
            have s1 := b.emitMul_spec (pairs.getD i (0, 0)).1 (pairs.getD j (0, 0)).1 MvPolynomial.C MvPolynomial.X
            have s2 := r1.1.emitMul_spec (pairs.getD i (0, 0)).2 (pairs.getD j (0, 0)).1 MvPolynomial.C MvPolynomial.X
            have p12 := s1.1.trans s2.1
            have s3 := r2.1.emitMul_spec (pairs.getD i (0, 0)).1 (pairs.getD j (0, 0)).2 MvPolynomial.C MvPolynomial.X
            have s4 := r3.1.emitAdd_spec r2.2 r3.2 MvPolynomial.C MvPolynomial.X
            have p234 := s2.1.trans (s3.1.trans s4.1)
            have hgd : st1.2.getD pairs.length (0, 0) = (r1.2, (r3.1.emitAdd r2.2 r3.2).2) := by
              dsimp [st1, dirDerivStep]; exact getD_snoc _ _ _
            dsimp only [st1, dirDerivStep] at *; rw [hgd]; dsimp only [evalAlgGate, evalGateDeg]
            exact ⟨by rw [p234.evalWire_eq s1.2.2.1, s1.2.2.2.1, hi.2.2.1, hj.2.2.1],
              by rw [s4.2.2.2.1, s3.1.evalWire_eq s2.2.2.1, s2.2.2.2.1, s1.1.evalWire_eq hi.2.1,
                s1.1.evalWire_eq hj.1, s3.2.2.2.1, p12.evalWire_eq hi.1, p12.evalWire_eq hj.2.1,
                hi.2.2.1, hj.2.2.1, hi.2.2.2.1, hj.2.2.2.1, dirDeriv1_mul],
              by rw [p234.wireDeg_eq s1.2.2.1, s1.2.2.2.2]; exact Nat.add_le_add hi.2.2.2.2.1 hj.2.2.2.2.1,
              by rw [s4.2.2.2.2, s3.1.wireDeg_eq s2.2.2.1, s2.2.2.2.2, s1.1.wireDeg_eq hi.2.1,
                   s1.1.wireDeg_eq hj.1, s3.2.2.2.2, p12.wireDeg_eq hi.1, p12.wireDeg_eq hj.2.1]
                 exact Nat.max_le.mpr ⟨Nat.add_le_add hi.2.2.2.2.2 hj.2.2.2.2.1,
                   Nat.add_le_add hi.2.2.2.2.1 hj.2.2.2.2.2⟩⟩
      have hinv' : ∀ k < st1.2.length,
          (st1.2.getD k (0, 0)).1 < st1.1.gates.length ∧ (st1.2.getD k (0, 0)).2 < st1.1.gates.length ∧
          st1.1.evalWire MvPolynomial.C MvPolynomial.X (st1.2.getD k (0, 0)).1 =
            (vals ++ [evalAlgGate MvPolynomial.C MvPolynomial.X vals g]).getD k 0 ∧
          st1.1.evalWire MvPolynomial.C MvPolynomial.X (st1.2.getD k (0, 0)).2 =
            dirDeriv1 a ((vals ++ [evalAlgGate MvPolynomial.C MvPolynomial.X vals g]).getD k 0) ∧
          st1.1.wireDeg (st1.2.getD k (0, 0)).1 ≤ (degs ++ [evalGateDeg degs g]).getD k 0 ∧
          st1.1.wireDeg (st1.2.getD k (0, 0)).2 ≤ (degs ++ [evalGateDeg degs g]).getD k 0 := fun k hk => by
        have hlt := hst.2.2.2.2.2 k hk; have hlen_st1 : st1.2.length = pairs.length + 1 := hst.2.2.2.2.1
        by_cases hkp : k < pairs.length
        · have hk1 : k < vals.length := by omega
          have hk2 : k < degs.length := by omega
          have hpre := hinv k hkp
          have hst1_eq : st1.2.getD k (0, 0) = pairs.getD k (0, 0) := by
            cases g <;> simp [st1, dirDerivStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hkp]
          refine ⟨hlt.1, hlt.2,
            by rw [hst1_eq, hst.1.evalWire_eq hpre.1, hpre.2.2.1];
               simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk1],
            by rw [hst1_eq, hst.1.evalWire_eq hpre.2.1, hpre.2.2.2.1];
               simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk1],
            by rw [hst1_eq, hst.1.wireDeg_eq hpre.1];
               simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk2]; exact hpre.2.2.2.2.1,
            by rw [hst1_eq, hst.1.wireDeg_eq hpre.2.1];
               simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk2]; exact hpre.2.2.2.2.2⟩
        · have hkeq : k = pairs.length := by omega
          subst hkeq
          have hgd1 := getD_snoc vals (evalAlgGate MvPolynomial.C MvPolynomial.X vals g) 0
          have hgd2 := getD_snoc degs (evalGateDeg degs g) 0
          rw [← hl1] at hgd1; rw [← hl2] at hgd2
          exact ⟨hlt.1, hlt.2, by rw [hnew_eval.1, hgd1], by rw [hnew_eval.2.1, hgd1],
            by rw [hgd2]; exact hnew_eval.2.2.1, by rw [hgd2]; exact hnew_eval.2.2.2⟩
      have ih := dirDerivFold_spec a gs st1.1 st1.2
        (vals ++ [evalAlgGate MvPolynomial.C MvPolynomial.X vals g]) (degs ++ [evalGateDeg degs g])
        hst.2.1 hst.2.2.1 (by rw [hst.2.2.2.2.1, List.length_append, List.length_singleton, hl1])
        (by rw [hst.2.2.2.2.1, List.length_append, List.length_singleton, hl2]) hinv'
      exact ⟨ih.1, ih.2.1, calc (gs.foldl (dirDerivStep a) st1).1.gates.length
          ≤ st1.1.gates.length + 4 * gs.length := ih.2.2.1
        _ ≤ b.gates.length + 4 + 4 * gs.length := Nat.add_le_add_right hst.2.2.2.1 _
        _ = b.gates.length + 4 * (g :: gs).length := by simp [List.length_cons]; ring,
        ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2⟩

/-- Soundness, `WellFormed`, size bound (`numGates ≤ 3 + 4 * C.numGates`), and degree bound
(`formalDegree ≤ C.formalDegree`) for `dirDerivAlgCircuit`. -/
theorem dirDerivAlgCircuit_spec {R : Type} [CommRing R] {n : Nat}
    (C : AlgCircuit R n) (a : Fin n → R) :
    (dirDerivAlgCircuit C a).WellFormed = true ∧
    (dirDerivAlgCircuit C a).toMvPoly = dirDeriv a 1 C.toMvPoly ∧
    (dirDerivAlgCircuit C a).numGates ≤ 3 + 4 * C.numGates ∧
    (dirDerivAlgCircuit C a).formalDegree ≤ C.formalDegree := by
  have hfold := dirDerivFold_spec a C.gates (AlgBuilder.init R n) [] [] []
    (AlgBuilder.init_seeded R n).1 (seed_base_valid R n) rfl rfl (fun _ hk => by simp at hk)
  let st := C.gates.foldl (dirDerivStep a) (AlgBuilder.init R n, [])
  have hinit : (AlgBuilder.init R n).gates.length = 3 := rfl
  have hst_len : st.1.gates.length ≤ 3 + 4 * C.numGates := by
    simpa [st, hinit, AlgCircuit.numGates] using hfold.2.2.1
  have hbase_raw := AlgBuilder.Seeded.base_wires hfold.1 (RingHom.id R) 0
  have hbase_lt : 0 < st.1.gates.length := Nat.lt_of_lt_of_le (by omega) hbase_raw.1
  have hbase_ev := (AlgBuilder.Seeded.base_wires hfold.1 MvPolynomial.C MvPolynomial.X).2
  have hidx : (st.2.getD C.out (0, 0)).2 < st.1.gates.length ∧
      st.1.evalWire MvPolynomial.C MvPolynomial.X (st.2.getD C.out (0, 0)).2 =
        dirDeriv1 a C.toMvPoly ∧
      st.1.wireDeg (st.2.getD C.out (0, 0)).2 ≤ C.formalDegree := by
    by_cases h : C.out < st.2.length
    · have hk := hfold.2.2.2.2.2 C.out h
      refine ⟨hk.2.1, ?_, ?_⟩
      · simpa [AlgCircuit.toMvPoly, AlgCircuit.evalHom] using hk.2.2.2.1
      · simpa [AlgCircuit.formalDegree] using hk.2.2.2.2.2
    · have hge1 : st.2.length ≤ C.out := by omega
      have hge2 : (evalAlgGates (R := R) MvPolynomial.C MvPolynomial.X [] C.gates).length ≤ C.out := by
        rw [← hfold.2.2.2.1]; exact hge1
      have hC0 : C.toMvPoly = 0 := by
        simp [AlgCircuit.toMvPoly, AlgCircuit.evalHom, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none hge2]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1, Option.getD_none]
      refine ⟨hbase_lt, ?_, ?_⟩
      · rw [hbase_ev.1, hC0, dirDeriv1_zero_poly]
      · rw [hbase_ev.2.2.2.1]; exact Nat.zero_le _
  refine ⟨?_, ?_, hst_len, hidx.2.2⟩
  · unfold dirDerivAlgCircuit AlgBuilder.toCircuit AlgCircuit.WellFormed
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hfold.2.1, hidx.1⟩
  · rw [dirDeriv_one]
    exact hidx.2.1

private def shiftStep {R : Type} {n : Nat} (a : Fin n → R)
    (st : AlgBuilder R n × List Nat) (g : AlgGate R n) : AlgBuilder R n × List Nat :=
  match g with
  | .const c => let r := st.1.emitConst c; (r.1, st.2 ++ [r.2])
  | .var v =>
      let r1 := st.1.emitVar v
      let r2 := r1.1.emitConst (a v)
      let r3 := r2.1.emitAdd r1.2 r2.2
      (r3.1, st.2 ++ [r3.2])
  | .add i j => let r := st.1.emitAdd (st.2.getD i 0) (st.2.getD j 0); (r.1, st.2 ++ [r.2])
  | .mul i j => let r := st.1.emitMul (st.2.getD i 0) (st.2.getD j 0); (r.1, st.2 ++ [r.2])

/-- Shift every variable `v` in circuit `C` by `a v` (`x ↦ x + a`), preserving `WellFormed`,
`formalDegree ≤ C.formalDegree`, and `numGates ≤ 3 + 3 * C.numGates`. -/
def shiftAlgCircuit {R : Type} [CommRing R] {n : Nat}
    (C : AlgCircuit R n) (a : Fin n → R) : AlgCircuit R n :=
  let folded := C.gates.foldl (shiftStep a) (AlgBuilder.init R n, [])
  folded.1.toCircuit (folded.2.getD C.out 0)

/-- Well-formedness, semantics, degree bound, and gate bound for `shiftAlgCircuit`. -/
theorem shiftAlgCircuit_spec {R : Type} [CommRing R] {n : Nat}
    (C : AlgCircuit R n) (a : Fin n → R) :
    (shiftAlgCircuit C a).WellFormed = true ∧
    (shiftAlgCircuit C a).toMvPoly = shiftHom a C.toMvPoly ∧
    (shiftAlgCircuit C a).formalDegree ≤ C.formalDegree ∧
    (shiftAlgCircuit C a).numGates ≤ 3 + 3 * C.numGates := by
  have hfold : ∀ (gs : List (AlgGate R n)) (b : AlgBuilder R n) (ws : List Nat)
      (vals : List (MvPolynomial (Fin n) R)) (degs : List Nat),
      b.Seeded → algGatesValid 0 b.gates = true →
      ws.length = vals.length → ws.length = degs.length →
      (∀ k < ws.length, ws.getD k 0 < b.gates.length ∧
        b.evalWire MvPolynomial.C MvPolynomial.X (ws.getD k 0) = vals.getD k 0 ∧
        b.wireDeg (ws.getD k 0) ≤ degs.getD k 0) →
      let res := gs.foldl (shiftStep a) (b, ws)
      let outVals := evalAlgGates MvPolynomial.C (fun v => MvPolynomial.X v + MvPolynomial.C (a v))
        vals gs
      let outDegs := evalGateDegs degs gs
      res.1.Seeded ∧ algGatesValid 0 res.1.gates = true ∧
      res.1.gates.length ≤ b.gates.length + 3 * gs.length ∧
      res.2.length = outVals.length ∧ res.2.length = outDegs.length ∧
      (∀ k < res.2.length, res.2.getD k 0 < res.1.gates.length ∧
        res.1.evalWire MvPolynomial.C MvPolynomial.X (res.2.getD k 0) = outVals.getD k 0 ∧
        res.1.wireDeg (res.2.getD k 0) ≤ outDegs.getD k 0) := by
    intro gs
    induction gs with
    | nil => intro b ws vals degs hs hv h1 h2 hinv; refine ⟨hs, hv, by simp, h1, h2, hinv⟩
    | cons g gs ih =>
        intro b ws vals degs hs hv h1 h2 hinv
        dsimp only [List.foldl_cons, evalAlgGates, evalGateDegs]
        have hb0_raw := AlgBuilder.Seeded.base_wires (S := R) hs (RingHom.id R) 0
        have hb0_lt : 0 < b.gates.length := Nat.lt_of_lt_of_le (by omega) hb0_raw.1
        have hb0_ev := (AlgBuilder.Seeded.base_wires hs MvPolynomial.C MvPolynomial.X).2
        have hget : ∀ idx : Nat, ws.getD idx 0 < b.gates.length ∧
            b.evalWire MvPolynomial.C MvPolynomial.X (ws.getD idx 0) = vals.getD idx 0 ∧
            b.wireDeg (ws.getD idx 0) ≤ degs.getD idx 0 := fun idx => by
          by_cases h : idx < ws.length
          · exact hinv idx h
          · have hge1 : vals.length ≤ idx := by omega
            have hge2 : degs.length ≤ idx := by omega
            have hge3 : ws.length ≤ idx := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1,
              List.getElem?_eq_none hge2, List.getElem?_eq_none hge3, Option.getD_none]
            exact ⟨hb0_lt, hb0_ev.1, by rw [hb0_ev.2.2.2.1]⟩
        let step := shiftStep a (b, ws) g
        have hstep : b.IsPrefix step.1 ∧ step.1.Seeded ∧ algGatesValid 0 step.1.gates = true ∧
            step.1.gates.length ≤ b.gates.length + 3 ∧ step.2.length = ws.length + 1 ∧
            (step.2.getD ws.length 0 < step.1.gates.length ∧
             step.1.evalWire MvPolynomial.C MvPolynomial.X (step.2.getD ws.length 0) =
               evalAlgGate MvPolynomial.C (fun v => MvPolynomial.X v + MvPolynomial.C (a v)) vals g ∧
             step.1.wireDeg (step.2.getD ws.length 0) ≤ evalGateDeg degs g) := by
          cases g with
          | const c =>
              have s1 := b.emitConst_spec c MvPolynomial.C MvPolynomial.X
              have hv1 := algGatesValid_push b (.const c) hv (by simp [AlgGate.valid])
              dsimp only [step, shiftStep]
              refine ⟨s1.1, hs.mono s1.1, hv1, by rw [s1.2.1]; omega, by simp,
                by rw [getD_snoc]; exact ⟨s1.2.2.1, s1.2.2.2.1, by rw [s1.2.2.2.2]; simp [evalGateDeg]⟩⟩
          | var v =>
              let r1 := b.emitVar v; let r2 := r1.1.emitConst (a v)
              have s1 := b.emitVar_spec v MvPolynomial.C MvPolynomial.X
              have hv1 := algGatesValid_push b (.var v) hv (by simp [AlgGate.valid])
              have s2 := r1.1.emitConst_spec (a v) MvPolynomial.C MvPolynomial.X
              have hv2 := algGatesValid_push r1.1 (.const (a v)) hv1 (by simp [AlgGate.valid])
              have s3 := r2.1.emitAdd_spec r1.2 r2.2 MvPolynomial.C MvPolynomial.X
              have hv3 := algGatesValid_push r2.1 (.add r1.2 r2.2) hv2
                (gate_valid_add (lt_of_lt_of_le s1.2.2.1 s2.1.length_le) s2.2.2.1)
              have p13 := s1.1.trans (s2.1.trans s3.1); dsimp only [step, shiftStep]
              refine ⟨p13, hs.mono p13, hv3, by rw [s3.2.1, s2.2.1, s1.2.1], by simp, ?_⟩
              rw [getD_snoc]
              exact ⟨s3.2.2.1, by rw [s3.2.2.2.1, s2.1.evalWire_eq s1.2.2.1, s1.2.2.2.1, s2.2.2.2.1]; rfl,
                by rw [s3.2.2.2.2, s2.1.wireDeg_eq s1.2.2.1, s1.2.2.2.2, s2.2.2.2.2]; simp [evalGateDeg]⟩
          | add i j =>
              have hi := hget i; have hj := hget j
              have s1 := b.emitAdd_spec (ws.getD i 0) (ws.getD j 0) MvPolynomial.C MvPolynomial.X
              have hv1 := algGatesValid_push b (.add (ws.getD i 0) (ws.getD j 0)) hv (gate_valid_add hi.1 hj.1)
              dsimp only [step, shiftStep]
              refine ⟨s1.1, hs.mono s1.1, hv1, by rw [s1.2.1]; omega, by simp, ?_⟩
              rw [getD_snoc]
              exact ⟨s1.2.2.1, by rw [s1.2.2.2.1, hi.2.1, hj.2.1]; rfl,
                by rw [s1.2.2.2.2]; dsimp only [evalGateDeg]; exact max_le_max_nat hi.2.2 hj.2.2⟩
          | mul i j =>
              have hi := hget i; have hj := hget j
              have s1 := b.emitMul_spec (ws.getD i 0) (ws.getD j 0) MvPolynomial.C MvPolynomial.X
              have hv1 := algGatesValid_push b (.mul (ws.getD i 0) (ws.getD j 0)) hv (gate_valid_mul hi.1 hj.1)
              dsimp only [step, shiftStep]
              refine ⟨s1.1, hs.mono s1.1, hv1, by rw [s1.2.1]; omega, by simp, ?_⟩
              rw [getD_snoc]
              exact ⟨s1.2.2.1, by rw [s1.2.2.2.1, hi.2.1, hj.2.1]; rfl,
                by rw [s1.2.2.2.2]; exact Nat.add_le_add hi.2.2 hj.2.2⟩
        have hinv' : ∀ k < step.2.length, step.2.getD k 0 < step.1.gates.length ∧
            step.1.evalWire MvPolynomial.C MvPolynomial.X (step.2.getD k 0) = (vals ++
              [evalAlgGate MvPolynomial.C (fun v => MvPolynomial.X v + MvPolynomial.C (a v)) vals g]).getD k 0 ∧
            step.1.wireDeg (step.2.getD k 0) ≤ (degs ++ [evalGateDeg degs g]).getD k 0 := fun k hk => by
          by_cases hkp : k < ws.length
          · have hk1 : k < vals.length := by omega
            have hk2 : k < degs.length := by omega
            have hpre := hinv k hkp
            have hst_eq : step.2.getD k 0 = ws.getD k 0 := by
              cases g <;> simp [step, shiftStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hkp]
            refine ⟨lt_of_lt_of_le (hst_eq ▸ hpre.1) hstep.1.length_le,
              by rw [hst_eq, hstep.1.evalWire_eq hpre.1, hpre.2.1]
                 simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk1],
              by rw [hst_eq, hstep.1.wireDeg_eq hpre.1]
                 simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk2]; exact hpre.2.2⟩
          · have hkeq : k = ws.length := by omega
            subst hkeq
            have hgd1 := getD_snoc vals
              (evalAlgGate MvPolynomial.C (fun v => MvPolynomial.X v + MvPolynomial.C (a v)) vals g) 0
            have hgd2 := getD_snoc degs (evalGateDeg degs g) 0
            rw [← h1] at hgd1; rw [← h2] at hgd2; rw [hgd1, hgd2]; exact hstep.2.2.2.2.2
        have hrec := ih step.1 step.2
          (vals ++ [evalAlgGate MvPolynomial.C (fun v => MvPolynomial.X v + MvPolynomial.C (a v)) vals g])
          (degs ++ [evalGateDeg degs g]) hstep.2.1 hstep.2.2.1
          (by rw [hstep.2.2.2.2.1, List.length_append, List.length_singleton, h1])
          (by rw [hstep.2.2.2.2.1, List.length_append, List.length_singleton, h2]) hinv'
        exact ⟨hrec.1, hrec.2.1, calc _ ≤ step.1.gates.length + 3 * gs.length := hrec.2.2.1
          _ ≤ b.gates.length + 3 + 3 * gs.length := Nat.add_le_add_right hstep.2.2.2.1 _
          _ = b.gates.length + 3 * (g :: gs).length := by simp [List.length_cons]; ring,
          hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2⟩
  have hfinal := hfold C.gates (AlgBuilder.init R n) [] [] [] (AlgBuilder.init_seeded R n).1
    (seed_base_valid R n) rfl rfl (fun _ hk => by simp at hk)
  let folded := C.gates.foldl (shiftStep a) (AlgBuilder.init R n, [])
  have hinit_len : (AlgBuilder.init R n).gates.length = 3 := rfl
  have hnum : folded.1.gates.length ≤ 3 + 3 * C.numGates := by
    simpa [folded, hinit_len, AlgCircuit.numGates] using hfinal.2.2.1
  have hbase_raw := AlgBuilder.Seeded.base_wires hfinal.1 (RingHom.id R) 0
  have hbase_lt : 0 < folded.1.gates.length := Nat.lt_of_lt_of_le (by omega) hbase_raw.1
  have hbase_ev := (AlgBuilder.Seeded.base_wires hfinal.1 MvPolynomial.C MvPolynomial.X).2
  have hout : (folded.2.getD C.out 0) < folded.1.gates.length ∧
      folded.1.evalWire MvPolynomial.C MvPolynomial.X (folded.2.getD C.out 0) = shiftHom a C.toMvPoly ∧
      folded.1.wireDeg (folded.2.getD C.out 0) ≤ C.formalDegree := by
    have hsh_eq : (evalAlgGates MvPolynomial.C (fun v => MvPolynomial.X v + MvPolynomial.C (a v)) [] C.gates).getD
        C.out 0 = shiftHom a C.toMvPoly := by
      change C.evalHom MvPolynomial.C (fun v => MvPolynomial.X v + MvPolynomial.C (a v)) = shiftHom a C.toMvPoly
      rw [← C.eval₂Hom_toMvPoly (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
        (fun v => MvPolynomial.X v + MvPolynomial.C (a v))]
      simp only [MvPolynomial.coe_eval₂Hom]
      induction C.toMvPoly using MvPolynomial.induction_on with
      | C c => simp | add p q hp hq => simp [map_add, hp, hq] | mul_X p v hp => simp [map_mul, hp]
    by_cases h : C.out < folded.2.length
    · have hk := hfinal.2.2.2.2.2 C.out h
      exact ⟨hk.1, by rw [hk.2.1, hsh_eq], by simpa [AlgCircuit.formalDegree] using hk.2.2⟩
    · have hge1 : folded.2.length ≤ C.out := by omega
      have hge2 : (evalAlgGates MvPolynomial.C
          (fun v => MvPolynomial.X v + MvPolynomial.C (a v)) [] C.gates).length ≤ C.out := by
        rw [← hfinal.2.2.2.1]; exact hge1
      have h0 : shiftHom a C.toMvPoly = 0 := by
        rw [← hsh_eq]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge2]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1, Option.getD_none]
      exact ⟨hbase_lt, by rw [hbase_ev.1, h0], by rw [hbase_ev.2.2.2.1]; exact Nat.zero_le _⟩
  refine ⟨?_, hout.2.1, hout.2.2, hnum⟩
  · unfold shiftAlgCircuit AlgBuilder.toCircuit AlgCircuit.WellFormed
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hfinal.2.1, hout.1⟩

/-- **`Theorem 3.7` (Strassen Homogenization on Algebraic Circuits):**
Extracts the degree-`k` homogeneous component `H^k(C.toMvPoly)` over any field `F` using
`VSBRDepthReduction.strassenHomogenizeAt` (`size ≤ 2 * (C.numGates * (D + 1)^2 + 1) + 1`). -/
def strassenHomogCircuit {F : Type} [Field F] {n : Nat}
    (C : AlgCircuit F n) (D k : Nat) : AlgCircuit F n :=
  arithDAGToAlgCircuit (homogArithDAGToArithDAG
    (strassenHomogenizeAt (algCircuitToArithDAG C) D k))

/-- Well-formedness, homogeneous semantics, and quadratic size bound for `strassenHomogCircuit`. -/
theorem strassenHomogCircuit_spec {F : Type} [Field F] {n : Nat}
    {C : AlgCircuit F n} (hWF : C.WellFormed = true) (D k : Nat) (hk : k ≤ D) :
    (strassenHomogCircuit C D k).WellFormed = true ∧
    (strassenHomogCircuit C D k).toMvPoly = MvPolynomial.homogeneousComponent k C.toMvPoly ∧
    (strassenHomogCircuit C D k).size ≤ 2 * (C.numGates * (D + 1) ^ 2 + 1) + 1 := by
  let D_dag := algCircuitToArithDAG C
  have hdag := algCircuitToArithDAG_spec C
  have hstr := (strassen_homogenization D_dag (hdag.1 hWF) D).1 k hk
  let H_dag := strassenHomogenizeAt D_dag D k
  have hhom := homogArithDAGToArithDAG_spec H_dag hstr.1
  have hcirc := arithDAGToAlgCircuit_spec (homogArithDAGToArithDAG H_dag)
  refine ⟨hcirc.1 hhom.1, ?_, ?_⟩
  · unfold strassenHomogCircuit
    rw [hcirc.2.2.2.2, hhom.2.2, hstr.2.2.2, hdag.2.2.2.2]
  · calc (strassenHomogCircuit C D k).size
        = (homogArithDAGToArithDAG H_dag).size + 1 := hcirc.2.1
      _ ≤ 2 * H_dag.size + 1 := Nat.add_le_add_right hhom.2.1 1
      _ ≤ 2 * (D_dag.size * (D + 1) ^ 2 + 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 2 hstr.2.1) 1
      _ = 2 * (C.numGates * (D + 1) ^ 2 + 1) + 1 := by rw [hdag.2.1]

/-- **`Corollary 3.8` (Higher-Order Directional Component Circuit via `Observation 3.6`):**
Computes `dirDerivHomog a r k C.toMvPoly` (`r ≤ k ≤ D`, `CharZero F ∨ D < ringChar F`) as
`r! • H^{k - r}(H^k(C)(x + a))` using `strassenHomogCircuit`, `shiftAlgCircuit`, and `algCircuitSmul`. -/
def higherDirDerivAlgCircuit {F : Type} [Field F] {n : Nat}
    (C : AlgCircuit F n) (D r k : Nat) (a : Fin n → F) : AlgCircuit F n :=
  algCircuitSmul (r.factorial : F)
    (strassenHomogCircuit (shiftAlgCircuit (strassenHomogCircuit C D k) a) k (k - r))

/-- Exact `dirDerivHomog a r k` semantics for `higherDirDerivAlgCircuit`. -/
theorem higherDirDerivAlgCircuit_spec {F : Type} [Field F] {n D r k : Nat}
    (hchar : CharZero F ∨ D < ringChar F)
    {C : AlgCircuit F n} (hWF : C.WellFormed = true)
    (hr : r ≤ k) (hkD : k ≤ D) (a : Fin n → F) :
    (higherDirDerivAlgCircuit C D r k a).toMvPoly = dirDerivHomog a r k C.toMvPoly := by
  unfold higherDirDerivAlgCircuit
  have hs1 := strassenHomogCircuit_spec hWF D k hkD
  have hsh := shiftAlgCircuit_spec (strassenHomogCircuit C D k) a
  have hs2 := strassenHomogCircuit_spec hsh.1 k (k - r) (Nat.sub_le k r)
  have hsm := algCircuitSmul_spec ((r.factorial : Nat) : F)
    (strassenHomogCircuit (shiftAlgCircuit (strassenHomogCircuit C D k) a) k (k - r))
  rw [hsm.2.1, hs2.2.1, hsh.2.1, hs1.2.1]
  have hchar_k : CharZero F ∨ k < ringChar F := hchar.imp id (fun h => lt_of_le_of_lt hkD h)
  exact (observation_3_6 hchar_k hr a C.toMvPoly).symm

private theorem isHomogeneous_zero_eq_C_local {R : Type} [CommRing R] {n : Nat}
    {f : MvPolynomial (Fin n) R} (hf : f.IsHomogeneous 0) :
    f = MvPolynomial.C (f.coeff 0) := by
  ext μ
  by_cases hμ : μ = 0
  · subst hμ; simp
  · have hne : (0 : Fin n →₀ ℕ) ≠ μ := Ne.symm hμ
    simp only [MvPolynomial.coeff_C, hne, ite_false]
    by_cases hnz : f.coeff μ = 0
    · exact hnz
    · exfalso
      have hsum := hf hnz
      rw [Finsupp.weight_apply, Finsupp.sum] at hsum
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hsum
      exact hμ (Finsupp.ext fun i => by
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        by_contra hi0
        have hle : μ i ≤ ∑ x ∈ μ.support, μ x :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi0)
        omega)

private theorem homogeneousComponent_eq_zero_of_isHomogeneous_ne_local' {R : Type} [CommRing R]
    {n d r : Nat} {f : MvPolynomial (Fin n) R} (hf : f.IsHomogeneous d) (hne : d ≠ r) :
    MvPolynomial.homogeneousComponent r f = 0 := by
  ext μ
  rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with h
  · by_cases h0 : f.coeff μ = 0
    · exact h0
    · exfalso
      have hd := hf h0
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hd
      rw [Finsupp.degree_eq_sum] at h
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hd
      exact hne (hd.symm.trans h)
  · rfl

private theorem homogeneousComponent_dirDeriv1 {R : Type} [CommRing R] {n : Nat}
    (a : Fin n → R) (i : Nat) (f : MvPolynomial (Fin n) R) :
    MvPolynomial.homogeneousComponent i (dirDeriv1 a f) = dirDerivHomog a 1 (i + 1) f := by
  unfold dirDerivHomog
  rw [dirDeriv_one]
  have hf_sum : f = ∑ j ∈ Finset.range (f.totalDegree + 1),
      MvPolynomial.homogeneousComponent j f :=
    (MvPolynomial.sum_homogeneousComponent f).symm
  have hrhs : dirDeriv1 a f = ∑ j ∈ Finset.range (f.totalDegree + 1),
      dirDeriv1 a (MvPolynomial.homogeneousComponent j f) := by
    conv_lhs => rw [hf_sum]
    unfold dirDeriv1
    simp_rw [map_sum, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hrhs, map_sum]
  have hterm : ∀ j ∈ Finset.range (f.totalDegree + 1),
      MvPolynomial.homogeneousComponent i
        (dirDeriv1 a (MvPolynomial.homogeneousComponent j f)) =
      if j = i + 1 then dirDeriv1 a (MvPolynomial.homogeneousComponent (i + 1) f) else 0 := by
    intro j _
    have hj := (dirDeriv_isHomogeneous a 1 j
      (MvPolynomial.homogeneousComponent_isHomogeneous j f)).1
    rw [dirDeriv_one] at hj
    by_cases hjeq : j = i + 1
    · subst hjeq
      simp only [↓reduceIte, Nat.add_sub_cancel] at hj ⊢
      exact MvPolynomial.homogeneousComponent_eq_self hj
    · simp only [hjeq, ↓reduceIte]
      by_cases hj0 : j = 0
      · subst hj0
        have hz := isHomogeneous_zero_eq_C_local
          (MvPolynomial.homogeneousComponent_isHomogeneous (R := R) 0 f)
        rw [hz, dirDeriv1_C, map_zero]
      · exact homogeneousComponent_eq_zero_of_isHomogeneous_ne_local' hj (by omega)
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : i + 1 ≤ f.totalDegree
  · rw [Finset.sum_eq_single (i + 1)]
    · simp
    · intro j _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · have hlt : f.totalDegree < i + 1 := by omega
    rw [MvPolynomial.homogeneousComponent_eq_zero (i + 1) f hlt, dirDeriv1_zero_poly]
    exact Finset.sum_eq_zero fun j hj => by
      have hjlt := Finset.mem_range.mp hj
      simp [show j ≠ i + 1 by omega]

/-- First-order directional derivative component circuit `dirDerivHomog a 1 k C.toMvPoly`
using `dirDerivAlgCircuit` (`AD`) and `strassenHomogCircuit` (`formalDegree`-unconstrained
for `WhiteBoxPIT`). -/
def dirDeriv1HomogAlgCircuit {F : Type} [Field F] {n : Nat}
    (C : AlgCircuit F n) (D k : Nat) (a : Fin n → F) : AlgCircuit F n :=
  match k with
  | 0 => AlgCircuit.const n 0
  | k' + 1 => strassenHomogCircuit (dirDerivAlgCircuit C a) D k'

/-- Well-formedness and `dirDerivHomog a 1 k` semantics for `dirDeriv1HomogAlgCircuit`. -/
theorem dirDeriv1HomogAlgCircuit_spec {F : Type} [Field F] {n D k : Nat}
    {C : AlgCircuit F n} (hk : k ≤ D) (a : Fin n → F) :
    (dirDeriv1HomogAlgCircuit C D k a).WellFormed = true ∧
    (dirDeriv1HomogAlgCircuit C D k a).toMvPoly = dirDerivHomog a 1 k C.toMvPoly := by
  cases k with
  | zero =>
      refine ⟨by simp [dirDeriv1HomogAlgCircuit, AlgCircuit.const, AlgCircuit.WellFormed,
        algGatesValid, AlgGate.valid], ?_⟩
      simp only [dirDeriv1HomogAlgCircuit, dirDerivHomog, dirDeriv_one]
      have hz := isHomogeneous_zero_eq_C_local
        (MvPolynomial.homogeneousComponent_isHomogeneous (R := F) 0 C.toMvPoly)
      rw [hz, dirDeriv1_C]
      simp [AlgCircuit.toMvPoly, AlgCircuit.const, AlgCircuit.evalHom, evalAlgGates, evalAlgGate]
  | succ k' =>
      have hd := dirDerivAlgCircuit_spec C a
      have hs := strassenHomogCircuit_spec hd.1 D k' (by omega)
      refine ⟨hs.1, ?_⟩
      rw [dirDeriv1HomogAlgCircuit, hs.2.1, hd.2.1, dirDeriv_one, homogeneousComponent_dirDeriv1]

/-- Interpolating circuit for `H^k(C)` using `nodes : Fin (D + 1) → F` (preserves
`formalDegree ≤ C.formalDegree` when used with `ExplicitHSG` / `WhiteBoxPIT`). -/
def interpHomogCircuit {F : Type} [Field F] [DecidableEq F] {n D : Nat}
    (nodes : Fin (D + 1) → F) (C : AlgCircuit F n) (k : Nat) : AlgCircuit F n :=
  let scaled (j : Fin (D + 1)) : AlgCircuit F n :=
    C.subst (fun v => ⟨[.const (nodes j), .var v, .mul 0 1], 2⟩)
  (List.finRange (D + 1)).foldr (fun j acc =>
    algCircuitAdd (algCircuitSmul (interpCoeff nodes k j) (scaled j)) acc)
    (AlgCircuit.const n 0)

private theorem eval₂_smul_of_isHomogeneous {R : Type} [CommRing R] {n d : Nat}
    {p : MvPolynomial (Fin n) R} (hp : p.IsHomogeneous d) (c : R) :
    MvPolynomial.eval₂ MvPolynomial.C (fun v => c • MvPolynomial.X v) p = (c ^ d) • p := by
  have hsum := MvPolynomial.as_sum p
  conv_lhs => rw [hsum]
  rw [MvPolynomial.eval₂_sum]
  calc ∑ μ ∈ p.support, MvPolynomial.eval₂ MvPolynomial.C (fun v => c • MvPolynomial.X v)
        (MvPolynomial.monomial μ (p.coeff μ))
      = ∑ μ ∈ p.support, (c ^ d) • MvPolynomial.monomial μ (p.coeff μ) := by
          refine Finset.sum_congr rfl fun μ hμ => ?_
          rw [MvPolynomial.eval₂_monomial, Finsupp.prod]
          have hdeg : ∑ i ∈ μ.support, μ i = d := by
            have hd := hp (MvPolynomial.mem_support_iff.mp hμ)
            simpa [Finsupp.weight_apply, Finsupp.sum] using hd
          have hprod : (∏ i ∈ μ.support, (c • MvPolynomial.X i) ^ μ i) =
              MvPolynomial.C (c ^ d) * (μ.prod fun i e => MvPolynomial.X i ^ e) := by
            simp only [MvPolynomial.smul_eq_C_mul, mul_pow, Finset.prod_mul_distrib,
              ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum, hdeg, Finsupp.prod]
          rw [hprod, MvPolynomial.smul_eq_C_mul, MvPolynomial.monomial_eq]
          ring
    _ = (c ^ d) • p := by rw [← Finset.smul_sum, ← hsum]

/-- Homogeneous component semantics, degree bound, and size bound for `interpHomogCircuit`. -/
theorem interpHomogCircuit_spec {F : Type} [Field F] [DecidableEq F] {n D : Nat}
    {nodes : Fin (D + 1) → F} (hinj : Function.Injective nodes)
    (C : AlgCircuit F n) (hdeg : C.formalDegree ≤ D) (k : Nat) :
    (interpHomogCircuit nodes C k).toMvPoly = MvPolynomial.homogeneousComponent k C.toMvPoly ∧
    (interpHomogCircuit nodes C k).formalDegree ≤ D ∧
    (interpHomogCircuit nodes C k).size ≤ (D + 1) * (C.size + 6 * n + 16) + 2 := by
  let sub (j : Fin (D + 1)) (v : Fin n) : AlgCircuit F n := ⟨[.const (nodes j), .var v, .mul 0 1], 2⟩
  have hsub_deg : ∀ j v, (sub j v).formalDegree ≤ 1 := fun j v => by
    simp [sub, AlgCircuit.formalDegree, evalGateDegs, evalGateDeg]
  have hscaled_deg : ∀ j, (C.subst (sub j)).formalDegree ≤ D := fun j =>
    (C.formalDegree_subst_le (sub j) 1 (hsub_deg j)).trans (by simpa using hdeg)
  have hscaled_sz : ∀ j, (C.subst (sub j)).size ≤ C.size + 4 * n + 3 := fun j => by
    have hs := C.size_subst_le (sub j)
    have hsum : sumSubNumGates (sub j) = 3 * n := by
      simp [sumSubNumGates, sub, AlgCircuit.numGates, List.map_const', List.sum_replicate, smul_eq_mul]; ring
    omega
  have hscaled_mv : ∀ j, (C.subst (sub j)).toMvPoly =
      MvPolynomial.eval₂ MvPolynomial.C (fun v => nodes j • MvPolynomial.X v) C.toMvPoly := fun j => by
    change (C.subst (sub j)).evalHom MvPolynomial.C MvPolynomial.X = _
    rw [AlgCircuit.evalHom_subst, ← AlgCircuit.eval₂Hom_toMvPoly]
    simp only [MvPolynomial.coe_eval₂Hom]; congr 1; ext v
    simp [sub, AlgCircuit.evalHom, evalAlgGates, evalAlgGate, MvPolynomial.smul_eq_C_mul]
  have hfold : ∀ (js : List (Fin (D + 1))),
      let R := js.foldr (fun j acc => algCircuitAdd (algCircuitSmul (interpCoeff nodes k j)
        (C.subst (sub j))) acc) (AlgCircuit.const n 0)
      R.toMvPoly = (js.map fun j => interpCoeff nodes k j • (C.subst (sub j)).toMvPoly).sum ∧
      R.formalDegree ≤ D ∧ R.size ≤ js.length * (C.size + 6 * n + 16) + 2 := fun js => by
    induction js with
    | nil =>
        refine ⟨by simp [AlgCircuit.toMvPoly, AlgCircuit.const, AlgCircuit.evalHom, evalAlgGates, evalAlgGate],
          by simp [AlgCircuit.const, AlgCircuit.formalDegree, evalGateDegs, evalGateDeg],
          by simp [AlgCircuit.const, AlgCircuit.size]⟩
    | cons j js ih =>
        let cur := algCircuitSmul (interpCoeff nodes k j) (C.subst (sub j))
        let rest := js.foldr (fun j acc => algCircuitAdd (algCircuitSmul (interpCoeff nodes k j)
          (C.subst (sub j))) acc) (AlgCircuit.const n 0)
        have hadd := algCircuitAdd_spec cur rest
        have hsm := algCircuitSmul_spec (interpCoeff nodes k j) (C.subst (sub j))
        have hcur_sz : cur.size ≤ C.size + 5 * n + 9 := by
          have hs := (algSmul1 F (interpCoeff nodes k j)).size_subst_le (fun _ => C.subst (sub j))
          have h1 : (algSmul1 F (interpCoeff nodes k j)).gates.length = 3 := rfl
          have hsum : sumSubNumGates (R := F) (n := 1) (m := n) (fun _ => C.subst (sub j)) =
              (C.subst (sub j)).gates.length := by simp [sumSubNumGates, AlgCircuit.numGates]
          have hsz := hscaled_sz j; simp only [AlgCircuit.size] at hsz hs ⊢
          dsimp [cur, algCircuitSmul]; rw [h1, hsum] at hs; omega
        refine ⟨by simp only [List.foldr_cons, List.map_cons, List.sum_cons]; rw [hadd.2.1, hsm.2.1, ih.1],
          hadd.2.2.1.trans (max_le (hsm.2.2.trans (hscaled_deg j)) ih.2.1), ?_⟩
        simp only [List.foldr_cons, List.length_cons]
        calc (algCircuitAdd cur rest).size ≤ cur.size + rest.size + n + 7 := hadd.2.2.2
          _ ≤ (C.size + 5 * n + 9) + (js.length * (C.size + 6 * n + 16) + 2) + n + 7 := by
              exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hcur_sz ih.2.2) (le_refl n)) (le_refl 7)
          _ = (js.length + 1) * (C.size + 6 * n + 16) + 2 := by ring
  have hf := hfold (List.finRange (D + 1)); simp only [List.length_finRange] at hf
  refine ⟨?_, hf.2.1, hf.2.2⟩; unfold interpHomogCircuit; rw [hf.1]
  have hsum : ((List.finRange (D + 1)).map fun j => interpCoeff nodes k j • (C.subst (sub j)).toMvPoly).sum =
      ∑ j : Fin (D + 1), interpCoeff nodes k j • (C.subst (sub j)).toMvPoly := by simp [Fin.sum_univ_def]
  rw [hsum]
  have hterm : ∀ j : Fin (D + 1), (C.subst (sub j)).toMvPoly =
      ∑ m ∈ Finset.range (C.toMvPoly.totalDegree + 1),
        (nodes j ^ m) • MvPolynomial.homogeneousComponent m C.toMvPoly := fun j => by
    rw [hscaled_mv j]; conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent C.toMvPoly]
    rw [MvPolynomial.eval₂_sum]; refine Finset.sum_congr rfl fun m _ => ?_
    exact eval₂_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous m C.toMvPoly) (nodes j)
  simp_rw [hterm, Finset.smul_sum, ← mul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have hcoef : ∀ m ∈ Finset.range (C.toMvPoly.totalDegree + 1),
      (∑ j : Fin (D + 1), (interpCoeff nodes k j * nodes j ^ m)) •
        MvPolynomial.homogeneousComponent m C.toMvPoly =
      (if m = k then 1 else 0) • MvPolynomial.homogeneousComponent m C.toMvPoly := by
    intro m hm
    have hmD : m ≤ D := by
      have := Finset.mem_range.mp hm
      have htd := C.totalDegree_toMvPoly_le.trans hdeg
      omega
    have hsp := interpCoeff_spec hinj ((Polynomial.natDegree_X_pow_le m).trans hmD) k
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow] at hsp
    rw [hsp]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [hmk, Ne.symm hmk]
  rw [Finset.sum_congr rfl hcoef]
  by_cases hk : k ≤ C.toMvPoly.totalDegree
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · have hlt : C.toMvPoly.totalDegree < k := by omega
    rw [MvPolynomial.homogeneousComponent_eq_zero k C.toMvPoly hlt]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmlt := Finset.mem_range.mp hm
    simp [show m ≠ k by omega]

/-- Interpolating circuit computing `dirDerivHomog (Pi.single t 1) 1 (i + 1) (shiftHom a C.toMvPoly)`
with `formalDegree ≤ C.formalDegree ≤ D` and size linear in `D * (C.size + n)`. -/
def interpDirDerivHomogCircuit {F : Type} [Field F] [DecidableEq F] {n D : Nat}
    (nodes : Fin (D + 1) → F) (C : AlgCircuit F n) (a : Fin n → F) (t : Fin n) (i : Nat) :
    AlgCircuit F n :=
  interpHomogCircuit nodes
    (dirDerivAlgCircuit (shiftAlgCircuit C a) (Pi.single (M := fun _ => F) t 1)) i

/-- Exact derivative-component semantics and size bound for `interpDirDerivHomogCircuit`. -/
theorem interpDirDerivHomogCircuit_spec {F : Type} [Field F] [DecidableEq F] {n D : Nat}
    {nodes : Fin (D + 1) → F} (hinj : Function.Injective nodes)
    (C : AlgCircuit F n) (hdeg : C.formalDegree ≤ D) (a : Fin n → F) (t : Fin n) (i : Nat) :
    (interpDirDerivHomogCircuit nodes C a t i).toMvPoly =
      dirDerivHomog (Pi.single (M := fun _ => F) t 1) 1 (i + 1) (shiftHom a C.toMvPoly) ∧
    (interpDirDerivHomogCircuit nodes C a t i).formalDegree ≤ D ∧
    (interpDirDerivHomogCircuit nodes C a t i).size ≤
      (D + 1) * (12 * C.size + 6 * n + 32) + 2 := by
  have hsh := shiftAlgCircuit_spec C a
  have hdd := dirDerivAlgCircuit_spec (shiftAlgCircuit C a) (Pi.single (M := fun _ => F) t 1)
  have hd_deg : (dirDerivAlgCircuit (shiftAlgCircuit C a)
      (Pi.single (M := fun _ => F) t 1)).formalDegree ≤ D :=
    hdd.2.2.2.trans (hsh.2.2.1.trans hdeg)
  have hi := interpHomogCircuit_spec hinj
    (dirDerivAlgCircuit (shiftAlgCircuit C a) (Pi.single (M := fun _ => F) t 1)) hd_deg i
  refine ⟨?_, hi.2.1, ?_⟩
  · rw [interpDirDerivHomogCircuit, hi.1, hdd.2.1, dirDeriv_one, hsh.2.1,
      homogeneousComponent_dirDeriv1]
  · have hsz_sh := hsh.2.2.2
    have hsz_dd := hdd.2.2.1
    have hsz : (dirDerivAlgCircuit (shiftAlgCircuit C a)
        (Pi.single (M := fun _ => F) t 1)).size ≤ 12 * C.size + 16 := by
      simp only [AlgCircuit.size, AlgCircuit.numGates] at hsz_sh hsz_dd ⊢
      omega
    calc (interpDirDerivHomogCircuit nodes C a t i).size
        ≤ (D + 1) * ((dirDerivAlgCircuit (shiftAlgCircuit C a)
            (Pi.single (M := fun _ => F) t 1)).size + 6 * n + 16) + 2 := hi.2.2
      _ ≤ (D + 1) * (12 * C.size + 6 * n + 32) + 2 := by
            apply Nat.add_le_add_right; apply Nat.mul_le_mul_left; omega

end DualNumberADAndStrassen

/-! ## Section 5: Repaired Algorithm 1 (`[DOS14-E1..E4]`, `[DOS14-CHAR]`, `Thm 1.5`, `Thm 1.6`) -/

section RepairedAlgorithm1

/-- Partial homogeneous agreement invariant: `H^i(shiftHom a f) = H^i(g)` for `k ≤ i ≤ D`. -/
def MatchesFrom {F : Type} [CommRing F] {n : Nat}
    (D k : Nat) (f g : MvPolynomial (Fin n) F) (a : Fin n → F) : Prop :=
  ∀ i : Nat, k ≤ i → i ≤ D →
    MvPolynomial.homogeneousComponent i (shiftHom a f) = MvPolynomial.homogeneousComponent i g

private theorem matchesFrom_top {F : Type} [Field F] {n : Nat} {D : Nat}
    (hchar : CharZero F ∨ D < ringChar F)
    {f g : MvPolynomial (Fin n) F} (hf_deg : f.totalDegree ≤ D) :
    (MatchesFrom D D f g 0 ↔
      MvPolynomial.homogeneousComponent D f = MvPolynomial.homogeneousComponent D g) ∧
    (MvPolynomial.homogeneousComponent D f ≠ MvPolynomial.homogeneousComponent D g →
      shiftCoset f g = ∅) := by
  constructor
  · constructor
    · intro hm; simpa [shiftHom_zero] using hm D (le_refl D) (le_refl D)
    · intro heq i hi1 hi2
      have : i = D := by omega
      subst this; simpa [shiftHom_zero] using heq
  · intro hne
    ext b
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hb
    change shiftHom b f = g at hb
    have hte := taylor_expansion_homogeneousComponent hchar b hf_deg (le_refl D)
    have hIcc : Finset.Icc D D = {D} := by ext j; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hIcc, Finset.sum_singleton, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_smul, dirDerivHomog, dirDeriv_zero] at hte
    rw [← hb, hte] at hne
    exact hne rfl

private theorem matchesFrom_zero_iff_mem {F : Type} [CommRing F] {n D : Nat}
    {f g : MvPolynomial (Fin n) F} (hf_deg : f.totalDegree ≤ D) (hg_deg : g.totalDegree ≤ D)
    {a : Fin n → F} (hm : MatchesFrom D 0 f g a) :
    a ∈ shiftCoset f g := by
  change shiftHom a f = g
  have hsum : ∀ p : MvPolynomial (Fin n) F, p.totalDegree ≤ D →
      p = ∑ i ∈ Finset.range (D + 1), MvPolynomial.homogeneousComponent i p := by
    intro p hp
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
    refine Finset.sum_subset (fun x hx => Finset.mem_range.mpr
      (Nat.lt_of_lt_of_le (Finset.mem_range.mp hx) (Nat.succ_le_succ hp))) fun i _ hni => ?_
    have hlt : p.totalDegree < i := by
      by_contra hc; exact hni (Finset.mem_range.mpr (by omega))
    exact MvPolynomial.homogeneousComponent_eq_zero i p hlt
  rw [hsum (shiftHom a f) ((totalDegree_shiftHom_le a f).trans hf_deg), hsum g hg_deg]
  exact Finset.sum_congr rfl fun i hi =>
    hm i (Nat.zero_le i) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

private theorem dirDerivHomog_zero {R : Type} [CommRing R] {n : Nat}
    (a : Fin n → R) (k : Nat) (f : MvPolynomial (Fin n) R) :
    dirDerivHomog a 0 k f = MvPolynomial.homogeneousComponent k f := by
  unfold dirDerivHomog; rw [dirDeriv_zero]

private theorem dirDerivHomog_eq_sum_single {R : Type} [CommRing R] {n : Nat}
    (u : Fin n → R) (k : Nat) (f : MvPolynomial (Fin n) R) :
    dirDerivHomog u 1 (k + 1) f =
      ∑ t : Fin n, u t • dirDerivHomog (Pi.single (M := fun _ => R) t 1) 1 (k + 1) f := by
  unfold dirDerivHomog
  simp only [dirDeriv_one]
  exact dirDeriv1_eq_sum_single u (MvPolynomial.homogeneousComponent (k + 1) f)

/-- Core forward soundness lemma for repaired Algorithm 1 (`[DOS14-E2]`):
if `MatchesFrom D (D - k + 1) f g a` (`1 ≤ k ≤ D`) and `u` solves Eq. `(8)` for
`D - k ≤ i ≤ D - 1`, then `MatchesFrom D (D - k) f g (a + u)`. -/
theorem alg1_step_sound {F : Type} [Field F] {n D k : Nat}
    (hchar : CharZero F ∨ D < ringChar F)
    {f g : MvPolynomial (Fin n) F} (hf_deg : f.totalDegree ≤ D)
    (hk1 : 1 ≤ k) (hkD : k ≤ D) {a u : Fin n → F}
    (hm : MatchesFrom D (D - k + 1) f g a)
    (hu : ∀ i : Nat, D - k ≤ i → i < D →
      dirDerivHomog u 1 (i + 1) (shiftHom a f) =
        MvPolynomial.homogeneousComponent i g -
          MvPolynomial.homogeneousComponent i (shiftHom a f)) :
    MatchesFrom D (D - k) f g (a + u) := by
  have hvanish : ∀ j : Nat, D - k + 2 ≤ j → j ≤ D → ∀ r : Nat, 1 ≤ r →
      dirDerivHomog u r j (shiftHom a f) = 0 := by
    intro j hj1 hjD r hr
    have heq := hu (j - 1) (by omega) (by omega)
    rw [show j - 1 + 1 = j by omega, hm (j - 1) (by omega) (by omega), sub_self] at heq
    unfold dirDerivHomog at heq ⊢
    have hdom := dirDeriv_domino u 0 (MvPolynomial.homogeneousComponent j (shiftHom a f))
      (by rw [heq, dirDeriv_one, dirDeriv1_zero_dir]) r hr
    rw [hdom, dirDeriv_zero_dir r hr]
  intro i hi1 hiD
  rw [add_comm a u, ← shiftHom_comp_add]
  have hte := taylor_expansion_homogeneousComponent hchar u
    ((totalDegree_shiftHom_le a f).trans hf_deg) hiD
  rw [hte]
  by_cases hi_eq : i = D - k
  · subst hi_eq
    have hsplit : Finset.Icc (D - k) D =
        insert (D - k) (insert (D - k + 1)
          ((Finset.Icc (D - k) D).filter fun j => D - k + 2 ≤ j)) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]; omega
    have hne : D - k ≠ D - k + 1 := by omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega)]
    have hrest : ∑ j ∈ (Finset.Icc (D - k) D).filter (fun j => D - k + 2 ≤ j),
        ((Nat.factorial (j - (D - k)) : F)⁻¹) •
          dirDerivHomog u (j - (D - k)) j (shiftHom a f) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hmem := Finset.mem_filter.mp hj
      rw [hvanish j hmem.2 (Finset.mem_Icc.mp hmem.1).2 (j - (D - k)) (by omega), smul_zero]
    rw [hrest, add_zero, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      dirDerivHomog_zero, show D - k + 1 - (D - k) = 1 by omega, Nat.factorial_one,
      Nat.cast_one, inv_one, one_smul, hu (D - k) (le_refl _) (by omega)]
    abel
  · have hm_i := hm i (by omega) hiD
    rw [Finset.sum_eq_single i]
    · simp [dirDerivHomog_zero, hm_i]
    · intro j hj hne
      have hj_icc := Finset.mem_Icc.mp hj
      rw [hvanish j (by omega) hj_icc.2 (j - i) (by omega), smul_zero]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_refl i, hiD⟩) hnot

/-- Core completeness lemma for repaired Algorithm 1 (`[DOS14-E2]`):
if `MatchesFrom D (D - k + 1) f g a` (`1 ≤ k ≤ D`) and `b ∈ shiftCoset f g`, then `b - a`
satisfies Eq. `(8)` for every `i` with `D - k ≤ i < D`. -/
theorem alg1_step_complete {F : Type} [Field F] {n D k : Nat}
    (hchar : CharZero F ∨ D < ringChar F)
    {f g : MvPolynomial (Fin n) F} (hf_deg : f.totalDegree ≤ D)
    (_hk1 : 1 ≤ k) (hkD : k ≤ D) {a b : Fin n → F}
    (hm : MatchesFrom D (D - k + 1) f g a) (hb : b ∈ shiftCoset f g) :
    ∀ i : Nat, D - k ≤ i → i < D →
      dirDerivHomog (b - a) 1 (i + 1) (shiftHom a f) =
        MvPolynomial.homogeneousComponent i g -
          MvPolynomial.homogeneousComponent i (shiftHom a f) := by
  let u := b - a
  have hsh_g : shiftHom u (shiftHom a f) = g := by rw [shiftHom_comp_add, sub_add_cancel]; exact hb
  have hstep_rel : ∀ d : Nat, d ≤ D →
      (∀ l, d + 2 ≤ l → l ≤ D → dirDerivHomog u 1 l (shiftHom a f) = 0) →
      MvPolynomial.homogeneousComponent d g = MvPolynomial.homogeneousComponent d (shiftHom a f) →
      dirDerivHomog u 1 (d + 1) (shiftHom a f) = 0 := fun d hd hhigher hmeq => by
    by_cases htop : d = D
    · subst htop; unfold dirDerivHomog
      rw [MvPolynomial.homogeneousComponent_eq_zero (d + 1) (shiftHom a f)
        (lt_of_le_of_lt ((totalDegree_shiftHom_le a f).trans hf_deg) (Nat.lt_succ_self d)),
        dirDeriv_one, dirDeriv1_zero_poly]
    · have hte := taylor_expansion_homogeneousComponent hchar u ((totalDegree_shiftHom_le a f).trans hf_deg) hd
      rw [hsh_g] at hte
      have hsplit : Finset.Icc d D = insert d (insert (d + 1) ((Finset.Icc d D).filter fun l => d + 2 ≤ l)) := by
        ext l; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega)] at hte
      have hrest : ∑ l ∈ (Finset.Icc d D).filter (fun l => d + 2 ≤ l),
          ((Nat.factorial (l - d) : F)⁻¹) • dirDerivHomog u (l - d) l (shiftHom a f) = 0 :=
        Finset.sum_eq_zero fun l hl => by
          have hmem := Finset.mem_filter.mp hl
          have h0 := hhigher l hmem.2 (Finset.mem_Icc.mp hmem.1).2
          unfold dirDerivHomog at h0 ⊢
          have hdom := dirDeriv_domino u 0 (MvPolynomial.homogeneousComponent l (shiftHom a f))
            (by rw [h0, dirDeriv_one, dirDeriv1_zero_dir]) (l - d) (by omega)
          rw [hdom, dirDeriv_zero_dir _ (by omega), smul_zero]
      rw [hrest, add_zero, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, dirDerivHomog_zero,
        show d + 1 - d = 1 by omega, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, hmeq] at hte
      simpa using (congrArg (fun p => p - MvPolynomial.homogeneousComponent d (shiftHom a f)) hte).symm
  have hdesc : ∀ m : Nat, D - k + 1 ≤ D - m → ∀ j : Nat, D - m + 1 ≤ j → j ≤ D →
      dirDerivHomog u 1 j (shiftHom a f) = 0 := by
    intro m; induction m with
    | zero => intro _ j hj1 hjD; omega
    | succ m' ih =>
        intro hm_ge j hj1 hjD
        by_cases hj_eq : j = D - m'
        · subst hj_eq
          have hm1_lt : m' + 1 ≤ D := by omega
          have heq1 : D - (m' + 1) + 1 = D - m' := by omega
          rw [← heq1]
          exact hstep_rel (D - (m' + 1)) (Nat.sub_le D (m' + 1))
            (fun l hl1 hlD => ih (by omega) l (by omega) hlD) (hm (D - (m' + 1)) hm_ge (Nat.sub_le D (m' + 1))).symm
        · exact ih (by omega) j (by omega) hjD
  intro i hi1 hiD
  by_cases hi_ge : D - k + 1 ≤ i
  · rw [hm i hi_ge (le_of_lt hiD), sub_self]; exact hdesc (D - (D - k + 1)) (by omega) (i + 1) (by omega) (by omega)
  · have hi_eq : i = D - k := by omega
    subst hi_eq
    have hte := taylor_expansion_homogeneousComponent hchar u
      ((totalDegree_shiftHom_le a f).trans hf_deg) (Nat.sub_le D k)
    rw [hsh_g] at hte
    have hsplit : Finset.Icc (D - k) D =
        insert (D - k) (insert (D - k + 1) ((Finset.Icc (D - k) D).filter fun l => D - k + 2 ≤ l)) := by
      ext l; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega)] at hte
    have hrest : ∑ l ∈ (Finset.Icc (D - k) D).filter (fun l => D - k + 2 ≤ l),
        ((Nat.factorial (l - (D - k)) : F)⁻¹) • dirDerivHomog u (l - (D - k)) l (shiftHom a f) = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      have hmem := Finset.mem_filter.mp hl
      have h0 := hdesc (D - (D - k + 1)) (by omega) l (by omega) (Finset.mem_Icc.mp hmem.1).2
      unfold dirDerivHomog at h0 ⊢
      have hdom := dirDeriv_domino u 0 (MvPolynomial.homogeneousComponent l (shiftHom a f))
        (by rw [h0, dirDeriv_one, dirDeriv1_zero_dir]) (l - (D - k)) (by omega)
      rw [hdom, dirDeriv_zero_dir _ (by omega), smul_zero]
    rw [hrest, add_zero, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, dirDerivHomog_zero,
      show D - k + 1 - (D - k) = 1 by omega, Nat.factorial_one, Nat.cast_one, inv_one, one_smul] at hte
    simpa using (congrArg (fun p => p - MvPolynomial.homogeneousComponent (D - k) (shiftHom a f)) hte).symm

/-- **Repaired Black-Box Algorithm 1 (`[DOS14-E1]`, `[DOS14-E2]`):**
Finds `a` with `shiftHom a f = g` (`a ∈ shiftCoset f g`, returning `some 0` when `f = g`) using
only oracle evaluations `eval_f, eval_g`, interpolation nodes `nodes : Fin (D + 1) → F`, and
hitting set `H`. -/
def dos14BlackBoxLoop {F : Type} [Field F] [DecidableEq F] {n D : Nat}
    (eval_f eval_g : (Fin n → F) → F) (nodes : Fin (D + 1) → F) (H : List (Fin n → F)) :
    Nat → Option (Fin n → F)
  | 0 =>
      if H.all (fun x => decide (bbHomogEval eval_f nodes D x - bbHomogEval eval_g nodes D x = 0))
      then some 0
      else none
  | k + 1 =>
      match dos14BlackBoxLoop eval_f eval_g nodes H k with
      | none => none
      | some a =>
          let idx := List.range' (D - (k + 1)) (k + 1)
          let P (i : Nat) (t : Fin n) (x : Fin n → F) : F :=
            bbDirDerivHomogEval eval_f nodes a t i x
          let Q (i : Nat) (x : Fin n → F) : F :=
            bbHomogEval eval_g nodes i x -
              bbHomogEval (fun y => eval_f (fun v => y v + a v)) nodes i x
          (bbHittingSetSolve P Q idx H).map (fun u => a + u)

/-- Repaired Black-Box Shift Equivalence Test returning `some a` (`f(x + a) = g(x)`) or `none`. -/
def dos14BlackBoxSET {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (eval_f eval_g : (Fin n → F) → F) (D : Nat) (nodes : Fin (D + 1) → F)
    (H : List (Fin n → F)) : Option (Fin n → F) :=
  dos14BlackBoxLoop eval_f eval_g nodes H D

private theorem dos14BlackBoxLoop_spec {F : Type} [Field F] [DecidableEq F] {n D : Nat}
    (hchar : CharZero F ∨ D < ringChar F)
    {eval_f eval_g : (Fin n → F) → F} {f g : MvPolynomial (Fin n) F}
    (hev_f : ∀ y, eval_f y = MvPolynomial.eval y f)
    (hev_g : ∀ y, eval_g y = MvPolynomial.eval y g)
    {nodes : Fin (D + 1) → F} (hinj : Function.Injective nodes)
    (hf_deg : f.totalDegree ≤ D) (hg_deg : g.totalDegree ≤ D)
    {H : List (Fin n → F)}
    (hhit_top : (∀ x ∈ H, MvPolynomial.eval x
        (MvPolynomial.homogeneousComponent D f - MvPolynomial.homogeneousComponent D g) = 0) →
      MvPolynomial.homogeneousComponent D f - MvPolynomial.homogeneousComponent D g = 0)
    (hhit_step : ∀ k, 1 ≤ k → k ≤ D → ∀ a : Fin n → F, MatchesFrom D (D - k + 1) f g a →
      ∀ i, D - k ≤ i → i < D → ∀ u : Fin n → F,
        (∀ x ∈ H, MvPolynomial.eval x
          ((∑ t : Fin n, u t • dirDerivHomog (Pi.single (M := fun _ => F) t 1)
              1 (i + 1) (shiftHom a f)) -
            (MvPolynomial.homogeneousComponent i g -
              MvPolynomial.homogeneousComponent i (shiftHom a f))) = 0) →
        (∑ t : Fin n, u t • dirDerivHomog (Pi.single (M := fun _ => F) t 1)
            1 (i + 1) (shiftHom a f)) -
          (MvPolynomial.homogeneousComponent i g -
            MvPolynomial.homogeneousComponent i (shiftHom a f)) = 0) :
    ∀ k ≤ D,
      (∀ a, dos14BlackBoxLoop eval_f eval_g nodes H k = some a → MatchesFrom D (D - k) f g a) ∧
      (dos14BlackBoxLoop eval_f eval_g nodes H k = none → shiftCoset f g = ∅)
  | 0, _ => by
      simp only [dos14BlackBoxLoop]
      by_cases hall : H.all (fun x =>
          decide (bbHomogEval eval_f nodes D x - bbHomogEval eval_g nodes D x = 0))
      · simp only [hall, ↓reduceIte]
        refine ⟨fun a ha => ?_, fun hnone => by cases hnone⟩
        have ha0 := (Option.some.inj ha).symm; subst ha0
        have hzero : ∀ x ∈ H, MvPolynomial.eval x
            (MvPolynomial.homogeneousComponent D f - MvPolynomial.homogeneousComponent D g) = 0 := fun x hx => by
          have hd := decide_eq_true_eq.mp ((List.all_eq_true.mp hall) x hx)
          rwa [map_sub, ← bbHomogEval_spec hev_f hinj hf_deg D x, ← bbHomogEval_spec hev_g hinj hg_deg D x]
        exact (matchesFrom_top hchar hf_deg).1.mpr (sub_eq_zero.mp (hhit_top hzero))
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        refine ⟨(fun a ha => by cases ha), fun _ => (matchesFrom_top hchar hf_deg).2 fun heq => hall (by
          rw [List.all_eq_true]; intro x _
          rw [decide_eq_true_eq, bbHomogEval_spec hev_f hinj hf_deg D x,
            bbHomogEval_spec hev_g hinj hg_deg D x, heq, sub_self])⟩
  | k + 1, hkD => by
      have ih := dos14BlackBoxLoop_spec hchar hev_f hev_g hinj hf_deg hg_deg hhit_top hhit_step k (Nat.le_of_lt hkD)
      simp only [dos14BlackBoxLoop]
      cases hprev : dos14BlackBoxLoop eval_f eval_g nodes H k with
      | none => exact ⟨(fun a ha => by cases ha), fun _ => ih.2 hprev⟩
      | some a =>
          dsimp only
          have hm : MatchesFrom D (D - (k + 1) + 1) f g a := by
            have := ih.1 a hprev; rwa [show D - (k + 1) + 1 = D - k by omega]
          let idx := List.range' (D - (k + 1)) (k + 1)
          let P (i : Nat) (t : Fin n) (x : Fin n → F) : F := bbDirDerivHomogEval eval_f nodes a t i x
          let Q (i : Nat) (x : Fin n → F) : F :=
            bbHomogEval eval_g nodes i x - bbHomogEval (fun y => eval_f (fun v => y v + a v)) nodes i x
          let Ppoly (i : Nat) (t : Fin n) : MvPolynomial (Fin n) F :=
            dirDerivHomog (Pi.single (M := fun _ => F) t 1) 1 (i + 1) (shiftHom a f)
          let Qpoly (i : Nat) : MvPolynomial (Fin n) F :=
            MvPolynomial.homogeneousComponent i g - MvPolynomial.homogeneousComponent i (shiftHom a f)
          have hbb := bbHittingSetSolve_spec (P := P) (Q := Q) (Ppoly := Ppoly) (Qpoly := Qpoly) (idx := idx) (H := H)
            (fun i hi t x => by obtain ⟨_, _, rfl⟩ := List.mem_range'.mp hi
                                exact bbDirDerivHomogEval_spec hchar hev_f hinj hf_deg a t (by omega) x)
            (fun i _ x => by
              have hfa_deg : (shiftHom a f).totalDegree ≤ D := (totalDegree_shiftHom_le a f).trans hf_deg
              have hev_fa : ∀ y, eval_f (fun v => y v + a v) = MvPolynomial.eval y (shiftHom a f) :=
                fun y => by rw [hev_f, eval_shiftHom]
              dsimp [Q, Qpoly]
              rw [map_sub, bbHomogEval_spec hev_g hinj hg_deg i x, bbHomogEval_spec hev_fa hinj hfa_deg i x])
            (fun i hi u hx => by
              obtain ⟨_, _, rfl⟩ := List.mem_range'.mp hi
              exact hhit_step (k + 1) (by omega) hkD a hm _ (by omega) (by omega) u hx)
          cases hsolve : bbHittingSetSolve P Q idx H with
          | none =>
              refine ⟨(fun c hc => by cases hc), fun _ => Set.eq_empty_of_forall_notMem fun b hb =>
                hbb.2 hsolve ⟨b - a, fun i hi => by
                  obtain ⟨_, _, rfl⟩ := List.mem_range'.mp hi
                  rw [← dirDerivHomog_eq_sum_single (b - a) _ (shiftHom a f)]
                  exact alg1_step_complete hchar hf_deg (by omega) hkD hm hb _ (by omega) (by omega)⟩⟩
          | some u =>
              refine ⟨fun c hc => ?_, fun hnone => by cases hnone⟩
              have hceq : a + u = c := Option.some.inj (by simpa using hc); subst hceq
              refine alg1_step_sound hchar hf_deg (by omega) hkD hm fun i hi1 hiD => ?_
              rw [dirDerivHomog_eq_sum_single u i (shiftHom a f)]
              exact hbb.1 u hsolve i (List.mem_range'.mpr ⟨i - (D - (k + 1)), by omega, by omega⟩)

/-- **`Theorem 1.5` (Black-Box Reduction from Shift-Equivalence to Hitting Sets):**
Under `CharZero F ∨ D < ringChar F` and `f.totalDegree, g.totalDegree ≤ D`, if `H` hits all
top-degree differences and intermediate Eq. `(8)` linear combinations, `dos14BlackBoxSET`
finds `a ∈ shiftCoset f g` iff `shiftCoset f g ≠ ∅` (returning `some 0` when `f = g`). -/
theorem dos14_blackbox_set_iff {F : Type} [Field F] [DecidableEq F] {n D : Nat}
    (hchar : CharZero F ∨ D < ringChar F)
    {eval_f eval_g : (Fin n → F) → F} {f g : MvPolynomial (Fin n) F}
    (hev_f : ∀ y, eval_f y = MvPolynomial.eval y f)
    (hev_g : ∀ y, eval_g y = MvPolynomial.eval y g)
    {nodes : Fin (D + 1) → F} (hinj : Function.Injective nodes)
    (hf_deg : f.totalDegree ≤ D) (hg_deg : g.totalDegree ≤ D)
    {H : List (Fin n → F)}
    (hhit_top : (∀ x ∈ H, MvPolynomial.eval x
        (MvPolynomial.homogeneousComponent D f - MvPolynomial.homogeneousComponent D g) = 0) →
      MvPolynomial.homogeneousComponent D f - MvPolynomial.homogeneousComponent D g = 0)
    (hhit_step : ∀ k, 1 ≤ k → k ≤ D → ∀ a : Fin n → F, MatchesFrom D (D - k + 1) f g a →
      ∀ i, D - k ≤ i → i < D → ∀ u : Fin n → F,
        (∀ x ∈ H, MvPolynomial.eval x
          ((∑ t : Fin n, u t • dirDerivHomog (Pi.single (M := fun _ => F) t 1)
              1 (i + 1) (shiftHom a f)) -
            (MvPolynomial.homogeneousComponent i g -
              MvPolynomial.homogeneousComponent i (shiftHom a f))) = 0) →
        (∑ t : Fin n, u t • dirDerivHomog (Pi.single (M := fun _ => F) t 1)
            1 (i + 1) (shiftHom a f)) -
          (MvPolynomial.homogeneousComponent i g -
            MvPolynomial.homogeneousComponent i (shiftHom a f)) = 0) :
    (∀ a, dos14BlackBoxSET eval_f eval_g D nodes H = some a → a ∈ shiftCoset f g) ∧
    (dos14BlackBoxSET eval_f eval_g D nodes H = none → shiftCoset f g = ∅) := by
  have h := dos14BlackBoxLoop_spec hchar hev_f hev_g hinj hf_deg hg_deg hhit_top hhit_step D
    (le_refl D)
  refine ⟨fun a ha => ?_, h.2⟩
  have hm := h.1 a ha
  rw [Nat.sub_self] at hm
  exact matchesFrom_zero_iff_mem hf_deg hg_deg hm

/-- Explicit circuit-size bound for the residual polynomials tested by `dos14BlackBoxSET`. -/
def bbResidCircuitSizeBound (D n S : Nat) : Nat :=
  (n + 2) * ((D + 1) * (12 * S + 6 * n + 32) + 2 * n + 18) +
    2 * ((D + 1) * (12 * S + 6 * n + 32) + 2) + 2 * n + 20

private theorem algCircuitSub_size_le {R : Type} [CommRing R] {n : Nat} (A B : AlgCircuit R n) :
    (algCircuitSub A B).size ≤ A.size + B.size + n + 8 := by
  have hss := (algSub2 R).size_subst_le ![A, B]
  have hsum : sumSubNumGates (R := R) (n := 2) (m := n) ![A, B] =
      A.gates.length + B.gates.length := by
    simp [sumSubNumGates, List.finRange_succ, AlgCircuit.numGates]
  have h1 : (algSub2 R).gates.length = 5 := rfl
  dsimp [algCircuitSub]
  simp only [AlgCircuit.size] at hss ⊢
  rw [h1, hsum] at hss
  omega

private theorem algResidCircuit_size_le {R : Type} [CommRing R] {n B : Nat}
    (u : Fin n → R) (P : Fin n → AlgCircuit R n) (Q : AlgCircuit R n)
    (hP : ∀ t, (P t).size ≤ B) :
    (algResidCircuit u P Q).size ≤ (n + 2) * (B + 2 * n + 15) + Q.size + n + 8 := by
  let sumC := (List.finRange n).foldr
    (fun t acc => algCircuitAdd (algCircuitSmul (u t) (P t)) acc) (AlgCircuit.const n 0)
  have hfold : ∀ (ts : List (Fin n)),
      (ts.foldr (fun t acc => algCircuitAdd (algCircuitSmul (u t) (P t)) acc)
        (AlgCircuit.const n 0)).size ≤ ts.length * (B + 2 * n + 15) + 2 := by
    intro ts
    induction ts with
    | nil => simp [AlgCircuit.const, AlgCircuit.size]
    | cons t ts ih =>
        let rest := ts.foldr (fun t acc => algCircuitAdd (algCircuitSmul (u t) (P t)) acc)
          (AlgCircuit.const n 0)
        have hadd := algCircuitAdd_spec (algCircuitSmul (u t) (P t)) rest
        have hsm : (algCircuitSmul (u t) (P t)).size ≤ (P t).size + n + 8 := by
          have hs := (algSmul1 R (u t)).size_subst_le (fun _ => P t)
          have h1 : (algSmul1 R (u t)).gates.length = 3 := rfl
          have hsum : sumSubNumGates (R := R) (n := 1) (m := n) (fun _ => P t) =
              (P t).gates.length := by simp [sumSubNumGates, AlgCircuit.numGates]
          dsimp [algCircuitSmul]
          simp only [AlgCircuit.size] at hs ⊢
          rw [h1, hsum] at hs
          omega
        have hpt := hP t
        simp only [List.foldr_cons, List.length_cons]
        have hrest_sz : rest.size ≤ ts.length * (B + 2 * n + 15) + 2 := ih
        calc (algCircuitAdd (algCircuitSmul (u t) (P t)) rest).size
            ≤ (algCircuitSmul (u t) (P t)).size + rest.size + n + 7 := hadd.2.2.2
          _ ≤ (B + n + 8) + (ts.length * (B + 2 * n + 15) + 2) + n + 7 := by omega
          _ = (ts.length + 1) * (B + 2 * n + 15) + 2 := by ring
  have hf := hfold (List.finRange n)
  simp only [List.length_finRange] at hf
  have hs := algCircuitSub_size_le sumC Q
  have hmul : n * (B + 2 * n + 15) + 2 ≤ (n + 2) * (B + 2 * n + 15) := by
    rw [Nat.add_mul]; omega
  dsimp only [sumC, algResidCircuit] at hs ⊢
  calc (List.foldr (fun t acc => algCircuitAdd (algCircuitSmul (u t) (P t)) acc)
        (AlgCircuit.const n 0) (List.finRange n) |> fun x => algCircuitSub x Q).size
      ≤ (List.foldr (fun t acc => algCircuitAdd (algCircuitSmul (u t) (P t)) acc)
          (AlgCircuit.const n 0) (List.finRange n)).size + Q.size + n + 8 := hs
    _ ≤ (n * (B + 2 * n + 15) + 2) + Q.size + n + 8 := by omega
    _ ≤ (n + 2) * (B + 2 * n + 15) + Q.size + n + 8 := by omega

/-- **`Theorem 1.5` (Explicit HSG Instantiation for Black-Box Shift Equivalence):**
Given any `hsg : ExplicitHSG F` hitting `(bbResidCircuitSizeBound D (hsg.numVars N) S, D)`-bounded
circuits, `dos14BlackBoxSET` decides shift-equivalence of any circuits `C_f, C_g` of size `≤ S`
and formal degree `≤ D`. -/
theorem dos14_explicitHSG_set_iff {F : Type} [Field F] [DecidableEq F]
    (hsg : ExplicitHSG F) (N D S : Nat)
    (hchar : CharZero F ∨ D < ringChar F)
    (hN_sz : bbResidCircuitSizeBound D (hsg.numVars N) S ≤ hsg.sizeBound N)
    (hN_deg : D ≤ hsg.degBound N)
    (C_f C_g : AlgCircuit F (hsg.numVars N))
    (hCf_sz : C_f.size ≤ S) (hCg_sz : C_g.size ≤ S)
    (hCf_deg : C_f.formalDegree ≤ D) (hCg_deg : C_g.formalDegree ≤ D) :
    let nodes := natCastNodes F D
    let H := List.ofFn (hsg.pts N)
    (∀ a, dos14BlackBoxSET C_f.eval C_g.eval D nodes H = some a →
      a ∈ shiftCoset C_f.toMvPoly C_g.toMvPoly) ∧
    (dos14BlackBoxSET C_f.eval C_g.eval D nodes H = none →
      shiftCoset C_f.toMvPoly C_g.toMvPoly = ∅) := by
  intro nodes H
  let n := hsg.numVars N
  have hinj := natCastNodes_inj_of_charGuard (F := F) hchar
  have hev_f : ∀ y, C_f.eval y = MvPolynomial.eval y C_f.toMvPoly := fun y =>
    (AlgCircuit.eval₂Hom_toMvPoly (RingHom.id F) C_f y).symm
  have hev_g : ∀ y, C_g.eval y = MvPolynomial.eval y C_g.toMvPoly := fun y =>
    (AlgCircuit.eval₂Hom_toMvPoly (RingHom.id F) C_g y).symm
  have hcast : ∀ R : AlgCircuit F n, R.size ≤ hsg.sizeBound N → R.formalDegree ≤ D →
      (∀ x ∈ H, MvPolynomial.eval x R.toMvPoly = 0) → R.toMvPoly = 0 := by
    intro R hRsz hRdeg hx
    rw [← AlgCircuit.isZeroPoly_iff_toMvPoly_eq_zero]
    by_contra hnz
    obtain ⟨j, hj⟩ := hsg.hits N R hRsz (hRdeg.trans hN_deg) hnz
    apply hj
    have hj_mem : hsg.pts N j ∈ H := List.mem_ofFn.mpr ⟨j, rfl⟩
    have hx0 := hx (hsg.pts N j) hj_mem
    change (MvPolynomial.eval₂Hom (RingHom.id F) (hsg.pts N j)) R.toMvPoly = 0 at hx0
    rwa [AlgCircuit.eval₂Hom_toMvPoly] at hx0
  refine dos14_blackbox_set_iff hchar hev_f hev_g hinj
    (C_f.totalDegree_toMvPoly_le.trans hCf_deg) (C_g.totalDegree_toMvPoly_le.trans hCg_deg) ?_ ?_
  · intro hx
    let R := algCircuitSub (interpHomogCircuit nodes C_f D) (interpHomogCircuit nodes C_g D)
    have h1 := interpHomogCircuit_spec hinj C_f hCf_deg D
    have h2 := interpHomogCircuit_spec hinj C_g hCg_deg D
    have hsub := algCircuitSub_spec (interpHomogCircuit nodes C_f D) (interpHomogCircuit nodes C_g D)
    have hR_mv : R.toMvPoly = MvPolynomial.homogeneousComponent D C_f.toMvPoly -
        MvPolynomial.homogeneousComponent D C_g.toMvPoly := by rw [hsub.2.1, h1.1, h2.1]
    have hR_deg : R.formalDegree ≤ D := hsub.2.2.trans (max_le h1.2.1 h2.2.1)
    have hR_sz : R.size ≤ hsg.sizeBound N := by
      have hsz1 : (interpHomogCircuit nodes C_f D).size ≤ (D + 1) * (12 * S + 6 * n + 32) + 2 :=
        h1.2.2.trans (by gcongr <;> omega)
      have hsz2 : (interpHomogCircuit nodes C_g D).size ≤ (D + 1) * (12 * S + 6 * n + 32) + 2 :=
        h2.2.2.trans (by gcongr <;> omega)
      have hss := algCircuitSub_size_le (interpHomogCircuit nodes C_f D) (interpHomogCircuit nodes C_g D)
      have htot : R.size ≤ bbResidCircuitSizeBound D n S := by
        dsimp only [R]; unfold bbResidCircuitSizeBound; omega
      exact htot.trans hN_sz
    rw [← hR_mv] at hx ⊢; exact hcast R hR_sz hR_deg hx
  · intro k hk1 hkD a hm i hi1 hiD u hx
    let P : Fin n → AlgCircuit F n := fun t => interpDirDerivHomogCircuit nodes C_f a t i
    let Q := algCircuitSub (interpHomogCircuit nodes C_g i) (interpHomogCircuit nodes (shiftAlgCircuit C_f a) i)
    let R := algResidCircuit u P Q
    have hres := algResidCircuit_spec u P Q; have hsh := shiftAlgCircuit_spec C_f a
    have h1 := interpHomogCircuit_spec hinj C_g hCg_deg i
    have h2 := interpHomogCircuit_spec hinj (shiftAlgCircuit C_f a) (hsh.2.2.1.trans hCf_deg) i
    have hR_deg : R.formalDegree ≤ D := hres.2 (fun t => (interpDirDerivHomogCircuit_spec hinj C_f hCf_deg a t i).2.1)
      ((algCircuitSub_spec _ _).2.2.trans (max_le h1.2.1 h2.2.1))
    have hR_mv : R.toMvPoly = (∑ t : Fin n, u t • dirDerivHomog (Pi.single (M := fun _ => F) t 1)
          1 (i + 1) (shiftHom a C_f.toMvPoly)) -
        (MvPolynomial.homogeneousComponent i C_g.toMvPoly -
          MvPolynomial.homogeneousComponent i (shiftHom a C_f.toMvPoly)) := by
      have hPm : ∀ t, (P t).toMvPoly =
          dirDerivHomog (Pi.single (M := fun _ => F) t 1) 1 (i + 1) (shiftHom a C_f.toMvPoly) :=
        fun t => (interpDirDerivHomogCircuit_spec hinj C_f hCf_deg a t i).1
      have hQm : Q.toMvPoly = MvPolynomial.homogeneousComponent i C_g.toMvPoly -
          MvPolynomial.homogeneousComponent i (shiftHom a C_f.toMvPoly) := by
        rw [(algCircuitSub_spec _ _).2.1, h1.1, h2.1, hsh.2.1]
      dsimp only [R]; rw [hres.1]; simp_rw [hPm, hQm]; rfl
    have hP_sz : ∀ t, (P t).size ≤ (D + 1) * (12 * S + 6 * n + 32) + 2 := fun t =>
      (interpDirDerivHomogCircuit_spec hinj C_f hCf_deg a t i).2.2.trans (by gcongr)
    have hsh_sz : (shiftAlgCircuit C_f a).size ≤ 3 * S + 4 := by
      have hs := hsh.2.2.2; simp only [AlgCircuit.size, AlgCircuit.numGates] at hCf_sz hs ⊢; omega
    have hQ_sz : Q.size ≤ 2 * ((D + 1) * (12 * S + 6 * n + 32) + 2) + n + 8 := by
      have h1_sz : (interpHomogCircuit nodes C_g i).size ≤ (D + 1) * (12 * S + 6 * n + 32) + 2 :=
        h1.2.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
      have h2_sz : (interpHomogCircuit nodes (shiftAlgCircuit C_f a) i).size ≤
          (D + 1) * (12 * S + 6 * n + 32) + 2 :=
        h2.2.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
      exact (algCircuitSub_size_le _ _).trans (by omega)
    have hR_sz : R.size ≤ hsg.sizeBound N := by
      have hrs := algResidCircuit_size_le u P Q hP_sz
      change (algResidCircuit u P Q).size ≤
          (n + 2) * (((D + 1) * (12 * S + 6 * n + 32) + 2) + 2 * n + 15) + Q.size + n + 8 at hrs
      have htot : R.size ≤ bbResidCircuitSizeBound D n S := by
        dsimp only [R]; unfold bbResidCircuitSizeBound
        have hmul : (n + 2) * (((D + 1) * (12 * S + 6 * n + 32) + 2) + 2 * n + 15) ≤
            (n + 2) * ((D + 1) * (12 * S + 6 * n + 32) + 2 * n + 18) := Nat.mul_le_mul_left _ (by omega)
        omega
      exact htot.trans hN_sz
    rw [← hR_mv] at hx ⊢; exact hcast R hR_sz hR_deg hx

/-- **Repaired White-Box Algorithm 1 (`[DOS14-E1]`, `[DOS14-E2]`, `[DOS14-E4]`):**
Uses `WhiteBoxPIT F`, dual-number AD (`dirDerivAlgCircuit`), `interpHomogCircuit`, and
`wbSchurSolve` (`Lemma 2.3`) over `D - k ≤ i ≤ D - 1`. -/
def dos14WhiteBoxLoop {F : Type} [Field F] [DecidableEq F] {n D : Nat}
    (pit : WhiteBoxPIT F) (nodes : Fin (D + 1) → F) (C_f C_g : AlgCircuit F n) :
    Nat → Option (Fin n → F)
  | 0 =>
      let diffTop := algCircuitSub (interpHomogCircuit nodes C_f D) (interpHomogCircuit nodes C_g D)
      if pit.decideZero diffTop then some 0 else none
  | k + 1 =>
      match dos14WhiteBoxLoop pit nodes C_f C_g k with
      | none => none
      | some a =>
          let nodeList := (List.finRange (D + 1)).map nodes
          let idx := List.range' (D - (k + 1)) (k + 1)
          let P (i : Nat) (t : Fin n) : AlgCircuit F n :=
            interpDirDerivHomogCircuit nodes C_f a t i
          let Q (i : Nat) : AlgCircuit F n :=
            algCircuitSub (interpHomogCircuit nodes C_g i)
              (interpHomogCircuit nodes (shiftAlgCircuit C_f a) i)
          (wbSchurSolve pit nodeList P Q idx).map (fun u => a + u)

/-- Repaired White-Box Shift Equivalence Test (`Theorem 1.5`, white-box). -/
def dos14WhiteBoxSET {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (pit : WhiteBoxPIT F) (D : Nat) (nodes : Fin (D + 1) → F)
    (C_f C_g : AlgCircuit F n) : Option (Fin n → F) :=
  dos14WhiteBoxLoop pit nodes C_f C_g D

private theorem dos14WhiteBoxLoop_spec {F : Type} [Field F] [DecidableEq F] {n D : Nat}
    (hchar : CharZero F ∨ D < ringChar F)
    (pit : WhiteBoxPIT F) {nodes : Fin (D + 1) → F} (hinj : Function.Injective nodes)
    (C_f C_g : AlgCircuit F n) (hCf_deg : C_f.formalDegree ≤ D) (hCg_deg : C_g.formalDegree ≤ D) :
    ∀ k ≤ D,
      (∀ a, dos14WhiteBoxLoop pit nodes C_f C_g k = some a →
        MatchesFrom D (D - k) C_f.toMvPoly C_g.toMvPoly a) ∧
      (dos14WhiteBoxLoop pit nodes C_f C_g k = none →
        shiftCoset C_f.toMvPoly C_g.toMvPoly = ∅)
  | 0, _ => by
      simp only [dos14WhiteBoxLoop]
      let diffTop := algCircuitSub (interpHomogCircuit nodes C_f D) (interpHomogCircuit nodes C_g D)
      have h1 := interpHomogCircuit_spec hinj C_f hCf_deg D
      have h2 := interpHomogCircuit_spec hinj C_g hCg_deg D
      have hdiff_mv : diffTop.toMvPoly = MvPolynomial.homogeneousComponent D C_f.toMvPoly -
          MvPolynomial.homogeneousComponent D C_g.toMvPoly := by
        rw [(algCircuitSub_spec _ _).2.1, h1.1, h2.1]
      by_cases hdec : pit.decideZero diffTop = true
      · dsimp only [diffTop] at hdec; simp only [hdec, ↓reduceIte]
        refine ⟨fun a ha => ?_, fun hnone => by cases hnone⟩
        have ha0 : a = 0 := (Option.some.inj ha).symm
        subst ha0
        have hz : diffTop.IsZeroPoly := (pit.sound_complete diffTop).mp hdec
        rw [AlgCircuit.isZeroPoly_iff_toMvPoly_eq_zero, hdiff_mv, sub_eq_zero] at hz
        exact (matchesFrom_top hchar (C_f.totalDegree_toMvPoly_le.trans hCf_deg)).1.mpr hz
      · dsimp only [diffTop] at hdec; simp only [hdec, Bool.false_eq_true, ↓reduceIte]
        refine ⟨(fun a ha => by cases ha), fun _ => ?_⟩
        have hnz : ¬ diffTop.IsZeroPoly := fun hz => hdec ((pit.sound_complete diffTop).mpr hz)
        rw [AlgCircuit.isZeroPoly_iff_toMvPoly_eq_zero, hdiff_mv, sub_eq_zero] at hnz
        exact (matchesFrom_top hchar (C_f.totalDegree_toMvPoly_le.trans hCf_deg)).2 hnz
  | k + 1, hkD => by
      have ih := dos14WhiteBoxLoop_spec hchar pit hinj C_f C_g hCf_deg hCg_deg k (Nat.le_of_lt hkD)
      simp only [dos14WhiteBoxLoop]
      cases hprev : dos14WhiteBoxLoop pit nodes C_f C_g k with
      | none => exact ⟨(fun a ha => by cases ha), fun _ => ih.2 hprev⟩
      | some a =>
          dsimp only
          have hm : MatchesFrom D (D - (k + 1) + 1) C_f.toMvPoly C_g.toMvPoly a := by
            have := ih.1 a hprev
            rwa [show D - (k + 1) + 1 = D - k by omega]
          let nodeList := (List.finRange (D + 1)).map nodes
          have hnodup : nodeList.Nodup := by
            rw [List.nodup_map_iff_inj_on (List.nodup_finRange (D + 1))]
            exact fun i _ j _ hij => hinj hij
          have hlen : D + 1 ≤ nodeList.length := by simp [nodeList]
          let idx := List.range' (D - (k + 1)) (k + 1)
          let P (i : Nat) (t : Fin n) : AlgCircuit F n :=
            interpDirDerivHomogCircuit nodes C_f a t i
          let Q (i : Nat) : AlgCircuit F n :=
            algCircuitSub (interpHomogCircuit nodes C_g i)
              (interpHomogCircuit nodes (shiftAlgCircuit C_f a) i)
          have hsh := shiftAlgCircuit_spec C_f a
          have hsch := wbSchurSolve_spec pit hnodup hlen P Q idx
            (fun i _ t => (interpDirDerivHomogCircuit_spec hinj C_f hCf_deg a t i).2.1)
            (fun i _ => (algCircuitSub_spec _ _).2.2.trans (max_le
              (interpHomogCircuit_spec hinj C_g hCg_deg i).2.1
              (interpHomogCircuit_spec hinj (shiftAlgCircuit C_f a)
                (hsh.2.2.1.trans hCf_deg) i).2.1))
          have hPm : ∀ i t, (P i t).toMvPoly =
              dirDerivHomog (Pi.single (M := fun _ => F) t 1) 1 (i + 1) (shiftHom a C_f.toMvPoly) :=
            fun i t => (interpDirDerivHomogCircuit_spec hinj C_f hCf_deg a t i).1
          have hQm : ∀ i, (Q i).toMvPoly = MvPolynomial.homogeneousComponent i C_g.toMvPoly -
              MvPolynomial.homogeneousComponent i (shiftHom a C_f.toMvPoly) := fun i => by
            rw [(algCircuitSub_spec _ _).2.1, (interpHomogCircuit_spec hinj C_g hCg_deg i).1,
              (interpHomogCircuit_spec hinj (shiftAlgCircuit C_f a)
                (hsh.2.2.1.trans hCf_deg) i).1, hsh.2.1]
          cases hsolve : wbSchurSolve pit nodeList P Q idx with
          | none =>
              refine ⟨(fun c hc => by cases hc), fun _ => ?_⟩
              ext b
              simp only [Set.mem_empty_iff_false, iff_false]
              intro hb
              apply hsch.2 hsolve
              refine ⟨b - a, fun i hi => ?_⟩
              obtain ⟨_, _, rfl⟩ := List.mem_range'.mp hi
              simp_rw [hPm, hQm]
              rw [← dirDerivHomog_eq_sum_single (b - a) _ (shiftHom a C_f.toMvPoly)]
              exact alg1_step_complete hchar (C_f.totalDegree_toMvPoly_le.trans hCf_deg)
                (by omega) hkD hm hb _ (by omega) (by omega)
          | some u =>
              refine ⟨fun c hc => ?_, fun hnone => by cases hnone⟩
              have hceq : a + u = c := Option.some.inj (by simpa using hc)
              subst hceq
              refine alg1_step_sound hchar (C_f.totalDegree_toMvPoly_le.trans hCf_deg)
                (by omega) hkD hm fun i hi1 hiD => ?_
              have hi_mem : i ∈ idx := List.mem_range'.mpr ⟨i - (D - (k + 1)), by omega, by omega⟩
              have hsol := hsch.1 u hsolve i hi_mem
              simp_rw [hPm, hQm] at hsol
              rwa [dirDerivHomog_eq_sum_single u i (shiftHom a C_f.toMvPoly)]

/-- **`Theorem 1.5` (White-Box Reduction from Shift-Equivalence to `WhiteBoxPIT`):**
With `CharZero F ∨ D < ringChar F` and `nodes = natCastNodes F D`, `dos14WhiteBoxSET` decides
`shiftCoset C_f.toMvPoly C_g.toMvPoly` (`some a → a ∈ shiftCoset`, `none → ∅`). -/
theorem dos14_whitebox_set_iff {F : Type} [Field F] [DecidableEq F] {n D : Nat}
    (hchar : CharZero F ∨ D < ringChar F) (pit : WhiteBoxPIT F)
    (C_f C_g : AlgCircuit F n) (hCf_deg : C_f.formalDegree ≤ D) (hCg_deg : C_g.formalDegree ≤ D) :
    let nodes := natCastNodes F D
    (∀ a, dos14WhiteBoxSET pit D nodes C_f C_g = some a →
      a ∈ shiftCoset C_f.toMvPoly C_g.toMvPoly) ∧
    (dos14WhiteBoxSET pit D nodes C_f C_g = none →
      shiftCoset C_f.toMvPoly C_g.toMvPoly = ∅) := by
  have h := dos14WhiteBoxLoop_spec hchar pit (natCastNodes_inj_of_charGuard hchar)
    C_f C_g hCf_deg hCg_deg D (le_refl D)
  refine ⟨fun a ha => ?_, h.2⟩
  have hm := h.1 a ha
  rw [Nat.sub_self] at hm
  exact matchesFrom_zero_iff_mem (C_f.totalDegree_toMvPoly_le.trans hCf_deg)
    (C_g.totalDegree_toMvPoly_le.trans hCg_deg) hm

/-- **`[DOS14-E1]` Bidirectional Symmetry Bridge:**
`Theorem 1.5` (which searches for `a` with `g(x + a) = f(x)`) reduces directly to
`dos14BlackBoxSET`/`dos14WhiteBoxSET` (`f(x + a) = g(x)`) by negating `a` via `mem_shiftCoset_iff_neg`;
and when `C_f.PolyEq C_g`, `dos14WhiteBoxSET` never returns `none` (returning `some 0` when zero
satisfies every step). -/
theorem dos14_theorem_1_5_bidirectional {F : Type} [Field F] [DecidableEq F] {n D : Nat}
    (hchar : CharZero F ∨ D < ringChar F) (pit : WhiteBoxPIT F)
    (C_f C_g : AlgCircuit F n) (hCf_deg : C_f.formalDegree ≤ D) (hCg_deg : C_g.formalDegree ≤ D) :
    let res := (dos14WhiteBoxSET pit D (natCastNodes F D) C_f C_g).map Neg.neg
    (∀ a, res = some a → a ∈ shiftCoset C_g.toMvPoly C_f.toMvPoly) ∧
    (res = none → shiftCoset C_g.toMvPoly C_f.toMvPoly = ∅) ∧
    (C_f.PolyEq C_g → res ≠ none) := by
  have hw := dos14_whitebox_set_iff hchar pit C_f C_g hCf_deg hCg_deg
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact (mem_shiftCoset_iff_neg _ _ b).mp (hw.1 b hb)
  · intro hnone
    have h0 := hw.2 (Option.map_eq_none_iff.mp hnone)
    ext a
    simp only [Set.mem_empty_iff_false, iff_false]
    intro ha
    have hmem : -a ∈ shiftCoset C_f.toMvPoly C_g.toMvPoly := by
      have := (mem_shiftCoset_iff_neg C_g.toMvPoly C_f.toMvPoly a).mp ha
      simpa using this
    rw [h0] at hmem
    exact hmem
  · intro hpoly hnone
    have h0 := hw.2 (Option.map_eq_none_iff.mp hnone)
    have hmv : C_f.toMvPoly = C_g.toMvPoly :=
      (AlgCircuit.polyEq_iff_toMvPoly_eq C_f C_g).mp hpoly
    have hz : (0 : Fin n → F) ∈ shiftCoset C_f.toMvPoly C_g.toMvPoly := by
      change shiftHom (0 : Fin n → F) C_f.toMvPoly = C_g.toMvPoly
      rw [shiftHom_zero, hmv]
    rw [h0] at hz
    exact hz

/-- **Repaired Randomized Algorithm 1 (`Lemma 2.5` + `Theorem 1.6`, `[DOS14-CHAR]`):**
Runs `k = 0 .. D` using disjoint static tape slices (`slot 0` for `H^D(f) = H^D(g)`, and
`slotBase := 1 + k * (n + 2) * D` for step `k + 1`). -/
def dos14RandomizedLoop {F : Type} [Field F] [DecidableEq F] {n D t : Nat}
    (eval_f eval_g : (Fin n → F) → F) (nodes : Fin (D + 1) → F)
    (tape : Nat → Fin t → (Fin n → F)) : Nat → Option (Fin n → F)
  | 0 =>
      if (List.finRange t).any fun r =>
          decide (bbHomogEval eval_f nodes D (tape 0 r) -
            bbHomogEval eval_g nodes D (tape 0 r) ≠ 0)
      then none
      else some 0
  | k + 1 =>
      match dos14RandomizedLoop eval_f eval_g nodes tape k with
      | none => none
      | some a =>
          let idx := List.range' (D - (k + 1)) (k + 1)
          let P (i : Nat) (j : Fin n) (x : Fin n → F) : F :=
            bbDirDerivHomogEval eval_f nodes a j i x
          let Q (i : Nat) (x : Fin n → F) : F :=
            bbHomogEval eval_g nodes i x -
              bbHomogEval (fun y => eval_f (fun v => y v + a v)) nodes i x
          let slotBase := 1 + k * (n + 2) * D
          (randSchurSolve P Q idx tape slotBase).map (fun u => a + u)

/-- Repaired Randomized Shift Equivalence Test (`Theorem 1.6`, `[DOS14-CHAR]`). -/
def dos14RandomizedSET {F : Type} [Field F] [DecidableEq F] {n D t : Nat}
    (eval_f eval_g : (Fin n → F) → F) (nodes : Fin (D + 1) → F)
    (tape : Nat → Fin t → (Fin n → F)) : Option (Fin n → F) :=
  dos14RandomizedLoop eval_f eval_g nodes tape D

/-- Total number of static `t`-sample PIT blocks consumed by `dos14RandomizedSET`. -/
def randTapeSlots (n D : Nat) : Nat :=
  1 + D * (n + 2) * D

private def randSchurRoundState {F : Type} [Field F] [DecidableEq F] {ι : Type} {n m t : Nat}
    (P : ι → Fin n → (Fin m → F) → F) (Q : ι → (Fin m → F) → F) (idx : List ι)
    (tape : Nat → Fin t → (Fin m → F)) (slotBase : Nat) :
    Nat → Option (List ((Fin n → F) × F))
  | 0 => some []
  | r + 1 =>
      match randSchurRoundState P Q idx tape slotBase r with
      | none => none
      | some eqns =>
          match solveLinearSystem n eqns with
          | none => none
          | some u =>
              let resid (i : ι) (x : Fin m → F) : F := (∑ j : Fin n, u j * P i j x) - Q i x
              match idx.zipIdx.find? fun ip =>
                  (List.finRange t).any fun r' =>
                    decide (resid ip.1 (tape (slotBase + r * idx.length + ip.2) r') ≠ 0) with
              | none => none
              | some (iStar, pos) =>
                  let sl := slotBase + r * idx.length + pos
                  match (List.finRange t).find? fun r' =>
                      decide (resid iStar (tape sl r') ≠ 0) with
                  | none => none
                  | some rStar =>
                      let xStar := tape sl rStar
                      some (eqns ++ [(fun j => P iStar j xStar, Q iStar xStar)])

private theorem randSchurRoundState_congr {F : Type} [Field F] [DecidableEq F] {ι : Type}
    {n m t : Nat} (P : ι → Fin n → (Fin m → F) → F) (Q : ι → (Fin m → F) → F)
    (idx : List ι) (slotBase : Nat) (t1 t2 : Nat → Fin t → (Fin m → F)) :
    ∀ r : Nat, (∀ j < slotBase + r * idx.length, t1 j = t2 j) →
      randSchurRoundState P Q idx t1 slotBase r = randSchurRoundState P Q idx t2 slotBase r
  | 0, _ => rfl
  | r + 1, h12 => by
      simp only [randSchurRoundState]
      have ih := randSchurRoundState_congr P Q idx slotBase t1 t2 r fun j hj =>
        h12 j (lt_of_lt_of_le hj (by apply Nat.add_le_add_left; exact Nat.mul_le_mul_right _ (by omega)))
      rw [ih]
      cases randSchurRoundState P Q idx t2 slotBase r with
      | none => rfl
      | some eqns =>
          dsimp only
          cases solveLinearSystem n eqns with
          | none => rfl
          | some u =>
              dsimp only
              have hfind_c : List.find? (fun ip => (List.finRange t).any fun r' =>
                    decide (((∑ j : Fin n, u j * P ip.1 j (t1 (slotBase + r * idx.length + ip.2) r')) -
                      Q ip.1 (t1 (slotBase + r * idx.length + ip.2) r')) ≠ 0)) idx.zipIdx =
                  List.find? (fun ip => (List.finRange t).any fun r' =>
                    decide (((∑ j : Fin n, u j * P ip.1 j (t2 (slotBase + r * idx.length + ip.2) r')) -
                      Q ip.1 (t2 (slotBase + r * idx.length + ip.2) r')) ≠ 0)) idx.zipIdx := by
                refine List.find?_congr fun ip hip_mem => ?_
                have hip := (List.mem_zipIdx hip_mem).2.1
                rw [h12 (slotBase + r * idx.length + ip.2) (by
                  calc slotBase + r * idx.length + ip.2
                      < slotBase + r * idx.length + idx.length := by omega
                    _ = slotBase + (r + 1) * idx.length := by ring)]
              rw [hfind_c]
              cases hf : List.find? (fun ip => (List.finRange t).any fun r' =>
                  decide (((∑ j : Fin n, u j * P ip.1 j (t2 (slotBase + r * idx.length + ip.2) r')) -
                    Q ip.1 (t2 (slotBase + r * idx.length + ip.2) r')) ≠ 0)) idx.zipIdx with
              | none => rfl
              | some ip =>
                  dsimp only
                  have hip := (List.mem_zipIdx (List.mem_of_find?_eq_some hf)).2.1
                  rw [h12 (slotBase + r * idx.length + ip.2) (by
                    calc slotBase + r * idx.length + ip.2
                        < slotBase + r * idx.length + idx.length := by omega
                      _ = slotBase + (r + 1) * idx.length := by ring)]

private theorem randSchur_goodTape_spec {F : Type} [Field F] [DecidableEq F] {ι : Type}
    {n m t : Nat}
    {P : ι → Fin n → (Fin m → F) → F} {Q : ι → (Fin m → F) → F}
    {Ppoly : ι → Fin n → MvPolynomial (Fin m) F} {Qpoly : ι → MvPolynomial (Fin m) F}
    {idx : List ι} (hP : ∀ i ∈ idx, ∀ j x, P i j x = MvPolynomial.eval x (Ppoly i j))
    (hQ : ∀ i ∈ idx, ∀ x, Q i x = MvPolynomial.eval x (Qpoly i))
    (tape : Nat → Fin t → (Fin m → F)) (slotBase : Nat)
    (hslot_good : ∀ (roundIdx pos : Nat) (hpos : pos < idx.length)
        (eqns : List ((Fin n → F) × F)) (u : Fin n → F),
        roundIdx < n + 2 →
        randSchurRoundState P Q idx tape slotBase roundIdx = some eqns →
        solveLinearSystem n eqns = some u →
        let i := idx[pos]
        let R := (∑ j : Fin n, u j • Ppoly i j) - Qpoly i
        R ≠ 0 →
        ∃ r : Fin t, MvPolynomial.eval (tape (slotBase + roundIdx * idx.length + pos) r) R ≠ 0) :
    ∀ (fuel roundIdx : Nat) (eqns : List ((Fin n → F) × F)),
      roundIdx + fuel ≤ n + 2 →
      randSchurRoundState P Q idx tape slotBase roundIdx = some eqns →
      (solveLinearSystem n eqns = none ∨
        Module.finrank F (eqnsKernelSubmodule eqns) + 2 ≤ fuel) →
      (∀ u, randSchurRec P Q idx tape slotBase fuel roundIdx eqns = some u →
        ∀ i ∈ idx, (∑ j : Fin n, u j • Ppoly i j) = Qpoly i) ∧
      (randSchurRec P Q idx tape slotBase fuel roundIdx eqns = none →
        ¬ ∃ u : Fin n → F,
          (∀ e ∈ eqns, dotRow e.1 u = e.2) ∧
          (∀ i ∈ idx, (∑ j : Fin n, u j • Ppoly i j) = Qpoly i))
  | 0, _, eqns, _, _, hinv => by
      rcases hinv with hnone | hge
      · refine ⟨(fun u hs => by cases hs), fun _ ⟨u, ⟨he, _⟩⟩ => ?_⟩
        exact (solveLinearSystem_spec n eqns).2 hnone ⟨u, he⟩
      · omega
  | fuel + 1, roundIdx, eqns, hbound, hrst, hinv => by
      unfold randSchurRec
      cases hsol : solveLinearSystem n eqns with
      | none =>
          dsimp only
          refine ⟨(fun u hs => by cases hs), fun _ ⟨u, ⟨he, _⟩⟩ => (solveLinearSystem_spec n eqns).2 hsol ⟨u, he⟩⟩
      | some u =>
          dsimp only
          have hfin_ge : Module.finrank F (eqnsKernelSubmodule eqns) + 2 ≤ fuel + 1 := by
            rcases hinv with hnone | hge
            · rw [hsol] at hnone; cases hnone
            · exact hge
          have hu_eqns := (solveLinearSystem_spec n eqns).1 u hsol
          let resid (i : ι) (x : Fin m → F) : F := (∑ j : Fin n, u j * P i j x) - Q i x
          have hresid_eval : ∀ i ∈ idx, ∀ x,
              resid i x = MvPolynomial.eval x ((∑ j : Fin n, u j • Ppoly i j) - Qpoly i) := by
            intro i hi x
            simp only [resid, map_sub, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, hP i hi,
              hQ i hi, mul_comm (u _)]
          cases hfind : idx.zipIdx.find? fun ip => (List.finRange t).any fun r =>
              decide (resid ip.1 (tape (slotBase + roundIdx * idx.length + ip.2) r) ≠ 0) with
          | none =>
              dsimp only; refine ⟨fun u' hs i hi => ?_, fun hnone => by cases hnone⟩
              have hu_eq := Option.some.inj hs; subst hu_eq
              apply sub_eq_zero.mp; obtain ⟨pos, hpos, hget⟩ := List.getElem_of_mem hi; by_contra hnz
              obtain ⟨r, hr⟩ := hslot_good roundIdx pos hpos eqns u (by omega) hrst hsol (by simpa [hget] using hnz)
              have hmem_zip : (idx[pos], pos) ∈ idx.zipIdx :=
                List.mem_iff_getElem.mpr ⟨pos, by simp [hpos], by simp⟩
              have hno := List.find?_eq_none.mp hfind (idx[pos], pos) hmem_zip
              simp only [Bool.not_eq_true, List.any_eq_false, List.mem_finRange, decide_eq_true_eq, not_not,
                forall_true_left] at hno
              have h0 := hno r; rw [hresid_eval idx[pos] (hget ▸ hi)] at h0; exact hr (by simpa [hget] using h0)
          | some ip =>
              let iStar := ip.1; let pos := ip.2; dsimp only
              have hzip_mem : ip ∈ idx.zipIdx := List.mem_of_find?_eq_some hfind
              have hmem_pair := List.mem_zipIdx (k := 0) hzip_mem
              have hiStar_mem : iStar ∈ idx := by dsimp only [iStar]; rw [hmem_pair.2.2]; exact List.getElem_mem _
              have hsome_pred : (List.finRange t).any (fun r =>
                  decide (resid iStar (tape (slotBase + roundIdx * idx.length + pos) r) ≠ 0)) = true := by
                simpa [iStar, pos] using List.find?_some hfind
              cases hfind_r : (List.finRange t).find? fun r =>
                  decide (resid iStar (tape (slotBase + roundIdx * idx.length + pos) r) ≠ 0) with
              | none =>
                  dsimp only; obtain ⟨r, hr, hr_true⟩ := List.any_eq_true.mp hsome_pred
                  exact absurd (List.find?_eq_none.mp hfind_r r hr) (by simpa using hr_true)
              | some rStar =>
                  dsimp only
                  have hr_nz : resid iStar (tape (slotBase + roundIdx * idx.length + pos) rStar) ≠ 0 := by
                    simpa [decide_eq_true_eq] using List.find?_some hfind_r
                  let xStar := tape (slotBase + roundIdx * idx.length + pos) rStar
                  let row : Fin n → F := fun j => P iStar j xStar; let rhs : F := Q iStar xStar
                  have hrow_ne : dotRow row u ≠ rhs := fun heq => hr_nz (by
                    dsimp [resid, xStar]; rw [sub_eq_zero]; simpa [dotRow, row, rhs, mul_comm] using heq)
                  let newEqns := eqns ++ [(row, rhs)]
                  have hnew_rst : randSchurRoundState P Q idx tape slotBase (roundIdx + 1) = some newEqns := by
                    dsimp only [resid] at hfind hfind_r
                    simp only [randSchurRoundState, hrst, hsol, hfind, newEqns]
                    have hfr : (List.finRange t).find? (fun r => decide (((∑ j : Fin n, u j * P iStar j
                        (tape (slotBase + roundIdx * idx.length + pos) r)) -
                        Q iStar (tape (slotBase + roundIdx * idx.length + pos) r)) ≠ 0)) = some rStar := hfind_r
                    rw [hfr]
                  have hnew_inv : solveLinearSystem n newEqns = none ∨
                      Module.finrank F (eqnsKernelSubmodule newEqns) + 2 ≤ fuel := by
                    cases hsol2 : solveLinearSystem n newEqns with
                    | none => exact Or.inl rfl
                    | some u' =>
                        right; have hu'_mem := (solveLinearSystem_spec n newEqns).1 u' hsol2
                        have hlt_sub := eqnsKernel_strict_of_new eqns row rhs hu_eqns hrow_ne
                          ⟨fun e he => hu'_mem e (List.mem_append_left _ he),
                           hu'_mem (row, rhs) (List.mem_append_right _ (by simp))⟩
                        have hlt_rank := Submodule.finrank_strictMono hlt_sub
                        exact Nat.le_of_lt_succ (lt_of_lt_of_le (Nat.add_lt_add_right hlt_rank 2) hfin_ge)
                  have ih := randSchur_goodTape_spec hP hQ tape slotBase hslot_good fuel
                    (roundIdx + 1) newEqns (by omega) hnew_rst hnew_inv
                  refine ⟨ih.1, fun hnone ⟨u', ⟨hu'_eq, hu'_poly⟩⟩ => ?_⟩
                  apply ih.2 hnone
                  refine ⟨u', fun e he => ?_, hu'_poly⟩
                  rcases List.mem_append.mp he with he1 | he2
                  · exact hu'_eq e he1
                  · have he_eq : e = (row, rhs) := by simpa using he2
                    subst he_eq
                    have hp := congrArg (MvPolynomial.eval xStar) (hu'_poly iStar hiStar_mem)
                    simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
                      ← hP iStar hiStar_mem, ← hQ iStar hiStar_mem] at hp
                    simpa [dotRow, row, rhs, mul_comm] using hp

/-- **Exactness on Good Random Tapes (`Theorem 1.6` Deterministic Core):**
Whenever every nonzero residual reached by `dos14RandomizedSET` avoids hitting all `t` samples in
its tape block, `dos14RandomizedSET` returns `some a → a ∈ shiftCoset f g` and
`shiftCoset f g ≠ ∅ → dos14RandomizedSET ≠ none`. -/
theorem dos14_randomized_set_goodTape {F : Type} [Field F] [DecidableEq F] {n D t : Nat}
    (hchar : CharZero F ∨ D < ringChar F)
    {eval_f eval_g : (Fin n → F) → F} {f g : MvPolynomial (Fin n) F}
    (hev_f : ∀ y, eval_f y = MvPolynomial.eval y f)
    (hev_g : ∀ y, eval_g y = MvPolynomial.eval y g)
    {nodes : Fin (D + 1) → F} (hinj : Function.Injective nodes)
    (hf_deg : f.totalDegree ≤ D) (hg_deg : g.totalDegree ≤ D)
    (tape : Nat → Fin t → (Fin n → F))
    (htop_good : let R := MvPolynomial.homogeneousComponent D f - MvPolynomial.homogeneousComponent D g
      R ≠ 0 → ∃ r : Fin t, MvPolynomial.eval (tape 0 r) R ≠ 0)
    (hstep_good : ∀ k < D, ∀ a : Fin n → F, MatchesFrom D (D - k) f g a →
      dos14RandomizedLoop eval_f eval_g nodes tape k = some a →
      let idx := List.range' (D - (k + 1)) (k + 1)
      let P (i : Nat) (j : Fin n) (x : Fin n → F) : F :=
        bbDirDerivHomogEval eval_f nodes a j i x
      let Q (i : Nat) (x : Fin n → F) : F :=
        bbHomogEval eval_g nodes i x -
          bbHomogEval (fun y => eval_f (fun v => y v + a v)) nodes i x
      ∀ (roundIdx pos : Nat) (_hpos : pos < k + 1)
        (eqns : List ((Fin n → F) × F)) (u : Fin n → F),
        roundIdx < n + 2 →
        randSchurRoundState P Q idx tape (1 + k * (n + 2) * D) roundIdx = some eqns →
        solveLinearSystem n eqns = some u →
        let i := D - (k + 1) + pos
        let R := (∑ j : Fin n, u j •
          dirDerivHomog (Pi.single (M := fun _ => F) j 1) 1 (i + 1) (shiftHom a f)) -
          (MvPolynomial.homogeneousComponent i g - MvPolynomial.homogeneousComponent i (shiftHom a f))
        R ≠ 0 →
        ∃ r : Fin t, MvPolynomial.eval
          (tape (1 + k * (n + 2) * D + roundIdx * (k + 1) + pos) r) R ≠ 0) :
    (∀ a, dos14RandomizedSET eval_f eval_g nodes tape = some a → a ∈ shiftCoset f g) ∧
    (dos14RandomizedSET eval_f eval_g nodes tape = none → shiftCoset f g = ∅) := by
  have hloop : ∀ k ≤ D,
      (∀ a, dos14RandomizedLoop eval_f eval_g nodes tape k = some a → MatchesFrom D (D - k) f g a) ∧
      (dos14RandomizedLoop eval_f eval_g nodes tape k = none → shiftCoset f g = ∅) := by
    intro k
    induction k with
    | zero =>
        intro _; simp only [dos14RandomizedLoop]
        by_cases hany : (List.finRange t).any fun r =>
            decide (bbHomogEval eval_f nodes D (tape 0 r) - bbHomogEval eval_g nodes D (tape 0 r) ≠ 0)
        · simp only [hany, ↓reduceIte]; refine ⟨(fun a ha => by cases ha), fun _ => ?_⟩
          obtain ⟨r, _, hr⟩ := List.any_eq_true.mp hany; simp only [decide_eq_true_eq] at hr
          exact (matchesFrom_top hchar hf_deg).2 fun heq => hr (by
            rw [bbHomogEval_spec hev_f hinj hf_deg D _, bbHomogEval_spec hev_g hinj hg_deg D _, heq, sub_self])
        · simp only [hany, Bool.false_eq_true, ↓reduceIte]; refine ⟨fun a ha => ?_, fun hnone => by cases hnone⟩
          have ha0 : a = 0 := (Option.some.inj ha).symm; subst ha0
          refine (matchesFrom_top hchar hf_deg).1.mpr (by_contra fun hne => hany (by
            obtain ⟨r, hr⟩ := htop_good (sub_ne_zero.mpr hne)
            rw [List.any_eq_true]; refine ⟨r, List.mem_finRange r, by
              simp only [decide_eq_true_eq]
              rwa [bbHomogEval_spec hev_f hinj hf_deg D _, bbHomogEval_spec hev_g hinj hg_deg D _, ← map_sub]⟩))
    | succ k ih =>
        intro hkD; have ihk := ih (Nat.le_of_lt hkD); simp only [dos14RandomizedLoop]
        cases hprev : dos14RandomizedLoop eval_f eval_g nodes tape k with
        | none => exact ⟨(fun a ha => by cases ha), fun _ => ihk.2 hprev⟩
        | some a =>
            dsimp only
            have hm : MatchesFrom D (D - (k + 1) + 1) f g a := by
              have := ihk.1 a hprev; rwa [show D - (k + 1) + 1 = D - k by omega]
            let idx := List.range' (D - (k + 1)) (k + 1)
            let P (i : Nat) (j : Fin n) (x : Fin n → F) : F := bbDirDerivHomogEval eval_f nodes a j i x
            let Q (i : Nat) (x : Fin n → F) : F :=
              bbHomogEval eval_g nodes i x - bbHomogEval (fun y => eval_f (fun v => y v + a v)) nodes i x
            let Ppoly (i : Nat) (j : Fin n) : MvPolynomial (Fin n) F :=
              dirDerivHomog (Pi.single (M := fun _ => F) j 1) 1 (i + 1) (shiftHom a f)
            let Qpoly (i : Nat) : MvPolynomial (Fin n) F :=
              MvPolynomial.homogeneousComponent i g - MvPolynomial.homogeneousComponent i (shiftHom a f)
            have hP : ∀ i ∈ idx, ∀ j x, P i j x = MvPolynomial.eval x (Ppoly i j) := fun i hi j x => by
              have hi_mem := List.mem_range'.mp hi
              exact bbDirDerivHomogEval_spec hchar hev_f hinj hf_deg a j (by omega) x
            have hQ : ∀ i ∈ idx, ∀ x, Q i x = MvPolynomial.eval x (Qpoly i) := fun i _ x => by
              have hfa_deg : (shiftHom a f).totalDegree ≤ D := (totalDegree_shiftHom_le a f).trans hf_deg
              have hev_fa : ∀ y, eval_f (fun v => y v + a v) = MvPolynomial.eval y (shiftHom a f) :=
                fun y => by rw [hev_f, eval_shiftHom]
              dsimp [Q, Qpoly]; rw [map_sub, bbHomogEval_spec hev_g hinj hg_deg i x,
                bbHomogEval_spec hev_fa hinj hfa_deg i x]
            have hinv : solveLinearSystem n ([] : List ((Fin n → F) × F)) = none ∨
                Module.finrank F (eqnsKernelSubmodule ([] : List ((Fin n → F) × F))) + 2 ≤ n + 2 := by
              right; have hle := Submodule.finrank_le (eqnsKernelSubmodule (F := F) ([] : List ((Fin n → F) × F)))
              rw [Module.finrank_fin_fun] at hle; omega
            have hgood : ∀ (roundIdx pos : Nat) (hpos : pos < idx.length)
                (eqns : List ((Fin n → F) × F)) (u : Fin n → F), roundIdx < n + 2 →
                randSchurRoundState P Q idx tape (1 + k * (n + 2) * D) roundIdx = some eqns →
                solveLinearSystem n eqns = some u →
                let i := idx[pos]; let R := (∑ j : Fin n, u j • Ppoly i j) - Qpoly i
                R ≠ 0 → ∃ r : Fin t,
                  MvPolynomial.eval (tape (1 + k * (n + 2) * D + roundIdx * idx.length + pos) r) R ≠ 0 := by
              intro roundIdx pos hpos eqns u hround hrst hsol
              have hlen_idx : idx.length = k + 1 := List.length_range'
              have hget_idx : idx[pos] = D - (k + 1) + pos := by simp [idx, List.getElem_range']
              rw [hget_idx, hlen_idx]
              exact hstep_good k (by omega) a (ihk.1 a hprev) hprev roundIdx pos (by omega) eqns u hround hrst hsol
            have hsch := randSchur_goodTape_spec hP hQ tape (1 + k * (n + 2) * D) hgood (n + 2) 0 [] (by omega) rfl hinv
            cases hsolve : randSchurSolve P Q idx tape (1 + k * (n + 2) * D) with
            | none =>
                refine ⟨(fun c hc => by cases hc), fun _ => ?_⟩
                ext b; simp only [Set.mem_empty_iff_false, iff_false]; intro hb
                apply hsch.2 hsolve; refine ⟨b - a, fun _ he => by simp at he, fun i hi => ?_⟩
                obtain ⟨_, _, rfl⟩ := List.mem_range'.mp hi
                rw [← dirDerivHomog_eq_sum_single (b - a) _ (shiftHom a f)]
                exact alg1_step_complete hchar hf_deg (by omega) hkD hm hb _ (by omega) (by omega)
            | some u =>
                refine ⟨fun c hc => ?_, fun hnone => by cases hnone⟩
                have hceq : a + u = c := Option.some.inj (by simpa using hc); subst hceq
                refine alg1_step_sound hchar hf_deg (by omega) hkD hm fun i hi1 hiD => ?_
                have hi_mem : i ∈ idx := List.mem_range'.mpr ⟨i - (D - (k + 1)), by omega, by omega⟩
                rw [dirDerivHomog_eq_sum_single u i (shiftHom a f)]; exact hsch.1 u hsolve i hi_mem
  have hD := hloop D (le_refl D); refine ⟨fun a ha => ?_, hD.2⟩
  have hm := hD.1 a ha; rw [Nat.sub_self] at hm; exact matchesFrom_zero_iff_mem hf_deg hg_deg hm

private noncomputable def randTracePolyAtSlot {F : Type} [Field F] [DecidableEq F] {n D t : Nat}
    (eval_f eval_g : (Fin n → F) → F) (f g : MvPolynomial (Fin n) F)
    (nodes : Fin (D + 1) → F) (s : Nat) (tape : Nat → Fin t → (Fin n → F)) :
    Option (MvPolynomial (Fin n) F) :=
  if s = 0 then
    some (MvPolynomial.homogeneousComponent D f - MvPolynomial.homogeneousComponent D g)
  else if D = 0 then none
  else
    let idx1 := s - 1
    let stepBlock := (n + 2) * D
    let k := idx1 / stepBlock
    let rem := idx1 % stepBlock
    let roundIdx := rem / (k + 1)
    let pos := rem % (k + 1)
    if k < D ∧ roundIdx < n + 2 ∧ pos < k + 1 then
      match dos14RandomizedLoop eval_f eval_g nodes tape k with
      | none => none
      | some a =>
          let idx := List.range' (D - (k + 1)) (k + 1)
          let P (i : Nat) (j : Fin n) (x : Fin n → F) : F :=
            bbDirDerivHomogEval eval_f nodes a j i x
          let Q (i : Nat) (x : Fin n → F) : F :=
            bbHomogEval eval_g nodes i x -
              bbHomogEval (fun y => eval_f (fun v => y v + a v)) nodes i x
          let slotBase := 1 + k * stepBlock
          match randSchurRoundState P Q idx tape slotBase roundIdx with
          | none => none
          | some eqns =>
              match solveLinearSystem n eqns with
              | none => none
              | some u =>
                  let i := D - (k + 1) + pos
                  some ((∑ j : Fin n, u j • dirDerivHomog (Pi.single (M := fun _ => F) j 1)
                    1 (i + 1) (shiftHom a f)) -
                    (MvPolynomial.homogeneousComponent i g -
                      MvPolynomial.homogeneousComponent i (shiftHom a f)))
    else none

private theorem randTracePolyAtSlot_congr {F : Type} [Field F] [DecidableEq F] {n D t : Nat}
    (eval_f eval_g : (Fin n → F) → F) (f g : MvPolynomial (Fin n) F)
    (nodes : Fin (D + 1) → F) (s : Nat) (tape1 tape2 : Nat → Fin t → (Fin n → F))
    (hagree : ∀ j < s, tape1 j = tape2 j) :
    randTracePolyAtSlot eval_f eval_g f g nodes s tape1 =
      randTracePolyAtSlot eval_f eval_g f g nodes s tape2 := by
  have hsch_congr : ∀ (P : Nat → Fin n → (Fin n → F) → F) (Q : Nat → (Fin n → F) → F)
      (idx : List Nat) (slotBase fuel r0 : Nat) (eqns : List ((Fin n → F) × F))
      (t1 t2 : Nat → Fin t → (Fin n → F)),
      (∀ sl, slotBase + r0 * idx.length ≤ sl → sl < slotBase + (r0 + fuel) * idx.length →
        t1 sl = t2 sl) →
      randSchurRec P Q idx t1 slotBase fuel r0 eqns =
        randSchurRec P Q idx t2 slotBase fuel r0 eqns := by
    intro P Q idx slotBase fuel
    induction fuel with
    | zero => intro r0 eqns t1 t2 _; rfl
    | succ fuel ih =>
        intro r0 eqns t1 t2 h12
        simp only [randSchurRec]
        cases solveLinearSystem n eqns with
        | none => rfl
        | some u =>
            dsimp only
            have hfind_c : List.find? (fun ip => (List.finRange t).any fun r =>
                  decide (((∑ j : Fin n, u j * P ip.1 j (t1 (slotBase + r0 * idx.length + ip.2) r)) -
                    Q ip.1 (t1 (slotBase + r0 * idx.length + ip.2) r)) ≠ 0)) idx.zipIdx =
                List.find? (fun ip => (List.finRange t).any fun r =>
                  decide (((∑ j : Fin n, u j * P ip.1 j (t2 (slotBase + r0 * idx.length + ip.2) r)) -
                    Q ip.1 (t2 (slotBase + r0 * idx.length + ip.2) r)) ≠ 0)) idx.zipIdx := by
              refine List.find?_congr fun ip hip_mem => ?_
              have hip := (List.mem_zipIdx hip_mem).2.1
              have hmul : (r0 + 1) * idx.length ≤ (r0 + (fuel + 1)) * idx.length :=
                Nat.mul_le_mul_right _ (by omega)
              have hring : slotBase + r0 * idx.length + idx.length = slotBase + (r0 + 1) * idx.length := by ring
              rw [h12 (slotBase + r0 * idx.length + ip.2) (Nat.le_add_right _ _) (by omega)]
            rw [hfind_c]
            cases hf : List.find? (fun ip => (List.finRange t).any fun r =>
                decide (((∑ j : Fin n, u j * P ip.1 j (t2 (slotBase + r0 * idx.length + ip.2) r)) -
                  Q ip.1 (t2 (slotBase + r0 * idx.length + ip.2) r)) ≠ 0)) idx.zipIdx with
            | none => rfl
            | some ip =>
                dsimp only
                have hip := (List.mem_zipIdx (List.mem_of_find?_eq_some hf)).2.1
                have hmul : (r0 + 1) * idx.length ≤ (r0 + (fuel + 1)) * idx.length :=
                  Nat.mul_le_mul_right _ (by omega)
                have hring : slotBase + r0 * idx.length + idx.length = slotBase + (r0 + 1) * idx.length := by ring
                rw [h12 (slotBase + r0 * idx.length + ip.2) (Nat.le_add_right _ _) (by omega)]
                cases (List.finRange t).find? _ with
                | none => rfl
                | some rStar =>
                    dsimp only; apply ih (r0 + 1)
                    intro sl hsl1 hsl2
                    exact h12 sl (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hsl1)
                      (lt_of_lt_of_eq hsl2 (congrArg (slotBase + · * idx.length) (by omega)))
  have hloop_congr : ∀ k ≤ D, (∀ j < 1 + k * (n + 2) * D, tape1 j = tape2 j) →
      dos14RandomizedLoop eval_f eval_g nodes tape1 k = dos14RandomizedLoop eval_f eval_g nodes tape2 k := by
    intro k
    induction k with
    | zero => intro _ h0; simp only [dos14RandomizedLoop, h0 0 (by omega)]
    | succ k ih =>
        intro hkD h12
        simp only [dos14RandomizedLoop]
        rw [ih (Nat.le_of_lt hkD) fun j hj => h12 j (lt_of_lt_of_le hj (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ k))) _))]
        cases dos14RandomizedLoop eval_f eval_g nodes tape2 k with
        | none => rfl
        | some a =>
            dsimp only; unfold randSchurSolve; congr 1
            apply hsch_congr
            intro sl hsl1 hsl2
            have hlen : (List.range' (D - (k + 1)) (k + 1)).length = k + 1 := List.length_range'
            rw [Nat.zero_add, hlen] at hsl2
            exact h12 sl (lt_of_lt_of_le hsl2 (by
              calc 1 + k * (n + 2) * D + (n + 2) * (k + 1)
                  ≤ 1 + k * (n + 2) * D + (n + 2) * D := Nat.add_le_add_left (Nat.mul_le_mul_left _ hkD) _
                _ = 1 + (k + 1) * (n + 2) * D := by ring))
  unfold randTracePolyAtSlot
  by_cases hs0 : s = 0
  · simp only [hs0, ↓reduceIte]
  · simp only [hs0, ↓reduceIte]
    by_cases hD0 : D = 0
    · simp only [hD0, ↓reduceIte]
    · simp only [hD0, ↓reduceIte]
      set k := (s - 1) / ((n + 2) * D); set roundIdx := ((s - 1) % ((n + 2) * D)) / (k + 1)
      set pos := ((s - 1) % ((n + 2) * D)) % (k + 1)
      by_cases hlt : k < D ∧ roundIdx < n + 2 ∧ pos < k + 1
      · simp only [hlt, and_self, ↓reduceIte]
        have hdiv1 := Nat.div_add_mod (s - 1) ((n + 2) * D)
        have hdiv2 := Nat.div_add_mod ((s - 1) % ((n + 2) * D)) (k + 1)
        change ((n + 2) * D) * k + (s - 1) % ((n + 2) * D) = s - 1 at hdiv1
        change (k + 1) * roundIdx + pos = (s - 1) % ((n + 2) * D) at hdiv2
        have hs_eq : s = 1 + k * ((n + 2) * D) + roundIdx * (k + 1) + pos := by
          rw [Nat.mul_comm k ((n + 2) * D), Nat.mul_comm roundIdx (k + 1)]; omega
        rw [hloop_congr k (Nat.le_of_lt hlt.1) fun j hj => by rw [Nat.mul_assoc] at hj; exact hagree j (by omega)]
        cases dos14RandomizedLoop eval_f eval_g nodes tape2 k with
        | none => rfl
        | some a =>
            dsimp only
            have hlen : (List.range' (D - (k + 1)) (k + 1)).length = k + 1 := List.length_range'
            have hrst_eq := randSchurRoundState_congr (n := n) (m := n)
              (fun i j x => bbDirDerivHomogEval eval_f nodes a j i x)
              (fun i x => bbHomogEval eval_g nodes i x - bbHomogEval (fun y => eval_f (fun v => y v + a v)) nodes i x)
              (List.range' (D - (k + 1)) (k + 1)) (1 + k * ((n + 2) * D)) tape1 tape2 roundIdx
              fun j hj => hagree j (by rw [hlen] at hj; omega)
            rw [hrst_eq]
      · simp only [hlt, ↓reduceIte]

private theorem randTracePolyAtSlot_deg {F : Type} [Field F] [DecidableEq F] {n D t : Nat}
    (eval_f eval_g : (Fin n → F) → F) (f g : MvPolynomial (Fin n) F)
    (nodes : Fin (D + 1) → F) (s : Nat) (tape : Nat → Fin t → (Fin n → F))
    {R : MvPolynomial (Fin n) F} (hR : randTracePolyAtSlot eval_f eval_g f g nodes s tape = some R) :
    R.totalDegree ≤ D := by
  unfold randTracePolyAtSlot at hR
  by_cases hs0 : s = 0
  · simp only [hs0, ↓reduceIte] at hR; rw [← Option.some.inj hR]
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
      (MvPolynomial.homogeneousComponent_isHomogeneous D f).totalDegree_le
      (MvPolynomial.homogeneousComponent_isHomogeneous D g).totalDegree_le)
  · simp only [hs0, ↓reduceIte] at hR
    by_cases hD0 : D = 0
    · simp [hD0] at hR
    · simp only [hD0, ↓reduceIte] at hR
      set k := (s - 1) / ((n + 2) * D); set roundIdx := ((s - 1) % ((n + 2) * D)) / (k + 1)
      set pos := ((s - 1) % ((n + 2) * D)) % (k + 1)
      by_cases hlt : k < D ∧ roundIdx < n + 2 ∧ pos < k + 1
      · simp only [hlt, and_self, ↓reduceIte] at hR
        cases hloop : dos14RandomizedLoop eval_f eval_g nodes tape k with
        | none => simp [hloop] at hR
        | some a =>
            simp only [hloop] at hR
            cases hrst : randSchurRoundState (F := F) (ι := Nat) (n := n) (m := n) (t := t)
                (fun i j x => bbDirDerivHomogEval eval_f nodes a j i x)
                (fun i x => bbHomogEval eval_g nodes i x - bbHomogEval (fun y => eval_f (fun v => y v + a v)) nodes i x)
                (List.range' (D - (k + 1)) (k + 1)) tape (1 + k * ((n + 2) * D)) roundIdx with
            | none => simp [hrst] at hR
            | some eqns =>
                simp only [hrst] at hR
                cases hsol : solveLinearSystem n eqns with
                | none => simp [hsol] at hR
                | some u =>
                    simp only [hsol] at hR; rw [← Option.some.inj hR]
                    set i := D - (k + 1) + pos; have hiD : i < D := by omega
                    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
                    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le_iff.mpr fun j _ =>
                        (MvPolynomial.totalDegree_smul_le (u j) _).trans
                          ((dirDeriv_isHomogeneous _ 1 (i + 1)
                            (MvPolynomial.homogeneousComponent_isHomogeneous (i + 1) _)).1.totalDegree_le.trans
                            (by omega)))
                    · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
                        ((MvPolynomial.homogeneousComponent_isHomogeneous i g).totalDegree_le.trans (by omega))
                        ((MvPolynomial.homogeneousComponent_isHomogeneous i _).totalDegree_le.trans (by omega)))
      · simp only [hlt, ↓reduceIte] at hR; cases hR

section
open Classical

/-- **`Theorem 1.6` (`[DOS14-CHAR]`, Two-Sided Error Amplified Randomized Shift Equivalence):**
Under `CharZero F ∨ D < ringChar F` (`1 ≤ D`), over any finite grid `S ⊆ F` with
`|S| ≥ D + 1`, repeating each PIT check `t = D * L` times (`O(d log(d/ε))` reps for
`L ≥ Nat.clog 2 (randTapeSlots n D * q)`) bounds BOTH false-positive (`some a ∉ S_{f,g}`)
and false-negative (`S_{f,g} ≠ ∅` returning `none`) tape fractions by `1 / q` (or `t = L` reps
when `2 * D ≤ |S|`). -/
theorem dos14_randomized_set_two_sided_error {F : Type} [Field F] [DecidableEq F]
    {n D t q : Nat} (hD : 1 ≤ D) (hq : 1 ≤ q)
    (hchar : CharZero F ∨ D < ringChar F)
    {eval_f eval_g : (Fin n → F) → F} {f g : MvPolynomial (Fin n) F}
    (hev_f : ∀ y, eval_f y = MvPolynomial.eval y f)
    (hev_g : ∀ y, eval_g y = MvPolynomial.eval y g)
    (hf_deg : f.totalDegree ≤ D) (hg_deg : g.totalDegree ≤ D)
    (S : Finset F) (hS : D + 1 ≤ S.card)
    (ht_bound : ((D : ℚ) / (S.card : ℚ)) ^ t ≤ (1 : ℚ) / (randTapeSlots n D * q)) :
    let K := randTapeSlots n D
    let nodes := natCastNodes F D
    let ElemVec := Fin n → { x : F // x ∈ S }
    let Tape := Fin K → Fin t → ElemVec
    let toTape (T : Tape) : Nat → Fin t → (Fin n → F) :=
      fun s r => if h : s < K then fun j => (T ⟨s, h⟩ r j).1 else 0
    (Finset.univ.filter fun T : Tape =>
      (∃ a, dos14RandomizedSET eval_f eval_g nodes (toTape T) = some a ∧ a ∉ shiftCoset f g) ∨
      (shiftCoset f g ≠ ∅ ∧ dos14RandomizedSET eval_f eval_g nodes (toTape T) = none)).card ≤
      Fintype.card Tape / q ∧
    ((Finset.univ.filter fun T : Tape =>
      (∃ a, dos14RandomizedSET eval_f eval_g nodes (toTape T) = some a ∧ a ∉ shiftCoset f g) ∨
      (shiftCoset f g ≠ ∅ ∧ dos14RandomizedSET eval_f eval_g nodes (toTape T) = none)).card : ℚ) ≤
      ((1 : ℚ) / q) * (Fintype.card Tape : ℚ) := by
  intro K nodes ElemVec Tape toTape
  set errSet : Finset Tape := Finset.univ.filter fun T : Tape =>
    (∃ a, dos14RandomizedSET eval_f eval_g nodes (toTape T) = some a ∧ a ∉ shiftCoset f g) ∨
    (shiftCoset f g ≠ ∅ ∧ dos14RandomizedSET eval_f eval_g nodes (toTape T) = none)
  have hinj := natCastNodes_inj_of_charGuard (F := F) hchar
  let bad (s : Fin K) (T : Tape) : Prop :=
    match randTracePolyAtSlot eval_f eval_g f g nodes s.val (toTape T) with
    | none => False
    | some P => P ≠ 0 ∧ P.totalDegree ≤ D ∧
        ∀ r : Fin t, MvPolynomial.eval (fun j => (T s r j).1) P = 0
  have : ∀ s, DecidablePred (bad s) := fun s T => Classical.propDecidable _
  have hgood_subset : ∀ T : Tape, (¬ ∃ s : Fin K, bad s T) →
      ¬ ((∃ a, dos14RandomizedSET eval_f eval_g nodes (toTape T) = some a ∧ a ∉ shiftCoset f g) ∨
        (shiftCoset f g ≠ ∅ ∧ dos14RandomizedSET eval_f eval_g nodes (toTape T) = none)) := by
    intro T hno
    push Not at hno
    have hgt := dos14_randomized_set_goodTape hchar hev_f hev_g hinj hf_deg hg_deg (toTape T)
      (by
        intro R hRnz
        have hs0 : bad ⟨0, by unfold K randTapeSlots; omega⟩ T → False := fun hb =>
          hno ⟨0, by unfold K randTapeSlots; omega⟩ hb
        by_contra hall
        push Not at hall
        apply hs0
        simp only [bad, randTracePolyAtSlot, ↓reduceIte]
        refine ⟨hRnz, (MvPolynomial.totalDegree_sub _ _).trans (max_le
          (MvPolynomial.homogeneousComponent_isHomogeneous D f).totalDegree_le
          (MvPolynomial.homogeneousComponent_isHomogeneous D g).totalDegree_le), fun r => ?_⟩
        dsimp only [R] at hall
        simpa [toTape, show (0 : Nat) < K by unfold K randTapeSlots; omega, map_sub] using hall r)
      (by
        intro k hkD a _hm hprev idx P Q roundIdx pos hpos eqns u hround hrst hsol i R hRnz
        let slot : Nat := 1 + k * (n + 2) * D + roundIdx * (k + 1) + pos
        have hlt_blk : roundIdx * (k + 1) + pos < (n + 2) * D :=
          calc roundIdx * (k + 1) + pos
              < roundIdx * (k + 1) + (k + 1) := Nat.add_lt_add_left hpos _
            _ = (roundIdx + 1) * (k + 1) := by ring
            _ ≤ (n + 2) * D := Nat.mul_le_mul (Nat.succ_le_of_lt hround) (Nat.succ_le_of_lt hkD)
        have hk_mul : k * ((n + 2) * D) + (n + 2) * D ≤ D * ((n + 2) * D) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hkD
        have hslot_lt : slot < K := by
          unfold slot K randTapeSlots
          rw [Nat.mul_assoc k, Nat.mul_assoc D]
          omega
        by_contra hall
        push Not at hall
        have hslot_nz : slot ≠ 0 := by unfold slot; omega
        have hD_nz : D ≠ 0 := by omega
        have hidx1 : slot - 1 = ((n + 2) * D) * k + (roundIdx * (k + 1) + pos) := by
          unfold slot; rw [Nat.mul_assoc, Nat.mul_comm k]; omega
        have hdiv1 : (slot - 1) / ((n + 2) * D) = k := by
          rw [hidx1, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt_blk, Nat.add_zero]
        have hmod1 : (slot - 1) % ((n + 2) * D) = roundIdx * (k + 1) + pos := by
          rw [hidx1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_blk]
        have hdiv2 : ((slot - 1) % ((n + 2) * D)) / (k + 1) = roundIdx := by
          rw [hmod1, Nat.mul_comm roundIdx (k + 1), Nat.mul_add_div (Nat.succ_pos k),
            Nat.div_eq_of_lt hpos, Nat.add_zero]
        have hmod2 : ((slot - 1) % ((n + 2) * D)) % (k + 1) = pos := by
          rw [hmod1, Nat.mul_comm roundIdx (k + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hpos]
        have htr : randTracePolyAtSlot eval_f eval_g f g nodes slot (toTape T) = some R := by
          unfold randTracePolyAtSlot; simp only [hslot_nz, ↓reduceIte, hD_nz]
          rw [show (slot - 1) / ((n + 2) * D) = k from hdiv1,
            show ((slot - 1) % ((n + 2) * D)) / (k + 1) = roundIdx from hdiv2,
            show ((slot - 1) % ((n + 2) * D)) % (k + 1) = pos from hmod2]
          simp only [hkD, hround, hpos, and_self, ↓reduceIte]; dsimp only [nodes]; rw [hprev]; dsimp only
          have hrst' : randSchurRoundState P Q idx (toTape T) (1 + k * ((n + 2) * D)) roundIdx = some eqns := by
            rw [← Nat.mul_assoc]; exact hrst
          dsimp only [P, Q, idx] at hrst'; rw [hrst']; dsimp only; rw [hsol]
        refine hno ⟨slot, hslot_lt⟩ ?_
        simp only [bad, htr]
        refine ⟨hRnz, randTracePolyAtSlot_deg eval_f eval_g f g nodes slot (toTape T) htr, fun r => ?_⟩
        simpa [toTape, slot, hslot_lt] using hall r)
    rintro (⟨a, ha, hna⟩ | ⟨hne, hnone⟩)
    · exact hna (hgt.1 a ha)
    · exact hne (hgt.2 hnone)
  have hS_pos : 0 < S.card := by omega
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hS_pos
  have hcard_elem : Fintype.card ElemVec = S.card ^ n := by simp [ElemVec]
  have hcard_blk : Fintype.card (Fin t → ElemVec) = (S.card ^ n) ^ t := by simp [hcard_elem]
  have hcard_tape : Fintype.card Tape = ((S.card ^ n) ^ t) ^ K := by simp [Tape, hcard_blk]
  have hK_pos : 1 ≤ K := by unfold K randTapeSlots; omega
  obtain ⟨K', hK_eq⟩ : ∃ K', K = K' + 1 := ⟨D * (n + 2) * D, by unfold K randTapeSlots; ring⟩
  have hbad_sub : errSet ⊆ Finset.univ.filter fun T : Tape => ∃ s : Fin K, bad s T := fun T hT => by
    by_contra hn
    exact hgood_subset T (fun hs => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩))
      (Finset.mem_filter.mp hT).2
  have hper_s : ∀ s : Fin K,
      (Finset.univ.filter (bad s)).card * S.card ^ t ≤
        (D ^ t * (S.card ^ n) ^ t) * ((S.card ^ n) ^ t) ^ K' := by
    intro s
    let s' : Fin (K' + 1) := s.cast hK_eq
    let e : ((Fin t → ElemVec) × (Fin K' → Fin t → ElemVec)) ≃ Tape :=
      { toFun := fun p j => Fin.insertNth (α := fun _ => Fin t → ElemVec) s' p.1 p.2 (j.cast hK_eq)
        invFun := fun T => (T s, fun j => T ((s'.succAbove j).cast hK_eq.symm))
        left_inv := fun ⟨b, other⟩ => Prod.ext
          (by dsimp only; rw [show s.cast hK_eq = s' from rfl, Fin.insertNth_apply_same])
          (by ext j r v
              have hfun : Fin.insertNth (α := fun _ => Fin t → ElemVec) s' b other
                  (((s'.succAbove j).cast hK_eq.symm).cast hK_eq) = other j := by
                rw [show ((s'.succAbove j).cast hK_eq.symm).cast hK_eq = s'.succAbove j from Fin.ext rfl,
                  Fin.insertNth_apply_succAbove]
              dsimp only; rw [hfun])
        right_inv := fun T => by
          ext j r v
          have hfun : Fin.insertNth (α := fun _ => Fin t → ElemVec) s' (T s)
              (fun i => T ((s'.succAbove i).cast hK_eq.symm)) (j.cast hK_eq) = T j := by
            by_cases h_eq : j.cast hK_eq = s'
            · have hsj : j = s := Fin.ext (by simpa [s'] using congrArg Fin.val h_eq)
              rw [h_eq, Fin.insertNth_apply_same, hsj]
            · obtain ⟨i, h_sa⟩ := Fin.exists_succAbove_eq h_eq
              rw [← h_sa, Fin.insertNth_apply_succAbove]
              congr 1; exact Fin.ext (by simpa using congrArg Fin.val h_sa)
          dsimp only; rw [hfun] }
    have heq_card : (Finset.univ.filter (bad s)).card =
        ∑ other : Fin K' → (Fin t → ElemVec),
          (Finset.univ.filter fun b : Fin t → ElemVec => bad s (e (b, other))).card := by
      have hbij : (Finset.univ.filter (bad s)).card =
          (Finset.univ.filter fun p : (Fin K' → Fin t → ElemVec) × (Fin t → ElemVec) =>
            bad s (e (p.2, p.1))).card :=
        Finset.card_bij (fun T _ => ((e.symm T).2, (e.symm T).1))
          (fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [e.apply_symm_apply] using (Finset.mem_filter.mp hT).2⟩)
          (fun _ _ _ _ h => e.symm.injective (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
          (fun p hp => ⟨e (p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
            by simp [e.symm_apply_apply]⟩)
      rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun other _ => by rw [Finset.card_filter]
    rw [heq_card, Finset.sum_mul]
    have hfiber : ∀ other : Fin K' → (Fin t → ElemVec),
        (Finset.univ.filter fun b : Fin t → ElemVec => bad s (e (b, other))).card * S.card ^ t ≤
          D ^ t * (S.card ^ n) ^ t := by
      intro other
      let b0 : Fin t → ElemVec := fun _ _ => ⟨x0, hx0⟩
      have hcongr_b : ∀ b : Fin t → ElemVec,
          randTracePolyAtSlot eval_f eval_g f g nodes s.val (toTape (e (b, other))) =
            randTracePolyAtSlot eval_f eval_g f g nodes s.val (toTape (e (b0, other))) := by
        intro b; apply randTracePolyAtSlot_congr; intro j hj
        by_cases hjK : j < K
        · have hj_ne : (⟨j, hjK⟩ : Fin K) ≠ s := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp only [toTape, hjK, ↓reduceDIte]
          by_cases h_eq : (⟨j, hjK⟩ : Fin K).cast hK_eq = s'
          · exact absurd (Fin.ext (by simpa [s'] using congrArg Fin.val h_eq)) hj_ne
          · obtain ⟨i, h_sa⟩ := Fin.exists_succAbove_eq h_eq
            have hslot : (e (b, other)) ⟨j, hjK⟩ = (e (b0, other)) ⟨j, hjK⟩ := by
              have hca : (⟨j, by omega⟩ : Fin (K' + 1)) = s'.succAbove i := Fin.ext (congrArg Fin.val h_sa.symm)
              dsimp [e]; rw [hca, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
            exact funext fun r => funext fun v => congrArg (fun fn => (fn r v).1) hslot
        · simp [toTape, hjK]
      cases hP0 : randTracePolyAtSlot eval_f eval_g f g nodes s.val (toTape (e (b0, other))) with
      | none =>
          have hempty : (Finset.univ.filter fun b : Fin t → ElemVec => bad s (e (b, other))) = ∅ := by
            ext b; simp [bad, hcongr_b b, hP0]
          rw [hempty, Finset.card_empty, Nat.zero_mul]; exact Nat.zero_le _
      | some P =>
          by_cases hP_ok : P ≠ 0 ∧ P.totalDegree ≤ D
          · have hsub_f : (Finset.univ.filter fun b : Fin t → ElemVec => bad s (e (b, other))) ⊆
                Finset.univ.filter fun b : Fin t → ElemVec =>
                  ∀ r : Fin t, MvPolynomial.eval (fun j => (b r j).1) P = 0 := fun b hb => by
              have hbm := (Finset.mem_filter.mp hb).2; simp only [bad, hcongr_b b, hP0] at hbm
              have he_s : (e (b, other)) s = b := by
                dsimp [e]; rw [show s.cast hK_eq = s' from rfl, Fin.insertNth_apply_same]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => by simpa [he_s] using hbm.2.2 r⟩
            let Z : Finset ElemVec :=
              Finset.univ.filter fun v : ElemVec => MvPolynomial.eval (fun j => (v j).1) P = 0
            have hZ_eq : Z.card = (gridZeros P S).card := Finset.card_bij (fun v _ => fun j => (v j).1)
              (fun v hv => Finset.mem_filter.mpr
                ⟨Fintype.mem_piFinset.mpr fun j => (v j).2, (Finset.mem_filter.mp hv).2⟩)
              (fun _ _ _ _ h => funext fun j => Subtype.ext (congr_fun h j))
              (fun x hx => ⟨fun j => ⟨x j, Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 j⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
            have hZ_sz : Z.card * S.card ≤ D * S.card ^ n := by
              rw [hZ_eq]; by_cases hn0 : n = 0
              · have hP_c : P = MvPolynomial.C (P.coeff 0) := isHomogeneous_zero_eq_C_local fun μ _ => by
                  have hμ0 : μ = 0 := Finsupp.ext fun x => absurd x.isLt (by omega); simp [hμ0]
                have hc_nz : P.coeff 0 ≠ 0 := fun h0 => hP_ok.1 (by rw [hP_c, h0, map_zero])
                have hgz : gridZeros P S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
                  have hev := (Finset.mem_filter.mp hx).2; rw [hP_c, MvPolynomial.eval_C] at hev; exact hc_nz hev
                rw [hgz, Finset.card_empty, Nat.zero_mul]; exact Nat.zero_le _
              · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
                calc (gridZeros P S).card * S.card ≤ (D * S.card ^ (n - 1)) * S.card :=
                      Nat.mul_le_mul_right _ (schwartz_zippel_deg_bound hP_ok.1 hP_ok.2 S)
                  _ = D * S.card ^ ((n - 1) + 1) := by rw [pow_succ]; ring
                  _ = D * S.card ^ n := by rw [Nat.sub_add_cancel hn_pos]
            have hpi : (Finset.univ.filter fun b : Fin t → ElemVec =>
                ∀ r : Fin t, MvPolynomial.eval (fun j => (b r j).1) P = 0) = Fintype.piFinset fun _ : Fin t => Z := by
              ext b; simp [Fintype.mem_piFinset, Z]
            have hle := Finset.card_le_card hsub_f
            rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin] at hle
            calc (Finset.univ.filter fun b : Fin t → ElemVec => bad s (e (b, other))).card * S.card ^ t
                ≤ Z.card ^ t * S.card ^ t := Nat.mul_le_mul_right _ hle
              _ = (Z.card * S.card) ^ t := (Nat.mul_pow _ _ _).symm
              _ ≤ (D * S.card ^ n) ^ t := Nat.pow_le_pow_left hZ_sz t
              _ = D ^ t * (S.card ^ n) ^ t := Nat.mul_pow _ _ _
          · have hempty : (Finset.univ.filter fun b : Fin t → ElemVec => bad s (e (b, other))) = ∅ :=
              Finset.eq_empty_of_forall_notMem fun b hb => by
                have hbm := (Finset.mem_filter.mp hb).2; simp only [bad, hcongr_b b, hP0] at hbm
                exact hP_ok ⟨hbm.1, hbm.2.1⟩
            rw [hempty, Finset.card_empty, Nat.zero_mul]; exact Nat.zero_le _
    calc (∑ other : Fin K' → (Fin t → ElemVec),
          (Finset.univ.filter fun b => bad s (e (b, other))).card * S.card ^ t)
        ≤ ∑ _other : Fin K' → (Fin t → ElemVec), (D ^ t * (S.card ^ n) ^ t) :=
          Finset.sum_le_sum fun other _ => hfiber other
      _ = (D ^ t * (S.card ^ n) ^ t) * ((S.card ^ n) ^ t) ^ K' := by simp [hcard_blk, Nat.mul_comm]
  have htot_nat : (Finset.univ.filter fun T : Tape => ∃ s : Fin K, bad s T).card * S.card ^ t ≤
      K * D ^ t * Fintype.card Tape := by
    have hsub : (Finset.univ.filter fun T : Tape => ∃ s : Fin K, bad s T) ⊆
        Finset.univ.biUnion fun s => Finset.univ.filter (bad s) := fun T hT => by
      obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hT).2
      exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hs⟩⟩
    have hu := Nat.mul_le_mul_right (S.card ^ t) ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    rw [Finset.sum_mul] at hu
    calc _ ≤ ∑ _s : Fin K, (D ^ t * (S.card ^ n) ^ t) * ((S.card ^ n) ^ t) ^ K' :=
          hu.trans (Finset.sum_le_sum fun s _ => hper_s s)
      _ = K * D ^ t * (((S.card ^ n) ^ t) ^ (K' + 1)) := by
          rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, pow_succ]; ring
      _ = K * D ^ t * Fintype.card Tape := by rw [← hK_eq, hcard_tape]
  have herr_nat := (Nat.mul_le_mul_right (S.card ^ t) (Finset.card_le_card hbad_sub)).trans htot_nat
  have hpow_pos : (0 : ℚ) < (S.card : ℚ) ^ t := pow_pos (Nat.cast_pos.mpr hS_pos) t
  have hq_pos : (0 : ℚ) < q := Nat.cast_pos.mpr hq; have hK_q : (0 : ℚ) < K := Nat.cast_pos.mpr hK_pos
  have herr_q : (errSet.card : ℚ) ≤ ((1 : ℚ) / q) * (Fintype.card Tape : ℚ) := by
    have h1 : (errSet.card : ℚ) * (S.card : ℚ) ^ t ≤ (K : ℚ) * (D : ℚ) ^ t * (Fintype.card Tape : ℚ) := by
      exact_mod_cast herr_nat
    calc (errSet.card : ℚ) ≤ ((K : ℚ) * (D : ℚ) ^ t * (Fintype.card Tape : ℚ)) / (S.card : ℚ) ^ t :=
          (le_div_iff₀ hpow_pos).mpr h1
      _ = (K : ℚ) * ((D : ℚ) / (S.card : ℚ)) ^ t * (Fintype.card Tape : ℚ) := by rw [div_pow]; ring
      _ ≤ (K : ℚ) * ((1 : ℚ) / (K * q)) * (Fintype.card Tape : ℚ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_bound hK_q.le) (Nat.cast_nonneg _)
      _ = ((1 : ℚ) / q) * (Fintype.card Tape : ℚ) := by field_simp [ne_of_gt hK_q, ne_of_gt hq_pos]
  refine ⟨?_, herr_q⟩
  rw [Nat.le_div_iff_mul_le hq]
  exact_mod_cast (by
    have h := mul_le_mul_of_nonneg_right herr_q hq_pos.le
    have hcancel : ((1 : ℚ) / q) * (Fintype.card Tape : ℚ) * q = (Fintype.card Tape : ℚ) := by
      field_simp [ne_of_gt hq_pos]
    rw [hcancel] at h; push_cast; exact h : ((errSet.card * q : Nat) : ℚ) ≤ (Fintype.card Tape : ℚ))

end

end RepairedAlgorithm1

end PNP.DOS14ShiftEquivReductionCore
