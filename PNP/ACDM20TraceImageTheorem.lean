/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import PNP.ACDM20InvertibleImageTheorem
import PNP.RazShpilkaDeterministicNCPIT
import PNP.QuasipolyBlackBoxNonCommRITCore

/-!
# Trace-Image Polynomial Identity Testing (`ACDM20` §4.2, Theorem 5)

This module formalizes Section 4.2 (**Trace-Image PIT**, `Lemmas 16, 17, 19`, `Corollary 18`, and
`Theorem 5`) of V. Arvind, Abhranil Chatterjee, Rajit Datta, and Partha Mukhopadhyay, *"A Special
Case of Rational Identity Testing and the Brešar–Klep Theorem"* (*MFCS 2020*, LIPIcs Vol. 170,
pp. 10:1–10:14, `https://doi.org/10.4230/LIPIcs.MFCS.2020.10`), enforcing every Cold-P2 fix and the
strict `Thms 1, 2, 5 ONLY` scope (`Cor 20` and `Rem 15` explicitly omitted, with counterexamples):

1. **Trace-Zero Extraction & Homogeneity (`Lemma 16`, `acdm20_lemma16_trace_zero_homog`):**
   - For any `p : NCPoly F n` of degree `≤ d` and evaluation set `EvalPts` with `d < EvalPts.card`
     (correcting the printed `|F| > d` omission), trace-vanishing along `t • M` for all `t ∈ EvalPts`
     implies trace-vanishing on EVERY homogeneous slice `homogComp i p` for `i ∈ Finset.range (d + 1)`
     (including `i = 0`, correcting the printed `i = 1` lower limit).
   - Formally witnesses the `GF(2)` necessity of `|F| > d` via `f = x₀ + x₀²` (`d = 2 = |ZMod 2|`,
     `gf2_lemma16_counterexample`).
2. **Cyclic Symmetrization, Orbit-Trace Theorem, & Characteristic Guard (`Lemma 17`, `Corollary 18`):**
   - Defines `cyclicSymm d hd p := ∑ k : Fin d, cyclicShiftNCPoly d hd k p`.
   - Establishes `acdm20_lemma17_orbit_trace_sum`: `(d : F) * Trace(p(M)) = Trace((cyclicSymm p)(M))`
     and `Trace(p(cycleDiagMat (wordPathInd F u₀))) = (cyclicSymm p).coeff (freeMonoidOfFn u₀)`.
   - Proves `acdm20_cor18_trace_zero_iff_cyclicSymm_zero` explicitly under `1 ≤ d` and
     `(ringChar F = 0 ∨ d < ringChar F)`.
   - Formally witnesses the `GF(2)` trace refutation `g = x₀ x₁ x₀ x₁` (`d = 4`,
     `cyclicSymm g = 0` yet `Trace(g(E₀₀, E₀₀)) = 1 ≠ 0`, `gf2_cor18_trace_counterexample`).
3. **White-Box & Black-Box Trace-Image PIT (`Lemma 19` inlined & `Theorem 5`):**
   - White-box `thm5WhiteBoxTest` (`acdm20_thm5_whitebox`, `acdm20_thm5_whitebox_opCount_le`): tests
     `A.evalAlg 0 = 0` (`i = 0`) and `razShpilkaZeroTest (cyclicSymmABP (A.homogSliceABP m))`
     (`1 ≤ m ≤ d`) in explicit polynomial field operations.
   - Black-box `thm5BlackBoxTestPoints` (`acdm20_thm5_blackbox`, `acdm20_thm5_blackbox_finite_field`):
     tests `0` on `max d 1 × max d 1` and `(t • padCycleDiagMat (max d 1) a)` over `EvalPts ×ˢ H_m`
     (`d < EvalPts.card` and `ggMaxDeg (m * n) (2 * (m * ((L + 1) * W)^2)) 1 < BasePts.card`).
4. **Out-of-Scope `Corollary 20` Witnesses (`d = 0` and `d = k = 1`):**
   - Formally witnesses `f = 1` (`d = 0`) and `f = x₀` (`d = k = 1`) as nonzero polynomials whose
     commutator `z * f(M) - f(M) * z` vanishes identically (`cor20_deg_zero_counterexample`,
     `cor20_deg_one_one_by_one_counterexample`).
-/

set_option autoImplicit false

namespace PNP.ACDM20TraceImageTheorem

open scoped BigOperators Matrix Polynomial
open PNP.AFSSV16InterleavingAndReadKPIT
open PNP.NonCommutativeFormulaAndABP
open PNP.ROABPAndEvalDimension
open PNP.RazShpilkaDeterministicNCPIT
open PNP.ACDM20InverseLinearABPRITCore
open PNP.ACDM20InvertibleImageTheorem
open PNP.QuasipolyBlackBoxNonCommRITCore

private lemma mulAddFinLt {p k n : Nat} (hp : p < k) (i : Fin n) : p * n + i.val < k * n :=
  calc p * n + i.val < p * n + n := Nat.add_lt_add_left i.isLt _
    _ = (p + 1) * n := (Nat.succ_mul p n).symm
    _ ≤ k * n := Nat.mul_le_mul_right n hp

section TraceExtractionLemma16

private lemma evalNCPolyAlg_zero_eq_coeff_one {F : Type*} [CommRing F] {n : Nat}
    (p : NCPoly F n) :
    evalNCPolyAlg (fun _ : Fin n => (0 : F)) p = p.coeff 1 := by
  rw [evalNCPolyAlg_eq_sum_support]
  have hterm : ∀ w ∈ p.coeff.support,
      algebraMap F F (p.coeff w) * FreeMonoid.lift (fun _ : Fin n => (0 : F)) w =
        if w = 1 then p.coeff 1 else 0 := fun w _ => by
    by_cases hw : w = 1
    · subst hw; simp
    · have hl : w.toList ≠ [] := fun h =>
        hw (FreeMonoid.toList.injective (by simpa using h))
      obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hl
      have hof : w = FreeMonoid.of x * FreeMonoid.ofList xs := by
        rw [← FreeMonoid.ofList_toList w, hxs]; rfl
      have hlft : FreeMonoid.lift (fun _ : Fin n => (0 : F)) w = 0 := by
        rw [hof, map_mul, FreeMonoid.lift_eval_of, zero_mul]
      rw [hlft, mul_zero]
      simp [hw]
  rw [Finset.sum_congr rfl hterm]
  by_cases h1 : (1 : NCMonomial n) ∈ p.coeff.support
  · simp [h1]
  · have hc0 : p.coeff 1 = 0 := Finsupp.notMem_support_iff.mp h1
    simp [hc0]

private lemma homogComp_zero_eq_ncC {F : Type*} [CommRing F] {n : Nat} (p : NCPoly F n) :
    homogComp 0 p = ncC (p.coeff 1) := by
  apply MonoidAlgebra.coeffEquiv.injective; ext w
  change (homogComp 0 p).coeff w = (ncC (p.coeff 1)).coeff w
  rw [coeff_homogComp, ncC_eq_single, coeff_single_apply]
  by_cases h0 : w.length = 0
  · have hw1 : w = 1 := FreeMonoid.toList.injective (List.eq_nil_of_length_eq_zero h0)
    subst hw1; simp
  · have hne : (1 : NCMonomial n) ≠ w := fun h => h0 (by rw [← h]; simp)
    simp [h0, hne]

private lemma trace_evalNCPolyAlg_eq_sum {F : Type*} [CommRing F] {n k : Nat}
    (M : Fin n → Matrix (Fin k) (Fin k) F) (p : NCPoly F n) :
    (evalNCPolyAlg M p).trace =
      ∑ w ∈ p.coeff.support, p.coeff w * (FreeMonoid.lift M w).trace := by
  rw [evalNCPolyAlg_eq_sum_support, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul, Matrix.trace_smul, smul_eq_mul]

private lemma trace_map_C {F : Type*} [CommRing F] {k : Nat}
    (A : Matrix (Fin k) (Fin k) F) :
    (A.map (Polynomial.C : F →+* Polynomial F)).trace = Polynomial.C A.trace := by
  simp [Matrix.trace, Matrix.map_apply]

private lemma lift_scaleX_eq_mat {F : Type*} [CommRing F] {n k : Nat}
    (M : Fin n → Matrix (Fin k) (Fin k) F) (w : NCMonomial n) :
    FreeMonoid.lift (fun i : Fin n =>
        (Polynomial.X : Polynomial F) • (M i).map Polynomial.C) w =
      ((Polynomial.X : Polynomial F) ^ w.length) • (FreeMonoid.lift M w).map Polynomial.C := by
  have hlist : ∀ l : List (Fin n),
      FreeMonoid.lift (fun i : Fin n =>
          (Polynomial.X : Polynomial F) • (M i).map Polynomial.C) (FreeMonoid.ofList l) =
        ((Polynomial.X : Polynomial F) ^ (FreeMonoid.ofList l).length) •
          (FreeMonoid.lift M (FreeMonoid.ofList l)).map Polynomial.C := by
    intro l; induction l with
    | nil =>
      have hnil : FreeMonoid.ofList ([] : List (Fin n)) = 1 := rfl
      simp [hnil]
    | cons x xs ih =>
      have heq : FreeMonoid.ofList (x :: xs) = FreeMonoid.of x * FreeMonoid.ofList xs := rfl
      have hlen : (FreeMonoid.of x * FreeMonoid.ofList xs).length =
          (FreeMonoid.ofList xs).length + 1 := by simp [Nat.add_comm]
      rw [heq, map_mul, map_mul, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of, ih, hlen,
        pow_succ', Matrix.map_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        mul_comm (Polynomial.X : Polynomial F)]
  have hw := hlist w.toList
  rwa [FreeMonoid.ofList_toList] at hw

private lemma lift_scale_scalar_eq {F : Type*} [CommRing F] {n k : Nat}
    (M : Fin n → Matrix (Fin k) (Fin k) F) (t : F) (w : NCMonomial n) :
    FreeMonoid.lift (fun i : Fin n => t • M i) w = (t ^ w.length) • FreeMonoid.lift M w := by
  have hlist : ∀ l : List (Fin n),
      FreeMonoid.lift (fun i : Fin n => t • M i) (FreeMonoid.ofList l) =
        (t ^ (FreeMonoid.ofList l).length) • FreeMonoid.lift M (FreeMonoid.ofList l) := by
    intro l; induction l with
    | nil =>
      have hnil : FreeMonoid.ofList ([] : List (Fin n)) = 1 := rfl
      simp [hnil]
    | cons x xs ih =>
      have heq : FreeMonoid.ofList (x :: xs) = FreeMonoid.of x * FreeMonoid.ofList xs := rfl
      have hlen : (FreeMonoid.of x * FreeMonoid.ofList xs).length =
          (FreeMonoid.ofList xs).length + 1 := by simp [Nat.add_comm]
      rw [heq, map_mul, map_mul, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of, ih, hlen,
        pow_succ', Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm t]
  have hw := hlist w.toList
  rwa [FreeMonoid.ofList_toList] at hw

private lemma poly_natDegree_finset_sum_le {F ι : Type*} [CommRing F]
    (s : Finset ι) (f : ι → Polynomial F) (D : Nat) (hf : ∀ i ∈ s, (f i).natDegree ≤ D) :
    (∑ i ∈ s, f i).natDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma trace_scaleX_poly_props {F : Type*} [Field F] {n k d : Nat}
    (p : NCPoly F n) (hp : ∀ w : NCMonomial n, d < w.length → p.coeff w = 0)
    (M : Fin n → Matrix (Fin k) (Fin k) F) :
    let Q := (evalNCPolyAlg (A := Matrix (Fin k) (Fin k) (Polynomial F))
      (fun i => (Polynomial.X : Polynomial F) • (M i).map Polynomial.C) p).trace
    Q.natDegree ≤ d ∧
      (∀ i : Nat, Q.coeff i = (evalNCPolyAlg M (homogComp i p)).trace) ∧
      (∀ t : F, Q.eval t = (evalNCPolyAlg (fun i => t • M i) p).trace) := by
  intro Q
  let M_X : Fin n → Matrix (Fin k) (Fin k) (Polynomial F) :=
    fun i => (Polynomial.X : Polynomial F) • (M i).map Polynomial.C
  have hQ_sum : Q = ∑ w ∈ p.coeff.support,
      Polynomial.C (p.coeff w * (FreeMonoid.lift M w).trace) * Polynomial.X ^ w.length := by
    dsimp only [Q]
    rw [evalNCPolyAlg_eq_sum_support M_X p, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul, Matrix.trace_smul,
      show FreeMonoid.lift M_X w =
          ((Polynomial.X : Polynomial F) ^ w.length) • (FreeMonoid.lift M w).map Polynomial.C
        from lift_scaleX_eq_mat M w,
      Matrix.trace_smul, trace_map_C, Polynomial.smul_eq_C_mul, smul_eq_mul, Polynomial.C_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ_sum]
    refine poly_natDegree_finset_sum_le _ _ d fun w hw => ?_
    have hwle : w.length ≤ d := not_lt.mp fun hgt => Finsupp.mem_support_iff.mp hw (hp w hgt)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _)
      (le_trans (Polynomial.natDegree_X_pow_le _) hwle)
  · intro i
    rw [hQ_sum, Polynomial.finsetSum_coeff, trace_evalNCPolyAlg_eq_sum]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    have hsub : (homogComp i p).coeff.support ⊆ p.coeff.support := fun w hw => by
      by_contra hnot
      have h0 : (homogComp i p).coeff w = 0 := by
        rw [coeff_homogComp]; split_ifs with hlen
        · exact Finsupp.notMem_support_iff.mp hnot
        · rfl
      exact Finsupp.mem_support_iff.mp hw h0
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [coeff_homogComp]
      by_cases hlen : w.length = i
      · simp [hlen]
      · have hne : i ≠ w.length := fun h => hlen h.symm
        simp [hlen, hne]
    · intro w _ hnot
      have h0 : (homogComp i p).coeff w = 0 := Finsupp.notMem_support_iff.mp hnot
      rw [coeff_homogComp] at h0
      by_cases hlen : i = w.length
      · have hlen' : w.length = i := hlen.symm
        simp only [hlen', ↓reduceIte] at h0
        simp [hlen, h0]
      · simp [hlen]
  · intro t
    rw [hQ_sum, Polynomial.eval_finsetSum, trace_evalNCPolyAlg_eq_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      lift_scale_scalar_eq, Matrix.trace_smul, smul_eq_mul]
    ring

/-- **Trace-Zero Extraction & Homogeneity (`Lemma 16`, Cold-P2 Fix 2):**
For any `p : NCPoly F n` of word length `≤ d`, evaluation set `EvalPts : Finset F` satisfying
`d < EvalPts.card` (enforcing `|F| > d`), and matrix tuple `M : Fin n → Matrix (Fin k) (Fin k) F`,
if `Trace(p(t • M)) = 0` for every `t ∈ EvalPts`, then `Trace((homogComp i p)(M)) = 0` for
every homogeneous degree `i ∈ Finset.range (d + 1)` (including `i = 0`). -/
theorem acdm20_lemma16_trace_zero_homog {F : Type*} [Field F] [DecidableEq F] {n k d : Nat}
    (p : NCPoly F n) (hp : ∀ w : NCMonomial n, d < w.length → p.coeff w = 0)
    (EvalPts : Finset F) (hPts : d < EvalPts.card)
    (M : Fin n → Matrix (Fin k) (Fin k) F)
    (htrace : ∀ t ∈ EvalPts, (evalNCPolyAlg (fun i => t • M i) p).trace = 0) :
    ∀ i ∈ Finset.range (d + 1), (evalNCPolyAlg M (homogComp i p)).trace = 0 := by
  obtain ⟨hdeg, hcoeff, heval⟩ := trace_scaleX_poly_props p hp M
  let Q := (evalNCPolyAlg (A := Matrix (Fin k) (Fin k) (Polynomial F))
    (fun i => (Polynomial.X : Polynomial F) • (M i).map Polynomial.C) p).trace
  have hQ0 : Q = 0 := by
    by_contra hnz
    have hsub : EvalPts.val ⊆ Q.roots := fun t ht =>
      (Polynomial.mem_roots hnz).mpr (by
        change Q.eval t = 0
        rw [heval t]; exact htrace t ht)
    exact absurd (Polynomial.card_le_degree_of_subset_roots hsub) (not_le_of_gt (lt_of_le_of_lt hdeg hPts))
  intro i _
  rw [← hcoeff i]
  change Q.coeff i = 0
  rw [hQ0, Polynomial.coeff_zero]

/-- **Finite-Field Specialization of `Lemma 16` (`acdm20_lemma16_finite_field`):**
Specializes `EvalPts := Finset.univ` over `[Fintype F]` under `d < Fintype.card F`. -/
theorem acdm20_lemma16_finite_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k d : Nat} (p : NCPoly F n) (hp : ∀ w : NCMonomial n, d < w.length → p.coeff w = 0)
    (hPts : d < Fintype.card F) (M : Fin n → Matrix (Fin k) (Fin k) F)
    (htrace : ∀ t : F, (evalNCPolyAlg (fun i => t • M i) p).trace = 0) :
    ∀ i ∈ Finset.range (d + 1), (evalNCPolyAlg M (homogComp i p)).trace = 0 :=
  acdm20_lemma16_trace_zero_homog p hp Finset.univ (by simpa using hPts) M fun t _ => htrace t

private lemma zmod2_sq_eq (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma zmod2_mul_self_trace {k : Nat} (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    (A * A).trace = A.trace := by
  have h1 : (A * A).trace = ∑ p : Fin k × Fin k, A p.1 p.2 * A p.2 p.1 := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
  have hdiff : (A * A).trace + A.trace = 0 := by
    rw [h1]
    simp only [Matrix.trace, Matrix.diag]
    have hdiag : (∑ p : Fin k × Fin k, A p.1 p.2 * A p.2 p.1) =
        (∑ i : Fin k, A i i * A i i) +
          ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
            A p.1 p.2 * A p.2 p.1 := by
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Fin k × Fin k => p.1 = p.2) (fun p => A p.1 p.2 * A p.2 p.1)
      rw [← hsplit]
      congr 1
      have heq : (Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2)) =
          Finset.univ.image (fun i : Fin k => (i, i)) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨p.1, Prod.ext rfl h⟩, fun ⟨i, hi⟩ => by rw [← hi]⟩
      rw [heq, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
    have hoff : (∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
        A p.1 p.2 * A p.2 p.1) = 0 := by
      let S := Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2)
      let S₁ := Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)
      let S₂ := Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1)
      have hpart : S = S₁ ∪ S₂ := by
        ext p
        simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ne_iff_lt_or_gt
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p h1 h2 => by
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact absurd h1 (not_lt_of_gt h2)
      have hswap : (∑ p ∈ S₂, A p.1 p.2 * A p.2 p.1) = ∑ p ∈ S₁, A p.2 p.1 * A p.1 p.2 := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp; simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
        · intro p₁ _ p₂ _ heq; exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
        · intro q hq
          refine ⟨(q.2, q.1), ?_, Prod.ext rfl rfl⟩
          simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
        · intro _ _; rfl
      show ∑ p ∈ S, A p.1 p.2 * A p.2 p.1 = 0
      rw [hpart, Finset.sum_union hdisj, hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [mul_comm (A p.2 p.1) (A p.1 p.2), zmod2_add_self]
    rw [hdiag, hoff, add_zero]
    have hdiag2 : (∑ i : Fin k, A i i * A i i) = ∑ i : Fin k, A i i :=
      Finset.sum_congr rfl fun i _ => zmod2_sq_eq (A i i)
    rw [hdiag2, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => zmod2_add_self (A i i)
  calc (A * A).trace = (A * A).trace + (A.trace + A.trace) := by rw [zmod2_add_self, add_zero]
    _ = ((A * A).trace + A.trace) + A.trace := by rw [add_assoc]
    _ = A.trace := by rw [hdiff, zero_add]

/-- **Cold-P2 `Lemma 16` `|F| > d` Tightness Witness (`gf2_lemma16_counterexample`):**
Over `GF(2)` (`|F| = 2`), `f = x₀ + x₀²` has degree `d = 2 = |F|` and satisfies
`Trace(f(t • M)) = 0` for EVERY `k`, `M : Fin 1 → Matrix (Fin k) (Fin k) (ZMod 2)`, and `t : ZMod 2`,
yet `homogComp 1 f = x₀` has `Trace(homogComp 1 f (![!![1]])) = 1 ≠ 0`. -/
theorem gf2_lemma16_counterexample :
    let f : NCPoly (ZMod 2) 1 := ncX 0 + ncX 0 * ncX 0
    Fintype.card (ZMod 2) = 2 ∧
    (∀ w : NCMonomial 1, 2 < w.length → f.coeff w = 0) ∧
    (∀ (k : Nat) (M : Fin 1 → Matrix (Fin k) (Fin k) (ZMod 2)) (t : ZMod 2),
      (evalNCPolyAlg (fun i => t • M i) f).trace = 0) ∧
    (evalNCPolyAlg (fun _ : Fin 1 => !![(1 : ZMod 2)]) (homogComp 1 f)).trace = 1 := by
  intro f
  refine ⟨ZMod.card 2, ?_, ?_, ?_⟩
  · intro w hw
    dsimp only [f, ncX]
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.single_mul_single,
      coeff_single_apply, coeff_single_apply]
    have h1 : FreeMonoid.of (0 : Fin 1) ≠ w := fun h => by rw [← h] at hw; simp at hw
    have h2 : FreeMonoid.of (0 : Fin 1) * FreeMonoid.of (0 : Fin 1) ≠ w := fun h => by
      rw [← h] at hw; simp at hw
    simp [h1, h2]
  · intro k M t
    dsimp only [f]
    fin_cases t <;> simp [zmod2_mul_self_trace, zmod2_add_self]
  · have hf1 : homogComp 1 f = ncX 0 := by
      apply MonoidAlgebra.coeffEquiv.injective; ext w
      change (homogComp 1 f).coeff w = (ncX (0 : Fin 1)).coeff w
      rw [coeff_homogComp]
      dsimp only [f, ncX]
      rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.single_mul_single,
        coeff_single_apply, coeff_single_apply]
      by_cases hlen : w.length = 1
      · have hne : FreeMonoid.of (0 : Fin 1) * FreeMonoid.of (0 : Fin 1) ≠ w := fun h => by
          rw [← h] at hlen; simp at hlen
        simp [hlen, hne]
      · have hne : FreeMonoid.of (0 : Fin 1) ≠ w := fun h => by
          rw [← h] at hlen; simp at hlen
        simp [hlen, hne]
    rw [hf1, evalNCPolyAlg_ncX, Matrix.trace_fin_one_of]

end TraceExtractionLemma16

section CyclicSymmetrizationLemma17Cor18

private lemma freeMonoidOfFn_split {n a b c : Nat} (h : a + b = c) (f : Fin c → Fin n) :
    freeMonoidOfFn f =
      freeMonoidOfFn (fun j : Fin a => f ⟨j.val, by omega⟩) *
        freeMonoidOfFn (fun j : Fin b => f ⟨a + j.val, by omega⟩) := by
  apply FreeMonoid.toList.injective
  rw [FreeMonoid.toList_mul]
  change List.ofFn f =
    List.ofFn (fun j : Fin a => f ⟨j.val, by omega⟩) ++
      List.ofFn (fun j : Fin b => f ⟨a + j.val, by omega⟩)
  refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
  simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
  split_ifs with hlt
  · simp
  · exact congrArg f (Fin.ext (by dsimp; omega))

private lemma trace_lift_cyclicShiftWord {F : Type*} [CommRing F] {n d m : Nat}
    (hd : 0 < d) (M : Fin n → Matrix (Fin m) (Fin m) F)
    (k : Fin d) (w : Fin d → Fin n) :
    (FreeMonoid.lift M (freeMonoidOfFn (cyclicShiftWord hd k w))).trace =
      (FreeMonoid.lift M (freeMonoidOfFn w)).trace := by
  by_cases hk0 : k.val = 0
  · have hEq : cyclicShiftWord hd k w = w := funext fun j => by
      dsimp only [cyclicShiftWord]; simp [hk0, Nat.mod_eq_of_lt j.isLt]
    rw [hEq]
  · let m₁ := d - k.val
    have hm_r : m₁ + k.val = d := Nat.sub_add_cancel k.isLt.le
    have hm_l : k.val + m₁ = d := Nat.add_comm m₁ k.val ▸ hm_r
    let u₁ : Fin k.val → Fin n := fun j => w ⟨m₁ + j.val, by omega⟩
    let u₂ : Fin m₁ → Fin n := fun j => w ⟨j.val, by omega⟩
    have hw : freeMonoidOfFn w = freeMonoidOfFn u₂ * freeMonoidOfFn u₁ :=
      freeMonoidOfFn_split hm_r w
    have hsh : freeMonoidOfFn (cyclicShiftWord hd k w) = freeMonoidOfFn u₁ * freeMonoidOfFn u₂ := by
      rw [freeMonoidOfFn_split hm_l (cyclicShiftWord hd k w)]
      congr 1
      · refine congrArg freeMonoidOfFn (funext fun j => ?_)
        dsimp only [cyclicShiftWord, u₁]
        exact congrArg w (Fin.ext (by
          have hlt : j.val + (d - k.val) < d := by omega
          dsimp; rw [Nat.mod_eq_of_lt hlt, Nat.add_comm j.val m₁]))
      · refine congrArg freeMonoidOfFn (funext fun j => ?_)
        dsimp only [cyclicShiftWord, u₂]
        exact congrArg w (Fin.ext (by
          have hsum : k.val + j.val + (d - k.val) = j.val + d := by omega
          dsimp; rw [hsum, Nat.add_mod_right]
          dsimp only [m₁] at *; exact Nat.mod_eq_of_lt (by omega)))
    rw [hw, hsh, map_mul, map_mul, Matrix.trace_mul_comm]

/-- **Cyclic Symmetrization (`cyclicSymm`):**
Given degree `d` (`0 < d`), sums all `d` cyclic shifts of `p : NCPoly F n`:
`cyclicSymm d hd p := ∑ k : Fin d, cyclicShiftNCPoly d hd k p`. -/
noncomputable def cyclicSymm {F : Type*} [CommRing F] {n : Nat}
    (d : Nat) (hd : 0 < d) (p : NCPoly F n) : NCPoly F n :=
  ∑ k : Fin d, cyclicShiftNCPoly d hd k p

/-- Coefficient of `cyclicSymm d hd p` on `freeMonoidOfFn w` is the sum of shifted coefficients. -/
lemma coeff_cyclicSymm {F : Type*} [CommRing F] {n d : Nat} (hd : 0 < d)
    (p : NCPoly F n) (w : Fin d → Fin n) :
    (cyclicSymm d hd p).coeff (freeMonoidOfFn w) =
      ∑ k : Fin d, p.coeff (freeMonoidOfFn (cyclicShiftWord hd k w)) := by
  rw [cyclicSymm, coeff_finset_sum]
  exact Finset.sum_congr rfl fun k _ => coeff_cyclicShiftNCPoly d hd k p w

/-- Any monomial of length `≠ d` has coefficient `0` in `cyclicSymm d hd p`. -/
lemma coeff_cyclicSymm_eq_zero_of_length_ne {F : Type*} [CommRing F] {n d : Nat} (hd : 0 < d)
    (p : NCPoly F n) (w : NCMonomial n) (hw : w.length ≠ d) :
    (cyclicSymm d hd p).coeff w = 0 := by
  rw [cyclicSymm, coeff_finset_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [cyclicShiftNCPoly, coeff_finset_sum]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [coeff_single_apply]
  split_ifs with heq
  · exact absurd (by rw [← heq, length_freeMonoidOfFn]) hw
  · rfl

private lemma trace_evalNCPolyAlg_cyclicShiftNCPoly {F : Type*} [CommRing F] {n d k : Nat}
    (hd : 0 < d) (p : NCPoly F n) (hp : ∀ w : NCMonomial n, w.length ≠ d → p.coeff w = 0)
    (M : Fin n → Matrix (Fin k) (Fin k) F) (j : Fin d) :
    (evalNCPolyAlg M (cyclicShiftNCPoly d hd j p)).trace = (evalNCPolyAlg M p).trace := by
  have hsum_sh : (evalNCPolyAlg M (cyclicShiftNCPoly d hd j p)).trace =
      ∑ w : Fin d → Fin n, (cyclicShiftNCPoly d hd j p).coeff (freeMonoidOfFn w) *
        (FreeMonoid.lift M (freeMonoidOfFn w)).trace := by
    rw [trace_evalNCPolyAlg_eq_sum]
    have hsub : (cyclicShiftNCPoly d hd j p).coeff.support ⊆
        Finset.univ.image (freeMonoidOfFn (n := n) (d := d)) := fun w hw => by
      have hlen : w.length = d := by
        by_contra hne
        have h0 : (cyclicShiftNCPoly d hd j p).coeff w = 0 := by
          rw [cyclicShiftNCPoly, coeff_finset_sum]
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [coeff_single_apply]
          split_ifs with heq
          · exact absurd (by rw [← heq, length_freeMonoidOfFn]) hne
          · rfl
        exact Finsupp.mem_support_iff.mp hw h0
      obtain ⟨u, hu⟩ := exists_freeMonoidOfFn_of_length hlen
      exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩
    rw [Finset.sum_subset hsub]
    · exact Finset.sum_image fun _ _ _ _ h => freeMonoidOfFn_injective h
    · intro w _ hnot
      have hw0 : (cyclicShiftNCPoly d hd j p).coeff w = 0 := Finsupp.notMem_support_iff.mp hnot
      simp [hw0]
  have hsum_p : (evalNCPolyAlg M p).trace =
      ∑ w : Fin d → Fin n, p.coeff (freeMonoidOfFn w) *
        (FreeMonoid.lift M (freeMonoidOfFn w)).trace := by
    rw [trace_evalNCPolyAlg_eq_sum]
    have hsub : p.coeff.support ⊆
        Finset.univ.image (freeMonoidOfFn (n := n) (d := d)) := fun w hw => by
      have hlen : w.length = d := by
        by_contra hne; exact Finsupp.mem_support_iff.mp hw (hp w hne)
      obtain ⟨u, hu⟩ := exists_freeMonoidOfFn_of_length hlen
      exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩
    rw [Finset.sum_subset hsub]
    · exact Finset.sum_image fun _ _ _ _ h => freeMonoidOfFn_injective h
    · intro w _ hnot
      have hw0 : p.coeff w = 0 := Finsupp.notMem_support_iff.mp hnot
      simp [hw0]
  rw [hsum_sh, hsum_p]
  refine Fintype.sum_bijective (cyclicShiftWord hd j) (cyclicShiftWord_bijective (n := n) hd j)
    _ _ fun w => ?_
  rw [coeff_cyclicShiftNCPoly, trace_lift_cyclicShiftWord hd M j w]

private lemma freeMonoid_lift_cycleDiagMat_prefix {R : Type*} [CommRing R] {n d : Nat}
    (hd : 0 < d) (a : Fin (d * n) → R) (u : Fin d → Fin n) :
    ∀ (t : Nat) (ht : t ≤ d) (r s : Fin d),
      (FreeMonoid.lift (cycleDiagMat a)
        (freeMonoidOfFn fun j : Fin t => u ⟨j.val, Nat.lt_of_lt_of_le j.isLt ht⟩)) r s =
        if s.val = (r.val + t) % d then
          ∏ j : Fin t, a ⟨((r.val + j.val) % d) * n +
              (u ⟨j.val, Nat.lt_of_lt_of_le j.isLt ht⟩).val,
            mulAddFinLt (Nat.mod_lt _ hd) (u ⟨j.val, Nat.lt_of_lt_of_le j.isLt ht⟩)⟩
        else 0 := by
  intro t; induction t with
  | zero =>
    intro ht r s
    have hw1 : (freeMonoidOfFn fun j : Fin 0 =>
        u ⟨j.val, Nat.lt_of_lt_of_le j.isLt ht⟩) = 1 := by
      simp [freeMonoidOfFn, List.ofFn_zero]
    rw [hw1, map_one, Matrix.one_apply, Nat.add_zero, Nat.mod_eq_of_lt r.isLt]
    by_cases hrs : r = s
    · subst hrs; simp
    · have hne : s.val ≠ r.val := fun h => hrs (Fin.ext h.symm)
      simp [hrs, hne]
  | succ t ih =>
    intro ht r s
    let uPref : Fin t → Fin n :=
      fun j => u ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le ht)⟩
    let iLast : Fin n := u ⟨t, ht⟩
    have hsnoc : (fun j : Fin (t + 1) => u ⟨j.val, Nat.lt_of_lt_of_le j.isLt ht⟩) =
        Fin.snoc uPref iLast := by
      funext j; refine Fin.lastCases ?_ ?_ j <;> simp [uPref, iLast]
    rw [hsnoc, freeMonoidOfFn_snoc, map_mul, FreeMonoid.lift_eval_of, Matrix.mul_apply]
    let q₀ : Fin d := ⟨(r.val + t) % d, Nat.mod_lt _ hd⟩
    rw [Finset.sum_eq_single q₀]
    · rw [ih (Nat.le_of_succ_le ht) r q₀]
      simp only [q₀, ↓reduceIte]
      dsimp only [cycleDiagMat, Matrix.of_apply]
      have hmod : ((r.val + t) % d + 1) % d = (r.val + (t + 1)) % d := by
        rw [Nat.mod_add_mod, ← Nat.add_assoc]
      rw [hmod]
      by_cases hs : s.val = (r.val + (t + 1)) % d
      · simp only [hs, ↓reduceIte, Fin.prod_univ_castSucc]
        congr 1
      · simp [hs]
    · intro q _ hne
      have hq_ne : q.val ≠ (r.val + t) % d := fun h => hne (Fin.ext h)
      rw [ih (Nat.le_of_succ_le ht) r q]
      simp only [hq_ne, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ q₀) h

private lemma trace_evalNCPolyAlg_cycleDiagMat_eq {F R : Type*} [CommRing F] [CommRing R]
    [Algebra F R] {n d : Nat} (hd : 0 < d)
    (p : NCPoly F n) (hp : ∀ w : NCMonomial n, w.length ≠ d → p.coeff w = 0)
    (a : Fin (d * n) → R) :
    (evalNCPolyAlg (cycleDiagMat a) p).trace =
      ∑ r : Fin d, ∑ u : Fin d → Fin n,
        algebraMap F R (p.coeff (freeMonoidOfFn u)) *
          ∏ j : Fin d, a ⟨((r.val + j.val) % d) * n + (u j).val,
            mulAddFinLt (Nat.mod_lt _ hd) (u j)⟩ := by
  rw [evalNCPolyAlg_eq_sum_support, Matrix.trace_sum]
  have hsup : p.coeff.support ⊆ Finset.univ.image (freeMonoidOfFn (n := n) (d := d)) := fun w hw => by
    have hlen : w.length = d := by
      by_contra hne
      exact Finsupp.mem_support_iff.mp hw (hp w hne)
    obtain ⟨u, hu⟩ := exists_freeMonoidOfFn_of_length hlen
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩
  rw [Finset.sum_subset hsup]
  · rw [Finset.sum_image (fun _ _ _ _ h => freeMonoidOfFn_injective h)]
    have hterm : ∀ u : Fin d → Fin n,
        (algebraMap F (Matrix (Fin d) (Fin d) R) (p.coeff (freeMonoidOfFn u)) *
          FreeMonoid.lift (cycleDiagMat a) (freeMonoidOfFn u)).trace =
          ∑ r : Fin d, algebraMap F R (p.coeff (freeMonoidOfFn u)) *
            ∏ j : Fin d, a ⟨((r.val + j.val) % d) * n + (u j).val,
              mulAddFinLt (Nat.mod_lt _ hd) (u j)⟩ := fun u => by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul, Matrix.trace_smul,
        Algebra.smul_def]
      simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => congrArg (_ * ·) ?_
      have hlift := freeMonoid_lift_cycleDiagMat_prefix hd a u d le_rfl r r
      have hrmod : (r.val + d) % d = r.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
      simpa [hrmod] using hlift
    simp_rw [hterm]
    exact Finset.sum_comm
  · intro w _ hnot
    have hw0 : p.coeff w = 0 := Finsupp.notMem_support_iff.mp hnot
    simp [hw0]

private def wordPathInd (F : Type*) [Zero F] [One F] {n d : Nat}
    (w₀ : Fin d → Fin n) (idx : Fin (d * n)) : F :=
  if ∃ j : Fin d, idx.val = j.val * n + (w₀ j).val then 1 else 0

private lemma wordPathInd_eq_one_iff {F : Type*} [CommRing F] [Nontrivial F] {n d : Nat}
    (w₀ : Fin d → Fin n) (p : Fin d) (c : Fin n) :
    wordPathInd F w₀ ⟨p.val * n + c.val, mulAddFinLt p.isLt c⟩ =
      if c = w₀ p then 1 else 0 := by
  dsimp only [wordPathInd]
  by_cases hc : c = w₀ p
  · subst hc; simp only [↓reduceIte]; split_ifs with h
    · rfl
    · exfalso; apply h; exact ⟨p, rfl⟩
  · split_ifs with h
    · exfalso; obtain ⟨p', hp'⟩ := h
      have hn0 : 0 < n := Fin.pos c
      rw [Nat.mul_comm p.val n, Nat.mul_comm p'.val n] at hp'
      have hq : p.val = p'.val := by
        have hd := congrArg (· / n) hp'
        rwa [Nat.mul_add_div hn0, Nat.mul_add_div hn0, Nat.div_eq_of_lt c.isLt,
          Nat.div_eq_of_lt (w₀ p').isLt, add_zero, add_zero] at hd
      have hr : c.val = (w₀ p').val := by
        have hm := congrArg (· % n) hp'
        rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt,
          Nat.mod_eq_of_lt (w₀ p').isLt] at hm
      have hpeq : p = p' := Fin.ext hq
      subst hpeq
      exact hc (Fin.ext hr)
    · rfl

private lemma shiftIdx_cyclicShiftWord_idx {d : Nat} (hd : 0 < d) (r j : Fin d) :
    (⟨((r.val + j.val) % d), Nat.mod_lt _ hd⟩ : Fin d) =
      ⟨(j.val + (d - (shiftIdx r).val)) % d, Nat.mod_lt _ hd⟩ := by
  ext; dsimp only [shiftIdx]
  rcases eq_or_lt_of_le (Nat.zero_le r.val) with hr0 | hrpos
  · have hr_eq : r = ⟨0, hd⟩ := Fin.ext hr0.symm
    subst hr_eq; simp
  · have hlt : d - r.val < d := Nat.sub_lt hd hrpos
    rw [Nat.mod_eq_of_lt hlt, Nat.sub_sub_self r.isLt.le, Nat.add_comm j.val r.val]

/-- **Orbit-Trace Identity & Word Extraction (`Lemma 17`, `acdm20_lemma17_orbit_trace_sum`):**
For any degree `1 ≤ d` homogeneous `p : NCPoly F n`:
1. Over any matrix size `k` and `M : Fin n → Matrix (Fin k) (Fin k) F`,
   `(d : F) * Trace(p(M)) = Trace((cyclicSymm d hd p)(M))`.
2. Over `F` (when `0 < n`), for every `u₀ : Fin d → Fin n`, evaluating `p` on the `d × d`
   block-cyclic word-indicator matrix `cycleDiagMat (wordPathInd F u₀)` extracts the exact
   cyclic-symmetrized coefficient `(cyclicSymm d hd p).coeff (freeMonoidOfFn u₀)`. -/
theorem acdm20_lemma17_orbit_trace_sum {F : Type*} [Field F] {n d : Nat} (hd : 0 < d)
    (p : NCPoly F n) (hp : ∀ w : NCMonomial n, w.length ≠ d → p.coeff w = 0) :
    (∀ (k : Nat) (M : Fin n → Matrix (Fin k) (Fin k) F),
      (d : F) * (evalNCPolyAlg M p).trace =
        (evalNCPolyAlg M (cyclicSymm d hd p)).trace) ∧
    (∀ u₀ : Fin d → Fin n,
      (evalNCPolyAlg (cycleDiagMat (wordPathInd F u₀)) p).trace =
        (cyclicSymm d hd p).coeff (freeMonoidOfFn u₀)) := by
  refine ⟨?_, ?_⟩
  · intro k M
    rw [cyclicSymm, map_sum, Matrix.trace_sum]
    simp_rw [trace_evalNCPolyAlg_cyclicShiftNCPoly hd p hp M]
    simp
  · intro u₀
    rw [trace_evalNCPolyAlg_cycleDiagMat_eq hd p hp (wordPathInd F u₀), coeff_cyclicSymm]
    have hrow : ∀ r : Fin d,
        (∑ u : Fin d → Fin n, p.coeff (freeMonoidOfFn u) *
          ∏ j : Fin d, wordPathInd F u₀ ⟨((r.val + j.val) % d) * n + (u j).val,
            mulAddFinLt (Nat.mod_lt _ hd) (u j)⟩) =
        p.coeff (freeMonoidOfFn (cyclicShiftWord hd (shiftIdx r) u₀)) := fun r => by
      let u_r : Fin d → Fin n := cyclicShiftWord hd (shiftIdx r) u₀
      rw [Finset.sum_eq_single u_r]
      · have hprod : (∏ j : Fin d, wordPathInd F u₀ ⟨((r.val + j.val) % d) * n + (u_r j).val,
            mulAddFinLt (Nat.mod_lt _ hd) (u_r j)⟩) = 1 := by
          refine Finset.prod_eq_one fun j _ => ?_
          have hidx := shiftIdx_cyclicShiftWord_idx hd r j
          have hur : u_r j = u₀ ⟨(r.val + j.val) % d, Nat.mod_lt _ hd⟩ := by
            dsimp only [u_r, cyclicShiftWord]
            exact congrArg u₀ hidx.symm
          let idx : Fin d := ⟨(r.val + j.val) % d, Nat.mod_lt _ hd⟩
          have hwp := wordPathInd_eq_one_iff (F := F) u₀ idx (u_r j)
          dsimp only [idx] at hwp
          rw [hwp, hur]
          simp
        simp [hprod]; rfl
      · intro u _ hne
        obtain ⟨j, hj⟩ : ∃ j : Fin d, u j ≠ u_r j := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        have hur : u_r j = u₀ ⟨(r.val + j.val) % d, Nat.mod_lt _ hd⟩ := by
          dsimp only [u_r, cyclicShiftWord]
          exact congrArg u₀ (shiftIdx_cyclicShiftWord_idx hd r j).symm
        have h0 : wordPathInd F u₀ ⟨((r.val + j.val) % d) * n + (u j).val,
            mulAddFinLt (Nat.mod_lt _ hd) (u j)⟩ = 0 := by
          let idx : Fin d := ⟨(r.val + j.val) % d, Nat.mod_lt _ hd⟩
          have hwp := wordPathInd_eq_one_iff (F := F) u₀ idx (u j)
          dsimp only [idx] at hwp
          have hne' : u j ≠ u₀ ⟨(r.val + j.val) % d, Nat.mod_lt _ hd⟩ := by rwa [← hur]
          rw [hwp]
          simp [hne']
        rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ u_r) h
    exact Fintype.sum_bijective (shiftIdx (d := d)) (shiftIdx_bijective (d := d))
      (fun r => ∑ u : Fin d → Fin n, p.coeff (freeMonoidOfFn u) *
        ∏ j : Fin d, wordPathInd F u₀ ⟨((r.val + j.val) % d) * n + (u j).val,
          mulAddFinLt (Nat.mod_lt _ hd) (u j)⟩)
      (fun k => p.coeff (freeMonoidOfFn (cyclicShiftWord hd k u₀)))
      hrow

/-- Over field `F`, `(m : F) ≠ 0` whenever `1 ≤ m` and `(ringChar F = 0 ∨ m < ringChar F)`. -/
lemma natCast_ne_zero_of_lt_char (F : Type*) [Field F] {m : Nat} (hm : 1 ≤ m)
    (hchar : ringChar F = 0 ∨ m < ringChar F) : (m : F) ≠ 0 := by
  intro hm0
  have hdvd : ringChar F ∣ m := (ringChar.spec F m).mp hm0
  rcases hchar with hz | hlt
  · rw [hz, zero_dvd_iff] at hdvd; omega
  · have hle : ringChar F ≤ m := Nat.le_of_dvd hm hdvd
    omega

/-- **Trace-Zero vs. Cyclic-Symmetrization Equivalence (`Corollary 18`, Cold-P2 Fix 1):**
For any degree `1 ≤ d` homogeneous `p : NCPoly F n` over a field `F` satisfying
`(ringChar F = 0 ∨ d < ringChar F)`, `p` is trace-zero across all `k × k` matrix tuples (`k ≥ d`)
if and only if `cyclicSymm d hd p = 0`. -/
theorem acdm20_cor18_trace_zero_iff_cyclicSymm_zero {F : Type*} [Field F] {n d : Nat}
    (hd : 0 < d) (hchar : ringChar F = 0 ∨ d < ringChar F)
    (p : NCPoly F n) (hp : ∀ w : NCMonomial n, w.length ≠ d → p.coeff w = 0) :
    (∀ (k : Nat), d ≤ k → ∀ (M : Fin n → Matrix (Fin k) (Fin k) F),
      (evalNCPolyAlg M p).trace = 0) ↔ cyclicSymm d hd p = 0 := by
  obtain ⟨hsum, hword⟩ := acdm20_lemma17_orbit_trace_sum hd p hp
  constructor
  · intro htr
    apply MonoidAlgebra.coeffEquiv.injective; ext w
    change (cyclicSymm d hd p).coeff w = 0
    by_cases hw : w.length = d
    · obtain ⟨u₀, rfl⟩ := exists_freeMonoidOfFn_of_length hw
      rw [← hword u₀]
      exact htr d le_rfl (cycleDiagMat (wordPathInd F u₀))
    · exact coeff_cyclicSymm_eq_zero_of_length_ne hd p w hw
  · intro hsym k _ M
    have hd_ne : (d : F) ≠ 0 := natCast_ne_zero_of_lt_char F hd hchar
    have hmul : (d : F) * (evalNCPolyAlg M p).trace = 0 := by
      rw [hsum k M, hsym, map_zero, Matrix.trace_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hd_ne

private def e00Four {F : Type*} [Zero F] [One F] : Matrix (Fin 4) (Fin 4) F :=
  Matrix.of fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0

/-- **Cold-P2 `GF(2)` Characteristic-Guard Refutation (`gf2_cor18_trace_counterexample`):**
Over `GF(2)` (`ringChar = 2`), the degree-`4` homogeneous polynomial `g = x₀ x₁ x₀ x₁` satisfies
`cyclicSymm 4 _ g = 0` (`1 + 1 = 0` on its length-2 cyclic orbit), yet `Trace(g(E₀₀, E₀₀)) = 1 ≠ 0`
both in `2 × 2` (`matE00`) and in `4 × 4` (`k = d = 4`), proving `Corollary 18` fails when
`(ringChar F = 0 ∨ d < ringChar F)` is dropped. -/
theorem gf2_cor18_trace_counterexample :
    let g : NCPoly (ZMod 2) 2 := ncX 0 * ncX 1 * ncX 0 * ncX 1
    (∀ w : NCMonomial 2, w.length ≠ 4 → g.coeff w = 0) ∧
    cyclicSymm 4 (by decide) g = 0 ∧
    (evalNCPolyAlg (fun _ : Fin 2 => matE00 (ZMod 2)) g).trace = 1 ∧
    (evalNCPolyAlg (fun _ : Fin 2 => e00Four (F := ZMod 2)) g).trace = 1 := by
  intro g
  let w₀₁₀₁ : Fin 4 → Fin 2 := ![0, 1, 0, 1]
  have hg_single : g = MonoidAlgebra.single (freeMonoidOfFn w₀₁₀₁) (1 : ZMod 2) := by
    have hword : FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1 * FreeMonoid.of 0 * FreeMonoid.of 1 =
        freeMonoidOfFn w₀₁₀₁ := rfl
    dsimp only [g, ncX]
    simp only [MonoidAlgebra.single_mul_single, one_mul, hword]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [hg_single, coeff_single_apply]
    split_ifs with heq
    · exact absurd (by rw [← heq, length_freeMonoidOfFn]) hw
    · rfl
  · apply MonoidAlgebra.coeffEquiv.injective; ext w
    change (cyclicSymm 4 (by decide) g).coeff w = 0
    by_cases hw : w.length = 4
    · obtain ⟨u, rfl⟩ := exists_freeMonoidOfFn_of_length hw
      rw [coeff_cyclicSymm, Fin.sum_univ_four]
      simp only [hg_single, coeff_single_apply]
      have h02 : (freeMonoidOfFn w₀₁₀₁ = freeMonoidOfFn (cyclicShiftWord (by decide) (2 : Fin 4) u)) ↔
          (freeMonoidOfFn w₀₁₀₁ = freeMonoidOfFn (cyclicShiftWord (by decide) (0 : Fin 4) u)) := by
        simp only [freeMonoidOfFn_injective.eq_iff]
        constructor <;> intro h <;> funext j
        · have hj := congrFun h ⟨(j.val + 2) % 4, Nat.mod_lt _ (by decide)⟩
          fin_cases j <;> exact hj
        · have hj := congrFun h ⟨(j.val + 2) % 4, Nat.mod_lt _ (by decide)⟩
          fin_cases j <;> exact hj
      have h13 : (freeMonoidOfFn w₀₁₀₁ = freeMonoidOfFn (cyclicShiftWord (by decide) (3 : Fin 4) u)) ↔
          (freeMonoidOfFn w₀₁₀₁ = freeMonoidOfFn (cyclicShiftWord (by decide) (1 : Fin 4) u)) := by
        simp only [freeMonoidOfFn_injective.eq_iff]
        constructor <;> intro h <;> funext j
        · have hj := congrFun h ⟨(j.val + 2) % 4, Nat.mod_lt _ (by decide)⟩
          fin_cases j <;> exact hj
        · have hj := congrFun h ⟨(j.val + 2) % 4, Nat.mod_lt _ (by decide)⟩
          fin_cases j <;> exact hj
      let a := if freeMonoidOfFn w₀₁₀₁ =
          freeMonoidOfFn (cyclicShiftWord (by decide) (0 : Fin 4) u) then (1 : ZMod 2) else 0
      let b := if freeMonoidOfFn w₀₁₀₁ =
          freeMonoidOfFn (cyclicShiftWord (by decide) (1 : Fin 4) u) then (1 : ZMod 2) else 0
      have hc2 : (if freeMonoidOfFn w₀₁₀₁ =
          freeMonoidOfFn (cyclicShiftWord (by decide) (2 : Fin 4) u) then (1 : ZMod 2) else 0) = a := by
        simp only [a, h02]
      have hc3 : (if freeMonoidOfFn w₀₁₀₁ =
          freeMonoidOfFn (cyclicShiftWord (by decide) (3 : Fin 4) u) then (1 : ZMod 2) else 0) = b := by
        simp only [b, h13]
      change a + b + (if _ then _ else _) + (if _ then _ else _) = 0
      rw [hc2, hc3, show a + b + a + b = (a + a) + (b + b) by ring, zmod2_add_self, zmod2_add_self,
        add_zero]
    · exact coeff_cyclicSymm_eq_zero_of_length_ne (by decide) g w hw
  · have hsq : matE00 (ZMod 2) * matE00 (ZMod 2) = matE00 (ZMod 2) := by
      ext r c; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases c <;> simp [matE00]
    dsimp only [g]
    simp only [map_mul, evalNCPolyAlg_ncX, hsq]
    simp [Matrix.trace, Matrix.diag, matE00]
  · have hsq4 : e00Four (F := ZMod 2) * e00Four (F := ZMod 2) = e00Four (F := ZMod 2) := by
      ext r c; rw [Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases r <;> fin_cases c <;> simp [e00Four]
    dsimp only [g]
    simp only [map_mul, evalNCPolyAlg_ncX, hsq4]
    simp [Matrix.trace, Matrix.diag, e00Four]

end CyclicSymmetrizationLemma17Cor18

section Lemma19AndTheorem5

/-- **Cyclic-Symmetrized Homogeneous ABP (`cyclicSymmABP`):**
Direct sum of the `d` cyclic shifts of `B : HomogNCABP F n d W`, computing `cyclicSymm d hd B.evalFormal`
in width `d * (W * W)`. -/
def cyclicSymmABP {F : Type*} [CommRing F] {n d W : Nat} (hd : 0 < d)
    (B : HomogNCABP F n d W) : HomogNCABP F n d (d * (W * W)) :=
  HomogNCABP.directSum fun k : Fin d => cyclicShiftABP hd B k

/-- Exact formal evaluation of `cyclicSymmABP`: equals `cyclicSymm d hd B.evalFormal`. -/
lemma cyclicSymmABP_evalFormal {F : Type*} [CommRing F] {n d W : Nat} (hd : 0 < d)
    (B : HomogNCABP F n d W) :
    (cyclicSymmABP hd B).evalFormal = cyclicSymm d hd B.evalFormal := by
  rw [cyclicSymmABP, HomogNCABP.evalFormal_directSum, cyclicSymm]
  exact Finset.sum_congr rfl fun k _ => cyclicShiftABP_evalFormal hd B k

/-- **Inlined `Lemma 19` (`acdm20_lemma19_trace_eq_roabp_sm`):**
For any degree-`m` homogeneous ABP `B : HomogNCABP F n m W` (`0 < m`, `0 < n`), `[Algebra F R]`,
and `a : Fin (m * n) → R`, the trace of `B.evalFormal` on `cycleDiagMat a` equals the evaluation
`SM(cyclicSymmABP hm B)(a)` of the set-multilinear `ROABP` `homogABPRoabp (cyclicSymmABP hm B)`. -/
theorem acdm20_lemma19_trace_eq_roabp_sm {F R : Type} [Field F] [CommRing R] [Algebra F R]
    {n m W : Nat} (hm : 0 < m) (hn : 0 < n) (B : HomogNCABP F n m W)
    (a : Fin (m * n) → R) :
    (evalNCPolyAlg (cycleDiagMat a) B.evalFormal).trace =
      (homogABPRoabp (cyclicSymmABP hm B)).evalHom (algebraMap F R) a := by
  have hB_hom : ∀ w : NCMonomial n, w.length ≠ m → B.evalFormal.coeff w = 0 := fun w hw =>
    B.coeff_evalFormal_eq_zero_of_length_ne w hw
  rw [trace_evalNCPolyAlg_cycleDiagMat_eq hm B.evalFormal hB_hom a,
    homogABPRoabp_evalHom (cyclicSymmABP hm B) hn (algebraMap F R) a,
    cyclicSymmABP_evalFormal]
  have hterm : ∀ w : Fin m → Fin n,
      algebraMap F R ((cyclicSymm m hm B.evalFormal).coeff (freeMonoidOfFn w)) *
        ∏ j : Fin m, a ⟨j.val * n + (w j).val, mulAddFinLt j.isLt (w j)⟩ =
      ∑ k : Fin m,
        algebraMap F R (B.evalFormal.coeff (freeMonoidOfFn (cyclicShiftWord hm k w))) *
          ∏ j : Fin m, a ⟨j.val * n + (w j).val, mulAddFinLt j.isLt (w j)⟩ := fun w => by
    rw [coeff_cyclicSymm, map_sum, Finset.sum_mul]
  simp_rw [hterm]
  conv_rhs => rw [Finset.sum_comm]
  have hinner : ∀ r : Fin m,
      (∑ w : Fin m → Fin n,
        algebraMap F R (B.evalFormal.coeff (freeMonoidOfFn (cyclicShiftWord hm (shiftIdx r) w))) *
          ∏ j : Fin m, a ⟨j.val * n + (w j).val, mulAddFinLt j.isLt (w j)⟩) =
      ∑ u : Fin m → Fin n, algebraMap F R (B.evalFormal.coeff (freeMonoidOfFn u)) *
        ∏ j : Fin m, a ⟨((r.val + j.val) % m) * n + (u j).val,
          mulAddFinLt (Nat.mod_lt _ hm) (u j)⟩ := fun r => by
    refine Fintype.sum_bijective (cyclicShiftWord hm (shiftIdx r))
      (cyclicShiftWord_bijective (n := n) hm (shiftIdx r)) _ _ fun w => ?_
    congr 1
    let fRot : Fin m → Fin m := fun j => ⟨(r.val + j.val) % m, Nat.mod_lt _ hm⟩
    have hfRot_bij : Function.Bijective fRot := by
      refine Function.bijective_iff_has_inverse.mpr
        ⟨fun q => ⟨(q.val + (m - r.val)) % m, Nat.mod_lt _ hm⟩, ?_, ?_⟩
      · intro j; ext; dsimp only [fRot]
        have hsum : (r.val + j.val + (m - r.val)) % m = j.val := by
          rw [Nat.add_right_comm, Nat.add_sub_of_le r.isLt.le, Nat.add_mod_left,
            Nat.mod_eq_of_lt j.isLt]
        rw [Nat.mod_add_mod, hsum]
      · intro q; ext; dsimp only [fRot]
        rw [Nat.add_comm r.val, Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel r.isLt.le,
          Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]
    refine (Fintype.prod_bijective fRot hfRot_bij _ _ fun j => ?_).symm
    congr 1; ext
    dsimp only [fRot, cyclicShiftWord]
    congr 1
    exact congrArg (fun x : Fin m => (w x).val) (shiftIdx_cyclicShiftWord_idx hm r j).symm
  exact Fintype.sum_bijective (shiftIdx (d := m)) (shiftIdx_bijective (d := m))
    (fun r => ∑ u : Fin m → Fin n, algebraMap F R (B.evalFormal.coeff (freeMonoidOfFn u)) *
      ∏ j : Fin m, a ⟨((r.val + j.val) % m) * n + (u j).val,
        mulAddFinLt (Nat.mod_lt _ hm) (u j)⟩)
    (fun k => ∑ w : Fin m → Fin n,
      algebraMap F R (B.evalFormal.coeff (freeMonoidOfFn (cyclicShiftWord hm k w))) *
        ∏ j : Fin m, a ⟨j.val * n + (w j).val, mulAddFinLt j.isLt (w j)⟩)
    fun r => (hinner r).symm

/-- Embed `cycleDiagMat a` in the top-left `m × m` block of a `k × k` matrix (`m ≤ k`). -/
def padCycleDiagMat {R : Type*} [Zero R] {n m : Nat} (k : Nat) (_hmk : m ≤ k)
    (a : Fin (m * n) → R) (i : Fin n) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun r s =>
    if hr : r.val < m then
      if hs : s.val < m then cycleDiagMat a i ⟨r.val, hr⟩ ⟨s.val, hs⟩ else 0
    else 0

private lemma fin_sum_lt_eq_of_eq_zero {R : Type*} [AddCommMonoid R] {m k : Nat} (hmk : m ≤ k)
    (f : Fin k → R) (hf : ∀ q : Fin k, ¬ q.val < m → f q = 0) :
    (∑ q : Fin k, f q) = ∑ q : Fin m, f ⟨q.val, Nat.lt_of_lt_of_le q.isLt hmk⟩ := by
  let e : Fin m ⊕ Fin (k - m) ≃ Fin k :=
    { toFun := Sum.elim (fun q => ⟨q.val, Nat.lt_of_lt_of_le q.isLt hmk⟩)
        (fun q => ⟨m + q.val, by omega⟩)
      invFun := fun q => if h : q.val < m then Sum.inl ⟨q.val, h⟩ else Sum.inr ⟨q.val - m, by omega⟩
      left_inv := fun x => by cases x with
        | inl q => simp
        | inr q =>
          have hnot : ¬ (m + q.val < m) := by omega
          simp [hnot]
      right_inv := fun q => by
        by_cases h : q.val < m
        · simp [h]
        · simp [h, Fin.ext_iff]; omega }
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have hright : (∑ q : Fin (k - m), f (e (Sum.inr q))) = 0 :=
    Finset.sum_eq_zero fun q _ => hf _ (by dsimp [e]; omega)
  rw [hright, add_zero]
  rfl

private lemma lift_padCycleDiagMat_cons {R : Type*} [CommRing R] {n m k : Nat}
    (hmk : m ≤ k) (a : Fin (m * n) → R) (x : Fin n) (xs : List (Fin n)) (r s : Fin k) :
    (FreeMonoid.lift (padCycleDiagMat k hmk a) (FreeMonoid.ofList (x :: xs))) r s =
      if hr : r.val < m then
        if hs : s.val < m then
          (FreeMonoid.lift (cycleDiagMat a) (FreeMonoid.ofList (x :: xs))) ⟨r.val, hr⟩ ⟨s.val, hs⟩
        else 0
      else 0 := by
  induction xs generalizing x r s with
  | nil =>
    have h1 : FreeMonoid.ofList [x] = FreeMonoid.of x := rfl
    rw [h1, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of]
    rfl
  | cons y ys ih =>
    have heq : FreeMonoid.ofList (x :: y :: ys) = FreeMonoid.of x * FreeMonoid.ofList (y :: ys) := rfl
    rw [heq, map_mul, map_mul, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of, Matrix.mul_apply]
    by_cases hr : r.val < m
    · simp only [hr, ↓reduceDIte]
      by_cases hs : s.val < m
      · simp only [hs, ↓reduceDIte, Matrix.mul_apply]
        have hlt := fin_sum_lt_eq_of_eq_zero hmk
          (fun q => padCycleDiagMat k hmk a x r q *
            (FreeMonoid.lift (padCycleDiagMat k hmk a) (FreeMonoid.ofList (y :: ys))) q s)
          fun q hq => by
            dsimp only [padCycleDiagMat, Matrix.of_apply]
            simp [hr, hq]
        rw [hlt]
        refine Finset.sum_congr rfl fun q _ => ?_
        have h1 : padCycleDiagMat k hmk a x r ⟨q.val, Nat.lt_of_lt_of_le q.isLt hmk⟩ =
            cycleDiagMat a x ⟨r.val, hr⟩ q := by
          dsimp only [padCycleDiagMat, Matrix.of_apply]
          simp [hr, q.isLt]
        have h2 : (FreeMonoid.lift (padCycleDiagMat k hmk a) (FreeMonoid.ofList (y :: ys)))
            ⟨q.val, Nat.lt_of_lt_of_le q.isLt hmk⟩ s =
            (FreeMonoid.lift (cycleDiagMat a) (FreeMonoid.ofList (y :: ys))) q ⟨s.val, hs⟩ := by
          rw [ih y ⟨q.val, Nat.lt_of_lt_of_le q.isLt hmk⟩ s]
          simp [q.isLt, hs]
        rw [h1, h2]
      · simp only [hs, ↓reduceDIte]
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [ih y q s]
        by_cases hq : q.val < m <;> simp [hq, hs]
    · simp only [hr, ↓reduceDIte]
      refine Finset.sum_eq_zero fun q _ => ?_
      dsimp only [padCycleDiagMat, Matrix.of_apply]
      simp [hr]

private lemma trace_evalNCPolyAlg_padCycleDiagMat {F : Type*} [CommRing F] {n m k : Nat}
    (hm : 0 < m) (hmk : m ≤ k) (p : NCPoly F n)
    (hp : ∀ w : NCMonomial n, w.length ≠ m → p.coeff w = 0) (a : Fin (m * n) → F) :
    (evalNCPolyAlg (padCycleDiagMat k hmk a) p).trace =
      (evalNCPolyAlg (cycleDiagMat a) p).trace := by
  rw [trace_evalNCPolyAlg_eq_sum, trace_evalNCPolyAlg_eq_sum]
  refine Finset.sum_congr rfl fun w hw => congrArg (p.coeff w * ·) ?_
  have hlen : w.length = m := by
    by_contra hne; exact Finsupp.mem_support_iff.mp hw (hp w hne)
  have hl : w.toList ≠ [] := fun h => by
    have h0 : w.length = 0 := by change w.toList.length = 0; simp [h]
    omega
  obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hl
  have hof : w = FreeMonoid.ofList (x :: xs) := by
    rw [← FreeMonoid.ofList_toList w, hxs]
  rw [hof]
  simp only [Matrix.trace, Matrix.diag]
  have hlt := fin_sum_lt_eq_of_eq_zero hmk
    (fun r => (FreeMonoid.lift (padCycleDiagMat k hmk a) (FreeMonoid.ofList (x :: xs))) r r)
    fun r hr => by rw [lift_padCycleDiagMat_cons hmk a x xs r r]; simp [hr]
  rw [hlt]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [lift_padCycleDiagMat_cons hmk a x xs]
  simp [r.isLt]

private lemma exists_evalPts_of_char_gt (F : Type*) [Field F] [DecidableEq F] (d : Nat)
    (hchar : ringChar F = 0 ∨ d < ringChar F) :
    ∃ EvalPts : Finset F, d < EvalPts.card := by
  refine ⟨(Finset.univ : Finset (Fin (d + 1))).image fun i : Fin (d + 1) => (i.val : F), ?_⟩
  rw [Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
  · exact Nat.lt_succ_self d
  · intro a b hab
    apply Fin.ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : ((b.val - a.val : Nat) : F) = 0 := by
        rw [Nat.cast_sub hlt.le, sub_eq_zero]; exact hab.symm
      exact natCast_ne_zero_of_lt_char F (Nat.sub_pos_of_lt hlt)
        (hchar.imp_right fun hc => lt_of_le_of_lt (by omega) hc) hsub
    · have hsub : ((a.val - b.val : Nat) : F) = 0 := by
        rw [Nat.cast_sub hgt.le, sub_eq_zero]; exact hab
      exact natCast_ne_zero_of_lt_char F (Nat.sub_pos_of_lt hgt)
        (hchar.imp_right fun hc => lt_of_le_of_lt (by omega) hc) hsub

private lemma natCast_max_one_ne_zero (F : Type*) [Field F] (d : Nat)
    (hchar : ringChar F = 0 ∨ d < ringChar F) :
    ((max d 1 : Nat) : F) ≠ 0 := by
  by_cases hd0 : d = 0
  · subst hd0
    simp
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    rw [max_eq_left hd1]
    exact natCast_ne_zero_of_lt_char F hd1 hchar

/-- **Deterministic White-Box Trace-Image PIT (`thm5WhiteBoxTest`):**
Tests whether `A : LayeredNCABP F n L W` of syntactic degree `≤ d` is trace-zero on all matrices
by checking `A.evalAlg 0 = 0` (`i = 0`) and `razShpilkaZeroTest (cyclicSymmABP (A.homogSliceABP m))`
for every `m ∈ Finset.Icc 1 d`. -/
def thm5WhiteBoxTest {F : Type*} [Field F] [DecidableEq F] {n L W : Nat}
    (A : LayeredNCABP F n L W) (d : Nat) : Bool :=
  decide (A.evalAlg (0 : Fin n → F) = 0) &&
    (List.finRange d).all fun j =>
      razShpilkaZeroTest (cyclicSymmABP (Nat.succ_pos j.val) (A.homogSliceABP (j.val + 1)))

private lemma homogComp_zero_in_fin_empty {F : Type*} [CommRing F] {m : Nat}
    (hm : 0 < m) (p : NCPoly F 0) : homogComp m p = 0 := by
  refine MonoidAlgebra.coeffEquiv.injective (Finsupp.ext fun w => ?_)
  change (homogComp m p).coeff w = 0
  rw [coeff_homogComp]
  split_ifs with hlen
  · obtain ⟨u, _⟩ := exists_freeMonoidOfFn_of_length hlen
    exact Fin.elim0 (u ⟨0, hm⟩)
  · rfl

private lemma cyclicSymm_congr_deg_zero {F : Type*} [CommRing F] {n d₁ d₂ : Nat}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (heq : d₁ = d₂) (p : NCPoly F n) :
    cyclicSymm d₁ hd₁ (homogComp d₁ p) = 0 ↔ cyclicSymm d₂ hd₂ (homogComp d₂ p) = 0 := by
  subst heq; rfl

/-- **Deterministic White-Box Trace-Image PIT Theorem (`Theorem 5`, White-Box, `acdm20_thm5_whitebox`):**
Under `(ringChar F = 0 ∨ d < ringChar F)` and `∀ w, d < w.length → A.evalFormal.coeff w = 0`,
`thm5WhiteBoxTest A d = true` if and only if `Trace(A(M)) = 0` for all `k ≥ max d 1` and
all `M : Fin n → Matrix (Fin k) (Fin k) F`. -/
theorem acdm20_thm5_whitebox {F : Type*} [Field F] [DecidableEq F] {n L W : Nat}
    (A : LayeredNCABP F n L W) (d : Nat)
    (hdeg : ∀ w : NCMonomial n, d < w.length → A.evalFormal.coeff w = 0)
    (hchar : ringChar F = 0 ∨ d < ringChar F) :
    thm5WhiteBoxTest A d = true ↔
      (∀ (k : Nat), max d 1 ≤ k → ∀ (M : Fin n → Matrix (Fin k) (Fin k) F),
        (evalNCPolyAlg M A.evalFormal).trace = 0) := by
  have heval0 : A.evalAlg (0 : Fin n → F) = A.evalFormal.coeff 1 := by
    rw [← LayeredNCABP.evalNCPolyAlg_evalFormal A 0]
    exact evalNCPolyAlg_zero_eq_coeff_one A.evalFormal
  constructor
  · intro htest k _ M
    simp only [thm5WhiteBoxTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at htest
    have hc1 : A.evalFormal.coeff 1 = 0 := heval0 ▸ htest.1
    rw [← sum_homogComp_eq d A.evalFormal hdeg, map_sum, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [homogComp_zero_eq_ncC, hc1, map_zero, map_zero, Matrix.trace_zero]
    · have hi_lt : i - 1 < d := by have := Finset.mem_range.mp hi; omega
      have hraz := htest.2 ⟨i - 1, hi_lt⟩ (List.mem_finRange _)
      have hm_eq : i - 1 + 1 = i := Nat.sub_add_cancel hipos
      have hsym : cyclicSymm i hipos (homogComp i A.evalFormal) = 0 := by
        have hz := (raz_shpilka_ncabp_zero_iff _).mp hraz
        rw [cyclicSymmABP_evalFormal, A.homogSliceABP_evalFormal] at hz
        exact (cyclicSymm_congr_deg_zero (Nat.succ_pos (i - 1)) hipos hm_eq A.evalFormal).mp hz
      have hchar_i : ringChar F = 0 ∨ i < ringChar F :=
        hchar.imp_right fun hc => lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hc
      have hhom_i : ∀ w : NCMonomial n, w.length ≠ i → (homogComp i A.evalFormal).coeff w = 0 :=
        fun w hw => by rw [coeff_homogComp]; simp [hw]
      have hsum_i := (acdm20_lemma17_orbit_trace_sum hipos (homogComp i A.evalFormal) hhom_i).1 k M
      have hi_ne : (i : F) ≠ 0 := natCast_ne_zero_of_lt_char F hipos hchar_i
      rw [hsym, map_zero, Matrix.trace_zero] at hsum_i
      exact (mul_eq_zero.mp hsum_i).resolve_left hi_ne
  · intro htr
    obtain ⟨EvalPts, hPts⟩ := exists_evalPts_of_char_gt F d hchar
    simp only [thm5WhiteBoxTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨?_, ?_⟩
    · have h0 := acdm20_lemma16_trace_zero_homog A.evalFormal hdeg EvalPts hPts
        (fun _ : Fin n => (0 : Matrix (Fin (max d 1)) (Fin (max d 1)) F))
        (fun t _ => htr (max d 1) le_rfl _) 0 (Finset.mem_range.mpr (Nat.succ_pos d))
      rw [homogComp_zero_eq_ncC, evalNCPolyAlg_ncC, Algebra.algebraMap_eq_smul_one,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at h0
      have hc1 : A.evalFormal.coeff 1 = 0 :=
        (mul_eq_zero.mp h0).resolve_right (natCast_max_one_ne_zero F d hchar)
      exact heval0.trans hc1
    · intro j _
      rw [raz_shpilka_ncabp_zero_iff, cyclicSymmABP_evalFormal, A.homogSliceABP_evalFormal]
      let m := j.val + 1
      have hm : 0 < m := Nat.succ_pos j.val
      have hmk : m ≤ max d 1 := le_trans j.isLt (le_max_left d 1)
      have hhom_m : ∀ w : NCMonomial n, w.length ≠ m → (homogComp m A.evalFormal).coeff w = 0 :=
        fun w hw => by rw [coeff_homogComp]; simp [hw]
      apply MonoidAlgebra.coeffEquiv.injective; ext w
      change (cyclicSymm m hm (homogComp m A.evalFormal)).coeff w = 0
      by_cases hw : w.length = m
      · obtain ⟨u₀, rfl⟩ := exists_freeMonoidOfFn_of_length hw
        rw [← (acdm20_lemma17_orbit_trace_sum hm (homogComp m A.evalFormal) hhom_m).2 u₀,
          ← trace_evalNCPolyAlg_padCycleDiagMat hm hmk (homogComp m A.evalFormal) hhom_m]
        exact acdm20_lemma16_trace_zero_homog A.evalFormal hdeg EvalPts hPts
          (padCycleDiagMat (max d 1) hmk (wordPathInd F u₀))
          (fun t _ => htr (max d 1) le_rfl _) m (Finset.mem_range.mpr (Nat.lt_succ_of_le j.isLt))
      · exact coeff_cyclicSymm_eq_zero_of_length_ne hm (homogComp m A.evalFormal) w hw

private def listOpCountSum : List (OpCounted Bool) → OpCounted Bool
  | [] => ⟨true, 0⟩
  | c :: cs =>
    let rest := listOpCountSum cs
    ⟨c.val && rest.val, c.ops + rest.ops⟩

private lemma listOpCountSum_val (cs : List (OpCounted Bool)) :
    (listOpCountSum cs).val = cs.all (fun c => c.val) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [listOpCountSum, ih]

private lemma listOpCountSum_ops_le (cs : List (OpCounted Bool)) (B : Nat)
    (hB : ∀ c ∈ cs, c.ops ≤ B) : (listOpCountSum cs).ops ≤ cs.length * B := by
  induction cs with
  | nil => simp [listOpCountSum]
  | cons c cs ih =>
    simp only [listOpCountSum, List.length_cons]
    have hc := hB c List.mem_cons_self
    have hrest := ih fun x hx => hB x (List.mem_cons_of_mem c hx)
    calc c.ops + (listOpCountSum cs).ops ≤ B + cs.length * B := Nat.add_le_add hc hrest
      _ = (cs.length + 1) * B := by ring

/-- Instrumented `thm5WhiteBoxTest` returning the exact same `Bool` and total field-operation
count across the `i = 0` evaluation and all `d` Raz–Shpilka homogeneous runs. -/
def thm5WhiteBoxTestCounted {F : Type*} [Field F] [DecidableEq F] {n L W : Nat}
    (A : LayeredNCABP F n L W) (d : Nat) : OpCounted Bool :=
  let constOk := decide (A.evalAlg (0 : Fin n → F) = 0)
  let runs := (List.finRange d).map fun j =>
    razShpilkaZeroTestCounted (cyclicSymmABP (Nat.succ_pos j.val) (A.homogSliceABP (j.val + 1)))
  let agg := listOpCountSum runs
  ⟨constOk && agg.val, 1 + agg.ops⟩

/-- Exact Boolean equivalence `(thm5WhiteBoxTestCounted A d).val = thm5WhiteBoxTest A d`. -/
lemma thm5WhiteBoxTestCounted_val {F : Type*} [Field F] [DecidableEq F] {n L W : Nat}
    (A : LayeredNCABP F n L W) (d : Nat) :
    (thm5WhiteBoxTestCounted A d).val = thm5WhiteBoxTest A d := by
  simp only [thm5WhiteBoxTestCounted, thm5WhiteBoxTest, listOpCountSum_val, List.all_map]
  congr 1
  simp [Function.comp_def, razShpilkaZeroTestCounted_val]

/-- Polynomial field-operation complexity bound for `thm5WhiteBoxTestCounted`:
at most `d * (6 * d * n * W_d ^ 3 + 2 * W_d ^ 2 + W_d + 1) + 1`, where
`W_d = d * ((L + 1) * W) ^ 2`. -/
theorem acdm20_thm5_whitebox_opCount_le {F : Type*} [Field F] [DecidableEq F] {n L W : Nat}
    (A : LayeredNCABP F n L W) (d : Nat) :
    let W_d := d * (((L + 1) * W) ^ 2)
    (thm5WhiteBoxTestCounted A d).ops ≤
      d * (6 * d * n * W_d ^ 3 + 2 * W_d ^ 2 + W_d + 1) + 1 := by
  intro W_d
  dsimp only [thm5WhiteBoxTestCounted]
  let B := 6 * d * n * W_d ^ 3 + 2 * W_d ^ 2 + W_d + 1
  have hrun : ∀ c ∈ ((List.finRange d).map fun j =>
      razShpilkaZeroTestCounted (cyclicSymmABP (Nat.succ_pos j.val) (A.homogSliceABP (j.val + 1)))),
      c.ops ≤ B := by
    intro c hc
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    have hraw := raz_shpilka_opCount_bound
      (cyclicSymmABP (Nat.succ_pos j.val) (A.homogSliceABP (j.val + 1)))
    let Wm := (j.val + 1) * (((L + 1) * W) * ((L + 1) * W))
    have hWm : Wm ≤ W_d := by
      dsimp only [Wm, W_d]
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_right _ j.isLt
    have hm : j.val + 1 ≤ d := j.isLt
    have h1 : 6 * (j.val + 1) * n * Wm ^ 3 ≤ 6 * d * n * W_d ^ 3 := by
      apply Nat.mul_le_mul
      · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hm)
      · exact Nat.pow_le_pow_left hWm 3
    have h2 : 2 * Wm ^ 2 ≤ 2 * W_d ^ 2 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hWm 2)
    refine le_trans hraw ?_
    change 6 * (j.val + 1) * n * Wm ^ 3 + 2 * Wm ^ 2 + Wm + 1 ≤
      6 * d * n * W_d ^ 3 + 2 * W_d ^ 2 + W_d + 1
    omega
  have hsum := listOpCountSum_ops_le _ B hrun
  simp only [List.length_map, List.length_finRange] at hsum
  dsimp only [B] at hsum
  omega

/-- Exact `ROABP` width required by black-box `Theorem 5` at homogeneous layer `1 ≤ m ≤ d`. -/
def thm5RoabpWidth (W L m : Nat) : Nat :=
  2 * (m * (((L + 1) * W) ^ 2))

/-- **Deterministic Black-Box Test Points for `Theorem 5` (`thm5BlackBoxTestPoints`):**
Evaluates `Trace(A(M))` purely black-box on `(max d 1) × (max d 1)` matrix tuples:
1. At `M = 0` (isolating `i = 0`), and
2. At `(t • padCycleDiagMat (max d 1) _ a)` for all `m : Fin d`, `t ∈ EvalPts`, and
   `a ∈ ggRoabpHittingSet ((m.val + 1) * n) (thm5RoabpWidth W L (m.val + 1)) 1 BasePts`. -/
def thm5BlackBoxTestPoints {F : Type} [Field F] [DecidableEq F]
    (n L W d : Nat) (BasePts EvalPts : Finset F)
    (A : LayeredNCABP F n L W) : Prop :=
  (evalNCPolyAlg (fun _ : Fin n => (0 : Matrix (Fin (max d 1)) (Fin (max d 1)) F))
    A.evalFormal).trace = 0 ∧
  ∀ (m : Fin d), ∀ t ∈ EvalPts,
    ∀ a ∈ ggRoabpHittingSet ((m.val + 1) * n) (thm5RoabpWidth W L (m.val + 1)) 1 BasePts,
      (evalNCPolyAlg (fun i => t • padCycleDiagMat (max d 1)
        (Nat.le_trans m.isLt (le_max_left d 1)) a i) A.evalFormal).trace = 0

private lemma gg20_roabp_hitting_set_spec_eq5 {F : Type} [Field F] [DecidableEq F]
    {m W₁ W₂ D : Nat} (hW : W₁ = W₂) (EvalPts : Finset F) (hEval : ggMaxDeg m W₂ D < EvalPts.card)
    (B : ROABP F m W₁) (hdeg : B.maxLayerLen ≤ D + 1) (hnz : B.toMvPoly ≠ 0) :
    ∃ a ∈ ggRoabpHittingSet m W₂ D EvalPts, MvPolynomial.eval a B.toMvPoly ≠ 0 := by
  subst hW; exact gg20_roabp_hitting_set_spec EvalPts hEval B hdeg hnz

/-- **Deterministic Black-Box Trace-Image PIT (`Theorem 5`, Black-Box, `acdm20_thm5_blackbox`):**
Under `(ringChar F = 0 ∨ d < ringChar F)`, degree `≤ d`, `d < EvalPts.card` (`|F| > d`), and
`ggMaxDeg ((m.val + 1) * n) (thm5RoabpWidth W L (m.val + 1)) 1 < BasePts.card` for every `m : Fin d`,
`A` is trace-zero on all `k ≥ max d 1` matrix tuples iff `thm5BlackBoxTestPoints n L W d BasePts EvalPts A`. -/
theorem acdm20_thm5_blackbox {F : Type} [Field F] [DecidableEq F] {n L W : Nat}
    (A : LayeredNCABP F n L W) (d : Nat)
    (hdeg : ∀ w : NCMonomial n, d < w.length → A.evalFormal.coeff w = 0)
    (hchar : ringChar F = 0 ∨ d < ringChar F)
    (BasePts EvalPts : Finset F) (hPts : d < EvalPts.card)
    (hBase : ∀ m : Fin d,
      ggMaxDeg ((m.val + 1) * n) (thm5RoabpWidth W L (m.val + 1)) 1 < BasePts.card) :
    (∀ (k : Nat), max d 1 ≤ k → ∀ (M : Fin n → Matrix (Fin k) (Fin k) F),
      (evalNCPolyAlg M A.evalFormal).trace = 0) ↔
      thm5BlackBoxTestPoints n L W d BasePts EvalPts A := by
  constructor
  · intro htr
    refine ⟨htr (max d 1) le_rfl _, fun m t _ a _ => htr (max d 1) le_rfl _⟩
  · rintro ⟨h0mat, hBB⟩ k _ M
    have hc1 : A.evalFormal.coeff 1 = 0 := by
      have h0 := h0mat
      have hev0 : evalNCPolyAlg (fun _ : Fin n =>
            (0 : Matrix (Fin (max d 1)) (Fin (max d 1)) F)) A.evalFormal =
          algebraMap F (Matrix (Fin (max d 1)) (Fin (max d 1)) F) (A.evalFormal.coeff 1) := by
        rw [evalNCPolyAlg_eq_sum_support]
        have hterm : ∀ w ∈ A.evalFormal.coeff.support,
            algebraMap F (Matrix (Fin (max d 1)) (Fin (max d 1)) F) (A.evalFormal.coeff w) *
              FreeMonoid.lift (fun _ : Fin n =>
                (0 : Matrix (Fin (max d 1)) (Fin (max d 1)) F)) w =
            if w = 1 then
              algebraMap F (Matrix (Fin (max d 1)) (Fin (max d 1)) F) (A.evalFormal.coeff 1)
            else 0 := fun w _ => by
          by_cases hw : w = 1
          · subst hw; simp
          · have hl : w.toList ≠ [] := fun h =>
              hw (FreeMonoid.toList.injective (by simpa using h))
            obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hl
            have hof : w = FreeMonoid.of x * FreeMonoid.ofList xs := by
              rw [← FreeMonoid.ofList_toList w, hxs]; rfl
            have hlft : FreeMonoid.lift (fun _ : Fin n =>
                (0 : Matrix (Fin (max d 1)) (Fin (max d 1)) F)) w = 0 := by
              rw [hof, map_mul, FreeMonoid.lift_eval_of, zero_mul]
            rw [hlft, mul_zero]
            simp [hw]
        rw [Finset.sum_congr rfl hterm]
        by_cases h1 : (1 : NCMonomial n) ∈ A.evalFormal.coeff.support
        · simp [h1]
        · have hnot : A.evalFormal.coeff 1 = 0 := Finsupp.notMem_support_iff.mp h1
          simp [hnot]
      rw [hev0, Algebra.algebraMap_eq_smul_one, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_right (natCast_max_one_ne_zero F d hchar)
    rw [← sum_homogComp_eq d A.evalFormal hdeg, map_sum, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [homogComp_zero_eq_ncC, hc1, map_zero, map_zero, Matrix.trace_zero]
    · by_cases hn : 0 < n
      · have hi_lt : i - 1 < d := by have := Finset.mem_range.mp hi; omega
        let m : Fin d := ⟨i - 1, hi_lt⟩
        have hm_eq : m.val + 1 = i := Nat.sub_add_cancel hipos
        have hmk : m.val + 1 ≤ max d 1 := Nat.le_trans m.isLt (le_max_left d 1)
        have hhom_i : ∀ w : NCMonomial n, w.length ≠ i → (homogComp i A.evalFormal).coeff w = 0 :=
          fun w hw => by rw [coeff_homogComp]; simp [hw]
        let H := A.homogSliceABP (m.val + 1)
        let Bsym := cyclicSymmABP (Nat.succ_pos m.val) H
        let B_roabp := homogABPRoabp Bsym
        have hwidth : 2 * ((m.val + 1) * (((L + 1) * W) * ((L + 1) * W))) =
            thm5RoabpWidth W L (m.val + 1) := by
          dsimp only [thm5RoabpWidth]; rw [Nat.pow_two]
        have hB_zero : B_roabp.toMvPoly = 0 := by
          by_contra hnz
          obtain ⟨a, ha_mem, ha_nz⟩ := gg20_roabp_hitting_set_spec_eq5 hwidth BasePts
            (hBase m) B_roabp (le_trans (homogABPRoabp_maxLayerLen Bsym) (by decide)) hnz
          have htr_pad : (evalNCPolyAlg (padCycleDiagMat (max d 1) hmk a)
              (homogComp (m.val + 1) A.evalFormal)).trace = 0 :=
            acdm20_lemma16_trace_zero_homog A.evalFormal hdeg EvalPts hPts
              (padCycleDiagMat (max d 1) hmk a) (fun t ht => hBB m t ht a ha_mem)
              (m.val + 1) (Finset.mem_range.mpr (Nat.lt_succ_of_le m.isLt))
          have htr_cyc : (evalNCPolyAlg (cycleDiagMat a) H.evalFormal).trace = 0 := by
            rw [A.homogSliceABP_evalFormal]
            have hhom_m : ∀ w : NCMonomial n, w.length ≠ m.val + 1 →
                (homogComp (m.val + 1) A.evalFormal).coeff w = 0 := hm_eq ▸ hhom_i
            rwa [← trace_evalNCPolyAlg_padCycleDiagMat (Nat.succ_pos m.val) hmk _ hhom_m a]
          have hev_roabp : B_roabp.eval a = 0 := by
            dsimp only [B_roabp, Bsym]
            rw [ROABP.eval, show RingHom.id F = algebraMap F F from rfl,
              ← acdm20_lemma19_trace_eq_roabp_sm (Nat.succ_pos m.val) hn H a]
            exact htr_cyc
          rw [ROABP.eval_toMvPoly] at ha_nz
          exact ha_nz hev_roabp
        have hsym : cyclicSymm i hipos (homogComp i A.evalFormal) = 0 := by
          have hsym' : cyclicSymm (m.val + 1) (Nat.succ_pos m.val) H.evalFormal = 0 := by
            apply MonoidAlgebra.coeffEquiv.injective; ext w
            change (cyclicSymm (m.val + 1) (Nat.succ_pos m.val) H.evalFormal).coeff w = 0
            by_cases hw : w.length = m.val + 1
            · obtain ⟨u₀, rfl⟩ := exists_freeMonoidOfFn_of_length hw
              have hH_hom : ∀ v : NCMonomial n, v.length ≠ m.val + 1 → H.evalFormal.coeff v = 0 :=
                fun v hv => H.coeff_evalFormal_eq_zero_of_length_ne v hv
              rw [← (acdm20_lemma17_orbit_trace_sum (Nat.succ_pos m.val) H.evalFormal hH_hom).2 u₀,
                acdm20_lemma19_trace_eq_roabp_sm (Nat.succ_pos m.val) hn H (wordPathInd F u₀)]
              have hZ : B_roabp.eval (wordPathInd F u₀) = 0 := by
                dsimp only [B_roabp]
                rw [← ROABP.eval_toMvPoly]
                exact hB_zero ▸ map_zero _
              exact hZ
            · exact coeff_cyclicSymm_eq_zero_of_length_ne (Nat.succ_pos m.val) H.evalFormal w hw
          rw [A.homogSliceABP_evalFormal] at hsym'
          exact (cyclicSymm_congr_deg_zero (Nat.succ_pos m.val) hipos hm_eq A.evalFormal).mp hsym'
        have hchar_i : ringChar F = 0 ∨ i < ringChar F :=
          hchar.imp_right fun hc => lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hc
        have hsum_i := (acdm20_lemma17_orbit_trace_sum hipos (homogComp i A.evalFormal) hhom_i).1 k M
        have hi_ne : (i : F) ≠ 0 := natCast_ne_zero_of_lt_char F hipos hchar_i
        rw [hsym, map_zero, Matrix.trace_zero] at hsum_i
        exact (mul_eq_zero.mp hsum_i).resolve_left hi_ne
      · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
        subst hn0
        rw [homogComp_zero_in_fin_empty hipos A.evalFormal, map_zero, Matrix.trace_zero]

/-- **Finite-Field Specialization of Black-Box `Theorem 5` (`acdm20_thm5_blackbox_finite_field`):**
Specializes `BasePts := Finset.univ` and `EvalPts := Finset.univ` over `[Fintype F]`. -/
theorem acdm20_thm5_blackbox_finite_field {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n L W : Nat} (A : LayeredNCABP F n L W) (d : Nat)
    (hdeg : ∀ w : NCMonomial n, d < w.length → A.evalFormal.coeff w = 0)
    (hchar : ringChar F = 0 ∨ d < ringChar F) (hPts : d < Fintype.card F)
    (hBase : ∀ m : Fin d,
      ggMaxDeg ((m.val + 1) * n) (thm5RoabpWidth W L (m.val + 1)) 1 < Fintype.card F) :
    (∀ (k : Nat), max d 1 ≤ k → ∀ (M : Fin n → Matrix (Fin k) (Fin k) F),
      (evalNCPolyAlg M A.evalFormal).trace = 0) ↔
      thm5BlackBoxTestPoints n L W d (Finset.univ : Finset F) (Finset.univ : Finset F) A :=
  acdm20_thm5_blackbox A d hdeg hchar Finset.univ Finset.univ (by simpa using hPts)
    fun m => by simpa using hBase m

end Lemma19AndTheorem5

section OutOfScopeCorollary20Witnesses

/-- **Out-of-Scope `Corollary 20` Degree-`0` Witness (`cor20_deg_zero_counterexample`):**
At `d = 0`, `f = 1` is nonzero in `NCPoly F n`, yet `z * f(M) - f(M) * z = 0` for every
matrix dimension `k`, every tuple `M`, and every `z : Matrix (Fin k) (Fin k) F`. -/
theorem cor20_deg_zero_counterexample (F : Type*) [CommRing F] [Nontrivial F] (n : Nat) :
    let f : NCPoly F n := 1
    f ≠ 0 ∧
    ∀ (k : Nat) (M : Fin n → Matrix (Fin k) (Fin k) F) (z : Matrix (Fin k) (Fin k) F),
      z * evalNCPolyAlg M f - evalNCPolyAlg M f * z = 0 := by
  intro f
  refine ⟨one_ne_zero, fun k M z => ?_⟩
  simp [f]

/-- **Out-of-Scope `Corollary 20` `d = k = 1` Witness (`cor20_deg_one_one_by_one_counterexample`):**
At `d = k = 1` (over commutative `1 × 1` matrices), `f = x₀` is nonzero in `NCPoly F n` (`1 ≤ n`),
yet `z * f(M) - f(M) * z = 0` for every `M : Fin n → Matrix (Fin 1) (Fin 1) F` and every
`z : Matrix (Fin 1) (Fin 1) F`. -/
theorem cor20_deg_one_one_by_one_counterexample (F : Type*) [CommRing F] [Nontrivial F]
    {n : Nat} (hn : 0 < n) :
    let f : NCPoly F n := ncX ⟨0, hn⟩
    f ≠ 0 ∧
    ∀ (M : Fin n → Matrix (Fin 1) (Fin 1) F) (z : Matrix (Fin 1) (Fin 1) F),
      z * evalNCPolyAlg M f - evalNCPolyAlg M f * z = 0 := by
  intro f
  refine ⟨?_, fun M z => ?_⟩
  · intro h0
    have hcoeff := congrArg (fun p : NCPoly F n => p.coeff (FreeMonoid.of ⟨0, hn⟩)) h0
    simp [f, ncX] at hcoeff
  · simp only [f, evalNCPolyAlg_ncX]
    ext r c
    fin_cases r; fin_cases c
    simp [Matrix.mul_apply, mul_comm]

end OutOfScopeCorollary20Witnesses

end PNP.ACDM20TraceImageTheorem

