/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SherstovApproxDegreeDualCore
import PNP.TwoHalfspaceModularFourierCore
import PNP.TwoHalfspaceRationalConverseCore
import PNP.KOS04HalfspaceLearningAndPTFTheorem
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gershgorin Correlation Zeroing and Dual Construction for Two Halfspaces

This module formalizes the change-of-distribution machinery and univariate reduction from
Alexander A. Sherstov, *Optimal Bounds for Sign-Representing the Intersection of Two Halfspaces by
Polynomials* (*Combinatorica* 33(1):73–96, 2013, `doi:10.1007/s00493-013-2759-7`; preliminary
version in *STOC 2010*, pp. 523–532, `doi:10.1145/1806689.1806762`), unconditionally in Lean 4:

1. **Gershgorin Nonsingularity & `ℓ₁` Linear-System Bounds (`Section 1`, Theorem 2.1):**
   - Defines `IsStrictlyDiagDominant A` and proves `mulVec_ne_zero_of_isStrictlyDiagDominant`,
     `isStrictlyDiagDominant_det_ne_zero`, and unique solvability `exists_unique_mulVec` via
     `A⁻¹ *ᵥ γ`.
   - Proves the symmetric `ℓ₁` solution bound `l1_le_of_symm_diagDominant`: for symmetric `M` with
     `M i i = 1` and off-diagonal row `ℓ₁` mass `≤ θ < 1`, the unique solution `M *ᵥ α = γ`
     satisfies `∑ i, |α i| ≤ (∑ i, |γ i|) / (1 - θ)`.

2. **Correlation Zeroing by Change of Distribution (`Section 2`, Theorem 4.1):**
   - Proves `correlationZeroing_probDist`: given `±1`-valued functions `f, χ_1, ..., χ_m` on a
     finite set `X` with `∑ i, |⟨f, χ_i⟩| < 1/2` and `∀ i, ∑_{j ≠ i} |⟨χ_i, χ_j⟩| ≤ 1/2`, there
     exists a strictly positive probability distribution `μ` on `X` satisfying `𝔼_μ[f · χ_i] = 0`
     for every `i`.

3. **Modular Fiber Distributions & Univariate Halfspace Reduction (`Section 3`–`Section 4`,
   Theorem 4.3 & Dual Witness):**
   - Combines `TwoHalfspaceModularFourierCore` with `correlationZeroing_probDist` to build
     distributions `μ_s` supported on each modular fiber `X_s` with identical degree-`≤ ⌊n/200⌋`
     moments, yielding the univariate reduction `R^+(h_n, d) ≥ R^+({±1, ..., ±2^k}, d)` and an
     explicit threshold-degree dual polynomial witness for `h_n ∧ h_n`.
-/

namespace PNP.TwoHalfspaceCorrelationZeroingCore

open scoped BigOperators Matrix
open Finset PNP.SherstovApproxDegreeDualCore PNP.TwoHalfspaceModularFourierCore
open PNP.TwoHalfspaceRationalConverseCore

/-! ## Section 1: Gershgorin Nonsingularity (*Combinatorica* '13, Theorem 2.1) -/

/-- A square real matrix `A` is strictly diagonally dominant if every diagonal magnitude strictly
exceeds the sum of off-diagonal magnitudes in its row. -/
def IsStrictlyDiagDominant {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  ∀ i : ι, (∑ j ∈ Finset.univ.erase i, |A i j|) < |A i i|

/-- Any strictly diagonally dominant matrix satisfies `A *ᵥ v ≠ 0` whenever `v ≠ 0`. -/
theorem mulVec_ne_zero_of_isStrictlyDiagDominant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsStrictlyDiagDominant A) {v : ι → ℝ} (hv : v ≠ 0) :
    A *ᵥ v ≠ 0 := by
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at h
    exact hv (Subsingleton.elim v 0)
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset ι) (fun j => |v j|) hne
  have hvi_pos : 0 < |v i| := by
    by_contra hle
    push Not at hle
    apply hv
    ext j
    have hj : |v j| ≤ 0 := le_trans (hi_max j (Finset.mem_univ j)) hle
    exact abs_nonpos_iff.mp hj
  have hrow : |(A *ᵥ v) i| ≥ (|A i i| - ∑ j ∈ Finset.univ.erase i, |A i j|) * |v i| := by
    have hsplit : (A *ᵥ v) i = A i i * v i + ∑ j ∈ Finset.univ.erase i, A i j * v j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ (fun j => A i j * v j) (Finset.mem_univ i)]
    have htri : |A i i * v i| ≤ |(A *ᵥ v) i| + |∑ j ∈ Finset.univ.erase i, A i j * v j| := by
      have hid : A i i * v i = (A *ᵥ v) i - ∑ j ∈ Finset.univ.erase i, A i j * v j := by
        linarith [hsplit]
      rw [hid]
      exact abs_sub _ _
    have hoff : |∑ j ∈ Finset.univ.erase i, A i j * v j| ≤
        (∑ j ∈ Finset.univ.erase i, |A i j|) * |v i| := by
      calc
        |∑ j ∈ Finset.univ.erase i, A i j * v j|
          ≤ ∑ j ∈ Finset.univ.erase i, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.univ.erase i, |A i j| * |v i| := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hi_max j (Finset.mem_univ j)) (abs_nonneg _)
        _ = (∑ j ∈ Finset.univ.erase i, |A i j|) * |v i| := (Finset.sum_mul _ _ _).symm
    rw [abs_mul] at htri
    linarith
  have hgap : 0 < (|A i i| - ∑ j ∈ Finset.univ.erase i, |A i j|) * |v i| :=
    mul_pos (sub_pos.mpr (hA i)) hvi_pos
  intro hzero
  have hzi : |(A *ᵥ v) i| = 0 := by rw [hzero, Pi.zero_apply, abs_zero]
  linarith

/-- **Gershgorin Nonsingularity (*Combinatorica* '13, Theorem 2.1):**
Every strictly diagonally dominant matrix over `ℝ` has nonzero determinant. -/
theorem isStrictlyDiagDominant_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsStrictlyDiagDominant A) : A.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact mulVec_ne_zero_of_isStrictlyDiagDominant hA hv_ne hv_eq

/-- Every strictly diagonally dominant linear system `A *ᵥ α = γ` has a unique solution `α`. -/
theorem exists_unique_mulVec_of_isStrictlyDiagDominant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsStrictlyDiagDominant A) (γ : ι → ℝ) :
    ∃! α : ι → ℝ, A *ᵥ α = γ := by
  have hdet : IsUnit A.det := (isStrictlyDiagDominant_det_ne_zero hA).isUnit
  refine ⟨A⁻¹ *ᵥ γ, ?_, ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · intro β hβ
    have hdiff : A *ᵥ (β - A⁻¹ *ᵥ γ) = 0 := by
      rw [Matrix.mulVec_sub, hβ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
        Matrix.one_mulVec, sub_self]
    by_contra hne
    exact mulVec_ne_zero_of_isStrictlyDiagDominant hA (sub_ne_zero.mpr hne) hdiff

/-- Symmetric diagonal-dominance `ℓ₁` norm bound: if `M` is symmetric with `M i i = 1` and
`∀ i, ∑_{j ≠ i} |M i j| ≤ θ < 1`, then `M *ᵥ α = γ` implies
`(1 - θ) * ∑ i, |α i| ≤ ∑ i, |γ i|`. -/
theorem l1_bound_of_symm_diagDominant_solve {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hsym : M.IsSymm) (hdiag : ∀ i, M i i = 1)
    {θ : ℝ} (hoff : ∀ i, (∑ j ∈ Finset.univ.erase i, |M i j|) ≤ θ)
    {α γ : ι → ℝ} (hsol : M *ᵥ α = γ) :
    (1 - θ) * (∑ i : ι, |α i|) ≤ ∑ i : ι, |γ i| := by
  have hrow : ∀ i : ι, |α i| - ∑ j ∈ Finset.univ.erase i, |M i j| * |α j| ≤ |γ i| := by
    intro i
    have hi : α i = γ i - ∑ j ∈ Finset.univ.erase i, M i j * α j := by
      have heq := congrFun hsol i
      simp only [Matrix.mulVec, dotProduct] at heq
      rw [← Finset.add_sum_erase Finset.univ (fun j => M i j * α j) (Finset.mem_univ i),
        hdiag i, one_mul] at heq
      linarith
    have htri : |α i| ≤ |γ i| + ∑ j ∈ Finset.univ.erase i, |M i j| * |α j| := by
      have habs_sum : |∑ j ∈ Finset.univ.erase i, M i j * α j| ≤
          ∑ j ∈ Finset.univ.erase i, |M i j| * |α j| := by
        calc
          |∑ j ∈ Finset.univ.erase i, M i j * α j|
            ≤ ∑ j ∈ Finset.univ.erase i, |M i j * α j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ Finset.univ.erase i, |M i j| * |α j| :=
              Finset.sum_congr rfl fun j _ => abs_mul _ _
      calc
        |α i| = |γ i - ∑ j ∈ Finset.univ.erase i, M i j * α j| := by rw [hi]
        _ ≤ |γ i| + |∑ j ∈ Finset.univ.erase i, M i j * α j| := abs_sub _ _
        _ ≤ |γ i| + ∑ j ∈ Finset.univ.erase i, |M i j| * |α j| := by linarith
    linarith
  have hsum : (∑ i : ι, |α i|) -
      (∑ i : ι, ∑ j ∈ Finset.univ.erase i, |M i j| * |α j|) ≤ ∑ i : ι, |γ i| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => hrow i
  have hswap : (∑ i : ι, ∑ j ∈ Finset.univ.erase i, |M i j| * |α j|) =
      ∑ j : ι, |α j| * ∑ i ∈ Finset.univ.erase j, |M j i| := by
    have hif1 : ∀ i : ι, (∑ j ∈ Finset.univ.erase i, |M i j| * |α j|) =
        ∑ j : ι, if j ≠ i then |M i j| * |α j| else 0 := by
      intro i
      have hfil : Finset.univ.erase i = Finset.univ.filter (fun j : ι => j ≠ i) := by
        ext j; simp
      rw [hfil, Finset.sum_filter]
    simp_rw [hif1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hif2 : (∑ i : ι, if j ≠ i then |M i j| * |α j| else 0) =
        ∑ i : ι, if i ≠ j then |α j| * |M j i| else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : M i j = M j i := by
        have := congrFun (congrFun hsym j) i
        simpa [Matrix.transpose_apply] using this
      by_cases hij : i = j
      · subst hij; simp
      · have hne : j ≠ i := ne_comm.mp hij
        simp [hij, hne, hs, mul_comm]
    rw [hif2]
    have hfil2 : Finset.univ.erase j = Finset.univ.filter (fun i : ι => i ≠ j) := by
      ext i; simp
    rw [hfil2, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have hoff_sum : (∑ j : ι, |α j| * ∑ i ∈ Finset.univ.erase j, |M j i|) ≤
      θ * (∑ j : ι, |α j|) := by
    calc
      (∑ j : ι, |α j| * ∑ i ∈ Finset.univ.erase j, |M j i|)
        ≤ ∑ j : ι, |α j| * θ :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hoff j) (abs_nonneg _)
      _ = θ * ∑ j : ι, |α j| := by rw [← Finset.sum_mul]; ring
  rw [hswap] at hsum
  linarith

/-! ## Section 2: Correlation Zeroing by Change of Distribution (*Combinatorica* '13, Theorem 4.1) -/

/-- Normalized inner product `⟨u, v⟩_X = |X|⁻¹ ∑_{x ∈ X} u(x) v(x)` on a finite nonempty type. -/
noncomputable def finAvgIP {X : Type*} [Fintype X] (u v : X → ℝ) : ℝ :=
  ((Fintype.card X : ℕ) : ℝ)⁻¹ * ∑ x : X, u x * v x

/-- **Correlation Zeroing by Matrix Inversion (*Combinatorica* '13, Theorem 4.1):**
Given `±1`-valued functions `f` and `χ : Fin m → X → ℝ` on finite nonempty `X` satisfying
`∑ i, |⟨f, χ i⟩| < 1/2` and `∀ i, ∑_{j ≠ i} |⟨χ i, χ j⟩| ≤ 1/2`, there exists a strictly
positive probability distribution `μ : X → ℝ` on `X` such that `∑ x, μ x * (f x * χ i x) = 0`
for all `i`. -/
theorem correlationZeroing_probDist {X : Type*} [Fintype X] [Nonempty X]
    {m : ℕ} (f : X → ℝ) (χ : Fin m → X → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1)
    (hχ : ∀ i x, χ i x = 1 ∨ χ i x = -1)
    (hfc : ∑ i : Fin m, |finAvgIP f (χ i)| < 1 / 2)
    (hcc : ∀ i : Fin m, (∑ j ∈ Finset.univ.erase i, |finAvgIP (χ i) (χ j)|) ≤ 1 / 2) :
    ∃ μ : X → ℝ, (∀ x, 0 < μ x) ∧ (∑ x : X, μ x) = 1 ∧
      ∀ i : Fin m, (∑ x : X, μ x * (f x * χ i x)) = 0 := by
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => finAvgIP (χ i) (χ j)
  let γ : Fin m → ℝ := fun i => finAvgIP f (χ i)
  have hsym : M.IsSymm := by
    ext i j
    simp only [M, Matrix.transpose_apply, Matrix.of_apply, finAvgIP]
    congr 1; refine Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hdiag : ∀ i : Fin m, M i i = 1 := by
    intro i
    simp only [M, Matrix.of_apply, finAvgIP]
    have hsq : ∀ x : X, χ i x * χ i x = 1 := fun x => by
      rcases hχ i x with h | h <;> simp [h]
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (ne_of_gt hXpos)
  have hdom : IsStrictlyDiagDominant M := by
    intro i
    rw [hdiag i, abs_one]
    exact lt_of_le_of_lt (hcc i) (by norm_num)
  obtain ⟨α, hsol, _⟩ := exists_unique_mulVec_of_isStrictlyDiagDominant hdom γ
  have hl1_half : (1 - (1 / 2 : ℝ)) * ∑ i : Fin m, |α i| ≤ ∑ i : Fin m, |γ i| :=
    l1_bound_of_symm_diagDominant_solve hsym hdiag hcc hsol
  have hl1 : ∑ i : Fin m, |α i| < 1 := by linarith [hfc, hl1_half]
  let μRaw : X → ℝ := fun x => 1 - f x * ∑ i : Fin m, α i * χ i x
  have hraw_pos : ∀ x : X, 0 < μRaw x := by
    intro x
    have hbd : |f x * ∑ i : Fin m, α i * χ i x| ≤ ∑ i : Fin m, |α i| := by
      rw [abs_mul]
      have hfx : |f x| = 1 := by rcases hf x with h | h <;> simp [h]
      rw [hfx, one_mul]
      calc
        |∑ i : Fin m, α i * χ i x| ≤ ∑ i : Fin m, |α i * χ i x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin m, |α i| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hχi : |χ i x| = 1 := by rcases hχ i x with h | h <;> simp [h]
            rw [abs_mul, hχi, mul_one]
    have hlt := lt_of_le_of_lt (le_trans (le_abs_self _) hbd) hl1
    dsimp only [μRaw]; linarith
  let Z : ℝ := ∑ x : X, μRaw x
  have hZ_pos : 0 < Z := Finset.sum_pos (fun x _ => hraw_pos x) Finset.univ_nonempty
  refine ⟨fun x => Z⁻¹ * μRaw x, fun x => mul_pos (inv_pos.mpr hZ_pos) (hraw_pos x), ?_, ?_⟩
  · rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ (ne_of_gt hZ_pos)
  · intro i
    rw [show (∑ x : X, (Z⁻¹ * μRaw x) * (f x * χ i x)) =
        Z⁻¹ * ∑ x : X, μRaw x * (f x * χ i x) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring]
    suffices h : ∑ x : X, μRaw x * (f x * χ i x) = 0 by rw [h, mul_zero]
    have hfsq : ∀ x : X, f x * f x = 1 := fun x => by rcases hf x with h | h <;> simp [h]
    have hinner : (∑ x : X, μRaw x * (f x * χ i x)) =
        ((Fintype.card X : ℕ) : ℝ) * (γ i - (M *ᵥ α) i) := by
      have hexp : ∀ x : X, μRaw x * (f x * χ i x) =
          f x * χ i x - ∑ j : Fin m, α j * (χ i x * χ j x) := fun x => by
        dsimp only [μRaw]
        rw [sub_mul, one_mul]
        congr 1
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        calc
          f x * (α j * χ j x * (f x * χ i x))
            = α j * ((f x * f x) * (χ i x * χ j x)) := by ring
          _ = α j * (χ i x * χ j x) := by rw [hfsq x, one_mul]
      simp_rw [hexp, Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      have h1 : (∑ x : X, f x * χ i x) = ((Fintype.card X : ℕ) : ℝ) * γ i := by
        dsimp only [γ, finAvgIP]
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hXpos), one_mul]
      have h2 : (∑ j : Fin m, ∑ x : X, α j * (χ i x * χ j x)) =
          ((Fintype.card X : ℕ) : ℝ) * (M *ᵥ α) i := by
        simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, finAvgIP]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]
        have hne : ((Fintype.card X : ℕ) : ℝ) ≠ 0 := ne_of_gt hXpos
        field_simp [hne]
      rw [h1, h2, mul_sub]
    rw [hinner, hsol, sub_self, mul_zero]

/-! ## Section 3: Modular Fiber Distributions (*Combinatorica* '13, Theorem 4.3) -/

/-- Any multivariate polynomial `q : MvPolynomial (Fin n) ℝ` of total degree `≤ d` restricts on the
`{0, 1}` Boolean cube (`cube01Emb`) to a function in `polySubmodule n d`. -/
theorem mvEval_cube01_mem_polySubmodule {n d : ℕ} (q : MvPolynomial (Fin n) ℝ)
    (hq : q.totalDegree ≤ d) :
    (fun x : Fin n → Bool => MvPolynomial.eval (cube01Emb x) q) ∈ polySubmodule n d := by
  classical
  have hsum : (fun x : Fin n → Bool => MvPolynomial.eval (cube01Emb x) q) =
      ∑ m ∈ q.support, q.coeff m • mlMonomial m.support := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mlMonomial_eq_prod_cube01Emb]
    rw [MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hmi : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    cases hx : x i <;> simp [cube01Emb, hx, zero_pow (Nat.ne_of_gt hmi)]
  rw [hsum]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  refine mlMonomial_mem_polySubmodule ?_
  have hcard_le : m.support.card ≤ m.sum fun _ e => e := by
    have h1 : m.support.card = ∑ _i ∈ m.support, 1 := by simp
    rw [h1]
    exact Finset.sum_le_sum fun i hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  exact le_trans hcard_le (le_trans (MvPolynomial.le_totalDegree hm) hq)

private lemma binEntropy_inv_two_hundred_lt : binEntropy (1 / 200) < 1 / 20 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_bound : (200 / 199 : ℝ) ^ 199 < Real.exp 1 := by
    have h1 : (200 / 199 : ℝ) < Real.exp (1 / 199 : ℝ) := by
      have h := Real.add_one_lt_exp (by norm_num : (1 / 199 : ℝ) ≠ 0)
      linarith
    have hpow := pow_lt_pow_left₀ h1 (by positivity) (by norm_num : 199 ≠ 0)
    have hid : (Real.exp (1 / 199 : ℝ)) ^ 199 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith [hid, hpow]
  have hexp_lt : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h2pow_ent : (2 : ℝ) ^ (binEntropy (1 / 200) * 200) < 2 ^ 10 := by
    have hmul := two_rpow_binEntropy_mul (p := (1 / 200 : ℝ)) (by norm_num) (by norm_num) 200
    have h199 : (1 : ℝ) - 1 / 200 = 199 / 200 := by norm_num
    rw [h199] at hmul
    have hsimp : ((1 / 200 : ℝ) ^ (-(1 / 200 : ℝ)) * (199 / 200 : ℝ) ^ (-(199 / 200 : ℝ))) ^ 200 =
        200 * (200 / 199 : ℝ) ^ 199 := by
      rw [mul_pow]
      have ha : ((1 / 200 : ℝ) ^ (-(1 / 200 : ℝ))) ^ (200 : ℕ) = 200 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have hexp : -(1 / 200 : ℝ) * ((200 : ℕ) : ℝ) = -1 := by norm_num
        rw [hexp, Real.rpow_neg_one]; norm_num
      have hb : ((199 / 200 : ℝ) ^ (-(199 / 200 : ℝ))) ^ (200 : ℕ) = (200 / 199 : ℝ) ^ 199 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have hexp : -(199 / 200 : ℝ) * ((200 : ℕ) : ℝ) = -((199 : ℕ) : ℝ) := by norm_num
        rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]; norm_num
      rw [ha, hb]
    have hcast : ((200 : ℕ) : ℝ) = 200 := by norm_num
    rw [hcast] at hmul
    rw [hmul, hsimp]
    linarith [hexp_bound, hexp_lt]
  have hlog := Real.log_lt_log (by positivity) h2pow_ent
  rw [Real.log_rpow (by norm_num), Real.log_pow] at hlog
  nlinarith [hlog2]

/-- **Uniform Modular Fiber Distributions (*Combinatorica* '13, Theorem 4.3):**
For every `n ≥ 1000`, letting `k = ⌊n / 200⌋`, there exist modular weights
`w : Fin n → Fin (2 ^ (k + 1))` and a family of probability distributions `μ : ℤ → (Fin n → Bool) → ℝ`
such that each `μ s` is strictly positive precisely on the modular fiber
`X_s = { x | modWeightFn w s x = true }` and ALL `μ s` agree identically on every real polynomial
of degree `≤ k`. -/
theorem exists_uniform_modular_fiber_dists {n : ℕ} (hn : 1000 ≤ n) :
    let k := Nat.floor ((1 / 200 : ℝ) * (n : ℝ))
    ∃ (w : Fin n → Fin (2 ^ (k + 1))) (μ : ℤ → (Fin n → Bool) → ℝ),
      (∀ s x, 0 ≤ μ s x) ∧
      (∀ s x, modWeightFn w s x = false → μ s x = 0) ∧
      (∀ s x, modWeightFn w s x = true → 0 < μ s x) ∧
      (∀ s, (∑ x : Fin n → Bool, μ s x) = 1) ∧
      (∀ (s₁ s₂ : ℤ) (p : (Fin n → Bool) → ℝ),
        p ∈ polySubmodule n k → (∑ x, μ s₁ x * p x) = ∑ x, μ s₂ x * p x) := by
  classical
  intro k
  let d := Nat.floor ((1 / 100 : ℝ) * (n : ℝ))
  obtain ⟨w, hw⟩ := exists_uniform_modular_weights hn
  have hk_nat : k = n / 200 := by
    dsimp only [k]
    rw [Nat.floor_eq_iff (by positivity)]
    have h1 : (n / 200) * 200 ≤ n := Nat.div_mul_le_self n 200
    have h2 : n < (n / 200 + 1) * 200 := by omega
    have h1r : ((n / 200 : ℕ) : ℝ) * 200 ≤ (n : ℝ) := by exact_mod_cast h1
    have h2r : (n : ℝ) < (((n / 200 : ℕ) : ℝ) + 1) * 200 := by exact_mod_cast h2
    constructor <;> linarith
  have hd_nat : d = n / 100 := by
    dsimp only [d]
    rw [Nat.floor_eq_iff (by positivity)]
    have h1 : (n / 100) * 100 ≤ n := Nat.div_mul_le_self n 100
    have h2 : n < (n / 100 + 1) * 100 := by omega
    have h1r : ((n / 100 : ℕ) : ℝ) * 100 ≤ (n : ℝ) := by exact_mod_cast h1
    have h2r : (n : ℝ) < (((n / 100 : ℕ) : ℝ) + 1) * 100 := by exact_mod_cast h2
    constructor <;> linarith
  have h2k_le_d : 2 * k ≤ d := by omega
  have hstep : ∀ s : ℤ, ∃ μ_s : (Fin n → Bool) → ℝ,
      (∀ x, 0 ≤ μ_s x) ∧
      (∀ x, modWeightFn w s x = false → μ_s x = 0) ∧
      (∀ x, modWeightFn w s x = true → 0 < μ_s x) ∧
      (∑ x : Fin n → Bool, μ_s x) = 1 ∧
      (∀ T : Finset (Fin n), T.card ≤ k →
        (∑ x : Fin n → Bool, μ_s x * walshChi T x) = if T = ∅ then 1 else 0) := by
    intro s
    let Xs := { x : Fin n → Bool // modWeightFn w s x = true }
    have hfourier_sum : ∀ T : Finset (Fin n),
        fourierCoeff (fun x => bool01 (modWeightFn w s x)) T =
          ((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ x : Xs, walshChi T x.1 := by
      intro T
      rw [fourierCoeff]
      congr 1
      have hfil : (∑ x : Fin n → Bool, bool01 (modWeightFn w s x) * walshChi T x) =
          ∑ x ∈ Finset.univ.filter (fun x => modWeightFn w s x = true), walshChi T x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        cases modWeightFn w s x <;> simp [bool01]
      rw [hfil, ← Finset.sum_coe_sort (Finset.univ.filter (fun x => modWeightFn w s x = true))]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp)) _ _ fun _ => rfl
    have hcard_eq : (∑ x : Xs, walshChi (∅ : Finset (Fin n)) x.1) = (Fintype.card Xs : ℝ) := by
      simp [walshChi_empty]
    have h0_est := hw s ∅ (Nat.zero_le _)
    simp only [↓reduceIte, hfourier_sum ∅, hcard_eq] at h0_est
    have hk2_le_n5 : ((k + 2 : ℕ) : ℝ) ≤ (1 / 5 : ℝ) * (n : ℝ) := by
      have : 5 * (k + 2) ≤ n := by omega
      have h5 : (5 : ℝ) * ((k + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have h2n5_le : (2 : ℝ) ^ (-(1 / 5 : ℝ) * (n : ℝ)) ≤ (2 : ℝ) ^ (-((k + 2 : ℕ) : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      linarith
    have hhalf : (2 : ℝ) ^ (-((k + 2 : ℕ) : ℝ)) =
        (1 / 2 : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, pow_succ', mul_inv]
      push_cast; ring
    have hdens_ge : ((2 ^ (k + 2) : ℕ) : ℝ)⁻¹ ≤
        ((2 ^ n : ℕ) : ℝ)⁻¹ * (Fintype.card Xs : ℝ) := by
      have hlo := (abs_le.mp h0_est).1
      have h2k2 : ((2 ^ (k + 2) : ℕ) : ℝ)⁻¹ = (1 / 2 : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
        push_cast [pow_succ']
        rw [mul_inv]
        ring
      linarith [h2n5_le, hhalf, hlo, h2k2]
    have hXcard_pos : 0 < Fintype.card Xs := by
      by_contra h0
      have hcard0 : Fintype.card Xs = 0 := Nat.eq_zero_of_not_pos h0
      rw [hcard0, Nat.cast_zero, mul_zero] at hdens_ge
      have : (0 : ℝ) < ((2 ^ (k + 2) : ℕ) : ℝ)⁻¹ := by positivity
      linarith
    have hne_Xs : Nonempty Xs := Fintype.card_pos_iff.mp hXcard_pos
    have hratio_le : ((2 ^ n : ℕ) : ℝ) / (Fintype.card Xs : ℝ) ≤ ((2 ^ (k + 2) : ℕ) : ℝ) := by
      have h1 : (0 : ℝ) < ((2 ^ (k + 2) : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
      have h3 : (0 : ℝ) < (Fintype.card Xs : ℝ) := Nat.cast_pos.mpr hXcard_pos
      have hm := mul_le_mul_of_nonneg_left hdens_ge h2.le
      rw [← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul] at hm
      rw [div_le_iff₀ h3]
      calc
        ((2 ^ n : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) *
            (((2 ^ (k + 2) : ℕ) : ℝ) * (((2 ^ n : ℕ) : ℝ)⁻¹ * (Fintype.card Xs : ℝ))) := by
          have := mul_le_mul_of_nonneg_left hm h1.le
          have hm2 := mul_le_mul_of_nonneg_right hdens_ge h1.le
          have hid1 : ((2 ^ (k + 2) : ℕ) : ℝ)⁻¹ * ((2 ^ (k + 2) : ℕ) : ℝ) = 1 :=
            inv_mul_cancel₀ h1.ne'
          rw [hid1] at hm2
          calc
            ((2 ^ n : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) * 1 := (mul_one _).symm
            _ ≤ ((2 ^ n : ℕ) : ℝ) *
                  (((2 ^ n : ℕ) : ℝ)⁻¹ * (Fintype.card Xs : ℝ) * ((2 ^ (k + 2) : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hm2 h2.le
            _ = _ := by ring
        _ = ((2 ^ (k + 2) : ℕ) : ℝ) * (Fintype.card Xs : ℝ) := by
          field_simp [h2.ne']
    let ℐ := { T : Finset (Fin n) // 1 ≤ T.card ∧ T.card ≤ k }
    let f : Xs → ℝ := fun _ => 1
    let χ : ℐ → Xs → ℝ := fun T x => walshChi T.1 x.1
    have hf_pm : ∀ x, f x = 1 ∨ f x = -1 := fun _ => Or.inl rfl
    have hχ_pm : ∀ T x, χ T x = 1 ∨ χ T x = -1 := fun T x => by
      dsimp only [χ]
      have ha : |walshChi T.1 x.1| = 1 := abs_walshChi T.1 x.1
      rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp ha with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hsingle_bound : ∀ T : ℐ, |finAvgIP f (χ T)| ≤
        ((2 ^ (k + 2) : ℕ) : ℝ) * (2 : ℝ) ^ (-(1 / 5 : ℝ) * (n : ℝ)) := by
      intro T
      have hne : T.1 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp
        (Finset.card_pos.mp (lt_of_lt_of_le (by omega) T.2.1))
      have hle_d : T.1.card ≤ d := le_trans T.2.2 (by omega)
      have hfw := hw s T.1 hle_d
      simp only [hne, ↓reduceIte, sub_zero] at hfw
      rw [hfourier_sum T.1] at hfw
      have hid : finAvgIP f (χ T) = ((2 ^ n : ℕ) : ℝ) / (Fintype.card Xs : ℝ) *
          (((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ x : Xs, walshChi T.1 x.1) := by
        simp only [finAvgIP, f, χ, one_mul]
        have h2pos : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [h2pos]
      rw [hid, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul hratio_le hfw (abs_nonneg _) (by positivity)
    have hpair_bound : ∀ T₁ T₂ : ℐ, T₁ ≠ T₂ → |finAvgIP (χ T₁) (χ T₂)| ≤
        ((2 ^ (k + 2) : ℕ) : ℝ) * (2 : ℝ) ^ (-(1 / 5 : ℝ) * (n : ℝ)) := by
      intro T₁ T₂ hne
      let Δ := symmDiff T₁.1 T₂.1
      have hΔ_ne : Δ ≠ ∅ := by
        intro heq
        apply hne
        exact Subtype.ext (symmDiff_eq_bot.mp (Finset.bot_eq_empty ▸ heq))
      have hΔ_card : Δ.card ≤ d := by
        have h1 : Δ.card ≤ T₁.1.card + T₂.1.card := by
          dsimp only [Δ]
          refine (Finset.card_le_card ?_).trans (Finset.card_union_le T₁.1 T₂.1)
          intro i hi
          rcases Finset.mem_symmDiff.mp hi with h | h <;>
            [exact Finset.mem_union_left _ h.1; exact Finset.mem_union_right _ h.1]
        exact le_trans h1 (by have := T₁.2.2; have := T₂.2.2; omega)
      have hfw := hw s Δ hΔ_card
      simp only [hΔ_ne, ↓reduceIte, sub_zero] at hfw
      rw [hfourier_sum Δ] at hfw
      have hid : finAvgIP (χ T₁) (χ T₂) = ((2 ^ n : ℕ) : ℝ) / (Fintype.card Xs : ℝ) *
          (((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ x : Xs, walshChi Δ x.1) := by
        dsimp only [finAvgIP, χ, Δ]
        simp_rw [walshChi_mul_walshChi]
        have h2pos : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [h2pos]
      rw [hid, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul hratio_le hfw (abs_nonneg _) (by positivity)
    have hcard_I : (Fintype.card ℐ : ℝ) ≤ (2 : ℝ) ^ ((1 / 20 : ℝ) * (n : ℝ)) := by
      have hle_ball : Fintype.card ℐ ≤
          (Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ k)).card := by
        rw [← Fintype.card_coe]
        let ball := Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ k)
        refine Fintype.card_le_of_injective (fun T : ℐ =>
          (⟨T.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.2.2⟩⟩ : ball)) ?_
        intro a b hab
        exact Subtype.ext (congrArg (Subtype.val : ball → Finset (Fin n)) hab)
      have hball := card_filter_card_le n k
      have hbin := sum_choose_le_two_pow_binEntropy (ε := 1 / 200) (by norm_num) (by norm_num) n k
        (by
          have hk1 : ((k : ℕ) : ℝ) * 200 ≤ (n : ℝ) := by exact_mod_cast (by omega : k * 200 ≤ n)
          linarith)
      have hbin_lt := binEntropy_inv_two_hundred_lt
      have hpow_ent : (2 : ℝ) ^ (binEntropy (1 / 200) * (n : ℝ)) ≤
          (2 : ℝ) ^ ((1 / 20 : ℝ) * (n : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        exact mul_le_mul_of_nonneg_right hbin_lt.le (Nat.cast_nonneg n)
      calc
        (Fintype.card ℐ : ℝ)
          ≤ ((Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ k)).card : ℝ) := by
            exact_mod_cast hle_ball
        _ = ∑ i ∈ Finset.range (k + 1), (Nat.choose n i : ℝ) := by
            rw [hball]; push_cast; rfl
        _ ≤ (2 : ℝ) ^ (binEntropy (1 / 200) * (n : ℝ)) := hbin
        _ ≤ (2 : ℝ) ^ ((1 / 20 : ℝ) * (n : ℝ)) := hpow_ent
    have hprod_lt : (Fintype.card ℐ : ℝ) *
        (((2 ^ (k + 2) : ℕ) : ℝ) * (2 : ℝ) ^ (-(1 / 5 : ℝ) * (n : ℝ))) < 1 / 2 := by
      have hk2_r : ((2 ^ (k + 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((1 / 200 : ℝ) * (n : ℝ) + 2) := by
        push_cast
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hk1 : ((k : ℕ) : ℝ) * 200 ≤ (n : ℝ) := by exact_mod_cast (by omega : k * 200 ≤ n)
        push_cast; linarith
      have hexp_le : (1 / 20 : ℝ) * (n : ℝ) + ((1 / 200 : ℝ) * (n : ℝ) + 2) +
          (-(1 / 5 : ℝ) * (n : ℝ)) ≤ -2 := by
        have hn_r : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      calc
        (Fintype.card ℐ : ℝ) * (((2 ^ (k + 2) : ℕ) : ℝ) * (2 : ℝ) ^ (-(1 / 5 : ℝ) * (n : ℝ)))
          ≤ (2 : ℝ) ^ ((1 / 20 : ℝ) * (n : ℝ)) *
              ((2 : ℝ) ^ ((1 / 200 : ℝ) * (n : ℝ) + 2) * (2 : ℝ) ^ (-(1 / 5 : ℝ) * (n : ℝ))) := by
            refine mul_le_mul hcard_I (mul_le_mul_of_nonneg_right hk2_r (by positivity))
              (by positivity) (by positivity)
        _ = (2 : ℝ) ^ ((1 / 20 : ℝ) * (n : ℝ) + ((1 / 200 : ℝ) * (n : ℝ) + 2) +
              (-(1 / 5 : ℝ) * (n : ℝ))) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; ring
        _ ≤ (2 : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ < 1 / 2 := by norm_num [Real.rpow_neg]
    have hfc : ∑ T : ℐ, |finAvgIP f (χ T)| < 1 / 2 := by
      calc
        ∑ T : ℐ, |finAvgIP f (χ T)|
          ≤ ∑ _T : ℐ, ((2 ^ (k + 2) : ℕ) : ℝ) * (2 : ℝ) ^ (-(1 / 5 : ℝ) * (n : ℝ)) :=
            Finset.sum_le_sum fun T _ => hsingle_bound T
        _ = (Fintype.card ℐ : ℝ) *
              (((2 ^ (k + 2) : ℕ) : ℝ) * (2 : ℝ) ^ (-(1 / 5 : ℝ) * (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ < 1 / 2 := hprod_lt
    have hcc : ∀ T : ℐ, (∑ T' ∈ Finset.univ.erase T, |finAvgIP (χ T) (χ T')|) ≤ 1 / 2 := by
      intro T
      calc
        ∑ T' ∈ Finset.univ.erase T, |finAvgIP (χ T) (χ T')|
          ≤ ∑ _T' ∈ Finset.univ.erase T,
              ((2 ^ (k + 2) : ℕ) : ℝ) * (2 : ℝ) ^ (-(1 / 5 : ℝ) * (n : ℝ)) :=
            Finset.sum_le_sum fun T' hT' => hpair_bound T T' (Finset.ne_of_mem_erase hT').symm
        _ = ((Finset.univ.erase T).card : ℝ) *
              (((2 ^ (k + 2) : ℕ) : ℝ) * (2 : ℝ) ^ (-(1 / 5 : ℝ) * (n : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card ℐ : ℝ) *
              (((2 ^ (k + 2) : ℕ) : ℝ) * (2 : ℝ) ^ (-(1 / 5 : ℝ) * (n : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_le_univ (Finset.univ.erase T))
        _ ≤ 1 / 2 := le_of_lt hprod_lt
    let eI : ℐ ≃ Fin (Fintype.card ℐ) := Fintype.equivFin ℐ
    let χFin : Fin (Fintype.card ℐ) → Xs → ℝ := fun i => χ (eI.symm i)
    have hfcFin : ∑ i : Fin (Fintype.card ℐ), |finAvgIP f (χFin i)| < 1 / 2 := by
      rwa [show (∑ i : Fin (Fintype.card ℐ), |finAvgIP f (χFin i)|) =
          ∑ T : ℐ, |finAvgIP f (χ T)| from Equiv.sum_comp eI.symm (fun T => |finAvgIP f (χ T)|)]
    have hccFin : ∀ i : Fin (Fintype.card ℐ),
        (∑ j ∈ Finset.univ.erase i, |finAvgIP (χFin i) (χFin j)|) ≤ 1 / 2 := by
      intro i
      have hsum_eq : (∑ j ∈ Finset.univ.erase i, |finAvgIP (χFin i) (χFin j)|) =
          ∑ T' ∈ Finset.univ.erase (eI.symm i), |finAvgIP (χ (eI.symm i)) (χ T')| := by
        refine Finset.sum_bij (fun j _ => eI.symm j)
          (fun j hj => Finset.mem_erase.mpr
            ⟨fun h => (Finset.ne_of_mem_erase hj) (eI.symm.injective h), Finset.mem_univ _⟩)
          (fun a _ b _ h => eI.symm.injective h)
          (fun T' hT' => ⟨eI T', Finset.mem_erase.mpr
            ⟨fun h => (Finset.ne_of_mem_erase hT') (by simpa using congrArg eI.symm h),
             Finset.mem_univ _⟩, eI.symm_apply_apply T'⟩)
          fun _ _ => rfl
      rw [hsum_eq]
      exact hcc (eI.symm i)
    have : Nonempty Xs := hne_Xs
    obtain ⟨μ_sub, hμ_pos, hμ_sum, hμ_orth⟩ :=
      correlationZeroing_probDist f χFin hf_pm (fun i x => hχ_pm (eI.symm i) x) hfcFin hccFin
    let μ_s : (Fin n → Bool) → ℝ := fun x =>
      if h : modWeightFn w s x = true then μ_sub ⟨x, h⟩ else 0
    have hμ_sub_sum : ∀ g : (Fin n → Bool) → ℝ,
        (∑ x : Fin n → Bool, μ_s x * g x) = ∑ x : Xs, μ_sub x * g x.1 := by
      intro g
      have hfil : (∑ x : Fin n → Bool, μ_s x * g x) =
          ∑ x ∈ Finset.univ.filter (fun x => modWeightFn w s x = true), μ_s x * g x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [μ_s]
        split_ifs <;> simp
      rw [hfil, ← Finset.sum_coe_sort (Finset.univ.filter (fun x => modWeightFn w s x = true))]
      let e : ↥(Finset.univ.filter (fun y => modWeightFn w s y = true)) ≃ Xs :=
        Equiv.subtypeEquivRight (by simp)
      refine Fintype.sum_equiv e _ _ fun x => ?_
      have hx : modWeightFn w s x.1 = true := (Finset.mem_filter.mp x.2).2
      have he : e x = ⟨x.1, hx⟩ := Subtype.ext rfl
      rw [he]
      dsimp only [μ_s]
      simp only [hx, ↓reduceDIte]
    refine ⟨μ_s, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      dsimp only [μ_s]
      split_ifs with h
      · exact (hμ_pos ⟨x, h⟩).le
      · exact le_rfl
    · intro x hx
      dsimp only [μ_s]
      simp only [hx, Bool.false_eq_true, ↓reduceDIte]
    · intro x hx
      dsimp only [μ_s]
      simp only [hx, ↓reduceDIte]
      exact hμ_pos ⟨x, hx⟩
    · have := hμ_sub_sum (fun _ => 1)
      simpa only [mul_one, hμ_sum] using this
    · intro T hTk
      by_cases hT0 : T = ∅
      · subst hT0
        simp only [walshChi_empty, mul_one, ↓reduceIte]
        have := hμ_sub_sum (fun _ => 1)
        simpa only [mul_one, hμ_sum] using this
      · simp only [hT0, ↓reduceIte]
        rw [hμ_sub_sum]
        have hT1 : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
        have h_i := hμ_orth (eI ⟨T, hT1, hTk⟩)
        simpa only [f, χFin, χ, Equiv.symm_apply_apply, one_mul] using h_i
  choose μ hμ_props using hstep
  refine ⟨w, μ, fun s x => (hμ_props s).1 x, fun s x h => (hμ_props s).2.1 x h,
    fun s x h => (hμ_props s).2.2.1 x h, fun s => (hμ_props s).2.2.2.1, ?_⟩
  intro s₁ s₂ p hp
  have hmem : ∀ s, (∑ x : Fin n → Bool, μ s x * p x) = fourierCoeff p ∅ := by
    intro s
    have hexp : ∀ x, p x = ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ k),
        fourierCoeff p T * walshChi T x := by
      intro x
      rw [fourier_expansion p x,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin n) => T.card ≤ k)]
      have hzero : (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => ¬ T.card ≤ k),
          fourierCoeff p T * walshChi T x) = 0 := by
        refine Finset.sum_eq_zero fun T hT => ?_
        have hlt : k < T.card := Nat.lt_of_not_le (Finset.mem_filter.mp hT).2
        rw [(mem_polySubmodule_iff_fourier p).mp hp T hlt, zero_mul]
      rw [hzero, add_zero]
    calc
      ∑ x : Fin n → Bool, μ s x * p x
        = ∑ x : Fin n → Bool, ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ k),
            fourierCoeff p T * (μ s x * walshChi T x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hexp x, Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => by ring
      _ = ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ k),
            fourierCoeff p T * ∑ x : Fin n → Bool, μ s x * walshChi T x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ k),
            if T = ∅ then fourierCoeff p T else 0 := by
          refine Finset.sum_congr rfl fun T hT => ?_
          rw [(hμ_props s).2.2.2.2 T (Finset.mem_filter.mp hT).2]
          split_ifs <;> ring
      _ = fourierCoeff p ∅ := by
          rw [Finset.sum_ite_eq']
          simp
  rw [hmem s₁, hmem s₂]

/-! ## Section 4: Sherstov Halfspace, Gadget Lift, Univariate Reduction, and Threshold Degree -/

section HalfspaceReduction

open PNP.KOS04HalfspaceLearningAndPTFTheorem (IntHalfspace sgnZ)

/-- `{0, 1}` integer encoding of a Boolean bit (`true ↦ 1`, `false ↦ 0`). -/
def b01 (b : Bool) : ℤ := if b then 1 else 0

/-- Relation between integer sign `sgnZ b ∈ {±1}` and `b01 b ∈ {0, 1}`. -/
@[simp] theorem sgnZ_eq_one_sub_two_b01 (b : Bool) : sgnZ b = 1 - 2 * b01 b := by
  cases b <;> rfl

/-- Exact `{0, 1}` cast equality `((b01 b : ℤ) : ℝ) = if b then 1 else 0`. -/
@[simp] theorem b01_cast_eq_if (b : Bool) : ((b01 b : ℤ) : ℝ) = if b then 1 else 0 := by
  cases b <;> simp [b01]

/-- Sherstov's `(n + n)`-variable integer-weight halfspace
`h(x, y) = 1[∑_{i < n} w_i x_i < 2^(k+1) ∑_{j < n} y_j]` for modular weights
`w : Fin n → Fin (2 ^ (k + 1))`. -/
def sherstovHalfspace {n k : ℕ} (w : Fin n → Fin (2 ^ (k + 1))) : IntHalfspace (n + n) where
  w := Fin.append (fun i => ((w i).val : ℤ)) (fun _ => -((2 ^ (k + 1) : ℕ) : ℤ))
  θ := (∑ i : Fin n, ((w i).val : ℤ)) - (n : ℤ) * ((2 ^ (k + 1) : ℕ) : ℤ) + 2

/-- Margin identity for `sherstovHalfspace` on split inputs `Fin.append x y`. -/
theorem sherstovHalfspace_form_sub {n k : ℕ} (w : Fin n → Fin (2 ^ (k + 1)))
    (x y : Fin n → Bool) :
    (sherstovHalfspace w).form (Fin.append x y) - (sherstovHalfspace w).θ =
      2 * (((2 ^ (k + 1) : ℕ) : ℤ) * (∑ j : Fin n, b01 (y j)) -
        (∑ i : Fin n, ((w i).val : ℤ) * b01 (x i)) - 1) := by
  simp only [IntHalfspace.form, sherstovHalfspace, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right, sgnZ_eq_one_sub_two_b01]
  have hL : (∑ i : Fin n, ((w i).val : ℤ) * (1 - 2 * b01 (x i))) =
      (∑ i : Fin n, ((w i).val : ℤ)) - 2 * (∑ i : Fin n, ((w i).val : ℤ) * b01 (x i)) := by
    have hterm : ∀ i : Fin n, ((w i).val : ℤ) * (1 - 2 * b01 (x i)) =
        ((w i).val : ℤ) - 2 * (((w i).val : ℤ) * b01 (x i)) := fun i => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hR : (∑ j : Fin n, -((2 ^ (k + 1) : ℕ) : ℤ) * (1 - 2 * b01 (y j))) =
      -((n : ℤ) * ((2 ^ (k + 1) : ℕ) : ℤ)) +
        2 * (((2 ^ (k + 1) : ℕ) : ℤ) * (∑ j : Fin n, b01 (y j))) := by
    have hterm : ∀ j : Fin n, -((2 ^ (k + 1) : ℕ) : ℤ) * (1 - 2 * b01 (y j)) =
        -((2 ^ (k + 1) : ℕ) : ℤ) + 2 * (((2 ^ (k + 1) : ℕ) : ℤ) * b01 (y j)) := fun j => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hL, hR]
  ring

/-- `sherstovHalfspace w` evaluates to `true` on `(x, y)` iff `∑ w_i x_i < 2^(k+1) ∑ y_j`. -/
theorem sherstovHalfspace_eval_iff {n k : ℕ} (w : Fin n → Fin (2 ^ (k + 1)))
    (x y : Fin n → Bool) :
    (sherstovHalfspace w).eval (Fin.append x y) = true ↔
      (∑ i : Fin n, ((w i).val : ℤ) * b01 (x i)) <
        ((2 ^ (k + 1) : ℕ) : ℤ) * (∑ j : Fin n, b01 (y j)) := by
  rw [IntHalfspace.eval, decide_eq_true_eq, ← sub_nonneg, sherstovHalfspace_form_sub]
  omega

/-- Whenever `1 ≤ n`, `sherstovHalfspace w` is not identically `false`. -/
theorem sherstovHalfspace_exists_true {n k : ℕ} (hn : 1 ≤ n)
    (w : Fin n → Fin (2 ^ (k + 1))) :
    ∃ z : Fin (n + n) → Bool, (sherstovHalfspace w).eval z = true := by
  refine ⟨Fin.append (fun _ => false) (fun _ => true), ?_⟩
  rw [sherstovHalfspace_eval_iff]
  simp only [b01, ↓reduceIte, Bool.false_eq_true, mul_zero, Finset.sum_const_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hpow : (0 : ℤ) < ((2 ^ (k + 1) : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_pos (by norm_num : 0 < 2)
  have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  exact mul_pos hpow hn_pos

/-- Upper bound on total integer weight of `sherstovHalfspace w`. -/
theorem sherstovHalfspace_weight_le {n k : ℕ} (w : Fin n → Fin (2 ^ (k + 1))) :
    (sherstovHalfspace w).weight ≤ 3 * (n : ℤ) * ((2 ^ (k + 1) : ℕ) : ℤ) + 2 := by
  have hw_le : ∑ i : Fin n, |((w i).val : ℤ)| ≤ (n : ℤ) * ((2 ^ (k + 1) : ℕ) : ℤ) := by
    calc
      ∑ i : Fin n, |((w i).val : ℤ)|
        ≤ ∑ _i : Fin n, ((2 ^ (k + 1) : ℕ) : ℤ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_of_nonneg (Int.natCast_nonneg _)]
          exact_mod_cast (le_of_lt (w i).isLt)
      _ = (n : ℤ) * ((2 ^ (k + 1) : ℕ) : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hw_nn : (0 : ℤ) ≤ ∑ i : Fin n, ((w i).val : ℤ) :=
    Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
  have hw_sum_le : (∑ i : Fin n, ((w i).val : ℤ)) ≤ (n : ℤ) * ((2 ^ (k + 1) : ℕ) : ℤ) := by
    calc
      ∑ i : Fin n, ((w i).val : ℤ) ≤ ∑ i : Fin n, |((w i).val : ℤ)| :=
        Finset.sum_le_sum fun i _ => le_abs_self _
      _ ≤ (n : ℤ) * ((2 ^ (k + 1) : ℕ) : ℤ) := hw_le
  have hθ_le : |(sherstovHalfspace w).θ| ≤ (n : ℤ) * ((2 ^ (k + 1) : ℕ) : ℤ) + 2 := by
    dsimp only [sherstovHalfspace]
    rw [abs_le]
    constructor <;> linarith
  have hsum_abs : (∑ z : Fin (n + n), |(sherstovHalfspace w).w z|) ≤
      2 * ((n : ℤ) * ((2 ^ (k + 1) : ℕ) : ℤ)) := by
    rw [Fin.sum_univ_add]
    have hL : (∑ i : Fin n, |(sherstovHalfspace w).w (Fin.castAdd n i)|) ≤
        (n : ℤ) * ((2 ^ (k + 1) : ℕ) : ℤ) := by
      simpa [sherstovHalfspace] using hw_le
    have hR : (∑ j : Fin n, |(sherstovHalfspace w).w (Fin.natAdd n j)|) =
        (n : ℤ) * ((2 ^ (k + 1) : ℕ) : ℤ) := by
      simp only [sherstovHalfspace, Fin.append_right, abs_neg]
      rw [abs_of_nonneg (Int.natCast_nonneg _), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    linarith
  rw [IntHalfspace.weight]
  linarith

/-- Explicit equivalence `Fin 4 × Fin N ≃ Fin (4 * N)` indexing the 4-bit Krause–Pudlák
selector gadget. -/
def prod4Equiv (N : ℕ) : Fin 4 × Fin N ≃ Fin (4 * N) where
  toFun p := ⟨p.1.val * N + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩
  invFun j := (⟨j.val / N, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (Nat.mul_comm 4 N))⟩,
    ⟨j.val % N, Nat.mod_lt j.val (by
      by_contra h
      have hN : N = 0 := by omega
      have hj := j.isLt
      omega)⟩)
  left_inv p := by
    rcases p with ⟨r, i⟩
    by_cases hN : N = 0
    · subst hN; exact i.elim0
    · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
      ext
      · dsimp only
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt i.isLt, zero_add]
      · dsimp only
        rw [mul_comm r.val N, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  right_inv j := by
    ext
    dsimp only
    exact Nat.div_add_mod' j.val N

/-- Four-variable Krause–Pudlák halfspace gadget `kpLiftHalfspace H` on `4 * N` bits extending
both `H` (via `kpSingleEmb`) and the ternary selector `H(z ? y : x)` (via `kpTripleEmb`). -/
def kpLiftHalfspace {N : ℕ} (H : IntHalfspace N) : IntHalfspace (4 * N) where
  w j :=
    let p := (prod4Equiv N).symm j
    if p.1 = 3 then -H.w p.2 else H.w p.2
  θ := 2 * H.θ

/-- Single-cube embedding `x ↦ (x, 0, x, 0)` into `4 * N` bits. -/
def kpSingleEmb {N : ℕ} (x : Fin N → Bool) : Fin (4 * N) → Bool :=
  fun j =>
    let p := (prod4Equiv N).symm j
    if p.1 = 0 ∨ p.1 = 2 then x p.2 else false

/-- Ternary selector embedding `(x, y, z) ↦ (x, y, x ⊕ z, y ⊕ z)` into `4 * N` bits. -/
def kpTripleEmb {N : ℕ} (x y z : Fin N → Bool) : Fin (4 * N) → Bool :=
  fun j =>
    let p := (prod4Equiv N).symm j
    match p.1.val with
    | 0 => x p.2
    | 1 => y p.2
    | 2 => xor (x p.2) (z p.2)
    | _ => xor (y p.2) (z p.2)

/-- Weight bound `(kpLiftHalfspace H).weight ≤ 4 * H.weight`. -/
theorem kpLiftHalfspace_weight_le {N : ℕ} (H : IntHalfspace N) :
    (kpLiftHalfspace H).weight ≤ 4 * H.weight := by
  dsimp only [IntHalfspace.weight, kpLiftHalfspace]
  have hw : (∑ j : Fin (4 * N), |if ((prod4Equiv N).symm j).1 = 3 then -H.w ((prod4Equiv N).symm j).2
      else H.w ((prod4Equiv N).symm j).2|) = 4 * ∑ i : Fin N, |H.w i| := by
    rw [← Equiv.sum_comp (prod4Equiv N)]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    have hrow : ∀ r : Fin 4, (∑ i : Fin N, |if r = 3 then -H.w i else H.w i|) =
        ∑ i : Fin N, |H.w i| := by
      intro r
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [abs_neg]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hw, abs_mul, show |(2 : ℤ)| = 2 by decide]
  have hθ : (0 : ℤ) ≤ |H.θ| := abs_nonneg _
  linarith

/-- On `kpSingleEmb x`, `(kpLiftHalfspace H).form` equals `2 * H.form x`. -/
theorem kpLiftHalfspace_form_single {N : ℕ} (H : IntHalfspace N) (x : Fin N → Bool) :
    (kpLiftHalfspace H).form (kpSingleEmb x) = 2 * H.form x := by
  simp only [IntHalfspace.form, kpLiftHalfspace, kpSingleEmb]
  rw [← Equiv.sum_comp (prod4Equiv N)]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.isValue]
  simp only [Fin.reduceEq, ↓reduceIte, or_self, or_true, true_or, Bool.false_eq_true, sgnZ,
    mul_one, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> simp <;> ring

/-- Evaluating `kpLiftHalfspace H` on `kpSingleEmb x` recovers `H.eval x`. -/
@[simp] theorem kpLiftHalfspace_eval_single {N : ℕ} (H : IntHalfspace N) (x : Fin N → Bool) :
    (kpLiftHalfspace H).eval (kpSingleEmb x) = H.eval x := by
  rw [IntHalfspace.eval, IntHalfspace.eval, kpLiftHalfspace_form_single, decide_eq_decide]
  dsimp only [kpLiftHalfspace]
  omega

private lemma sgnZ_xor (a b : Bool) : sgnZ (xor a b) = sgnZ a * sgnZ b := by
  cases a <;> cases b <;> rfl

/-- On `kpTripleEmb x y z`, `(kpLiftHalfspace H).form` equals
`2 * H.form (fun i => if z i then y i else x i)`. -/
theorem kpLiftHalfspace_form_triple {N : ℕ} (H : IntHalfspace N) (x y z : Fin N → Bool) :
    (kpLiftHalfspace H).form (kpTripleEmb x y z) =
      2 * H.form (fun i => if z i then y i else x i) := by
  simp only [IntHalfspace.form, kpLiftHalfspace, kpTripleEmb]
  rw [← Equiv.sum_comp (prod4Equiv N)]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceEq, ↓reduceIte,
    show (3 : Fin 4).val = 3 from rfl, sgnZ_xor, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> cases z i <;> simp [sgnZ] <;> ring

/-- Evaluating `kpLiftHalfspace H` on `kpTripleEmb x y z` equals
`H.eval (fun i => if z i then y i else x i)`. -/
@[simp] theorem kpLiftHalfspace_eval_triple {N : ℕ} (H : IntHalfspace N) (x y z : Fin N → Bool) :
    (kpLiftHalfspace H).eval (kpTripleEmb x y z) = H.eval (fun i => if z i then y i else x i) := by
  rw [IntHalfspace.eval, IntHalfspace.eval, kpLiftHalfspace_form_triple, decide_eq_decide]
  dsimp only [kpLiftHalfspace]
  omega

/-- Single-cube pullback preserves `IsRatApproxAt` into `kpLiftHalfspace H`. -/
theorem ratPosApproxErr_le_kpLiftHalfspace {N d : ℕ} (H : IntHalfspace N) :
    ratPosApproxErr cube01Emb H.eval d ≤ ratPosApproxErr cube01Emb (kpLiftHalfspace H).eval d := by
  have hne : ({ ε : ℝ | 0 ≤ ε ∧
      IsRatApproxAt cube01Emb (kpLiftHalfspace H).eval d ε }).Nonempty :=
    ⟨1, by norm_num, isRatApproxAt_one _ _ d⟩
  refine csInf_le_csInf ⟨0, fun _ h => h.1⟩ hne ?_
  rintro ε ⟨h0, p, q, hp, hq, hpos, herr⟩
  let fsub : Fin (4 * N) → MvPolynomial (Fin N) ℝ := fun j =>
    let r := ((prod4Equiv N).symm j).1
    let i := ((prod4Equiv N).symm j).2
    if r = 0 ∨ r = 2 then MvPolynomial.X i else 0
  have hfsub_deg : ∀ j, (fsub j).totalDegree ≤ 1 := by
    intro j
    dsimp only [fsub]
    split_ifs
    · simp [MvPolynomial.totalDegree_X]
    · simp
  have heval_sub : ∀ (r : MvPolynomial (Fin (4 * N)) ℝ) (x : Fin N → Bool),
      MvPolynomial.eval (cube01Emb x) (MvPolynomial.eval₂ MvPolynomial.C fsub r) =
        MvPolynomial.eval (cube01Emb (kpSingleEmb x)) r := by
    intro r x
    rw [MvPolynomial.eval_eval₂]
    have hid : (MvPolynomial.eval (cube01Emb x)).comp MvPolynomial.C = RingHom.id ℝ := by
      ext c; simp
    rw [hid]
    congr 1
    funext j
    dsimp only [fsub, kpSingleEmb, cube01Emb]
    by_cases h : ((prod4Equiv N).symm j).1 = 0 ∨ ((prod4Equiv N).symm j).1 = 2 <;>
      simp [h, cube01Emb]
  refine ⟨h0, MvPolynomial.eval₂ MvPolynomial.C fsub p, MvPolynomial.eval₂ MvPolynomial.C fsub q,
    (totalDegree_eval₂_le_of_le_one fsub hfsub_deg p).trans hp,
    (totalDegree_eval₂_le_of_le_one fsub hfsub_deg q).trans hq, fun x => ?_, fun x => ?_⟩
  · rw [heval_sub]; exact hpos (kpSingleEmb x)
  · rw [heval_sub, heval_sub, ← kpLiftHalfspace_eval_single H x]
    exact herr (kpSingleEmb x)

/-- Threshold-degree monotonicity from `H₁ ∧ H₂` to `(kpLiftHalfspace H₁) ∧ (kpLiftHalfspace H₂)`. -/
theorem hasThresholdDegLe_conj_le_kpLift {N d : ℕ} (H₁ H₂ : IntHalfspace N) :
    HasThresholdDegLe (sgnFn (conjCubeBool (kpLiftHalfspace H₁).eval (kpLiftHalfspace H₂).eval)) d →
      HasThresholdDegLe (sgnFn (conjCubeBool H₁.eval H₂.eval)) d := by
  intro hthr
  rw [hasThresholdDegLe_iff_hasMvThresholdDegLe] at hthr ⊢
  rcases hthr with ⟨φ, hφ_deg, hφ_sgn⟩
  let embPair : (Fin (N + N) → Bool) → (Fin (4 * N + 4 * N) → Bool) := fun z =>
    Fin.append (kpSingleEmb (fun i => z (Fin.castAdd N i)))
      (kpSingleEmb (fun i => z (Fin.natAdd N i)))
  let fsub : Fin (4 * N + 4 * N) → MvPolynomial (Fin (N + N)) ℝ := fun k =>
    Fin.addCases
      (fun j =>
        let p := (prod4Equiv N).symm j
        if p.1 = 0 ∨ p.1 = 2 then MvPolynomial.X (Fin.castAdd N p.2) else 0)
      (fun j =>
        let p := (prod4Equiv N).symm j
        if p.1 = 0 ∨ p.1 = 2 then MvPolynomial.X (Fin.natAdd N p.2) else 0)
      k
  have hfsub_deg : ∀ k, (fsub k).totalDegree ≤ 1 := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · dsimp only [fsub]
      rw [Fin.addCases_left]
      split_ifs <;> simp [MvPolynomial.totalDegree_X]
    · dsimp only [fsub]
      rw [Fin.addCases_right]
      split_ifs <;> simp [MvPolynomial.totalDegree_X]
  refine ⟨MvPolynomial.eval₂ MvPolynomial.C fsub φ,
    (totalDegree_eval₂_le_of_le_one fsub hfsub_deg φ).trans hφ_deg, fun z => ?_⟩
  have heval : MvPolynomial.eval (cube01Emb z) (MvPolynomial.eval₂ MvPolynomial.C fsub φ) =
      MvPolynomial.eval (cube01Emb (embPair z)) φ := by
    rw [MvPolynomial.eval_eval₂]
    have hid : (MvPolynomial.eval (cube01Emb z)).comp MvPolynomial.C = RingHom.id ℝ := by
      ext c; simp
    rw [hid]
    congr 1
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · dsimp only [fsub, embPair, kpSingleEmb, cube01Emb]
      rw [Fin.addCases_left, Fin.append_left]
      by_cases h : ((prod4Equiv N).symm j).1 = 0 ∨ ((prod4Equiv N).symm j).1 = 2 <;>
        simp [h, cube01Emb, kpSingleEmb]
    · dsimp only [fsub, embPair, kpSingleEmb, cube01Emb]
      rw [Fin.addCases_right, Fin.append_right]
      by_cases h : ((prod4Equiv N).symm j).1 = 0 ∨ ((prod4Equiv N).symm j).1 = 2 <;>
        simp [h, cube01Emb, kpSingleEmb]
  have hconj : conjCubeBool (kpLiftHalfspace H₁).eval (kpLiftHalfspace H₂).eval (embPair z) =
      conjCubeBool H₁.eval H₂.eval z := by
    simp only [conjCubeBool, embPair, Fin.append_left, Fin.append_right,
      kpLiftHalfspace_eval_single]
  rw [heval, ← hconj]
  exact hφ_sgn (embPair z)

/-! ### Section 4c: Hypercube-Slice Expectation and Univariate Reduction -/

/-- Exact Hamming-weight `t` slice of `Fin n → Bool`. -/
def sliceY (n t : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun y => (Finset.univ.filter fun j => y j = true).card = t

/-- `sliceY n t` is nonempty whenever `t ≤ n`. -/
theorem sliceY_nonempty {n t : ℕ} (ht : t ≤ n) : (sliceY n t).Nonempty := by
  let y₀ : Fin n → Bool := fun j => decide (j.val < t)
  refine ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have hcard : (Finset.univ.filter fun j : Fin n => y₀ j = true).card =
      Fintype.card (Fin t) := by
    refine Finset.card_bij (fun j hj => (⟨j.val, ?_⟩ : Fin t))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · have hj' := (Finset.mem_filter.mp hj).2
      simpa [y₀] using hj'
    · intro a b _ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro a _
      refine ⟨Fin.castLE ht a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp [y₀, a.isLt]
      · exact Fin.ext rfl
  simpa using hcard

/-- `(sliceY n t).card = Nat.choose n t` whenever `t ≤ n`. -/
theorem card_sliceY {n t : ℕ} (_ht : t ≤ n) : (sliceY n t).card = Nat.choose n t := by
  classical
  have hbij : (sliceY n t).card =
      (Finset.powersetCard t (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun y _ => Finset.univ.filter fun j => y j = true)
      (fun y hy => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩)
      ?_ ?_
    · intro y₁ _ y₂ _ h
      ext j
      have hj : j ∈ Finset.univ.filter (fun i => y₁ i = true) ↔
          j ∈ Finset.univ.filter (fun i => y₂ i = true) := by rw [h]
      simpa using hj
    · intro S hS
      have hSc := Finset.mem_powersetCard.mp hS
      refine ⟨fun j => decide (j ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hfil : Finset.univ.filter (fun j : Fin n => decide (j ∈ S) = true) = S := by
          ext j; simp
        rw [hfil]
        exact hSc.2
      · ext j; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma sum_sliceY_prod_nat {n t : ℕ} (_ht : t ≤ n) (R : Finset (Fin n)) :
    (∑ y ∈ sliceY n t, ∏ j ∈ R, (if y j then 1 else 0)) =
      if R.card ≤ t then Nat.choose (n - R.card) (t - R.card) else 0 := by
  classical
  have hterm : ∀ y : Fin n → Bool, (∏ j ∈ R, if y j then 1 else 0) =
      if R ⊆ Finset.univ.filter (fun j => y j = true) then 1 else 0 := by
    intro y
    by_cases hsub : R ⊆ Finset.univ.filter (fun j => y j = true)
    · simp only [hsub, ↓reduceIte]
      exact Finset.prod_eq_one fun j hj => by
        have hmem := (Finset.mem_filter.mp (hsub hj)).2
        simp [hmem]
    · simp only [hsub, ↓reduceIte]
      have hne : ∃ j ∈ R, y j ≠ true := by
        by_contra hall
        push Not at hall
        exact hsub fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall j hj⟩
      obtain ⟨j₀, hj₀, hy0⟩ := hne
      have hf : y j₀ = false := Bool.eq_false_iff.mpr hy0
      exact Finset.prod_eq_zero hj₀ (by simp [hf])
  simp_rw [hterm, Finset.sum_boole, Nat.cast_id]
  let goodS := (Finset.powersetCard t (Finset.univ : Finset (Fin n))).filter (R ⊆ ·)
  have h1 : (sliceY n t |>.filter fun y => R ⊆ Finset.univ.filter fun j => y j = true).card =
      goodS.card := by
    refine Finset.card_bij (fun y _ => Finset.univ.filter fun j => y j = true)
      (fun y hy => ?_) ?_ ?_
    · have hy1 := Finset.mem_filter.mp hy
      have hy2 := Finset.mem_filter.mp hy1.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hy2.2⟩, hy1.2⟩
    · intro y₁ _ y₂ _ h
      ext j
      have hj : j ∈ Finset.univ.filter (fun i => y₁ i = true) ↔
          j ∈ Finset.univ.filter (fun i => y₂ i = true) := by rw [h]
      simpa using hj
    · intro S hS
      have hS1 := Finset.mem_filter.mp hS
      have hS2 := Finset.mem_powersetCard.mp hS1.1
      refine ⟨fun j => decide (j ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
      · have : (Finset.univ.filter fun j : Fin n => decide (j ∈ S) = true) = S := by ext j; simp
        rw [this]; exact hS2.2
      · have : (Finset.univ.filter fun j : Fin n => decide (j ∈ S) = true) = S := by ext j; simp
        rw [this]; exact hS1.2
      · ext j; simp
  rw [h1]
  by_cases hRt : R.card ≤ t
  · simp only [hRt, ↓reduceIte]
    have h2 : goodS.card =
        (Finset.powersetCard (t - R.card) ((Finset.univ : Finset (Fin n)) \ R)).card := by
      refine Finset.card_bij (fun S _ => S \ R) (fun S hS => ?_) ?_ ?_
      · have hS1 := Finset.mem_filter.mp hS
        have hS2 := Finset.mem_powersetCard.mp hS1.1
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · exact Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl
        · rw [Finset.card_sdiff_of_subset hS1.2, hS2.2]
      · intro S₁ h1' S₂ h2' heq
        have hs1 := (Finset.mem_filter.mp h1').2
        have hs2 := (Finset.mem_filter.mp h2').2
        calc
          S₁ = (S₁ \ R) ∪ R := (Finset.sdiff_union_of_subset hs1).symm
          _ = (S₂ \ R) ∪ R := by rw [heq]
          _ = S₂ := Finset.sdiff_union_of_subset hs2
      · intro U hU
        have hU1 := Finset.mem_powersetCard.mp hU
        have hdisj : Disjoint U R :=
          Finset.disjoint_left.mpr fun i hiU => (Finset.mem_sdiff.mp (hU1.1 hiU)).2
        refine ⟨U ∪ R, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
            Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
        rw [Finset.card_union_of_disjoint hdisj, hU1.2]
        omega
    rw [h2, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ R),
      Finset.card_univ, Fintype.card_fin]
  · simp only [hRt, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro S hS
    have hS1 := Finset.mem_filter.mp hS
    have hS2 := Finset.mem_powersetCard.mp hS1.1
    have := Finset.card_le_card hS1.2
    omega

private lemma descFactorial_nat_cast_eq (m r : ℕ) (hrm : r ≤ m) :
    ((Nat.descFactorial m r : ℕ) : ℝ) = ∏ a ∈ Finset.range r, ((m : ℝ) - (a : ℝ)) := by
  induction r with
  | zero => simp
  | @succ r ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih (by omega)]
    have hm : ((m - r : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hm]
    ring

private lemma descFactorial_prod_zero_of_lt (m r : ℕ) (hm : m < r) :
    (∏ a ∈ Finset.range r, ((m : ℝ) - (a : ℝ))) = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr hm) (sub_self _)

/-- Averaged multilinear degree-`r` polynomial on `0..n` agreeing with slice expectations of size-`r`
monomials. -/
noncomputable def slicePoly (n r : ℕ) : Polynomial ℝ :=
  Polynomial.C ((∏ a ∈ Finset.range r, ((n : ℝ) - (a : ℝ)))⁻¹) *
    ∏ a ∈ Finset.range r, (Polynomial.X - Polynomial.C (a : ℝ))

/-- `slicePoly n r` has degree at most `r`. -/
theorem natDegree_slicePoly_le (n r : ℕ) : (slicePoly n r).natDegree ≤ r := by
  dsimp only [slicePoly]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hterm : ∀ a ∈ Finset.range r, (Polynomial.X - Polynomial.C (a : ℝ)).natDegree ≤ (1 : ℕ) := by
    intro a _
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le Polynomial.natDegree_X.le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1))
  simpa using Finset.sum_le_sum hterm

/-- Expectation of `∏ j ∈ R, cube01Emb y j` over uniform `y ∈ sliceY n t` equals
`(slicePoly n R.card).eval (t : ℝ)` whenever `t ≤ n` and `R.card ≤ n`. -/
theorem sum_sliceY_prod_eq_choose_mul_slicePoly {n t : ℕ} (ht : t ≤ n)
    (R : Finset (Fin n)) (hRn : R.card ≤ n) :
    (∑ y ∈ sliceY n t, ∏ j ∈ R, (if y j then (1 : ℝ) else 0)) =
      (Nat.choose n t : ℝ) * (slicePoly n R.card).eval (t : ℝ) := by
  have hnat_id : (if R.card ≤ t then Nat.choose (n - R.card) (t - R.card) else 0) *
      Nat.descFactorial n R.card = Nat.choose n t * Nat.descFactorial t R.card := by
    by_cases hRt : R.card ≤ t
    · rw [Nat.descFactorial_eq_factorial_mul_choose n R.card,
        Nat.descFactorial_eq_factorial_mul_choose t R.card]
      simp only [hRt, ↓reduceIte]
      have hmul := Nat.choose_mul (n := n) hRt
      nlinarith [hmul]
    · have hz : Nat.descFactorial t R.card = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp only [hRt, ↓reduceIte, hz, Nat.zero_mul, mul_zero]
  have hreal_nat : ((∑ y ∈ sliceY n t, ∏ j ∈ R, if y j then 1 else 0 : ℕ) : ℝ) *
      ((Nat.descFactorial n R.card : ℕ) : ℝ) =
      (Nat.choose n t : ℝ) * ((Nat.descFactorial t R.card : ℕ) : ℝ) := by
    rw [sum_sliceY_prod_nat ht R]
    exact_mod_cast hnat_id
  have hsum_cast : ((∑ y ∈ sliceY n t, ∏ j ∈ R, if y j then 1 else 0 : ℕ) : ℝ) =
      ∑ y ∈ sliceY n t, ∏ j ∈ R, (if y j then (1 : ℝ) else 0) := by
    push_cast
    refine Finset.sum_congr rfl fun y _ => Finset.prod_congr rfl fun j _ => ?_
    cases y j <;> simp
  have hdesc_t : ((Nat.descFactorial t R.card : ℕ) : ℝ) =
      ∏ a ∈ Finset.range R.card, ((t : ℝ) - (a : ℝ)) := by
    by_cases hRt : R.card ≤ t
    · exact descFactorial_nat_cast_eq t R.card hRt
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero,
        descFactorial_prod_zero_of_lt t R.card (by omega)]
  have hdesc_n : ((Nat.descFactorial n R.card : ℕ) : ℝ) =
      ∏ a ∈ Finset.range R.card, ((n : ℝ) - (a : ℝ)) :=
    descFactorial_nat_cast_eq n R.card hRn
  have hden_pos : 0 < ∏ a ∈ Finset.range R.card, ((n : ℝ) - (a : ℝ)) := by
    refine Finset.prod_pos fun a ha => ?_
    have han : (a : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (Finset.mem_range.mp ha) hRn
    linarith
  rw [hsum_cast, hdesc_n, hdesc_t] at hreal_nat
  have hslice : (slicePoly n R.card).eval (t : ℝ) =
      (∏ a ∈ Finset.range R.card, ((n : ℝ) - (a : ℝ)))⁻¹ *
        ∏ a ∈ Finset.range R.card, ((t : ℝ) - (a : ℝ)) := by
    simp [slicePoly, Polynomial.eval_prod]
  rw [hslice]
  calc
    ∑ y ∈ sliceY n t, ∏ j ∈ R, (if y j then (1 : ℝ) else 0)
      = (∏ a ∈ Finset.range R.card, ((n : ℝ) - (a : ℝ)))⁻¹ *
          ((Nat.choose n t : ℝ) * ∏ a ∈ Finset.range R.card, ((t : ℝ) - (a : ℝ))) := by
          rw [← hreal_nat, mul_comm (∑ y ∈ sliceY n t, ∏ j ∈ R, (if y j then (1 : ℝ) else 0)) _]
          field_simp [ne_of_gt hden_pos]
    _ = (Nat.choose n t : ℝ) * ((∏ a ∈ Finset.range R.card, ((n : ℝ) - (a : ℝ)))⁻¹ *
          ∏ a ∈ Finset.range R.card, ((t : ℝ) - (a : ℝ))) := by ring

-- Left support coordinates of a monomial `m : (Fin n ⊕ Fin n) →₀ ℕ`.
private noncomputable def mLeftSupp {n : ℕ} (m : (Fin n ⊕ Fin n) →₀ ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => m (Sum.inl i) ≠ 0

-- Right support coordinates of a monomial `m : (Fin n ⊕ Fin n) →₀ ℕ`.
private noncomputable def mRightSupp {n : ℕ} (m : (Fin n ⊕ Fin n) →₀ ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => m (Sum.inr j) ≠ 0

private lemma card_mLeftSupp_add_mRightSupp_le {n : ℕ} {φ : MvPolynomial (Fin n ⊕ Fin n) ℝ}
    {m : (Fin n ⊕ Fin n) →₀ ℕ} (hm : m ∈ φ.support) :
    (mLeftSupp m).card + (mRightSupp m).card ≤ φ.totalDegree := by
  classical
  have h1 : (mLeftSupp m).card ≤ ∑ i ∈ mLeftSupp m, m (Sum.inl i) := by
    have : (mLeftSupp m).card = ∑ _i ∈ mLeftSupp m, 1 := by simp
    rw [this]
    refine Finset.sum_le_sum fun i hi => ?_
    exact Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2
  have h2 : (mRightSupp m).card ≤ ∑ j ∈ mRightSupp m, m (Sum.inr j) := by
    have : (mRightSupp m).card = ∑ _j ∈ mRightSupp m, 1 := by simp
    rw [this]
    refine Finset.sum_le_sum fun j hj => ?_
    exact Nat.pos_of_ne_zero (Finset.mem_filter.mp hj).2
  have hsumL : (∑ i ∈ mLeftSupp m, m (Sum.inl i)) = ∑ i : Fin n, m (Sum.inl i) := by
    rw [mLeftSupp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : m (Sum.inl i) = 0 <;> simp [h0]
  have hsumR : (∑ j ∈ mRightSupp m, m (Sum.inr j)) = ∑ j : Fin n, m (Sum.inr j) := by
    rw [mRightSupp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h0 : m (Sum.inr j) = 0 <;> simp [h0]
  have htot : (∑ i : Fin n, m (Sum.inl i)) + ∑ j : Fin n, m (Sum.inr j) =
      ∑ u : Fin n ⊕ Fin n, m u := by
    rw [Fintype.sum_sum_type]
  have hsupp : (∑ u : Fin n ⊕ Fin n, m u) = m.sum fun _ e => e := by
    rw [Finsupp.sum, Finset.sum_subset (Finset.subset_univ m.support)]
    intro u _ hu
    exact Finsupp.notMem_support_iff.mp hu
  have hdeg : (m.sum fun _ e => e) ≤ φ.totalDegree := MvPolynomial.le_totalDegree hm
  omega

/-- Linear form `ℓ(x, s) = 2^{-(k+1)} (∑ w_i x_i - s)` as a degree-`≤ 1` polynomial on
`Fin n ⊕ Unit`. -/
noncomputable def ellLinMv {n k : ℕ} (w : Fin n → Fin (2 ^ (k + 1))) :
    MvPolynomial (Fin n ⊕ Unit) ℝ :=
  MvPolynomial.C (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹) *
    ((∑ i : Fin n, MvPolynomial.C ((w i).val : ℝ) * MvPolynomial.X (Sum.inl i)) -
      MvPolynomial.X (Sum.inr ()))

/-- `ellLinMv w` has total degree at most `1`. -/
theorem totalDegree_ellLinMv_le {n k : ℕ} (w : Fin n → Fin (2 ^ (k + 1))) :
    (ellLinMv w).totalDegree ≤ 1 := by
  dsimp only [ellLinMv]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    simp [MvPolynomial.totalDegree_X]
  · simp [MvPolynomial.totalDegree_X]

/-- Degree-preserving slice-averaged reduction of `φ : MvPolynomial (Fin n ⊕ Fin n) ℝ` to
`MvPolynomial (Fin n ⊕ Unit) ℝ`. -/
noncomputable def symYReduce {n k : ℕ} (w : Fin n → Fin (2 ^ (k + 1)))
    (φ : MvPolynomial (Fin n ⊕ Fin n) ℝ) : MvPolynomial (Fin n ⊕ Unit) ℝ :=
  ∑ m ∈ φ.support,
    MvPolynomial.C (φ.coeff m) *
      (∏ i ∈ mLeftSupp m, MvPolynomial.X (Sum.inl i)) *
      (slicePoly n (mRightSupp m).card).eval₂ MvPolynomial.C (ellLinMv w)

/-- `symYReduce w φ` has total degree at most `φ.totalDegree`. -/
theorem totalDegree_symYReduce_le {n k : ℕ} (w : Fin n → Fin (2 ^ (k + 1)))
    (φ : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    (symYReduce w φ).totalDegree ≤ φ.totalDegree := by
  classical
  dsimp only [symYReduce]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : (MvPolynomial.C (φ.coeff m) *
      ∏ i ∈ mLeftSupp m, (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Unit) ℝ)).totalDegree ≤
      (mLeftSupp m).card := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    have hX : ∀ i ∈ mLeftSupp m,
        (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Unit) ℝ).totalDegree ≤ (1 : ℕ) :=
      fun i _ => by simp [MvPolynomial.totalDegree_X]
    exact (Finset.sum_le_sum hX).trans (by simp)
  have h2 : ((slicePoly n (mRightSupp m).card).eval₂ MvPolynomial.C (ellLinMv w)).totalDegree ≤
      (mRightSupp m).card := by
    rw [Polynomial.eval₂_eq_sum_range]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have hd_le : d ≤ (mRightSupp m).card :=
      le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)) (natDegree_slicePoly_le n _)
    calc
      d • (ellLinMv w).totalDegree = d * (ellLinMv w).totalDegree := rfl
      _ ≤ d * 1 := Nat.mul_le_mul_left d (totalDegree_ellLinMv_le w)
      _ = d := mul_one d
      _ ≤ (mRightSupp m).card := hd_le
  have h12 := Nat.add_le_add h1 h2
  exact le_trans h12 (card_mLeftSupp_add_mRightSupp_le hm)

/-- Slice expectation identity for `symYReduce`: whenever `φ.totalDegree ≤ n`, `t ≤ n`, and
`t = ℓ(x, s)`, the average of `φ(x, y)` over `y ∈ sliceY n t` equals `(symYReduce w φ)(x, s)`. -/
theorem sliceY_avg_eq_eval_symYReduce {n k : ℕ} (w : Fin n → Fin (2 ^ (k + 1)))
    (φ : MvPolynomial (Fin n ⊕ Fin n) ℝ) (hφ : φ.totalDegree ≤ n) (x : Fin n → Bool)
    (s : ℤ) {t : ℕ} (ht : t ≤ n)
    (ht_eq : (t : ℝ) = MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ)))
      (ellLinMv w)) :
    (∑ y ∈ sliceY n t, MvPolynomial.eval (Sum.elim (cube01Emb x) (cube01Emb y)) φ) =
      (Nat.choose n t : ℝ) *
        MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) (symYReduce w φ) := by
  classical
  have hterm : ∀ m ∈ φ.support, ∀ y : Fin n → Bool,
      φ.coeff m * (∏ u : Fin n ⊕ Fin n, (Sum.elim (cube01Emb x) (cube01Emb y) u) ^ (m u)) =
      φ.coeff m * (∏ i ∈ mLeftSupp m, cube01Emb x i) *
        (∏ j ∈ mRightSupp m, if y j then (1 : ℝ) else 0) := by
    intro m _ y
    have hprod_split : (∏ u : Fin n ⊕ Fin n, (Sum.elim (cube01Emb x) (cube01Emb y) u) ^ (m u)) =
        (∏ i : Fin n, (cube01Emb x i) ^ m (Sum.inl i)) *
          (∏ j : Fin n, (cube01Emb y j) ^ m (Sum.inr j)) := by
      rw [Fintype.prod_sum_type]
      rfl
    have hL : (∏ i : Fin n, (cube01Emb x i) ^ m (Sum.inl i)) =
        ∏ i ∈ mLeftSupp m, cube01Emb x i := by
      rw [mLeftSupp, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun i : Fin n => m (Sum.inl i) ≠ 0)]
      have hother : (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ m (Sum.inl i) ≠ 0),
          (cube01Emb x i) ^ m (Sum.inl i)) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have h0 : m (Sum.inl i) = 0 := by simpa using (Finset.mem_filter.mp hi).2
        rw [h0, pow_zero]
      rw [hother, mul_one]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne0 : 1 ≤ m (Sum.inl i) := Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2
      dsimp only [cube01Emb]
      cases x i <;> simp [zero_pow (Nat.ne_of_gt hne0)]
    have hR : (∏ j : Fin n, (cube01Emb y j) ^ m (Sum.inr j)) =
        ∏ j ∈ mRightSupp m, if y j then (1 : ℝ) else 0 := by
      rw [mRightSupp, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun j : Fin n => m (Sum.inr j) ≠ 0)]
      have hother : (∏ j ∈ Finset.univ.filter (fun j : Fin n => ¬ m (Sum.inr j) ≠ 0),
          (cube01Emb y j) ^ m (Sum.inr j)) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        have h0 : m (Sum.inr j) = 0 := by simpa using (Finset.mem_filter.mp hj).2
        rw [h0, pow_zero]
      rw [hother, mul_one]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne0 : 1 ≤ m (Sum.inr j) := Nat.pos_of_ne_zero (Finset.mem_filter.mp hj).2
      dsimp only [cube01Emb]
      cases y j <;> simp [zero_pow (Nat.ne_of_gt hne0)]
    rw [hprod_split, hL, hR, mul_assoc]
  have hLHS : (∑ y ∈ sliceY n t, MvPolynomial.eval (Sum.elim (cube01Emb x) (cube01Emb y)) φ) =
      ∑ m ∈ φ.support, φ.coeff m * (∏ i ∈ mLeftSupp m, cube01Emb x i) *
        (Nat.choose n t : ℝ) * (slicePoly n (mRightSupp m).card).eval (t : ℝ) := by
    have hstep : (∑ y ∈ sliceY n t, MvPolynomial.eval (Sum.elim (cube01Emb x) (cube01Emb y)) φ) =
        ∑ m ∈ φ.support, φ.coeff m * (∏ i ∈ mLeftSupp m, cube01Emb x i) *
          (∑ y ∈ sliceY n t, ∏ j ∈ mRightSupp m, if y j then (1 : ℝ) else 0) := by
      calc
        ∑ y ∈ sliceY n t, MvPolynomial.eval (Sum.elim (cube01Emb x) (cube01Emb y)) φ
          = ∑ y ∈ sliceY n t, ∑ m ∈ φ.support,
              φ.coeff m * (∏ i ∈ mLeftSupp m, cube01Emb x i) *
                (∏ j ∈ mRightSupp m, if y j then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [MvPolynomial.eval_eq']
            exact Finset.sum_congr rfl fun m hm => hterm m hm y
        _ = ∑ m ∈ φ.support, ∑ y ∈ sliceY n t,
              φ.coeff m * (∏ i ∈ mLeftSupp m, cube01Emb x i) *
                (∏ j ∈ mRightSupp m, if y j then (1 : ℝ) else 0) := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun m _ => by rw [← Finset.mul_sum]
    rw [hstep]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_le := card_mLeftSupp_add_mRightSupp_le hm
    have hRn : (mRightSupp m).card ≤ n := le_trans (Nat.le_add_left _ _) (le_trans hm_le hφ)
    rw [sum_sliceY_prod_eq_choose_mul_slicePoly ht (mRightSupp m) hRn]
    ring
  have hRHS : (Nat.choose n t : ℝ) *
      MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) (symYReduce w φ) =
      ∑ m ∈ φ.support, φ.coeff m * (∏ i ∈ mLeftSupp m, cube01Emb x i) *
        (Nat.choose n t : ℝ) * (slicePoly n (mRightSupp m).card).eval (t : ℝ) := by
    rw [symYReduce, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inl]
    have hpoly_ev : MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ)))
        ((slicePoly n (mRightSupp m).card).eval₂ MvPolynomial.C (ellLinMv w)) =
        (slicePoly n (mRightSupp m).card).eval (t : ℝ) := by
      rw [Polynomial.hom_eval₂]
      have hid : (MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ)))).comp
          (MvPolynomial.C : ℝ →+* MvPolynomial (Fin n ⊕ Unit) ℝ) = RingHom.id ℝ := by
        ext c; simp
      rw [hid, ← ht_eq]
      rfl
    rw [hpoly_ev]
    ring
  exact hLHS.trans hRHS.symm

/-- Univariate expectation polynomial collapsing `∑ x, μ s x * Φ(x, s)` across all `s : ℤ`
simultaneously when `Φ.totalDegree ≤ k`. -/
noncomputable def expectMuPoly {n : ℕ} (μ : ℤ → (Fin n → Bool) → ℝ)
    (Φ : MvPolynomial (Fin n ⊕ Unit) ℝ) : Polynomial ℝ :=
  ∑ m ∈ Φ.support,
    Polynomial.C (Φ.coeff m *
      ∑ x : Fin n → Bool, μ 1 x * ∏ i : Fin n, (cube01Emb x i) ^ (m (Sum.inl i))) *
      Polynomial.X ^ (m (Sum.inr ()))

/-- `expectMuPoly` has univariate degree at most `Φ.totalDegree`. -/
theorem natDegree_expectMuPoly_le {n : ℕ} (μ : ℤ → (Fin n → Bool) → ℝ)
    (Φ : MvPolynomial (Fin n ⊕ Unit) ℝ) :
    (expectMuPoly μ Φ).natDegree ≤ Φ.totalDegree := by
  classical
  dsimp only [expectMuPoly]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_X_pow_le _).trans ?_
  have hle : m (Sum.inr ()) ≤ ∑ u : Fin n ⊕ Unit, m u :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Sum.inr ()))
  have hsupp : (∑ u : Fin n ⊕ Unit, m u) = m.sum fun _ e => e := by
    rw [Finsupp.sum, Finset.sum_subset (Finset.subset_univ m.support)]
    intro u _ hu
    exact Finsupp.notMem_support_iff.mp hu
  exact le_trans (by omega) (MvPolynomial.le_totalDegree hm)

/-- Whenever `Φ.totalDegree ≤ k` and `μ` preserves expectations of `polySubmodule n k`,
`(expectMuPoly μ Φ).eval (s : ℝ)` equals `∑ x, μ s x * Φ(x, s)` for EVERY `s : ℤ`. -/
theorem eval_expectMuPoly {n k : ℕ} {μ : ℤ → (Fin n → Bool) → ℝ}
    (hμ_eq : ∀ (s₁ s₂ : ℤ) (p : (Fin n → Bool) → ℝ),
      p ∈ polySubmodule n k → (∑ x, μ s₁ x * p x) = ∑ x, μ s₂ x * p x)
    (Φ : MvPolynomial (Fin n ⊕ Unit) ℝ) (hΦ : Φ.totalDegree ≤ k) (s : ℤ) :
    (expectMuPoly μ Φ).eval (s : ℝ) =
      ∑ x : Fin n → Bool, μ s x * MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φ := by
  classical
  have hprod_mem : ∀ m ∈ Φ.support,
      (fun x : Fin n → Bool => ∏ i : Fin n, (cube01Emb x i) ^ m (Sum.inl i)) ∈
        polySubmodule n k := by
    intro m hm
    let q : MvPolynomial (Fin n) ℝ := ∏ i : Fin n, MvPolynomial.X i ^ m (Sum.inl i)
    have hq_eval : (fun x : Fin n → Bool => ∏ i : Fin n, (cube01Emb x i) ^ m (Sum.inl i)) =
        fun x => MvPolynomial.eval (cube01Emb x) q := by
      ext x
      simp [q]
    have hq_deg : q.totalDegree ≤ k := by
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      have h1 : (∑ i : Fin n, (MvPolynomial.X i ^ m (Sum.inl i) : MvPolynomial (Fin n) ℝ).totalDegree) ≤
          ∑ i : Fin n, m (Sum.inl i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (MvPolynomial.totalDegree_pow _ _).trans ?_
        simp [MvPolynomial.totalDegree_X]
      have h2 : (∑ i : Fin n, m (Sum.inl i)) ≤ ∑ u : Fin n ⊕ Unit, m u := by
        rw [Fintype.sum_sum_type]
        omega
      have h3 : (∑ u : Fin n ⊕ Unit, m u) = m.sum fun _ e => e := by
        rw [Finsupp.sum, Finset.sum_subset (Finset.subset_univ m.support)]
        intro u _ hu
        exact Finsupp.notMem_support_iff.mp hu
      exact h1.trans (h2.trans (h3 ▸ (MvPolynomial.le_totalDegree hm).trans hΦ))
    rw [hq_eval]
    exact mvEval_cube01_mem_polySubmodule q hq_deg
  have hsum_terms : ∀ x : Fin n → Bool,
      MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φ =
      ∑ m ∈ Φ.support, Φ.coeff m *
        (∏ i : Fin n, (cube01Emb x i) ^ m (Sum.inl i)) * (s : ℝ) ^ m (Sum.inr ()) := by
    intro x
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    have hprod : (∏ u : Fin n ⊕ Unit, (Sum.elim (cube01Emb x) (fun _ => (s : ℝ)) u) ^ m u) =
        (∏ i : Fin n, (cube01Emb x i) ^ m (Sum.inl i)) * (s : ℝ) ^ m (Sum.inr ()) := by
      rw [Fintype.prod_sum_type]
      simp
    rw [hprod, mul_assoc]
  calc
    (expectMuPoly μ Φ).eval (s : ℝ)
      = ∑ m ∈ Φ.support, Φ.coeff m *
          (∑ x : Fin n → Bool, μ 1 x * ∏ i : Fin n, (cube01Emb x i) ^ m (Sum.inl i)) *
            (s : ℝ) ^ m (Sum.inr ()) := by
        simp only [expectMuPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    _ = ∑ m ∈ Φ.support, Φ.coeff m *
          (∑ x : Fin n → Bool, μ s x * ∏ i : Fin n, (cube01Emb x i) ^ m (Sum.inl i)) *
            (s : ℝ) ^ m (Sum.inr ()) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [hμ_eq 1 s _ (hprod_mem m hm)]
    _ = ∑ m ∈ Φ.support, ∑ x : Fin n → Bool,
          μ s x * (Φ.coeff m * (∏ i : Fin n, (cube01Emb x i) ^ m (Sum.inl i)) *
            (s : ℝ) ^ m (Sum.inr ())) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ x : Fin n → Bool, ∑ m ∈ Φ.support,
          μ s x * (Φ.coeff m * (∏ i : Fin n, (cube01Emb x i) ^ m (Sum.inl i)) *
            (s : ℝ) ^ m (Sum.inr ())) := Finset.sum_comm
    _ = ∑ x : Fin n → Bool,
          μ s x * MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum, ← hsum_terms x]

private lemma floor_inv_two_hundred_eq_div (n : ℕ) :
    Nat.floor ((1 / 200 : ℝ) * (n : ℝ)) = n / 200 := by
  rw [Nat.floor_eq_iff (by positivity)]
  have h1 : (n / 200) * 200 ≤ n := Nat.div_mul_le_self n 200
  have h2 : n < (n / 200 + 1) * 200 := by omega
  have h1r : ((n / 200 : ℕ) : ℝ) * 200 ≤ (n : ℝ) := by exact_mod_cast h1
  have h2r : (n : ℝ) < (((n / 200 : ℕ) : ℝ) + 1) * 200 := by exact_mod_cast h2
  constructor <;> linarith

/-- **Univariate Halfspace Reduction (*Combinatorica* '13, Theorem 4.3 + §4):**
For every `n ≥ 1000`, letting `k = n / 200`, there exist modular weights
`w : Fin n → Fin (2 ^ (k + 1))` whose halfspace `sherstovHalfspace w` dominates the univariate
sign approximation error on `{±1, ..., ±2^k}` at every degree `d ≤ k`:
`R^+({±1, ..., ±2^k}, d) ≤ R^+(sherstovHalfspace w, d)`. -/
theorem sherstovHalfspace_ratPosApproxErr_ge {n : ℕ} (hn : 1000 ≤ n) :
    let k := n / 200
    let _ : Nonempty (intIntervalSupport (2 ^ k)) := ⟨⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by
          have hpow : (1 : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := by
            exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
          linarith,
          by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)⟩,
        by omega⟩⟩⟩
    ∃ w : Fin n → Fin (2 ^ (k + 1)), ∀ d ≤ k,
      ratPosApproxErr (fun t : intIntervalSupport (2 ^ k) => uniEmb t.1)
        (fun t => uniSignBool t.1) d ≤
        ratPosApproxErr cube01Emb (sherstovHalfspace w).eval d := by
  intro k _
  have hfib := exists_uniform_modular_fiber_dists hn
  dsimp only at hfib
  rw [floor_inv_two_hundred_eq_div n] at hfib
  obtain ⟨w, μ, hμ_nn, hμ_zero, _, hμ_sum, hμ_eq⟩ := hfib
  have hk_le_n : k ≤ n := by dsimp only [k]; omega
  refine ⟨w, fun d hdk => ?_⟩
  refine le_csInf ⟨1, by norm_num, isRatApproxAt_one _ _ d⟩ ?_
  rintro ε ⟨hε0, p, q, hp, hq, hqpos, herr⟩
  let σ := (finSumFinEquiv (n := n) (m := n)).symm
  let p' : MvPolynomial (Fin n ⊕ Fin n) ℝ := MvPolynomial.rename σ p
  let q' : MvPolynomial (Fin n ⊕ Fin n) ℝ := MvPolynomial.rename σ q
  have hp'_deg : p'.totalDegree ≤ d := (MvPolynomial.totalDegree_rename_le σ p).trans hp
  have hq'_deg : q'.totalDegree ≤ d := (MvPolynomial.totalDegree_rename_le σ q).trans hq
  let Φp : MvPolynomial (Fin n ⊕ Unit) ℝ := symYReduce w p'
  let Φq : MvPolynomial (Fin n ⊕ Unit) ℝ := symYReduce w q'
  have hΦp_deg : Φp.totalDegree ≤ d := (totalDegree_symYReduce_le w p').trans hp'_deg
  have hΦq_deg : Φq.totalDegree ≤ d := (totalDegree_symYReduce_le w q').trans hq'_deg
  let P_uni : Polynomial ℝ := expectMuPoly μ Φp
  let Q_uni : Polynomial ℝ := expectMuPoly μ Φq
  have hP_deg : P_uni.natDegree ≤ d := (natDegree_expectMuPoly_le μ Φp).trans hΦp_deg
  have hQ_deg : Q_uni.natDegree ≤ d := (natDegree_expectMuPoly_le μ Φq).trans hΦq_deg
  have hrename_eval : ∀ (r : MvPolynomial (Fin (n + n)) ℝ) (x y : Fin n → Bool),
      MvPolynomial.eval (Sum.elim (cube01Emb x) (cube01Emb y)) (MvPolynomial.rename σ r) =
        MvPolynomial.eval (cube01Emb (Fin.append x y)) r := by
    intro r x y
    rw [MvPolynomial.eval_rename]
    refine congrArg (fun v => MvPolynomial.eval v r) ?_
    funext idx
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective idx
    dsimp only [Function.comp_apply]
    rw [show σ (finSumFinEquiv u) = u from finSumFinEquiv.symm_apply_apply u]
    cases u with
    | inl i => simp [cube01Emb]
    | inr j =>
      have hfin : finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin n) = Fin.natAdd n j := by
        ext; simp
      dsimp only [Sum.elim, cube01Emb]
      rw [hfin, Fin.append_right]
  have hfiber : ∀ s : ℤ, s ∈ intIntervalSupport (2 ^ k) → ∀ x : Fin n → Bool,
      modWeightFn w s x = true →
      ∃ t : ℕ, t ≤ n ∧
        ((t : ℝ) = MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ)))
          (ellLinMv w)) ∧
        ∀ y ∈ sliceY n t, (sherstovHalfspace w).eval (Fin.append x y) = uniSignBool s := by
    intro s hs x hx
    have hs_mem := Finset.mem_filter.mp hs
    have hs_abs : |s| ≤ ((2 ^ k : ℕ) : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hs_mem.1)
    have hmod : (∑ i : Fin n, ((w i).val : ℤ) * b01 (x i)) ≡ s [ZMOD (2 ^ (k + 1) : ℤ)] := by
      have hm : modWeightFn (k := k) w s x = true := hx
      simp only [modWeightFn, decide_eq_true_eq] at hm
      simpa only [b01] using hm
    obtain ⟨qt, hqt⟩ := Int.modEq_iff_dvd.mp hmod
    rw [show (2 ^ (k + 1) : ℤ) = ((2 ^ (k + 1) : ℕ) : ℤ) by push_cast; rfl] at hqt
    have hsum_nonneg : (0 : ℤ) ≤ ∑ i : Fin n, ((w i).val : ℤ) * b01 (x i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (Int.natCast_nonneg _) (by cases x i <;> decide)
    have hsum_ub : (∑ i : Fin n, ((w i).val : ℤ) * b01 (x i)) ≤
        (n : ℤ) * ((2 ^ (k + 1) : ℕ) : ℤ) - (n : ℤ) := by
      have h2k1_ge1 : (1 : ℤ) ≤ ((2 ^ (k + 1) : ℕ) : ℤ) := by
        exact_mod_cast Nat.one_le_pow (k + 1) 2 (by norm_num)
      have hterm : ∀ i : Fin n, ((w i).val : ℤ) * b01 (x i) ≤ ((2 ^ (k + 1) : ℕ) : ℤ) - 1 := by
        intro i
        cases x i <;> simp [b01]
        · exact_mod_cast Nat.one_le_pow (k + 1) 2 (by norm_num)
        · exact_mod_cast (w i).isLt
      calc
        ∑ i : Fin n, ((w i).val : ℤ) * b01 (x i)
          ≤ ∑ _i : Fin n, (((2 ^ (k + 1) : ℕ) : ℤ) - 1) := Finset.sum_le_sum fun i _ => hterm i
        _ = (n : ℤ) * (((2 ^ (k + 1) : ℕ) : ℤ) - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (n : ℤ) * ((2 ^ (k + 1) : ℕ) : ℤ) - (n : ℤ) := by ring
    have h2pow : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by
      rw [pow_succ']; push_cast; ring
    have h2k_pos : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_pos (by norm_num : 0 < 2)
    have hs_range : -((2 ^ k : ℕ) : ℤ) ≤ s ∧ s ≤ ((2 ^ k : ℕ) : ℤ) := abs_le.mp hs_abs
    have hmul_eq : ((2 ^ (k + 1) : ℕ) : ℤ) * (-qt) =
        (∑ i : Fin n, ((w i).val : ℤ) * b01 (x i)) - s := by linarith
    have hmul_lo : -((2 ^ (k + 1) : ℕ) : ℤ) < ((2 ^ (k + 1) : ℕ) : ℤ) * (-qt) := by
      rw [hmul_eq]; linarith
    have hmul_hi : ((2 ^ (k + 1) : ℕ) : ℤ) * (-qt) <
        ((n : ℤ) + 1) * ((2 ^ (k + 1) : ℕ) : ℤ) := by
      rw [hmul_eq]; linarith
    have h2k1_pos : (0 : ℤ) < ((2 ^ (k + 1) : ℕ) : ℤ) := by linarith
    have hq_bounds : 0 ≤ -qt ∧ -qt ≤ (n : ℤ) := by
      constructor
      · nlinarith
      · nlinarith
    let t : ℕ := (-qt).toNat
    have ht_eqZ : (t : ℤ) = -qt := Int.toNat_of_nonneg hq_bounds.1
    have ht_le : t ≤ n := by exact_mod_cast (ht_eqZ ▸ hq_bounds.2 : (t : ℤ) ≤ n)
    have ht_lin : ((2 ^ (k + 1) : ℕ) : ℤ) * (t : ℤ) =
        (∑ i : Fin n, ((w i).val : ℤ) * b01 (x i)) - s := by
      rw [ht_eqZ]; linarith
    refine ⟨t, ht_le, ?_, fun y hy => ?_⟩
    · have ht_linR : ((2 ^ (k + 1) : ℕ) : ℝ) * (t : ℝ) =
          (∑ i : Fin n, ((w i).val : ℝ) * cube01Emb x i) - (s : ℝ) := by
        have hcast := congrArg (Int.cast (R := ℝ)) ht_lin
        simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_sum,
          b01_cast_eq_if] at hcast
        simpa only [cube01Emb] using hcast
      have hden : ((2 ^ (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [ellLinMv, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_sub,
        map_sum, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
      field_simp [hden]
      linarith
    · have hysum : (∑ j : Fin n, b01 (y j)) = (t : ℤ) := by
        have hyc := (Finset.mem_filter.mp hy).2
        have hsum_eq : (∑ j : Fin n, b01 (y j)) =
            ((Finset.univ.filter fun j : Fin n => y j = true).card : ℤ) := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          push_cast
          refine Finset.sum_congr rfl fun j _ => by cases y j <;> rfl
        rw [hsum_eq, hyc]
      rw [Bool.eq_iff_iff, sherstovHalfspace_eval_iff, hysum, ht_lin]
      simp only [uniSignBool, decide_eq_true_eq]
      omega
  have hmain_s : ∀ s : ℤ, s ∈ intIntervalSupport (2 ^ k) →
      0 < Q_uni.eval (s : ℝ) ∧
      |sgn (uniSignBool s) - P_uni.eval (s : ℝ) / Q_uni.eval (s : ℝ)| ≤ ε := by
    intro s hs
    have hP_ev : P_uni.eval (s : ℝ) = ∑ x : Fin n → Bool, μ s x *
        MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φp :=
      eval_expectMuPoly hμ_eq Φp (le_trans hΦp_deg hdk) s
    have hQ_ev : Q_uni.eval (s : ℝ) = ∑ x : Fin n → Bool, μ s x *
        MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φq :=
      eval_expectMuPoly hμ_eq Φq (le_trans hΦq_deg hdk) s
    have hpoint : ∀ x : Fin n → Bool, modWeightFn w s x = true →
        0 < MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φq ∧
        |sgn (uniSignBool s) *
            MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φq -
          MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φp| ≤
          ε * MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φq := by
      intro x hx
      obtain ⟨t, ht_le, ht_eq, hsign⟩ := hfiber s hs x hx
      have hne_slice : (sliceY n t).Nonempty := sliceY_nonempty ht_le
      have hch_pos : (0 : ℝ) < (Nat.choose n t : ℝ) := by
        exact_mod_cast Nat.choose_pos ht_le
      have hQ_avg := sliceY_avg_eq_eval_symYReduce w q' (le_trans hq'_deg (le_trans hdk hk_le_n))
        x s ht_le ht_eq
      have hP_avg := sliceY_avg_eq_eval_symYReduce w p' (le_trans hp'_deg (le_trans hdk hk_le_n))
        x s ht_le ht_eq
      have hQ_slice_pos : 0 < ∑ y ∈ sliceY n t,
          MvPolynomial.eval (Sum.elim (cube01Emb x) (cube01Emb y)) q' := by
        refine Finset.sum_pos (fun y _ => ?_) hne_slice
        rw [hrename_eval]
        exact hqpos (Fin.append x y)
      have hΦq_pos : 0 < MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φq := by
        nlinarith [hQ_avg, hQ_slice_pos, hch_pos]
      refine ⟨hΦq_pos, ?_⟩
      have hdiff_sum : (Nat.choose n t : ℝ) *
          (sgn (uniSignBool s) *
              MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φq -
            MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φp) =
          ∑ y ∈ sliceY n t,
            (sgn ((sherstovHalfspace w).eval (Fin.append x y)) *
                MvPolynomial.eval (cube01Emb (Fin.append x y)) q -
              MvPolynomial.eval (cube01Emb (Fin.append x y)) p) := by
        have hQ_avg' : (Nat.choose n t : ℝ) *
            MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φq =
            ∑ y ∈ sliceY n t, MvPolynomial.eval (Sum.elim (cube01Emb x) (cube01Emb y)) q' :=
          hQ_avg.symm
        have hP_avg' : (Nat.choose n t : ℝ) *
            MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φp =
            ∑ y ∈ sliceY n t, MvPolynomial.eval (Sum.elim (cube01Emb x) (cube01Emb y)) p' :=
          hP_avg.symm
        rw [mul_sub, mul_left_comm, hQ_avg', hP_avg', Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [hsign y hy, hrename_eval, hrename_eval]
      have hch_abs : |(Nat.choose n t : ℝ)| = (Nat.choose n t : ℝ) := abs_of_pos hch_pos
      have hbound_sum : (Nat.choose n t : ℝ) *
          |sgn (uniSignBool s) *
              MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φq -
            MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φp| ≤
          (Nat.choose n t : ℝ) *
            (ε * MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φq) := by
        conv_lhs => rw [← hch_abs, ← abs_mul, hdiff_sum]
        calc
          |∑ y ∈ sliceY n t,
              (sgn ((sherstovHalfspace w).eval (Fin.append x y)) *
                  MvPolynomial.eval (cube01Emb (Fin.append x y)) q -
                MvPolynomial.eval (cube01Emb (Fin.append x y)) p)|
            ≤ ∑ y ∈ sliceY n t,
                |sgn ((sherstovHalfspace w).eval (Fin.append x y)) *
                    MvPolynomial.eval (cube01Emb (Fin.append x y)) q -
                  MvPolynomial.eval (cube01Emb (Fin.append x y)) p| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ y ∈ sliceY n t,
                ε * MvPolynomial.eval (cube01Emb (Fin.append x y)) q := by
              refine Finset.sum_le_sum fun y _ => ?_
              have hq_y := hqpos (Fin.append x y)
              have he_y := herr (Fin.append x y)
              have h_eq : sgn ((sherstovHalfspace w).eval (Fin.append x y)) *
                  MvPolynomial.eval (cube01Emb (Fin.append x y)) q -
                  MvPolynomial.eval (cube01Emb (Fin.append x y)) p =
                  (sgn ((sherstovHalfspace w).eval (Fin.append x y)) -
                    MvPolynomial.eval (cube01Emb (Fin.append x y)) p /
                    MvPolynomial.eval (cube01Emb (Fin.append x y)) q) *
                    MvPolynomial.eval (cube01Emb (Fin.append x y)) q := by
                field_simp [ne_of_gt hq_y]
              rw [h_eq, abs_mul, abs_of_pos hq_y]
              nlinarith
          _ = ε * ∑ y ∈ sliceY n t, MvPolynomial.eval (cube01Emb (Fin.append x y)) q := by
              rw [← Finset.mul_sum]
          _ = ε * ∑ y ∈ sliceY n t,
                MvPolynomial.eval (Sum.elim (cube01Emb x) (cube01Emb y)) q' := by
              congr 1; refine Finset.sum_congr rfl fun y _ => (hrename_eval q x y).symm
          _ = (Nat.choose n t : ℝ) *
                (ε * MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φq) := by
              rw [hQ_avg]; ring
      exact le_of_mul_le_mul_left hbound_sum hch_pos
    have hμ_supp_pos : ∃ x₀ : Fin n → Bool, 0 < μ s x₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ x : Fin n → Bool, μ s x ≤ 0 := Finset.sum_nonpos fun x _ => hall x
      linarith [hμ_sum s]
    obtain ⟨x₀, hx₀⟩ := hμ_supp_pos
    have hmod_x₀ : modWeightFn w s x₀ = true := by
      by_contra hfal
      have hfal' : modWeightFn w s x₀ = false := Bool.eq_false_iff.mpr hfal
      linarith [hμ_zero s x₀ hfal']
    have hQ_pos : 0 < Q_uni.eval (s : ℝ) := by
      rw [hQ_ev]
      have hterm0 : 0 < μ s x₀ *
          MvPolynomial.eval (Sum.elim (cube01Emb x₀) (fun _ => (s : ℝ))) Φq :=
        mul_pos hx₀ (hpoint x₀ hmod_x₀).1
      have hterm_nn : ∀ x : Fin n → Bool, 0 ≤ μ s x *
          MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φq := by
        intro x
        cases hmx : modWeightFn w s x
        · rw [hμ_zero s x hmx, zero_mul]
        · exact mul_nonneg (hμ_nn s x) (hpoint x hmx).1.le
      exact lt_of_lt_of_le hterm0
        (Finset.single_le_sum (fun x _ => hterm_nn x) (Finset.mem_univ x₀))
    refine ⟨hQ_pos, ?_⟩
    have herr_num : |sgn (uniSignBool s) * Q_uni.eval (s : ℝ) - P_uni.eval (s : ℝ)| ≤
        ε * Q_uni.eval (s : ℝ) := by
      rw [hQ_ev, hP_ev, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      calc
        |∑ x : Fin n → Bool, (sgn (uniSignBool s) *
            (μ s x * MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φq) -
            μ s x * MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φp)|
          ≤ ∑ x : Fin n → Bool, |sgn (uniSignBool s) *
              (μ s x * MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φq) -
              μ s x * MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φp| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : Fin n → Bool, ε * (μ s x *
              MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φq) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hfac : sgn (uniSignBool s) *
                (μ s x * MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φq) -
                μ s x * MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φp =
                μ s x * (sgn (uniSignBool s) *
                  MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φq -
                  MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φp) := by ring
            rw [hfac, abs_mul, abs_of_nonneg (hμ_nn s x)]
            cases hmx : modWeightFn w s x
            · rw [hμ_zero s x hmx, zero_mul, zero_mul, mul_zero]
            · calc
                μ s x * |sgn (uniSignBool s) *
                    MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φq -
                    MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φp|
                  ≤ μ s x * (ε * MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φq) :=
                    mul_le_mul_of_nonneg_left (hpoint x hmx).2 (hμ_nn s x)
                _ = ε * (μ s x * MvPolynomial.eval (Sum.elim (cube01Emb x) (fun _ => (s : ℝ))) Φq) := by
                    ring
    have hdiv_eq : sgn (uniSignBool s) - P_uni.eval (s : ℝ) / Q_uni.eval (s : ℝ) =
        (sgn (uniSignBool s) * Q_uni.eval (s : ℝ) - P_uni.eval (s : ℝ)) / Q_uni.eval (s : ℝ) := by
      field_simp [ne_of_gt hQ_pos]
    rw [hdiv_eq, abs_div, abs_of_pos hQ_pos]
    exact (div_le_iff₀ hQ_pos).mpr herr_num
  refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨hε0, mvOfPoly P_uni, mvOfPoly Q_uni,
    (totalDegree_mvOfPoly_le P_uni).trans hP_deg, (totalDegree_mvOfPoly_le Q_uni).trans hQ_deg,
    ?_, ?_⟩
  · rintro ⟨s, hs⟩
    rw [eval_mvOfPoly_uniEmb]
    exact (hmain_s s hs).1
  · rintro ⟨s, hs⟩
    rw [eval_mvOfPoly_uniEmb, eval_mvOfPoly_uniEmb]
    exact (hmain_s s hs).2

/-- **Rational Approximation Rate of Any Small-Weight Halfspace:**
For any `H : IntHalfspace m` with `2 * H.weight + 1 ≤ 2 ^ L`, its positive-denominator
rational approximation error satisfies `R^+(H, d) ≤ R^+({±1, ..., ±2^L}, d)`. -/
theorem intHalfspace_ratPosApproxErr_le_uni {m L : ℕ} (H : IntHalfspace m)
    (hW : 2 * H.weight + 1 ≤ ((2 ^ L : ℕ) : ℤ)) (d : ℕ) :
    let _ : Nonempty (intIntervalSupport (2 ^ L)) := ⟨⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by
          have hpow : (1 : ℤ) ≤ ((2 ^ L : ℕ) : ℤ) := by
            exact_mod_cast Nat.one_le_pow L 2 (by norm_num)
          linarith,
          by exact_mod_cast Nat.one_le_pow L 2 (by norm_num)⟩,
        by omega⟩⟩⟩
    ratPosApproxErr cube01Emb H.eval d ≤
      ratPosApproxErr (fun t : intIntervalSupport (2 ^ L) => uniEmb t.1)
        (fun t => uniSignBool t.1) d := by
  intro _
  have hne : ({ ε : ℝ | 0 ≤ ε ∧
      IsRatApproxAt (fun t : intIntervalSupport (2 ^ L) => uniEmb t.1)
        (fun t => uniSignBool t.1) d ε }).Nonempty :=
    ⟨1, by norm_num, isRatApproxAt_one _ _ d⟩
  refine csInf_le_csInf ⟨0, fun _ h => h.1⟩ hne ?_
  rintro ε ⟨h0, p, q, hp, hq, hpos, herr⟩
  let negMarginMv : MvPolynomial (Fin m) ℝ :=
    MvPolynomial.C (-1 : ℝ) - MvPolynomial.C (2 : ℝ) *
      ((∑ j : Fin m, MvPolynomial.C (H.w j : ℝ) * (1 - MvPolynomial.C (2 : ℝ) * MvPolynomial.X j)) -
        MvPolynomial.C (H.θ : ℝ))
  have hnm_deg : negMarginMv.totalDegree ≤ 1 := by
    dsimp only [negMarginMv]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_
      (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1))
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (by simp) ((MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; simp [MvPolynomial.totalDegree_X])))
  have hnm_eval : ∀ x : Fin m → Bool,
      MvPolynomial.eval (cube01Emb x) negMarginMv = -((H.margin x : ℤ) : ℝ) := by
    intro x
    simp only [negMarginMv, map_sub, map_mul, map_sum, MvPolynomial.eval_C, map_one,
      MvPolynomial.eval_X]
    rw [KOS04HalfspaceLearningAndPTFTheorem.IntHalfspace.margin,
      KOS04HalfspaceLearningAndPTFTheorem.IntHalfspace.form]
    push_cast
    have hsum : (∑ j : Fin m, (H.w j : ℝ) * (1 - 2 * cube01Emb x j)) =
        ∑ j : Fin m, (H.w j : ℝ) * (sgnZ (x j) : ℝ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      cases hx : x j
      · simp [hx, cube01Emb, sgnZ]
      · simp [hx, cube01Emb, sgnZ]; ring
    rw [hsum]
    ring
  have hsub : ∀ r : MvPolynomial Unit ℝ,
      (MvPolynomial.eval₂ MvPolynomial.C (fun _ => negMarginMv) r).totalDegree ≤ r.totalDegree :=
    fun r => totalDegree_eval₂_le_of_le_one _ (fun _ => hnm_deg) r
  have hev : ∀ (r : MvPolynomial Unit ℝ) (x : Fin m → Bool),
      MvPolynomial.eval (cube01Emb x) (MvPolynomial.eval₂ MvPolynomial.C (fun _ => negMarginMv) r) =
        MvPolynomial.eval (uniEmb (-H.margin x)) r := by
    intro r x
    rw [MvPolynomial.eval_eval₂]
    have hid : (MvPolynomial.eval (cube01Emb x)).comp MvPolynomial.C = RingHom.id ℝ := by
      ext c; simp
    rw [hid]
    congr 1
    funext _
    simp only [uniEmb]
    rw [Int.cast_neg]
    exact hnm_eval x
  have hmem_int : ∀ x : Fin m → Bool, -H.margin x ∈ intIntervalSupport (2 ^ L) := by
    intro x
    have hne0 : -H.margin x ≠ 0 := neg_ne_zero.mpr (H.margin_ne_zero x)
    have hbd : |-H.margin x| ≤ ((2 ^ L : ℕ) : ℤ) := by
      rw [abs_neg]
      exact le_trans (H.abs_margin_le x) hW
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hbd), hne0⟩
  have hbool : ∀ x : Fin m → Bool, uniSignBool (-H.margin x) = H.eval x := by
    intro x
    rw [Bool.eq_iff_iff, H.eval_eq_true_iff]
    simp only [uniSignBool, decide_eq_true_eq]
    omega
  refine ⟨h0, MvPolynomial.eval₂ MvPolynomial.C (fun _ => negMarginMv) p,
    MvPolynomial.eval₂ MvPolynomial.C (fun _ => negMarginMv) q,
    (hsub p).trans hp, (hsub q).trans hq, fun x => ?_, fun x => ?_⟩
  · rw [hev q x]; exact hpos ⟨-H.margin x, hmem_int x⟩
  · rw [hev p x, hev q x, ← hbool x]
    exact herr ⟨-H.margin x, hmem_int x⟩

private lemma sherstovHalfspace_weight_pow_bound {n : ℕ} (hn : 1000 ≤ n)
    (w : Fin n → Fin (2 ^ (n / 200 + 1))) :
    2 * (sherstovHalfspace w).weight + 1 ≤ ((2 ^ (4 * (n / 200)) : ℕ) : ℤ) := by
  have hw := sherstovHalfspace_weight_le w
  have h6n : 6 * n + 5 ≤ 2 ^ (3 * (n / 200) - 1) := by
    have hbase : ∀ m : ℕ, 5 ≤ m → 6 * (200 * m + 199) + 5 ≤ 2 ^ (3 * m - 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | @succ m hm ih =>
        have hexp : 3 * (m + 1) - 1 = (3 * m - 1) + 3 := by omega
        rw [hexp, pow_add]
        have : 2 ^ 3 = 8 := by norm_num
        rw [this]
        omega
    let m := n / 200
    have hm5 : 5 ≤ m := by omega
    have hn_le : n ≤ 200 * m + 199 := by dsimp only [m]; omega
    exact le_trans (by omega : 6 * n + 5 ≤ 6 * (200 * m + 199) + 5) (hbase m hm5)
  have hnat : 6 * n * 2 ^ (n / 200 + 1) + 5 ≤ 2 ^ (4 * (n / 200)) := by
    calc
      6 * n * 2 ^ (n / 200 + 1) + 5 ≤ (6 * n + 5) * 2 ^ (n / 200 + 1) := by
        have hp : 1 ≤ 2 ^ (n / 200 + 1) := Nat.one_le_pow _ 2 (by norm_num)
        nlinarith
      _ ≤ 2 ^ (3 * (n / 200) - 1) * 2 ^ (n / 200 + 1) :=
        Nat.mul_le_mul_right _ h6n
      _ = 2 ^ (4 * (n / 200)) := by
        rw [← pow_add, show (3 * (n / 200) - 1) + (n / 200 + 1) = 4 * (n / 200) by omega]
  have hnatZ : (6 * (n : ℤ) * ((2 ^ (n / 200 + 1) : ℕ) : ℤ) + 5) ≤
      ((2 ^ (4 * (n / 200)) : ℕ) : ℤ) := by exact_mod_cast hnat
  linarith

/-- **Tight `1 - exp(-Θ(n/d))` Two-Sided Rational Approximation Theorem (*Combinatorica* '13,
Theorem 4.3 + *SICOMP* '13, Theorem 5.3):**
For every `n ≥ 1000`, letting `k = n / 200`, there exist modular weights `w` such that the
`(2n)`-variable halfspace `sherstovHalfspace w` satisfies for every `1 ≤ d ≤ k`:
`1 - 16 exp(-(ln 2 / 2) * (k / d)) ≤ R^+(sherstovHalfspace w, d) ≤ 1 - (1/4) exp(-2 ln 2 * (4k / d))`. -/
theorem sherstovHalfspace_ratPosApproxErr_two_sided {n : ℕ} (hn : 1000 ≤ n) :
    let k := n / 200
    ∃ w : Fin n → Fin (2 ^ (k + 1)), ∀ d : ℕ, 1 ≤ d → d ≤ k →
      1 - 16 * Real.exp (-(Real.log 2 / 2) * ((k / d : ℕ) : ℝ)) ≤
        ratPosApproxErr cube01Emb (sherstovHalfspace w).eval d ∧
      ratPosApproxErr cube01Emb (sherstovHalfspace w).eval d ≤
        1 - (1 / 4 : ℝ) * Real.exp (-2 * Real.log 2 * (((4 * k) / d : ℕ) : ℝ)) := by
  intro k
  obtain ⟨w, hw⟩ := sherstovHalfspace_ratPosApproxErr_ge hn
  have hk_pos : 1 ≤ k := by dsimp only [k]; omega
  refine ⟨w, fun d hd hdk => ⟨?_, ?_⟩⟩
  · have h1 := (pow2_univariate_ratPosApproxErr_two_sided (k := k) hd hdk).1
    exact h1.trans (hw d hdk)
  · have hW := sherstovHalfspace_weight_pow_bound hn w
    have hle := intHalfspace_ratPosApproxErr_le_uni (sherstovHalfspace w) hW d
    have h2 := (pow2_univariate_ratPosApproxErr_two_sided (k := 4 * k) hd (by omega)).2
    exact hle.trans h2

/-- **Optimal `Ω(n)` Threshold Degree of Two Halfspaces (*Combinatorica* '13, Theorem 1.1):**
For every `m ≥ 10000`, there exists an explicit integer-weight halfspace `h = sherstovHalfspace w`
on `2 * m` variables (yielding `(2m + 2m)`-variable conjunction `h ∧ h`) such that:
1. `deg_±(h ∧ h) > m / 10000` (so `deg_±(h ∧ h) ≥ m / 10000 + 1 = Ω(n)`);
2. Every KP-lifted `8 * m`-bit halfspace `h_kp = kpLiftHalfspace h` likewise obeys
   `deg_±(h_kp ∧ h_kp) > m / 10000`;
3. An explicit threshold dual `ψ : (Fin (2 * m + 2 * m) → Bool) → ℝ` exists witnessing
   `IsThresholdDual (sgnFn (conjCubeBool h.eval h.eval)) (m / 10000) ψ`. -/
theorem sherstovTwoHalfspaces_thresholdDeg_gt {m : ℕ} (hm : 10000 ≤ m) :
    let k := m / 200
    let d := m / 10000
    ∃ w : Fin m → Fin (2 ^ (k + 1)),
      let h := sherstovHalfspace w
      let hkp := kpLiftHalfspace h
      1 ≤ d ∧
      ¬ HasThresholdDegLe (sgnFn (conjCubeBool h.eval h.eval)) d ∧
      ¬ HasThresholdDegLe (sgnFn (conjCubeBool hkp.eval hkp.eval)) d ∧
      (∃ ψ : (Fin ((m + m) + (m + m)) → Bool) → ℝ,
        IsThresholdDual (sgnFn (conjCubeBool h.eval h.eval)) d ψ) := by
  intro k d
  have hm_1000 : 1000 ≤ m := by omega
  obtain ⟨w, hw⟩ := sherstovHalfspace_ratPosApproxErr_ge hm_1000
  have hd_ge1 : 1 ≤ d := by dsimp only [d]; omega
  have h50d_le_k : 50 * d ≤ k := by dsimp only [k, d]; omega
  have h48d_le_k : 48 * d ≤ k := by omega
  have h4d_le_k : 4 * d ≤ k := by omega
  have hR4d : (3 / 4 : ℝ) ≤ ratPosApproxErr cube01Emb (sherstovHalfspace w).eval (4 * d) := by
    have h1 : (4096 ^ (4 * d) : ℕ) ≤ 2 ^ k := by
      have h12 : 4096 ^ (4 * d) = 2 ^ (48 * d) := by
        rw [show (4096 : ℕ) = 2 ^ 12 by norm_num, ← pow_mul]
        ring_nf
      rw [h12]
      exact Nat.pow_le_pow_right (by norm_num) h48d_le_k
    have huni := univariate_sign_lower_bound_three_quarters (N := 2 ^ k) (d := 4 * d) (Δ := 4096)
      (by omega) le_rfl h1
    exact huni.trans (hw (4 * d) h4d_le_k)
  have hR2d : (3 / 4 : ℝ) ≤ ratPosApproxErr cube01Emb (sherstovHalfspace w).eval (2 * d) :=
    hR4d.trans (ratPosApproxErr_mono_deg cube01Emb _ (by omega))
  have hnot : ¬ HasThresholdDegLe
      (sgnFn (conjCubeBool (sherstovHalfspace w).eval (sherstovHalfspace w).eval)) d := by
    intro hthr
    obtain ⟨z₀, hz₀⟩ := sherstovHalfspace_exists_true (by omega : 1 ≤ m) w
    have hconv := conjunction_cube_ratPosApproxErr_lt_one ⟨z₀, hz₀⟩ ⟨z₀, hz₀⟩ hthr
    linarith
  have hnot_kp : ¬ HasThresholdDegLe
      (sgnFn (conjCubeBool (kpLiftHalfspace (sherstovHalfspace w)).eval
        (kpLiftHalfspace (sherstovHalfspace w)).eval)) d :=
    fun h => hnot (hasThresholdDegLe_conj_le_kpLift _ _ h)
  have hdual := (thresholdDeg_gt_iff_exists_dual
    (sgnFn (conjCubeBool (sherstovHalfspace w).eval (sherstovHalfspace w).eval))
    (fun z => abs_sgn _) d).mp hnot
  exact ⟨w, hd_ge1, hnot, hnot_kp, hdual⟩

end HalfspaceReduction

end PNP.TwoHalfspaceCorrelationZeroingCore
