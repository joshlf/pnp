/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import PNP.BDDHP17CartanAndBlokhuisBounds

/-!
# Boralevi–van Doornmalen–Draisma–Hochstenbach–Plestenjak: Small Cases and Matrix Polynomials

This module formalizes Sections 6 and 7 of Ada Boralevi, Jasper van Doornmalen, Jan Draisma,
Michiel E. Hochstenbach, and Bor Plestenjak, *"Uniform determinantal representations"*,
*SIAM Journal on Applied Algebra and Geometry* **1** (2017), pp. 415–441
(`doi:10.1137/16M1085656`, `arXiv:1607.04873`).

## Main results

* **Section 1 (`2 × 2` and `3 × 3` singular pencils over every field, Propositions 6.1 and 6.2):**
  Proves inline (with no external pencil-classification axiom and no `char ≠ 2` restriction, hence
  valid over every field including `𝔽₂`) that every rank-`1` singular `2 × 2` pencil has a zero row
  or column after `SL₂ × SL₂` equivalence (`singular_pencil_2x2`) and every rank-`2` singular
  `3 × 3` pencil is equivalent to a 1-dimensional witness, a 2-dimensional witness, or a
  skew-symmetric pencil (`singular_pencil_3x3`).  Deduces the exact minimal sizes
  `N*(2, 2) = 3` (`proposition_6_1`) and `N*(3, 2) = 4` (`proposition_6_2`).
* **Section 2 (Small-degree bounds, Turán `(n, 4, 2)` systems, Example 6.3, repaired Table 6.2):**
  Proves `N*(n, 2) ≤ n + 1` and the corrected `N*(n, 3) ≤ 2n + 1` (fixing the `2n - 1` prose slip
  on p. 15); proves Turán's exact `T(n, 4, 2) = m n - 3 m (m + 1) / 2` (`m = ⌊n / 3⌋`) upper and
  lower bounds inline and deduces `N*(n, 4) ≤ 3 n + 1 + T(n, 4, 2)` (`example_6_3_deg4_bound`);
  and kernel-verifies Table 6.2 entries including the repaired `(3, 8)` entry (`y² z²` replacing
  the out-of-range `z² w²`) and repaired `(4, 6)` and `(4, 7)` entries.
* **Section 3 (Matrix polynomials, Theorem 7.1, Example 7.2, `4 × 4` counterexample, Def. 7.3):**
  Proves that any uniform representation triangularizable by unit-determinant polynomial matrices
  `Q, Z` lifts via Kronecker products to a determinantal representation of arbitrary `k × k`
  matrix polynomials (`theorem_7_1`), applies this to both the `2d + 1` and repaired `2d - 1`
  bivariate families (`example_7_2_size_2d_add_1`, `example_7_2_size_2d_sub_1`), formally verifies
  the non-commuting `4 × 4` block counterexample (`counterexN_det` vs. `counterexLifted_det_ne_one`),
  and states Definition 7.3 (`IsMinimalUniformDetRep`) with the corrected matrix symbol `Q`.
-/

set_option autoImplicit false

namespace PNP.BDDHP17SmallCasesAndMatrixPoly

open scoped BigOperators Matrix Kronecker
open MvPolynomial
open PNP.BDDHP17UniformDetCore
open PNP.BDDHP17CartanAndBlokhuisBounds

/-! ## Section 1: Singular `2 × 2` and `3 × 3` pencils and Propositions 6.1–6.2 -/

/-- Permutation matrix `(P_σ)_{ij} = [σ i = j]` over any commutative ring `K`. -/
def permMat {K : Type*} [CommRing K] {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i j => if σ i = j then 1 else 0

/-- The determinant of `permMat σ` is the sign of `σ`. -/
theorem det_permMat {K : Type*} [CommRing K] {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (permMat (K := K) σ).det = (Equiv.Perm.sign σ : K) := by
  have h : permMat (K := K) σ = (1 : Matrix (Fin N) (Fin N) K).submatrix σ id := by
    refine Matrix.ext fun i j => ?_
    simp [permMat, Matrix.one_apply]
  rw [h, Matrix.det_permute, Matrix.det_one, mul_one]

/-- Conjugating a diagonal matrix by `permMat σ` permutes its diagonal entries. -/
theorem permMat_mul_diagonal_mul_transpose {K : Type*} [CommRing K] {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (D : Fin N → K) :
    permMat (K := K) σ * Matrix.diagonal D * (permMat (K := K) σ)ᵀ = Matrix.diagonal (D ∘ σ) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat, Matrix.of_apply,
    Matrix.diagonal_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (σ i)]
  · rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : σ j ≠ σ i := fun h => hij (σ.injective h).symm
        simp [hij, hne]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    have h0 : ∑ x : Fin N, (if σ i = x then (1 : K) else 0) * (if x = k then D x else 0) = 0 := by
      rw [Finset.sum_eq_single (σ i)]
      · simp [Ne.symm hk]
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The rank of a diagonal matrix over a field equals its number of nonzero diagonal entries. -/
theorem rank_diagonal {K : Type*} [Field K] [DecidableEq K] {N : ℕ} (D : Fin N → K) :
    (Matrix.diagonal D).rank = (Finset.univ.filter fun i : Fin N => D i ≠ 0).card := by
  classical
  let nz := {i : Fin N // D i ≠ 0}
  have hrange : LinearMap.range (Matrix.diagonal D).mulVecLin =
      Submodule.span K (Set.range fun i : nz => (Pi.single i.1 (1 : K) : Fin N → K)) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : (Matrix.diagonal D).mulVecLin v =
          ∑ i : nz, (D i.1 * v i.1) • (Pi.single i.1 (1 : K) : Fin N → K) := by
        funext j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        by_cases hj : D j ≠ 0
        · rw [Finset.sum_eq_single (⟨j, hj⟩ : nz)]
          · simp
          · intro k _ hk
            have hne : k.1 ≠ j := fun h => hk (Subtype.ext h)
            simp [Pi.single_eq_of_ne (Ne.symm hne)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · push Not at hj
          rw [hj, zero_mul]
          refine (Finset.sum_eq_zero fun k _ => ?_).symm
          have hne : k.1 ≠ j := fun h => k.2 (h.symm ▸ hj)
          simp [Pi.single_eq_of_ne (Ne.symm hne)]
      rw [hv]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i.1 (D i.1)⁻¹, ?_⟩
      funext j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
      by_cases hj : j = i.1
      · subst hj; simp [i.2]
      · simp [Pi.single_eq_of_ne hj]
  have hli : LinearIndependent K (fun i : nz => (Pi.single i.1 (1 : K) : Fin N → K)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrFun hg i.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro k _ hk
      have hne : k.1 ≠ i.1 := fun h => hk (Subtype.ext h)
      simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.rank, hrange, finrank_span_eq_card hli, Fintype.card_subtype]

private theorem rank_mul_left_of_det_ne_zero {K : Type*} [Field K] {N : ℕ}
    {P A : Matrix (Fin N) (Fin N) K} (hP : P.det ≠ 0) : (P * A).rank = A.rank := by
  have hu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hP)
  obtain ⟨u, rfl⟩ := hu
  let e : (Fin N → K) ≃ₗ[K] (Fin N → K) :=
    LinearEquiv.ofLinearMap (u : Matrix (Fin N) (Fin N) K).mulVecLin
      (↑u⁻¹ : Matrix (Fin N) (Fin N) K).mulVecLin
      (LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec])
      (LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec])
  rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact (e.submoduleMap (LinearMap.range A.mulVecLin)).symm.finrank_eq

private theorem rank_mul_right_of_det_ne_zero {K : Type*} [Field K] {N : ℕ}
    {A Q : Matrix (Fin N) (Fin N) K} (hQ : Q.det ≠ 0) : (A * Q).rank = A.rank := by
  have hu : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr hQ)
  obtain ⟨u, rfl⟩ := hu
  have hsurj : LinearMap.range (u : Matrix (Fin N) (Fin N) K).mulVecLin = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨(↑u⁻¹ : Matrix (Fin N) (Fin N) K).mulVec y, ?_⟩
    simp [Matrix.mulVec_mulVec]
  rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ hsurj]

/-- **Normal form of `M₀(0) = A₀` under `SL_N × SL_N`.**  For every uniform determinantal
representation of size `N ≥ 1` over a field `K`, there exist `P, Q ∈ SL_N(K)` such that
`P * A₀ * Q = diag(1, …, 1, 0)`. -/
theorem exists_unit_normal_form_A0 {K : Type*} [Field K] {n d N : ℕ} (hN : 1 ≤ N)
    (rep : UniformDetRep K n d (Fin N)) :
    ∃ (P Q : Matrix (Fin N) (Fin N) K) (hP : P.det = 1) (hQ : Q.det = 1),
      (rep.mulLeftRight P Q (by rw [hP, hQ, mul_one])).A0 =
        Matrix.diagonal (fun i : Fin N => if i.1 + 1 = N then (0 : K) else 1) := by
  classical
  obtain ⟨L, L', D, hdiag⟩ :=
    Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal rep.A0
  let P0 := (L.map Matrix.TransvectionStruct.toMatrix).prod
  let Q0 := (L'.map Matrix.TransvectionStruct.toMatrix).prod
  have hP0 : P0.det = 1 := Matrix.TransvectionStruct.det_toMatrix_prod L
  have hQ0 : Q0.det = 1 := Matrix.TransvectionStruct.det_toMatrix_prod L'
  have hrkA0 : rep.A0.rank = N - 1 := by
    have hev : evalPencil rep.A0 rep.A (0 : Fin n → K) = rep.A0 := by
      refine Matrix.ext fun r s => ?_; simp [evalPencil]
    have h := rep.rank_evalPencil (0 : Fin n → K)
    rw [hev, Fintype.card_fin] at h
    exact h
  have hrkD : (Finset.univ.filter fun i : Fin N => D i ≠ 0).card = N - 1 := by
    rw [← rank_diagonal, ← hdiag,
      rank_mul_right_of_det_ne_zero (by rw [hQ0]; exact one_ne_zero),
      rank_mul_left_of_det_ne_zero (by rw [hP0]; exact one_ne_zero), hrkA0]
  have hzero_card : (Finset.univ.filter fun i : Fin N => D i = 0).card = 1 := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin N => D i = 0)
        (Finset.univ.filter fun i : Fin N => D i ≠ 0) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : (Finset.univ.filter fun i : Fin N => D i = 0) ∪
        (Finset.univ.filter fun i : Fin N => D i ≠ 0) = Finset.univ := by
      ext i; simp [em]
    have hcompl : (Finset.univ.filter fun i : Fin N => D i = 0).card +
        (Finset.univ.filter fun i : Fin N => D i ≠ 0).card = N := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i0, hi0_set⟩ := Finset.card_eq_one.mp hzero_card
  have hDi0 : D i0 = 0 := by
    have : i0 ∈ Finset.univ.filter fun i : Fin N => D i = 0 := by rw [hi0_set]; simp
    exact (Finset.mem_filter.mp this).2
  have hDne : ∀ i : Fin N, i ≠ i0 → D i ≠ 0 := by
    intro i hi h0
    have : i ∈ ({i0} : Finset (Fin N)) := by
      rw [← hi0_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
    exact hi (Finset.mem_singleton.mp this)
  let last : Fin N := ⟨N - 1, by omega⟩
  let σ : Equiv.Perm (Fin N) := Equiv.swap last i0
  let D' : Fin N → K := D ∘ σ
  have hD'last : D' last = 0 := by simp [D', σ, hDi0]
  have hD'ne : ∀ i : Fin N, i ≠ last → D' i ≠ 0 := by
    intro i hi
    exact hDne (σ i) fun h => hi (σ.injective (by simp [σ, h]))
  let sgn : K := (Equiv.Perm.sign σ : K)
  have hsgn_sq : sgn * sgn = 1 := by
    have hZ : ((Equiv.Perm.sign σ : ℤ) : K) * ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    exact hZ
  have hsgn_ne : sgn ≠ 0 := fun h => by rw [h, zero_mul] at hsgn_sq; exact zero_ne_one hsgn_sq
  let prodInv : K := ∏ i ∈ Finset.univ.erase last, (D' i)⁻¹
  have hprod_ne : prodInv ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
    inv_ne_zero (hD'ne i (Finset.ne_of_mem_erase hi))
  let cLast : K := (sgn * prodInv)⁻¹
  let E : Matrix (Fin N) (Fin N) K :=
    Matrix.diagonal fun i => if i = last then cLast else (D' i)⁻¹
  let EQ : Matrix (Fin N) (Fin N) K :=
    Matrix.diagonal fun i => if i = last then sgn else 1
  let P : Matrix (Fin N) (Fin N) K := E * permMat σ * P0
  let Q : Matrix (Fin N) (Fin N) K := Q0 * (permMat σ)ᵀ * EQ
  have hE_det : E.det = cLast * prodInv := by
    rw [Matrix.det_diagonal, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
    simp only [ite_true]
    congr 1
    refine Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
  have hEQ_det : EQ.det = sgn := by
    rw [Matrix.det_diagonal, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
    simp only [ite_true]
    have h1 : ∏ i ∈ Finset.univ.erase last, (if i = last then sgn else (1 : K)) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [Finset.ne_of_mem_erase hi]
    rw [h1, mul_one]
  have hP : P.det = 1 := by
    simp only [P, Matrix.det_mul, hE_det, det_permMat, hP0, mul_one]
    change cLast * prodInv * sgn = 1
    have hne : sgn * prodInv ≠ 0 := mul_ne_zero hsgn_ne hprod_ne
    calc cLast * prodInv * sgn = (sgn * prodInv)⁻¹ * (sgn * prodInv) := by simp only [cLast]; ring
      _ = 1 := inv_mul_cancel₀ hne
  have hQ : Q.det = 1 := by
    simp only [Q, Matrix.det_mul, Matrix.det_transpose, det_permMat, hQ0, one_mul, hEQ_det]
    exact hsgn_sq
  refine ⟨P, Q, hP, hQ, ?_⟩
  change P * rep.A0 * Q = _
  have hmul : P * rep.A0 * Q = E * Matrix.diagonal D' * EQ := by
    calc P * rep.A0 * Q
        = E * (permMat σ * (P0 * rep.A0 * Q0) * (permMat σ)ᵀ) * EQ := by
            simp only [P, Q, Matrix.mul_assoc]
      _ = E * (permMat σ * Matrix.diagonal D * (permMat σ)ᵀ) * EQ := by rw [hdiag]
      _ = E * Matrix.diagonal D' * EQ := by rw [permMat_mul_diagonal_mul_transpose]
  rw [hmul]
  refine Matrix.ext fun i j => ?_
  simp only [E, EQ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    by_cases hil : i = last
    · subst hil
      have hlast : last.1 + 1 = N := by dsimp [last]; omega
      simp [hlast, hD'last]
    · have hne : i.1 + 1 ≠ N := fun h => hil (Fin.ext (by dsimp [last]; omega))
      simp [hil, hne, inv_mul_cancel₀ (hD'ne i hil)]
  · simp [hij]

/-- Homogeneous linear form `∑ i, v i · x_i` associated to a coefficient vector `v : Fin n → K`. -/
noncomputable def linForm {K : Type*} [CommRing K] {n : ℕ} (v : Fin n → K) :
    MvPolynomial (Fin n) K :=
  ∑ i : Fin n, C (v i) * X i

/-- `linForm v` is homogeneous of degree `1`. -/
theorem isHomogeneous_linForm {K : Type*} [CommRing K] {n : ℕ} (v : Fin n → K) :
    (linForm v).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
    simpa using (MvPolynomial.isHomogeneous_X K i).C_mul (v i)

/-- `linForm v` has total degree at most `1`. -/
theorem linForm_mem_F1 {K : Type*} [CommRing K] {n : ℕ} (v : Fin n → K) :
    linForm v ∈ restrictTotalDegree (Fin n) K 1 :=
  (mem_restrictTotalDegree _ _ _).mpr (isHomogeneous_linForm v).totalDegree_le

/-- The coefficient of `x_i` in `linForm v` is `v i`. -/
theorem coeff_linForm_single {K : Type*} [CommRing K] {n : ℕ} (v : Fin n → K) (i : Fin n) :
    (linForm v).coeff (Finsupp.single i 1) = v i := by
  rw [linForm, coeff_sum]
  rw [Finset.sum_eq_single i]
  · simp [coeff_C_mul, coeff_X]
  · intro j _ hj
    rw [coeff_C_mul, coeff_X]
    have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun h =>
      hj ((Finsupp.single_left_inj (by norm_num : (1 : ℕ) ≠ 0)).mp h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `linForm v = 0` iff `v = 0`. -/
theorem linForm_eq_zero_iff {K : Type*} [CommRing K] {n : ℕ} {v : Fin n → K} :
    linForm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have := congrArg (fun p : MvPolynomial (Fin n) K => p.coeff (Finsupp.single i 1)) h
    simpa [coeff_linForm_single] using this
  · rintro rfl; simp [linForm]

/-- If `p₁ + p₂ + p₃ = 0` with `p_k` homogeneous of degree `k` (`k = 1, 2, 3`), then
`p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0` over any commutative ring `K`. -/
theorem isHomogeneous_123_eq_zero {K : Type*} [CommRing K] {n : ℕ}
    {p1 p2 p3 : MvPolynomial (Fin n) K}
    (h1 : p1.IsHomogeneous 1) (h2 : p2.IsHomogeneous 2) (h3 : p3.IsHomogeneous 3)
    (hsum : p1 + p2 + p3 = 0) : p1 = 0 ∧ p2 = 0 ∧ p3 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext d
    by_cases hd : d.degree = 1
    · have h := congrArg (fun p : MvPolynomial (Fin n) K => p.coeff d) hsum
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
      change (p1.coeff d + p2.coeff d) + p3.coeff d = 0 at h
      rw [h2.coeff_eq_zero (by omega), h3.coeff_eq_zero (by omega)] at h
      simpa using h
    · simpa using h1.coeff_eq_zero hd
  · ext d
    by_cases hd : d.degree = 2
    · have h := congrArg (fun p : MvPolynomial (Fin n) K => p.coeff d) hsum
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
      change (p1.coeff d + p2.coeff d) + p3.coeff d = 0 at h
      rw [h1.coeff_eq_zero (by omega), h3.coeff_eq_zero (by omega)] at h
      simpa using h
    · simpa using h2.coeff_eq_zero hd
  · ext d
    by_cases hd : d.degree = 3
    · have h := congrArg (fun p : MvPolynomial (Fin n) K => p.coeff d) hsum
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
      change (p1.coeff d + p2.coeff d) + p3.coeff d = 0 at h
      rw [h1.coeff_eq_zero (by omega), h2.coeff_eq_zero (by omega)] at h
      simpa using h
    · simpa using h3.coeff_eq_zero hd

/-- The hyperplane-elimination `K`-algebra endomorphism killing `linForm u` when `u i0 ≠ 0`:
sends `X i0 ↦ - (u i0)⁻¹ ∑_{k ≠ i0} u k · X k` and fixes `X j` for `j ≠ i0`. -/
noncomputable def linKernelHom {K : Type*} [Field K] {n : ℕ} (u : Fin n → K) (i0 : Fin n) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun j =>
    if j = i0 then -(C (u i0)⁻¹ * ∑ k ∈ Finset.univ.erase i0, C (u k) * X k) else X j

/-- Action of `linKernelHom u i0` on any linear form `linForm w`. -/
theorem linKernelHom_linForm {K : Type*} [Field K] {n : ℕ} (u w : Fin n → K) (i0 : Fin n) :
    linKernelHom u i0 (linForm w) =
      ∑ k ∈ Finset.univ.erase i0, C (w k - w i0 * (u i0)⁻¹ * u k) * X k := by
  simp only [linForm, linKernelHom, map_sum, map_mul, aeval_C, aeval_X, ← C_eq_algebraMap]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
  simp only [ite_true]
  have hrest : ∑ k ∈ Finset.univ.erase i0,
      C (w k) * (if k = i0 then -(C (u i0)⁻¹ * ∑ j ∈ Finset.univ.erase i0, C (u j) * X j)
        else X k) =
      ∑ k ∈ Finset.univ.erase i0, C (w k) * X k :=
    Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
  rw [hrest, mul_neg, ← mul_assoc, ← map_mul, Finset.mul_sum, ← Finset.sum_neg_distrib,
    add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← map_mul, ← neg_mul, ← add_mul, ← map_neg, ← map_add, ← sub_eq_add_neg]

/-- `linKernelHom u i0` annihilates `linForm u` whenever `u i0 ≠ 0`. -/
theorem linKernelHom_linForm_self {K : Type*} [Field K] {n : ℕ} {u : Fin n → K} {i0 : Fin n}
    (hi0 : u i0 ≠ 0) : linKernelHom u i0 (linForm u) = 0 := by
  rw [linKernelHom_linForm]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp [mul_inv_cancel₀ hi0]

/-- `linKernelHom u i0 (linForm w) = 0` iff `linForm w` is a scalar multiple of `linForm u`. -/
theorem linKernelHom_linForm_eq_zero_iff {K : Type*} [Field K] {n : ℕ} {u w : Fin n → K}
    {i0 : Fin n} (hi0 : u i0 ≠ 0) :
    linKernelHom u i0 (linForm w) = 0 ↔ ∃ μ : K, linForm w = C μ * linForm u := by
  constructor
  · intro h
    rw [linKernelHom_linForm] at h
    refine ⟨w i0 * (u i0)⁻¹, ?_⟩
    rw [linForm, linForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, ← map_mul]
    congr 2
    by_cases hk : k = i0
    · subst hk; field_simp [hi0]
    · have hc := congrArg (fun p : MvPolynomial (Fin n) K => p.coeff (Finsupp.single k 1)) h
      rw [coeff_sum] at hc
      change (∑ x ∈ Finset.univ.erase i0, _) = 0 at hc
      rw [Finset.sum_eq_single k] at hc
      · simp only [coeff_C_mul, coeff_X, ite_true, mul_one] at hc
        exact sub_eq_zero.mp hc
      · intro j _ hjk
        rw [coeff_C_mul, coeff_X]
        have hne : Finsupp.single j 1 ≠ Finsupp.single k 1 := fun heq =>
          hjk ((Finsupp.single_left_inj (by norm_num : (1 : ℕ) ≠ 0)).mp heq)
        simp [hne]
      · intro hnk; exact absurd (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) hnk
  · rintro ⟨μ, hμ⟩
    rw [hμ, map_mul, linKernelHom_linForm_self hi0, mul_zero]

/-- **Elementary linear-factor divisibility (all fields, zero UFD machinery).**  If `u, v, w, z`
are homogeneous linear forms over a field `K` with `u ≠ 0` and `u * v = w * z`, then either `w` or
`z` is a scalar multiple of `u`. -/
theorem linForm_mul_eq_linForm_mul {K : Type*} [Field K] {n : ℕ} {u v w z : Fin n → K}
    (hu : linForm u ≠ 0) (heq : linForm u * linForm v = linForm w * linForm z) :
    (∃ μ : K, linForm w = C μ * linForm u) ∨ (∃ μ : K, linForm z = C μ * linForm u) := by
  have hex : ∃ i0 : Fin n, u i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (linForm_eq_zero_iff.mpr (funext h))
  obtain ⟨i0, hi0⟩ := hex
  have hmul : linKernelHom u i0 (linForm w) * linKernelHom u i0 (linForm z) = 0 := by
    rw [← map_mul, ← heq, map_mul, linKernelHom_linForm_self hi0, zero_mul]
  rcases mul_eq_zero.mp hmul with hw | hz
  · exact Or.inl ((linKernelHom_linForm_eq_zero_iff hi0).mp hw)
  · exact Or.inr ((linKernelHom_linForm_eq_zero_iff hi0).mp hz)

/-- **Inline `2 × 2` singular pencil classification (all fields).**  For any `2 × 2` uniform
determinantal representation over a field `K`, there exist `P, Q ∈ SL₂(K)` such that `P M₀ Q` has
either a zero second row or a zero second column. -/
theorem singular_pencil_2x2 {K : Type*} [Field K] {n d : ℕ}
    (rep : UniformDetRep K n d (Fin 2)) :
    ∃ (P Q : Matrix (Fin 2) (Fin 2) K) (hP : P.det = 1) (hQ : Q.det = 1),
      (∀ j : Fin 2, (rep.mulLeftRight P Q (by rw [hP, hQ, mul_one])).M0 1 j = 0) ∨
      (∀ i : Fin 2, (rep.mulLeftRight P Q (by rw [hP, hQ, mul_one])).M0 i 1 = 0) := by
  obtain ⟨P, Q, hP, hQ, hA0⟩ := exists_unit_normal_form_A0 (by norm_num : 1 ≤ 2) rep
  let rep' := rep.mulLeftRight P Q (by rw [hP, hQ, mul_one])
  refine ⟨P, Q, hP, hQ, ?_⟩
  let a := linForm (fun i => rep'.A i 0 0)
  let b := linForm (fun i => rep'.A i 0 1)
  let c := linForm (fun i => rep'.A i 1 0)
  let e := linForm (fun i => rep'.A i 1 1)
  have hM00 : rep'.M0 0 0 = 1 + a := by
    simp [UniformDetRep.M0, pencil, hA0, a, linForm, rep']
  have hM01 : rep'.M0 0 1 = b := by
    simp [UniformDetRep.M0, pencil, hA0, b, linForm, rep']
  have hM10 : rep'.M0 1 0 = c := by
    simp [UniformDetRep.M0, pencil, hA0, c, linForm, rep']
  have hM11 : rep'.M0 1 1 = e := by
    simp [UniformDetRep.M0, pencil, hA0, e, linForm, rep']
  have hdet : e + (a * e - b * c) + 0 = 0 := by
    have h0 := rep'.det_M0
    rw [Matrix.det_fin_two, hM00, hM01, hM10, hM11] at h0
    linear_combination h0
  have hsplit := isHomogeneous_123_eq_zero (isHomogeneous_linForm _)
    (((isHomogeneous_linForm _).mul (isHomogeneous_linForm _)).sub
      ((isHomogeneous_linForm _).mul (isHomogeneous_linForm _)))
    (MvPolynomial.isHomogeneous_zero _ _ 3) hdet
  have he0 : e = 0 := hsplit.1
  have hbc : b * c = 0 := by
    have h2 : a * e - b * c = 0 := hsplit.2.1
    linear_combination -h2 + a * he0
  rcases mul_eq_zero.mp hbc with hb0 | hc0
  · refine Or.inr fun i => ?_
    fin_cases i
    · simp [rep', hM01, hb0]
    · simp [rep', hM11, he0]
  · refine Or.inl fun j => ?_
    fin_cases j
    · simp [rep', hM10, hc0]
    · simp [rep', hM11, he0]

private theorem choose_le_of_zero_row_M0 {K : Type*} [Field K] {n d N : ℕ}
    (rep : UniformDetRep K n d (Fin N)) (i0 : Fin N) (hrow : ∀ j, rep.M0 i0 j = 0) :
    (n + d).choose n ≤ N * n + 1 := by
  have h0 : ∀ j, rep.A0 i0 j = 0 := fun j => by
    have h := congrArg (MvPolynomial.eval (0 : Fin n → K)) (hrow j)
    simpa [UniformDetRep.M0, pencil] using h
  have h1 : ∀ m j, rep.A m i0 j = 0 := fun m j => by
    have h := congrArg (fun p : MvPolynomial (Fin n) K => p.coeff (Finsupp.single m 1)) (hrow j)
    have hlin : rep.M0 i0 j = C (rep.A0 i0 j) + linForm (fun t => rep.A t i0 j) := by
      simp [UniformDetRep.M0, pencil, linForm]
    rw [hlin, h0 j, map_zero, zero_add, coeff_linForm_single] at h
    exact h
  exact rep.choose_le_of_zero_row i0 h0 h1

/-- **Proposition 6.1.**  Over every field `K` (including `𝔽₂`), `N*(2, 2) = 3`. -/
theorem proposition_6_1 (K : Type*) [Field K] : minUniformDetSize K 2 2 = 3 := by
  have h3 : HasUniformDetRep K 2 2 3 := by
    simpa using example_5_3_hasUniformDetRep K (d := 2) (by norm_num)
  refine le_antisymm (minUniformDetSize_le h3) (le_minUniformDetSize h3 fun N ⟨rep⟩ => ?_)
  by_contra hlt
  have hle : N ≤ 2 := by omega
  interval_cases N
  · have := rep.choose_le; simp [Nat.choose] at this
  · have := rep.choose_le; simp [Nat.choose] at this
  · obtain ⟨P, Q, hP, hQ, hrow | hcol⟩ := singular_pencil_2x2 rep
    · have h := choose_le_of_zero_row_M0 (rep.mulLeftRight P Q (by rw [hP, hQ, mul_one])) 1 hrow
      simp [Nat.choose] at h
    · have h := choose_le_of_zero_row_M0
        (rep.mulLeftRight P Q (by rw [hP, hQ, mul_one])).transpose 1 fun j => by
          simpa [UniformDetRep.transpose, UniformDetRep.M0, pencil] using hcol j
      simp [Nat.choose] at h

/-- **Inline `3 × 3` singular pencil classification (all fields, including `𝔽₂`).**  For any `3 × 3`
uniform determinantal representation over a field `K`, one of four normal forms holds:
1. a `1`-dimensional row witness (`M₀` has row `2` identically `0` after `SL₃ × SL₃`),
2. a `1`-dimensional column witness (`M₀` has column `2` identically `0` after `SL₃ × SL₃`),
3. a `2`-dimensional witness (`M₀` has top-left `2 × 2` zero block after `SL₃ × SL₃`), or
4. a skew-symmetric pencil `P M₀ Q = [[0, q, c], [-q, 0, f], [-c, -f, 0]]` with `P, Q ∈ GL₃(K)`
   and `q, c, f ∈ F₁`. -/
theorem singular_pencil_3x3 {K : Type*} [Field K] {n d : ℕ}
    (rep : UniformDetRep K n d (Fin 3)) :
    (∃ (P Q : Matrix (Fin 3) (Fin 3) K) (hP : P.det = 1) (hQ : Q.det = 1),
      ∀ j : Fin 3, (rep.mulLeftRight P Q (by rw [hP, hQ, mul_one])).M0 2 j = 0) ∨
    (∃ (P Q : Matrix (Fin 3) (Fin 3) K) (hP : P.det = 1) (hQ : Q.det = 1),
      ∀ i : Fin 3, (rep.mulLeftRight P Q (by rw [hP, hQ, mul_one])).M0 i 2 = 0) ∨
    (∃ (P Q : Matrix (Fin 3) (Fin 3) K) (hP : P.det = 1) (hQ : Q.det = 1),
      ∀ r : Fin 3, r.1 < 2 → ∀ s : Fin 3, s.1 < 2 →
        (rep.mulLeftRight P Q (by rw [hP, hQ, mul_one])).M0 r s = 0) ∨
    (∃ (P Q : Matrix (Fin 3) (Fin 3) K), IsUnit P.det ∧ IsUnit Q.det ∧
      ∃ q c f : MvPolynomial (Fin n) K,
        q ∈ restrictTotalDegree (Fin n) K 1 ∧
        c ∈ restrictTotalDegree (Fin n) K 1 ∧
        f ∈ restrictTotalDegree (Fin n) K 1 ∧
        P.map C * rep.M0 * Q.map C = !![0, q, c; -q, 0, f; -c, -f, 0]) := by
  obtain ⟨P0, Q0, hP0, hQ0, hA0⟩ := exists_unit_normal_form_A0 (by norm_num : 1 ≤ 3) rep
  let R := rep.mulLeftRight P0 Q0 (by rw [hP0, hQ0, mul_one])
  have hmulR : ∀ (L U : Matrix (Fin 3) (Fin 3) K) (hL : L.det = 1) (hU : U.det = 1),
      (R.mulLeftRight L U (by rw [hL, hU, mul_one])).M0 =
        (rep.mulLeftRight (L * P0) (Q0 * U) (by simp [hL, hP0, hQ0, hU])).M0 := by
    intro L U hL hU
    simp only [R, UniformDetRep.M0_mulLeftRight, Matrix.map_mul, Matrix.mul_assoc]
  let va := fun i => R.A i 0 0
  let vb := fun i => R.A i 0 1
  let vc := fun i => R.A i 0 2
  let vd := fun i => R.A i 1 0
  let ve := fun i => R.A i 1 1
  let vf := fun i => R.A i 1 2
  let vg := fun i => R.A i 2 0
  let vh := fun i => R.A i 2 1
  let vp := fun i => R.A i 2 2
  let a := linForm va; let b := linForm vb; let c := linForm vc
  let dd := linForm vd; let e := linForm ve; let f := linForm vf
  let g := linForm vg; let h := linForm vh; let p := linForm vp
  have h00 : R.M0 0 0 = 1 + a := by simp [UniformDetRep.M0, pencil, hA0, a, va, linForm, R]
  have h01 : R.M0 0 1 = b := by simp [UniformDetRep.M0, pencil, hA0, b, vb, linForm, R]
  have h02 : R.M0 0 2 = c := by simp [UniformDetRep.M0, pencil, hA0, c, vc, linForm, R]
  have h10 : R.M0 1 0 = dd := by simp [UniformDetRep.M0, pencil, hA0, dd, vd, linForm, R]
  have h11 : R.M0 1 1 = 1 + e := by simp [UniformDetRep.M0, pencil, hA0, e, ve, linForm, R]
  have h12 : R.M0 1 2 = f := by simp [UniformDetRep.M0, pencil, hA0, f, vf, linForm, R]
  have h20 : R.M0 2 0 = g := by simp [UniformDetRep.M0, pencil, hA0, g, vg, linForm, R]
  have h21 : R.M0 2 1 = h := by simp [UniformDetRep.M0, pencil, hA0, h, vh, linForm, R]
  have h22 : R.M0 2 2 = p := by simp [UniformDetRep.M0, pencil, hA0, p, vp, linForm, R]
  have hdet : p + ((a + e) * p - (c * g + f * h)) +
      (a * e * p - b * dd * p + b * f * g + c * dd * h - e * c * g - a * f * h) = 0 := by
    have h0 := R.det_M0
    rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22] at h0
    linear_combination h0
  have h1 : p.IsHomogeneous 1 := isHomogeneous_linForm vp
  have h2 : ((a + e) * p - (c * g + f * h)).IsHomogeneous 2 :=
    (((isHomogeneous_linForm va).add (isHomogeneous_linForm ve)).mul h1).sub
      (((isHomogeneous_linForm vc).mul (isHomogeneous_linForm vg)).add
        ((isHomogeneous_linForm vf).mul (isHomogeneous_linForm vh)))
  have h3 : (a * e * p - b * dd * p + b * f * g + c * dd * h - e * c * g - a * f * h).IsHomogeneous 3 :=
    ((((((isHomogeneous_linForm va).mul (isHomogeneous_linForm ve)).mul h1).sub
      (((isHomogeneous_linForm vb).mul (isHomogeneous_linForm vd)).mul h1)).add
      (((isHomogeneous_linForm vb).mul (isHomogeneous_linForm vf)).mul (isHomogeneous_linForm vg))).add
      (((isHomogeneous_linForm vc).mul (isHomogeneous_linForm vd)).mul (isHomogeneous_linForm vh))).sub
      (((isHomogeneous_linForm ve).mul (isHomogeneous_linForm vc)).mul (isHomogeneous_linForm vg)) |>.sub
      (((isHomogeneous_linForm va).mul (isHomogeneous_linForm vf)).mul (isHomogeneous_linForm vh))
  have ⟨hp0, hq2, hq3⟩ := isHomogeneous_123_eq_zero h1 h2 h3 hdet
  have hcgfh : c * g + f * h = 0 := by
    rw [hp0, mul_zero, zero_sub, neg_eq_zero] at hq2; exact hq2
  have hcubic : b * f * g + c * dd * h + (e - a) * f * h = 0 := by
    have hcg : c * g = -(f * h) := eq_neg_of_add_eq_zero_left hcgfh
    rw [hp0, mul_zero, mul_zero, sub_zero, zero_add] at hq3
    linear_combination hq3 + e * hcgfh
  -- Helper for 2D witness when `(1, 0), (1, 2), (2, 0), (2, 2)` vanish after `L, U`.
  have h2D_12_02 : ∀ (L U : Matrix (Fin 3) (Fin 3) K) (hL : L.det = 1) (hU : U.det = 1),
      (L.map (C : K →+* MvPolynomial (Fin n) K) * R.M0 *
        U.map (C : K →+* MvPolynomial (Fin n) K)) 1 0 = 0 →
      (L.map (C : K →+* MvPolynomial (Fin n) K) * R.M0 *
        U.map (C : K →+* MvPolynomial (Fin n) K)) 1 2 = 0 →
      (L.map (C : K →+* MvPolynomial (Fin n) K) * R.M0 *
        U.map (C : K →+* MvPolynomial (Fin n) K)) 2 0 = 0 →
      (L.map (C : K →+* MvPolynomial (Fin n) K) * R.M0 *
        U.map (C : K →+* MvPolynomial (Fin n) K)) 2 2 = 0 →
      ∃ (P Q : Matrix (Fin 3) (Fin 3) K) (hP : P.det = 1) (hQ : Q.det = 1),
        ∀ r : Fin 3, r.1 < 2 → ∀ s : Fin 3, s.1 < 2 →
          (rep.mulLeftRight P Q (by rw [hP, hQ, mul_one])).M0 r s = 0 := by
    intro L U hL hU z10 z12 z20 z22
    let Pp : Matrix (Fin 3) (Fin 3) K := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
    let Qp : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 0, 0, -1; 0, 1, 0]
    have hPp : Pp.det = 1 := by simp [Pp, Matrix.det_fin_three]
    have hQp : Qp.det = 1 := by simp [Qp, Matrix.det_fin_three]
    refine ⟨Pp * L * P0, Q0 * (U * Qp), by simp [hPp, hL, hP0], by simp [hQ0, hU, hQp], ?_⟩
    have hM : (rep.mulLeftRight (Pp * L * P0) (Q0 * (U * Qp))
        (by simp [hPp, hL, hP0, hQ0, hU, hQp])).M0 =
        Pp.map (C : K →+* MvPolynomial (Fin n) K) *
          (L.map (C : K →+* MvPolynomial (Fin n) K) * R.M0 *
            U.map (C : K →+* MvPolynomial (Fin n) K)) *
          Qp.map (C : K →+* MvPolynomial (Fin n) K) := by
      simp only [UniformDetRep.M0_mulLeftRight, R, Matrix.map_mul, Matrix.mul_assoc]
    rw [hM]
    set M' := L.map (C : K →+* MvPolynomial (Fin n) K) * R.M0 *
      U.map (C : K →+* MvPolynomial (Fin n) K)
    intro r hr s hs
    fin_cases r <;> fin_cases s <;>
      (dsimp at hr hs; first | omega |
        simp [Pp, Qp, Matrix.mul_apply, Fin.sum_univ_three, z10, z12, z20, z22])
  -- Case split on whether any of `c, f, g, h` is zero.
  by_cases hc0 : c = 0
  · rw [hc0, zero_mul, zero_add] at hcgfh
    rcases mul_eq_zero.mp hcgfh with hf0 | hh0
    · refine Or.inr (Or.inl ⟨P0, Q0, hP0, hQ0, fun i => ?_⟩)
      fin_cases i <;> simp [R, h02, h12, h22, hc0, hf0, hp0]
    · rw [hc0, hh0] at hcubic
      have hbfg : b * f * g = 0 := by simpa using hcubic
      rcases mul_eq_zero.mp hbfg with hbf | hg0
      · rcases mul_eq_zero.mp hbf with hb0 | hf0
        · refine Or.inr (Or.inr (Or.inl ?_))
          let Pp : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 0, 0, 1; 0, -1, 0]
          let Qp : Matrix (Fin 3) (Fin 3) K := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
          have hPp : Pp.det = 1 := by simp [Pp, Matrix.det_fin_three]
          have hQp : Qp.det = 1 := by simp [Qp, Matrix.det_fin_three]
          refine ⟨Pp * P0, Q0 * Qp, by simp [hPp, hP0], by simp [hQ0, hQp], ?_⟩
          rw [← hmulR Pp Qp hPp hQp, UniformDetRep.M0_mulLeftRight]
          intro r hr s hs
          fin_cases r <;> fin_cases s <;>
            (dsimp at hr hs; first | omega |
              simp [Pp, Qp, Matrix.mul_apply, Fin.sum_univ_three, h01, h02, h21, h22,
                hb0, hc0, hh0, hp0])
        · refine Or.inr (Or.inl ⟨P0, Q0, hP0, hQ0, fun i => ?_⟩)
          fin_cases i <;> simp [R, h02, h12, h22, hc0, hf0, hp0]
      · refine Or.inl ⟨P0, Q0, hP0, hQ0, fun j => ?_⟩
        fin_cases j <;> simp [R, h20, h21, h22, hg0, hh0, hp0]
  · by_cases hf0 : f = 0
    · rw [hf0, zero_mul, add_zero] at hcgfh
      have hg0 : g = 0 := (mul_eq_zero.mp hcgfh).resolve_left hc0
      rw [hf0, hg0] at hcubic
      have hcdh : c * dd * h = 0 := by simpa using hcubic
      rcases mul_eq_zero.mp hcdh with hcd | hh0
      · have hd0 : dd = 0 := (mul_eq_zero.mp hcd).resolve_left hc0
        have h1m : (1 : Matrix (Fin 3) (Fin 3) K).map (C : K →+* MvPolynomial (Fin n) K) = 1 :=
          Matrix.ext fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h]
        refine Or.inr (Or.inr (Or.inl (h2D_12_02 1 1 Matrix.det_one Matrix.det_one ?_ ?_ ?_ ?_)))
        · rw [h1m, Matrix.one_mul, Matrix.mul_one, h10, hd0]
        · rw [h1m, Matrix.one_mul, Matrix.mul_one, h12, hf0]
        · rw [h1m, Matrix.one_mul, Matrix.mul_one, h20, hg0]
        · rw [h1m, Matrix.one_mul, Matrix.mul_one, h22, hp0]
      · refine Or.inl ⟨P0, Q0, hP0, hQ0, fun j => ?_⟩
        fin_cases j <;> simp [R, h20, h21, h22, hg0, hh0, hp0]
    · by_cases hg0 : g = 0
      · rw [hg0, mul_zero, zero_add] at hcgfh
        have hh0 : h = 0 := (mul_eq_zero.mp hcgfh).resolve_left hf0
        refine Or.inl ⟨P0, Q0, hP0, hQ0, fun j => ?_⟩
        fin_cases j <;> simp [R, h20, h21, h22, hg0, hh0, hp0]
      · by_cases hh0 : h = 0
        · rw [hh0, mul_zero, add_zero] at hcgfh
          have hg0' : g = 0 := (mul_eq_zero.mp hcgfh).resolve_left hc0
          exact absurd hg0' hg0
        · -- All four of `c, f, g, h` are nonzero.
          have hprod : linForm vc * linForm vg = linForm (-vf) * linForm vh := by
            have hneg : linForm (-vf) = -f := by simp [f, linForm]
            rw [hneg]
            change c * g = -f * h
            linear_combination hcgfh
          rcases linForm_mul_eq_linForm_mul hc0 hprod with ⟨μ, hμ⟩ | ⟨lam, hlam⟩
          · -- Subcase B1: `f = (-μ) • c`.
            let lam : K := -μ
            have hf_eq : f = C lam * c := by
              have hneg : linForm (-vf) = -f := by simp [f, linForm]
              rw [hneg] at hμ
              change -f = C μ * c at hμ
              simp only [lam, map_neg]
              linear_combination -hμ
            have hg_eq : g = -(C lam * h) := by
              have hc' : c * (g + C lam * h) = 0 := by
                linear_combination hcgfh - h * hf_eq
              exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hc').resolve_left hc0)
            have hlin_rel : dd - C lam * a + C lam * e - C (lam * lam) * b = 0 := by
              have hch : c * h ≠ 0 := mul_ne_zero hc0 hh0
              have hfac : c * h * (dd - C lam * a + C lam * e - C (lam * lam) * b) = 0 := by
                rw [map_mul]
                linear_combination hcubic - b * g * hf_eq - b * C lam * c * hg_eq -
                  (e - a) * h * hf_eq
              exact (mul_eq_zero.mp hfac).resolve_left hch
            let L : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; -lam, 1, 0; 0, 0, 1]
            let U : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; lam, 1, 0; 0, 0, 1]
            have hL : L.det = 1 := by simp [L, Matrix.det_fin_three]
            have hU : U.det = 1 := by simp [U, Matrix.det_fin_three]
            refine Or.inr (Or.inr (Or.inl (h2D_12_02 L U hL hU ?_ ?_ ?_ ?_)))
            · simp [L, U, Matrix.mul_apply, Fin.sum_univ_three, h00, h01, h10, h11]
              rw [map_mul] at hlin_rel
              linear_combination hlin_rel
            · simp [L, U, Matrix.mul_apply, Fin.sum_univ_three, h02, h12]
              linear_combination hf_eq
            · simp [L, U, Matrix.mul_apply, Fin.sum_univ_three, h20, h21]
              linear_combination hg_eq
            · simp [L, U, Matrix.mul_apply, Fin.sum_univ_three, h22, hp0]
          · -- Subcase B2: `h = lam • c` (`lam ≠ 0`).
            have hlam_ne : lam ≠ 0 := by
              intro h0
              have : h = 0 := by simpa [h0] using hlam
              exact hh0 this
            have hh_eq : h = C lam * c := hlam
            have hg_eq : g = -(C lam * f) := by
              have hc' : c * (g + C lam * f) = 0 := by
                linear_combination hcgfh - f * hh_eq
              exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hc').resolve_left hc0)
            -- Either `f` is proportional to `c` (reuse Subcase B1) or `c, f` are independent.
            by_cases hfc : ∃ μ : K, f = C μ * c
            · obtain ⟨μ, hf_eq⟩ := hfc
              have hg_eq' : g = -(C μ * h) := by
                have hc' : c * (g + C μ * h) = 0 := by
                  linear_combination hcgfh - h * hf_eq
                exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hc').resolve_left hc0)
              have hlin_rel : dd - C μ * a + C μ * e - C (μ * μ) * b = 0 := by
                have hch : c * h ≠ 0 := mul_ne_zero hc0 hh0
                have hfac : c * h * (dd - C μ * a + C μ * e - C (μ * μ) * b) = 0 := by
                  rw [map_mul]
                  linear_combination hcubic - b * g * hf_eq - b * C μ * c * hg_eq' -
                    (e - a) * h * hf_eq
                exact (mul_eq_zero.mp hfac).resolve_left hch
              let L : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; -μ, 1, 0; 0, 0, 1]
              let U : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; μ, 1, 0; 0, 0, 1]
              have hL : L.det = 1 := by simp [L, Matrix.det_fin_three]
              have hU : U.det = 1 := by simp [U, Matrix.det_fin_three]
              refine Or.inr (Or.inr (Or.inl (h2D_12_02 L U hL hU ?_ ?_ ?_ ?_)))
              · simp [L, U, Matrix.mul_apply, Fin.sum_univ_three, h00, h01, h10, h11]
                rw [map_mul] at hlin_rel
                linear_combination hlin_rel
              · simp [L, U, Matrix.mul_apply, Fin.sum_univ_three, h02, h12]
                linear_combination hf_eq
              · simp [L, U, Matrix.mul_apply, Fin.sum_univ_three, h20, h21]
                linear_combination hg_eq'
              · simp [L, U, Matrix.mul_apply, Fin.sum_univ_three, h22, hp0]
            · -- `c` and `f` are linearly independent: reduce to exact skew-symmetric form.
              have hred : -b * f * f + dd * c * c + (e - a) * f * c = 0 := by
                have hClam : C lam ≠ (0 : MvPolynomial (Fin n) K) := by
                  intro h0; exact hlam_ne (C_injective (Fin n) K (by simpa using h0))
                have hfac : C lam * (-b * f * f + dd * c * c + (e - a) * f * c) = 0 := by
                  linear_combination hcubic - b * f * hg_eq - c * dd * hh_eq - (e - a) * f * hh_eq
                exact (mul_eq_zero.mp hfac).resolve_left hClam
              have hex_c : ∃ ic : Fin n, vc ic ≠ 0 := by
                by_contra hno; push Not at hno; exact hc0 (linForm_eq_zero_iff.mpr (funext hno))
              obtain ⟨ic, hic⟩ := hex_c
              have hφc_f : linKernelHom vc ic f ≠ 0 := fun h0 =>
                hfc ((linKernelHom_linForm_eq_zero_iff hic).mp h0)
              have hφc_b : linKernelHom vc ic b = 0 := by
                have h0 := congrArg (linKernelHom vc ic) hred
                simp only [map_add, map_neg, map_mul, map_zero] at h0
                rw [linKernelHom_linForm_self hic] at h0
                have hbf2 : linKernelHom vc ic b * (linKernelHom vc ic f * linKernelHom vc ic f) =
                    0 := by linear_combination -h0
                exact (mul_eq_zero.mp hbf2).resolve_right (mul_ne_zero hφc_f hφc_f)
              obtain ⟨β, hb_eq⟩ := (linKernelHom_linForm_eq_zero_iff hic).mp hφc_b
              have hex_f : ∃ if_ : Fin n, vf if_ ≠ 0 := by
                by_contra hno; push Not at hno; exact hf0 (linForm_eq_zero_iff.mpr (funext hno))
              obtain ⟨if_, hif⟩ := hex_f
              have hφf_c : linKernelHom vf if_ c ≠ 0 := by
                intro h0
                obtain ⟨μ, hμ⟩ := (linKernelHom_linForm_eq_zero_iff hif).mp h0
                have hμne : μ ≠ 0 := fun h0 => hc0 (by simpa [h0] using hμ)
                refine hfc ⟨μ⁻¹, ?_⟩
                have : C μ⁻¹ * c = C (μ⁻¹ * μ) * f := by rw [map_mul, mul_assoc, ← hμ]
                rw [inv_mul_cancel₀ hμne, map_one, one_mul] at this
                exact this.symm
              have hφf_d : linKernelHom vf if_ dd = 0 := by
                have h0 := congrArg (linKernelHom vf if_) hred
                simp only [map_add, map_neg, map_mul, map_zero] at h0
                rw [linKernelHom_linForm_self hif] at h0
                have hdc2 : linKernelHom vf if_ dd * (linKernelHom vf if_ c * linKernelHom vf if_ c) =
                    0 := by linear_combination h0
                exact (mul_eq_zero.mp hdc2).resolve_right (mul_ne_zero hφf_c hφf_c)
              obtain ⟨δ, hd_eq⟩ := (linKernelHom_linForm_eq_zero_iff hif).mp hφf_d
              have hea : e - a = C β * f - C δ * c := by
                have hfc_ne : f * c ≠ 0 := mul_ne_zero hf0 hc0
                have hfac : f * c * (e - a - (C β * f - C δ * c)) = 0 := by
                  linear_combination hred + f * f * hb_eq - c * c * hd_eq
                exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hfc_ne)
              let L : Matrix (Fin 3) (Fin 3) K :=
                !![1, 0, -(β * lam⁻¹); 0, 1, δ * lam⁻¹; 0, 0, lam⁻¹]
              let U : Matrix (Fin 3) (Fin 3) K := !![0, 1, 0; -1, 0, 0; 0, 0, 1]
              have hL_det : L.det = lam⁻¹ := by simp [L, Matrix.det_fin_three]
              have hU_det : U.det = 1 := by simp [U, Matrix.det_fin_three]
              let q : MvPolynomial (Fin n) K := 1 + a + C β * f
              have hqF1 : q ∈ restrictTotalDegree (Fin n) K 1 :=
                Submodule.add_mem _ (Submodule.add_mem _
                  ((mem_restrictTotalDegree _ _ _).mpr (by simp)) (linForm_mem_F1 va))
                  (by
                    have hsmul : C β * f = β • f := by rw [Algebra.smul_def]; rfl
                    rw [hsmul]; exact Submodule.smul_mem _ _ (linForm_mem_F1 vf))
              refine Or.inr (Or.inr (Or.inr ⟨L * P0, Q0 * U, ?_, ?_, q, c, f, hqF1,
                linForm_mem_F1 vc, linForm_mem_F1 vf, ?_⟩))
              · rw [Matrix.det_mul, hL_det, hP0, mul_one]
                exact isUnit_iff_ne_zero.mpr (inv_ne_zero hlam_ne)
              · rw [Matrix.det_mul, hQ0, hU_det, mul_one]
                exact isUnit_one
              · have hM : (L * P0).map C * rep.M0 * (Q0 * U).map C =
                    L.map C * R.M0 * U.map C := by
                  simp only [R, UniformDetRep.M0_mulLeftRight, Matrix.map_mul, Matrix.mul_assoc]
                rw [hM]
                have hlam_inv : C lam⁻¹ * C lam = (1 : MvPolynomial (Fin n) K) := by
                  rw [← map_mul, inv_mul_cancel₀ hlam_ne, map_one]
                refine Matrix.ext fun r s => ?_
                fin_cases r <;> fin_cases s <;>
                  simp [L, U, q, Matrix.mul_apply, Fin.sum_univ_three, h00, h01, h02, h10, h11,
                    h12, h20, h21, h22, hp0]
                · linear_combination -hb_eq + (C β * C lam⁻¹) * hh_eq + C β * c * hlam_inv
                · linear_combination -(C β * C lam⁻¹) * hg_eq + C β * f * hlam_inv
                · linear_combination -hea - (C δ * C lam⁻¹) * hh_eq - C δ * c * hlam_inv
                · linear_combination hd_eq + (C δ * C lam⁻¹) * hg_eq - C δ * f * hlam_inv
                · linear_combination C lam⁻¹ * hh_eq + c * hlam_inv
                · linear_combination C lam⁻¹ * hg_eq - f * hlam_inv

/-- **Cofactor-space invariance under `GL_N(K) × GL_N(K)`.**  If `P, Q ∈ GL_N(K)` and
`M' = P · M · Q`, then every entry of `adj(M)` lies in the `K`-span of the entries of `adj(M')`. -/
theorem adjugate_entry_mem_span_of_mul_units {K : Type*} [Field K] {n N : ℕ}
    (M : Matrix (Fin N) (Fin N) (MvPolynomial (Fin n) K))
    (P Q : Matrix (Fin N) (Fin N) K) (hP : IsUnit P.det) (hQ : IsUnit Q.det) (i j : Fin N) :
    M.adjugate i j ∈ Submodule.span K
      (Set.range fun p : Fin N × Fin N => (P.map C * M * Q.map C).adjugate p.1 p.2) := by
  have hPQ : P.det * Q.det ≠ 0 :=
    mul_ne_zero (isUnit_iff_ne_zero.mp hP) (isUnit_iff_ne_zero.mp hQ)
  have hQdet : (Q.map (C : K →+* MvPolynomial (Fin n) K)).det = C Q.det :=
    (RingHom.map_det (C : K →+* MvPolynomial (Fin n) K) Q).symm
  have hPdet : (P.map (C : K →+* MvPolynomial (Fin n) K)).det = C P.det :=
    (RingHom.map_det (C : K →+* MvPolynomial (Fin n) K) P).symm
  have hQadj : Q.map (C : K →+* MvPolynomial (Fin n) K) * (Q.map C).adjugate =
      (C Q.det : MvPolynomial (Fin n) K) •
        (1 : Matrix (Fin N) (Fin N) (MvPolynomial (Fin n) K)) := by
    rw [Matrix.mul_adjugate, hQdet]
  have hPadj : (P.map (C : K →+* MvPolynomial (Fin n) K)).adjugate * P.map C =
      (C P.det : MvPolynomial (Fin n) K) •
        (1 : Matrix (Fin N) (Fin N) (MvPolynomial (Fin n) K)) := by
    rw [Matrix.adjugate_mul, hPdet]
  have hrec : Q.map C * (P.map C * M * Q.map C).adjugate * P.map C =
      (C (P.det * Q.det) : MvPolynomial (Fin n) K) • M.adjugate := by
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
    calc Q.map C * ((Q.map C).adjugate * (M.adjugate * (P.map C).adjugate)) * P.map C
        = (Q.map C * (Q.map C).adjugate) * M.adjugate * ((P.map C).adjugate * P.map C) := by
            simp only [Matrix.mul_assoc]
      _ = ((C Q.det : MvPolynomial (Fin n) K) •
            (1 : Matrix (Fin N) (Fin N) (MvPolynomial (Fin n) K))) * M.adjugate *
            ((C P.det : MvPolynomial (Fin n) K) •
              (1 : Matrix (Fin N) (Fin N) (MvPolynomial (Fin n) K))) := by rw [hQadj, hPadj]
      _ = (C (P.det * Q.det) : MvPolynomial (Fin n) K) • M.adjugate := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
              ← map_mul]
  have hentry : M.adjugate i j =
      (P.det * Q.det)⁻¹ • ∑ a : Fin N, ∑ b : Fin N,
        (Q i a * P b j) • (P.map C * M * Q.map C).adjugate a b := by
    have h := congrFun (congrFun hrec i) j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul] at h
    have hsm : C (P.det * Q.det)⁻¹ * (C (P.det * Q.det) * M.adjugate i j) = M.adjugate i j := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hPQ, map_one, one_mul]
    rw [← hsm, ← h, Algebra.smul_def, ← C_eq_algebraMap, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Algebra.smul_def, ← C_eq_algebraMap, map_mul]
    ring
  rw [hentry]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ =>
    Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b), rfl⟩))

/-- Dimension of the degree-`≤ d` polynomial space `F_d` over any field `K`. -/
theorem finrank_restrictTotalDegree_eq (K : Type*) [Field K] (n d : ℕ) :
    Module.finrank K (restrictTotalDegree (Fin n) K d) = (n + d).choose n := by
  have hspan : restrictTotalDegree (Fin n) K d =
      Submodule.span K (Set.range fun a : ↥(simplex n d) => xpow K a.1) := by
    apply le_antisymm
    · intro p hp
      rw [← sum_coeff_mul_xpow ((mem_restrictTotalDegree _ _ _).mp hp)]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hsm : C (p.coeff (Finsupp.equivFunOnFinite.symm a)) * xpow K a =
          p.coeff (Finsupp.equivFunOnFinite.symm a) • xpow K a := by
        rw [Algebra.smul_def]; rfl
      rw [hsm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨⟨a, ha⟩, rfl⟩
      rw [SetLike.mem_coe, mem_restrictTotalDegree]
      dsimp only
      rw [xpow_eq_monomial]
      refine (totalDegree_monomial_le _ _).trans ?_
      change (Finsupp.equivFunOnFinite.symm a).sum (fun _ e => e) ≤ d
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact mem_simplex.mp ha
  rw [hspan, finrank_span_eq_card (linearIndependent_xpow K n d), Fintype.card_coe, card_simplex]

/-- **Affine-functional obstruction (works over every field `K`, including `𝔽₂`).**  Let
`V ≤ F₁` be a subspace of degree-`≤ 1` polynomials in `K[x₁, …, xₙ]`.
1. If `1 ∉ V`, there is a point `a ∈ Kⁿ` where every `f ∈ V` vanishes (`eval a f = 0`).
2. If `1 ∈ V` and `dim V ≤ n`, there is a nonzero direction `v ∈ Kⁿ` along which every `f ∈ V`
   is constant (`eval₂Hom C (t · v) f ∈ range Polynomial.C`). -/
theorem exists_eval_or_line_kill {K : Type*} [Field K] {n : ℕ}
    {V : Submodule K (MvPolynomial (Fin n) K)} (hVF1 : V ≤ restrictTotalDegree (Fin n) K 1) :
    ((1 : MvPolynomial (Fin n) K) ∉ V →
      ∃ a : Fin n → K, ∀ f ∈ V, MvPolynomial.eval a f = 0) ∧
    ((1 : MvPolynomial (Fin n) K) ∈ V → Module.finrank K V ≤ n →
      ∃ v : Fin n → K, (∃ i0 : Fin n, v i0 ≠ 0) ∧
        ∀ f ∈ V, ∃ c : K,
          MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (v i) * Polynomial.X) f =
            Polynomial.C c) := by
  have h1F1 : (1 : MvPolynomial (Fin n) K) ∈ restrictTotalDegree (Fin n) K 1 :=
    (mem_restrictTotalDegree _ _ _).mpr (by simp)
  have hXF1 : ∀ i : Fin n, (X i : MvPolynomial (Fin n) K) ∈ restrictTotalDegree (Fin n) K 1 :=
    fun i => (mem_restrictTotalDegree _ _ _).mpr (by simp [totalDegree_X])
  let W : Submodule K (restrictTotalDegree (Fin n) K 1) :=
    V.comap (restrictTotalDegree (Fin n) K 1).subtype
  have hW_mem : ∀ x : restrictTotalDegree (Fin n) K 1, x ∈ W ↔ (x : MvPolynomial (Fin n) K) ∈ V :=
    fun _ => Iff.rfl
  refine ⟨?_, ?_⟩
  · intro h1nV
    have h1nW : (⟨1, h1F1⟩ : restrictTotalDegree (Fin n) K 1) ∉ W := h1nV
    obtain ⟨ψ, hψ1, hWker⟩ := Submodule.exists_le_ker_of_notMem h1nW
    let φ : restrictTotalDegree (Fin n) K 1 →ₗ[K] K := (ψ ⟨1, h1F1⟩)⁻¹ • ψ
    have hφ1 : φ ⟨1, h1F1⟩ = 1 := by simp [φ, inv_mul_cancel₀ hψ1]
    have hφW : ∀ x ∈ W, φ x = 0 := fun x hx => by
      simp [φ, LinearMap.mem_ker.mp (hWker hx)]
    refine ⟨fun i => φ ⟨X i, hXF1 i⟩, fun f hf => ?_⟩
    obtain ⟨a0, a1, rfl⟩ := exists_affine_decomp (hVF1 hf)
    have hsum_eq : (⟨C a0 + ∑ i : Fin n, C (a1 i) * X i, hVF1 hf⟩ :
        restrictTotalDegree (Fin n) K 1) =
        a0 • ⟨1, h1F1⟩ + ∑ i : Fin n, a1 i • ⟨X i, hXF1 i⟩ := by
      refine Subtype.ext ?_
      simp only [Submodule.coe_add, SetLike.val_smul, AddSubmonoidClass.coe_finsetSum,
        Algebra.smul_def, mul_one]
      rfl
    have h0 := hφW ⟨C a0 + ∑ i : Fin n, C (a1 i) * X i, hVF1 hf⟩ hf
    rw [hsum_eq, map_add, map_smul, map_sum, hφ1, smul_eq_mul, mul_one] at h0
    simp only [map_smul, smul_eq_mul] at h0
    simpa [map_add, map_sum, map_mul, eval_C, eval_X] using h0
  · intro h1V hdimV
    have hfinF1 : Module.finrank K (restrictTotalDegree (Fin n) K 1) = n + 1 := by
      have h := finrank_restrictTotalDegree_eq K n 1
      simpa [Nat.choose_symm_add, Nat.choose_one_right, add_comm] using h
    have hfinW : Module.finrank K W = Module.finrank K V := by
      refine LinearEquiv.finrank_eq
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, hVF1 y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have hWlt : W ≠ ⊤ := by
      intro htop
      have htop_dim : Module.finrank K W = n + 1 := by
        rw [htop, finrank_top, hfinF1]
      omega
    have hex : ∃ x : restrictTotalDegree (Fin n) K 1, x ∉ W := by
      by_contra hno
      push Not at hno
      exact hWlt (eq_top_iff.mpr fun x _ => hno x)
    obtain ⟨x, hx⟩ := hex
    obtain ⟨ψ, hψx, hWker⟩ := Submodule.exists_le_ker_of_notMem hx
    have hψ1 : ψ ⟨1, h1F1⟩ = 0 := LinearMap.mem_ker.mp (hWker h1V)
    let v : Fin n → K := fun i => ψ ⟨X i, hXF1 i⟩
    have hv_ne : ∃ i0 : Fin n, v i0 ≠ 0 := by
      by_contra hno
      push Not at hno
      obtain ⟨a0, a1, hx_eq⟩ := exists_affine_decomp x.2
      have hdecomp : x = a0 • ⟨1, h1F1⟩ + ∑ i : Fin n, a1 i • ⟨X i, hXF1 i⟩ := by
        refine Subtype.ext ?_
        simp only [Submodule.coe_add, SetLike.val_smul, AddSubmonoidClass.coe_finsetSum,
          Algebra.smul_def, mul_one]
        exact hx_eq
      have h0 : ψ x = 0 := by
        rw [hdecomp, map_add, map_smul, map_sum, hψ1, smul_zero, zero_add]
        exact Finset.sum_eq_zero fun i _ => by
          rw [map_smul, show ψ ⟨X i, hXF1 i⟩ = 0 from hno i, smul_zero]
      exact hψx h0
    refine ⟨v, hv_ne, fun f hf => ?_⟩
    obtain ⟨a0, a1, rfl⟩ := exists_affine_decomp (hVF1 hf)
    have hsum_eq : (⟨C a0 + ∑ i : Fin n, C (a1 i) * X i, hVF1 hf⟩ :
        restrictTotalDegree (Fin n) K 1) =
        a0 • ⟨1, h1F1⟩ + ∑ i : Fin n, a1 i • ⟨X i, hXF1 i⟩ := by
      refine Subtype.ext ?_
      simp only [Submodule.coe_add, SetLike.val_smul, AddSubmonoidClass.coe_finsetSum,
        Algebra.smul_def, mul_one]
      rfl
    have hdot : ∑ i : Fin n, a1 i * v i = 0 := by
      have h0 : ψ ⟨C a0 + ∑ i : Fin n, C (a1 i) * X i, hVF1 hf⟩ = 0 :=
        LinearMap.mem_ker.mp (hWker hf)
      rw [hsum_eq, map_add, map_smul, hψ1, smul_zero, zero_add, map_sum] at h0
      simp only [map_smul, smul_eq_mul] at h0
      exact h0
    refine ⟨a0, ?_⟩
    simp only [map_add, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X']
    have hlin : (∑ i : Fin n, Polynomial.C (a1 i) * (Polynomial.C (v i) * Polynomial.X)) = 0 := by
      calc ∑ i : Fin n, Polynomial.C (a1 i) * (Polynomial.C (v i) * Polynomial.X)
          = (∑ i : Fin n, Polynomial.C (a1 i * v i)) * Polynomial.X := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← map_mul]
        _ = Polynomial.C (∑ i : Fin n, a1 i * v i) * Polynomial.X := by rw [map_sum]
        _ = 0 := by rw [hdot, map_zero, zero_mul]
    rw [hlin, add_zero]

/-- **Master degree-`2` covering impossibility.**  Over any field `K` and `n ≥ 1`, if
`V ≤ F₁` has `dim V ≤ n`, then neither `F₁ · V` nor `F₁ · V · V` can contain `F₂`. -/
theorem finrank_le_not_cover_deg2 {K : Type*} [Field K] {n : ℕ}
    {V : Submodule K (MvPolynomial (Fin n) K)} (hVF1 : V ≤ restrictTotalDegree (Fin n) K 1)
    (hdimV : Module.finrank K V ≤ n) :
    (¬ restrictTotalDegree (Fin n) K 2 ≤ restrictTotalDegree (Fin n) K 1 * V) ∧
    (¬ restrictTotalDegree (Fin n) K 2 ≤ restrictTotalDegree (Fin n) K 1 * (V * V)) := by
  have h1F2 : (1 : MvPolynomial (Fin n) K) ∈ restrictTotalDegree (Fin n) K 2 :=
    (mem_restrictTotalDegree _ _ _).mpr (by simp)
  have hX2F2 : ∀ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ 2 ∈ restrictTotalDegree (Fin n) K 2 :=
    fun i => (mem_restrictTotalDegree _ _ _).mpr (by simp [totalDegree_X_pow])
  by_cases h1V : (1 : MvPolynomial (Fin n) K) ∈ V
  · obtain ⟨v, ⟨i0, hi0⟩, hconst⟩ := (exists_eval_or_line_kill hVF1).2 h1V hdimV
    let γ : MvPolynomial (Fin n) K →+* Polynomial K :=
      MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (v i) * Polynomial.X)
    have hcoeff2_F1 : ∀ ℓ ∈ restrictTotalDegree (Fin n) K 1,
        ∀ c : K, (γ ℓ * Polynomial.C c).coeff 2 = 0 := by
      intro ℓ hℓ c
      obtain ⟨a0, a1, rfl⟩ := exists_affine_decomp hℓ
      have hγℓ : γ (C a0 + ∑ i : Fin n, C (a1 i) * X i) =
          Polynomial.C a0 + Polynomial.C (∑ i : Fin n, a1 i * v i) * Polynomial.X := by
        simp only [γ, map_add, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X']
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [← mul_assoc]
      rw [hγℓ, add_mul, ← map_mul, mul_right_comm, ← map_mul, Polynomial.coeff_add,
        Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      simp
    have hkill1 : ∀ p ∈ restrictTotalDegree (Fin n) K 1 * V, (γ p).coeff 2 = 0 := by
      intro p hp
      refine Submodule.mul_induction_on hp ?_ ?_
      · intro ℓ hℓ f hf
        obtain ⟨c, hc⟩ := hconst f hf
        rw [map_mul, hc]
        exact hcoeff2_F1 ℓ hℓ c
      · intro x y hx hy
        rw [map_add, Polynomial.coeff_add, hx, hy, add_zero]
    have hkill2 : ∀ p ∈ restrictTotalDegree (Fin n) K 1 * (V * V), (γ p).coeff 2 = 0 := by
      intro p hp
      have hconst2 : ∀ g ∈ V * V, ∃ c : K, γ g = Polynomial.C c := by
        intro g hg
        refine Submodule.mul_induction_on hg ?_ ?_
        · intro f1 hf1 f2 hf2
          obtain ⟨c1, hc1⟩ := hconst f1 hf1
          obtain ⟨c2, hc2⟩ := hconst f2 hf2
          exact ⟨c1 * c2, by rw [map_mul, hc1, hc2, map_mul]⟩
        · intro x y ⟨cx, hx⟩ ⟨cy, hy⟩
          exact ⟨cx + cy, by rw [map_add, hx, hy, map_add]⟩
      refine Submodule.mul_induction_on hp ?_ ?_
      · intro ℓ hℓ g hg
        obtain ⟨c, hc⟩ := hconst2 g hg
        rw [map_mul, hc]
        exact hcoeff2_F1 ℓ hℓ c
      · intro x y hx hy
        rw [map_add, Polynomial.coeff_add, hx, hy, add_zero]
    have hX2_ne : (γ ((X i0 : MvPolynomial (Fin n) K) ^ 2)).coeff 2 ≠ 0 := by
      have hγX2 : γ ((X i0 : MvPolynomial (Fin n) K) ^ 2) =
          Polynomial.C (v i0 ^ 2) * Polynomial.X ^ 2 := by
        rw [map_pow, show γ (X i0) = Polynomial.C (v i0) * Polynomial.X from eval₂Hom_X' _ _ _,
          mul_pow, ← map_pow]
      rw [hγX2, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      exact pow_ne_zero 2 hi0
    exact ⟨fun hcov => hX2_ne (hkill1 _ (hcov (hX2F2 i0))),
      fun hcov => hX2_ne (hkill2 _ (hcov (hX2F2 i0)))⟩
  · obtain ⟨a, ha⟩ := (exists_eval_or_line_kill hVF1).1 h1V
    have hkill1 : ∀ p ∈ restrictTotalDegree (Fin n) K 1 * V, MvPolynomial.eval a p = 0 := by
      intro p hp
      refine Submodule.mul_induction_on hp ?_ ?_
      · intro ℓ _ f hf; rw [map_mul, ha f hf, mul_zero]
      · intro x y hx hy; rw [map_add, hx, hy, add_zero]
    have hkill2 : ∀ p ∈ restrictTotalDegree (Fin n) K 1 * (V * V), MvPolynomial.eval a p = 0 := by
      intro p hp
      have hV2 : ∀ g ∈ V * V, MvPolynomial.eval a g = 0 := fun g hg =>
        Submodule.mul_induction_on hg
          (fun f1 hf1 _ _ => by rw [map_mul, ha f1 hf1, zero_mul])
          (fun _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      refine Submodule.mul_induction_on hp ?_ ?_
      · intro ℓ _ g hg; rw [map_mul, hV2 g hg, mul_zero]
      · intro x y hx hy; rw [map_add, hx, hy, add_zero]
    refine ⟨fun hcov => (one_ne_zero : (1 : K) ≠ 0) (by simpa using hkill1 1 (hcov h1F2)),
      fun hcov => (one_ne_zero : (1 : K) ≠ 0) (by simpa using hkill2 1 (hcov h1F2))⟩

/-- **Proposition 6.2.**  Over every field `K` (including `𝔽₂`), `N*(3, 2) = 4`. -/
theorem proposition_6_2 (K : Type*) [Field K] : minUniformDetSize K 3 2 = 4 := by
  -- Upper bound `N*(3, 2) ≤ 4` via `V = ⟨1, x₀, x₁, x₂⟩` (Proposition 4.3).
  have hS_conn : ConnectedToZero
      (insert (0 : Fin 3 → ℕ) (Finset.univ.image fun i : Fin 3 => (Pi.single i 1 : Fin 3 → ℕ))) := by
    refine ⟨Finset.mem_insert_self _ _, fun a ha hne => ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | himg
    · exact absurd rfl hne
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
      exact ⟨0, Finset.mem_insert_self _ _, i, by simp⟩
  have hS_card :
      (insert (0 : Fin 3 → ℕ)
        (Finset.univ.image fun i : Fin 3 => (Pi.single i 1 : Fin 3 → ℕ))).card = 4 := by
    have h0 : (0 : Fin 3 → ℕ) ∉
        Finset.univ.image (fun i : Fin 3 => (Pi.single i 1 : Fin 3 → ℕ)) := by
      intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      have := congrFun hi i; simp at this
    rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injective]
    · simp
    · intro i j hij
      by_contra hne
      have := congrFun hij i; simp [hne] at this
  have h4 : HasUniformDetRep K 3 2 4 := by
    have hrep := prop43_of_connectedToZero (K := K) (d := 2) hS_conn fun a ha => by
      have hdeg : ∑ i : Fin 3, a i ≤ 2 := mem_simplex.mp ha
      by_cases h0 : a = 0
      · exact ⟨0, Finset.mem_insert_self _ _, Or.inl h0⟩
      · have hex : ∃ i : Fin 3, 1 ≤ a i := by
          by_contra h; push Not at h
          exact h0 (funext fun i => by specialize h i; simp only [Pi.zero_apply]; omega)
        obtain ⟨i, hi⟩ := hex
        let β : Fin 3 → ℕ := Function.update a i (a i - 1)
        have haeq : a = β + Pi.single i 1 := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [β, Pi.single_eq_same]; omega
          · simp [β, hj]
        have hβdeg : ∑ j : Fin 3, β j ≤ 1 := by
          have : ∑ j : Fin 3, a j = (∑ j : Fin 3, β j) + 1 := by
            rw [haeq]
            simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
              Finset.mem_univ, ite_true]
          omega
        by_cases hβ0 : β = 0
        · refine ⟨β, hβ0 ▸ Finset.mem_insert_self _ _, Or.inr ⟨i, haeq⟩⟩
        · have hex2 : ∃ j : Fin 3, β j = 1 := by
            by_contra h; push Not at h
            refine hβ0 (funext fun j => ?_)
            have hle := Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            specialize h j; simp only [Pi.zero_apply]; omega
          obtain ⟨j, hj⟩ := hex2
          have hβeq : β = Pi.single j 1 := by
            funext k
            by_cases hk : k = j
            · subst hk; simp [hj]
            · simp only [Pi.single_eq_of_ne hk]
              have hpair : β j + β k ≤ ∑ t : Fin 3, β t := by
                calc β j + β k = ∑ t ∈ ({j, k} : Finset (Fin 3)), β t :=
                      (Finset.sum_pair (Ne.symm hk)).symm
                  _ ≤ ∑ t : Fin 3, β t := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
              omega
          exact ⟨β, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hβeq.symm⟩),
            Or.inr ⟨i, haeq⟩⟩
    rw [hS_card] at hrep
    obtain ⟨rep, _, _⟩ := hrep
    exact ⟨rep⟩
  refine le_antisymm (minUniformDetSize_le h4) (le_minUniformDetSize h4 fun N ⟨rep⟩ => ?_)
  by_contra hlt
  have hle : N ≤ 3 := by omega
  interval_cases N
  · have := rep.choose_le; simp [Nat.choose] at this
  · have := rep.choose_le; simp [Nat.choose] at this
  · obtain ⟨P, Q, hP, hQ, hrow | hcol⟩ := singular_pencil_2x2 rep
    · have h := choose_le_of_zero_row_M0 (rep.mulLeftRight P Q (by rw [hP, hQ, mul_one])) 1 hrow
      simp [Nat.choose] at h
    · have h := choose_le_of_zero_row_M0
        (rep.mulLeftRight P Q (by rw [hP, hQ, mul_one])).transpose 1 fun j => by
          simpa [UniformDetRep.transpose, UniformDetRep.M0, pencil] using hcol j
      simp [Nat.choose] at h
  · -- Rule out `N = 3` via the 4 cases of `singular_pencil_3x3`.
    -- Shared refutation of a `3 × 3` rep with zero row `2`:
    have hno_zero_row : ∀ (R : UniformDetRep K 3 2 (Fin 3)),
        (∀ j : Fin 3, R.M0 2 j = 0) → False := by
      intro R hrow
      classical
      have hrkA0 : R.A0.rank = 2 := by
        have hev : evalPencil R.A0 R.A (0 : Fin 3 → K) = R.A0 := by
          refine Matrix.ext fun r s => ?_; simp [evalPencil]
        have h := R.rank_evalPencil (0 : Fin 3 → K)
        rw [hev, Fintype.card_fin] at h
        exact h
      have hA02 : ∀ j : Fin 3, R.A0 2 j = 0 := fun j => by
        have := congrArg (MvPolynomial.eval (0 : Fin 3 → K)) (hrow j)
        simpa [UniformDetRep.M0, pencil] using this
      -- Define `Ω : (Fin 3 → F₁) →ₗ[K] K[x]` by `ℓ ↦ ∑ j, ℓ j * adj(R.M0) j 2`.
      let D : Fin 3 → MvPolynomial (Fin 3) K := fun j => R.M0.adjugate j 2
      let Ω : (Fin 3 → restrictTotalDegree (Fin 3) K 1) →ₗ[K] MvPolynomial (Fin 3) K :=
        { toFun := fun ℓ => ∑ j : Fin 3, (ℓ j : MvPolynomial (Fin 3) K) * D j
          map_add' := fun ℓ₁ ℓ₂ => by
            simp only [Pi.add_apply, Submodule.coe_add, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c ℓ => by
            simp only [Pi.smul_apply, SetLike.val_smul, smul_mul_assoc, ← Finset.smul_sum,
              RingHom.id_apply] }
      have hrange_ge : restrictTotalDegree (Fin 3) K 2 ≤ LinearMap.range Ω := by
        have hF2 : restrictTotalDegree (Fin 3) K 2 ≤
            Submodule.span K (Set.range fun a : ↥(simplex 3 2) => xpow K a.1) := by
          intro p hp
          rw [← sum_coeff_mul_xpow ((mem_restrictTotalDegree _ _ _).mp hp)]
          refine Submodule.sum_mem _ fun a ha => ?_
          have hsm : C (p.coeff (Finsupp.equivFunOnFinite.symm a)) * xpow K a =
              p.coeff (Finsupp.equivFunOnFinite.symm a) • xpow K a := by
            rw [Algebra.smul_def]; rfl
          rw [hsm]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
        refine hF2.trans ?_
        rw [Submodule.span_le]
        rintro _ ⟨⟨a, ha⟩, rfl⟩
        have htr := R.trace_adjugate_mul ha
        have hadj0 : ∀ i : Fin 3, i ≠ 2 → ∀ j : Fin 3, R.M0.adjugate j i = 0 := fun i hi j => by
          rw [Matrix.adjugate_apply]
          exact Matrix.det_eq_zero_of_row_eq_zero 2 fun k => by
            rw [Matrix.updateRow_ne hi.symm, hrow]
        refine ⟨fun j => ⟨R.Mc a 2 j, (mem_restrictTotalDegree _ _ _).mpr
            (totalDegree_pencil_le _ _ _ _)⟩, ?_⟩
        dsimp only [Ω, LinearMap.coe_mk, AddHom.coe_mk, D]
        rw [← htr, Matrix.trace]
        symm
        simp only [Matrix.diag_apply, Matrix.mul_apply]
        rw [Finset.sum_comm, Finset.sum_eq_single (2 : Fin 3)]
        · refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        · intro i _ hi
          exact Finset.sum_eq_zero fun j _ => by rw [hadj0 i hi j, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      -- Two `K`-linearly independent rows `R.M0 0` and `R.M0 1` lie in `ker Ω`.
      have hM0F1 : ∀ r j : Fin 3, R.M0 r j ∈ restrictTotalDegree (Fin 3) K 1 := fun r j =>
        (mem_restrictTotalDegree _ _ _).mpr (totalDegree_pencil_le _ _ _ _)
      let syz : Fin 2 → (Fin 3 → restrictTotalDegree (Fin 3) K 1) :=
        fun r j => ⟨R.M0 r.castSucc j, hM0F1 r.castSucc j⟩
      have hsyz_ker : ∀ r : Fin 2, syz r ∈ LinearMap.ker Ω := fun r => by
        rw [LinearMap.mem_ker]
        change ∑ j : Fin 3, R.M0 r.castSucc j * R.M0.adjugate j 2 = 0
        have h := congrFun (congrFun (Matrix.mul_adjugate R.M0) r.castSucc) 2
        rw [R.det_M0, zero_smul] at h
        simpa [Matrix.mul_apply] using h
      have hsyz_li : LinearIndependent K syz := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hrows0 : ∀ j : Fin 3, g 0 * R.A0 0 j + g 1 * R.A0 1 j = 0 := fun j => by
          have hj := congrArg
            (fun f : Fin 3 → restrictTotalDegree (Fin 3) K 1 =>
              MvPolynomial.eval (0 : Fin 3 → K) (f j : MvPolynomial (Fin 3) K)) hg
          simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply,
            Pi.zero_apply, Submodule.coe_add, SetLike.val_smul, ZeroMemClass.coe_zero, syz,
            map_add, map_zero] at hj
          have h0 : MvPolynomial.eval (0 : Fin 3 → K) (R.M0 (0 : Fin 2).castSucc j) = R.A0 0 j := by
            simp [UniformDetRep.M0, pencil]
          have h1 : MvPolynomial.eval (0 : Fin 3 → K) (R.M0 (1 : Fin 2).castSucc j) = R.A0 1 j := by
            simp [UniformDetRep.M0, pencil]
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, ← C_eq_algebraMap, eval_C,
            eval_C, h0, h1] at hj
          exact hj
        have hli_rows : ∀ c : Fin 2 → K, (∀ j : Fin 3, c 0 * R.A0 0 j + c 1 * R.A0 1 j = 0) →
            c 0 = 0 ∧ c 1 = 0 := by
          intro c hc
          by_contra hne
          have hne' : c 0 ≠ 0 ∨ c 1 ≠ 0 := by tauto
          have hrkT : R.A0ᵀ.rank = 2 := by rw [Matrix.rank_transpose, hrkA0]
          have hle1 : R.A0ᵀ.rank ≤ 1 := by
            rcases hne' with hc0 | hc1
            · have hsub : LinearMap.range R.A0ᵀ.mulVecLin ≤ Submodule.span K {R.A0 1} := by
                rintro _ ⟨v, rfl⟩
                have hv : R.A0ᵀ.mulVec v = (v 1 - v 0 * (c 0)⁻¹ * c 1) • R.A0 1 := by
                  funext j
                  have hrel : R.A0 0 j = -((c 0)⁻¹ * c 1) * R.A0 1 j := by
                    have h := hc j
                    have : c 0 * R.A0 0 j = -(c 1 * R.A0 1 j) := eq_neg_of_add_eq_zero_left h
                    calc R.A0 0 j = (c 0)⁻¹ * (c 0 * R.A0 0 j) := by field_simp [hc0]
                      _ = (c 0)⁻¹ * -(c 1 * R.A0 1 j) := by rw [this]
                      _ = -((c 0)⁻¹ * c 1) * R.A0 1 j := by ring
                  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
                    hA02 j, hrel, Pi.smul_apply, smul_eq_mul]
                  ring
                rw [Matrix.mulVecLin_apply, hv]
                exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
              exact (Submodule.finrank_mono hsub).trans
                ((finrank_span_le_card (R := K) ({R.A0 1} : Set _)).trans (by simp))
            · have hsub : LinearMap.range R.A0ᵀ.mulVecLin ≤ Submodule.span K {R.A0 0} := by
                rintro _ ⟨v, rfl⟩
                have hv : R.A0ᵀ.mulVec v = (v 0 - v 1 * (c 1)⁻¹ * c 0) • R.A0 0 := by
                  funext j
                  have hrel : R.A0 1 j = -((c 1)⁻¹ * c 0) * R.A0 0 j := by
                    have h := hc j
                    have : c 1 * R.A0 1 j = -(c 0 * R.A0 0 j) := eq_neg_of_add_eq_zero_right h
                    calc R.A0 1 j = (c 1)⁻¹ * (c 1 * R.A0 1 j) := by field_simp [hc1]
                      _ = (c 1)⁻¹ * -(c 0 * R.A0 0 j) := by rw [this]
                      _ = -((c 1)⁻¹ * c 0) * R.A0 0 j := by ring
                  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
                    hA02 j, hrel, Pi.smul_apply, smul_eq_mul]
                  ring
                rw [Matrix.mulVecLin_apply, hv]
                exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
              exact (Submodule.finrank_mono hsub).trans
                ((finrank_span_le_card (R := K) ({R.A0 0} : Set _)).trans (by simp))
          omega
        obtain ⟨hg0, hg1⟩ := hli_rows g hrows0
        intro i; fin_cases i <;> assumption
      -- Rank-nullity forces `range Ω = F₂` (both have dimension `10`).
      have hker_ge : 2 ≤ Module.finrank K (LinearMap.ker Ω) := by
        have hsub : Submodule.span K (Set.range syz) ≤ LinearMap.ker Ω := by
          rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact hsyz_ker r
        have hspan2 : Module.finrank K (Submodule.span K (Set.range syz)) = 2 := by
          rw [finrank_span_eq_card hsyz_li]; simp
        exact hspan2 ▸ Submodule.finrank_mono hsub
      have hdom : Module.finrank K (Fin 3 → restrictTotalDegree (Fin 3) K 1) = 12 := by
        rw [Module.finrank_pi_fintype]
        have hF1 : Module.finrank K (restrictTotalDegree (Fin 3) K 1) = 4 := by
          rw [finrank_restrictTotalDegree_eq]; decide
        simp [hF1]
      have hrn := LinearMap.finrank_range_add_finrank_ker Ω
      have hF2_dim : Module.finrank K (restrictTotalDegree (Fin 3) K 2) = 10 := by
        rw [finrank_restrictTotalDegree_eq]; decide
      have hrange_eq : LinearMap.range Ω = restrictTotalDegree (Fin 3) K 2 :=
        (Submodule.eq_of_le_of_finrank_le hrange_ge (by omega)).symm
      -- Hence `X 0 * D j ∈ F₂`, forcing `deg (D j) ≤ 1` for every `j`.
      have hDF1 : ∀ j : Fin 3, D j ∈ restrictTotalDegree (Fin 3) K 1 := by
        intro j
        have hX0 : (X (0 : Fin 3) : MvPolynomial (Fin 3) K) ∈ restrictTotalDegree (Fin 3) K 1 :=
          (mem_restrictTotalDegree _ _ _).mpr (by simp [totalDegree_X])
        have hmem : X (0 : Fin 3) * D j ∈ restrictTotalDegree (Fin 3) K 2 := by
          rw [← hrange_eq]
          refine ⟨Pi.single j ⟨X 0, hX0⟩, ?_⟩
          dsimp only [Ω, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [mem_restrictTotalDegree] at hmem ⊢
        by_cases hD0 : D j = 0
        · simp [hD0]
        · have hdeg : (X (0 : Fin 3) * D j).totalDegree = 1 + (D j).totalDegree := by
            have hle1 : (X (0 : Fin 3) * D j).totalDegree ≤ 1 + (D j).totalDegree :=
              (totalDegree_mul _ _).trans (by simp [totalDegree_X])
            have hge1 : 1 + (D j).totalDegree ≤ (X (0 : Fin 3) * D j).totalDegree := by
              have hne_supp : (D j).support.Nonempty := MvPolynomial.support_nonempty.mpr hD0
              obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image (D j).support
                (fun s => s.sum fun _ e => e) hne_supp
              have hsup_eq : (D j).totalDegree = s.sum fun _ e => e :=
                le_antisymm (Finset.sup_le fun t ht => hmax t ht)
                  (Finset.le_sup (f := fun t : Fin 3 →₀ ℕ => t.sum fun _ e => e) hs)
              rw [hsup_eq, totalDegree]
              have hmem_s : s + Finsupp.single 0 1 ∈ (X (0 : Fin 3) * D j).support := by
                rw [MvPolynomial.mem_support_iff, mul_comm, MvPolynomial.coeff_mul_X']
                simp [add_tsub_cancel_right, MvPolynomial.mem_support_iff.mp hs]
              have hle_sup : (s + Finsupp.single (0 : Fin 3) 1).sum (fun _ e => e) ≤
                  (X (0 : Fin 3) * D j).support.sup (fun t => t.sum fun _ e => e) :=
                Finset.le_sup (f := fun t : Fin 3 →₀ ℕ => t.sum fun _ e => e) hmem_s
              have hsum_add : 1 + s.sum (fun _ e => e) =
                  (s + Finsupp.single (0 : Fin 3) 1).sum (fun _ e => e) := by
                rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
                simp [add_comm]
              exact hsum_add.le.trans hle_sup
            omega
          omega
      -- Now `V = span {D 0, D 1, D 2} ≤ F₁` has `dim V ≤ 3` and `F₁ · V ⊇ F₂`, contradiction!
      let V : Submodule K (MvPolynomial (Fin 3) K) := Submodule.span K (Set.range D)
      have hVF1 : V ≤ restrictTotalDegree (Fin 3) K 1 := by
        rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hDF1 j
      have hdimV : Module.finrank K V ≤ 3 := by
        have hVeq : V = LinearMap.range (Fintype.linearCombination K D) := by
          rw [Fintype.range_linearCombination]
        rw [hVeq]
        simpa using LinearMap.finrank_range_le (Fintype.linearCombination K D)
      have hcov : restrictTotalDegree (Fin 3) K 2 ≤ restrictTotalDegree (Fin 3) K 1 * V := by
        rw [← hrange_eq]
        rintro _ ⟨ℓ, rfl⟩
        change ∑ j : Fin 3, (ℓ j : MvPolynomial (Fin 3) K) * D j ∈
          restrictTotalDegree (Fin 3) K 1 * V
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.mul_mem_mul (ℓ j).2 (Submodule.subset_span (Set.mem_range_self j))
      exact (finrank_le_not_cover_deg2 hVF1 hdimV).1 hcov
    -- Apply `singular_pencil_3x3` to `rep`!
    classical
    rcases singular_pencil_3x3 rep with
      ⟨P, Q, hP, hQ, hrow⟩ | ⟨P, Q, hP, hQ, hcol⟩ | ⟨P, Q, hP, hQ, h2D⟩ |
      ⟨P, Q, hP, hQ, q, c, f, hqF1, hcF1, hfF1, hskew⟩
    · exact hno_zero_row (rep.mulLeftRight P Q (by rw [hP, hQ, mul_one])) hrow
    · exact hno_zero_row (rep.mulLeftRight P Q (by rw [hP, hQ, mul_one])).transpose fun j => by
        simpa [UniformDetRep.transpose, UniformDetRep.M0, pencil] using hcol j
    · -- Case 2: 2D witness (`M₀ r s = 0` for `r, s < 2`).
      let R := rep.mulLeftRight P Q (by rw [hP, hQ, mul_one])
      let V1 : Submodule K (MvPolynomial (Fin 3) K) := Submodule.span K {R.M0 0 2, R.M0 1 2}
      let V2 : Submodule K (MvPolynomial (Fin 3) K) := Submodule.span K {R.M0 2 0, R.M0 2 1}
      have hV1F1 : V1 ≤ restrictTotalDegree (Fin 3) K 1 := by
        rw [Submodule.span_le]
        rintro x (rfl | rfl) <;>
          exact (mem_restrictTotalDegree _ _ _).mpr (totalDegree_pencil_le _ _ _ _)
      have hV2F1 : V2 ≤ restrictTotalDegree (Fin 3) K 1 := by
        rw [Submodule.span_le]
        rintro x (rfl | rfl) <;>
          exact (mem_restrictTotalDegree _ _ _).mpr (totalDegree_pencil_le _ _ _ _)
      have hcof : R.cofactorSpace ≤ V1 * V2 := by
        rw [UniformDetRep.cofactorSpace, Submodule.span_le]
        rintro _ ⟨⟨j, i⟩, rfl⟩
        have hz00 : R.M0 0 0 = 0 := h2D 0 (by omega) 0 (by omega)
        have hz01 : R.M0 0 1 = 0 := h2D 0 (by omega) 1 (by omega)
        have hz10 : R.M0 1 0 = 0 := h2D 1 (by omega) 0 (by omega)
        have hz11 : R.M0 1 1 = 0 := h2D 1 (by omega) 1 (by omega)
        have hM02 : R.M0 0 2 ∈ V1 := Submodule.subset_span (by simp)
        have hM12 : R.M0 1 2 ∈ V1 := Submodule.subset_span (by simp)
        have hM20 : R.M0 2 0 ∈ V2 := Submodule.subset_span (by simp)
        have hM21 : R.M0 2 1 ∈ V2 := Submodule.subset_span (by simp)
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.adjugate_apply, Matrix.det_fin_three, hz00, hz01, hz10, hz11]
        · exact Submodule.mul_mem_mul hM12 hM21
        · exact Submodule.mul_mem_mul hM12 hM20
        · exact Submodule.mul_mem_mul hM02 hM21
        · exact Submodule.mul_mem_mul hM02 hM20
      have hcov : restrictTotalDegree (Fin 3) K 2 ≤
          restrictTotalDegree (Fin 3) K 1 * (V1 * V2) :=
        R.restrictTotalDegree_le_mul_cofactorSpace.trans
          (Submodule.mul_le.mpr fun a ha b hb => Submodule.mul_mem_mul ha (hcof hb))
      have h1F2 : (1 : MvPolynomial (Fin 3) K) ∈ restrictTotalDegree (Fin 3) K 2 :=
        (mem_restrictTotalDegree _ _ _).mpr (by simp)
      by_cases h1V1 : (1 : MvPolynomial (Fin 3) K) ∈ V1
      · by_cases h1V2 : (1 : MvPolynomial (Fin 3) K) ∈ V2
        · -- Both contain `1`, so `V := V1 ⊔ V2 ≤ F₁` has `dim V ≤ 2 + 2 - 1 = 3`!
          let V := V1 ⊔ V2
          have hVF1 : V ≤ restrictTotalDegree (Fin 3) K 1 := sup_le hV1F1 hV2F1
          have hd1 : Module.finrank K V1 ≤ 2 := by
            have hV1eq : V1 = LinearMap.range (Fintype.linearCombination K ![R.M0 0 2, R.M0 1 2]) := by
              rw [Fintype.range_linearCombination]
              dsimp only [V1]
              congr 1; ext x
              constructor
              · rintro (rfl | rfl)
                · exact ⟨0, rfl⟩
                · exact ⟨1, rfl⟩
              · rintro ⟨k, rfl⟩; fin_cases k <;> simp
            rw [hV1eq]
            simpa using LinearMap.finrank_range_le (Fintype.linearCombination K ![R.M0 0 2, R.M0 1 2])
          have hd2 : Module.finrank K V2 ≤ 2 := by
            have hV2eq : V2 = LinearMap.range (Fintype.linearCombination K ![R.M0 2 0, R.M0 2 1]) := by
              rw [Fintype.range_linearCombination]
              dsimp only [V2]
              congr 1; ext x
              constructor
              · rintro (rfl | rfl)
                · exact ⟨0, rfl⟩
                · exact ⟨1, rfl⟩
              · rintro ⟨k, rfl⟩; fin_cases k <;> simp
            rw [hV2eq]
            simpa using LinearMap.finrank_range_le (Fintype.linearCombination K ![R.M0 2 0, R.M0 2 1])
          have hfinV1 : Module.Finite K V1 :=
            Module.Finite.of_injective (Submodule.inclusion hV1F1)
              (Submodule.inclusion_injective hV1F1)
          have hfinV2 : Module.Finite K V2 :=
            Module.Finite.of_injective (Submodule.inclusion hV2F1)
              (Submodule.inclusion_injective hV2F1)
          have hfinInf : Module.Finite K ↥(V1 ⊓ V2) :=
            Module.Finite.of_injective (Submodule.inclusion inf_le_left)
              (Submodule.inclusion_injective inf_le_left)
          have hinf : 1 ≤ Module.finrank K ↥(V1 ⊓ V2) := by
            have hsub : Submodule.span K {(1 : MvPolynomial (Fin 3) K)} ≤ V1 ⊓ V2 := by
              rw [Submodule.span_singleton_le_iff_mem]; exact ⟨h1V1, h1V2⟩
            have h1dim : Module.finrank K (Submodule.span K {(1 : MvPolynomial (Fin 3) K)}) = 1 :=
              finrank_span_singleton one_ne_zero
            exact h1dim ▸ Submodule.finrank_mono hsub
          have hsup := Submodule.finrank_sup_add_finrank_inf_eq V1 V2
          have hdimV : Module.finrank K V ≤ 3 := by
            change Module.finrank K ↥(V1 ⊔ V2) ≤ 3; omega
          have hV1V2 : V1 * V2 ≤ V * V :=
            Submodule.mul_le.mpr fun a ha b hb =>
              Submodule.mul_mem_mul ((le_sup_left : V1 ≤ V) ha) ((le_sup_right : V2 ≤ V) hb)
          exact (finrank_le_not_cover_deg2 hVF1 hdimV).2
            (hcov.trans (Submodule.mul_le.mpr fun a ha b hb =>
              Submodule.mul_mem_mul ha (hV1V2 hb)))
        · obtain ⟨a, ha⟩ := (exists_eval_or_line_kill hV2F1).1 h1V2
          have hkill : ∀ p ∈ restrictTotalDegree (Fin 3) K 1 * (V1 * V2),
              MvPolynomial.eval a p = 0 := fun p hp =>
            Submodule.mul_induction_on hp
              (fun _ _ g hg => by
                have hg0 : MvPolynomial.eval a g = 0 := Submodule.mul_induction_on hg
                  (fun _ _ v2 hv2 => by rw [map_mul, ha v2 hv2, mul_zero])
                  (fun _ _ hx hy => by rw [map_add, hx, hy, add_zero])
                rw [map_mul, hg0, mul_zero])
              (fun _ _ hx hy => by rw [map_add, hx, hy, add_zero])
          exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using hkill 1 (hcov h1F2))
      · obtain ⟨a, ha⟩ := (exists_eval_or_line_kill hV1F1).1 h1V1
        have hkill : ∀ p ∈ restrictTotalDegree (Fin 3) K 1 * (V1 * V2),
            MvPolynomial.eval a p = 0 := fun p hp =>
          Submodule.mul_induction_on hp
            (fun _ _ g hg => by
              have hg0 : MvPolynomial.eval a g = 0 := Submodule.mul_induction_on hg
                (fun v1 hv1 _ _ => by rw [map_mul, ha v1 hv1, zero_mul])
                (fun _ _ hx hy => by rw [map_add, hx, hy, add_zero])
              rw [map_mul, hg0, mul_zero])
            (fun _ _ hx hy => by rw [map_add, hx, hy, add_zero])
        exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using hkill 1 (hcov h1F2))
    · -- Case 3: skew-symmetric `P M₀ Q = !![0, q, c; -q, 0, f; -c, -f, 0]`.
      let V : Submodule K (MvPolynomial (Fin 3) K) := Submodule.span K ({q, c, f} : Set _)
      have hVF1 : V ≤ restrictTotalDegree (Fin 3) K 1 := by
        rw [Submodule.span_le]
        rintro x (rfl | rfl | rfl) <;> assumption
      have hdimV : Module.finrank K V ≤ 3 := by
        have hVeq : V = LinearMap.range (Fintype.linearCombination K ![q, c, f]) := by
          rw [Fintype.range_linearCombination]
          dsimp only [V]
          congr 1; ext x
          constructor
          · rintro (rfl | rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
          · rintro ⟨k, rfl⟩; fin_cases k <;> simp
        rw [hVeq]
        simpa using LinearMap.finrank_range_le (Fintype.linearCombination K ![q, c, f])
      have hqV : q ∈ V := Submodule.subset_span (by simp)
      have hcV : c ∈ V := Submodule.subset_span (by simp)
      have hfV : f ∈ V := Submodule.subset_span (by simp)
      have hcof_skew : Submodule.span K
          (Set.range fun p : Fin 3 × Fin 3 => (P.map C * rep.M0 * Q.map C).adjugate p.1 p.2) ≤
          V * V := by
        rw [hskew, Submodule.span_le]
        rintro _ ⟨⟨i, j⟩, rfl⟩
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.adjugate_apply, Matrix.det_fin_three]
        · simpa [neg_mul, mul_neg] using Submodule.mul_mem_mul hfV hfV
        · simpa [neg_mul, mul_neg, mul_comm] using Submodule.neg_mem _ (Submodule.mul_mem_mul hcV hfV)
        · simpa [neg_mul, mul_neg] using Submodule.mul_mem_mul hqV hfV
        · simpa [neg_mul, mul_neg, mul_comm] using Submodule.neg_mem _ (Submodule.mul_mem_mul hcV hfV)
        · simpa [neg_mul, mul_neg] using Submodule.mul_mem_mul hcV hcV
        · simpa [neg_mul, mul_neg, mul_comm] using Submodule.neg_mem _ (Submodule.mul_mem_mul hqV hcV)
        · simpa [neg_mul, mul_neg] using Submodule.mul_mem_mul hqV hfV
        · simpa [neg_mul, mul_neg, mul_comm] using Submodule.neg_mem _ (Submodule.mul_mem_mul hqV hcV)
        · simpa [neg_mul, mul_neg] using Submodule.mul_mem_mul hqV hqV
      have hcof : rep.cofactorSpace ≤ V * V := by
        rw [UniformDetRep.cofactorSpace, Submodule.span_le]
        rintro _ ⟨⟨i, j⟩, rfl⟩
        exact hcof_skew (adjugate_entry_mem_span_of_mul_units rep.M0 P Q hP hQ i j)
      have hcov : restrictTotalDegree (Fin 3) K 2 ≤ restrictTotalDegree (Fin 3) K 1 * (V * V) :=
        rep.restrictTotalDegree_le_mul_cofactorSpace.trans
          (Submodule.mul_le.mpr fun a ha b hb => Submodule.mul_mem_mul ha (hcof hb))
      exact (finrank_le_not_cover_deg2 hVF1 hdimV).2 hcov

/-! ## Section 2: Small-degree bounds, Turán `(n, 4, 2)` systems, and repaired Table 6.2 -/

/-- The degree-`≤ 1` exponent set `{0, e₀, …, e_{n-1}} ⊆ ℕⁿ` of cardinality `n + 1`. -/
def deg1Set (n : ℕ) : Finset (Fin n → ℕ) :=
  insert (0 : Fin n → ℕ) (Finset.univ.image fun i : Fin n => (Pi.single i 1 : Fin n → ℕ))

/-- `deg1Set n` is connected to `0`. -/
theorem deg1Set_connectedToZero (n : ℕ) : ConnectedToZero (deg1Set n) := by
  refine ⟨Finset.mem_insert_self _ _, fun a ha hne => ?_⟩
  rcases Finset.mem_insert.mp ha with rfl | himg
  · exact absurd rfl hne
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
    exact ⟨0, Finset.mem_insert_self _ _, i, by simp⟩

/-- `|deg1Set n| = n + 1`. -/
theorem card_deg1Set (n : ℕ) : (deg1Set n).card = n + 1 := by
  have h0 : (0 : Fin n → ℕ) ∉ Finset.univ.image (fun i : Fin n => (Pi.single i 1 : Fin n → ℕ)) := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    have := congrFun hi i; simp at this
  rw [deg1Set, Finset.card_insert_of_notMem h0, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    by_contra hne
    have := congrFun hij i; simp [hne] at this

private theorem mem_deg1Set_of_sum_le_one {n : ℕ} {a : Fin n → ℕ} (h : ∑ i, a i ≤ 1) :
    a ∈ deg1Set n := by
  by_cases ha0 : a = 0
  · exact ha0 ▸ Finset.mem_insert_self _ _
  · have hex : ∃ j : Fin n, a j = 1 := by
      by_contra hno; push Not at hno
      refine ha0 (funext fun j => ?_)
      have hle := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      specialize hno j; simp only [Pi.zero_apply]; omega
    obtain ⟨j, hj⟩ := hex
    have haeq : a = Pi.single j 1 := by
      funext k
      by_cases hk : k = j
      · subst hk; simp [hj]
      · simp only [Pi.single_eq_of_ne hk]
        have hpair : a j + a k ≤ ∑ t : Fin n, a t := by
          calc a j + a k = ∑ t ∈ ({j, k} : Finset (Fin n)), a t :=
                (Finset.sum_pair (Ne.symm hk)).symm
            _ ≤ ∑ t : Fin n, a t := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        omega
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, haeq.symm⟩)

private theorem split_one_step {n : ℕ} {a : Fin n → ℕ} (ha : a ≠ 0) :
    ∃ (β : Fin n → ℕ) (i : Fin n), a = β + Pi.single i 1 ∧ ∑ t, a t = (∑ t, β t) + 1 := by
  have hex : ∃ i : Fin n, 1 ≤ a i := by
    by_contra hno; push Not at hno
    exact ha (funext fun i => by specialize hno i; simp only [Pi.zero_apply]; omega)
  obtain ⟨i, hi⟩ := hex
  let β : Fin n → ℕ := Function.update a i (a i - 1)
  have haeq : a = β + Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [β, Pi.single_eq_same]; omega
    · simp [β, hj]
  refine ⟨β, i, haeq, ?_⟩
  rw [haeq]
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true]

/-- **Section 6 quadratic bound (`d = 2`).**  Taking `V = ⟨1, x₁, …, xₙ⟩` in Proposition 4.3 yields
`HasUniformDetRep K n 2 (n + 1)` and `N*(n, 2) ≤ n + 1` over any commutative ring `K`. -/
theorem deg2_hasUniformDetRep (K : Type*) [CommRing K] (n : ℕ) :
    HasUniformDetRep K n 2 (n + 1) := by
  have hrep := prop43_of_connectedToZero (K := K) (d := 2) (deg1Set_connectedToZero n) fun a ha => by
    have hdeg : ∑ i, a i ≤ 2 := mem_simplex.mp ha
    by_cases h0 : a = 0
    · exact ⟨0, Finset.mem_insert_self _ _, Or.inl h0⟩
    · obtain ⟨β, i, haeq, hsum⟩ := split_one_step h0
      exact ⟨β, mem_deg1Set_of_sum_le_one (by omega), Or.inr ⟨i, haeq⟩⟩
  rw [card_deg1Set] at hrep
  obtain ⟨rep, _, _⟩ := hrep
  exact ⟨rep⟩

/-- `N*(n, 2) ≤ n + 1` over any commutative ring `K`. -/
theorem minUniformDetSize_deg2_le (K : Type*) [CommRing K] (n : ℕ) :
    minUniformDetSize K n 2 ≤ n + 1 :=
  minUniformDetSize_le (deg2_hasUniformDetRep K n)

/-- **Section 6 cubic bound (`d = 3`, repaired `[BDDHP17-E2]`).**  Taking
`V = W = ⟨1, x₁, …, xₙ⟩` in Proposition 5.2 yields `HasUniformDetRep K n 3 (2n + 1)` and
`N*(n, 3) ≤ 2n + 1` over any commutative ring `K` (correcting the `2n - 1` prose typo on p. 15,
matching Table 6.1 and Section 9). -/
theorem deg3_hasUniformDetRep (K : Type*) [CommRing K] (n : ℕ) :
    HasUniformDetRep K n 3 (2 * n + 1) := by
  have hrep := prop52_of_connectedToZero (K := K) (d := 3) (deg1Set_connectedToZero n)
    (deg1Set_connectedToZero n) fun a ha => by
      have hdeg : ∑ i, a i ≤ 3 := mem_simplex.mp ha
      by_cases hle1 : ∑ i, a i ≤ 1
      · exact ⟨a, mem_deg1Set_of_sum_le_one hle1, 0, Finset.mem_insert_self _ _, Or.inl (by simp)⟩
      · have ha0 : a ≠ 0 := fun h => hle1 (by simp [h])
        obtain ⟨b, i, haeq, hsumb⟩ := split_one_step ha0
        by_cases hb1 : ∑ t, b t ≤ 1
        · exact ⟨b, mem_deg1Set_of_sum_le_one hb1, 0, Finset.mem_insert_self _ _,
            Or.inr ⟨i, by simpa using haeq⟩⟩
        · have hb0 : b ≠ 0 := fun h => hb1 (by simp [h])
          obtain ⟨c, j, hbeq, hsumc⟩ := split_one_step hb0
          refine ⟨c, mem_deg1Set_of_sum_le_one (by omega), Pi.single j 1,
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩),
            Or.inr ⟨i, ?_⟩⟩
          rw [haeq, hbeq]
  have hcard : (deg1Set n).card + (deg1Set n).card - 1 = 2 * n + 1 := by
    rw [card_deg1Set]; omega
  rwa [hcard] at hrep

/-- Repaired cubic bound `N*(n, 3) ≤ 2n + 1` over any commutative ring `K`. -/
theorem minUniformDetSize_deg3_le (K : Type*) [CommRing K] (n : ℕ) :
    minUniformDetSize K n 3 ≤ 2 * n + 1 :=
  minUniformDetSize_le (deg3_hasUniformDetRep K n)

/-- **Erratum `[BDDHP17-E2]` check:** With `V = W = ⟨1, x₁, …, xₙ⟩` (`dim V = dim W = n + 1`),
Proposition 5.2 produces size `dim V + dim W - 1 = 2n + 1 ≠ 2n - 1` (confirming Table 6.1 and
Section 9 against the `2n - 1` misprint on p. 15). -/
theorem deg3_twoFactor_size_erratum (n : ℕ) :
    (n + 1) + (n + 1) - 1 = 2 * n + 1 ∧ 2 * n + 1 ≠ 2 * n - 1 := by
  omega

/-- **Turán `(n, 4, 2)`-system (Example 6.3).**  A family `S` of `2`-element subsets of `Fin n`
such that every `4`-element subset of `Fin n` contains at least one pair from `S`. -/
def IsTuran42System {n : ℕ} (S : Finset (Finset (Fin n))) : Prop :=
  (∀ e ∈ S, e.card = 2) ∧ ∀ Q : Finset (Fin n), Q.card = 4 → ∃ e ∈ S, e ⊆ Q

/-- Exact Turán number `T(n, 4, 2) = m n - 3 m (m + 1) / 2` where `m = ⌊n / 3⌋` (Eq. (6.3)). -/
def turan42Num (n : ℕ) : ℕ :=
  (n / 3) * n - 3 * (n / 3) * (n / 3 + 1) / 2

/-- Recurrence `T(n, 4, 2) = T(n - 3, 4, 2) + (n - 3)` for all `n ≥ 4`. -/
theorem turan42Num_recurrence {n : ℕ} (hn : 4 ≤ n) :
    turan42Num n = turan42Num (n - 3) + (n - 3) := by
  unfold turan42Num
  set q := (n - 3) / 3
  set r := (n - 3) % 3
  have hr : r < 3 := Nat.mod_lt _ (by norm_num)
  have hnm3 : n - 3 = 3 * q + r := (Nat.div_add_mod (n - 3) 3).symm
  have hn_eq : n = 3 * (q + 1) + r := by omega
  have hdiv : n / 3 = q + 1 := by omega
  rw [hdiv]
  have hev1 : 2 ∣ q * (q + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self q)
  obtain ⟨a, ha⟩ := hev1
  have h1 : 3 * q * (q + 1) / 2 = 3 * a := by
    have : 3 * q * (q + 1) = 2 * (3 * a) := by linarith
    omega
  have h2 : 3 * (q + 1) * (q + 1 + 1) / 2 = 3 * a + 3 * (q + 1) := by
    have : 3 * (q + 1) * (q + 1 + 1) = 2 * (3 * a + 3 * (q + 1)) := by nlinarith
    omega
  rw [h1, h2]
  have hle1 : 3 * a ≤ q * (n - 3) := by
    have h1' : 2 * (3 * a) = 3 * (q * q) + 3 * q := by
      rw [show 2 * (3 * a) = 3 * (2 * a) by ring, ← ha]; ring
    have h2' : 2 * (q * (n - 3)) = 6 * (q * q) + 2 * (q * r) := by
      rw [hnm3]; ring
    have hqsq : q ≤ q * q := Nat.le_mul_self q
    omega
  have hle2 : 3 * a + 3 * (q + 1) ≤ (q + 1) * n := by
    have h1' : 2 * (3 * a + 3 * (q + 1)) = 3 * (q * q) + 9 * q + 6 := by
      rw [show 2 * (3 * a + 3 * (q + 1)) = 3 * (2 * a) + 6 * q + 6 by ring, ← ha]; ring
    have h2' : 2 * ((q + 1) * n) = 6 * (q * q) + 12 * q + 6 + 2 * ((q + 1) * r) := by
      rw [hn_eq]; ring
    omega
  zify [hle1, hle2, show 3 ≤ n by omega]
  have haZ : (q : ℤ) * ((q : ℤ) + 1) = 2 * (a : ℤ) := by exact_mod_cast ha
  have hnZ : (n : ℤ) = 3 * ((q : ℤ) + 1) + (r : ℤ) := by exact_mod_cast hn_eq
  nlinarith

/-- For every `n : ℕ`, `T(n, 4, 2) ≤ C(n, 2)`. -/
theorem turan42Num_le_choose_two (n : ℕ) : turan42Num n ≤ n.choose 2 := by
  rw [Nat.choose_two_right, turan42Num]
  set q := n / 3
  set r := n % 3
  have hr : r < 3 := Nat.mod_lt _ (by norm_num)
  have hn_eq : n = 3 * q + r := (Nat.div_add_mod n 3).symm
  obtain ⟨a, ha⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self q)
  have h1 : 3 * q * (q + 1) / 2 = 3 * a := by
    have : 3 * q * (q + 1) = 2 * (3 * a) := by linarith
    omega
  rw [h1]
  have hle : 3 * a ≤ q * n := by
    have h1' : 2 * (3 * a) = 3 * (q * q) + 3 * q := by
      rw [show 2 * (3 * a) = 3 * (2 * a) by ring, ← ha]; ring
    have h2' : 2 * (q * n) = 6 * (q * q) + 2 * (q * r) := by
      rw [hn_eq]; ring
    have hqsq : q ≤ q * q := Nat.le_mul_self q
    omega
  have h2 : 2 * (q * n - 3 * a) ≤ n * (n - 1) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hnn : n * (n - 1) + n = n * n := by
        cases n with
        | zero => contradiction
        | succ m => simp; ring
      have h1' : 2 * (3 * a) = 3 * (q * q) + 3 * q := by
        rw [show 2 * (3 * a) = 3 * (2 * a) by ring, ← ha]; ring
      have h2' : 2 * (q * n) = 6 * (q * q) + 2 * (q * r) := by
        rw [hn_eq]; ring
      have h3' : n * n = 9 * (q * q) + 6 * (q * r) + r * r := by
        rw [hn_eq]; ring
      have hrsq : r ≤ r * r := Nat.le_mul_self r
      omega
  omega

/-- Canonical Turán `(n, 4, 2)` construction: all pairs `{i, j}` in the same mod-`3` residue class
(`i ≡ j (mod 3)`). -/
def turan42Construct (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin 3)).biUnion fun g =>
    ((Finset.univ : Finset (Fin n)).filter fun i => i.1 % 3 = g.1).powersetCard 2

/-- `turan42Construct n` is a valid Turán `(n, 4, 2)`-system for every `n : ℕ`. -/
theorem turan42Construct_isSystem (n : ℕ) : IsTuran42System (turan42Construct n) := by
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨g, _, hge⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_powersetCard.mp hge).2
  · intro Q hQ
    let f : Fin n → Fin 3 := fun i => ⟨i.1 % 3, Nat.mod_lt _ (by norm_num)⟩
    have hlt : (Finset.univ : Finset (Fin 3)).card < Q.card := by simp [hQ]
    obtain ⟨i, hi, j, hj, hij, hfeq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := f) hlt (fun _ _ => Finset.mem_univ _)
    refine ⟨{i, j}, Finset.mem_biUnion.mpr ⟨f i, Finset.mem_univ _, Finset.mem_powersetCard.mpr
      ⟨?_, Finset.card_pair hij⟩⟩, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · rw [Finset.mem_singleton.mp hx']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (congrArg Fin.val hfeq).symm⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hi
      · exact Finset.mem_singleton.mp hx' ▸ hj

/-- The exact cardinality of `turan42Construct n` equals `turan42Num n`. -/
theorem turan42Construct_card (n : ℕ) : (turan42Construct n).card = turan42Num n := by
  let B (g : Fin 3) : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter fun i => i.1 % 3 = g.1
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))
      fun g => (B g).powersetCard 2 := by
    intro g1 _ g2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨hsub1, hcard1⟩ := Finset.mem_powersetCard.mp he1
    obtain ⟨hsub2, _⟩ := Finset.mem_powersetCard.mp he2
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    have hx1 := (Finset.mem_filter.mp (hsub1 hx)).2
    have hx2 := (Finset.mem_filter.mp (hsub2 hx)).2
    exact hne (Fin.ext (hx1.symm.trans hx2))
  have hsum : (turan42Construct n).card = ∑ g : Fin 3, (B g).card.choose 2 := by
    change ((Finset.univ : Finset (Fin 3)).biUnion fun g => (B g).powersetCard 2).card = _
    rw [Finset.card_biUnion (fun g1 hg1 g2 hg2 hne => hdisj hg1 hg2 hne)]
    refine Finset.sum_congr rfl fun g _ => Finset.card_powersetCard 2 (B g)
  rw [hsum, Fin.sum_univ_three]
  -- Compute `|(B g)|` for `g = 0, 1, 2` via `n = 3q + r`.
  set q := n / 3
  set r := n % 3
  have hr : r < 3 := Nat.mod_lt _ (by norm_num)
  have hn_eq : n = 3 * q + r := (Nat.div_add_mod n 3).symm
  have hBcard : ∀ g : Fin 3, (B g).card = if g.1 < r then q + 1 else q := by
    intro g
    have hbij : (B g).card = (Finset.range (if g.1 < r then q + 1 else q)).card := by
      refine Finset.card_bij (fun i _ => i.1 / 3) ?_ ?_ ?_
      · intro i hi
        have hmod := (Finset.mem_filter.mp hi).2
        have hilt := i.isLt
        rw [Finset.mem_range]
        split_ifs <;> omega
      · intro i hi j hj hij
        have hmi := (Finset.mem_filter.mp hi).2
        have hmj := (Finset.mem_filter.mp hj).2
        exact Fin.ext (by omega)
      · intro t ht
        rw [Finset.mem_range] at ht
        have hlt : 3 * t + g.1 < n := by split_ifs at ht <;> omega
        refine ⟨⟨3 * t + g.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp; have := g.isLt; omega
        · dsimp; have := g.isLt; omega
    simpa using hbij
  rw [hBcard 0, hBcard 1, hBcard 2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.choose_two_right, turan42Num]
  obtain ⟨a, ha⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self q)
  have hdiv : n / 3 = q := rfl
  have hqq : q * q + q = 2 * a := by linarith [show q * (q + 1) = q * q + q by ring]
  have hq_le_a : q ≤ a := by have := Nat.le_mul_self q; omega
  have h3a : 3 * q * (q + 1) / 2 = 3 * a := by
    have : 3 * q * (q + 1) = 2 * (3 * a) := by linarith
    omega
  have hq1 : (q + 1) * q / 2 = a := by rw [mul_comm, ha]; omega
  have hq0 : q * (q - 1) / 2 = a - q := by
    rcases eq_or_ne q 0 with hq_zero | hqne
    · rw [hq_zero] at ha ⊢; omega
    · have hsub1 : q * (q - 1) + 2 * q = q * (q + 1) := by
        cases hq : q with
        | zero => exact absurd hq hqne
        | succ m => simp; ring
      omega
  rw [hdiv, h3a]
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr_cases with hr0 | hr1 | hr2
  · simp only [hr0, Nat.not_lt_zero, ite_false, hq0]
    have hqn : q * n = 3 * (q * q) := by rw [hn_eq, hr0]; ring
    omega
  · simp only [hr1, show (0 : ℕ) < 1 by omega, ite_true, show ¬(1 : ℕ) < 1 by omega,
      show ¬(2 : ℕ) < 1 by omega, ite_false, Nat.add_sub_cancel, hq1, hq0]
    have hqn : q * n = 3 * (q * q) + q := by rw [hn_eq, hr1]; ring
    omega
  · simp only [hr2, show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega, ite_true,
      show ¬(2 : ℕ) < 2 by omega, ite_false, Nat.add_sub_cancel, hq1, hq0]
    have hqn : q * n = 3 * (q * q) + 2 * q := by rw [hn_eq, hr2]; ring
    omega

/-- **Inline `0`-BB Turán `(n, 4, 2)` optimality (lower bound).**  Every Turán `(n, 4, 2)`-system
on `Fin n` has at least `T(n, 4, 2) = m n - 3 m (m + 1) / 2` pairs (`m = ⌊n / 3⌋`). -/
theorem turan42_card_ge : ∀ {n : ℕ} {S : Finset (Finset (Fin n))},
    IsTuran42System S → turan42Num n ≤ S.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hS
    by_cases hn4 : n < 4
    · have h0 : turan42Num n = 0 := by
        unfold turan42Num
        interval_cases n <;> decide
      omega
    · push Not at hn4
      -- Either every pair lies in `S` (so `|S| = C(n, 2) ≥ T(n, 4, 2)`), or there is a non-edge.
      by_cases hall : (Finset.univ : Finset (Fin n)).powersetCard 2 ⊆ S
      · calc turan42Num n ≤ n.choose 2 := turan42Num_le_choose_two n
          _ = ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
                rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          _ ≤ S.card := Finset.card_le_card hall
      · obtain ⟨e0, he0_mem, he0_nS⟩ := Finset.not_subset.mp hall
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he0_mem).2
        -- Construct a 3-subset `T = {u, v, z}` such that every `w ∉ T` has an `S`-edge to `T`.
        have hexT : ∃ T : Finset (Fin n), T.card = 3 ∧
            ∀ w ∈ (Finset.univ : Finset (Fin n)) \ T, ∃ t ∈ T, ({w, t} : Finset (Fin n)) ∈ S := by
          by_cases hind : ∃ z : Fin n, z ≠ u ∧ z ≠ v ∧ ({u, z} : Finset (Fin n)) ∉ S ∧
              ({v, z} : Finset (Fin n)) ∉ S
          · obtain ⟨z, hzu, hzv, huz, hvz⟩ := hind
            let T : Finset (Fin n) := {u, v, z}
            have hT3 : T.card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hzv.symm]
              simp [huv, hzu.symm]
            refine ⟨T, hT3, fun w hw => ?_⟩
            have hwnT : w ∉ T := (Finset.mem_sdiff.mp hw).2
            have hQ4 : (insert w T).card = 4 := by
              rw [Finset.card_insert_of_notMem hwnT, hT3]
            obtain ⟨e, heS, heQ⟩ := hS.2 (insert w T) hQ4
            obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hS.1 e heS)
            have hsubT : ¬({a, b} : Finset (Fin n)) ⊆ T := by
              intro hsub
              have haT : a ∈ T := hsub (by simp)
              have hbT : b ∈ T := hsub (by simp)
              simp only [T, Finset.mem_insert, Finset.mem_singleton] at haT hbT
              rcases haT with rfl | rfl | rfl <;> rcases hbT with rfl | rfl | rfl
              · exact hab rfl
              · exact he0_nS heS
              · exact huz heS
              · exact he0_nS (by rwa [Finset.pair_comm])
              · exact hab rfl
              · exact hvz heS
              · exact huz (by rwa [Finset.pair_comm])
              · exact hvz (by rwa [Finset.pair_comm])
              · exact hab rfl
            have hw_in : w ∈ ({a, b} : Finset (Fin n)) := by
              by_contra hnw
              refine hsubT fun x hx => ?_
              rcases Finset.mem_insert.mp (heQ hx) with rfl | hxT
              · exact absurd hx hnw
              · exact hxT
            rcases Finset.mem_insert.mp hw_in with hwa | hwb
            · subst hwa
              refine ⟨b, ?_, heS⟩
              have hbQ : b ∈ insert w T := heQ (by simp)
              rcases Finset.mem_insert.mp hbQ with hbw | hbT
              · exact absurd hbw.symm hab
              · exact hbT
            · have hwb' : w = b := Finset.mem_singleton.mp hwb
              subst hwb'
              refine ⟨a, ?_, by rwa [Finset.pair_comm]⟩
              have haQ : a ∈ insert w T := heQ (by simp)
              rcases Finset.mem_insert.mp haQ with haw | haT
              · exact absurd haw hab
              · exact haT
          · push Not at hind
            have hrem_ne : ((Finset.univ : Finset (Fin n)) \ {u, v}).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              have hcard := congrArg Finset.card hemp
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, Finset.card_pair huv, Finset.card_empty] at hcard
              omega
            obtain ⟨z, hz⟩ := hrem_ne
            have hzu : z ≠ u := fun h => (Finset.mem_sdiff.mp hz).2 (by simp [h])
            have hzv : z ≠ v := fun h => (Finset.mem_sdiff.mp hz).2 (by simp [h])
            let T : Finset (Fin n) := {u, v, z}
            have hT3 : T.card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hzv.symm]
              simp [huv, hzu.symm]
            refine ⟨T, hT3, fun w hw => ?_⟩
            have hwnT : w ∉ T := (Finset.mem_sdiff.mp hw).2
            have hwu : w ≠ u := fun h => hwnT (by simp [T, h])
            have hwv : w ≠ v := fun h => hwnT (by simp [T, h])
            by_cases huw : ({u, w} : Finset (Fin n)) ∈ S
            · exact ⟨u, by simp [T], by rwa [Finset.pair_comm]⟩
            · exact ⟨v, by simp [T], by rw [Finset.pair_comm]; exact hind w hwu hwv huw⟩
        obtain ⟨T, hT3, hcross⟩ := hexT
        let U : Finset (Fin n) := Finset.univ \ T
        have hUcard : U.card = n - 3 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, hT3]
        let Scross : Finset (Finset (Fin n)) := S.filter fun e => (e ∩ U).card = 1
        let Sin : Finset (Finset (Fin n)) := S.filter fun e => e ⊆ U
        have hdisj : Disjoint Scross Sin := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          have h1 := (Finset.mem_filter.mp he1).2
          have h2 := (Finset.mem_filter.mp he2).2
          have hcard2 := hS.1 e (Finset.mem_filter.mp he1).1
          rw [Finset.inter_eq_left.mpr h2, hcard2] at h1
          omega
        have hsub : Scross ∪ Sin ⊆ S :=
          Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        -- `|Scross| ≥ |U| = n - 3`.
        have hScross_ge : n - 3 ≤ Scross.card := by
          rw [← hUcard]
          classical
          let pick : Fin n → Finset (Fin n) := fun w =>
            if hw : w ∈ U then {w, Classical.choose (hcross w hw)} else ∅
          refine Finset.card_le_card_of_injOn pick ?_ ?_
          · intro w hw
            have hwU : w ∈ U := hw
            let t := Classical.choose (hcross w hwU)
            have ht : t ∈ T ∧ ({w, t} : Finset (Fin n)) ∈ S := Classical.choose_spec (hcross w hwU)
            have hwt_inter : ({w, t} : Finset (Fin n)) ∩ U = {w} := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hxU⟩
                · rfl
                · exact absurd ht.1 (Finset.mem_sdiff.mp hxU).2
              · rintro rfl; exact ⟨Or.inl rfl, hwU⟩
            simp only [Finset.mem_coe, Scross, Finset.mem_filter, pick, hwU, dite_true]
            exact ⟨ht.2, by rw [hwt_inter, Finset.card_singleton]⟩
          · intro w1 hw1 w2 hw2 heq
            have hw1U : w1 ∈ U := hw1
            have hw2U : w2 ∈ U := hw2
            have ht1 := (Classical.choose_spec (hcross w1 hw1U)).1
            have ht2 := (Classical.choose_spec (hcross w2 hw2U)).1
            have h1 : pick w1 ∩ U = {w1} := by
              ext x; simp only [pick, hw1U, dite_true, Finset.mem_inter, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hxU⟩
                · rfl
                · exact absurd ht1 (Finset.mem_sdiff.mp hxU).2
              · rintro rfl; exact ⟨Or.inl rfl, hw1U⟩
            have h2 : pick w2 ∩ U = {w2} := by
              ext x; simp only [pick, hw2U, dite_true, Finset.mem_inter, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hxU⟩
                · rfl
                · exact absurd ht2 (Finset.mem_sdiff.mp hxU).2
              · rintro rfl; exact ⟨Or.inl rfl, hw2U⟩
            have hsing : ({w1} : Finset (Fin n)) = {w2} := by rw [← h1, heq, h2]
            exact Finset.singleton_injective hsing
        -- `|Sin| ≥ T(n - 3, 4, 2)` by induction on `U ≃ Fin (n - 3)`.
        have hSin_ge : turan42Num (n - 3) ≤ Sin.card := by
          let φ : Fin (n - 3) ≃ ↥U := Fintype.equivOfCardEq (by simp [hUcard])
          let toSub : Finset (Fin n) → Finset (Fin (n - 3)) :=
            fun e => Finset.univ.filter fun i => (φ i).1 ∈ e
          let S' : Finset (Finset (Fin (n - 3))) := Sin.image toSub
          have hS'_sys : IsTuran42System S' := by
            refine ⟨?_, ?_⟩
            · intro e' he'
              obtain ⟨e, heSin, rfl⟩ := Finset.mem_image.mp he'
              obtain ⟨heS, heU⟩ := Finset.mem_filter.mp heSin
              have hcard_eq : (toSub e).card = e.card := by
                refine Finset.card_bij (fun i _ => (φ i).1) ?_ ?_ ?_
                · intro i hi; exact (Finset.mem_filter.mp hi).2
                · intro i _ j _ hij; exact φ.injective (Subtype.ext hij)
                · intro x hx
                  exact ⟨φ.symm ⟨x, heU hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hx]⟩,
                    by simp⟩
              rw [hcard_eq, hS.1 e heS]
            · intro Q' hQ'
              let Q : Finset (Fin n) := Q'.image fun i => (φ i).1
              have hQ4 : Q.card = 4 := by
                rw [Finset.card_image_of_injective _ (fun i j hij => φ.injective (Subtype.ext hij)),
                  hQ']
              obtain ⟨e, heS, heQ⟩ := hS.2 Q hQ4
              have heU : e ⊆ U := fun x hx => by
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (heQ hx)
                exact (φ i).2
              refine ⟨toSub e, Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, heU⟩, rfl⟩,
                fun i hi => ?_⟩
              have hmemQ : (φ i).1 ∈ Q := heQ (Finset.mem_filter.mp hi).2
              obtain ⟨j, hjQ', hjeq⟩ := Finset.mem_image.mp hmemQ
              exact (φ.injective (Subtype.ext hjeq)) ▸ hjQ'
          have hih := ih (n - 3) (by omega) hS'_sys
          exact hih.trans Finset.card_image_le
        calc turan42Num n = turan42Num (n - 3) + (n - 3) := turan42Num_recurrence hn4
          _ ≤ Sin.card + Scross.card := Nat.add_le_add hSin_ge hScross_ge
          _ = (Scross ∪ Sin).card := by rw [Finset.card_union_of_disjoint hdisj, add_comm]
          _ ≤ S.card := Finset.card_le_card hsub

/-- **Example 6.3 (general Turán construction for `d = 4`).**  Given any Turán `(n, 4, 2)`-system
`S`, taking `V = {1, x_i, x_i²}` and `W = {1, x_i} ∪ {x_i x_j | {i, j} ∈ S}` in Proposition 5.2
gives `HasUniformDetRep K n 4 (3n + 1 + |S|)` over any commutative ring `K`. -/
theorem example_6_3_of_turan42 (K : Type*) [CommRing K] {n : ℕ}
    {S : Finset (Finset (Fin n))} (hS : IsTuran42System S) :
    HasUniformDetRep K n 4 (3 * n + 1 + S.card) := by
  classical
  let V : Finset (Fin n → ℕ) :=
    deg1Set n ∪ Finset.univ.image fun i : Fin n => (Pi.single i 2 : Fin n → ℕ)
  let pairToExp : Finset (Fin n) → (Fin n → ℕ) := fun e i => if i ∈ e then 1 else 0
  let W : Finset (Fin n → ℕ) := deg1Set n ∪ S.image pairToExp
  have hVconn : ConnectedToZero V := by
    refine ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _), fun a ha hne => ?_⟩
    rcases Finset.mem_union.mp ha with ha1 | ha2
    · obtain ⟨β, hβ, i, haeq⟩ := (deg1Set_connectedToZero n).2 a ha1 hne
      exact ⟨β, Finset.mem_union_left _ hβ, i, haeq⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha2
      refine ⟨Pi.single i 1,
        Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)),
        i, ?_⟩
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
  have hWconn : ConnectedToZero W := by
    refine ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _), fun a ha hne => ?_⟩
    rcases Finset.mem_union.mp ha with ha1 | ha2
    · obtain ⟨β, hβ, i, haeq⟩ := (deg1Set_connectedToZero n).2 a ha1 hne
      exact ⟨β, Finset.mem_union_left _ hβ, i, haeq⟩
    · obtain ⟨e, heS, rfl⟩ := Finset.mem_image.mp ha2
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (hS.1 e heS)
      refine ⟨Pi.single i 1,
        Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)),
        j, ?_⟩
      funext k
      by_cases hki : k = i
      · subst hki; simp [pairToExp, hij]
      · by_cases hkj : k = j
        · subst hkj; simp [pairToExp, hij.symm]
        · simp [pairToExp, hki, hkj]
  have hVcard : V.card = 2 * n + 1 := by
    have hdisj : Disjoint (deg1Set n)
        (Finset.univ.image fun i : Fin n => (Pi.single i 2 : Fin n → ℕ)) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha2
      rcases Finset.mem_insert.mp ha1 with h0 | h1
      · have := congrFun h0 i; simp at this
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1
        have := congrFun hj i; by_cases hij : i = j <;> simp [hij] at this
    rw [Finset.card_union_of_disjoint hdisj, card_deg1Set, Finset.card_image_of_injective]
    · simp; omega
    · intro i j hij
      by_contra hne
      have := congrFun hij i; simp [hne] at this
  have hWcard : W.card = n + 1 + S.card := by
    have hdisj : Disjoint (deg1Set n) (S.image pairToExp) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      obtain ⟨e, heS, rfl⟩ := Finset.mem_image.mp ha2
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (hS.1 e heS)
      rcases Finset.mem_insert.mp ha1 with h0 | h1
      · have := congrFun h0 i; simp [pairToExp] at this
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h1
        have hki := congrFun hk i
        have hkj := congrFun hk j
        simp only [pairToExp, Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
          ite_true] at hki hkj
        by_cases h1 : i = k
        · subst h1; simp [hij.symm] at hkj
        · simp [h1] at hki
    have hinj : Set.InjOn pairToExp S := by
      intro e1 _ e2 _ heq
      ext i
      have hi := congrFun heq i
      simp only [pairToExp] at hi
      by_cases h1 : i ∈ e1 <;> by_cases h2 : i ∈ e2 <;> simp [h1, h2] at hi ⊢
    rw [Finset.card_union_of_disjoint hdisj, card_deg1Set, Finset.card_image_of_injOn hinj]
  have hcov : ∀ a ∈ simplex n 4,
      ∃ β ∈ V, ∃ γ ∈ W, a = β + γ ∨ ∃ i : Fin n, a = β + γ + Pi.single i 1 := by
    intro a ha
    have hdeg : ∑ i, a i ≤ 4 := mem_simplex.mp ha
    by_cases hsq : ∃ i : Fin n, 2 ≤ a i
    · obtain ⟨i, hi⟩ := hsq
      let r : Fin n → ℕ := Function.update a i (a i - 2)
      have haeq : a = Pi.single i 2 + r := by
        funext k
        by_cases hk : k = i
        · subst hk; simp [r, Pi.single_eq_same]; omega
        · simp [r, hk]
      have hrdeg : ∑ t, r t ≤ 2 := by
        have : ∑ t, a t = 2 + ∑ t, r t := by
          rw [haeq]
          simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
            ite_true]
        omega
      have hiV : (Pi.single i 2 : Fin n → ℕ) ∈ V :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      by_cases hr1 : ∑ t, r t ≤ 1
      · exact ⟨Pi.single i 2, hiV, r, Finset.mem_union_left _ (mem_deg1Set_of_sum_le_one hr1),
          Or.inl haeq⟩
      · have hr0 : r ≠ 0 := fun h => hr1 (by simp [h])
        obtain ⟨γ, j, hreq, hsumγ⟩ := split_one_step hr0
        refine ⟨Pi.single i 2, hiV, γ, Finset.mem_union_left _ (mem_deg1Set_of_sum_le_one (by omega)),
          Or.inr ⟨j, ?_⟩⟩
        rw [haeq, hreq, add_assoc]
    · push Not at hsq
      by_cases hle3 : ∑ i, a i ≤ 3
      · by_cases hle1 : ∑ i, a i ≤ 1
        · exact ⟨a, Finset.mem_union_left _ (mem_deg1Set_of_sum_le_one hle1), 0,
            Finset.mem_union_left _ (Finset.mem_insert_self _ _), Or.inl (by simp)⟩
        · have ha0 : a ≠ 0 := fun h => hle1 (by simp [h])
          obtain ⟨b, i, haeq, hsumb⟩ := split_one_step ha0
          by_cases hb1 : ∑ t, b t ≤ 1
          · exact ⟨b, Finset.mem_union_left _ (mem_deg1Set_of_sum_le_one hb1), 0,
              Finset.mem_union_left _ (Finset.mem_insert_self _ _), Or.inr ⟨i, by simpa using haeq⟩⟩
          · have hb0 : b ≠ 0 := fun h => hb1 (by simp [h])
            obtain ⟨c, j, hbeq, hsumc⟩ := split_one_step hb0
            refine ⟨c, Finset.mem_union_left _ (mem_deg1Set_of_sum_le_one (by omega)),
              Pi.single j 1, Finset.mem_union_left _ (Finset.mem_insert_of_mem
                (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)), Or.inr ⟨i, ?_⟩⟩
            rw [haeq, hbeq]
      · -- Every `a i ≤ 1` and `∑ a i = 4`, so `Q = {i | a i = 1}` has card `4`!
        let Q : Finset (Fin n) := Finset.univ.filter fun i => a i = 1
        have hQ4 : Q.card = 4 := by
          have hsumQ : ∑ i, a i = Q.card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            have := hsq i; split_ifs <;> omega
          omega
        obtain ⟨e, heS, heQ⟩ := hS.2 Q hQ4
        have hrem2 : (Q \ e).card = 2 := by
          rw [Finset.card_sdiff_of_subset heQ, hQ4, hS.1 e heS]
        obtain ⟨k, l, hkl, hQdiff⟩ := Finset.card_eq_two.mp hrem2
        have hkQ : k ∈ Q ∧ k ∉ e := Finset.mem_sdiff.mp (by rw [hQdiff]; simp)
        have hlQ : l ∈ Q ∧ l ∉ e := Finset.mem_sdiff.mp (by rw [hQdiff]; simp)
        have hsum_eq : a = Pi.single k 1 + pairToExp e + Pi.single l 1 := by
          funext t
          by_cases hk : t = k
          · subst hk
            simp [hkl, pairToExp, hkQ.2, (Finset.mem_filter.mp hkQ.1).2]
          · by_cases hl : t = l
            · subst hl
              simp [hkl.symm, pairToExp, hlQ.2, (Finset.mem_filter.mp hlQ.1).2]
            · by_cases hte : t ∈ e
              · have htQ := heQ hte
                simp [hk, hl, pairToExp, hte, (Finset.mem_filter.mp htQ).2]
              · have htnQ : t ∉ Q := by
                  intro htQ
                  have : t ∈ Q \ e := Finset.mem_sdiff.mpr ⟨htQ, hte⟩
                  rw [hQdiff] at this
                  rcases Finset.mem_insert.mp this with rfl | h'
                  · exact hk rfl
                  · exact hl (Finset.mem_singleton.mp h')
                have hat0 : a t = 0 := by
                  have := hsq t
                  have hne1 : a t ≠ 1 := fun h => htnQ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                  omega
                simp [hk, hl, pairToExp, hte, hat0]
        exact ⟨Pi.single k 1,
          Finset.mem_union_left _ (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)),
          pairToExp e, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, heS, rfl⟩),
          Or.inr ⟨l, hsum_eq⟩⟩
  have hrep := prop52_of_connectedToZero (K := K) hVconn hWconn hcov
  have htot : V.card + W.card - 1 = 3 * n + 1 + S.card := by rw [hVcard, hWcard]; omega
  rwa [htot] at hrep

/-- **Example 6.3 (`d = 4` quartic bound).**  For every `n : ℕ` and every commutative ring `K`,
`N*(n, 4) ≤ 3n + 1 + T(n, 4, 2)` (yielding `10, 14, 18, 22, 27, 32` for `n = 3, …, 8`, matching
Table 6.1 and `1/6 n² + O(n)`). -/
theorem example_6_3_deg4_bound (K : Type*) [CommRing K] (n : ℕ) :
    minUniformDetSize K n 4 ≤ 3 * n + 1 + turan42Num n := by
  rw [← turan42Construct_card n]
  exact minUniformDetSize_le (example_6_3_of_turan42 K (turan42Construct_isSystem n))

/-! ### Kernel-verified Table 6.2 checker and repaired entries (`[BDDHP17-E3]`) -/

/-- Converts a list of `ℕ` exponents to a function `Fin n → ℕ` (zero-padded). -/
def listToExp (n : ℕ) (v : List ℕ) : Fin n → ℕ := fun i => v.getD i.1 0

/-- Checks whether every entry of a list of natural numbers is `0`. -/
def isZeroList (v : List ℕ) : Bool := v.all (· == 0)

/-- Decrements index `i` of a list of natural numbers by `1`. -/
def expSubOne (v : List ℕ) (i : ℕ) : List ℕ := v.set i (v.getD i 0 - 1)

/-- Decidable connectedness-to-zero check for a list of `n`-tuples of natural numbers. -/
def isConnList (n : ℕ) (V : List (List ℕ)) : Bool :=
  (V.any fun v => v.length == n && isZeroList v) &&
  V.all fun v => v.length == n &&
    (isZeroList v || (List.range n).any fun i => decide (0 < v.getD i 0) && V.contains (expSubOne v i))

/-- Structural check that `b + c ≤ a` coordinatewise and `slack + ∑ (a_i - (b_i + c_i)) ≤ 1`. -/
def listNearRec : List ℕ → List ℕ → List ℕ → ℕ → Bool
  | [], [], [], slack => decide (slack ≤ 1)
  | x :: xs, y :: ys, z :: zs, slack =>
      if y + z ≤ x then listNearRec xs ys zs (slack + (x - (y + z))) else false
  | _, _, _, _ => false

/-- Low-depth recursive simplex check (`∀ a ∈ Δ_d(n), f a = true`), avoiding deep list flattening. -/
def allSimplexCheckAux (f : List ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0, _, acc => f acc.reverse
  | n + 1, d, acc =>
      (List.range (d + 1)).all fun k => allSimplexCheckAux f n (d - k) (k :: acc)

/-- Decidable verifier for Proposition 5.2 Table 6.2 monomial lists `(V, W)`. -/
def table62Check (n d : ℕ) (V W : List (List ℕ)) : Bool :=
  isConnList n V && isConnList n W &&
  allSimplexCheckAux (fun a => V.any fun b => W.any fun c => listNearRec a b c 0) n d []

private theorem isZeroList_eq_zero {n : ℕ} {v : List ℕ} (hz : isZeroList v = true) :
    listToExp n v = 0 := by
  funext i
  simp only [listToExp, Pi.zero_apply]
  by_cases hi : i.1 < v.length
  · rw [List.getD_eq_getElem _ _ hi]
    have hmem : v[i.1] ∈ v := List.getElem_mem hi
    have h := List.all_eq_true.mp hz _ hmem
    simpa using h
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]

private theorem isConnList_sound {n : ℕ} {V : List (List ℕ)} (hV : isConnList n V = true) :
    ConnectedToZero (V.map (listToExp n)).toFinset := by
  rw [isConnList, Bool.and_eq_true] at hV
  obtain ⟨h0, hall⟩ := hV
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv, hvlz⟩ := List.any_eq_true.mp h0
    rw [Bool.and_eq_true] at hvlz
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨v, hv, isZeroList_eq_zero hvlz.2⟩
  · intro a ha hne
    rw [List.mem_toFinset, List.mem_map] at ha
    obtain ⟨v, hv, rfl⟩ := ha
    have hv_ok := List.all_eq_true.mp hall v hv
    rw [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hv_ok
    obtain ⟨hvlen, hvz | hstep⟩ := hv_ok
    · exact absurd (isZeroList_eq_zero hvz) hne
    · obtain ⟨i, hi_rng, hi_ok⟩ := List.any_eq_true.mp hstep
      rw [List.mem_range] at hi_rng
      rw [Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem, decide_eq_true_eq] at hi_ok
      refine ⟨listToExp n (expSubOne v i),
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨expSubOne v i, hi_ok.2, rfl⟩), ⟨i, hi_rng⟩, ?_⟩
      funext j
      simp only [listToExp, expSubOne, Pi.add_apply]
      by_cases hj : j = ⟨i, hi_rng⟩
      · subst hj
        have hlen_set : i < (v.set i (v.getD i 0 - 1)).length := by simp [hvlen, hi_rng]
        have h1 : v.getD i 0 = v[i]'(by omega) := List.getD_eq_getElem _ _ (by omega)
        have h2 : (v.set i (v.getD i 0 - 1)).getD i 0 = v.getD i 0 - 1 := by
          rw [List.getD_eq_getElem _ _ hlen_set, List.getElem_set_self (by omega)]
        simp only [Pi.single_eq_same]
        rw [h2]
        have hpos := hi_ok.1
        omega
      · have hjne : j.1 ≠ i := fun h => hj (Fin.ext h)
        rw [Pi.single_eq_of_ne hj, add_zero,
          List.getD_eq_getElem _ _ (by simp [hvlen, j.isLt]),
          List.getD_eq_getElem _ _ (by simp [hvlen, j.isLt]),
          List.getElem_set_ne (Ne.symm hjne)]

private theorem listNearRec_sound : ∀ (a b c : List ℕ) (slack : ℕ),
    listNearRec a b c slack = true →
    a.length = b.length ∧ a.length = c.length ∧
    (∀ i : ℕ, b.getD i 0 + c.getD i 0 ≤ a.getD i 0) ∧
    slack + (List.range a.length).foldl (fun acc i => acc + (a.getD i 0 - (b.getD i 0 + c.getD i 0))) 0 ≤ 1
  | [], [], [], slack, h => by simp [listNearRec] at h; exact ⟨rfl, rfl, fun _ => by simp, by simpa using h⟩
  | x :: xs, y :: ys, z :: zs, slack, h => by
    simp only [listNearRec] at h
    split_ifs at h with hle
    · obtain ⟨hl1, hl2, hcoord, hsum⟩ := listNearRec_sound xs ys zs (slack + (x - (y + z))) h
      refine ⟨by simp [hl1], by simp [hl2], ?_, ?_⟩
      · intro i
        cases i with
        | zero => simpa using hle
        | succ i => simpa using hcoord i
      · have hfold : ∀ (m : ℕ) (init : ℕ) (f : ℕ → ℕ),
            (List.range (m + 1)).foldl (fun acc i => acc + f i) init =
              (List.range m).foldl (fun acc i => acc + f (i + 1)) (init + f 0) := by
          intro m init f
          rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
        have hfold_shift : ∀ (l : List ℕ) (init1 init2 : ℕ) (f : ℕ → ℕ),
            l.foldl (fun acc i => acc + f i) (init1 + init2) =
              init1 + l.foldl (fun acc i => acc + f i) init2 := by
          intro l
          induction l with
          | nil => intro _ _ _; rfl
          | cons d ds ih =>
            intro init1 init2 f
            simp only [List.foldl_cons, add_assoc]
            exact ih init1 (init2 + f d) f
        simp only [List.length_cons]
        rw [hfold xs.length 0]
        simp only [zero_add, List.getD_cons_zero, List.getD_cons_succ]
        rw [← hfold_shift (List.range xs.length) slack (x - (y + z))]
        have hbase := hfold_shift (List.range xs.length) (slack + (x - (y + z))) 0
          (fun i => xs.getD i 0 - (ys.getD i 0 + zs.getD i 0))
        rw [add_zero] at hbase
        rw [hbase]
        exact hsum
  | [], _ :: _, _, _, h => by simp [listNearRec] at h
  | [], [], _ :: _, _, h => by simp [listNearRec] at h
  | _ :: _, [], _, _, h => by simp [listNearRec] at h
  | _ :: _, _ :: _, [], _, h => by simp [listNearRec] at h

private theorem foldl_add_eq_sum {n : ℕ} (f : ℕ → ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i : Fin n, f i.1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Fin.sum_univ_castSucc]
    rfl

private theorem allSimplexCheckAux_sound (f : List ℕ → Bool) :
    ∀ {n d : ℕ} {acc : List ℕ}, allSimplexCheckAux f n d acc = true →
      ∀ a : Fin n → ℕ, ∑ i, a i ≤ d → f (acc.reverse ++ List.ofFn a) = true
  | 0, d, acc, h, a, _ => by simpa [allSimplexCheckAux] using h
  | n + 1, d, acc, h, a, hdeg => by
    rw [Fin.sum_univ_succ] at hdeg
    have hk := List.all_eq_true.mp h (a 0) (List.mem_range.mpr (by omega))
    have ih := allSimplexCheckAux_sound f hk (fun i => a i.succ) (by omega)
    simpa [List.ofFn_succ, List.append_assoc] using ih

/-- **Soundness of the kernel Table 6.2 checker.**  Over any commutative ring `K`, if
`table62Check n d V W = true`, then `N*(n, d) ≤ |V| + |W| - 1`. -/
theorem table62Check_sound (K : Type*) [CommRing K] {n d : ℕ} {V W : List (List ℕ)}
    (h : table62Check n d V W = true) :
    minUniformDetSize K n d ≤ V.length + W.length - 1 := by
  rw [table62Check, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hV, hW⟩, hcov_b⟩ := h
  have hrep := prop52_of_connectedToZero (K := K) (d := d) (isConnList_sound hV)
    (isConnList_sound hW) fun a ha => by
      have h1 : (V.any fun b => W.any fun c => listNearRec (List.ofFn a) b c 0) = true := by
        simpa using allSimplexCheckAux_sound _ hcov_b a (mem_simplex.mp ha)
      obtain ⟨b, hbV, h2⟩ := List.any_eq_true.mp h1
      obtain ⟨c, hcW, hnear⟩ := List.any_eq_true.mp h2
      obtain ⟨hl1, hl2, hle, hsum⟩ := listNearRec_sound (List.ofFn a) b c 0 hnear
      rw [List.length_ofFn, zero_add, foldl_add_eq_sum] at hsum
      let diff : Fin n → ℕ := fun i => a i - (listToExp n b i + listToExp n c i)
      have hdiff_sum : ∑ i : Fin n, diff i ≤ 1 := by
        convert hsum using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [diff, listToExp]
      have hle_exp : ∀ i : Fin n, listToExp n b i + listToExp n c i ≤ a i := fun i => by
        have hi := hle i.1
        simpa [listToExp] using hi
      refine ⟨listToExp n b, List.mem_toFinset.mpr (List.mem_map.mpr ⟨b, hbV, rfl⟩),
        listToExp n c, List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hcW, rfl⟩), ?_⟩
      by_cases hd0 : ∑ i : Fin n, diff i = 0
      · refine Or.inl (funext fun i => ?_)
        have hdi : diff i = 0 := by
          have := Finset.single_le_sum (f := diff) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        have := hle_exp i
        dsimp [diff] at hdi; simp only [Pi.add_apply]; omega
      · have hex : ∃ i0 : Fin n, diff i0 = 1 := by
          by_contra hno; push Not at hno
          have hall0 : ∀ i : Fin n, diff i = 0 := fun i => by
            have := Finset.single_le_sum (f := diff) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            specialize hno i; omega
          exact hd0 (Finset.sum_eq_zero fun i _ => hall0 i)
        obtain ⟨i0, hi0⟩ := hex
        refine Or.inr ⟨i0, funext fun i => ?_⟩
        by_cases hi : i = i0
        · rw [hi]
          have := hle_exp i0
          dsimp [diff] at hi0; simp only [Pi.add_apply, Pi.single_eq_same]; omega
        · have hpair : diff i0 + diff i ≤ ∑ t : Fin n, diff t := by
            calc diff i0 + diff i = ∑ t ∈ ({i0, i} : Finset (Fin n)), diff t :=
                  (Finset.sum_pair (Ne.symm hi)).symm
              _ ≤ ∑ t : Fin n, diff t := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          have hdi : diff i = 0 := by omega
          have := hle_exp i
          dsimp [diff] at hdi; simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]; omega
  have hcardV : (V.map (listToExp n)).toFinset.card ≤ V.length :=
    (List.toFinset_card_le _).trans (by simp)
  have hcardW : (W.map (listToExp n)).toFinset.card ≤ W.length :=
    (List.toFinset_card_le _).trans (by simp)
  exact (minUniformDetSize_le hrep).trans (by omega)

/-- The univariate base list `V₀(n, e) = {0} ∪ {k · e_i | 0 ≤ i < n, 1 ≤ k ≤ e}` of Eq. (6.1). -/
def table62Base (n e : ℕ) : List (List ℕ) :=
  List.replicate n 0 ::
    (List.range n).flatMap fun i =>
      (List.range e).map fun k => (List.replicate n 0).set i (k + 1)

/-- Table 6.2 `(3, 5)`: `N*(3, 5) ≤ 14` (`V₁ = ∅`, `W₁ = {xy}`). -/
theorem table62_3_5 (K : Type*) [CommRing K] : minUniformDetSize K 3 5 ≤ 14 :=
  table62Check_sound K (V := table62Base 3 2) (W := table62Base 3 2 ++ [[1, 1, 0]]) (by decide)

/-- Table 6.2 `(3, 6)`: `N*(3, 6) ≤ 18` (`V₁ = ∅`, `W₁ = {xy, x²y}`). -/
theorem table62_3_6 (K : Type*) [CommRing K] : minUniformDetSize K 3 6 ≤ 18 :=
  table62Check_sound K (V := table62Base 3 3)
    (W := table62Base 3 2 ++ [[1, 1, 0], [2, 1, 0]]) (by decide)

/-- Table 6.2 `(3, 7)`: `N*(3, 7) ≤ 22` (`V₁ = ∅`, `W₁ = {x²y, y²z, z²x}`). -/
theorem table62_3_7 (K : Type*) [CommRing K] : minUniformDetSize K 3 7 ≤ 22 :=
  table62Check_sound K (V := table62Base 3 3)
    (W := table62Base 3 3 ++ [[2, 1, 0], [0, 2, 1], [1, 0, 2]]) (by decide)

/-- **Table 6.2 `(3, 8)` (repaired `[BDDHP17-E3]`):** replacing the out-of-range ghost monomial
`z² w²` in `W₁` by `y² z²` yields `N*(3, 8) ≤ 27` over any commutative ring `K`. -/
theorem table62_3_8_repaired (K : Type*) [CommRing K] : minUniformDetSize K 3 8 ≤ 27 :=
  table62Check_sound K (V := table62Base 3 4)
    (W := table62Base 3 3 ++ [[2, 1, 0], [0, 2, 1], [1, 0, 2], [2, 2, 0], [0, 2, 2]]) (by decide)

/-- **Erratum `[BDDHP17-E3]` witness:** omitting the out-of-range `z² w²` from Table 6.2 `(3, 8)`
without adding `y² z²` fails to cover the degree-`8` monomial `x³ y³ z²` (`[3, 3, 2]`). -/
theorem table62_3_8_erratum_missing :
    let V := table62Base 3 4
    let Wdrop := table62Base 3 3 ++ [[2, 1, 0], [0, 2, 1], [1, 0, 2], [2, 2, 0]]
    table62Check 3 8 V Wdrop = false ∧
    (V.any fun b => Wdrop.any fun c => listNearRec [3, 3, 2] b c 0) = false := by
  decide

/-- Table 6.2 `(3, 9)`: `N*(3, 9) ≤ 34`. -/
theorem table62_3_9 (K : Type*) [CommRing K] : minUniformDetSize K 3 9 ≤ 34 :=
  table62Check_sound K
    (V := table62Base 3 4 ++ [[3, 1, 0], [0, 3, 1], [1, 0, 3]])
    (W := table62Base 3 4 ++ [[2, 1, 0], [2, 0, 1], [0, 2, 1], [2, 2, 0], [2, 0, 2], [0, 2, 2]])
    (by decide)

/-- Table 6.2 `(4, 5)`: `N*(4, 5) ≤ 19` (`V₁ = ∅`, `W₁ = {xy, zw}`). -/
theorem table62_4_5 (K : Type*) [CommRing K] : minUniformDetSize K 4 5 ≤ 19 :=
  table62Check_sound K (V := table62Base 4 2)
    (W := table62Base 4 2 ++ [[1, 1, 0, 0], [0, 0, 1, 1]]) (by decide)

/-- **Table 6.2 `(4, 6)` (repaired duplicate `x²y`):** dropping the redundant `x²y` from `W₁`
achieves Table 6.1's `N*(4, 6) ≤ 26` over any commutative ring `K`. -/
theorem table62_4_6_repaired (K : Type*) [CommRing K] : minUniformDetSize K 4 6 ≤ 26 :=
  table62Check_sound K
    (V := table62Base 4 3 ++ [[2, 1, 0, 0], [0, 2, 1, 0], [0, 0, 2, 1]])
    (W := table62Base 4 2 ++ [[1, 1, 0, 0], [0, 0, 1, 1]]) (by decide)

/-- **Table 6.2 `(4, 7)` (repaired `y²x → y²z`):** replacing `y²x` in `V₁` by `y²z` achieves
Table 6.1's `N*(4, 7) ≤ 34`, whereas the printed `y²x` omits `y² z⁵` (`[0, 2, 5, 0]`). -/
theorem table62_4_7_repaired (K : Type*) [CommRing K] : minUniformDetSize K 4 7 ≤ 34 :=
  table62Check_sound K
    (V := table62Base 4 3 ++ [[2, 1, 0, 0], [0, 2, 1, 0], [0, 0, 2, 1], [1, 0, 0, 2], [1, 1, 0, 0]])
    (W := table62Base 4 3 ++ [[2, 0, 1, 0], [1, 0, 2, 0], [0, 2, 0, 1], [0, 1, 0, 2]]) (by decide)

/-- Printed Table 6.2 `(4, 7)` with `y²x` fails to cover `y² z⁵` (`[0, 2, 5, 0]`). -/
theorem table62_4_7_printed_misses_y2z5 :
    let Vprint := table62Base 4 3 ++
      [[2, 1, 0, 0], [1, 2, 0, 0], [0, 0, 2, 1], [1, 0, 0, 2], [1, 1, 0, 0]]
    let W := table62Base 4 3 ++ [[2, 0, 1, 0], [1, 0, 2, 0], [0, 2, 0, 1], [0, 1, 0, 2]]
    (Vprint.any fun b => W.any fun c => listNearRec [0, 2, 5, 0] b c 0) = false := by
  decide

/-! ## Section 3: Matrix polynomials (Theorem 7.1, Example 7.2, `4 × 4` counterexample, Def. 7.3) -/

/-- The `k × k` matrix polynomial `P_{n,d}(x) = ∑_{|α| ≤ d} x^α · C_α` of Section 7. -/
noncomputable def matrixPoly {K : Type*} [CommRing K] {n d k : ℕ}
    (Cmat : (Fin n → ℕ) → Matrix (Fin k) (Fin k) K) :
    Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) K) :=
  ∑ a ∈ simplex n d, xpow K a • (Cmat a).map C

/-- The Kronecker-lifted matrix `M̃ = M₀ ⊗ I_k + ∑_{|α| ≤ d} M_α ⊗ C_α` of Theorem 7.1. -/
noncomputable def liftedMatrix {K : Type*} [CommRing K] {n d N k : ℕ}
    (rep : UniformDetRep K n d (Fin N))
    (Cmat : (Fin n → ℕ) → Matrix (Fin k) (Fin k) K) :
    Matrix (Fin N × Fin k) (Fin N × Fin k) (MvPolynomial (Fin n) K) :=
  rep.M0 ⊗ₖ (1 : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) K)) +
    ∑ a ∈ simplex n d, rep.Mc a ⊗ₖ (Cmat a).map C

/-- **Theorem 7.1 (Matrix-Polynomial Lifting).**  Let `rep` be a uniform determinantal
representation of size `N` over a commutative ring `K`, and suppose `Q, Z ∈ M_N(K[x])` have
`det Q = det Z = 1` and reduce `Q M Z` in `K[x][c]` to a lower-triangular matrix whose `i0`-th
diagonal entry is `p_{n,d}` and all other diagonal entries are `1`.  Then for every `k : ℕ` and
every family `Cmat` of `k × k` coefficient matrices, `det (liftedMatrix rep Cmat) = det (matrixPoly Cmat)`. -/
theorem theorem_7_1 {K : Type*} [CommRing K] {n d N k : ℕ}
    (rep : UniformDetRep K n d (Fin N))
    (Q Z : Matrix (Fin N) (Fin N) (MvPolynomial (Fin n) K))
    (hQ : Q.det = 1) (hZ : Z.det = 1) (i0 : Fin N)
    (hlt : ∀ i j : Fin N, i < j →
      (Q.map (C : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) *
        genericMatrix d rep.A0 rep.A rep.C0 rep.C1 *
        Z.map (C : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)))
        i j = 0)
    (hdiag : ∀ i : Fin N, i ≠ i0 →
      (Q.map (C : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) *
        genericMatrix d rep.A0 rep.A rep.C0 rep.C1 *
        Z.map (C : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)))
        i i = 1)
    (hmid :
      (Q.map (C : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) *
        genericMatrix d rep.A0 rep.A rep.C0 rep.C1 *
        Z.map (C : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)))
        i0 i0 = genericPoly K n d)
    (Cmat : (Fin n → ℕ) → Matrix (Fin k) (Fin k) K) :
    (liftedMatrix rep Cmat).det = (matrixPoly (d := d) Cmat).det := by
  let ev0 : MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K) →+* MvPolynomial (Fin n) K :=
    MvPolynomial.eval₂Hom (RingHom.id _) (fun _ => 0)
  have hev0_mat :
      (Q.map (C : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) *
        genericMatrix d rep.A0 rep.A rep.C0 rep.C1 *
        Z.map (C : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K))).map
          ev0 = Q * rep.M0 * Z := by
    change RingHom.mapMatrix ev0 (Q.map C * genericMatrix d rep.A0 rep.A rep.C0 rep.C1 *
      Z.map C) = Q * rep.M0 * Z
    rw [map_mul, map_mul]
    have hQ0 : RingHom.mapMatrix ev0 (Q.map C) = Q :=
      Matrix.ext fun r s => by simp [ev0]
    have hZ0 : RingHom.mapMatrix ev0 (Z.map C) = Z :=
      Matrix.ext fun r s => by simp [ev0]
    have hM0 : RingHom.mapMatrix ev0 (genericMatrix d rep.A0 rep.A rep.C0 rep.C1) = rep.M0 :=
      Matrix.ext fun r s => by simp [ev0, genericMatrix, UniformDetRep.M0]
    rw [hQ0, hZ0, hM0]
  have hM0_lt : ∀ i j : Fin N, i < j → (Q * rep.M0 * Z) i j = 0 := fun i j hij => by
    have h1 := congrFun (congrFun hev0_mat i) j
    simp only [Matrix.map_apply, hlt i j hij, map_zero] at h1
    exact h1.symm
  have hM0_diag : ∀ i : Fin N, (Q * rep.M0 * Z) i i = if i = i0 then 0 else 1 := fun i => by
    by_cases hi : i = i0
    · rw [hi]
      simp only [ite_true]
      have h1 := congrFun (congrFun hev0_mat i0) i0
      simp only [Matrix.map_apply, hmid] at h1
      have h0 : ev0 (genericPoly K n d) = 0 := by simp [ev0, genericPoly]
      rw [h0] at h1
      exact h1.symm
    · simp only [hi, ite_false]
      have h1 := congrFun (congrFun hev0_mat i) i
      simp only [Matrix.map_apply, hdiag i hi, map_one] at h1
      exact h1.symm
  have hMa : ∀ a ∈ simplex n d,
      (∀ i j : Fin N, i < j → (Q * rep.Mc a * Z) i j = 0) ∧
      (∀ i : Fin N, (Q * rep.Mc a * Z) i i = if i = i0 then xpow K a else 0) := by
    intro a ha
    let eva : MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K) →+* MvPolynomial (Fin n) K :=
      MvPolynomial.eval₂Hom (RingHom.id _) (fun b => if b = a then 1 else 0)
    have heva_mat :
        (Q.map (C : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) *
          genericMatrix d rep.A0 rep.A rep.C0 rep.C1 *
          Z.map (C : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K))).map
            eva = Q * rep.M0 * Z + Q * rep.Mc a * Z := by
      change RingHom.mapMatrix eva (Q.map C * genericMatrix d rep.A0 rep.A rep.C0 rep.C1 *
        Z.map C) = Q * rep.M0 * Z + Q * rep.Mc a * Z
      rw [map_mul, map_mul]
      have hQa : RingHom.mapMatrix eva (Q.map C) = Q :=
        Matrix.ext fun r s => by simp [eva]
      have hZa : RingHom.mapMatrix eva (Z.map C) = Z :=
        Matrix.ext fun r s => by simp [eva]
      have hMa' : RingHom.mapMatrix eva (genericMatrix d rep.A0 rep.A rep.C0 rep.C1) =
          rep.M0 + rep.Mc a := by
        refine Matrix.ext fun r s => ?_
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, genericMatrix,
          Matrix.of_apply, UniformDetRep.M0, UniformDetRep.Mc, eva, map_add, map_sum, map_mul,
          eval₂Hom_C, eval₂Hom_X', RingHom.id_apply]
        congr 1
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba]
        · intro hna; exact absurd ha hna
      rw [hQa, hZa, hMa', Matrix.mul_add, Matrix.add_mul]
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have h1 := congrFun (congrFun heva_mat i) j
      simp only [Matrix.map_apply, Matrix.add_apply, hlt i j hij, hM0_lt i j hij, zero_add,
        map_zero] at h1
      exact h1.symm
    · by_cases hi : i = i0
      · rw [hi]
        simp only [ite_true]
        have h1 := congrFun (congrFun heva_mat i0) i0
        simp only [Matrix.map_apply, Matrix.add_apply, hmid, hM0_diag i0, ite_true, zero_add] at h1
        have hgen : eva (genericPoly K n d) = xpow K a := by
          simp only [eva, genericPoly, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X', RingHom.id_apply]
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba; simp [hba]
          · intro hna; exact absurd ha hna
        rw [hgen] at h1
        exact h1.symm
      · simp only [hi, ite_false]
        have h1 := congrFun (congrFun heva_mat i) i
        simp only [Matrix.map_apply, Matrix.add_apply, hdiag i hi, hM0_diag i, hi, ite_false,
          map_one] at h1
        exact add_left_cancel (a := (1 : MvPolynomial (Fin n) K)) (h1.symm.trans (add_zero 1).symm)
  -- Conjugate `liftedMatrix rep Cmat` by `Q ⊗ I_k` and `Z ⊗ I_k`.
  let I_k : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) K) := 1
  let T : Matrix (Fin N × Fin k) (Fin N × Fin k) (MvPolynomial (Fin n) K) :=
    (Q ⊗ₖ I_k) * liftedMatrix rep Cmat * (Z ⊗ₖ I_k)
  have hT_eq : T = (Q * rep.M0 * Z) ⊗ₖ I_k +
      ∑ a ∈ simplex n d, (Q * rep.Mc a * Z) ⊗ₖ (Cmat a).map C := by
    simp only [T, liftedMatrix, Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  -- `T` is block lower-triangular with respect to `b := OrderDual.toDual ∘ Prod.fst`.
  let b : Fin N × Fin k → (Fin N)ᵒᵈ := fun p => OrderDual.toDual p.1
  have hT_tri : T.BlockTriangular b := by
    intro p q hpq
    have hlt' : p.1 < q.1 := hpq
    rw [hT_eq]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      hM0_lt p.1 q.1 hlt', zero_mul, zero_add]
    exact Finset.sum_eq_zero fun a ha => by rw [(hMa a ha).1 p.1 q.1 hlt', zero_mul]
  have hdetT : T.det = (matrixPoly (d := d) Cmat).det := by
    rw [hT_tri.det_fintype]
    rw [Finset.prod_eq_single (OrderDual.toDual i0)]
    · let e : Fin k ≃ {p : Fin N × Fin k // b p = OrderDual.toDual i0} :=
        { toFun := fun r => ⟨(i0, r), rfl⟩
          invFun := fun p => p.1.2
          left_inv := fun _ => rfl
          right_inv := fun p => Subtype.ext (Prod.ext (OrderDual.ofDual_inj.mp p.2).symm rfl) }
      rw [← Matrix.det_submatrix_equiv_self e]
      congr 1
      refine Matrix.ext fun r s => ?_
      simp only [Matrix.submatrix_apply, Matrix.toSquareBlock, Matrix.toSquareBlockProp,
        Matrix.toBlock_apply, e, Equiv.coe_fn_mk, hT_eq, Matrix.add_apply, Matrix.sum_apply,
        Matrix.kroneckerMap_apply, hM0_diag i0, ite_true, zero_mul, zero_add,
        matrixPoly, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a ha => by simp [(hMa a ha).2 i0]
    · intro d_i _ hd_ne
      let i := OrderDual.ofDual d_i
      have hi : i ≠ i0 := fun h => hd_ne (h ▸ rfl)
      let e : Fin k ≃ {p : Fin N × Fin k // b p = d_i} :=
        { toFun := fun r => ⟨(i, r), rfl⟩
          invFun := fun p => p.1.2
          left_inv := fun _ => rfl
          right_inv := fun p => Subtype.ext (Prod.ext (OrderDual.ofDual_inj.mp p.2).symm rfl) }
      rw [← Matrix.det_submatrix_equiv_self e]
      have hblk1 : (T.toSquareBlock b d_i).submatrix e e = I_k := by
        refine Matrix.ext fun r s => ?_
        simp only [Matrix.submatrix_apply, Matrix.toSquareBlock, Matrix.toSquareBlockProp,
          Matrix.toBlock_apply, e, Equiv.coe_fn_mk, hT_eq, Matrix.add_apply, Matrix.sum_apply,
          Matrix.kroneckerMap_apply, hM0_diag i, hi, ite_false, one_mul]
        have hz : ∑ a ∈ simplex n d, (Q * rep.Mc a * Z) i i * (Cmat a).map C r s = 0 :=
          Finset.sum_eq_zero fun a ha => by
            have h0 : (Q * rep.Mc a * Z) i i = 0 := by simp [(hMa a ha).2 i, hi]
            rw [h0, zero_mul]
        rw [hz, add_zero]
      rw [hblk1, Matrix.det_one]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdetQ : (Q ⊗ₖ I_k).det = 1 := by
    rw [Matrix.det_kronecker, hQ, Matrix.det_one, one_pow, one_pow, mul_one]
  have hdetZ : (Z ⊗ₖ I_k).det = 1 := by
    rw [Matrix.det_kronecker, hZ, Matrix.det_one, one_pow, one_pow, mul_one]
  have hT_det' : T.det = (liftedMatrix rep Cmat).det := by
    simp only [T, Matrix.det_mul, hdetQ, hdetZ, one_mul, mul_one]
  exact hT_det'.symm.trans hdetT

/-- **Example 7.2 (size `2d + 1` bivariate matrix polynomials).**  For every `d, k : ℕ` and
every `k × k` bivariate matrix polynomial `P_{2,d}`, the Kronecker lift of `example_5_1_chainRep`
satisfies `det M̃ = det P_{2,d}`. -/
theorem example_7_2_size_2d_add_1 {K : Type*} [CommRing K] (d k : ℕ)
    (Cmat : (Fin 2 → ℕ) → Matrix (Fin k) (Fin k) K) :
    (liftedMatrix (example_5_1_chainRep K d) Cmat).det = (matrixPoly (d := d) Cmat).det := by
  have hcov : ∀ a ∈ simplex 2 d,
      ∑ r : Fin (d + 1), ∑ c : Fin (d + 1),
        (C (if a 0 = c.1 ∧ a 1 = r.1 then (1 : K) else 0) + ∑ t : Fin 2, C (0 : K) * X t) *
          (bivPowChain K 1 d).f r * (bivPowChain K 0 d).f c = xpow K a := by
    intro a ha
    have hdeg : a 0 + a 1 ≤ d := by simpa [Fin.sum_univ_two] using mem_simplex.mp ha
    rw [Finset.sum_eq_single ⟨a 1, by omega⟩]
    · rw [Finset.sum_eq_single ⟨a 0, by omega⟩]
      · simp only [true_and, ite_true, map_one, map_zero, zero_mul, Finset.sum_const_zero,
          add_zero, one_mul, bivPowChain]
        rw [xpow, Fin.prod_univ_two, mul_comm]
      · intro c _ hc; simp [show a 0 ≠ c.1 from fun h => hc (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr
      exact Finset.sum_eq_zero fun c _ => by simp [show a 1 ≠ r.1 from fun h => hr (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htri := ConnectedChain.toTwoFactorRep_triangular (d := d) (bivPowChain K 0 d)
    (bivPowChain K 1 d) (fun a r c => if a 0 = c.1 ∧ a 1 = r.1 then 1 else 0) (fun _ _ _ _ => 0) hcov
  exact theorem_7_1 (example_5_1_chainRep K d)
    (ConnectedChain.twoFactorQ (m1 := d) (bivPowChain K 1 d))
    (ConnectedChain.twoFactorZ (m2 := d) (bivPowChain K 0 d))
    (ConnectedChain.det_twoFactorQ _) (ConnectedChain.det_twoFactorZ _)
    ⟨d, by omega⟩ htri.1 (fun i hi => htri.2.1 i fun h => hi (Fin.ext h)) htri.2.2 Cmat

/-- **Example 7.2 (repaired size `2d - 1` bivariate matrix polynomials, `[BDDHP17-E1]`).**  For
every `d ≥ 1`, every `k : ℕ`, and every `k × k` bivariate matrix polynomial `P_{2,d}`, the
Kronecker lift of `example_5_3_chainRep` satisfies `det M̃ = det P_{2,d}`. -/
theorem example_7_2_size_2d_sub_1 {K : Type*} [CommRing K] {d : ℕ} (hd : 1 ≤ d) (k : ℕ)
    (Cmat : (Fin 2 → ℕ) → Matrix (Fin k) (Fin k) K) :
    (liftedMatrix (example_5_3_chainRep K hd) Cmat).det = (matrixPoly (d := d) Cmat).det := by
  have hcov : ∀ a ∈ simplex 2 d,
      ∑ r : Fin (d - 1 + 1), ∑ c : Fin (d - 1 + 1),
        (C (if a 0 = c.1 ∧ a 1 = r.1 then (1 : K) else 0) +
          ∑ t : Fin 2, C (if a 0 = d ∧ a 1 = 0 ∧ r.1 = 0 ∧ c.1 = d - 1 ∧ t = 0 then (1 : K)
            else if a 0 = 0 ∧ a 1 = d ∧ r.1 = d - 1 ∧ c.1 = 0 ∧ t = 1 then 1 else 0) * X t) *
          (bivPowChain K 1 (d - 1)).f r * (bivPowChain K 0 (d - 1)).f c = xpow K a := by
    intro a ha
    have hdeg : a 0 + a 1 ≤ d := by simpa [Fin.sum_univ_two] using mem_simplex.mp ha
    by_cases ha0 : a 0 = d
    · have ha1 : a 1 = 0 := by omega
      rw [Finset.sum_eq_single (0 : Fin (d - 1 + 1))]
      · rw [Finset.sum_eq_single ⟨d - 1, by omega⟩]
        · have hne0 : d ≠ d - 1 := by omega
          have hd0 : d ≠ 0 := by omega
          simp [ha0, ha1, hne0, hd0, bivPowChain]
          rw [xpow, Fin.prod_univ_two, ha0, ha1, pow_zero, mul_one, ← pow_succ']
          congr 1; omega
        · intro c _ hc
          simp [show a 0 ≠ c.1 by have := c.isLt; omega,
            show c.1 ≠ d - 1 from fun h => hc (Fin.ext h), show a 1 ≠ d by omega]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r _ hr
        exact Finset.sum_eq_zero fun c _ => by
          simp [show r.1 ≠ 0 from fun h => hr (Fin.ext h),
            show a 0 ≠ c.1 by have := c.isLt; omega, show a 1 ≠ d by omega]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases ha1 : a 1 = d
      · have ha0' : a 0 = 0 := by omega
        rw [Finset.sum_eq_single ⟨d - 1, by omega⟩]
        · rw [Finset.sum_eq_single (0 : Fin (d - 1 + 1))]
          · have hne1 : d ≠ d - 1 := by omega
            have hd0 : d ≠ 0 := by omega
            simp [ha0', ha1, hne1, hd0, bivPowChain]
            rw [xpow, Fin.prod_univ_two, ha0', ha1, pow_zero, one_mul, ← pow_succ']
            congr 1; omega
          · intro c _ hc
            simp [show a 1 ≠ d - 1 by omega, ha0, show c.1 ≠ 0 from fun h => hc (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r _ hr
          exact Finset.sum_eq_zero fun c _ => by
            simp [show a 1 ≠ r.1 by have := r.isLt; omega, ha0,
              show r.1 ≠ d - 1 from fun h => hr (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single ⟨a 1, by omega⟩]
        · rw [Finset.sum_eq_single ⟨a 0, by omega⟩]
          · simp only [ha0, ha1, false_and, and_false, ite_false, true_and, ite_true, map_one,
              map_zero, zero_mul, Finset.sum_const_zero, add_zero, one_mul, bivPowChain]
            rw [xpow, Fin.prod_univ_two, mul_comm]
          · intro c _ hc; simp [show a 0 ≠ c.1 from fun h => hc (Fin.ext h.symm), ha0, ha1]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r _ hr
          exact Finset.sum_eq_zero fun c _ => by
            simp [show a 1 ≠ r.1 from fun h => hr (Fin.ext h.symm), ha0, ha1]
        · intro h; exact absurd (Finset.mem_univ _) h
  have htri := ConnectedChain.toTwoFactorRep_triangular (d := d) (bivPowChain K 0 (d - 1))
    (bivPowChain K 1 (d - 1))
    (fun a r c => if a 0 = c.1 ∧ a 1 = r.1 then 1 else 0)
    (fun a r c t =>
      if a 0 = d ∧ a 1 = 0 ∧ r.1 = 0 ∧ c.1 = d - 1 ∧ t = 0 then 1
      else if a 0 = 0 ∧ a 1 = d ∧ r.1 = d - 1 ∧ c.1 = 0 ∧ t = 1 then 1
      else 0) hcov
  exact theorem_7_1 (example_5_3_chainRep K hd)
    (ConnectedChain.twoFactorQ (m1 := d - 1) (bivPowChain K 1 (d - 1)))
    (ConnectedChain.twoFactorZ (m2 := d - 1) (bivPowChain K 0 (d - 1)))
    (ConnectedChain.det_twoFactorQ _) (ConnectedChain.det_twoFactorZ _)
    ⟨d - 1, by omega⟩ htri.1 (fun i hi => htri.2.1 i fun h => hi (Fin.ext h)) htri.2.2 Cmat

/-- The `4 × 4` Section 7 counterexample block `N(c_α, c_β)` with commutative determinant `1`. -/
def counterexN {R : Type*} [CommRing R] (cα cβ : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, cα, cβ, 1;
     -cα, 0, 1, 0;
     -cβ, -1, 0, 0;
     -1, 0, 0, 1]

/-- Over any commutative ring `R`, `det (counterexN cα cβ) = 1`. -/
theorem counterexN_det {R : Type*} [CommRing R] (cα cβ : R) :
    (counterexN cα cβ).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [counterexN, Matrix.det_fin_three, Fin.succAbove]
  ring

/-- The `8 × 8` block lift of `counterexN` replacing `c_α ↦ C_α`, `c_β ↦ C_β`, `1 ↦ I₂`. -/
def counterexLifted {R : Type*} [CommRing R] (Cα Cβ : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) R :=
  (!![(0 : R), 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 1] : Matrix (Fin 4) (Fin 4) R) ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) R) +
    (!![(0 : R), 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) R) ⊗ₖ Cα +
    (!![(0 : R), 0, 1, 0; 0, 0, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) R) ⊗ₖ Cβ

/-- **Section 7 Non-Commuting `4 × 4` Block Counterexample.**  Substituting the non-commuting
`2 × 2` matrix units `C_α = E₁₂`, `C_β = E₂₁` into `counterexLifted` yields a singular `8 × 8`
matrix (`det = 0 ≠ 1` over every nontrivial commutative ring `R`), annihilating the explicit
nonzero vector `v = (1, 0, 0, -1, 0, 0, 1, 0)ᵀ`. -/
theorem counterexLifted_det_eq_zero (R : Type*) [CommRing R] :
    (counterexLifted (!![(0 : R), 1; 0, 0]) (!![(0 : R), 0; 1, 0])).det = 0 := by
  let M := counterexLifted (!![(0 : R), 1; 0, 0]) (!![(0 : R), 0; 1, 0])
  let v : Fin 4 × Fin 2 → R := fun p =>
    if p = (0, 0) then 1 else if p = (1, 1) then -1 else if p = (3, 0) then 1 else 0
  have hMv : M.mulVec v = 0 := by
    funext ⟨r, s⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
      Fin.sum_univ_two, Pi.zero_apply]
    fin_cases r <;> fin_cases s <;>
      simp [M, counterexLifted, v, Matrix.kroneckerMap_apply]
  have hdetv : M.det • v = 0 := by
    have h1 := congrArg M.adjugate.mulVec hMv
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h1
    exact h1
  have h00 := congrFun hdetv (0, 0)
  simpa [v] using h00

/-- Over every nontrivial commutative ring `R`, the lifted `4 × 4` block has determinant `0 ≠ 1`. -/
theorem counterexLifted_det_ne_one (R : Type*) [CommRing R] [Nontrivial R] :
    (counterexLifted (!![(0 : R), 1; 0, 0]) (!![(0 : R), 0; 1, 0])).det ≠ 1 := by
  rw [counterexLifted_det_eq_zero]
  exact zero_ne_one

/-- **Definition 7.3 (repaired `[BDDHP17-E6]`).**  A uniform determinantal representation `rep` of
size `N` is *minimal* if there do not exist a proper split `k < N` and constant matrices
`Q, Z ∈ SL_N(K)` (correcting the printed `P` to `Q` in `Q M Z`) such that `Q M Z` is block
upper-triangular with lower-right `(N - k) × (N - k)` block `M₂` of determinant `1`. -/
def IsMinimalUniformDetRep {K : Type*} [CommRing K] {n d N : ℕ}
    (rep : UniformDetRep K n d (Fin N)) : Prop :=
  ¬∃ (k : ℕ) (_ : k < N) (Q Z : Matrix (Fin N) (Fin N) K),
    Q.det = 1 ∧ Z.det = 1 ∧
    let M' := Q.map (C.comp C) * genericMatrix d rep.A0 rep.A rep.C0 rep.C1 * Z.map (C.comp C)
    (∀ i j : Fin N, k ≤ i.1 → j.1 < k → M' i j = 0) ∧
    (M'.submatrix (fun r : Fin (N - k) => (⟨k + r.1, by omega⟩ : Fin N))
      (fun c : Fin (N - k) => (⟨k + c.1, by omega⟩ : Fin N))).det = 1

end PNP.BDDHP17SmallCasesAndMatrixPoly
