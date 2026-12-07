/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BT88PrimeEvaluationCore
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Ben-Or–Tiwari (STOC 1988) Hankel Matrix Rank Factorization & Prony Locator Core

This module formalizes the linear-algebraic and polynomial-root core of Ben-Or and Tiwari's
deterministic sparse multivariate polynomial interpolation algorithm (*STOC 1988*, pp. 301–309,
`doi:10.1145/62212.62241`):

1. **Power-Sum Sequences & Rectangular Vandermonde Factorization (`Section 1`):**
   - Defines generalized power sums `powerSumSeq c v k := ∑ j : Fin t, c j * (v j) ^ k`,
     `r × r` Hankel matrices `hankelMat a r` with `(i, j)`-entry `a (i + j)`, and `t × r`
     rectangular Vandermonde matrices `rectVand v r` with `(j, i)`-entry `(v j) ^ i`.
   - Proves the exact **Vandermonde–Diagonal Hankel Factorization
     (`bt88_hankel_eq_vandermonde_mul_diag`)**:
     `hankelMat (powerSumSeq c v) r = (rectVand v r)ᵀ * Matrix.diagonal c * rectVand v r`,
     yielding the exact square determinant identity
     `det (hankelMat a t) = (∏ j, c j) * (det (Matrix.vandermonde v)) ^ 2`.

2. **Exact Sparsity Rank & Determinant Criterion (`Section 2`):**
   - Proves unconditionally over any integral domain `F` (when `∀ j, c j ≠ 0` and
     `Function.Injective v`):
     * `det (hankelMat a t) ≠ 0` (`bt88_hankel_det_ne_zero_of_eq`);
     * `∀ r > t, det (hankelMat a r) = 0` (`bt88_hankel_det_eq_zero_of_gt`);
     * `∀ r ≥ t, (hankelMat a r).rank = t` (`bt88_hankel_rank_eq_sparsity`);
     * `bt88_hankel_det_ne_zero_iff`: `t` is uniquely characterized as the largest `r ≤ T` with
       `det (hankelMat a r) ≠ 0` (and for positive coefficients in an ordered field,
       `det (hankelMat a r) ≠ 0 ↔ r ≤ t` holds for every `r`).
   - Constructs the computable sparsity-recovery routine `recoverSparsity a T` and proves
     `bt88_recoverSparsity_eq : t ≤ T → recoverSparsity (powerSumSeq c v) T = t`.

3. **Prony's Monomial-Locator Polynomial Theorem (`Section 3`):**
   - Defines the monic degree-`t` locator polynomial `locatorPoly v := ∏ j : Fin t, (X - C (v j))`
     with lower coefficient vector `locatorCoeffs v : Fin t → F`.
   - Proves that `locatorCoeffs v` satisfies the `t × t` Hankel linear system
     `hankelMat a t *ᵥ λ = -(a_t, …, a_{2t-1})^T` (`bt88_hankel_mulVec_locatorCoeffs`).
   - Constructs the explicit Hankel solver `solveLocatorCoeffs a t` and polynomial
     `recoveredLocatorPoly a t`, proving **Prony's Monomial-Locator Polynomial Theorem
     (`bt88_locator_poly_unique_and_roots`)**: `locatorCoeffs v` is the unique solution of the
     nonsingular Hankel system, `recoveredLocatorPoly a t = locatorPoly v`, and its roots in `F`
     (and in `ℕ` under characteristic zero) are precisely `{v_0, …, v_{t-1}}`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BT88HankelLocatorCore

open scoped BigOperators Polynomial Matrix
open PNP.BT88PrimeEvaluationCore

/-! ## Section 1: Power-Sum Sequences & Exact Vandermonde–Diagonal Hankel Factorization -/

section HankelFactorization

/-- Generalized power-sum sequence `a_k = ∑ j : Fin t, c j * (v j) ^ k`. -/
def powerSumSeq {F : Type*} [CommSemiring F] {t : ℕ}
    (c v : Fin t → F) (k : ℕ) : F :=
  ∑ j : Fin t, c j * (v j) ^ k

/-- The `r × r` Hankel matrix associated to a sequence `a : ℕ → F`, with `(i, j)`-entry
`a (i + j)`. -/
def hankelMat {F : Type*} (a : ℕ → F) (r : ℕ) : Matrix (Fin r) (Fin r) F :=
  Matrix.of fun i j => a (i.val + j.val)

/-- Entry formula for `hankelMat a r`. -/
@[simp] theorem hankelMat_apply {F : Type*} (a : ℕ → F) (r : ℕ) (i j : Fin r) :
    hankelMat a r i j = a (i.val + j.val) :=
  rfl

/-- Congruence lemma: `hankelMat a r` depends only on `a k` for `k < 2 * r`. -/
theorem hankelMat_congr {F : Type*} {a b : ℕ → F} {r : ℕ}
    (h : ∀ k < 2 * r, a k = b k) : hankelMat a r = hankelMat b r := by
  ext i j
  simp only [hankelMat_apply]
  exact h (i.val + j.val) (by omega)

/-- The `t × r` rectangular Vandermonde matrix with `(j, i)`-entry `(v j) ^ i`. -/
def rectVand {F : Type*} [Semiring F] {t : ℕ} (v : Fin t → F) (r : ℕ) :
    Matrix (Fin t) (Fin r) F :=
  Matrix.of fun j i => (v j) ^ i.val

/-- Entry formula for `rectVand v r`. -/
@[simp] theorem rectVand_apply {F : Type*} [Semiring F] {t : ℕ}
    (v : Fin t → F) (r : ℕ) (j : Fin t) (i : Fin r) :
    rectVand v r j i = (v j) ^ i.val :=
  rfl

/-- At `r = t`, the rectangular Vandermonde matrix `rectVand v t` coincides definitionally with
Mathlib's square `Matrix.vandermonde v`. -/
theorem rectVand_eq_vandermonde {F : Type*} [CommRing F] {t : ℕ} (v : Fin t → F) :
    rectVand v t = Matrix.vandermonde v := by
  ext j i
  simp [rectVand_apply, Matrix.vandermonde_apply]

/-- **Exact Vandermonde–Diagonal Hankel Factorization (`bt88_hankel_eq_vandermonde_mul_diag`):**
For every `r : ℕ`, the `r × r` Hankel matrix of the power-sum sequence `a_k = ∑_{j < t} c_j v_j^k`
factors identically as `(rectVand v r)ᵀ * Matrix.diagonal c * rectVand v r`. -/
theorem bt88_hankel_eq_vandermonde_mul_diag {F : Type*} [CommRing F] {t : ℕ}
    (c v : Fin t → F) (r : ℕ) :
    hankelMat (powerSumSeq c v) r =
      (rectVand v r)ᵀ * Matrix.diagonal c * rectVand v r := by
  ext i k
  rw [hankelMat_apply, powerSumSeq, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, rectVand_apply, rectVand_apply, pow_add]
  ring

/-- Square specialization (`r = t`) of the Vandermonde–Diagonal Hankel factorization. -/
theorem bt88_hankel_eq_vandermonde_mul_diag_square {F : Type*} [CommRing F] {t : ℕ}
    (c v : Fin t → F) :
    hankelMat (powerSumSeq c v) t =
      (Matrix.vandermonde v)ᵀ * Matrix.diagonal c * Matrix.vandermonde v := by
  rw [bt88_hankel_eq_vandermonde_mul_diag, rectVand_eq_vandermonde]

/-- **Exact Square Hankel Determinant Formula (`bt88_hankel_det_eq_prod_mul_vandermonde_sq`):**
At `r = t`, `det (hankelMat (powerSumSeq c v) t) = (∏ j, c j) * (det (Matrix.vandermonde v))^2`. -/
theorem bt88_hankel_det_eq_prod_mul_vandermonde_sq {F : Type*} [CommRing F] {t : ℕ}
    (c v : Fin t → F) :
    (hankelMat (powerSumSeq c v) t).det =
      (∏ j : Fin t, c j) * (Matrix.vandermonde v).det ^ 2 := by
  rw [bt88_hankel_eq_vandermonde_mul_diag_square, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal]
  ring

/-- Expanded pairwise-difference product formula for the `t × t` Hankel determinant. -/
theorem bt88_hankel_det_explicit {F : Type*} [CommRing F] {t : ℕ}
    (c v : Fin t → F) :
    (hankelMat (powerSumSeq c v) t).det =
      (∏ j : Fin t, c j) * (∏ i : Fin t, ∏ j ∈ Finset.Ioi i, (v j - v i)) ^ 2 := by
  rw [bt88_hankel_det_eq_prod_mul_vandermonde_sq, Matrix.det_vandermonde]

end HankelFactorization

/-! ## Section 2: Ben-Or–Tiwari's Exact Sparsity Rank & Determinant Criterion -/

section SparsityRankCriterion

/-- At `r = t`, the `t × t` Hankel matrix is nonsingular whenever all coefficients are nonzero
and all monomial values are pairwise distinct. -/
theorem bt88_hankel_det_ne_zero_of_eq {F : Type*} [CommRing F] [IsDomain F] {t : ℕ}
    {c v : Fin t → F} (hc : ∀ j : Fin t, c j ≠ 0) (hv : Function.Injective v) :
    (hankelMat (powerSumSeq c v) t).det ≠ 0 := by
  rw [bt88_hankel_det_eq_prod_mul_vandermonde_sq]
  have hprod : (∏ j : Fin t, c j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hc j
  have hvand : (Matrix.vandermonde v).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hv
  exact mul_ne_zero hprod (pow_ne_zero 2 hvand)

/-- For every `r : ℕ`, the rank of the `r × r` Hankel matrix is at most the true sparsity `t`. -/
theorem bt88_hankel_rank_le {F : Type*} [CommRing F] [IsDomain F] {t : ℕ}
    (c v : Fin t → F) (r : ℕ) :
    (hankelMat (powerSumSeq c v) r).rank ≤ t := by
  calc
    (hankelMat (powerSumSeq c v) r).rank
        = ((rectVand v r)ᵀ * (Matrix.diagonal c * rectVand v r)).rank := by
          rw [bt88_hankel_eq_vandermonde_mul_diag, Matrix.mul_assoc]
    _ ≤ ((rectVand v r)ᵀ).rank := Matrix.rank_mul_le_left _ _
    _ ≤ t := Matrix.rank_le_width _

/-- For every `r > t`, the `r × r` Hankel matrix is singular (`det = 0`). -/
theorem bt88_hankel_det_eq_zero_of_gt {F : Type*} [CommRing F] [IsDomain F] {t r : ℕ}
    (c v : Fin t → F) (hgt : t < r) :
    (hankelMat (powerSumSeq c v) r).det = 0 := by
  by_contra hne
  have hrank : (hankelMat (powerSumSeq c v) r).rank = r := by
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hne
  have hle : (hankelMat (powerSumSeq c v) r).rank ≤ t := bt88_hankel_rank_le c v r
  omega

/-- **Ben-Or–Tiwari Exact Rank Criterion (`bt88_hankel_rank_eq_sparsity`):**
Whenever `∀ j, c j ≠ 0` and `Function.Injective v`, the `r × r` Hankel matrix has exact rank `t`
for every `r ≥ t`. -/
theorem bt88_hankel_rank_eq_sparsity {F : Type*} [CommRing F] [IsDomain F] {t r : ℕ}
    {c v : Fin t → F} (hc : ∀ j : Fin t, c j ≠ 0) (hv : Function.Injective v)
    (hle : t ≤ r) :
    (hankelMat (powerSumSeq c v) r).rank = t := by
  apply le_antisymm (bt88_hankel_rank_le c v r)
  have hsub :
      hankelMat (powerSumSeq c v) t =
        (hankelMat (powerSumSeq c v) r).submatrix (Fin.castLE hle) (Fin.castLE hle) := by
    ext i j
    simp [hankelMat_apply]
  have ht_rank : (hankelMat (powerSumSeq c v) t).rank = t := by
    simpa [Fintype.card_fin] using
      Matrix.rank_of_det_ne_zero (bt88_hankel_det_ne_zero_of_eq hc hv)
  calc
    t = (hankelMat (powerSumSeq c v) t).rank := ht_rank.symm
    _ = ((hankelMat (powerSumSeq c v) r).submatrix (Fin.castLE hle) (Fin.castLE hle)).rank := by
          rw [hsub]
    _ ≤ (hankelMat (powerSumSeq c v) r).rank := Matrix.rank_submatrix_le _ _ _

/-- **Exact Largest Nonsingular Hankel Minor Criterion (`bt88_hankel_det_ne_zero_iff`):**
For any upper bound `T ≥ t`, an integer `r ≤ T` equals the true sparsity `t` if and only if
`det (hankelMat a r) ≠ 0` and `det (hankelMat a s) = 0` for all `r < s ≤ T`. -/
theorem bt88_hankel_det_ne_zero_iff {F : Type*} [CommRing F] [IsDomain F] {t T : ℕ}
    {c v : Fin t → F} (hc : ∀ j : Fin t, c j ≠ 0) (hv : Function.Injective v)
    (hT : t ≤ T) (r : ℕ) :
    r = t ↔
      (hankelMat (powerSumSeq c v) r).det ≠ 0 ∧
      ∀ s : ℕ, r < s → s ≤ T → (hankelMat (powerSumSeq c v) s).det = 0 := by
  constructor
  · rintro rfl
    exact ⟨bt88_hankel_det_ne_zero_of_eq hc hv,
      fun s hs _ => bt88_hankel_det_eq_zero_of_gt c v hs⟩
  · rintro ⟨hdet, hzero⟩
    rcases lt_trichotomy r t with hlt | rfl | hgt
    · exact ((bt88_hankel_det_ne_zero_of_eq hc hv) (hzero t hlt hT)).elim
    · rfl
    · exact (hdet (bt88_hankel_det_eq_zero_of_gt c v hgt)).elim

/-- Positive-definite specialization: over an ordered field with strictly positive coefficients
`∀ j, 0 < c j`, the `r × r` Hankel determinant is nonzero if and only if `r ≤ t`. -/
theorem bt88_hankel_det_ne_zero_iff_of_pos {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {t : ℕ} {c v : Fin t → F}
    (hc : ∀ j : Fin t, 0 < c j) (hv : Function.Injective v) (r : ℕ) :
    (hankelMat (powerSumSeq c v) r).det ≠ 0 ↔ r ≤ t := by
  constructor
  · intro hdet
    by_contra hlt
    exact hdet (bt88_hankel_det_eq_zero_of_gt c v (Nat.lt_of_not_ge hlt))
  · intro hle hdet0
    obtain ⟨x, hx_ne, hHx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hquad :
        ∑ j : Fin t, c j * (∑ i : Fin r, x i * (v j) ^ i.val) ^ 2 = 0 := by
      have hdot : dotProduct x ((hankelMat (powerSumSeq c v) r).mulVec x) = 0 := by
        rw [hHx, dotProduct_zero]
      rw [← hdot]
      simp only [dotProduct, Matrix.mulVec, hankelMat_apply, powerSumSeq]
      calc
        ∑ j : Fin t, c j * (∑ i : Fin r, x i * (v j) ^ i.val) ^ 2
            = ∑ j : Fin t, c j *
                ((∑ i : Fin r, x i * (v j) ^ i.val) * (∑ k : Fin r, x k * (v j) ^ k.val)) := by
              refine Finset.sum_congr rfl fun j _ => by rw [sq]
        _ = ∑ j : Fin t, ∑ i : Fin r, ∑ k : Fin r,
              x i * (c j * (v j) ^ (i.val + k.val) * x k) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [pow_add]
              ring
        _ = ∑ i : Fin r, ∑ k : Fin r, ∑ j : Fin t,
              x i * (c j * (v j) ^ (i.val + k.val) * x k) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin r, x i * ∑ k : Fin r, (∑ j : Fin t, c j * (v j) ^ (i.val + k.val)) * x k := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
    have hall_zero : ∀ j : Fin t, ∑ i : Fin r, x i * (v j) ^ i.val = 0 := by
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (le_of_lt (hc j)) (sq_nonneg _)).mp hquad
      intro j
      have hj := hterm0 j (Finset.mem_univ j)
      rcases mul_eq_zero.mp hj with hcj | hsq
      · exact (ne_of_gt (hc j) hcj).elim
      · exact sq_eq_zero_iff.mp hsq
    let q : Polynomial F := ∑ i : Fin r, Polynomial.C (x i) * Polynomial.X ^ i.val
    have hq_coeff : ∀ i : Fin r, q.coeff i.val = x i := by
      intro i
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        have hne : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
        simp [hne]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    have hq_ne : q ≠ 0 := by
      intro h0
      apply hx_ne
      ext i
      have hi := hq_coeff i
      rw [h0, Polynomial.coeff_zero] at hi
      exact hi.symm
    have hq_deg : q.natDegree < r := by
      have hr_pos : 0 < r := by
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · exfalso
          apply hx_ne
          ext i
          exact Fin.elim0 i
        · exact hr
      have hle_deg : q.natDegree ≤ r - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
        exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)
      omega
    have hq_eval : ∀ j : Fin t, q.eval (v j) = 0 := by
      intro j
      simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact hall_zero j
    have hsub : Finset.univ.image v ⊆ q.roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]
      exact hq_eval j
    have hcard_le : t ≤ q.natDegree := by
      calc
        t = (Finset.univ : Finset (Fin t)).card := by simp
        _ = (Finset.univ.image v).card := (Finset.card_image_of_injective _ hv).symm
        _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ q.roots.card := Multiset.toFinset_card_le q.roots
        _ ≤ q.natDegree := Polynomial.card_roots' q
    omega

/-- Computable sparsity-recovery procedure: returns the largest `r ≤ T` for which
`det (hankelMat a r) ≠ 0` (terminating at `0`, since the `0 × 0` determinant is `1`). -/
def recoverSparsity {F : Type*} [CommRing F] [DecidableEq F] (a : ℕ → F) : ℕ → ℕ
  | 0 => 0
  | r + 1 => if (hankelMat a (r + 1)).det ≠ 0 then r + 1 else recoverSparsity a r

/-- `recoverSparsity a T` is always bounded above by `T`. -/
theorem recoverSparsity_le {F : Type*} [CommRing F] [DecidableEq F] (a : ℕ → F) :
    ∀ T : ℕ, recoverSparsity a T ≤ T
  | 0 => le_refl 0
  | r + 1 => by
      unfold recoverSparsity
      split_ifs
      · exact le_refl (r + 1)
      · exact Nat.le_succ_of_le (recoverSparsity_le a r)

/-- Congruence lemma: `recoverSparsity a T` depends only on the first `2 * T` entries of `a`. -/
theorem recoverSparsity_congr {F : Type*} [CommRing F] [DecidableEq F]
    {a b : ℕ → F} :
    ∀ T : ℕ, (∀ k < 2 * T, a k = b k) → recoverSparsity a T = recoverSparsity b T
  | 0, _ => rfl
  | r + 1, h => by
      unfold recoverSparsity
      have hmat : hankelMat a (r + 1) = hankelMat b (r + 1) :=
        hankelMat_congr h
      rw [hmat]
      split_ifs
      · rfl
      · exact recoverSparsity_congr r fun k hk => h k (by omega)

/-- **Exact Sparsity Recovery Theorem (`bt88_recoverSparsity_eq`):**
For any upper bound `T ≥ t`, `recoverSparsity (powerSumSeq c v) T` returns the exact sparsity `t`. -/
theorem bt88_recoverSparsity_eq {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F]
    {t : ℕ} {c v : Fin t → F} (hc : ∀ j : Fin t, c j ≠ 0) (hv : Function.Injective v) :
    ∀ T : ℕ, t ≤ T → recoverSparsity (powerSumSeq c v) T = t
  | 0, hT => (Nat.eq_zero_of_le_zero hT).symm
  | r + 1, hT => by
      unfold recoverSparsity
      rcases eq_or_lt_of_le hT with rfl | hlt
      · have hdet : (hankelMat (powerSumSeq c v) (r + 1)).det ≠ 0 :=
          bt88_hankel_det_ne_zero_of_eq hc hv
        simp only [hdet, ne_eq, not_false_eq_true, ↓reduceIte]
      · have hdet : (hankelMat (powerSumSeq c v) (r + 1)).det = 0 :=
          bt88_hankel_det_eq_zero_of_gt c v hlt
        simp only [hdet, ne_eq, not_true_eq_false, ↓reduceIte]
        exact bt88_recoverSparsity_eq hc hv r (Nat.le_of_lt_succ hlt)

end SparsityRankCriterion

/-! ## Section 3: Prony's Monomial-Locator Polynomial Theorem -/

section PronyLocator

/-- The monic degree-`t` **monomial-locator polynomial** `Λ(Z) = ∏_{j < t} (Z - v_j)`. -/
noncomputable def locatorPoly {F : Type*} [CommRing F] {t : ℕ} (v : Fin t → F) :
    Polynomial F :=
  ∏ j : Fin t, (Polynomial.X - Polynomial.C (v j))

/-- The length-`t` vector `(λ_0, …, λ_{t-1})` of lower coefficients of `locatorPoly v`. -/
noncomputable def locatorCoeffs {F : Type*} [CommRing F] {t : ℕ} (v : Fin t → F) :
    Fin t → F :=
  fun k => (locatorPoly v).coeff k.val

/-- The negated tail vector `-(a_t, …, a_{2t-1})^T : Fin t → F` forming the RHS of Prony's
`t × t` Hankel linear system. -/
def hankelNegTail {F : Type*} [Neg F] (a : ℕ → F) (t : ℕ) : Fin t → F :=
  fun i => - a (i.val + t)

/-- Congruence lemma: `hankelNegTail a t` depends only on `a k` for `k < 2 * t`. -/
theorem hankelNegTail_congr {F : Type*} [Neg F] {a b : ℕ → F} {t : ℕ}
    (h : ∀ k < 2 * t, a k = b k) : hankelNegTail a t = hankelNegTail b t := by
  ext i
  simp only [hankelNegTail]
  rw [h (i.val + t) (by omega)]

/-- `locatorPoly v` is monic. -/
theorem locatorPoly_monic {F : Type*} [CommRing F] {t : ℕ} (v : Fin t → F) :
    (locatorPoly v).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (v j)

/-- `locatorPoly v` has exact degree `t` over any nontrivial commutative ring `F`. -/
theorem locatorPoly_natDegree {F : Type*} [CommRing F] [Nontrivial F] {t : ℕ}
    (v : Fin t → F) : (locatorPoly v).natDegree = t := by
  unfold locatorPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (v j))]
  simp [Polynomial.natDegree_X_sub_C]

/-- Leading coefficient `t` of `locatorPoly v` equals `1`. -/
theorem locatorPoly_coeff_top {F : Type*} [CommRing F] [Nontrivial F] {t : ℕ}
    (v : Fin t → F) : (locatorPoly v).coeff t = 1 := by
  have hdeg := locatorPoly_natDegree v
  have hmon := locatorPoly_monic v
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg] at hmon
  exact hmon

/-- Evaluation of `locatorPoly v` at `x` equals `∏ j : Fin t, (x - v j)`. -/
theorem locatorPoly_eval {F : Type*} [CommRing F] {t : ℕ} (v : Fin t → F) (x : F) :
    (locatorPoly v).eval x = ∏ j : Fin t, (x - v j) := by
  unfold locatorPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp

/-- Each `v j` is a root of `locatorPoly v`. -/
theorem locatorPoly_eval_self {F : Type*} [CommRing F] {t : ℕ}
    (v : Fin t → F) (j : Fin t) : (locatorPoly v).eval (v j) = 0 := by
  rw [locatorPoly_eval]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self (v j))

/-- Over any integral domain `F`, the roots of `locatorPoly v` are precisely `{v_0, …, v_{t-1}}`. -/
theorem locatorPoly_eval_eq_zero_iff {F : Type*} [CommRing F] [IsDomain F] {t : ℕ}
    (v : Fin t → F) (x : F) :
    (locatorPoly v).eval x = 0 ↔ ∃ j : Fin t, x = v j := by
  rw [locatorPoly_eval, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨j, _, hj⟩
    exact ⟨j, sub_eq_zero.mp hj⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, Finset.mem_univ j, sub_self _⟩

/-- Exact root-set characterization: `(locatorPoly v).roots.toFinset = Finset.univ.image v`. -/
theorem locatorPoly_roots_toFinset {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F]
    {t : ℕ} (v : Fin t → F) :
    (locatorPoly v).roots.toFinset = Finset.univ.image v := by
  have hne : locatorPoly v ≠ 0 := (locatorPoly_monic v).ne_zero
  ext x
  simp only [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
    Finset.mem_image, Finset.mem_univ, true_and, locatorPoly_eval_eq_zero_iff]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, hj.symm⟩, fun ⟨j, hj⟩ => ⟨j, hj.symm⟩⟩

/-- Coefficient expansion of `locatorPoly v`:
`(locatorPoly v).eval x = x ^ t + ∑ k : Fin t, locatorCoeffs v k * x ^ k`. -/
theorem locatorPoly_eval_expand {F : Type*} [CommRing F] [Nontrivial F] {t : ℕ}
    (v : Fin t → F) (x : F) :
    (locatorPoly v).eval x = x ^ t + ∑ k : Fin t, locatorCoeffs v k * x ^ k.val := by
  rw [Polynomial.eval_eq_sum_range' (lt_of_eq_of_lt (locatorPoly_natDegree v) (Nat.lt_succ_self t))]
  rw [Finset.sum_range_succ, locatorPoly_coeff_top v, one_mul, add_comm]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun k => (locatorPoly v).coeff k * x ^ k) t]
  rfl

/-- Polynomial identity reconstructing `locatorPoly v` from its lower coefficients `locatorCoeffs v`. -/
theorem locatorPoly_eq_X_pow_add_sum {F : Type*} [CommRing F] [Nontrivial F] {t : ℕ}
    (v : Fin t → F) :
    locatorPoly v =
      Polynomial.X ^ t + ∑ k : Fin t, Polynomial.C (locatorCoeffs v k) * Polynomial.X ^ k.val := by
  ext m
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul]
  rcases lt_trichotomy m t with hlt | hEq | hgt
  · have hne : m ≠ t := Nat.ne_of_lt hlt
    simp only [hne, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single (⟨m, hlt⟩ : Fin t)]
    · simp [locatorCoeffs]
    · intro k _ hkm
      have hne' : m ≠ k.val := fun h => hkm (Fin.ext h.symm)
      simp [hne']
    · intro hm
      exact (hm (Finset.mem_univ _)).elim
  · subst hEq
    simp only [↓reduceIte]
    have hsum0 : (∑ k : Fin m, locatorCoeffs v k * if m = k.val then (1 : F) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : m ≠ k.val := Nat.ne_of_gt k.isLt
      simp [hne]
    rw [hsum0, add_zero, locatorPoly_coeff_top v]
  · have hne : m ≠ t := Nat.ne_of_gt hgt
    simp only [hne, ↓reduceIte, zero_add]
    have hsum0 : (∑ k : Fin t, locatorCoeffs v k * if m = k.val then (1 : F) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne' : m ≠ k.val := Nat.ne_of_gt (lt_trans k.isLt hgt)
      simp [hne']
    rw [hsum0]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [locatorPoly_natDegree v]; exact hgt)

/-- **Prony's Recurrence (`bt88_hankel_mulVec_locatorCoeffs`):**
The coefficient vector `locatorCoeffs v` of `Λ(Z) = ∏_{j < t} (Z - v_j)` satisfies the `t × t`
Hankel linear system `hankelMat (powerSumSeq c v) t *ᵥ locatorCoeffs v = hankelNegTail a t`. -/
theorem bt88_hankel_mulVec_locatorCoeffs {F : Type*} [CommRing F] [Nontrivial F] {t : ℕ}
    (c v : Fin t → F) :
    (hankelMat (powerSumSeq c v) t).mulVec (locatorCoeffs v) =
      hankelNegTail (powerSumSeq c v) t := by
  ext i
  apply eq_neg_of_add_eq_zero_left
  simp only [Matrix.mulVec, dotProduct, hankelMat_apply, powerSumSeq, hankelNegTail]
  have hswap :
      (∑ k : Fin t, (∑ j : Fin t, c j * v j ^ (i.val + k.val)) * locatorCoeffs v k) =
        ∑ j : Fin t, c j * v j ^ i.val * (∑ k : Fin t, locatorCoeffs v k * v j ^ k.val) := by
    calc
      (∑ k : Fin t, (∑ j : Fin t, c j * v j ^ (i.val + k.val)) * locatorCoeffs v k)
          = ∑ k : Fin t, ∑ j : Fin t, c j * v j ^ (i.val + k.val) * locatorCoeffs v k := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
      _ = ∑ j : Fin t, ∑ k : Fin t, c j * v j ^ (i.val + k.val) * locatorCoeffs v k :=
            Finset.sum_comm
      _ = ∑ j : Fin t, c j * v j ^ i.val * (∑ k : Fin t, locatorCoeffs v k * v j ^ k.val) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [pow_add]
            ring
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hfac :
      c j * v j ^ i.val * (∑ k : Fin t, locatorCoeffs v k * v j ^ k.val) +
          c j * v j ^ (i.val + t) =
        c j * v j ^ i.val * (locatorPoly v).eval (v j) := by
    rw [locatorPoly_eval_expand, pow_add]
    ring
  rw [hfac, locatorPoly_eval_self, mul_zero]

/-- Explicit computable Hankel linear-system solver recovering the locator polynomial's lower
coefficient vector `λ = det(H_t)⁻¹ · adj(H_t) · (-(a_t, …, a_{2t-1})^T)`. -/
def solveLocatorCoeffs {F : Type*} [Field F] [DecidableEq F]
    (a : ℕ → F) (t : ℕ) : Fin t → F :=
  (hankelMat a t).det⁻¹ • (hankelMat a t).adjugate.mulVec (hankelNegTail a t)

/-- Congruence lemma: `solveLocatorCoeffs a t` depends only on `a k` for `k < 2 * t`. -/
theorem solveLocatorCoeffs_congr {F : Type*} [Field F] [DecidableEq F]
    {a b : ℕ → F} {t : ℕ} (h : ∀ k < 2 * t, a k = b k) :
    solveLocatorCoeffs a t = solveLocatorCoeffs b t := by
  unfold solveLocatorCoeffs
  rw [hankelMat_congr h, hankelNegTail_congr h]

/-- The monic degree-`t` locator polynomial reconstructed directly from the Hankel system. -/
noncomputable def recoveredLocatorPoly {F : Type*} [Field F] [DecidableEq F]
    (a : ℕ → F) (t : ℕ) : Polynomial F :=
  Polynomial.X ^ t + ∑ k : Fin t, Polynomial.C (solveLocatorCoeffs a t k) * Polynomial.X ^ k.val

/-- Congruence lemma: `recoveredLocatorPoly a t` depends only on `a k` for `k < 2 * t`. -/
theorem recoveredLocatorPoly_congr {F : Type*} [Field F] [DecidableEq F]
    {a b : ℕ → F} {t : ℕ} (h : ∀ k < 2 * t, a k = b k) :
    recoveredLocatorPoly a t = recoveredLocatorPoly b t := by
  unfold recoveredLocatorPoly
  rw [solveLocatorCoeffs_congr h]

/-- Exact recovery of `locatorCoeffs v` by inverting the nonsingular `t × t` Hankel matrix. -/
theorem bt88_solveLocatorCoeffs_eq {F : Type*} [Field F] [DecidableEq F] {t : ℕ}
    {c v : Fin t → F} (hc : ∀ j : Fin t, c j ≠ 0) (hv : Function.Injective v) :
    solveLocatorCoeffs (powerSumSeq c v) t = locatorCoeffs v := by
  unfold solveLocatorCoeffs
  have hdet : (hankelMat (powerSumSeq c v) t).det ≠ 0 :=
    bt88_hankel_det_ne_zero_of_eq hc hv
  rw [← bt88_hankel_mulVec_locatorCoeffs c v, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- Exact recovery of `locatorPoly v` from the `2t` power-sum evaluations. -/
theorem bt88_recoveredLocatorPoly_eq {F : Type*} [Field F] [DecidableEq F] {t : ℕ}
    {c v : Fin t → F} (hc : ∀ j : Fin t, c j ≠ 0) (hv : Function.Injective v) :
    recoveredLocatorPoly (powerSumSeq c v) t = locatorPoly v := by
  unfold recoveredLocatorPoly
  rw [bt88_solveLocatorCoeffs_eq hc hv, ← locatorPoly_eq_X_pow_add_sum]

/-- **Prony's Monomial-Locator Polynomial Theorem (`bt88_locator_poly_unique_and_roots`):**
For any `c, v : Fin t → F` over a field `F` with `∀ j, c j ≠ 0` and `Function.Injective v`, letting
`a := powerSumSeq c v`:
1. `locatorCoeffs v` is the unique solution of the nonsingular `t × t` Hankel linear system
   `hankelMat a t *ᵥ λ = hankelNegTail a t`;
2. `solveLocatorCoeffs a t = locatorCoeffs v`;
3. `recoveredLocatorPoly a t = locatorPoly v`;
4. the roots of `recoveredLocatorPoly a t` in `F` are precisely `{v_0, …, v_{t-1}}` (both pointwise
   and as `Finset`). -/
theorem bt88_locator_poly_unique_and_roots {F : Type*} [Field F] [DecidableEq F] {t : ℕ}
    {c v : Fin t → F} (hc : ∀ j : Fin t, c j ≠ 0) (hv : Function.Injective v) :
    let a := powerSumSeq c v
    (∀ lam : Fin t → F, (hankelMat a t).mulVec lam = hankelNegTail a t ↔ lam = locatorCoeffs v) ∧
    solveLocatorCoeffs a t = locatorCoeffs v ∧
    recoveredLocatorPoly a t = locatorPoly v ∧
    (∀ x : F, (recoveredLocatorPoly a t).eval x = 0 ↔ ∃ j : Fin t, x = v j) ∧
    (recoveredLocatorPoly a t).roots.toFinset = Finset.univ.image v := by
  intro a
  have hsolve : solveLocatorCoeffs a t = locatorCoeffs v := bt88_solveLocatorCoeffs_eq hc hv
  have hpoly : recoveredLocatorPoly a t = locatorPoly v := bt88_recoveredLocatorPoly_eq hc hv
  have hdet : (hankelMat a t).det ≠ 0 := bt88_hankel_det_ne_zero_of_eq hc hv
  refine ⟨?_, hsolve, hpoly, ?_, ?_⟩
  · intro lam
    constructor
    · intro hlam
      have h1 := congrArg (fun u => (hankelMat a t).det⁻¹ • (hankelMat a t).adjugate.mulVec u) hlam
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        smul_smul, inv_mul_cancel₀ hdet, one_smul] at h1
      exact h1.trans hsolve
    · rintro rfl
      exact bt88_hankel_mulVec_locatorCoeffs c v
  · intro x
    rw [hpoly]
    exact locatorPoly_eval_eq_zero_iff v x
  · rw [hpoly]
    exact locatorPoly_roots_toFinset v

/-- Natural-number root characterization over characteristic zero: when `v j = (w j : F)`,
the natural-number roots of `recoveredLocatorPoly a t` are precisely `{w_0, …, w_{t-1}}`. -/
theorem bt88_locator_poly_nat_roots {F : Type*} [Field F] [CharZero F] [DecidableEq F] {t : ℕ}
    {c : Fin t → F} {w : Fin t → ℕ}
    (hc : ∀ j : Fin t, c j ≠ 0) (hw : Function.Injective w) (w₀ : ℕ) :
    (recoveredLocatorPoly (powerSumSeq c (fun j => (w j : F))) t).eval (w₀ : F) = 0 ↔
      ∃ j : Fin t, w₀ = w j := by
  have hv : Function.Injective (fun j : Fin t => (w j : F)) :=
    fun _ _ h => hw (Nat.cast_injective h)
  rw [(bt88_locator_poly_unique_and_roots hc hv).2.2.2.1 (w₀ : F)]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, Nat.cast_injective hj⟩, fun ⟨j, hj⟩ => ⟨j, congrArg Nat.cast hj⟩⟩

end PronyLocator

end PNP.BT88HankelLocatorCore
