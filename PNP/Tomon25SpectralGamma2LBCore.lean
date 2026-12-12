/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.CHHS23Gamma2AndEqOracleSeparationTheorem
import PNP.CHHS23PointLineCRTProtocolCore
import PNP.HadamardSchurGamma2ApproxDegCore
import PNP.SpectralSensitivityAdv1EquivCore
import PNP.Tomon25BlockyDegeneracyCore

/-!
# Spectral Lower Bounds for `γ₂` of `C₄`-Free Matrices (`Lemmas 3.2, 4.6`, `Theorem 1.4`)

This module formalizes the spectral and linear-algebraic core of Sections 2.3, 3, and 4 of
István Tomon, *"Factorization norms and Zarankiewicz problems"*, `arXiv:2502.18429v2`
(`https://doi.org/10.48550/arXiv.2502.18429`), with zero black-box axioms:

1. **Principal-Submatrix Cauchy Interlacing (`Section 1`):**
   - Proves `cauchy_interlacing_card_ge` and `cauchy_interlacing_eigenvalues₀` directly from
     orthonormal eigenbases of `Matrix.IsHermitian` and `LinearIndependent.fintype_card_le_finrank`.
2. **Trace Norm Duality & Rectangular `Lemma 4.6` (`Section 2`):**
   - Proves `sum_sqrt_mul_transpose_eigenvalues_hadamard_le_gamma2Norm`: for unit vectors `u, v`,
     `∑ k, √(λ_k((M ⊙ uvᵀ)(M ⊙ uvᵀ)ᵀ)) ≤ γ₂(M)` via polar spectral witness `W` and
     `HadamardSchurGamma2ApproxDegCore.matOpNorm_hadamardProd_le_gamma2Norm` (`#L964`).
   - Proves `sum_sqrt_mul_transpose_eigenvalues_le_sqrt_mul_gamma2Norm` (`‖M‖_tr ≤ √(mn) γ₂(M)`)
     and rectangular **`Lemma 4.6`** (`lemma4_6_fourth_moment_trace_lb`:
     `‖M‖₂⁶ / (mn γ₂(M)²) ≤ ‖M‖₄⁴`) from `Matrix.IsHermitian.eigenvalues` of `M * Mᵀ` and
     two Cauchy–Schwarz applications.
3. **`Claim 3.3` (`[TOMON25-E1]`), `Lemma 3.2` (`[TOMON25-E2]`), `Theorem 1.4`, & Rescoped `Corollary 1.3`:**
   - **`[TOMON25-E1]`:** proves `claim3_3_bucket_eigenvalue_count` using disjoint degree buckets
     `I_t = {i | 3^t ≤ d_i < 3^{t+1}}`, corrected `e(H[I_t]) ≤ 54 D² s` and
     `‖B_t‖₂² ≤ 1053 s D⁴ / (fn)²`, and repaired threshold constant `C = 2200` (`4 C = 8800`),
     plus an explicit check showing Tomon's `C = 2000` fails when `1053 / 2000 > 1 / 2`.
   - **`[TOMON25-E2]`:** proves exact prefix-cutoff Abel summation (`tomon25_e2_prefix_cutoff_sum_le`)
     using `L_t = ∑_{j > t} m_j`, deriving **`Lemma 3.2`** (`√d / 350000 ≤ γ₂(M)`).
   - Proves **`Theorem 1.4`** (`√(dgc M) / 350000 ≤ γ₂(M) ≤ 2 √(dgc M)` for `C₄`-free `M`) and
     rescoped **`Corollary 1.3`** (`(2) ↔ (3)`, `(2) → (1)`, and `C₄`-free `(1) → (3)` directly
     via `Theorem 1.4`).
-/

set_option autoImplicit false

namespace PNP.Tomon25SpectralGamma2LBCore

open scoped BigOperators Matrix
open PNP.SpectralSensitivityAdv1EquivCore (vecNormSq vecNorm vecNorm_nonneg vecNorm_sq
  vecNormSq_nonneg vecNormSq_eq_dotProduct dotProduct_sq_le_vecNormSq_mul vecNormSq_mulVec
  vecNormSq_mulVec_of_ortho matOpNorm matOpNorm_nonneg matOpNorm_le_of_mulVec matOpNorm_transpose
  dotProduct_mulVec_le_matOpNorm isHermitian_col_eigenvector hadamardProd frobInner)
open PNP.HadamardSchurGamma2ApproxDegCore (gamma2Norm matOpNorm_hadamardProd_le_gamma2Norm)
open PNP.CHHS23PointLineCRTProtocolCore (boolMat)
open PNP.CHHS23Gamma2AndEqOracleSeparationTheorem (gamma2Norm_nonneg gamma2Norm_submatrix_le)
open PNP.Tomon25BlockyDegeneracyCore (boolRowDeg boolColDeg boolNNZ subRowDeg subColDeg subNNZ
  avgDeg subAvgDeg IsFourCycleFree isFourCycleFree_submatrix isFourCycleFree_transpose
  gamma2Norm_transpose boolMat_transpose dgc claim2_1_gamma2_le_two_sqrt_dgc claim2_2_thinBl_bounds
  thinBl gamma2Norm_boolMat_le_thinBl exists_submatrix_minDeg_ge_dgc
  lemma3_1_dense_bounded_deg_submatrix)

/-! ## Section 1: Principal-Submatrix Cauchy Interlacing (`0` Black-Boxes) -/

section CauchyInterlacing

/-- Restricting a real Hermitian matrix symmetrically preserves `IsHermitian`. -/
theorem isHermitian_submatrix_symm {m n : Type*} {B : Matrix m m ℝ} (hB : B.IsHermitian)
    (f : n → m) : (B.submatrix f f).IsHermitian := by
  ext i j
  simpa only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, star_trivial] using
    congrFun (congrFun hB.eq (f i)) (f j)

/- Column `k` of `(hA.eigenvectorUnitary : Matrix ι ι ℝ)`. -/
private noncomputable def eigVecCol {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ι) : ι → ℝ :=
  fun i => (hA.eigenvectorUnitary : Matrix ι ι ℝ) i k

/- Columns of the real orthogonal eigenmatrix are orthonormal under `⬝ᵥ`. -/
private theorem eigVecCol_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k₁ k₂ : ι) :
    eigVecCol hA k₁ ⬝ᵥ eigVecCol hA k₂ = if k₁ = k₂ then 1 else 0 := by
  have hU2 : (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *
      (hA.eigenvectorUnitary : Matrix ι ι ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hEntry := congrFun (congrFun hU2 k₁) k₂
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct, eigVecCol]
    using hEntry

/- Matrix multiplication distributes over `Finset.sum`. -/
private theorem mulVec_finset_sum {α ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ)
    (s : Finset α) (f : α → κ → ℝ) :
    A *ᵥ (∑ a ∈ s, f a) = ∑ a ∈ s, A *ᵥ f a := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/- Dot product of linear combinations in the eigenbasis `eigVecCol hA`. -/
private theorem linComb_eigVecCol_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (T : Finset ι) (c₁ c₂ : ι → ℝ) :
    (∑ k ∈ T, c₁ k • eigVecCol hA k) ⬝ᵥ (∑ k ∈ T, c₂ k • eigVecCol hA k) =
      ∑ k ∈ T, c₁ k * c₂ k := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hexp : ∑ i : ι, (∑ k₁ ∈ T, c₁ k₁ * eigVecCol hA k₁ i) *
        (∑ k₂ ∈ T, c₂ k₂ * eigVecCol hA k₂ i) =
      ∑ i : ι, ∑ k₁ ∈ T, ∑ k₂ ∈ T,
        (c₁ k₁ * eigVecCol hA k₁ i) * (c₂ k₂ * eigVecCol hA k₂ i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k₁ _ => Finset.mul_sum _ _ _
  rw [hexp, Finset.sum_comm]
  have hswap : (∑ k₁ ∈ T, ∑ i : ι, ∑ k₂ ∈ T,
        (c₁ k₁ * eigVecCol hA k₁ i) * (c₂ k₂ * eigVecCol hA k₂ i)) =
      ∑ k₁ ∈ T, ∑ k₂ ∈ T, ∑ i : ι,
        (c₁ k₁ * eigVecCol hA k₁ i) * (c₂ k₂ * eigVecCol hA k₂ i) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  calc ∑ k₁ ∈ T, ∑ k₂ ∈ T, ∑ i : ι, (c₁ k₁ * eigVecCol hA k₁ i) * (c₂ k₂ * eigVecCol hA k₂ i)
      = ∑ k₁ ∈ T, ∑ k₂ ∈ T, (c₁ k₁ * c₂ k₂) * (eigVecCol hA k₁ ⬝ᵥ eigVecCol hA k₂) := by
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
          simp only [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ k₁ ∈ T, ∑ k₂ ∈ T, if k₁ = k₂ then c₁ k₁ * c₂ k₂ else 0 := by
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
          rw [eigVecCol_dotProduct]
          split_ifs <;> ring
    _ = ∑ k₁ ∈ T, c₁ k₁ * c₂ k₁ := by
          refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
          simp [hk₁]

/- Quadratic form `x ⬝ᵥ (A *ᵥ x)` of an eigenbasis linear combination. -/
private theorem linComb_eigVecCol_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (T : Finset ι) (c : ι → ℝ) :
    (∑ k ∈ T, c k • eigVecCol hA k) ⬝ᵥ (A *ᵥ (∑ k ∈ T, c k • eigVecCol hA k)) =
      ∑ k ∈ T, hA.eigenvalues k * c k ^ 2 := by
  have hAx : A *ᵥ (∑ k ∈ T, c k • eigVecCol hA k) =
      ∑ k ∈ T, (c k * hA.eigenvalues k) • eigVecCol hA k := by
    rw [mulVec_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hkv : A *ᵥ eigVecCol hA k = hA.eigenvalues k • eigVecCol hA k :=
      (isHermitian_col_eigenvector hA k).2
    rw [Matrix.mulVec_smul, hkv, smul_smul]
  rw [hAx, linComb_eigVecCol_dotProduct]
  refine Finset.sum_congr rfl fun k _ => by ring

/- Zero-extension of a vector on subtype `{x : m // x ∈ S}` to `m → ℝ`. -/
private noncomputable def extSub {m : Type*} [DecidableEq m] (S : Finset m)
    (w : {x : m // x ∈ S} → ℝ) : m → ℝ :=
  fun i => if hi : i ∈ S then w ⟨i, hi⟩ else 0

private theorem extSub_sum {m α : Type*} [DecidableEq m] (S : Finset m) (T : Finset α)
    (c : α → ℝ) (v : α → {x : m // x ∈ S} → ℝ) :
    (∑ a ∈ T, c a • extSub S (v a)) = extSub S (∑ a ∈ T, c a • v a) := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, extSub]
  split_ifs with hi
  · rfl
  · simp

private theorem sum_dite_mem_eq_sum_subtype {m : Type*} [Fintype m] [DecidableEq m]
    (S : Finset m) (g : {x : m // x ∈ S} → ℝ) :
    ∑ i : m, (if hi : i ∈ S then g ⟨i, hi⟩ else 0) = ∑ i : {x : m // x ∈ S}, g i := by
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hi])]
  symm
  refine Finset.sum_bij (fun (x : {x : m // x ∈ S}) _ => x.1)
    (fun x _ => x.2) (fun _ _ _ _ h => Subtype.ext h)
    (fun x hx => ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ => by simp [x.2])

private theorem vecNormSq_extSub {m : Type*} [Fintype m] [DecidableEq m] (S : Finset m)
    (w : {x : m // x ∈ S} → ℝ) :
    vecNormSq (extSub S w) = vecNormSq w := by
  dsimp only [vecNormSq, extSub]
  have h1 : (∑ i : m, (if hi : i ∈ S then w ⟨i, hi⟩ else 0) ^ 2) =
      ∑ i : m, (if hi : i ∈ S then w ⟨i, hi⟩ ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [h1, sum_dite_mem_eq_sum_subtype S (fun i => w i ^ 2)]

private theorem extSub_dotProduct_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℝ) (S : Finset m) (w : {x : m // x ∈ S} → ℝ) :
    extSub S w ⬝ᵥ (B *ᵥ extSub S w) =
      w ⬝ᵥ ((B.submatrix Subtype.val Subtype.val) *ᵥ w) := by
  dsimp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, extSub]
  have h1 : (∑ i : m, (if hi : i ∈ S then w ⟨i, hi⟩ else 0) *
        ∑ j : m, B i j * (if hj : j ∈ S then w ⟨j, hj⟩ else 0)) =
      ∑ i : m, if hi : i ∈ S then
        w ⟨i, hi⟩ * ∑ j : m, if hj : j ∈ S then B i j * w ⟨j, hj⟩ else 0
      else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    · simp
  rw [h1, sum_dite_mem_eq_sum_subtype S
    (fun i => w i * ∑ j : m, if hj : j ∈ S then B i.1 j * w ⟨j, hj⟩ else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact sum_dite_mem_eq_sum_subtype S (fun j => B i.1 j.1 * w j)

/-- **Cauchy Interlacing Theorem (Eigenvalue-Count Form, `0` Black-Boxes):**
For any principal submatrix `B[S × S]` of a real Hermitian matrix `B : Matrix m m ℝ` and any
threshold `μ : ℝ`, the number of eigenvalues of `B[S × S]` at least `μ` does not exceed the
number of eigenvalues of `B` at least `μ`. -/
theorem cauchy_interlacing_card_ge {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℝ} (hB : B.IsHermitian) (S : Finset m) (μ : ℝ) :
    let hBS : (B.submatrix (Subtype.val : {x // x ∈ S} → m) Subtype.val).IsHermitian :=
      isHermitian_submatrix_symm hB Subtype.val
    (Finset.univ.filter fun k : {x // x ∈ S} => μ ≤ hBS.eigenvalues k).card ≤
      (Finset.univ.filter fun k : m => μ ≤ hB.eigenvalues k).card := by
  intro hBS
  let P : Finset {x // x ∈ S} := Finset.univ.filter fun k => μ ≤ hBS.eigenvalues k
  let Q : Finset m := Finset.univ.filter fun k => hB.eigenvalues k < μ
  let f : P ⊕ Q → m → ℝ :=
    Sum.elim (fun p => extSub S (eigVecCol hBS p.1)) (fun q => eigVecCol hB q.1)
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro a hsum
    let cP : {x // x ∈ S} → ℝ := fun k => if hk : k ∈ P then a (Sum.inl ⟨k, hk⟩) else 0
    let cQ : m → ℝ := fun k => if hk : k ∈ Q then a (Sum.inr ⟨k, hk⟩) else 0
    let w : {x // x ∈ S} → ℝ := ∑ k ∈ P, cP k • eigVecCol hBS k
    let y : m → ℝ := ∑ k ∈ Q, cQ k • eigVecCol hB k
    let x : m → ℝ := extSub S w
    have hx_eq : x = ∑ p : P, a (Sum.inl p) • extSub S (eigVecCol hBS p.1) := by
      dsimp only [x, w]
      rw [← extSub_sum]
      symm
      refine Finset.sum_bij (fun (p : P) _ => p.1) (fun p _ => p.2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun k hk => ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩)
        (fun p _ => by simp [cP, p.2])
    have hy_eq : y = ∑ q : Q, a (Sum.inr q) • eigVecCol hB q.1 := by
      dsimp only [y]
      symm
      refine Finset.sum_bij (fun (q : Q) _ => q.1) (fun q _ => q.2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun k hk => ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩)
        (fun q _ => by simp [cQ, q.2])
    have hxy0 : x + y = 0 := by
      rw [hx_eq, hy_eq]
      have hsplit : (∑ z : P ⊕ Q, a z • f z) =
          (∑ p : P, a (Sum.inl p) • extSub S (eigVecCol hBS p.1)) +
            ∑ q : Q, a (Sum.inr q) • eigVecCol hB q.1 := by
        rw [Fintype.sum_sum_type]
        simp [f]
      rw [← hsplit]
      exact hsum
    have hxy_neg : x = -y := eq_neg_of_add_eq_zero_left hxy0
    have hnorm_x : vecNormSq x = ∑ k ∈ P, cP k ^ 2 := by
      dsimp only [x, w]
      rw [vecNormSq_extSub]
      have hdot := linComb_eigVecCol_dotProduct hBS P cP cP
      rw [← vecNormSq_eq_dotProduct] at hdot
      rw [hdot]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hnorm_y : vecNormSq y = ∑ k ∈ Q, cQ k ^ 2 := by
      dsimp only [y]
      have hdot := linComb_eigVecCol_dotProduct hB Q cQ cQ
      rw [← vecNormSq_eq_dotProduct] at hdot
      rw [hdot]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hnorm_eq : ∑ k ∈ P, cP k ^ 2 = ∑ k ∈ Q, cQ k ^ 2 := by
      rw [← hnorm_x, ← hnorm_y, hxy_neg]
      simp [vecNormSq]
    have hqx : x ⬝ᵥ (B *ᵥ x) = ∑ k ∈ P, hBS.eigenvalues k * cP k ^ 2 := by
      dsimp only [x, w]
      rw [extSub_dotProduct_mulVec]
      exact linComb_eigVecCol_quadForm hBS P cP
    have hqy : y ⬝ᵥ (B *ᵥ y) = ∑ k ∈ Q, hB.eigenvalues k * cQ k ^ 2 :=
      linComb_eigVecCol_quadForm hB Q cQ
    have hq_eq : x ⬝ᵥ (B *ᵥ x) = y ⬝ᵥ (B *ᵥ y) := by
      rw [hxy_neg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    have hP_ge : μ * ∑ k ∈ P, cP k ^ 2 ≤ x ⬝ᵥ (B *ᵥ x) := by
      rw [hqx, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' : μ ≤ hBS.eigenvalues k := (Finset.mem_filter.mp hk).2
      exact mul_le_mul_of_nonneg_right hk' (sq_nonneg _)
    have hdiff_le : ∑ k ∈ Q, (μ - hB.eigenvalues k) * cQ k ^ 2 ≤ 0 := by
      have h1 : μ * ∑ k ∈ Q, cQ k ^ 2 ≤ ∑ k ∈ Q, hB.eigenvalues k * cQ k ^ 2 := by
        calc μ * ∑ k ∈ Q, cQ k ^ 2 = μ * ∑ k ∈ P, cP k ^ 2 := by rw [hnorm_eq]
          _ ≤ x ⬝ᵥ (B *ᵥ x) := hP_ge
          _ = y ⬝ᵥ (B *ᵥ y) := hq_eq
          _ = ∑ k ∈ Q, hB.eigenvalues k * cQ k ^ 2 := hqy
      rw [Finset.mul_sum] at h1
      have h2 : ∑ k ∈ Q, (μ * cQ k ^ 2 - hB.eigenvalues k * cQ k ^ 2) ≤ 0 := by
        rw [Finset.sum_sub_distrib]
        linarith
      refine le_of_eq_of_le ?_ h2
      refine Finset.sum_congr rfl fun k _ => by ring
    have hcQ_zero : ∀ k ∈ Q, cQ k = 0 := by
      have hsum0 : ∑ k ∈ Q, (μ - hB.eigenvalues k) * cQ k ^ 2 = 0 := by
        refine le_antisymm hdiff_le (Finset.sum_nonneg fun k hk => ?_)
        have hklt : hB.eigenvalues k < μ := (Finset.mem_filter.mp hk).2
        exact mul_nonneg (sub_nonneg.mpr hklt.le) (sq_nonneg _)
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun k hk => by
        have hklt : hB.eigenvalues k < μ := (Finset.mem_filter.mp hk).2
        exact mul_nonneg (sub_nonneg.mpr hklt.le) (sq_nonneg _)).mp hsum0
      intro k hk
      have hpos : 0 < μ - hB.eigenvalues k := sub_pos.mpr (Finset.mem_filter.mp hk).2
      have hprod := hterm0 k hk
      rcases mul_eq_zero.mp hprod with h0 | h0
      · linarith
      · exact sq_eq_zero_iff.mp h0
    have hcP_zero : ∀ k ∈ P, cP k = 0 := by
      have hsumQ0 : ∑ k ∈ Q, cQ k ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hcQ_zero k hk, sq, mul_zero]
      have hsumP0 : ∑ k ∈ P, cP k ^ 2 = 0 := hnorm_eq.trans hsumQ0
      have htermP := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsumP0
      intro k hk
      exact sq_eq_zero_iff.mp (htermP k hk)
    rintro (p | q)
    · have := hcP_zero p.1 p.2
      simpa [cP, p.2] using this
    · have := hcQ_zero q.1 q.2
      simpa [cQ, q.2] using this
  have : Module.Finite ℝ (m → ℝ) := Module.Finite.of_basis (Pi.basisFun ℝ m)
  have hfin : Module.finrank ℝ (m → ℝ) = Fintype.card m :=
    Module.finrank_eq_card_basis (Pi.basisFun ℝ m)
  have hle_card := hli.fintype_card_le_finrank
  rw [hfin, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at hle_card
  have hpart : (Finset.univ.filter fun k : m => μ ≤ hB.eigenvalues k).card + Q.card =
      Fintype.card m := by
    have hdisj : Disjoint (Finset.univ.filter fun k : m => μ ≤ hB.eigenvalues k) Q := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_filter] at hk1 hk2
      linarith [hk1.2, hk2.2]
    have hunion : (Finset.univ.filter fun k : m => μ ≤ hB.eigenvalues k) ∪ Q = Finset.univ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Q]
      exact le_or_gt μ (hB.eigenvalues k)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  change P.card ≤ (Finset.univ.filter fun k : m => μ ≤ hB.eigenvalues k).card
  omega

/-- **Cauchy Interlacing Theorem (Ordered `eigenvalues₀` Form, `0` Black-Boxes):**
For every index `k : Fin |S|`, the `k`-th largest eigenvalue `hBS.eigenvalues₀ k` of `B[S × S]`
is at most the `k`-th largest eigenvalue `hB.eigenvalues₀ ⟨k.val, _⟩` of `B`. -/
theorem cauchy_interlacing_eigenvalues₀ {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℝ} (hB : B.IsHermitian) (S : Finset m)
    (k : Fin (Fintype.card {x // x ∈ S})) :
    let hBS : (B.submatrix (Subtype.val : {x // x ∈ S} → m) Subtype.val).IsHermitian :=
      isHermitian_submatrix_symm hB Subtype.val
    hBS.eigenvalues₀ k ≤
      hB.eigenvalues₀ ⟨k.val, lt_of_lt_of_le k.isLt
        (by simpa [Fintype.card_coe] using Finset.card_le_univ S)⟩ := by
  intro hBS
  let μ := hBS.eigenvalues₀ k
  have hk_sub : k.val + 1 ≤
      (Finset.univ.filter fun i : Fin (Fintype.card {x // x ∈ S}) => μ ≤ hBS.eigenvalues₀ i).card := by
    let I_le : Finset (Fin (Fintype.card {x // x ∈ S})) := Finset.univ.filter fun i => i.val ≤ k.val
    have hsub : I_le ⊆ Finset.univ.filter fun i => μ ≤ hBS.eigenvalues₀ i := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        hBS.eigenvalues₀_antitone ((Finset.mem_filter.mp hi).2)⟩
    have hcard : I_le.card = k.val + 1 := by
      have heq : I_le = (Finset.range (k.val + 1)).attach.map
          ⟨fun j => ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) (Nat.succ_le_of_lt k.isLt)⟩,
           fun j₁ j₂ h => Subtype.ext (Fin.ext_iff.mp h)⟩ := by
        ext i
        simp only [I_le, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach]
        constructor
        · intro hi
          exact ⟨⟨i.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hi)⟩, Fin.ext rfl⟩
        · rintro ⟨j, rfl⟩
          exact Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)
      rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
    exact hcard.symm.trans_le (Finset.card_le_card hsub)
  have hcard_eq_S :
      (Finset.univ.filter fun i : Fin (Fintype.card {x // x ∈ S}) => μ ≤ hBS.eigenvalues₀ i).card =
      (Finset.univ.filter fun j : {x // x ∈ S} => μ ≤ hBS.eigenvalues j).card := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card {x // x ∈ S}))
    refine Finset.card_bij (fun i _ => e i) (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [Matrix.IsHermitian.eigenvalues, e] using hi)
      (fun _ _ _ _ h => e.injective h)
      (fun j hj => ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hj⟩, e.apply_symm_apply j⟩)
  have hcard_eq_m :
      (Finset.univ.filter fun j : m => μ ≤ hB.eigenvalues j).card =
      (Finset.univ.filter fun i : Fin (Fintype.card m) => μ ≤ hB.eigenvalues₀ i).card := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
    refine Finset.card_bij (fun j _ => e.symm j) (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj)
      (fun _ _ _ _ h => e.symm.injective h)
      (fun i hi => ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simpa [Matrix.IsHermitian.eigenvalues, e] using hi⟩, e.symm_apply_apply i⟩)
  have hbig : k.val + 1 ≤
      (Finset.univ.filter fun i : Fin (Fintype.card m) => μ ≤ hB.eigenvalues₀ i).card :=
    hk_sub.trans (hcard_eq_S ▸ (cauchy_interlacing_card_ge hB S μ).trans hcard_eq_m.le)
  by_contra hlt
  push Not at hlt
  let j₀ : Fin (Fintype.card m) := ⟨k.val, lt_of_lt_of_le k.isLt
    (by simpa [Fintype.card_coe] using Finset.card_le_univ S)⟩
  have hsub_lt : (Finset.univ.filter fun i : Fin (Fintype.card m) => μ ≤ hB.eigenvalues₀ i) ⊆
      Finset.univ.filter fun i : Fin (Fintype.card m) => i.val < k.val := by
    intro i hi
    have himu : μ ≤ hB.eigenvalues₀ i := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    by_contra hge
    push Not at hge
    have hanti := hB.eigenvalues₀_antitone (Fin.le_def.mpr hge : j₀ ≤ i)
    linarith [hlt]
  have hlt_card : (Finset.univ.filter fun i : Fin (Fintype.card m) => i.val < k.val).card ≤ k.val := by
    have heq : (Finset.univ.filter fun i : Fin (Fintype.card m) => i.val < k.val) =
        (Finset.range k.val).attach.map
          ⟨fun j => ⟨j.1, lt_trans (Finset.mem_range.mp j.2) j₀.isLt⟩,
           fun _ _ h => Subtype.ext (Fin.ext_iff.mp h)⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach]
      constructor
      · intro hi; exact ⟨⟨i.1, Finset.mem_range.mpr hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; exact Finset.mem_range.mp j.2
    rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hcontr := hbig.trans ((Finset.card_le_card hsub_lt).trans hlt_card)
  omega

end CauchyInterlacing

/-! ## Section 2: Trace Norm Duality & Rectangular `Lemma 4.6` (`0` Black-Boxes) -/

section TraceNormAndLemma46

/- Inner polar spectral witness `W` satisfying `matOpNorm W ≤ 1` and
`frobInner A W = ∑ k, √((A * Aᵀ).eigenvalues k)`. -/
private theorem spectral_polar_witness {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    ∃ W : Matrix m n ℝ, matOpNorm W ≤ 1 ∧
      frobInner A W =
        ∑ k : m, Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues k) := by
  let B : Matrix m m ℝ := A * Aᴴ
  have hB : B.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self A
  have hB_nn : ∀ k : m, 0 ≤ hB.eigenvalues k :=
    fun k => Matrix.eigenvalues_self_mul_conjTranspose_nonneg A k
  let U : Matrix m m ℝ := (hB.eigenvectorUnitary : Matrix m m ℝ)
  have hUtU : Uᵀ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.2
  have hUUt : U * Uᵀ = 1 := Matrix.mem_unitaryGroup_iff.mp hB.eigenvectorUnitary.2
  have hUstar : star U = Uᵀ := rfl
  have hspec : B = U * Matrix.diagonal hB.eigenvalues * Uᵀ := by
    have hs := hB.spectral_theorem
    simpa [U, hUstar] using hs
  let sigma : m → ℝ := fun k =>
    if hB.eigenvalues k = 0 then 0 else (Real.sqrt (hB.eigenvalues k))⁻¹
  let Sinv : Matrix m m ℝ := U * Matrix.diagonal sigma * Uᵀ
  let W : Matrix m n ℝ := Sinv * A
  have hSinv_symm : Sinvᵀ = Sinv := by
    dsimp only [Sinv]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hWWt : W * Wᵀ =
      U * Matrix.diagonal (fun k => sigma k * hB.eigenvalues k * sigma k) * Uᵀ := by
    have hAAt : A * Aᵀ = B := rfl
    calc W * Wᵀ = (Sinv * A) * (Aᵀ * Sinv) := by
          rw [Matrix.transpose_mul, hSinv_symm, Matrix.mul_assoc]
      _ = Sinv * (A * Aᵀ) * Sinv := by simp only [Matrix.mul_assoc]
      _ = Sinv * B * Sinv := by rw [hAAt]
      _ = (U * Matrix.diagonal sigma * (Uᵀ * U) * Matrix.diagonal hB.eigenvalues *
            (Uᵀ * U) * Matrix.diagonal sigma * Uᵀ) := by
          dsimp only [Sinv]
          conv_lhs => rw [hspec]
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal sigma * Matrix.diagonal hB.eigenvalues * Matrix.diagonal sigma) *
            Uᵀ := by
          rw [hUtU, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k => sigma k * hB.eigenvalues k * sigma k) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have hd_bound : ∀ k : m, 0 ≤ sigma k * hB.eigenvalues k * sigma k ∧
      sigma k * hB.eigenvalues k * sigma k ≤ 1 := by
    intro k
    dsimp only [sigma]
    by_cases h0 : hB.eigenvalues k = 0
    · simp [h0]
    · have hpos : 0 < hB.eigenvalues k := lt_of_le_of_ne (hB_nn k) (Ne.symm h0)
      have hsq_pos : 0 < Real.sqrt (hB.eigenvalues k) := Real.sqrt_pos.mpr hpos
      have heq : (Real.sqrt (hB.eigenvalues k))⁻¹ * hB.eigenvalues k *
          (Real.sqrt (hB.eigenvalues k))⁻¹ = 1 := by
        field_simp [hsq_pos.ne']
        rw [Real.sq_sqrt hpos.le]
      simp [h0, heq]
  have hWT_op : matOpNorm Wᵀ ≤ 1 := by
    refine matOpNorm_le_of_mulVec zero_le_one fun y => ?_
    let z : m → ℝ := Uᵀ *ᵥ y
    have hz_norm : vecNormSq z = vecNormSq y := by
      have hUTT : Uᵀᵀ * Uᵀ = 1 := by simpa only [Matrix.transpose_transpose] using hUUt
      exact vecNormSq_mulVec_of_ortho hUTT y
    have hWty_sq : vecNormSq (Wᵀ *ᵥ y) =
        ∑ k : m, (sigma k * hB.eigenvalues k * sigma k) * z k ^ 2 := by
      have h1 : vecNormSq (Wᵀ *ᵥ y) = y ⬝ᵥ ((W * Wᵀ) *ᵥ y) := by
        have := vecNormSq_mulVec Wᵀ y
        simpa only [Matrix.transpose_transpose] using this
      rw [h1, hWWt]
      calc y ⬝ᵥ ((U * Matrix.diagonal (fun k => sigma k * hB.eigenvalues k * sigma k) * Uᵀ) *ᵥ y)
          = y ⬝ᵥ (U *ᵥ (Matrix.diagonal (fun k => sigma k * hB.eigenvalues k * sigma k) *ᵥ z)) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (y ᵥ* U) ⬝ᵥ (Matrix.diagonal (fun k => sigma k * hB.eigenvalues k * sigma k) *ᵥ z) := by
              rw [Matrix.dotProduct_mulVec]
        _ = z ⬝ᵥ (Matrix.diagonal (fun k => sigma k * hB.eigenvalues k * sigma k) *ᵥ z) := by
              congr 1
              ext k
              simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, z]
              refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = ∑ k : m, (sigma k * hB.eigenvalues k * sigma k) * z k ^ 2 := by
              simp only [dotProduct, Matrix.mulVec_diagonal]
              refine Finset.sum_congr rfl fun k _ => by ring
    have hle_sq : vecNormSq (Wᵀ *ᵥ y) ≤ vecNormSq y := by
      rw [hWty_sq, ← hz_norm]
      dsimp only [vecNormSq]
      refine Finset.sum_le_sum fun k _ => ?_
      calc (sigma k * hB.eigenvalues k * sigma k) * z k ^ 2
          ≤ 1 * z k ^ 2 := mul_le_mul_of_nonneg_right (hd_bound k).2 (sq_nonneg _)
        _ = z k ^ 2 := one_mul _
    calc vecNorm (Wᵀ *ᵥ y) = Real.sqrt (vecNormSq (Wᵀ *ᵥ y)) := rfl
      _ ≤ Real.sqrt (vecNormSq y) := Real.sqrt_le_sqrt hle_sq
      _ = 1 * vecNorm y := by rw [one_mul, vecNorm]
  have hW_op : matOpNorm W ≤ 1 := by
    simpa only [matOpNorm_transpose] using hWT_op
  have hfrob : frobInner A W = ∑ k : m, Real.sqrt (hB.eigenvalues k) := by
    have htr : frobInner A W = (W * Aᵀ).trace := by
      dsimp only [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hWAt : W * Aᵀ = U * Matrix.diagonal (fun k => Real.sqrt (hB.eigenvalues k)) * Uᵀ := by
      have hAAt : A * Aᵀ = B := rfl
      calc W * Aᵀ = Sinv * (A * Aᵀ) := by simp only [W, Matrix.mul_assoc]
        _ = Sinv * B := by rw [hAAt]
        _ = U * Matrix.diagonal sigma * (Uᵀ * U) * Matrix.diagonal hB.eigenvalues * Uᵀ := by
            dsimp only [Sinv]
            conv_lhs => rw [hspec]
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal sigma * Matrix.diagonal hB.eigenvalues) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k => Real.sqrt (hB.eigenvalues k)) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            refine congrArg (fun M => U * M * Uᵀ) (congrArg Matrix.diagonal ?_)
            funext k
            dsimp only [sigma]
            by_cases h0 : hB.eigenvalues k = 0
            · simp [h0]
            · have hpos : 0 < hB.eigenvalues k := lt_of_le_of_ne (hB_nn k) (Ne.symm h0)
              have hsq_pos : 0 < Real.sqrt (hB.eigenvalues k) := Real.sqrt_pos.mpr hpos
              simp only [h0, ↓reduceIte]
              field_simp [hsq_pos.ne']
              rw [Real.sq_sqrt hpos.le]
    rw [htr, hWAt, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
      Matrix.trace_diagonal]
  exact ⟨W, hW_op, hfrob⟩

/-- **Schur / Trace-Norm Duality (`γ₂(M) ≥ ‖M ⊙ uvᵀ‖_tr`):**
For any real matrix `M : Matrix m n ℝ` and unit vectors `u, v`, the sum of singular values
(square roots of eigenvalues of `A * Aᵀ`) of `A := M ⊙ (uvᵀ)` is at most `gamma2Norm M`. -/
theorem sum_sqrt_mul_transpose_eigenvalues_hadamard_le_gamma2Norm
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n ℝ) {u : m → ℝ} {v : n → ℝ}
    (hu : vecNormSq u = 1) (hv : vecNormSq v = 1) :
    let A : Matrix m n ℝ := hadamardProd M (fun i j => u i * v j)
    ∑ k : m, Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues k) ≤
      gamma2Norm M := by
  intro A
  obtain ⟨W, hW_op, hfrob⟩ := spectral_polar_witness A
  have hinner : frobInner A W = u ⬝ᵥ (hadamardProd M W *ᵥ v) := by
    dsimp only [frobInner, hadamardProd, A, dotProduct, Matrix.mulVec]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← hfrob, hinner]
  calc u ⬝ᵥ (hadamardProd M W *ᵥ v)
      ≤ matOpNorm (hadamardProd M W) := dotProduct_mulVec_le_matOpNorm (hadamardProd M W) hu hv
    _ ≤ gamma2Norm M * matOpNorm W := matOpNorm_hadamardProd_le_gamma2Norm M W
    _ ≤ gamma2Norm M * 1 := mul_le_mul_of_nonneg_left hW_op (gamma2Norm_nonneg M)
    _ = gamma2Norm M := mul_one _

/-- **Property 2.3(5) (`‖M‖_tr ≤ √(mn) · γ₂(M)`):**
For any matrix `M : Matrix m n ℝ` on nonempty finite index types, the sum of singular values
of `M` is at most `Real.sqrt (card m * card n) * gamma2Norm M`. -/
theorem sum_sqrt_mul_transpose_eigenvalues_le_sqrt_mul_gamma2Norm
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Nonempty m] [Nonempty n] (M : Matrix m n ℝ) :
    ∑ k : m, Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues k) ≤
      Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) * gamma2Norm M := by
  obtain ⟨W, hW_op, hfrob⟩ := spectral_polar_witness M
  have hm_pos : (0 : ℝ) < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let u : m → ℝ := fun _ => 1 / Real.sqrt (Fintype.card m : ℝ)
  let v : n → ℝ := fun _ => 1 / Real.sqrt (Fintype.card n : ℝ)
  have hu : vecNormSq u = 1 := by
    dsimp only [vecNormSq, u]
    simp [Real.sq_sqrt hm_pos.le, hm_pos.ne']
  have hv : vecNormSq v = 1 := by
    dsimp only [vecNormSq, v]
    simp [Real.sq_sqrt hn_pos.le, hn_pos.ne']
  have hscale : frobInner M W =
      Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) *
        (u ⬝ᵥ (hadamardProd M W *ᵥ v)) := by
    rw [Real.sqrt_mul hm_pos.le]
    dsimp only [frobInner, dotProduct, Matrix.mulVec, hadamardProd, u, v]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsm : (Real.sqrt (Fintype.card m : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hsn : (Real.sqrt (Fintype.card n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [hsm, hsn]
  rw [← hfrob, hscale]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  calc u ⬝ᵥ (hadamardProd M W *ᵥ v)
      ≤ matOpNorm (hadamardProd M W) := dotProduct_mulVec_le_matOpNorm (hadamardProd M W) hu hv
    _ ≤ gamma2Norm M * matOpNorm W := matOpNorm_hadamardProd_le_gamma2Norm M W
    _ ≤ gamma2Norm M * 1 := mul_le_mul_of_nonneg_left hW_op (gamma2Norm_nonneg M)
    _ = gamma2Norm M := mul_one _

/-- The sum of eigenvalues of `M * Mᵀ` equals the squared Frobenius norm `∑ i j, M i j ^ 2`. -/
theorem sum_eigenvalues_mul_transpose_eq_frobNormSq
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] (M : Matrix m n ℝ) :
    ∑ k : m, (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues k =
      ∑ i : m, ∑ j : n, M i j ^ 2 := by
  have hB := Matrix.isHermitian_mul_conjTranspose_self M
  have htr : (M * Mᴴ).trace = ∑ k : m, hB.eigenvalues k := by
    simpa using hB.trace_eq_sum_eigenvalues
  rw [← htr]
  dsimp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [star_trivial, sq]

/- Sum of squared eigenvalues of any real Hermitian matrix `B` equals `(B * B).trace`. -/
private theorem sum_sq_eigenvalues_eq_trace_sq {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℝ} (hB : B.IsHermitian) :
    ∑ k : m, hB.eigenvalues k ^ 2 = (B * B).trace := by
  let U : Matrix m m ℝ := (hB.eigenvectorUnitary : Matrix m m ℝ)
  have hUtU : Uᵀ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.2
  have hUstar : star U = Uᵀ := rfl
  have hspec : B = U * Matrix.diagonal hB.eigenvalues * Uᵀ := by
    simpa [U, hUstar] using hB.spectral_theorem
  have hBB : B * B = U * Matrix.diagonal (fun k => hB.eigenvalues k ^ 2) * Uᵀ := by
    calc B * B = (U * Matrix.diagonal hB.eigenvalues * (Uᵀ * U) *
          Matrix.diagonal hB.eigenvalues * Uᵀ) := by
          conv_lhs => rw [hspec]
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal hB.eigenvalues * Matrix.diagonal hB.eigenvalues) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k => hB.eigenvalues k ^ 2) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          congr 1
          funext k
          ring
  rw [hBB, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul, Matrix.trace_diagonal]

/-- The sum of squared eigenvalues of `M * Mᵀ` equals `((Mᵀ * M) * (Mᵀ * M)).trace`
(which equals the Frobenius norm squared of `Mᵀ * M`). -/
theorem sum_sq_eigenvalues_mul_transpose_eq_fourthMoment
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] (M : Matrix m n ℝ) :
    ∑ k : m, (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues k ^ 2 =
      ((Mᵀ * M) * (Mᵀ * M)).trace := by
  let B : Matrix m m ℝ := M * Mᴴ
  have hB : B.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
  have htr_BB : ∑ k : m, hB.eigenvalues k ^ 2 = (B * B).trace := sum_sq_eigenvalues_eq_trace_sq hB
  have htr_comm : ((Mᵀ * M) * (Mᵀ * M)).trace = (B * B).trace := by
    have hBM : B = M * Mᵀ := rfl
    calc ((Mᵀ * M) * (Mᵀ * M)).trace
        = (Mᵀ * (M * Mᵀ * M)).trace := by simp only [Matrix.mul_assoc]
      _ = ((M * Mᵀ * M) * Mᵀ).trace := Matrix.trace_mul_comm _ _
      _ = ((M * Mᵀ) * (M * Mᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = (B * B).trace := by rw [← hBM]
  rw [htr_comm, ← htr_BB]

/-- The trace `((Mᵀ * M) * (Mᵀ * M)).trace` equals `∑ j, ∑ k, (Mᵀ * M) j k ^ 2`. -/
theorem fourthMoment_eq_sum_sq_gram {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ((Mᵀ * M) * (Mᵀ * M)).trace = ∑ j : n, ∑ k : n, (Mᵀ * M) j k ^ 2 := by
  dsimp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsymm : (Mᵀ * M) k j = (Mᵀ * M) j k := by
    dsimp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hsymm, sq]

/- Two Cauchy–Schwarz steps proving `(∑ x_i^2)^4 ≤ (∑ x_i)^2 * (∑ x_i^2) * (∑ x_i^4)` for `x_i ≥ 0`. -/
private theorem two_cauchy_schwarz_sqrt_cube {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, x i ^ 2) ^ 4 ≤
      (∑ i ∈ s, x i) ^ 2 * (∑ i ∈ s, x i ^ 2) * (∑ i ∈ s, x i ^ 4) := by
  have hcs1 : (∑ i ∈ s, x i ^ 2) ^ 2 ≤ (∑ i ∈ s, x i) * (∑ i ∈ s, x i ^ 3) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (x i))
      (fun i => x i * Real.sqrt (x i))
    have hL : ∑ i ∈ s, Real.sqrt (x i) * (x i * Real.sqrt (x i)) = ∑ i ∈ s, x i ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      calc Real.sqrt (x i) * (x i * Real.sqrt (x i))
          = x i * (Real.sqrt (x i) * Real.sqrt (x i)) := by ring
        _ = x i * x i := by rw [Real.mul_self_sqrt (hx i hi)]
        _ = x i ^ 2 := by ring
    have hR1 : ∑ i ∈ s, Real.sqrt (x i) ^ 2 = ∑ i ∈ s, x i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hx i hi)
    have hR2 : ∑ i ∈ s, (x i * Real.sqrt (x i)) ^ 2 = ∑ i ∈ s, x i ^ 3 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      calc (x i * Real.sqrt (x i)) ^ 2 = x i ^ 2 * Real.sqrt (x i) ^ 2 := by ring
        _ = x i ^ 2 * x i := by rw [Real.sq_sqrt (hx i hi)]
        _ = x i ^ 3 := by ring
    rwa [hL, hR1, hR2] at h
  have hcs2 : (∑ i ∈ s, x i ^ 3) ^ 2 ≤ (∑ i ∈ s, x i ^ 2) * (∑ i ∈ s, x i ^ 4) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => x i) (fun i => x i ^ 2)
    have hL : ∑ i ∈ s, x i * x i ^ 2 = ∑ i ∈ s, x i ^ 3 :=
      Finset.sum_congr rfl fun i _ => by ring
    have hR2 : ∑ i ∈ s, (x i ^ 2) ^ 2 = ∑ i ∈ s, x i ^ 4 :=
      Finset.sum_congr rfl fun i _ => by ring
    rwa [hL, hR2] at h
  have hcs1_sq : ((∑ i ∈ s, x i ^ 2) ^ 2) ^ 2 ≤
      ((∑ i ∈ s, x i) * (∑ i ∈ s, x i ^ 3)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) hcs1 2
  have hsum1_sq : 0 ≤ (∑ i ∈ s, x i) ^ 2 := sq_nonneg _
  calc (∑ i ∈ s, x i ^ 2) ^ 4 = ((∑ i ∈ s, x i ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ (∑ i ∈ s, x i) ^ 2 * (∑ i ∈ s, x i ^ 3) ^ 2 := by simpa [mul_pow] using hcs1_sq
    _ ≤ (∑ i ∈ s, x i) ^ 2 * ((∑ i ∈ s, x i ^ 2) * (∑ i ∈ s, x i ^ 4)) :=
        mul_le_mul_of_nonneg_left hcs2 hsum1_sq
    _ = (∑ i ∈ s, x i) ^ 2 * (∑ i ∈ s, x i ^ 2) * (∑ i ∈ s, x i ^ 4) := by ring

/-- **Lemma 4.6 (`‖M‖₄⁴ ≥ ‖M‖₂⁶ / (mn · γ₂(M)²)` for arbitrary rectangular `M ≠ 0`, `0` Black-Boxes):**
Proved directly from `Matrix.IsHermitian.eigenvalues` of `M * Mᵀ`, `two_cauchy_schwarz_sqrt_cube`,
and `sum_sqrt_mul_transpose_eigenvalues_le_sqrt_mul_gamma2Norm`. -/
theorem lemma4_6_fourth_moment_trace_lb {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty m] [Nonempty n] (M : Matrix m n ℝ) (hM : M ≠ 0) :
    ((∑ i : m, ∑ j : n, M i j ^ 2) ^ 3) /
        ((Fintype.card m : ℝ) * (Fintype.card n : ℝ) * gamma2Norm M ^ 2) ≤
      ((Mᵀ * M) * (Mᵀ * M)).trace := by
  let hB := Matrix.isHermitian_mul_conjTranspose_self M
  let x : m → ℝ := fun k => Real.sqrt (hB.eigenvalues k)
  have hx_nn : ∀ k : m, 0 ≤ x k := fun k => Real.sqrt_nonneg _
  have hB_nn : ∀ k : m, 0 ≤ hB.eigenvalues k :=
    fun k => Matrix.eigenvalues_self_mul_conjTranspose_nonneg M k
  have hsum2 : ∑ k : m, x k ^ 2 = ∑ i : m, ∑ j : n, M i j ^ 2 := by
    have heq : ∑ k : m, x k ^ 2 = ∑ k : m, hB.eigenvalues k :=
      Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hB_nn k)
    exact heq.trans (sum_eigenvalues_mul_transpose_eq_frobNormSq M)
  have hsum4 : ∑ k : m, x k ^ 4 = ((Mᵀ * M) * (Mᵀ * M)).trace := by
    have heq : ∑ k : m, x k ^ 4 = ∑ k : m, hB.eigenvalues k ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      calc x k ^ 4 = (x k ^ 2) ^ 2 := by ring
        _ = hB.eigenvalues k ^ 2 := by rw [Real.sq_sqrt (hB_nn k)]
    exact heq.trans (sum_sq_eigenvalues_mul_transpose_eq_fourthMoment M)
  have hsum2_pos : 0 < ∑ k : m, x k ^ 2 := by
    rw [hsum2]
    have hex : ∃ p : m × n, M p.1 p.2 ≠ 0 := by
      by_contra h
      push Not at h
      apply hM
      ext i j
      exact h (i, j)
    obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := hex
    have hp : 0 < M i₀ j₀ ^ 2 := sq_pos_of_ne_zero hij₀
    have hinner : M i₀ j₀ ^ 2 ≤ ∑ j : n, M i₀ j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (M i₀ j)) (Finset.mem_univ j₀)
    have houter : (∑ j : n, M i₀ j ^ 2) ≤ ∑ i : m, ∑ j : n, M i j ^ 2 :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (M i j))
        (Finset.mem_univ i₀)
    linarith
  have hcs := two_cauchy_schwarz_sqrt_cube Finset.univ x (fun k _ => hx_nn k)
  have hcubed : (∑ k : m, x k ^ 2) ^ 3 ≤ (∑ k : m, x k) ^ 2 * (∑ k : m, x k ^ 4) := by
    have hmul : (∑ k : m, x k ^ 2) * (∑ k : m, x k ^ 2) ^ 3 ≤
        (∑ k : m, x k ^ 2) * ((∑ k : m, x k) ^ 2 * (∑ k : m, x k ^ 4)) := by
      calc (∑ k : m, x k ^ 2) * (∑ k : m, x k ^ 2) ^ 3 = (∑ k : m, x k ^ 2) ^ 4 := by ring
        _ ≤ (∑ k : m, x k) ^ 2 * (∑ k : m, x k ^ 2) * (∑ k : m, x k ^ 4) := hcs
        _ = (∑ k : m, x k ^ 2) * ((∑ k : m, x k) ^ 2 * (∑ k : m, x k ^ 4)) := by ring
    exact le_of_mul_le_mul_left hmul hsum2_pos
  have htrace := sum_sqrt_mul_transpose_eigenvalues_le_sqrt_mul_gamma2Norm M
  have hsum1_pos : 0 < ∑ k : m, x k := by
    by_contra hle
    push Not at hle
    have h0 : ∑ k : m, x k = 0 := le_antisymm hle (Finset.sum_nonneg fun k _ => hx_nn k)
    have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hx_nn k).mp h0
    have hz : ∑ k : m, x k ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hx0 k hk, sq, mul_zero]
    linarith
  have hmn_pos : (0 : ℝ) < (Fintype.card m : ℝ) * (Fintype.card n : ℝ) := by
    have := Fintype.card_pos (α := m)
    have := Fintype.card_pos (α := n)
    positivity
  have hgam_pos : 0 < gamma2Norm M := by
    have hprod_pos : 0 < Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) * gamma2Norm M :=
      lt_of_lt_of_le hsum1_pos htrace
    exact (mul_pos_iff_of_pos_left (Real.sqrt_pos.mpr hmn_pos)).mp hprod_pos
  have hsq_trace : (∑ k : m, x k) ^ 2 ≤
      (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * gamma2Norm M ^ 2 := by
    have h2 := pow_le_pow_left₀ hsum1_pos.le htrace 2
    rw [mul_pow, Real.sq_sqrt hmn_pos.le] at h2
    exact h2
  have hden_pos : 0 < (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * gamma2Norm M ^ 2 := by
    positivity
  rw [div_le_iff₀ hden_pos, ← hsum2, ← hsum4]
  calc (∑ k : m, x k ^ 2) ^ 3 ≤ (∑ k : m, x k) ^ 2 * (∑ k : m, x k ^ 4) := hcubed
    _ ≤ ((Fintype.card m : ℝ) * (Fintype.card n : ℝ) * gamma2Norm M ^ 2) * (∑ k : m, x k ^ 4) :=
        mul_le_mul_of_nonneg_right hsq_trace (Finset.sum_nonneg fun k _ => by positivity)
    _ = (∑ k : m, x k ^ 4) * ((Fintype.card m : ℝ) * (Fintype.card n : ℝ) * gamma2Norm M ^ 2) := by
        ring

end TraceNormAndLemma46

/-! ## Section 3: `Claim 3.3` (`[TOMON25-E1]`), `Lemma 3.2` (`[TOMON25-E2]`), & `Theorem 1.4` -/

section Claim33Lemma32AndThm14

/- Common neighbor count of two rows `x, x'` in `N`. -/
private def commonRowCols {X Y : Type} [Fintype Y] (N : X → Y → Bool) (x x' : X) : ℕ :=
  (Finset.univ.filter fun y : Y => N x y = true ∧ N x' y = true).card

private theorem commonRowCols_self {X Y : Type} [Fintype Y] (N : X → Y → Bool) (x : X) :
    commonRowCols N x x = boolRowDeg N x := by
  dsimp only [commonRowCols, boolRowDeg]
  congr 1; ext y; simp

private theorem commonRowCols_le_one_of_c4free {X Y : Type} [Fintype Y] {N : X → Y → Bool}
    (hc4 : IsFourCycleFree N) {x x' : X} (hne : x ≠ x') :
    commonRowCols N x x' ≤ 1 := by
  dsimp only [commonRowCols]
  rw [Finset.card_le_one]
  intro y₁ hy₁ y₂ hy₂
  rw [Finset.mem_filter] at hy₁ hy₂
  by_contra hyne
  exact hc4 x x' y₁ y₂ hne hyne ⟨hy₁.2.1, hy₂.2.1, hy₁.2.2, hy₂.2.2⟩

private noncomputable def hadamardGramVec {X Y : Type} [Fintype X] [Fintype Y]
    (N : X → Y → Bool) (x : X) : ℝ :=
  Real.sqrt ((boolRowDeg N x : ℝ) / (boolNNZ N : ℝ))

private noncomputable def uniformColVec {Y : Type} [Fintype Y] : Y → ℝ :=
  fun _ => 1 / Real.sqrt (Fintype.card Y : ℝ)

private noncomputable def bucketRows {X Y : Type} [Fintype X] [Fintype Y]
    (N : X → Y → Bool) (t : Fin (Nat.log 3 (Fintype.card Y) + 1)) : Finset X :=
  Finset.univ.filter fun x : X =>
    3 ^ t.val ≤ boolRowDeg N x ∧ boolRowDeg N x < 3 ^ (t.val + 1)

private theorem hadamardGramVec_normSq {X Y : Type} [Fintype X] [Fintype Y]
    (N : X → Y → Bool) (hf_pos : 0 < boolNNZ N) :
    vecNormSq (hadamardGramVec N) = 1 := by
  dsimp only [vecNormSq, hadamardGramVec]
  have hf_r : (0 : ℝ) < (boolNNZ N : ℝ) := Nat.cast_pos.mpr hf_pos
  have hterm : ∀ x : X,
      Real.sqrt ((boolRowDeg N x : ℝ) / (boolNNZ N : ℝ)) ^ 2 =
        (boolRowDeg N x : ℝ) / (boolNNZ N : ℝ) := fun x =>
    Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hf_r.le)
  simp_rw [hterm, ← Finset.sum_div]
  have hsum := Tomon25BlockyDegeneracyCore.boolNNZ_eq_sum_rowDeg N
  have hsum_r : (∑ x : X, (boolRowDeg N x : ℝ)) = (boolNNZ N : ℝ) := by
    exact_mod_cast hsum.symm
  rw [hsum_r, div_self hf_r.ne']

private theorem uniformColVec_normSq {Y : Type} [Fintype Y] [Nonempty Y] :
    vecNormSq (uniformColVec (Y := Y)) = 1 := by
  dsimp only [vecNormSq, uniformColVec]
  have hn_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp [Real.sq_sqrt hn_pos.le, hn_pos.ne']

private theorem gram_entry_eq {X Y : Type} [Fintype X] [Fintype Y]
    (N : X → Y → Bool) (hf_pos : 0 < boolNNZ N) [Nonempty Y] (x x' : X) :
    let A : Matrix X Y ℝ := hadamardProd (boolMat N)
      (fun r c => hadamardGramVec N r * uniformColVec c)
    (A * Aᴴ) x x' = (commonRowCols N x x' : ℝ) *
      (Real.sqrt ((boolRowDeg N x : ℝ) * (boolRowDeg N x' : ℝ)) /
        ((boolNNZ N : ℝ) * (Fintype.card Y : ℝ))) := by
  intro A
  have hf_r : (0 : ℝ) < (boolNNZ N : ℝ) := Nat.cast_pos.mpr hf_pos
  have hn_r : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hfactor : ∀ y : Y,
      ((if N x y = true then (1 : ℝ) else 0) *
          (Real.sqrt ((boolRowDeg N x : ℝ) / (boolNNZ N : ℝ)) *
            (1 / Real.sqrt (Fintype.card Y : ℝ)))) *
        ((if N x' y = true then (1 : ℝ) else 0) *
          (Real.sqrt ((boolRowDeg N x' : ℝ) / (boolNNZ N : ℝ)) *
            (1 / Real.sqrt (Fintype.card Y : ℝ)))) =
      (if N x y = true ∧ N x' y = true then (1 : ℝ) else 0) *
        (Real.sqrt ((boolRowDeg N x : ℝ) * (boolRowDeg N x' : ℝ)) /
          ((boolNNZ N : ℝ) * (Fintype.card Y : ℝ))) := by
    intro y
    have hsqrt_u : Real.sqrt ((boolRowDeg N x : ℝ) / (boolNNZ N : ℝ)) *
        Real.sqrt ((boolRowDeg N x' : ℝ) / (boolNNZ N : ℝ)) =
        Real.sqrt ((boolRowDeg N x : ℝ) * (boolRowDeg N x' : ℝ)) / (boolNNZ N : ℝ) := by
      rw [← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) hf_r.le)]
      have heq : ((boolRowDeg N x : ℝ) / (boolNNZ N : ℝ)) *
          ((boolRowDeg N x' : ℝ) / (boolNNZ N : ℝ)) =
          ((boolRowDeg N x : ℝ) * (boolRowDeg N x' : ℝ)) / ((boolNNZ N : ℝ) ^ 2) := by ring
      rw [heq, Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
        Real.sqrt_sq hf_r.le]
    have hsqrt_v : (1 / Real.sqrt (Fintype.card Y : ℝ)) * (1 / Real.sqrt (Fintype.card Y : ℝ)) =
        1 / (Fintype.card Y : ℝ) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hn_r.le]
    by_cases hx1 : N x y = true <;> by_cases hx2 : N x' y = true
    · simp only [hx1, hx2, ↓reduceIte, one_mul, and_self]
      calc (Real.sqrt ((boolRowDeg N x : ℝ) / (boolNNZ N : ℝ)) *
              (1 / Real.sqrt (Fintype.card Y : ℝ))) *
            (Real.sqrt ((boolRowDeg N x' : ℝ) / (boolNNZ N : ℝ)) *
              (1 / Real.sqrt (Fintype.card Y : ℝ)))
          = (Real.sqrt ((boolRowDeg N x : ℝ) / (boolNNZ N : ℝ)) *
              Real.sqrt ((boolRowDeg N x' : ℝ) / (boolNNZ N : ℝ))) *
            ((1 / Real.sqrt (Fintype.card Y : ℝ)) * (1 / Real.sqrt (Fintype.card Y : ℝ))) := by
              ring
        _ = (Real.sqrt ((boolRowDeg N x : ℝ) * (boolRowDeg N x' : ℝ)) / (boolNNZ N : ℝ)) *
              (1 / (Fintype.card Y : ℝ)) := by rw [hsqrt_u, hsqrt_v]
        _ = Real.sqrt ((boolRowDeg N x : ℝ) * (boolRowDeg N x' : ℝ)) /
              ((boolNNZ N : ℝ) * (Fintype.card Y : ℝ)) := by ring
    · simp [hx1, hx2]
    · simp [hx1, hx2]
    · simp [hx1, hx2]
  have hsum_eq : (A * Aᴴ) x x' =
      (∑ y : Y, (if N x y = true ∧ N x' y = true then (1 : ℝ) else 0)) *
        (Real.sqrt ((boolRowDeg N x : ℝ) * (boolRowDeg N x' : ℝ)) /
          ((boolNNZ N : ℝ) * (Fintype.card Y : ℝ))) := by
    dsimp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, A, hadamardProd,
      boolMat, hadamardGramVec, uniformColVec]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => hfactor y
  rw [hsum_eq]
  congr 1
  dsimp only [commonRowCols]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **`[TOMON25-E1]` Arithmetic Verification Witness:**
Tomon's draft used `d₀ ≤ 4 D`, `1000 s D⁴ / (fn)²`, and threshold constant `C = 2000`.
When `d₀ = 6` and `t = 1` (`D = 1`), rows with `3 = d₀ / 2 ≤ d_i ≤ 3 D = 3` are valid in `I_t`,
giving `e(H[I_t]) ≤ 54 D² s` and `‖B_t‖₂² ≤ 1053 s D⁴ / (fn)²`, where `1053 / 2000 > 1 / 2`
while the repaired constant `C = 2200` restores `1053 / 2200 ≤ 1 / 2` and `1 - 1053/2200 - 1/4 ≥ 1/4`. -/
theorem tomon25_e1_c2000_vs_c2200_check :
    (81 + 18 * 54 : ℕ) = 1053 ∧
    ((1 : ℚ) / 2 < (1053 : ℚ) / 2000) ∧
    ((1053 : ℚ) / 2200 ≤ 1 / 2) ∧
    ((1 : ℚ) / 4 ≤ 1 - 1053 / 2200 - 1 / 4) := by
  norm_num

/-- **Claim 3.3 (`[TOMON25-E1]` Corrected Bucket Eigenvalue Count):**
Let `N : X → Y → Bool` be a `C₄`-free matrix with average degree `d₀ > 0`, row degrees
`≥ d₀ / 2`, and column degrees `≤ 6 d₀`. For every bucket `t`, at least `|I_t| / 8800` eigenvalues
of `B = A Aᵀ` are at least `3^{2t} / (4 f n)`. -/
theorem claim3_3_bucket_eigenvalue_count {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    {N : X → Y → Bool} (hc4 : IsFourCycleFree N) {d₀ : ℝ} (hd0_pos : 0 < d₀)
    (hrow_min : ∀ x : X, d₀ / 2 ≤ (boolRowDeg N x : ℝ))
    (hcol_max : ∀ y : Y, (boolColDeg N y : ℝ) ≤ 6 * d₀)
    (hf_pos : 0 < boolNNZ N)
    (t : Fin (Nat.log 3 (Fintype.card Y) + 1)) :
    let A : Matrix X Y ℝ := hadamardProd (boolMat N)
      (fun r c => hadamardGramVec N r * uniformColVec c)
    let hB := Matrix.isHermitian_mul_conjTranspose_self A
    ((bucketRows N t).card : ℝ) / 8800 ≤
      ((Finset.univ.filter fun k : X =>
        (3 : ℝ) ^ (2 * t.val) / (4 * (boolNNZ N : ℝ) * (Fintype.card Y : ℝ)) ≤
          hB.eigenvalues k).card : ℝ) := by
  intro A hB
  let S : Finset X := bucketRows N t
  let D : ℝ := (3 : ℝ) ^ t.val
  let f : ℝ := (boolNNZ N : ℝ)
  let n : ℝ := (Fintype.card Y : ℝ)
  have hf_r : 0 < f := Nat.cast_pos.mpr hf_pos
  have hn_r : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hD_pos : 0 < D := by positivity
  by_cases hs0 : S.card = 0
  · simp [S, hs0]
  have hs_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
  let Sub := {x : X // x ∈ S}
  let AS : Matrix Sub Y ℝ := A.submatrix Subtype.val id
  let Bt : Matrix Sub Sub ℝ := (A * Aᴴ).submatrix Subtype.val Subtype.val
  have hBt_eq : Bt = AS * ASᴴ := by
    ext i j
    simp [Bt, AS, Matrix.mul_apply]
  have hBt : Bt.IsHermitian := isHermitian_submatrix_symm hB Subtype.val
  have hBt_nn : ∀ k : Sub, 0 ≤ hBt.eigenvalues k := by
    intro k
    have h1 := Matrix.eigenvalues_self_mul_conjTranspose_nonneg AS k
    have hheq : (Matrix.isHermitian_mul_conjTranspose_self AS).eigenvalues =
        hBt.eigenvalues := by
      rw [Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff, hBt_eq]
    rw [← hheq]
    exact h1
  have hrow_in_S : ∀ x ∈ S, D ≤ (boolRowDeg N x : ℝ) ∧ (boolRowDeg N x : ℝ) ≤ 3 * D := by
    intro x hx
    have hmem := (Finset.mem_filter.mp hx).2
    constructor
    · dsimp only [D]; exact_mod_cast hmem.1
    · have hlt : boolRowDeg N x < 3 ^ (t.val + 1) := hmem.2
      have hle_nat : (boolRowDeg N x : ℝ) ≤ ((3 ^ (t.val + 1) : ℕ) : ℝ) := by
        exact_mod_cast hlt.le
      have hpow : ((3 ^ (t.val + 1) : ℕ) : ℝ) = 3 * D := by
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ']
      exact hle_nat.trans_eq hpow
  have hd0_le_6D : d₀ ≤ 6 * D := by
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hs0)
    have hr := hrow_min x₀
    have h3D := (hrow_in_S x₀ hx₀).2
    linarith
  let base : ℝ := D ^ 2 / (f * n)
  have hbase_pos : 0 < base := by positivity
  have htrace_ge : (S.card : ℝ) * base ≤ ∑ k : Sub, hBt.eigenvalues k := by
    have htr_eig : (∑ k : Sub, hBt.eigenvalues k) = Bt.trace := by
      simpa using hBt.trace_eq_sum_eigenvalues.symm
    rw [htr_eig]
    dsimp only [Matrix.trace, Matrix.diag, Bt, Matrix.submatrix_apply]
    rw [Finset.univ_eq_attach, Finset.sum_attach S (fun x => (A * Aᴴ) x x)]
    have hterm : ∀ x ∈ S, base ≤ (A * Aᴴ) x x := by
      intro x hx
      rw [gram_entry_eq N hf_pos x x, commonRowCols_self]
      have hsq : Real.sqrt ((boolRowDeg N x : ℝ) * (boolRowDeg N x : ℝ)) = (boolRowDeg N x : ℝ) :=
        Real.sqrt_mul_self (Nat.cast_nonneg _)
      rw [hsq]
      dsimp only [base, f, n]
      have hle := (hrow_in_S x hx).1
      have hsq_le : D ^ 2 ≤ (boolRowDeg N x : ℝ) ^ 2 := by nlinarith [hD_pos]
      calc D ^ 2 / ((boolNNZ N : ℝ) * (Fintype.card Y : ℝ))
          ≤ (boolRowDeg N x : ℝ) ^ 2 / ((boolNNZ N : ℝ) * (Fintype.card Y : ℝ)) :=
            div_le_div_of_nonneg_right hsq_le (by positivity)
        _ = (boolRowDeg N x : ℝ) * ((boolRowDeg N x : ℝ) /
              ((boolNNZ N : ℝ) * (Fintype.card Y : ℝ))) := by ring
    calc (S.card : ℝ) * base = ∑ _x ∈ S, base := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, (A * Aᴴ) x x := Finset.sum_le_sum hterm
  have hfrob_sq : ∑ k : Sub, hBt.eigenvalues k ^ 2 ≤ 1053 * (S.card : ℝ) * base ^ 2 := by
    have hBt_sq_eq : ∑ k : Sub, hBt.eigenvalues k ^ 2 =
        ∑ x ∈ S, ∑ x' ∈ S, (A * Aᴴ) x x' ^ 2 := by
      have hBBt : (Bt * Bt).trace = ∑ k : Sub, hBt.eigenvalues k ^ 2 :=
        (sum_sq_eigenvalues_eq_trace_sq hBt).symm
      have hBt_symm : ∀ p q : Sub, Bt q p = Bt p q := fun p q => by
        simpa only [Matrix.conjTranspose_apply, star_trivial] using hBt.apply p q
      have htr_sum : (Bt * Bt).trace = ∑ p : Sub, ∑ q : Sub, Bt p q ^ 2 := by
        dsimp only [Matrix.trace, Matrix.diag]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hBt_symm p q, sq]
      rw [← hBBt, htr_sum]
      refine Finset.sum_bij (fun (p : Sub) _ => p.1) (fun p _ => p.2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩) (fun p _ => ?_)
      exact Finset.sum_bij (fun (q : Sub) _ => q.1) (fun q _ => q.2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x' hx' => ⟨⟨x', hx'⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    rw [hBt_sq_eq]
    have hsplit : ∑ x ∈ S, ∑ x' ∈ S, (A * Aᴴ) x x' ^ 2 =
        (∑ x ∈ S, (A * Aᴴ) x x ^ 2) +
        (∑ x ∈ S, ∑ x' ∈ S.erase x, (A * Aᴴ) x x' ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.add_sum_erase S (fun x' => (A * Aᴴ) x x' ^ 2) hx]
    have hdiag_le : ∑ x ∈ S, (A * Aᴴ) x x ^ 2 ≤ 81 * (S.card : ℝ) * base ^ 2 := by
      have hterm : ∀ x ∈ S, (A * Aᴴ) x x ^ 2 ≤ 81 * base ^ 2 := by
        intro x hx
        rw [gram_entry_eq N hf_pos x x, commonRowCols_self]
        have hsq : Real.sqrt ((boolRowDeg N x : ℝ) * (boolRowDeg N x : ℝ)) =
            (boolRowDeg N x : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg _)
        rw [hsq]
        have h3D := (hrow_in_S x hx).2
        have hdx_nn : 0 ≤ (boolRowDeg N x : ℝ) := Nat.cast_nonneg _
        have h4 : (boolRowDeg N x : ℝ) ^ 4 ≤ (3 * D) ^ 4 := by
          have : (boolRowDeg N x : ℝ) ^ 2 ≤ (3 * D) ^ 2 := by nlinarith
          nlinarith
        dsimp only [base, f, n]
        calc ((boolRowDeg N x : ℝ) * ((boolRowDeg N x : ℝ) /
                ((boolNNZ N : ℝ) * (Fintype.card Y : ℝ)))) ^ 2
            = (boolRowDeg N x : ℝ) ^ 4 / ((boolNNZ N : ℝ) * (Fintype.card Y : ℝ)) ^ 2 := by
                ring
          _ ≤ (3 * D) ^ 4 / ((boolNNZ N : ℝ) * (Fintype.card Y : ℝ)) ^ 2 :=
              div_le_div_of_nonneg_right h4 (by positivity)
          _ = 81 * (D ^ 2 / ((boolNNZ N : ℝ) * (Fintype.card Y : ℝ))) ^ 2 := by ring
      calc ∑ x ∈ S, (A * Aᴴ) x x ^ 2 ≤ ∑ _x ∈ S, (81 * base ^ 2) := Finset.sum_le_sum hterm
        _ = 81 * (S.card : ℝ) * base ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hoff_pairs :
        (∑ x ∈ S, ∑ x' ∈ S.erase x, (commonRowCols N x x' : ℝ)) ≤ 108 * D ^ 2 * (S.card : ℝ) := by
      have hper : ∀ x ∈ S,
          ∑ x' ∈ S.erase x, (commonRowCols N x x' : ℝ) ≤ 108 * D ^ 2 := by
        intro x hx
        have hrow_x := (hrow_in_S x hx).2
        have heq_swap : ∑ x' ∈ S.erase x, (commonRowCols N x x' : ℝ) =
            ∑ y ∈ Finset.univ.filter (fun y : Y => N x y = true),
              ∑ x' ∈ S.erase x, (if N x' y = true then (1 : ℝ) else 0) := by
          have h1 : ∀ x' ∈ S.erase x,
              (commonRowCols N x x' : ℝ) =
                ∑ y ∈ Finset.univ.filter (fun y : Y => N x y = true),
                  (if N x' y = true then (1 : ℝ) else 0) := by
            intro x' _
            dsimp only [commonRowCols]
            have hfilt : (Finset.univ.filter fun y : Y => N x y = true ∧ N x' y = true) =
                (Finset.univ.filter fun y : Y => N x y = true).filter (fun y => N x' y = true) := by
              ext y; simp [Finset.mem_filter]
            rw [hfilt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        rw [heq_swap]
        have hcol_le : ∀ y ∈ Finset.univ.filter (fun y : Y => N x y = true),
            ∑ x' ∈ S.erase x, (if N x' y = true then (1 : ℝ) else 0) ≤ 6 * d₀ := by
          intro y _
          have hs_le : ∑ x' ∈ S.erase x, (if N x' y = true then (1 : ℝ) else 0) ≤
              (boolColDeg N y : ℝ) := by
            have hsum_le : ∑ x' ∈ S.erase x, (if N x' y = true then (1 : ℝ) else 0) ≤
                ∑ x' : X, (if N x' y = true then (1 : ℝ) else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
                split_ifs <;> norm_num
            have heq_deg : ∑ x' : X, (if N x' y = true then (1 : ℝ) else 0) =
                (boolColDeg N y : ℝ) := by
              dsimp only [boolColDeg]
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            linarith
          exact hs_le.trans (hcol_max y)
        calc ∑ y ∈ Finset.univ.filter (fun y : Y => N x y = true),
                ∑ x' ∈ S.erase x, (if N x' y = true then (1 : ℝ) else 0)
            ≤ ∑ _y ∈ Finset.univ.filter (fun y : Y => N x y = true), (6 * d₀) :=
              Finset.sum_le_sum hcol_le
          _ = (boolRowDeg N x : ℝ) * (6 * d₀) := by
              rw [Finset.sum_const, nsmul_eq_mul]; rfl
          _ ≤ (3 * D) * (6 * (6 * D)) := by
              refine mul_le_mul hrow_x (by linarith [hd0_le_6D]) (by positivity) (by positivity)
          _ = 108 * D ^ 2 := by ring
      calc ∑ x ∈ S, ∑ x' ∈ S.erase x, (commonRowCols N x x' : ℝ)
          ≤ ∑ _x ∈ S, (108 * D ^ 2) := Finset.sum_le_sum hper
        _ = 108 * D ^ 2 * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hoff_le : ∑ x ∈ S, ∑ x' ∈ S.erase x, (A * Aᴴ) x x' ^ 2 ≤
        972 * (S.card : ℝ) * base ^ 2 := by
      have hterm : ∀ x ∈ S, ∀ x' ∈ S.erase x,
          (A * Aᴴ) x x' ^ 2 ≤ 9 * D ^ 2 / (f * n) ^ 2 * (commonRowCols N x x' : ℝ) := by
        intro x hx x' hx'
        have hne : x ≠ x' := (Finset.mem_erase.mp hx').1.symm
        have hx'S : x' ∈ S := (Finset.mem_erase.mp hx').2
        rw [gram_entry_eq N hf_pos x x']
        have hcomm_le1 := commonRowCols_le_one_of_c4free hc4 hne
        have hcomm_sq : (commonRowCols N x x' : ℝ) ^ 2 = (commonRowCols N x x' : ℝ) := by
          have : commonRowCols N x x' = 0 ∨ commonRowCols N x x' = 1 := by omega
          rcases this with h | h <;> simp [h]
        have hprod_le : (boolRowDeg N x : ℝ) * (boolRowDeg N x' : ℝ) ≤ 9 * D ^ 2 := by
          have h1 := (hrow_in_S x hx).2
          have h2 := (hrow_in_S x' hx'S).2
          calc (boolRowDeg N x : ℝ) * (boolRowDeg N x' : ℝ) ≤ (3 * D) * (3 * D) :=
                mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
            _ = 9 * D ^ 2 := by ring
        have hsq_eq : ((commonRowCols N x x' : ℝ) *
              (Real.sqrt ((boolRowDeg N x : ℝ) * (boolRowDeg N x' : ℝ)) /
                ((boolNNZ N : ℝ) * (Fintype.card Y : ℝ)))) ^ 2 =
            (commonRowCols N x x' : ℝ) * ((boolRowDeg N x : ℝ) * (boolRowDeg N x' : ℝ)) /
              (f * n) ^ 2 := by
          rw [mul_pow, hcomm_sq, div_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
          dsimp only [f, n]
          ring
        rw [hsq_eq]
        calc (commonRowCols N x x' : ℝ) * ((boolRowDeg N x : ℝ) * (boolRowDeg N x' : ℝ)) / (f * n) ^ 2
            ≤ (commonRowCols N x x' : ℝ) * (9 * D ^ 2) / (f * n) ^ 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)) (by positivity)
          _ = 9 * D ^ 2 / (f * n) ^ 2 * (commonRowCols N x x' : ℝ) := by ring
      calc ∑ x ∈ S, ∑ x' ∈ S.erase x, (A * Aᴴ) x x' ^ 2
          ≤ ∑ x ∈ S, ∑ x' ∈ S.erase x, 9 * D ^ 2 / (f * n) ^ 2 * (commonRowCols N x x' : ℝ) :=
            Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun x' hx' => hterm x hx x' hx'
        _ = 9 * D ^ 2 / (f * n) ^ 2 * ∑ x ∈ S, ∑ x' ∈ S.erase x, (commonRowCols N x x' : ℝ) := by
            simp_rw [← Finset.mul_sum]
        _ ≤ 9 * D ^ 2 / (f * n) ^ 2 * (108 * D ^ 2 * (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hoff_pairs (by positivity)
        _ = 972 * (S.card : ℝ) * base ^ 2 := by
            dsimp only [base]; ring
    rw [hsplit]
    linarith
  let thresh : ℝ := base / 4
  let cap : ℝ := 2200 * base
  let T_high : Finset Sub := Finset.univ.filter fun k => cap ≤ hBt.eigenvalues k
  let T_mid : Finset Sub := Finset.univ.filter fun k => thresh ≤ hBt.eigenvalues k ∧ hBt.eigenvalues k < cap
  let T_low : Finset Sub := Finset.univ.filter fun k => hBt.eigenvalues k < thresh
  have hsum_split : ∑ k : Sub, hBt.eigenvalues k =
      (∑ k ∈ T_high, hBt.eigenvalues k) + (∑ k ∈ T_mid, hBt.eigenvalues k) +
      (∑ k ∈ T_low, hBt.eigenvalues k) := by
    have hdisj_hm : Disjoint T_high T_mid := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_filter] at hk1 hk2
      linarith [hk1.2, hk2.2.2]
    have hdisj_hl : Disjoint (T_high ∪ T_mid) T_low := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hk1
      rw [Finset.mem_filter] at hk2
      have hth : thresh ≤ cap := by dsimp only [thresh, cap]; linarith
      rcases hk1 with hk1 | hk1 <;> linarith [hk1.2, hk2.2]
    have hunion : T_high ∪ T_mid ∪ T_low = Finset.univ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        T_high, T_mid, T_low]
      by_cases h1 : cap ≤ hBt.eigenvalues k
      · exact Or.inl (Or.inl h1)
      · push Not at h1
        by_cases h2 : thresh ≤ hBt.eigenvalues k
        · exact Or.inl (Or.inr ⟨h2, h1⟩)
        · push Not at h2
          exact Or.inr h2
    rw [← Finset.sum_union hdisj_hm, ← Finset.sum_union hdisj_hl, hunion]
  have hhigh_sum : ∑ k ∈ T_high, hBt.eigenvalues k ≤ (1053 / 2200 : ℝ) * (S.card : ℝ) * base := by
    have hcard_cap : (T_high.card : ℝ) * cap ^ 2 ≤ 1053 * (S.card : ℝ) * base ^ 2 := by
      calc (T_high.card : ℝ) * cap ^ 2 = ∑ _k ∈ T_high, cap ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ T_high, hBt.eigenvalues k ^ 2 := Finset.sum_le_sum fun k hk => by
            have hk' : cap ≤ hBt.eigenvalues k := (Finset.mem_filter.mp hk).2
            exact pow_le_pow_left₀ (by dsimp only [cap]; positivity) hk' 2
        _ ≤ ∑ k : Sub, hBt.eigenvalues k ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _
        _ ≤ 1053 * (S.card : ℝ) * base ^ 2 := hfrob_sq
    have hcs_high := Finset.sum_mul_sq_le_sq_mul_sq T_high (fun _ => (1 : ℝ)) hBt.eigenvalues
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs_high
    have hsq_le : ((∑ k ∈ T_high, hBt.eigenvalues k) * cap) ^ 2 ≤
        (1053 * (S.card : ℝ) * base ^ 2) ^ 2 := by
      have hsq_k : ∑ k ∈ T_high, hBt.eigenvalues k ^ 2 ≤ 1053 * (S.card : ℝ) * base ^ 2 :=
        (Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _).trans hfrob_sq
      calc ((∑ k ∈ T_high, hBt.eigenvalues k) * cap) ^ 2
          = (∑ k ∈ T_high, hBt.eigenvalues k) ^ 2 * cap ^ 2 := by ring
        _ ≤ ((T_high.card : ℝ) * ∑ k ∈ T_high, hBt.eigenvalues k ^ 2) * cap ^ 2 :=
            mul_le_mul_of_nonneg_right hcs_high (sq_nonneg _)
        _ = ((T_high.card : ℝ) * cap ^ 2) * ∑ k ∈ T_high, hBt.eigenvalues k ^ 2 := by ring
        _ ≤ (1053 * (S.card : ℝ) * base ^ 2) * (1053 * (S.card : ℝ) * base ^ 2) :=
            mul_le_mul hcard_cap hsq_k (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (by positivity)
        _ = (1053 * (S.card : ℝ) * base ^ 2) ^ 2 := by ring
    have hmul_le : (∑ k ∈ T_high, hBt.eigenvalues k) * cap ≤ 1053 * (S.card : ℝ) * base ^ 2 := by
      have hpos_r : 0 ≤ 1053 * (S.card : ℝ) * base ^ 2 := by positivity
      have := le_of_sq_le_sq hsq_le hpos_r
      exact this
    have hcap_pos : 0 < cap := by dsimp only [cap]; positivity
    calc ∑ k ∈ T_high, hBt.eigenvalues k ≤ 1053 * (S.card : ℝ) * base ^ 2 / cap :=
          (le_div_iff₀ hcap_pos).mpr hmul_le
      _ = (1053 / 2200 : ℝ) * (S.card : ℝ) * base := by
          dsimp only [cap]
          field_simp [hbase_pos.ne']
  have hlow_sum : ∑ k ∈ T_low, hBt.eigenvalues k ≤ (1 / 4 : ℝ) * (S.card : ℝ) * base := by
    have hcard_le : (T_low.card : ℝ) ≤ (S.card : ℝ) := by
      have hc : T_low.card ≤ Fintype.card Sub := Finset.card_le_univ T_low
      have hcs : Fintype.card Sub = S.card := Fintype.card_coe S
      exact_mod_cast hc.trans_eq hcs
    calc ∑ k ∈ T_low, hBt.eigenvalues k ≤ ∑ _k ∈ T_low, thresh :=
          Finset.sum_le_sum fun k hk => (Finset.mem_filter.mp hk).2.le
      _ = (T_low.card : ℝ) * thresh := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * thresh := mul_le_mul_of_nonneg_right hcard_le (by dsimp only [thresh]; positivity)
      _ = (1 / 4 : ℝ) * (S.card : ℝ) * base := by dsimp only [thresh]; ring
  have hmid_sum : ∑ k ∈ T_mid, hBt.eigenvalues k ≤ (T_mid.card : ℝ) * cap := by
    calc ∑ k ∈ T_mid, hBt.eigenvalues k ≤ ∑ _k ∈ T_mid, cap :=
          Finset.sum_le_sum fun k hk => (Finset.mem_filter.mp hk).2.2.le
      _ = (T_mid.card : ℝ) * cap := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmid_card : (S.card : ℝ) / 8800 ≤ (T_mid.card : ℝ) := by
    have hcomb_mul : (S.card : ℝ) * base ≤
        ((1053 / 2200 : ℝ) * (S.card : ℝ) + (T_mid.card : ℝ) * 2200 +
          (1 / 4 : ℝ) * (S.card : ℝ)) * base := by
      have hcomb : (S.card : ℝ) * base ≤
          (1053 / 2200 : ℝ) * (S.card : ℝ) * base + (T_mid.card : ℝ) * cap +
          (1 / 4 : ℝ) * (S.card : ℝ) * base := by linarith
      refine hcomb.trans_eq ?_
      dsimp only [cap]
      ring
    have hcomb_lin := le_of_mul_le_mul_right hcomb_mul hbase_pos
    linarith
  have hsub_ge : T_mid ⊆ Finset.univ.filter fun k : Sub => thresh ≤ hBt.eigenvalues k :=
    fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2.1⟩
  have hBt_ge : (S.card : ℝ) / 8800 ≤
      ((Finset.univ.filter fun k : Sub => thresh ≤ hBt.eigenvalues k).card : ℝ) :=
    hmid_card.trans (by exact_mod_cast Finset.card_le_card hsub_ge)
  have hinterl := cauchy_interlacing_card_ge hB S thresh
  have hinterl_r : ((Finset.univ.filter fun k : Sub => thresh ≤ hBt.eigenvalues k).card : ℝ) ≤
      ((Finset.univ.filter fun k : X => thresh ≤ hB.eigenvalues k).card : ℝ) := by
    exact_mod_cast hinterl
  have hthresh_eq : thresh =
      (3 : ℝ) ^ (2 * t.val) / (4 * (boolNNZ N : ℝ) * (Fintype.card Y : ℝ)) := by
    dsimp only [thresh, base, D, f, n]
    have hpow : ((3 : ℝ) ^ t.val) ^ 2 = (3 : ℝ) ^ (2 * t.val) := by
      rw [← pow_mul, mul_comm]
    rw [hpow]
    ring
  rw [← hthresh_eq]
  exact hBt_ge.trans hinterl_r

/-- **`[TOMON25-E2]` Exact Prefix-Cutoff Abel Summation & Eigenvalue Telescoping:**
Corrects Tomon's misprint (`- c |I_2|` and dropped `c` factor after factoring) by using uniform
cutoff scale `c_t = m_t = |I_t| / 8800` inside `L_t = ∑_{j > t} m_j`, proving:
1. Exact Abel summation identity
   `∑ t, a_t (m_t - L_t) = ∑ j, m_j (a_j - ∑_{t < j} a_t)` with nonnegativity bounds;
2. `f / (105600 √(f n)) ≤ ∑ t, a_t (m_t - L_t) ≤ ∑ t, b_t m_t ≤ ∑ k, √(hB.eigenvalues k)`. -/
theorem tomon25_e2_prefix_cutoff_sum_le {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    {N : X → Y → Bool} (hc4 : IsFourCycleFree N) {d₀ : ℝ} (hd0_pos : 0 < d₀)
    (hrow_min : ∀ x : X, d₀ / 2 ≤ (boolRowDeg N x : ℝ))
    (hcol_max : ∀ y : Y, (boolColDeg N y : ℝ) ≤ 6 * d₀)
    (hf_pos : 0 < boolNNZ N) :
    let p := Nat.log 3 (Fintype.card Y) + 1
    let fn_sqrt := Real.sqrt ((boolNNZ N : ℝ) * (Fintype.card Y : ℝ))
    let a : Fin p → ℝ := fun t => (3 : ℝ) ^ t.val / (2 * fn_sqrt)
    let m : Fin p → ℝ := fun t => ((bucketRows N t).card : ℝ) / 8800
    let L : Fin p → ℝ := fun t => ∑ j ∈ Finset.univ.filter (fun j : Fin p => t < j), m j
    let b : Fin p → ℝ := fun t =>
      if t.val = 0 then 1 / (2 * fn_sqrt) else (3 : ℝ) ^ (t.val - 1) / fn_sqrt
    let A : Matrix X Y ℝ := hadamardProd (boolMat N)
      (fun r c => hadamardGramVec N r * uniformColVec c)
    let hB := Matrix.isHermitian_mul_conjTranspose_self A
    (∑ t : Fin p, a t * (m t - L t) =
      ∑ j : Fin p, m j * (a j - ∑ t ∈ Finset.univ.filter (fun t : Fin p => t < j), a t)) ∧
    (boolNNZ N : ℝ) / (105600 * fn_sqrt) ≤ ∑ t : Fin p, a t * (m t - L t) ∧
    ∑ t : Fin p, a t * (m t - L t) ≤ ∑ t : Fin p, b t * m t ∧
    ∑ t : Fin p, b t * m t ≤ ∑ k : X, Real.sqrt (hB.eigenvalues k) ∧
    (boolNNZ N : ℝ) / (79200 * fn_sqrt) ≤ ∑ t : Fin p, b t * m t := by
  intro p fn_sqrt a m L b A hB
  have hf_r : (0 : ℝ) < (boolNNZ N : ℝ) := Nat.cast_pos.mpr hf_pos
  have hn_r : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hfn_sqrt_pos : 0 < fn_sqrt := Real.sqrt_pos.mpr (mul_pos hf_r hn_r)
  have habel : ∑ t : Fin p, a t * (m t - L t) =
      ∑ j : Fin p, m j * (a j - ∑ t ∈ Finset.univ.filter (fun t : Fin p => t < j), a t) := by
    have hL_sum : ∑ t : Fin p, a t * L t =
        ∑ j : Fin p, m j * (∑ t ∈ Finset.univ.filter (fun t : Fin p => t < j), a t) := by
      dsimp only [L]
      have h1 : ∀ t : Fin p,
          a t * ∑ j ∈ Finset.univ.filter (fun j : Fin p => t < j), m j =
            ∑ j : Fin p, if t < j then a t * m j else 0 := by
        intro t
        rw [Finset.mul_sum, ← Finset.sum_filter]
      have h2 : ∀ j : Fin p,
          m j * ∑ t ∈ Finset.univ.filter (fun t : Fin p => t < j), a t =
            ∑ t : Fin p, if t < j then a t * m j else 0 := by
        intro j
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ => mul_comm _ _
      simp_rw [h1, h2]
      exact Finset.sum_comm
    calc ∑ t : Fin p, a t * (m t - L t)
        = (∑ t : Fin p, a t * m t) - ∑ t : Fin p, a t * L t := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
      _ = (∑ j : Fin p, m j * a j) -
            ∑ j : Fin p, m j * (∑ t ∈ Finset.univ.filter (fun t : Fin p => t < j), a t) := by
            rw [hL_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ = ∑ j : Fin p, m j * (a j - ∑ t ∈ Finset.univ.filter (fun t : Fin p => t < j), a t) := by
            simp_rw [← Finset.sum_sub_distrib, mul_sub]
  have hgeom : ∀ j : ℕ, 2 * ∑ k ∈ Finset.range j, (3 : ℝ) ^ k = (3 : ℝ) ^ j - 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  have hcoef : ∀ j : Fin p,
      a j - ∑ t ∈ Finset.univ.filter (fun t : Fin p => t < j), a t =
        ((3 : ℝ) ^ j.val + 1) / (4 * fn_sqrt) := by
    intro j
    have hsum_t : ∑ t ∈ Finset.univ.filter (fun t : Fin p => t < j), a t =
        (∑ k ∈ Finset.range j.val, (3 : ℝ) ^ k) / (2 * fn_sqrt) := by
      have hbij : ∑ t ∈ Finset.univ.filter (fun t : Fin p => t < j), a t =
          ∑ k ∈ Finset.range j.val, (3 : ℝ) ^ k / (2 * fn_sqrt) := by
        refine Finset.sum_bij (fun t _ => t.val)
          (fun t ht => Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp ht).2))
          (fun t₁ _ t₂ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, lt_trans (Finset.mem_range.mp hk) j.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp hk)⟩,
            rfl⟩)
          (fun _ _ => rfl)
      rw [hbij, Finset.sum_div]
    rw [hsum_t]
    have hg : ∑ k ∈ Finset.range j.val, (3 : ℝ) ^ k = ((3 : ℝ) ^ j.val - 1) / 2 := by
      linarith [hgeom j.val]
    dsimp only [a]
    rw [hg]
    field_simp [hfn_sqrt_pos.ne']
    ring
  have hpart_rows : ∀ x : X, ∃! t : Fin p, x ∈ bucketRows N t := by
    intro x
    have hx_pos : 1 ≤ boolRowDeg N x := by
      have hmin := hrow_min x
      by_contra h0
      push Not at h0
      have hz : boolRowDeg N x = 0 := by omega
      rw [hz, Nat.cast_zero] at hmin
      linarith
    have hx_le : boolRowDeg N x ≤ Fintype.card Y := by
      dsimp only [boolRowDeg]
      exact (Finset.card_filter_le Finset.univ _).trans_eq Finset.card_univ
    let k := Nat.log 3 (boolRowDeg N x)
    have hk_lt : k < p := by
      dsimp only [p]
      have := Nat.log_mono_right (b := 3) hx_le
      omega
    have hk_bounds := Nat.pow_log_le_self 3 (by omega : boolRowDeg N x ≠ 0)
    have hk_upper := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) (boolRowDeg N x)
    refine ⟨⟨k, hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hk_bounds, hk_upper⟩, ?_⟩
    intro t ht
    have hmem := (Finset.mem_filter.mp ht).2
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hpow : 3 ^ (t.val + 1) ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hlt
      exact absurd (lt_of_lt_of_le hmem.2 (hpow.trans hk_bounds)) (lt_irrefl _)
    · have hpow : 3 ^ (k + 1) ≤ 3 ^ t.val := Nat.pow_le_pow_right (by norm_num) hlt
      exact absurd (lt_of_lt_of_le hk_upper (hpow.trans hmem.1)) (lt_irrefl _)
  have hf_bound : (boolNNZ N : ℝ) ≤ ∑ j : Fin p, ((bucketRows N j).card : ℝ) * (3 : ℝ) ^ (j.val + 1) := by
    have hsum_nnz : (boolNNZ N : ℝ) = ∑ x : X, (boolRowDeg N x : ℝ) := by
      exact_mod_cast Tomon25BlockyDegeneracyCore.boolNNZ_eq_sum_rowDeg N
    have hdisj : (Finset.univ : Finset (Fin p)).toSet.PairwiseDisjoint (bucketRows N) := by
      intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, huniq⟩ := hpart_rows x
      exact hne ((huniq t₁ hx1).trans (huniq t₂ hx2).symm)
    have hunion : Finset.biUnion Finset.univ (bucketRows N) = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      obtain ⟨t, ht, _⟩ := hpart_rows x
      exact ⟨t, ht⟩
    rw [hsum_nnz, ← hunion, Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum fun j _ => ?_
    calc ∑ x ∈ bucketRows N j, (boolRowDeg N x : ℝ)
        ≤ ∑ _x ∈ bucketRows N j, (3 : ℝ) ^ (j.val + 1) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hlt := (Finset.mem_filter.mp hx).2.2
            exact_mod_cast hlt.le
      _ = ((bucketRows N j).card : ℝ) * (3 : ℝ) ^ (j.val + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have h1_lb : (boolNNZ N : ℝ) / (105600 * fn_sqrt) ≤ ∑ t : Fin p, a t * (m t - L t) := by
    rw [habel]
    have hstep : ∀ j : Fin p,
        ((bucketRows N j).card : ℝ) * (3 : ℝ) ^ (j.val + 1) / (105600 * fn_sqrt) ≤
          m j * (a j - ∑ t ∈ Finset.univ.filter (fun t : Fin p => t < j), a t) := by
      intro j
      rw [hcoef j]
      dsimp only [m]
      have hnum : (3 : ℝ) ^ (j.val + 1) / 12 ≤ ((3 : ℝ) ^ j.val + 1) / 4 := by
        rw [pow_succ]; linarith
      calc ((bucketRows N j).card : ℝ) * (3 : ℝ) ^ (j.val + 1) / (105600 * fn_sqrt)
          = (((bucketRows N j).card : ℝ) / 8800) * ((3 : ℝ) ^ (j.val + 1) / (12 * fn_sqrt)) := by
              ring
        _ ≤ (((bucketRows N j).card : ℝ) / 8800) * (((3 : ℝ) ^ j.val + 1) / (4 * fn_sqrt)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hdivL : (3 : ℝ) ^ (j.val + 1) / (12 * fn_sqrt) =
                  ((3 : ℝ) ^ (j.val + 1) / 12) / fn_sqrt := by ring
              have hdivR : (((3 : ℝ) ^ j.val + 1) / (4 * fn_sqrt)) =
                  (((3 : ℝ) ^ j.val + 1) / 4) / fn_sqrt := by ring
              rw [hdivL, hdivR]
              exact div_le_div_of_nonneg_right hnum hfn_sqrt_pos.le
    calc (boolNNZ N : ℝ) / (105600 * fn_sqrt)
        ≤ (∑ j : Fin p, ((bucketRows N j).card : ℝ) * (3 : ℝ) ^ (j.val + 1)) / (105600 * fn_sqrt) :=
            div_le_div_of_nonneg_right hf_bound (by positivity)
      _ = ∑ j : Fin p, ((bucketRows N j).card : ℝ) * (3 : ℝ) ^ (j.val + 1) / (105600 * fn_sqrt) := by
            rw [Finset.sum_div]
      _ ≤ ∑ j : Fin p, m j * (a j - ∑ t ∈ Finset.univ.filter (fun t : Fin p => t < j), a t) :=
            Finset.sum_le_sum fun j _ => hstep j
  have h2_ub : ∑ t : Fin p, a t * (m t - L t) ≤ ∑ t : Fin p, b t * m t := by
    rw [habel]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hcoef j, mul_comm (b j) (m j)]
    refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [m]; positivity)
    dsimp only [b]
    split_ifs with hj0
    · simp only [hj0, pow_zero]
      field_simp [hfn_sqrt_pos.ne']; norm_num
    · have hj_pos : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr hj0
      have hpow : (3 : ℝ) ^ j.val = 3 * (3 : ℝ) ^ (j.val - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hj_pos, pow_succ]
        ring
      have hpow_ge : (1 : ℝ) ≤ (3 : ℝ) ^ (j.val - 1) := by
        exact_mod_cast Nat.one_le_pow (j.val - 1) 3 (by norm_num)
      rw [hpow]
      have hcmp : (3 * (3 : ℝ) ^ (j.val - 1) + 1) / (4 * fn_sqrt) ≤
          (4 * (3 : ℝ) ^ (j.val - 1)) / (4 * fn_sqrt) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      refine hcmp.trans_eq ?_
      field_simp [hfn_sqrt_pos.ne']
  have hb_nn : ∀ t : Fin p, 0 ≤ b t := fun t => by
    dsimp only [b]; split_ifs <;> positivity
  have hm_le_Nt : ∀ t : Fin p,
      m t ≤ ((Finset.univ.filter fun k : X =>
        (3 : ℝ) ^ (2 * t.val) / (4 * (boolNNZ N : ℝ) * (Fintype.card Y : ℝ)) ≤
          hB.eigenvalues k).card : ℝ) :=
    fun t => claim3_3_bucket_eigenvalue_count hc4 hd0_pos hrow_min hcol_max hf_pos t
  have hsum_b : ∀ k : ℕ, k < p →
      ∑ t ∈ Finset.univ.filter (fun t : Fin p => t.val ≤ k), b t =
        (3 : ℝ) ^ k / (2 * fn_sqrt) := by
    intro k hk_lt
    induction k with
    | zero =>
        have hfilt : (Finset.univ.filter fun t : Fin p => t.val ≤ 0) = {⟨0, hk_lt⟩} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_singleton]
        simp [b]
    | succ k ih =>
        have hfilt : (Finset.univ.filter fun t : Fin p => t.val ≤ k + 1) =
            insert ⟨k + 1, hk_lt⟩ (Finset.univ.filter fun t : Fin p => t.val ≤ k) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        have hnot : (⟨k + 1, hk_lt⟩ : Fin p) ∉
            Finset.univ.filter (fun t : Fin p => t.val ≤ k) := by
          simp
        rw [hfilt, Finset.sum_insert hnot, ih (Nat.lt_of_succ_lt hk_lt)]
        dsimp only [b]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [pow_succ]
        field_simp [hfn_sqrt_pos.ne']
        ring
  have h3_spec : ∑ t : Fin p, b t * m t ≤ ∑ k : X, Real.sqrt (hB.eigenvalues k) := by
    let thresh : Fin p → ℝ := fun t =>
      (3 : ℝ) ^ (2 * t.val) / (4 * (boolNNZ N : ℝ) * (Fintype.card Y : ℝ))
    let N_t : Fin p → ℝ := fun t =>
      ((Finset.univ.filter fun k : X => thresh t ≤ hB.eigenvalues k).card : ℝ)
    have hstep1 : ∑ t : Fin p, b t * m t ≤ ∑ t : Fin p, b t * N_t t :=
      Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hm_le_Nt t) (hb_nn t)
    have hswap : ∑ t : Fin p, b t * N_t t =
        ∑ k : X, ∑ t ∈ Finset.univ.filter (fun t : Fin p => thresh t ≤ hB.eigenvalues k), b t := by
      have heq_t : ∀ t : Fin p, b t * N_t t =
          ∑ k : X, if thresh t ≤ hB.eigenvalues k then b t else 0 := by
        intro t
        dsimp only [N_t]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have heq_k : ∀ k : X,
          ∑ t ∈ Finset.univ.filter (fun t : Fin p => thresh t ≤ hB.eigenvalues k), b t =
            ∑ t : Fin p, if thresh t ≤ hB.eigenvalues k then b t else 0 := fun k => by
        rw [← Finset.sum_filter]
      simp_rw [heq_t, heq_k]
      exact Finset.sum_comm
    have hk_le : ∀ k : X,
        ∑ t ∈ Finset.univ.filter (fun t : Fin p => thresh t ≤ hB.eigenvalues k), b t ≤
          Real.sqrt (hB.eigenvalues k) := by
      intro k
      let Tk := Finset.univ.filter fun t : Fin p => thresh t ≤ hB.eigenvalues k
      by_cases hne : Tk.Nonempty
      · let t₀ := Tk.max' hne
        have ht₀ : t₀ ∈ Tk := Tk.max'_mem hne
        have hsub : Tk ⊆ Finset.univ.filter fun t : Fin p => t.val ≤ t₀.val := by
          intro t ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, Fin.le_def.mp (Tk.le_max' t ht)⟩
        have hsum_le : ∑ t ∈ Tk, b t ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin p => t.val ≤ t₀.val), b t :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => hb_nn t
        rw [hsum_b t₀.val t₀.isLt] at hsum_le
        have hsq_thresh : ((3 : ℝ) ^ t₀.val / (2 * fn_sqrt)) ^ 2 = thresh t₀ := by
          dsimp only [thresh, fn_sqrt]
          rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos hf_r hn_r).le, ← pow_mul, mul_comm t₀.val 2]
          ring
        have hthresh_le : thresh t₀ ≤ hB.eigenvalues k := (Finset.mem_filter.mp ht₀).2
        have hsqrt_le : (3 : ℝ) ^ t₀.val / (2 * fn_sqrt) ≤ Real.sqrt (hB.eigenvalues k) := by
          rw [← hsq_thresh] at hthresh_le
          exact Real.le_sqrt_of_sq_le hthresh_le
        exact hsum_le.trans hsqrt_le
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        change ∑ t ∈ Tk, b t ≤ Real.sqrt (hB.eigenvalues k)
        rw [hne, Finset.sum_empty]
        exact Real.sqrt_nonneg _
    calc ∑ t : Fin p, b t * m t ≤ ∑ t : Fin p, b t * N_t t := hstep1
      _ = ∑ k : X, ∑ t ∈ Finset.univ.filter (fun t : Fin p => thresh t ≤ hB.eigenvalues k), b t :=
          hswap
      _ ≤ ∑ k : X, Real.sqrt (hB.eigenvalues k) := Finset.sum_le_sum fun k _ => hk_le k
  have h4_lb : (boolNNZ N : ℝ) / (79200 * fn_sqrt) ≤ ∑ t : Fin p, b t * m t := by
    have hstep : ∀ j : Fin p,
        ((bucketRows N j).card : ℝ) * (3 : ℝ) ^ (j.val + 1) / (79200 * fn_sqrt) ≤
          b j * m j := by
      intro j
      dsimp only [m, b]
      split_ifs with hj0
      · simp only [hj0, zero_add, pow_one]
        have hdiv_le : (3 : ℝ) / (79200 * fn_sqrt) ≤ (1 / (2 * fn_sqrt)) * (1 / 8800) := by
          have : (3 : ℝ) / 9 ≤ 1 / 2 := by norm_num
          calc (3 : ℝ) / (79200 * fn_sqrt) = ((3 : ℝ) / 9) * (1 / (8800 * fn_sqrt)) := by ring
            _ ≤ (1 / 2) * (1 / (8800 * fn_sqrt)) :=
                mul_le_mul_of_nonneg_right this (by positivity)
            _ = (1 / (2 * fn_sqrt)) * (1 / 8800) := by ring
        calc ((bucketRows N j).card : ℝ) * 3 / (79200 * fn_sqrt)
            = ((bucketRows N j).card : ℝ) * (3 / (79200 * fn_sqrt)) := by ring
          _ ≤ ((bucketRows N j).card : ℝ) * ((1 / (2 * fn_sqrt)) * (1 / 8800)) :=
              mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _)
          _ = (1 / (2 * fn_sqrt)) * (((bucketRows N j).card : ℝ) / 8800) := by ring
      · have hj_pos : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr hj0
        have hpow : (3 : ℝ) ^ (j.val + 1) = 9 * (3 : ℝ) ^ (j.val - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hj_pos]
          rw [show (j.val - 1 + 1 + 1) = (j.val - 1) + 2 from by omega, pow_add]
          ring
        rw [hpow]
        ring_nf
        exact le_rfl
    calc (boolNNZ N : ℝ) / (79200 * fn_sqrt)
        ≤ (∑ j : Fin p, ((bucketRows N j).card : ℝ) * (3 : ℝ) ^ (j.val + 1)) / (79200 * fn_sqrt) :=
            div_le_div_of_nonneg_right hf_bound (by positivity)
      _ = ∑ j : Fin p, ((bucketRows N j).card : ℝ) * (3 : ℝ) ^ (j.val + 1) / (79200 * fn_sqrt) := by
            rw [Finset.sum_div]
      _ ≤ ∑ j : Fin p, b j * m j := Finset.sum_le_sum fun j _ => hstep j
  exact ⟨habel, h1_lb, h2_ub, h3_spec, h4_lb⟩

/- Internal helper for Lemma 3.2 in the column-bounded regularized case. -/
private theorem lemma3_2_col_bounded {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {N : X → Y → Bool} (hc4 : IsFourCycleFree N) {d₀ : ℝ} (hd0_pos : 0 < d₀)
    (hrow_min : ∀ x : X, d₀ / 2 ≤ (boolRowDeg N x : ℝ))
    (hcol_min : ∀ y : Y, d₀ / 2 ≤ (boolColDeg N y : ℝ))
    (hcol_max : ∀ y : Y, (boolColDeg N y : ℝ) ≤ 6 * d₀) :
    Real.sqrt (d₀ / 6) / 79200 ≤ gamma2Norm (boolMat N) := by
  classical
  have hf_pos : 0 < boolNNZ N := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have h1 := hrow_min x₀
    have hr_pos : 0 < boolRowDeg N x₀ := by
      by_contra hz
      have : boolRowDeg N x₀ = 0 := by omega
      rw [this, Nat.cast_zero] at h1
      linarith
    rw [Tomon25BlockyDegeneracyCore.boolNNZ_eq_sum_rowDeg]
    exact lt_of_lt_of_le hr_pos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x₀))
  have hf_lb : d₀ * (Fintype.card Y : ℝ) / 2 ≤ (boolNNZ N : ℝ) := by
    have hsum : (boolNNZ N : ℝ) = ∑ y : Y, (boolColDeg N y : ℝ) := by
      exact_mod_cast Tomon25BlockyDegeneracyCore.boolNNZ_eq_sum_colDeg N
    rw [hsum]
    calc d₀ * (Fintype.card Y : ℝ) / 2 = ∑ _y : Y, (d₀ / 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ ∑ y : Y, (boolColDeg N y : ℝ) := Finset.sum_le_sum fun y _ => hcol_min y
  have hn_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_r_pos : (0 : ℝ) < (boolNNZ N : ℝ) := Nat.cast_pos.mpr hf_pos
  have he2 := tomon25_e2_prefix_cutoff_sum_le hc4 hd0_pos hrow_min hcol_max hf_pos
  have htrace := sum_sqrt_mul_transpose_eigenvalues_hadamard_le_gamma2Norm (boolMat N)
    (hadamardGramVec_normSq N hf_pos) (uniformColVec_normSq (Y := Y))
  have hfn_eq : Real.sqrt ((boolNNZ N : ℝ) * (Fintype.card Y : ℝ)) =
      Real.sqrt (boolNNZ N : ℝ) * Real.sqrt (Fintype.card Y : ℝ) :=
    Real.sqrt_mul hf_r_pos.le (Fintype.card Y : ℝ)
  have hratio : Real.sqrt (d₀ / 6) / 79200 ≤
      (boolNNZ N : ℝ) / (79200 * Real.sqrt ((boolNNZ N : ℝ) * (Fintype.card Y : ℝ))) := by
    rw [hfn_eq]
    have hdiv : (boolNNZ N : ℝ) / (79200 * (Real.sqrt (boolNNZ N : ℝ) * Real.sqrt (Fintype.card Y : ℝ))) =
        Real.sqrt (boolNNZ N : ℝ) / (79200 * Real.sqrt (Fintype.card Y : ℝ)) := by
      have hsf_pos : 0 < Real.sqrt (boolNNZ N : ℝ) := Real.sqrt_pos.mpr hf_r_pos
      have hsn_pos : 0 < Real.sqrt (Fintype.card Y : ℝ) := Real.sqrt_pos.mpr hn_pos
      field_simp [hsf_pos.ne', hsn_pos.ne']
      rw [Real.sq_sqrt hf_r_pos.le]
    rw [hdiv]
    have hsqrt_lb : Real.sqrt (d₀ / 6) * Real.sqrt (Fintype.card Y : ℝ) ≤ Real.sqrt (boolNNZ N : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have : d₀ / 6 * (Fintype.card Y : ℝ) ≤ d₀ * (Fintype.card Y : ℝ) / 2 := by
        have : 0 ≤ d₀ * (Fintype.card Y : ℝ) := by positivity
        linarith
      exact this.trans hf_lb
    have hsn_pos : 0 < Real.sqrt (Fintype.card Y : ℝ) := Real.sqrt_pos.mpr hn_pos
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  exact hratio.trans (he2.2.2.2.2.trans (he2.2.2.2.1.trans htrace))

/-- **Lemma 3.2 (Submatrix Form, `lemma3_2_c4free_subAvgDeg_gamma2_lb`):**
Every `C₄`-free Boolean matrix `M : X → Y → Bool` containing a nonempty submatrix `M[A × B]` of
average degree at least `d > 0` satisfies `Real.sqrt d / 350000 ≤ gamma2Norm (boolMat M)`. -/
theorem lemma3_2_c4free_subAvgDeg_gamma2_lb {X Y : Type} [Fintype X] [Fintype Y]
    {M : X → Y → Bool} (hc4 : IsFourCycleFree M) {A : Finset X} {B : Finset Y}
    (hA : A.Nonempty) (hB : B.Nonempty) {d : ℝ} (hd : 0 < d) (havg : d ≤ subAvgDeg M A B) :
    Real.sqrt d / 350000 ≤ gamma2Norm (boolMat M) := by
  let X' := {x : X // x ∈ A}
  let Y' := {y : Y // y ∈ B}
  have : Nonempty X' := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  have : Nonempty Y' := ⟨⟨hB.choose, hB.choose_spec⟩⟩
  let M' : X' → Y' → Bool := fun x y => M x.1 y.1
  have hc4' : IsFourCycleFree M' :=
    isFourCycleFree_submatrix hc4 Subtype.val_injective Subtype.val_injective
  have hgam' : gamma2Norm (boolMat M') ≤ gamma2Norm (boolMat M) := by
    have hsub : boolMat M' = (boolMat M).submatrix Subtype.val Subtype.val := rfl
    rw [hsub]
    exact gamma2Norm_submatrix_le (boolMat M) Subtype.val Subtype.val
  have havg' : d ≤ avgDeg M' := by
    have heq : avgDeg M' = subAvgDeg M A B := by
      dsimp only [avgDeg, subAvgDeg]
      have hcardX : Fintype.card X' = A.card := Fintype.card_coe A
      have hcardY : Fintype.card Y' = B.card := Fintype.card_coe B
      have hnnz : boolNNZ M' = subNNZ M A B := by
        rw [Tomon25BlockyDegeneracyCore.boolNNZ_eq_sum_rowDeg,
          Tomon25BlockyDegeneracyCore.subNNZ_eq_sum_subRowDeg]
        symm
        refine Finset.sum_bij (fun (x : X) hx => (⟨x, hx⟩ : X'))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext_iff.mp h)
          (fun x _ => ⟨x.1, x.2, rfl⟩) (fun x hx => ?_)
        dsimp only [subRowDeg, boolRowDeg, M']
        exact Finset.card_bij (fun (y : Y) hy => (⟨y, (Finset.mem_filter.mp hy).1⟩ : Y'))
          (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
          (fun _ _ _ _ h => Subtype.ext_iff.mp h)
          (fun y hy => ⟨y.1, Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩, rfl⟩)
      rw [hcardX, hcardY, hnnz]
    linarith
  obtain ⟨A', B', hA', hB', hd0_lb, hd0_pos, hrow_min, hcol_min, hmax⟩ :=
    lemma3_1_dense_bounded_deg_submatrix hd havg'
  let d₀ := subAvgDeg M' A' B'
  let X'' := {x : X' // x ∈ A'}
  let Y'' := {y : Y' // y ∈ B'}
  have : Nonempty X'' := ⟨⟨hA'.choose, hA'.choose_spec⟩⟩
  have : Nonempty Y'' := ⟨⟨hB'.choose, hB'.choose_spec⟩⟩
  let N : X'' → Y'' → Bool := fun x y => M' x.1 y.1
  have hc4N : IsFourCycleFree N :=
    isFourCycleFree_submatrix hc4' Subtype.val_injective Subtype.val_injective
  have hgamN : gamma2Norm (boolMat N) ≤ gamma2Norm (boolMat M') := by
    have hsub : boolMat N = (boolMat M').submatrix Subtype.val Subtype.val := rfl
    rw [hsub]
    exact gamma2Norm_submatrix_le (boolMat M') Subtype.val Subtype.val
  have hrow_sub : ∀ x : X'', boolRowDeg N x = subRowDeg M' B' x.1 := fun x => by
    dsimp only [boolRowDeg, subRowDeg, N]
    symm
    exact Finset.card_bij (fun (y : Y') hy => (⟨y, (Finset.mem_filter.mp hy).1⟩ : Y''))
      (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
      (fun _ _ _ _ h => Subtype.ext_iff.mp h)
      (fun y hy => ⟨y.1, Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩, rfl⟩)
  have hcol_sub : ∀ y : Y'', boolColDeg N y = subColDeg M' A' y.1 := fun y => by
    dsimp only [boolColDeg, subColDeg, N]
    symm
    exact Finset.card_bij (fun (x : X') hx => (⟨x, (Finset.mem_filter.mp hx).1⟩ : X''))
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h => Subtype.ext_iff.mp h)
      (fun x hx => ⟨x.1, Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
  have hrowN : ∀ x : X'', d₀ / 2 ≤ (boolRowDeg N x : ℝ) := fun x => by
    rw [hrow_sub x]; exact hrow_min x.1 x.2
  have hcolN : ∀ y : Y'', d₀ / 2 ≤ (boolColDeg N y : ℝ) := fun y => by
    rw [hcol_sub y]; exact hcol_min y.1 y.2
  have hconst_cmp : Real.sqrt d / 350000 ≤ Real.sqrt (d₀ / 6) / 79200 := by
    have hd_sub : d / 18 ≤ d₀ / 6 := by linarith
    have hsq_num : Real.sqrt d * 79200 ≤ Real.sqrt (d₀ / 6) * 350000 := by
      have h1 : Real.sqrt (d * 79200 ^ 2) ≤ Real.sqrt (d₀ / 6 * 350000 ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        have h18 : d * 79200 ^ 2 ≤ (d / 18) * 350000 ^ 2 := by
          have : 0 ≤ d := hd.le
          linarith
        exact h18.trans (mul_le_mul_of_nonneg_right hd_sub (by norm_num))
      simpa only [Real.sqrt_mul hd.le, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ d₀ / 6),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 79200),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 350000)] using h1
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    exact hsq_num
  rcases hmax with hrow_max | hcol_max
  · let NT : Y'' → X'' → Bool := fun y x => N x y
    have hcolNT : ∀ x : X'', (boolColDeg NT x : ℝ) ≤ 6 * d₀ := fun x => by
      have heq : boolColDeg NT x = boolRowDeg N x := rfl
      rw [heq, hrow_sub x]; exact hrow_max x.1 x.2
    have hlb := lemma3_2_col_bounded (isFourCycleFree_transpose hc4N) hd0_pos hcolN hrowN hcolNT
    have hgamNT : gamma2Norm (boolMat NT) = gamma2Norm (boolMat N) := by
      rw [boolMat_transpose, gamma2Norm_transpose]
    exact hconst_cmp.trans (hlb.trans (hgamNT.le.trans (hgamN.trans hgam')))
  · have hcolN_max : ∀ y : Y'', (boolColDeg N y : ℝ) ≤ 6 * d₀ := fun y => by
      rw [hcol_sub y]; exact hcol_max y.1 y.2
    have hlb := lemma3_2_col_bounded hc4N hd0_pos hrowN hcolN hcolN_max
    exact hconst_cmp.trans (hlb.trans (hgamN.trans hgam'))

/-- **Lemma 3.2 (`lemma3_2_c4free_avgDeg_gamma2_lb`):**
Every `C₄`-free Boolean matrix `M` of average degree `avgDeg M ≥ d > 0` satisfies
`Real.sqrt d / 350000 ≤ gamma2Norm (boolMat M)`. -/
theorem lemma3_2_c4free_avgDeg_gamma2_lb {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] {M : X → Y → Bool} (hc4 : IsFourCycleFree M)
    {d : ℝ} (hd : 0 < d) (havg : d ≤ avgDeg M) :
    Real.sqrt d / 350000 ≤ gamma2Norm (boolMat M) := by
  have havg_univ : avgDeg M = subAvgDeg M Finset.univ Finset.univ := by
    dsimp only [avgDeg, subAvgDeg]
    rw [Tomon25BlockyDegeneracyCore.boolNNZ_eq_subNNZ_univ]
    simp
  exact lemma3_2_c4free_subAvgDeg_gamma2_lb hc4 Finset.univ_nonempty Finset.univ_nonempty hd
    (by linarith)

/-- **Theorem 1.4 (`γ₂(M) = Θ(√(dgc M))` for `C₄`-free Boolean matrices):**
For every `C₄`-free Boolean matrix `M : X → Y → Bool`,
`Real.sqrt (dgc M) / 350000 ≤ gamma2Norm (boolMat M) ≤ 2 * Real.sqrt (dgc M)`. -/
theorem thm1_4_c4free_gamma2_theta_sqrt_dgc {X Y : Type} [Fintype X] [Fintype Y]
    {M : X → Y → Bool} (hc4 : IsFourCycleFree M) :
    Real.sqrt (dgc M : ℝ) / 350000 ≤ gamma2Norm (boolMat M) ∧
      gamma2Norm (boolMat M) ≤ 2 * Real.sqrt (dgc M : ℝ) := by
  refine ⟨?_, claim2_1_gamma2_le_two_sqrt_dgc M⟩
  by_cases hd0 : dgc M = 0
  · simp [hd0, gamma2Norm_nonneg]
  · have hd_pos_nat : 1 ≤ dgc M := Nat.pos_of_ne_zero hd0
    obtain ⟨A, B, hA, hB, _, _, havg⟩ := exists_submatrix_minDeg_ge_dgc hd_pos_nat
    exact lemma3_2_c4free_subAvgDeg_gamma2_lb hc4 hA hB (by exact_mod_cast hd_pos_nat) havg

end Claim33Lemma32AndThm14

/-! ## Section 4: Rescoped `Corollary 1.3` (`[TOMON25-SCOPE]`) -/

section RescopedCorollary13

/-- Bundled finite Boolean matrix instance for matrix families in `Corollary 1.3`. -/
structure BoolMatrixInst : Type 1 where
  -- Row index type.
  X : Type
  -- Column index type.
  Y : Type
  -- Finite witness for `X`.
  [fintypeX : Fintype X]
  -- Finite witness for `Y`.
  [fintypeY : Fintype Y]
  -- Underlying Boolean matrix.
  mat : X → Y → Bool

attribute [instance] BoolMatrixInst.fintypeX BoolMatrixInst.fintypeY

/-- **Rescoped Corollary 1.3 `(2) ↔ (3)`:**
For any family `Fam : ι → BoolMatrixInst` (with no `K_{t,t}` hypothesis needed), bounded
thin-blocky rank (`thinBl`) is equivalent to bounded degeneracy (`dgc`), with explicit
`Claim 2.2` bounds `dgc ≤ 2 b` and `thinBl ≤ 2 d`. -/
theorem cor1_3_rescoped_thinBl_iff_dgc {ι : Type*} (Fam : ι → BoolMatrixInst) :
    (∃ b : ℕ, ∀ i : ι, thinBl (Fam i).mat ≤ b) ↔
      (∃ d : ℕ, ∀ i : ι, dgc (Fam i).mat ≤ d) := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨2 * b, fun i => ?_⟩
    have h2 := (claim2_2_thinBl_bounds (Fam i).mat).1
    have hbi := hb i
    omega
  · rintro ⟨d, hd⟩
    refine ⟨2 * d, fun i => ?_⟩
    have h2 := (claim2_2_thinBl_bounds (Fam i).mat).2.2
    have hdi := hd i
    omega

/-- **Rescoped Corollary 1.3 `(2) → (1)`:**
For any family `Fam : ι → BoolMatrixInst`, bounded thin-blocky rank implies uniformly bounded
`γ₂`-norm (`γ₂(M) ≤ thinBl(M)`). -/
theorem cor1_3_rescoped_thinBl_imp_gamma2 {ι : Type*} (Fam : ι → BoolMatrixInst)
    (h : ∃ b : ℕ, ∀ i : ι, thinBl (Fam i).mat ≤ b) :
    ∃ γ : ℝ, ∀ i : ι, gamma2Norm (boolMat (Fam i).mat) ≤ γ := by
  obtain ⟨b, hb⟩ := h
  refine ⟨(b : ℝ), fun i => (gamma2Norm_boolMat_le_thinBl (Fam i).mat).trans ?_⟩
  exact_mod_cast hb i

/-- **Rescoped Corollary 1.3 (`C₄`-free `(1) → (3)` directly via `Theorem 1.4`):**
For any `C₄`-free family `Fam : ι → BoolMatrixInst`, uniformly bounded `γ₂`-norm directly implies
uniformly bounded degeneracy `dgc ≤ ⌈(350000 γ)²⌉` via `Theorem 1.4` (bypassing `Girão–Hunter`
/ `Theorem 1.2`, which are excluded under `[TOMON25-SCOPE]`). -/
theorem cor1_3_c4free_gamma2_imp_dgc {ι : Type*} (Fam : ι → BoolMatrixInst)
    (hc4 : ∀ i : ι, IsFourCycleFree (Fam i).mat)
    (h : ∃ γ : ℝ, ∀ i : ι, gamma2Norm (boolMat (Fam i).mat) ≤ γ) :
    ∃ d : ℕ, ∀ i : ι, dgc (Fam i).mat ≤ d := by
  obtain ⟨γ, hγ⟩ := h
  let γ_pos : ℝ := max γ 0
  refine ⟨Nat.ceil ((350000 * γ_pos) ^ 2), fun i => ?_⟩
  have hlb := (thm1_4_c4free_gamma2_theta_sqrt_dgc (hc4 i)).1
  have hle : Real.sqrt (dgc (Fam i).mat : ℝ) ≤ 350000 * γ_pos := by
    have h1 := hlb.trans ((hγ i).trans (le_max_left γ 0))
    linarith
  have hsq : (dgc (Fam i).mat : ℝ) ≤ (350000 * γ_pos) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at this
  exact_mod_cast hsq.trans (Nat.le_ceil _)

/-- **Rescoped Corollary 1.3 (`C₄`-free Full Three-Way Equivalence `(1) ↔ (2) ↔ (3)`):** -/
theorem cor1_3_c4free_three_way_equiv {ι : Type*} (Fam : ι → BoolMatrixInst)
    (hc4 : ∀ i : ι, IsFourCycleFree (Fam i).mat) :
    ((∃ γ : ℝ, ∀ i : ι, gamma2Norm (boolMat (Fam i).mat) ≤ γ) ↔
      (∃ b : ℕ, ∀ i : ι, thinBl (Fam i).mat ≤ b)) ∧
    ((∃ b : ℕ, ∀ i : ι, thinBl (Fam i).mat ≤ b) ↔
      (∃ d : ℕ, ∀ i : ι, dgc (Fam i).mat ≤ d)) :=
  ⟨⟨fun h1 => (cor1_3_rescoped_thinBl_iff_dgc Fam).mpr (cor1_3_c4free_gamma2_imp_dgc Fam hc4 h1),
      cor1_3_rescoped_thinBl_imp_gamma2 Fam⟩,
    cor1_3_rescoped_thinBl_iff_dgc Fam⟩

end RescopedCorollary13

end PNP.Tomon25SpectralGamma2LBCore
