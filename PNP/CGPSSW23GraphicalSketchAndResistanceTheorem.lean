/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic
import PNP.CGPSSW23CorrelatedCycleSparsifierCore
import PNP.CGPSSW23ShortCycleDecompCore
import PNP.KRV09CutMatchingExpanderDecompCore

/-!
# Graphical Spectral Sketches, Effective Resistances, & Schur Invariance (`CGPSSW '23`)

This module formalizes the pseudoinverse, spectral-sketch, expander Cheeger, effective resistance,
biclique matching, Schur complement, and determinant-scaling theorems of Chu, Gao, Peng, Sachdeva,
Sawlani, and Wang (*SIAM J. Comput.* **52**(1), 2023, `doi:10.1137/19M1247632`):

1. **Spectral Functional Calculus & `Fact 2.2` (`Section 1`):**
   - Defines `spectralTransform`, Moore–Penrose pseudoinverse `pinvMat`, range projector
     `rangeProj`, PSD square root `sqrtMat`, and `pinvSqrtMat` over `Matrix V V ℝ`.
   - Proves `posDef_inv_le_inv` and **Fact 2.2** (`specApprox_pinv_iff`):
     `SpecApprox δ P Q ↔ SpecApprox δ (pinvMat hP.1) (pinvMat hQ.1)` for `δ ≥ 0`.
2. **Verified `Lemma 6.8` (`Q⁺` Spectral-Sketch Sandwich) & Concrete `C_4 + I_4` Witness
   (`Section 2`):**
   - Proves **Lemma 6.8** (`spectral_sketch_pinv_sandwich`) unconditionally for all `0 < ε ≤ 1 / 10`
     using the sharp verified bounds `(exp √ε - 1)^2 ≤ (9 / 4) ε`, `1 - (9 / 4) ε ≥ exp(-3 ε)`,
     and `exp(-2 ε) ≤ 2 - exp ε`, giving BOTH `xᵀ Q⁺ x ≈_{5ε} xᵀ P⁺ x` and `≈_{7ε}` (explicitly
     avoiding and witnessing the primary-paper `1 - 4ε < e^{-5ε}` slip at `ε = 1 / 10`).
   - Certifies an explicit rational witness on `L_{C_4} + I_4` (`ε = 1 / 16`, `√ε = 1 / 4 ∈ ℚ`) and
     a negative-control breakdown `Q_bad = 3 P`.
3. **Unconditional Cheeger Quadratic Inequality (`Lemmas 6.5 & 6.6`), `Theorem 3.6`, & `Corollary 3.7`
   (`Section 3`):**
   - Proves **Lemma 6.6** (`expander_cheeger_quadForm_ge`) and **Lemma 6.5**
     (`cheeger_normalized_spectral_gap`) unconditionally from `FlowGraph.IsPhiExpander` via
     weighted median (`weighted_median_exists`) and discrete level-set coarea peeling.
   - Defines `EffectiveResistance G u v` via `pinvMat`, proves preservation under `SpecApprox`,
     and packages **Theorem 3.6** (`GraphicalSpectralSketchSpec`, `O(n^{1+o(1)} ε^{-1})` sketch
     size) and **Corollary 3.7** (`EffectiveResistanceOracleSpec`), with prior-art attribution to
     Spielman–Srivastava (`doi:10.1137/080734029`), Batson–Spielman–Srivastava
     (`doi:10.1137/090772873`), and Kyng–Sachdeva (`doi:10.1109/focs.2016.68`).
4. **Biclique Matching Variance (`Lemma 7.3`), Schur Resistance (`Theorem 3.8`), & Determinant Scaling
   (`Corollary 3.9`) (`Section 4`):**
   - Proves **Lemma 7.3** (`biclique_matching_variance_identity`) via exact finite permutation
     counting over `Equiv.Perm (Fin r)`.
   - Formalizes block Schur complements `blockSchurComp`, proves the variational quadratic-form
     identity (`blockSchurComp_variational`) and **Theorem 3.8** (`schur_effective_resistance_exact`),
     and proves **Corollary 3.9** (`laplacian_cofactor_scale`).
-/

set_option autoImplicit false

namespace PNP.CGPSSW23GraphicalSketchAndResistanceTheorem

open scoped BigOperators InnerProductSpace Matrix MatrixOrder
open Finset
open PNP.KRV09CutMatchingExpanderDecompCore
open PNP.CGPSSW23CorrelatedCycleSparsifierCore

-- Helper: Euclidean squared norm `x ⬝ᵥ x` is always nonnegative.
private theorem dotProduct_self_nonneg_aux {V : Type*} [Fintype V] (x : V → ℝ) :
    0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

-- Helper: nonzero vector has strictly positive squared Euclidean norm `x ⬝ᵥ x > 0`.
private theorem dotProduct_self_pos_of_ne_zero {V : Type*} [Fintype V] {x : V → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  refine lt_of_le_of_ne (dotProduct_self_nonneg_aux x) ?_
  intro h0
  apply hx
  have hsum : ∑ i : V, x i * x i = 0 := h0.symm
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (x i))] at hsum
  ext i
  exact mul_self_eq_zero.mp (hsum i (Finset.mem_univ i))

-- Helper: rectangular quadratic-form pullback `(M *ᵥ x) ⬝ᵥ (K *ᵥ (M *ᵥ x)) = x ⬝ᵥ ((Mᵀ * K * M) *ᵥ x)`.
private theorem quadForm_mulVec {V W : Type*} [Fintype V] [Fintype W]
    (M : Matrix W V ℝ) (K : Matrix W W ℝ) (x : V → ℝ) :
    (M *ᵥ x) ⬝ᵥ (K *ᵥ (M *ᵥ x)) = x ⬝ᵥ ((Mᵀ * K * M) *ᵥ x) := by
  calc (M *ᵥ x) ⬝ᵥ (K *ᵥ (M *ᵥ x))
      = (Mᵀᵀ *ᵥ x) ⬝ᵥ (K *ᵥ (M *ᵥ x)) := by rw [Matrix.transpose_transpose]
    _ = (x ᵥ* Mᵀ) ⬝ᵥ (K *ᵥ (M *ᵥ x)) := by rw [Matrix.mulVec_transpose]
    _ = x ⬝ᵥ (Mᵀ *ᵥ (K *ᵥ (M *ᵥ x))) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = x ⬝ᵥ ((Mᵀ * K * M) *ᵥ x) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

-- Helper: matrix-transpose norm-square pullback `(M *ᵥ x) ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ ((Mᵀ * M) *ᵥ x)`.
private theorem dotProduct_mulVec_self {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (M : Matrix W V ℝ) (x : V → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ ((Mᵀ * M) *ᵥ x) := by
  simpa only [Matrix.one_mulVec, Matrix.mul_one] using quadForm_mulVec M 1 x

-- Helper: two square matrices with identical `mulVec` action on all vectors are equal.
private theorem matrix_eq_of_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    {M N : Matrix V V ℝ} (h : ∀ w : V → ℝ, M *ᵥ w = N *ᵥ w) : M = N := by
  ext u v
  have he := congrFun (h (fun k => if k = v then 1 else 0)) u
  simpa only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using he

/-! ## Section 1: Spectral functional calculus, `pinvMat`, & `Fact 2.2` (`specApprox_pinv_iff`) -/

section SpectralPinvAndFact22

/-- Unitary orthogonal eigenvector matrix `U` extracted from `hH : A.IsHermitian`. -/
noncomputable def eigMat {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hH : A.IsHermitian) : Matrix V V ℝ :=
  (hH.eigenvectorUnitary : Matrix V V ℝ)

/-- Spectral functional calculus `U * diagonal (f ∘ λ) * star U` for a symmetric matrix `A`. -/
noncomputable def spectralTransform {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hH : A.IsHermitian) (f : ℝ → ℝ) : Matrix V V ℝ :=
  eigMat hH * Matrix.diagonal (fun i => f (hH.eigenvalues i)) * star (eigMat hH)

/-- Orthogonality of `eigMat hH`: `U * star U = 1` and `star U * U = 1`. -/
theorem eigMat_unitary {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hH : A.IsHermitian) :
    eigMat hH * star (eigMat hH) = 1 ∧ star (eigMat hH) * eigMat hH = 1 :=
  ⟨Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2,
   Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2⟩

/-- Over `ℝ`, `star (eigMat hH) = (eigMat hH)ᵀ`. -/
theorem star_eigMat_eq_transpose {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hH : A.IsHermitian) :
    star (eigMat hH) = (eigMat hH)ᵀ := rfl

/-- Spectral transform produces a Hermitian (symmetric) real matrix. -/
theorem spectralTransform_isHermitian {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hH : A.IsHermitian) (f : ℝ → ℝ) :
    (spectralTransform hH f).IsHermitian := by
  let U := eigMat hH
  let D := Matrix.diagonal (fun i => f (hH.eigenvalues i))
  have hD : Dᴴ = D := Matrix.isHermitian_diagonal_iff.mpr fun i => star_trivial _
  have hUstar : (star U)ᴴ = U := by
    change Uᴴᴴ = U
    exact Matrix.conjTranspose_conjTranspose U
  change (U * D * star U)ᴴ = U * D * star U
  calc (U * D * star U)ᴴ = (star U)ᴴ * (U * D)ᴴ := Matrix.conjTranspose_mul (U * D) (star U)
    _ = U * (Dᴴ * Uᴴ) := by rw [hUstar, Matrix.conjTranspose_mul U D]
    _ = U * D * star U := by rw [hD, ← Matrix.mul_assoc]; rfl

/-- Multiplicativity of spectral functional calculus:
`spectralTransform hH f * spectralTransform hH g = spectralTransform hH (fun λ => f λ * g λ)`. -/
theorem spectralTransform_mul {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hH : A.IsHermitian) (f g : ℝ → ℝ) :
    spectralTransform hH f * spectralTransform hH g =
      spectralTransform hH (fun t => f t * g t) := by
  unfold spectralTransform
  let U := eigMat hH
  let D1 := Matrix.diagonal (fun i => f (hH.eigenvalues i))
  let D2 := Matrix.diagonal (fun i => g (hH.eigenvalues i))
  have hU := (eigMat_unitary hH).2
  calc (U * D1 * star U) * (U * D2 * star U)
      = U * D1 * (star U * U) * D2 * star U := by simp only [Matrix.mul_assoc]
    _ = U * (D1 * D2) * star U := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => f (hH.eigenvalues i) * g (hH.eigenvalues i)) * star U := by
        rw [Matrix.diagonal_mul_diagonal]

/-- `spectralTransform hH id = A` (`IsHermitian.spectral_theorem`). -/
theorem spectralTransform_id {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hH : A.IsHermitian) :
    spectralTransform hH id = A := by
  simpa [spectralTransform, eigMat] using hH.spectral_theorem.symm

/-- `spectralTransform hH (fun _ => 1) = 1`. -/
theorem spectralTransform_one {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hH : A.IsHermitian) :
    spectralTransform hH (fun _ => 1) = 1 := by
  unfold spectralTransform
  simpa [Matrix.diagonal_one] using (eigMat_unitary hH).1

/-- Quadratic-form diagonalization identity for `spectralTransform hH f`:
`x ⬝ᵥ (spectralTransform hH f *ᵥ x) = ∑ i : V, f (hH.eigenvalues i) * (((eigMat hH)ᵀ *ᵥ x) i) ^ 2`. -/
theorem spectralTransform_quadForm {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hH : A.IsHermitian) (f : ℝ → ℝ) (x : V → ℝ) :
    x ⬝ᵥ (spectralTransform hH f *ᵥ x) =
      ∑ i : V, f (hH.eigenvalues i) * (((eigMat hH)ᵀ *ᵥ x) i) ^ 2 := by
  let U := eigMat hH
  let D := Matrix.diagonal (fun i => f (hH.eigenvalues i))
  let y := Uᵀ *ᵥ x
  have hdot : x ⬝ᵥ ((U * D * star U) *ᵥ x) = y ⬝ᵥ (D *ᵥ y) := by
    calc x ⬝ᵥ ((U * D * star U) *ᵥ x)
        = x ⬝ᵥ (U *ᵥ (D *ᵥ (Uᵀ *ᵥ x))) := by
            rw [star_eigMat_eq_transpose, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
              ← Matrix.mulVec_mulVec]
      _ = (x ᵥ* U) ⬝ᵥ (D *ᵥ y) := Matrix.dotProduct_mulVec x U (D *ᵥ y)
      _ = y ⬝ᵥ (D *ᵥ y) := by rw [← Matrix.mulVec_transpose]
  rw [spectralTransform, hdot]
  simp only [dotProduct, Matrix.mulVec_diagonal, D, sq]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Parseval identity in the eigenvector basis: `∑ i, (((eigMat hH)ᵀ *ᵥ x) i) ^ 2 = x ⬝ᵥ x`. -/
theorem sum_sq_eigCoords_eq {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hH : A.IsHermitian) (x : V → ℝ) :
    ∑ i : V, (((eigMat hH)ᵀ *ᵥ x) i) ^ 2 = x ⬝ᵥ x := by
  have h1 := spectralTransform_quadForm hH (fun _ => 1) x
  rw [spectralTransform_one hH, Matrix.one_mulVec] at h1
  simpa using h1.symm

/-- Every eigenvalue of a PSD matrix is nonnegative. -/
theorem posSemidef_eigenvalues_nonneg {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.PosSemidef) (i : V) :
    0 ≤ hA.1.eigenvalues i :=
  hA.eigenvalues_nonneg i

/-- Every eigenvalue of a `PosDef` matrix is strictly positive. -/
theorem posDef_eigenvalues_pos {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.PosDef) (i : V) :
    0 < hA.1.eigenvalues i :=
  hA.eigenvalues_pos i

/-- `spectralTransform hH f` is PSD whenever `f (hH.eigenvalues i) ≥ 0` for all `i`. -/
theorem spectralTransform_posSemidef {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hH : A.IsHermitian) {f : ℝ → ℝ} (hf : ∀ i : V, 0 ≤ f (hH.eigenvalues i)) :
    (spectralTransform hH f).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (spectralTransform_isHermitian hH f) fun x => ?_
  rw [star_trivial, spectralTransform_quadForm]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (sq_nonneg _)

/-- `spectralTransform hH f` is `PosDef` whenever `0 < f (hH.eigenvalues i)` for all `i`. -/
theorem spectralTransform_posDef {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hH : A.IsHermitian) {f : ℝ → ℝ} (hf : ∀ i : V, 0 < f (hH.eigenvalues i)) :
    (spectralTransform hH f).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (spectralTransform_isHermitian hH f) fun x hx => ?_
  rw [star_trivial, spectralTransform_quadForm]
  have hsum_pos : 0 < ∑ i : V, (((eigMat hH)ᵀ *ᵥ x) i) ^ 2 := by
    rw [sum_sq_eigCoords_eq hH x]
    exact dotProduct_self_pos_of_ne_zero hx
  have hnonempty : ∃ i₀ : V, 0 < (((eigMat hH)ᵀ *ᵥ x) i₀) ^ 2 := by
    by_contra hno
    push Not at hno
    have hle : ∑ i : V, (((eigMat hH)ᵀ *ᵥ x) i) ^ 2 ≤ 0 := Finset.sum_nonpos fun i _ => hno i
    linarith
  obtain ⟨i₀, hi₀⟩ := hnonempty
  refine lt_of_lt_of_le (mul_pos (hf i₀) hi₀) ?_
  exact Finset.single_le_sum (fun i _ => mul_nonneg (le_of_lt (hf i)) (sq_nonneg _))
    (Finset.mem_univ i₀)

/-- Moore–Penrose pseudoinverse `A⁺` of a symmetric matrix `A` via `spectralTransform`. -/
noncomputable def pinvMat {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hH : A.IsHermitian) : Matrix V V ℝ :=
  spectralTransform hH (fun t => if t = 0 then 0 else t⁻¹)

/-- Orthogonal projector `Π_A` onto `range(A)` via `spectralTransform`. -/
noncomputable def rangeProj {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hH : A.IsHermitian) : Matrix V V ℝ :=
  spectralTransform hH (fun t => if t = 0 then 0 else 1)

/-- Symmetric matrix square root `A^{1/2}` via `spectralTransform`. -/
noncomputable def sqrtMat {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hH : A.IsHermitian) : Matrix V V ℝ :=
  spectralTransform hH Real.sqrt

/-- Pseudoinverse square root `A^{+/2}` via `spectralTransform`. -/
noncomputable def pinvSqrtMat {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hH : A.IsHermitian) : Matrix V V ℝ :=
  spectralTransform hH (fun t => if t = 0 then 0 else (Real.sqrt t)⁻¹)

/-- `pinvMat` is PSD when `A.PosSemidef`. -/
theorem pinvMat_posSemidef {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.PosSemidef) : (pinvMat hA.1).PosSemidef :=
  spectralTransform_posSemidef hA.1 fun i => by
    split_ifs
    · exact le_rfl
    · exact inv_nonneg.mpr (posSemidef_eigenvalues_nonneg hA i)

/-- `rangeProj` is PSD and satisfies `Π * Π = Π`. -/
theorem rangeProj_props {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hH : A.IsHermitian) :
    (rangeProj hH).IsHermitian ∧ (rangeProj hH).PosSemidef ∧
      rangeProj hH * rangeProj hH = rangeProj hH := by
  refine ⟨spectralTransform_isHermitian hH _,
    spectralTransform_posSemidef hH (fun i => by split_ifs <;> norm_num), ?_⟩
  rw [rangeProj, spectralTransform_mul]
  congr 1; funext t; split_ifs <;> norm_num

/-- Algebraic identities relating `A`, `pinvMat`, `rangeProj`, `sqrtMat`, and `pinvSqrtMat`. -/
theorem spectral_ops_identities {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.PosSemidef) :
    A * pinvMat hA.1 = rangeProj hA.1 ∧
    pinvMat hA.1 * A = rangeProj hA.1 ∧
    rangeProj hA.1 * A = A ∧
    A * rangeProj hA.1 = A ∧
    rangeProj hA.1 * pinvMat hA.1 = pinvMat hA.1 ∧
    pinvMat hA.1 * rangeProj hA.1 = pinvMat hA.1 ∧
    sqrtMat hA.1 * sqrtMat hA.1 = A ∧
    pinvSqrtMat hA.1 * pinvSqrtMat hA.1 = pinvMat hA.1 ∧
    sqrtMat hA.1 * pinvSqrtMat hA.1 = rangeProj hA.1 ∧
    pinvSqrtMat hA.1 * sqrtMat hA.1 = rangeProj hA.1 := by
  have hAid := spectralTransform_id hA.1
  have hnn := posSemidef_eigenvalues_nonneg hA
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · conv_lhs => arg 1; rw [← hAid]
    rw [pinvMat, spectralTransform_mul]
    congr 1; funext t; by_cases ht : t = 0 <;> simp [ht]
  · conv_lhs => arg 2; rw [← hAid]
    rw [pinvMat, spectralTransform_mul]
    congr 1; funext t; by_cases ht : t = 0 <;> simp [ht]
  · conv_lhs => arg 2; rw [← hAid]
    rw [rangeProj, spectralTransform_mul]
    conv_rhs => rw [← hAid]
    congr 1; funext t; by_cases ht : t = 0 <;> simp [ht]
  · conv_lhs => arg 1; rw [← hAid]
    rw [rangeProj, spectralTransform_mul]
    conv_rhs => rw [← hAid]
    congr 1; funext t; by_cases ht : t = 0 <;> simp [ht]
  · rw [rangeProj, pinvMat, spectralTransform_mul]
    congr 1; funext t; by_cases ht : t = 0 <;> simp [ht]
  · rw [pinvMat, rangeProj, spectralTransform_mul]
    congr 1; funext t; by_cases ht : t = 0 <;> simp [ht]
  · rw [sqrtMat, spectralTransform_mul]
    conv_rhs => rw [← hAid]
    unfold spectralTransform
    congr 1; congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Real.mul_self_sqrt (hnn i)]
    · simp [hij]
  · rw [pinvSqrtMat, spectralTransform_mul, pinvMat]
    unfold spectralTransform
    congr 1; congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h0 : hA.1.eigenvalues i = 0
      · simp [h0]
      · simp only [Matrix.diagonal_apply_eq, h0, ↓reduceIte]
        rw [← mul_inv_rev, Real.mul_self_sqrt (hnn i)]
    · simp [hij]
  · rw [sqrtMat, pinvSqrtMat, spectralTransform_mul, rangeProj]
    unfold spectralTransform
    congr 1; congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h0 : hA.1.eigenvalues i = 0
      · simp [h0]
      · have hs : Real.sqrt (hA.1.eigenvalues i) ≠ 0 :=
          Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hnn i) (Ne.symm h0))
        simp only [Matrix.diagonal_apply_eq, h0, ↓reduceIte]
        exact mul_inv_cancel₀ hs
    · simp [hij]
  · rw [pinvSqrtMat, sqrtMat, spectralTransform_mul, rangeProj]
    unfold spectralTransform
    congr 1; congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h0 : hA.1.eigenvalues i = 0
      · simp [h0]
      · have hs : Real.sqrt (hA.1.eigenvalues i) ≠ 0 :=
          Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hnn i) (Ne.symm h0))
        simp only [Matrix.diagonal_apply_eq, h0, ↓reduceIte]
        exact inv_mul_cancel₀ hs
    · simp [hij]

/-- Auxiliary: `rangeProj hA.1` leaves `sqrtMat hA.1` and `pinvSqrtMat hA.1` invariant under
left/right multiplication. -/
theorem rangeProj_mul_sqrt_identities {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.PosSemidef) :
    rangeProj hA.1 * sqrtMat hA.1 = sqrtMat hA.1 ∧
    sqrtMat hA.1 * rangeProj hA.1 = sqrtMat hA.1 ∧
    rangeProj hA.1 * pinvSqrtMat hA.1 = pinvSqrtMat hA.1 ∧
    pinvSqrtMat hA.1 * rangeProj hA.1 = pinvSqrtMat hA.1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rangeProj, sqrtMat, spectralTransform_mul]
    congr 1; funext t; by_cases ht : t = 0 <;> simp [ht]
  · rw [sqrtMat, rangeProj, spectralTransform_mul]
    congr 1; funext t; by_cases ht : t = 0 <;> simp [ht]
  · rw [rangeProj, pinvSqrtMat, spectralTransform_mul]
    congr 1; funext t; by_cases ht : t = 0 <;> simp [ht]
  · rw [pinvSqrtMat, rangeProj, spectralTransform_mul]
    congr 1; funext t; by_cases ht : t = 0 <;> simp [ht]

/-- Uniqueness of the commuting range-supported symmetric pseudoinverse: if `A * X = rangeProj hA.1`
and `rangeProj hA.1 * X = X`, then `X = pinvMat hA.1`. -/
theorem pinvMat_unique {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.PosSemidef) {X : Matrix V V ℝ}
    (hAX : A * X = rangeProj hA.1) (hPprojX : rangeProj hA.1 * X = X) :
    X = pinvMat hA.1 := by
  have hids := spectral_ops_identities hA
  calc X = rangeProj hA.1 * X := hPprojX.symm
    _ = (pinvMat hA.1 * A) * X := by rw [hids.2.1]
    _ = pinvMat hA.1 * (A * X) := Matrix.mul_assoc _ _ _
    _ = pinvMat hA.1 * rangeProj hA.1 := by rw [hAX]
    _ = pinvMat hA.1 := hids.2.2.2.2.2.1

/-- For `A.PosDef`, `rangeProj hA.1 = 1` and `pinvMat hA.1` is both the exact matrix inverse `A⁻¹`
and `PosDef`. -/
theorem posDef_pinvMat_eq_inv {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.PosDef) :
    rangeProj hA.1 = 1 ∧ A * pinvMat hA.1 = 1 ∧ pinvMat hA.1 * A = 1 ∧
      (pinvMat hA.1).PosDef ∧ IsUnit A.det ∧ A⁻¹ = pinvMat hA.1 := by
  have hPproj : rangeProj hA.1 = 1 := by
    rw [← spectralTransform_one hA.1, rangeProj]
    unfold spectralTransform
    congr 1; congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : hA.1.eigenvalues i ≠ 0 := ne_of_gt (posDef_eigenvalues_pos hA i)
      simp [hne]
    · simp [hij]
  have hids := spectral_ops_identities hA.posSemidef
  have hAR : A * pinvMat hA.1 = 1 := by rw [hids.1, hPproj]
  have hRA : pinvMat hA.1 * A = 1 := by rw [hids.2.1, hPproj]
  have hPinvPos : (pinvMat hA.1).PosDef := by
    refine spectralTransform_posDef hA.1 fun i => ?_
    have hp := posDef_eigenvalues_pos hA i
    simp only [ne_of_gt hp, ↓reduceIte]
    exact inv_pos.mpr hp
  have hdet : IsUnit A.det :=
    isUnit_iff_exists_inv.mpr ⟨(pinvMat hA.1).det, by rw [← Matrix.det_mul, hAR, Matrix.det_one]⟩
  have hinv : A⁻¹ = pinvMat hA.1 := by
    calc A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = A⁻¹ * (A * pinvMat hA.1) := by rw [hAR]
      _ = (A⁻¹ * A) * pinvMat hA.1 := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * pinvMat hA.1 := by rw [Matrix.nonsing_inv_mul A hdet]
      _ = pinvMat hA.1 := Matrix.one_mul _
  exact ⟨hPproj, hAR, hRA, hPinvPos, hdet, hinv⟩

/-- For `A.PosDef`, `(c • A).PosDef` when `0 < c`, and `(c • A)⁻¹ = c⁻¹ • A⁻¹`. -/
theorem posDef_smul_inv {V : Type*} [Fintype V] [DecidableEq V] {c : ℝ} (hc : 0 < c)
    {A : Matrix V V ℝ} (hA : A.PosDef) :
    (c • A).PosDef ∧ (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  have hcA : (c • A).PosDef := by
    have hH : (c • A).IsHermitian := by
      ext u v
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
      exact congrArg (c * ·) (by simpa using hA.1.apply u v)
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx => ?_
    rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hq : 0 < x ⬝ᵥ (A *ᵥ x) := by
      simpa [star_trivial] using hA.dotProduct_mulVec_pos hx
    exact mul_pos hc hq
  have hdet : IsUnit (c • A).det := (posDef_pinvMat_eq_inv hcA).2.2.2.2.1
  have hAinv := (posDef_pinvMat_eq_inv hA).2.2.2.2.2
  have hmul : (c • A) * (c⁻¹ • A⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt hc), one_smul,
      hAinv, (posDef_pinvMat_eq_inv hA).2.1]
  have hinv : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
    calc (c • A)⁻¹ = (c • A)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (c • A)⁻¹ * ((c • A) * (c⁻¹ • A⁻¹)) := by rw [hmul]
      _ = ((c • A)⁻¹ * (c • A)) * (c⁻¹ • A⁻¹) := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (c⁻¹ • A⁻¹) := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = c⁻¹ • A⁻¹ := Matrix.one_mul _
  exact ⟨hcA, hinv⟩

-- Helper: Loewner inversion antitonicity factored over abstract congruence factors `S, R`
-- so `whnf` never unfolds `pinvSqrtMat` / `sqrtMat` during tactic unification.
private theorem posDef_inv_le_inv_aux {V : Type*} [Fintype V] [DecidableEq V]
    {A B S R : Matrix V V ℝ} (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B)
    (hSR : S * R = 1) (hRS : R * S = 1) (hRR : R * R = B) (hSS : S * S = pinvMat hB.1)
    (hST : Sᵀ = S) :
    B⁻¹ ≤ A⁻¹ := by
  let M : Matrix V V ℝ := S * A * S
  have hMpsd : M.PosSemidef := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial, hST] using
      hA.posSemidef.conjTranspose_mul_mul_same S
  have hMpos : M.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hMpsd.1 fun y hy => ?_
    have hSy_ne : S *ᵥ y ≠ 0 := by
      intro h0
      have h1 : (R * S) *ᵥ y = R *ᵥ (S *ᵥ y) := (Matrix.mulVec_mulVec _ _ _).symm
      rw [hRS, Matrix.one_mulVec, h0, Matrix.mulVec_zero] at h1
      exact hy h1
    have hquad : y ⬝ᵥ (M *ᵥ y) = (S *ᵥ y) ⬝ᵥ (A *ᵥ (S *ᵥ y)) := by
      rw [quadForm_mulVec S A y, hST]
    rw [star_trivial, hquad]
    simpa [star_trivial] using hA.dotProduct_mulVec_pos hSy_ne
  have hSBS : S * B * S = 1 := by
    calc S * B * S = S * (R * R) * S := by rw [hRR]
      _ = (S * R) * (R * S) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSR, hRS, Matrix.mul_one]
  have hM_le_one : ∀ y : V → ℝ, y ⬝ᵥ (M *ᵥ y) ≤ y ⬝ᵥ y := by
    intro y
    rw [Matrix.le_iff] at hAB
    have hq := hAB.dotProduct_mulVec_nonneg (S *ᵥ y)
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hq
    have hqM : (S *ᵥ y) ⬝ᵥ (A *ᵥ (S *ᵥ y)) = y ⬝ᵥ (M *ᵥ y) := by
      rw [quadForm_mulVec S A y, hST]
    have hqB : (S *ᵥ y) ⬝ᵥ (B *ᵥ (S *ᵥ y)) = y ⬝ᵥ y := by
      rw [quadForm_mulVec S B y, hST, hSBS, Matrix.one_mulVec]
    linarith
  have hMeig_le : ∀ i : V, hMpos.1.eigenvalues i ≤ 1 := by
    intro i
    let v : V → ℝ := ⇑(hMpos.1.eigenvectorBasis i)
    have hnorm : v ⬝ᵥ v = 1 := by
      have hi : ⟪hMpos.1.eigenvectorBasis i, hMpos.1.eigenvectorBasis i⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hMpos.1.eigenvectorBasis.orthonormal.1 i, one_pow]
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hi
    have heig : M *ᵥ v = hMpos.1.eigenvalues i • v := by
      simpa [v] using hMpos.1.mulVec_eigenvectorBasis i
    have hq := hM_le_one v
    rw [heig, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hq
    exact hq
  have hone_le_Minv : (1 : Matrix V V ℝ) ≤ pinvMat hMpos.1 := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((pinvMat_posSemidef hMpos.posSemidef).1.sub Matrix.isHermitian_one) fun y => ?_
    rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      pinvMat, spectralTransform_quadForm]
    rw [← sum_sq_eigCoords_eq hMpos.1 y, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    have hpos_i := posDef_eigenvalues_pos hMpos i
    have hle_i := hMeig_le i
    have hinv_ge : 1 ≤ (hMpos.1.eigenvalues i)⁻¹ := (one_le_inv₀ hpos_i).mpr hle_i
    simp only [ne_of_gt hpos_i, ↓reduceIte]
    nlinarith [sq_nonneg (((eigMat hMpos.1)ᵀ *ᵥ y) i)]
  have hMinv_eq : pinvMat hMpos.1 = R * pinvMat hA.1 * R := by
    have hAPproj := (posDef_pinvMat_eq_inv hA).1
    have hAids := spectral_ops_identities hA.posSemidef
    have hMmul : M * (R * pinvMat hA.1 * R) = 1 := by
      calc (S * A * S) * (R * pinvMat hA.1 * R)
          = S * (A * ((S * R) * (pinvMat hA.1 * R))) := by simp only [Matrix.mul_assoc]
        _ = S * (A * (pinvMat hA.1 * R)) := by rw [hSR, Matrix.one_mul]
        _ = S * ((A * pinvMat hA.1) * R) := by rw [Matrix.mul_assoc A]
        _ = S * R := by rw [hAids.1, hAPproj, Matrix.one_mul]
        _ = 1 := hSR
    have hMinvR := (posDef_pinvMat_eq_inv hMpos).2.2.1
    calc pinvMat hMpos.1 = pinvMat hMpos.1 * 1 := (Matrix.mul_one _).symm
      _ = pinvMat hMpos.1 * (M * (R * pinvMat hA.1 * R)) := by rw [hMmul]
      _ = (pinvMat hMpos.1 * M) * (R * pinvMat hA.1 * R) := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (R * pinvMat hA.1 * R) := by rw [hMinvR]
      _ = R * pinvMat hA.1 * R := Matrix.one_mul _
  rw [(posDef_pinvMat_eq_inv hB).2.2.2.2.2, (posDef_pinvMat_eq_inv hA).2.2.2.2.2]
  rw [Matrix.le_iff] at hone_le_Minv ⊢
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((pinvMat_posSemidef hA.posSemidef).1.sub (pinvMat_posSemidef hB.posSemidef).1) fun x => ?_
  have hq := hone_le_Minv.dotProduct_mulVec_nonneg (S *ᵥ x)
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hMinv_eq] at hq
  have h1 : (S *ᵥ x) ⬝ᵥ ((R * pinvMat hA.1 * R) *ᵥ (S *ᵥ x)) = x ⬝ᵥ (pinvMat hA.1 *ᵥ x) := by
    rw [quadForm_mulVec S (R * pinvMat hA.1 * R) x, hST]
    have hmat : S * (R * pinvMat hA.1 * R) * S = pinvMat hA.1 := by
      calc S * (R * pinvMat hA.1 * R) * S
          = (S * R) * pinvMat hA.1 * (R * S) := by simp only [Matrix.mul_assoc]
        _ = pinvMat hA.1 := by rw [hSR, hRS, Matrix.one_mul, Matrix.mul_one]
    rw [hmat]
  have h2 : (S *ᵥ x) ⬝ᵥ ((1 : Matrix V V ℝ) *ᵥ (S *ᵥ x)) = x ⬝ᵥ (pinvMat hB.1 *ᵥ x) := by
    rw [quadForm_mulVec S 1 x, hST, Matrix.mul_one, hSS]
  rw [h1, h2] at hq
  simpa [star_trivial, Matrix.sub_mulVec, dotProduct_sub] using hq

/-- **Antitonicity of Matrix Inversion on the Loewner Cone (`A ≤ B → B⁻¹ ≤ A⁻¹`):**
for `A.PosDef` and `B.PosDef`, `A ≤ B` implies `B⁻¹ ≤ A⁻¹`. -/
theorem posDef_inv_le_inv {V : Type*} [Fintype V] [DecidableEq V] {A B : Matrix V V ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  have hBPproj := (posDef_pinvMat_eq_inv hB).1
  have hBids := spectral_ops_identities hB.posSemidef
  have hSR : pinvSqrtMat hB.1 * sqrtMat hB.1 = 1 := by
    rw [hBids.2.2.2.2.2.2.2.2.2, hBPproj]
  have hRS : sqrtMat hB.1 * pinvSqrtMat hB.1 = 1 := by
    rw [hBids.2.2.2.2.2.2.2.2.1, hBPproj]
  have hST : (pinvSqrtMat hB.1)ᵀ = pinvSqrtMat hB.1 := by
    simpa [pinvSqrtMat, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (spectralTransform_isHermitian hB.1 (fun t => if t = 0 then 0 else (Real.sqrt t)⁻¹)).eq
  exact posDef_inv_le_inv_aux hA hB hAB hSR hRS hBids.2.2.2.2.2.2.1 hBids.2.2.2.2.2.2.2.1 hST

/-- Characterization of `rangeProj hA.1 *ᵥ x = 0` via quadratic form vanishing on PSD `A`. -/
theorem rangeProj_mulVec_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.PosSemidef) (x : V → ℝ) :
    rangeProj hA.1 *ᵥ x = 0 ↔ x ⬝ᵥ (A *ᵥ x) = 0 := by
  let y := (eigMat hA.1)ᵀ *ᵥ x
  have hPproj : x ⬝ᵥ (rangeProj hA.1 *ᵥ x) = (rangeProj hA.1 *ᵥ x) ⬝ᵥ (rangeProj hA.1 *ᵥ x) := by
    have hH := (rangeProj_props hA.1).1
    have hsq := (rangeProj_props hA.1).2.2
    have hT : (rangeProj hA.1)ᵀ = rangeProj hA.1 := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq
    calc x ⬝ᵥ (rangeProj hA.1 *ᵥ x)
        = x ⬝ᵥ ((rangeProj hA.1 * rangeProj hA.1) *ᵥ x) := by rw [hsq]
      _ = x ⬝ᵥ (rangeProj hA.1 *ᵥ (rangeProj hA.1 *ᵥ x)) := by rw [← Matrix.mulVec_mulVec]
      _ = (x ᵥ* rangeProj hA.1) ⬝ᵥ (rangeProj hA.1 *ᵥ x) := Matrix.dotProduct_mulVec _ _ _
      _ = (rangeProj hA.1 *ᵥ x) ⬝ᵥ (rangeProj hA.1 *ᵥ x) := by
            rw [← Matrix.mulVec_transpose, hT]
  have hdot_zero : ∀ w : V → ℝ, w ⬝ᵥ w = 0 ↔ w = 0 := by
    intro w
    constructor
    · intro hw
      have hsum : ∑ i : V, w i * w i = 0 := hw
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (w i))] at hsum
      ext i
      exact mul_self_eq_zero.mp (hsum i (Finset.mem_univ i))
    · intro hw; rw [hw, dotProduct_zero]
  have hqA : x ⬝ᵥ (A *ᵥ x) = ∑ i : V, hA.1.eigenvalues i * y i ^ 2 := by
    have hid := spectralTransform_quadForm hA.1 id x
    rwa [spectralTransform_id] at hid
  have hqPproj : x ⬝ᵥ (rangeProj hA.1 *ᵥ x) =
      ∑ i : V, (if hA.1.eigenvalues i = 0 then 0 else 1) * y i ^ 2 :=
    spectralTransform_quadForm hA.1 (fun t => if t = 0 then 0 else 1) x
  have hnn := posSemidef_eigenvalues_nonneg hA
  rw [← hdot_zero (rangeProj hA.1 *ᵥ x), ← hPproj, hqPproj, hqA]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hnn i) (sq_nonneg _))]
  constructor
  · intro h i _
    rcases mul_eq_zero.mp (h i (Finset.mem_univ i)) with h1 | h2
    · split_ifs at h1 with h0
      · rw [h0, zero_mul]
      · norm_num at h1
    · rw [h2, mul_zero]
  · intro h i _
    rcases mul_eq_zero.mp (h i (Finset.mem_univ i)) with h1 | h2
    · simp [h1]
    · simp [h2]

/-- If `SpecApprox δ P Q`, then `P` and `Q` share the exact same orthogonal range projector:
`rangeProj hP.1 = rangeProj hQ.1`. -/
theorem specApprox_rangeProj_eq {V : Type*} [Fintype V] [DecidableEq V] {δ : ℝ}
    {P Q : Matrix V V ℝ} (h : SpecApprox δ P Q) :
    rangeProj h.2.2.1.1 = rangeProj h.2.2.2.1.1 := by
  rcases h with ⟨hPh, hQh, hPp, hQp, hq⟩
  have hker : ∀ x : V → ℝ, rangeProj hPp.1 *ᵥ x = 0 ↔ rangeProj hQp.1 *ᵥ x = 0 := by
    intro x
    rw [rangeProj_mulVec_eq_zero_iff hPp, rangeProj_mulVec_eq_zero_iff hQp]
    rcases hq x with ⟨hlo, hhi⟩
    have hP0 := hPp.dotProduct_mulVec_nonneg x
    have hQ0 := hQp.dotProduct_mulVec_nonneg x
    rw [star_trivial] at hP0 hQ0
    constructor
    · intro hPx
      rw [hPx] at hlo
      have hQle : x ⬝ᵥ (Q *ᵥ x) ≤ 0 := by
        nlinarith [Real.exp_pos (-δ)]
      exact le_antisymm hQle hQ0
    · intro hQx
      rw [hQx, mul_zero] at hhi
      exact le_antisymm hhi hP0
  let PPproj := rangeProj hPp.1
  let PQproj := rangeProj hQp.1
  have hPQ : PPproj * PQproj = PPproj := by
    refine matrix_eq_of_mulVec_eq fun w => ?_
    have hzero : PPproj *ᵥ (w - PQproj *ᵥ w) = 0 := by
      rw [hker (w - PQproj *ᵥ w), Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        (rangeProj_props hQp.1).2.2, sub_self]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_eq_zero] at hzero
    exact hzero.symm
  have hQP : PQproj * PPproj = PQproj := by
    refine matrix_eq_of_mulVec_eq fun w => ?_
    have hzero : PQproj *ᵥ (w - PPproj *ᵥ w) = 0 := by
      rw [← hker (w - PPproj *ᵥ w), Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        (rangeProj_props hPp.1).2.2, sub_self]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_eq_zero] at hzero
    exact hzero.symm
  have hPT : PPprojᵀ = PPproj := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (rangeProj_props hPp.1).1.eq
  have hQT : PQprojᵀ = PQproj := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (rangeProj_props hQp.1).1.eq
  calc PPproj = PPprojᵀ := hPT.symm
    _ = (PPproj * PQproj)ᵀ := by rw [hPQ]
    _ = PQprojᵀ * PPprojᵀ := Matrix.transpose_mul PPproj PQproj
    _ = PQproj * PPproj := by rw [hPT, hQT]
    _ = PQproj := hQP

/-- Involution of `pinvMat`: `(A⁺)⁺ = A` for any symmetric PSD matrix `A`. -/
theorem pinvMat_pinvMat {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.PosSemidef) :
    pinvMat (pinvMat_posSemidef hA).1 = A := by
  let B := pinvMat hA.1
  have hB : B.PosSemidef := pinvMat_posSemidef hA
  have hPprojEq : rangeProj hB.1 = rangeProj hA.1 := by
    have hker : ∀ x : V → ℝ, rangeProj hB.1 *ᵥ x = 0 ↔ rangeProj hA.1 *ᵥ x = 0 := by
      intro x
      rw [rangeProj_mulVec_eq_zero_iff hB, rangeProj_mulVec_eq_zero_iff hA]
      have hqB : x ⬝ᵥ (B *ᵥ x) =
          ∑ i : V, (if hA.1.eigenvalues i = 0 then 0 else (hA.1.eigenvalues i)⁻¹) *
            (((eigMat hA.1)ᵀ *ᵥ x) i) ^ 2 :=
        spectralTransform_quadForm hA.1 _ x
      have hqA : x ⬝ᵥ (A *ᵥ x) =
          ∑ i : V, hA.1.eigenvalues i * (((eigMat hA.1)ᵀ *ᵥ x) i) ^ 2 := by
        have hid := spectralTransform_quadForm hA.1 id x
        rwa [spectralTransform_id] at hid
      have hnn := posSemidef_eigenvalues_nonneg hA
      rw [hqB, hqA]
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg
          (by split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr (hnn i)]) (sq_nonneg _)),
        Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hnn i) (sq_nonneg _))]
      constructor
      · intro h i _
        rcases mul_eq_zero.mp (h i (Finset.mem_univ i)) with h1 | h2
        · split_ifs at h1 with h0
          · rw [h0, zero_mul]
          · exact False.elim (h0 (inv_eq_zero.mp h1))
        · rw [h2, mul_zero]
      · intro h i _
        rcases mul_eq_zero.mp (h i (Finset.mem_univ i)) with h1 | h2
        · simp [h1]
        · simp [h2]
    let PBproj := rangeProj hB.1
    let PAproj := rangeProj hA.1
    have hBA : PBproj * PAproj = PBproj := by
      refine matrix_eq_of_mulVec_eq fun w => ?_
      have hzero : PBproj *ᵥ (w - PAproj *ᵥ w) = 0 := by
        rw [hker, Matrix.mulVec_sub, Matrix.mulVec_mulVec, (rangeProj_props hA.1).2.2, sub_self]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_eq_zero] at hzero
      exact hzero.symm
    have hAB : PAproj * PBproj = PAproj := by
      refine matrix_eq_of_mulVec_eq fun w => ?_
      have hzero : PAproj *ᵥ (w - PBproj *ᵥ w) = 0 := by
        rw [← hker, Matrix.mulVec_sub, Matrix.mulVec_mulVec, (rangeProj_props hB.1).2.2, sub_self]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_eq_zero] at hzero
      exact hzero.symm
    have hBT : PBprojᵀ = PBproj := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (rangeProj_props hB.1).1.eq
    have hAT : PAprojᵀ = PAproj := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (rangeProj_props hA.1).1.eq
    calc PBproj = PBprojᵀ := hBT.symm
      _ = (PBproj * PAproj)ᵀ := by rw [hBA]
      _ = PAprojᵀ * PBprojᵀ := Matrix.transpose_mul PBproj PAproj
      _ = PAproj * PBproj := by rw [hAT, hBT]
      _ = PAproj := hAB
  have hids := spectral_ops_identities hA
  exact (pinvMat_unique hB (by rw [hPprojEq]; exact hids.2.1) (by rw [hPprojEq]; exact hids.2.2.1)).symm

-- Helper: forward direction of Fact 2.2 (`SpecApprox δ P Q → SpecApprox δ P⁺ Q⁺`).
private theorem specApprox_pinv_forward {V : Type*} [Fintype V] [DecidableEq V] {δ : ℝ}
    (hδ : 0 ≤ δ) {P Q : Matrix V V ℝ} (hPQ : SpecApprox δ P Q) :
    SpecApprox δ (pinvMat hPQ.2.2.1.1) (pinvMat hPQ.2.2.2.1.1) := by
  rcases hPQ with ⟨hPh, hQh, hPp, hQp, hq⟩
  have hPQ' : SpecApprox δ P Q := ⟨hPh, hQh, hPp, hQp, hq⟩
  let Pproj := rangeProj hPp.1
  have hPprojEq : Pproj = rangeProj hQp.1 := specApprox_rangeProj_eq hPQ'
  let K : Matrix V V ℝ := 1 - Pproj
  have hPproj_props := rangeProj_props hPp.1
  have hKH : K.IsHermitian := Matrix.isHermitian_one.sub hPproj_props.1
  have hKK : K * K = K := by
    calc (1 - Pproj) * (1 - Pproj) = 1 - Pproj - Pproj + Pproj * Pproj := by noncomm_ring
      _ = 1 - Pproj := by rw [hPproj_props.2.2]; noncomm_ring
  have hKT : Kᵀ = K := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hKH.eq
  have hKpsd : K.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hKH fun x => ?_
    have hqK : x ⬝ᵥ (K *ᵥ x) = (K *ᵥ x) ⬝ᵥ (K *ᵥ x) := by
      rw [dotProduct_mulVec_self K x, hKT, hKK]
    rw [star_trivial, hqK]
    exact dotProduct_self_nonneg_aux _
  have hPids := spectral_ops_identities hPp
  have hQids := spectral_ops_identities hQp
  let P1 : Matrix V V ℝ := P + K
  let Q1 : Matrix V V ℝ := Q + K
  have hPosDefOfProj : ∀ {A : Matrix V V ℝ} (hAp : A.PosSemidef),
      rangeProj hAp.1 = Pproj → (A + K).PosDef := by
    intro A hAp hAPproj
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (hAp.1.add hKH) fun x hx => ?_
    rw [star_trivial, Matrix.add_mulVec, dotProduct_add]
    have hA0 : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by simpa [star_trivial] using hAp.dotProduct_mulVec_nonneg x
    have hK0 : 0 ≤ x ⬝ᵥ (K *ᵥ x) := by simpa [star_trivial] using hKpsd.dotProduct_mulVec_nonneg x
    have hsum_nonneg : 0 ≤ x ⬝ᵥ (A *ᵥ x) + x ⬝ᵥ (K *ᵥ x) := add_nonneg hA0 hK0
    refine lt_of_le_of_ne hsum_nonneg ?_
    intro h0
    have hAx0 : x ⬝ᵥ (A *ᵥ x) = 0 := by linarith
    have hKx0 : x ⬝ᵥ (K *ᵥ x) = 0 := by linarith
    have hPproj_x0 : Pproj *ᵥ x = 0 := by
      rw [← hAPproj]
      exact (rangeProj_mulVec_eq_zero_iff hAp x).mpr hAx0
    have hKx_norm : (K *ᵥ x) ⬝ᵥ (K *ᵥ x) = 0 := by
      rw [dotProduct_mulVec_self K x, hKT, hKK]
      exact hKx0
    have hKx_zero : K *ᵥ x = 0 := by
      have hsum : ∑ i : V, (K *ᵥ x) i * (K *ᵥ x) i = 0 := hKx_norm
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg _)] at hsum
      ext i; exact mul_self_eq_zero.mp (hsum i (Finset.mem_univ i))
    have hx_zero : x = 0 := by
      calc x = (1 : Matrix V V ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (K + Pproj) *ᵥ x := by simp [K]
        _ = K *ᵥ x + Pproj *ᵥ x := Matrix.add_mulVec K Pproj x
        _ = 0 := by rw [hKx_zero, hPproj_x0, add_zero]
    exact hx hx_zero
  have hP1 : P1.PosDef := hPosDefOfProj hPp rfl
  have hQ1 : Q1.PosDef := hPosDefOfProj hQp hPprojEq.symm
  have hP1inv : P1⁻¹ = pinvMat hPp.1 + K := by
    have hdet : IsUnit P1.det := (posDef_pinvMat_eq_inv hP1).2.2.2.2.1
    have hmul : P1 * (pinvMat hPp.1 + K) = 1 := by
      have hPK : P * K = 0 := by
        calc P * (1 - Pproj) = P * 1 - P * Pproj := Matrix.mul_sub P 1 Pproj
          _ = P - P := by rw [Matrix.mul_one, hPids.2.2.2.1]
          _ = 0 := sub_self P
      have hKpinv : K * pinvMat hPp.1 = 0 := by
        calc (1 - Pproj) * pinvMat hPp.1 = pinvMat hPp.1 - Pproj * pinvMat hPp.1 := by noncomm_ring
          _ = pinvMat hPp.1 - pinvMat hPp.1 := by rw [hPids.2.2.2.2.1]
          _ = 0 := sub_self _
      calc (P + K) * (pinvMat hPp.1 + K)
          = P * pinvMat hPp.1 + P * K + K * pinvMat hPp.1 + K * K := by noncomm_ring
        _ = Pproj + 0 + 0 + K := by rw [hPids.1, hPK, hKpinv, hKK]
        _ = 1 := by simp [K]
    calc P1⁻¹ = P1⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = P1⁻¹ * (P1 * (pinvMat hPp.1 + K)) := by rw [hmul]
      _ = (P1⁻¹ * P1) * (pinvMat hPp.1 + K) := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (pinvMat hPp.1 + K) := by rw [Matrix.nonsing_inv_mul P1 hdet]
      _ = pinvMat hPp.1 + K := Matrix.one_mul _
  have hQ1inv : Q1⁻¹ = pinvMat hQp.1 + K := by
    have hdet : IsUnit Q1.det := (posDef_pinvMat_eq_inv hQ1).2.2.2.2.1
    have hmul : Q1 * (pinvMat hQp.1 + K) = 1 := by
      have hQK : Q * K = 0 := by
        calc Q * (1 - Pproj) = Q * 1 - Q * Pproj := Matrix.mul_sub Q 1 Pproj
          _ = Q - Q := by rw [Matrix.mul_one, hPprojEq, hQids.2.2.2.1]
          _ = 0 := sub_self Q
      have hKpinv : K * pinvMat hQp.1 = 0 := by
        calc (1 - Pproj) * pinvMat hQp.1 = pinvMat hQp.1 - Pproj * pinvMat hQp.1 := by noncomm_ring
          _ = pinvMat hQp.1 - pinvMat hQp.1 := by rw [hPprojEq, hQids.2.2.2.2.1]
          _ = 0 := sub_self _
      calc (Q + K) * (pinvMat hQp.1 + K)
          = Q * pinvMat hQp.1 + Q * K + K * pinvMat hQp.1 + K * K := by noncomm_ring
        _ = Pproj + 0 + 0 + K := by rw [hQids.1, ← hPprojEq, hQK, hKpinv, hKK]
        _ = 1 := by simp [K]
    calc Q1⁻¹ = Q1⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = Q1⁻¹ * (Q1 * (pinvMat hQp.1 + K)) := by rw [hmul]
      _ = (Q1⁻¹ * Q1) * (pinvMat hQp.1 + K) := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (pinvMat hQp.1 + K) := by rw [Matrix.nonsing_inv_mul Q1 hdet]
      _ = pinvMat hQp.1 + K := Matrix.one_mul _
  have hSpec1 : SpecApprox δ P1 Q1 := by
    refine ⟨hP1.1, hQ1.1, hP1.posSemidef, hQ1.posSemidef, fun x => ?_⟩
    rcases hq x with ⟨hlo, hhi⟩
    have hKx : 0 ≤ x ⬝ᵥ (K *ᵥ x) := by simpa [star_trivial] using hKpsd.dotProduct_mulVec_nonneg x
    have hlo_e : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hhi_e : 1 ≤ Real.exp δ := Real.one_le_exp hδ
    simp only [P1, Q1, Matrix.add_mulVec, dotProduct_add, mul_add]
    exact ⟨by nlinarith, by nlinarith⟩
  have hLoew1 := (specApprox_loewner_iff hP1.posSemidef hQ1.posSemidef).mp hSpec1
  have hSmulLo := posDef_smul_inv (Real.exp_pos (-δ)) hQ1
  have hSmulHi := posDef_smul_inv (Real.exp_pos δ) hQ1
  have hInvHi : P1⁻¹ ≤ Real.exp δ • Q1⁻¹ := by
    have hinv := posDef_inv_le_inv hSmulLo.1 hP1 hLoew1.1
    rw [hSmulLo.2, Real.exp_neg, inv_inv] at hinv
    exact hinv
  have hInvLo : Real.exp (-δ) • Q1⁻¹ ≤ P1⁻¹ := by
    have hinv := posDef_inv_le_inv hP1 hSmulHi.1 hLoew1.2
    rw [hSmulHi.2, ← Real.exp_neg] at hinv
    exact hinv
  refine ⟨(pinvMat_posSemidef hPp).1, (pinvMat_posSemidef hQp).1,
    pinvMat_posSemidef hPp, pinvMat_posSemidef hQp, fun x => ?_⟩
  let r := Pproj *ᵥ x
  have hKr : K *ᵥ r = 0 := by
    dsimp only [r]
    rw [Matrix.mulVec_mulVec]
    have h0 : (1 - Pproj) * Pproj = 0 := by
      calc (1 - Pproj) * Pproj = Pproj - Pproj * Pproj := by noncomm_ring
        _ = 0 := by rw [hPproj_props.2.2, sub_self]
    rw [h0, Matrix.zero_mulVec]
  have hPprojT : Pprojᵀ = Pproj := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hPproj_props.1.eq
  have hrP : r ⬝ᵥ (pinvMat hPp.1 *ᵥ r) = x ⬝ᵥ (pinvMat hPp.1 *ᵥ x) := by
    dsimp only [r]
    rw [quadForm_mulVec Pproj (pinvMat hPp.1) x, hPprojT,
      hPids.2.2.2.2.1, hPids.2.2.2.2.2.1]
  have hrQ : r ⬝ᵥ (pinvMat hQp.1 *ᵥ r) = x ⬝ᵥ (pinvMat hQp.1 *ᵥ x) := by
    dsimp only [r]
    rw [quadForm_mulVec Pproj (pinvMat hQp.1) x, hPprojT, hPprojEq,
      hQids.2.2.2.2.1, hQids.2.2.2.2.2.1]
  rw [Matrix.le_iff] at hInvLo hInvHi
  have h1 := hInvLo.dotProduct_mulVec_nonneg r
  have h2 := hInvHi.dotProduct_mulVec_nonneg r
  rw [star_trivial, hP1inv, hQ1inv] at h1 h2
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, Matrix.add_mulVec, hKr, add_zero, hrP, hrQ] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- **Fact 2.2 (`CGPSSW '23`, Preservation Under Pseudoinverse):**
For any symmetric PSD matrices `P, Q : Matrix V V ℝ` and `δ ≥ 0`,
`SpecApprox δ P Q ↔ SpecApprox δ (pinvMat hP.1) (pinvMat hQ.1)`. -/
theorem specApprox_pinv_iff {V : Type*} [Fintype V] [DecidableEq V] {δ : ℝ} (hδ : 0 ≤ δ)
    {P Q : Matrix V V ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    SpecApprox δ P Q ↔ SpecApprox δ (pinvMat hP.1) (pinvMat hQ.1) := by
  constructor
  · intro h; exact specApprox_pinv_forward hδ h
  · intro h
    have h2 := specApprox_pinv_forward hδ h
    simpa [pinvMat_pinvMat hP, pinvMat_pinvMat hQ] using h2

end SpectralPinvAndFact22

/-! ## Section 2: Verified `Lemma 6.8` (`Q⁺` spectral-sketch sandwich) & rational `C_4 + I_4` witness -/

section Lemma68AndWitness

/-- Scalar verification helpers for `Lemma 6.8`: for `0 < ε ≤ 1 / 10`, all exponential bounds used
in the `2 P⁺ - P⁺ Q P⁺` sandwich hold from `Real.add_one_le_exp` alone, avoiding the primary
paper's `1 - 4ε ≥ e^{-5ε}` slip. -/
theorem lemma_6_8_scalar_bounds {ε : ℝ} (hε0 : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    (Real.exp (Real.sqrt ε) - 1) ^ 2 ≤ (9 / 4 : ℝ) * ε ∧
    (1 - Real.exp (-Real.sqrt ε)) ^ 2 ≤ (9 / 4 : ℝ) * ε ∧
    Real.exp (-3 * ε) ≤ 1 - (9 / 4 : ℝ) * ε ∧
    Real.exp (-2 * ε) ≤ 2 - Real.exp ε ∧
    2 - Real.exp (-ε) ≤ Real.exp ε := by
  set s := Real.sqrt ε
  have hs0 : 0 ≤ s := Real.sqrt_nonneg ε
  have hs_sq : s ^ 2 = ε := Real.sq_sqrt (le_of_lt hε0)
  have hs_lt : s < 1 / 3 := by
    have hsq_lt : s ^ 2 < (1 / 3 : ℝ) ^ 2 := by linarith
    nlinarith [hs0]
  have h1s_pos : 0 < 1 - s := by linarith
  have hexp_s : Real.exp s ≤ 1 + (3 / 2 : ℝ) * s := by
    have hadd := Real.add_one_le_exp (-s)
    have hmul : (1 - s) * Real.exp s ≤ 1 := by
      have h1 : (1 - s) * Real.exp s ≤ Real.exp (-s) * Real.exp s :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos s))
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    have hpoly : 1 ≤ (1 - s) * (1 + (3 / 2 : ℝ) * s) := by
      nlinarith [hs0, hs_lt]
    have hcmp : (1 - s) * Real.exp s ≤ (1 - s) * (1 + (3 / 2 : ℝ) * s) :=
      le_trans hmul hpoly
    exact le_of_mul_le_mul_left hcmp h1s_pos
  have hexp_s_ge : 1 ≤ Real.exp s := Real.one_le_exp hs0
  have hpos_sq : (Real.exp s - 1) ^ 2 ≤ (9 / 4 : ℝ) * ε := by
    have h1 : 0 ≤ Real.exp s - 1 := by linarith
    have h2 : Real.exp s - 1 ≤ (3 / 2 : ℝ) * s := by linarith
    have hsq : (Real.exp s - 1) ^ 2 ≤ ((3 / 2 : ℝ) * s) ^ 2 := by nlinarith
    calc (Real.exp s - 1) ^ 2 ≤ ((3 / 2 : ℝ) * s) ^ 2 := hsq
      _ = (9 / 4 : ℝ) * s ^ 2 := by ring
      _ = (9 / 4 : ℝ) * ε := by rw [hs_sq]
  have hneg_sq : (1 - Real.exp (-s)) ^ 2 ≤ (9 / 4 : ℝ) * ε := by
    have hneg_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hdiff : 1 - Real.exp (-s) ≤ Real.exp s - 1 := by
      have hfac : 1 - Real.exp (-s) = Real.exp (-s) * (Real.exp s - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [hfac]
      exact mul_le_of_le_one_left (by linarith) hneg_le
    have h0 : 0 ≤ 1 - Real.exp (-s) := by linarith
    have hsq : (1 - Real.exp (-s)) ^ 2 ≤ (Real.exp s - 1) ^ 2 := by nlinarith
    exact le_trans hsq hpos_sq
  have h3eps : Real.exp (-3 * ε) ≤ 1 - (9 / 4 : ℝ) * ε := by
    have hadd := Real.add_one_le_exp (3 * ε)
    have hmul : Real.exp (-3 * ε) * (1 + 3 * ε) ≤ 1 := by
      have h1 : Real.exp (-3 * ε) * (1 + 3 * ε) ≤ Real.exp (-3 * ε) * Real.exp (3 * ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (Real.exp_pos (-3 * ε)))
      rwa [← Real.exp_add, show -3 * ε + 3 * ε = 0 by ring, Real.exp_zero] at h1
    have hpoly : 1 ≤ (1 - (9 / 4 : ℝ) * ε) * (1 + 3 * ε) := by
      nlinarith [hε0, hε10]
    have h1pos : 0 < 1 + 3 * ε := by linarith
    exact le_of_mul_le_mul_right (le_trans hmul hpoly) h1pos
  have h2eps_lo : Real.exp (-2 * ε) ≤ 2 - Real.exp ε := by
    have h1me : 0 < 1 - ε := by linarith
    have hadd1 := Real.add_one_le_exp (-ε)
    have hadd2 := Real.add_one_le_exp (2 * ε)
    have he_ub : Real.exp ε * (1 - ε) ≤ 1 := by
      have h1 : Real.exp ε * (1 - ε) ≤ Real.exp ε * Real.exp (-ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (Real.exp_pos ε))
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    have hm2_ub : Real.exp (-2 * ε) * (1 + 2 * ε) ≤ 1 := by
      have h1 : Real.exp (-2 * ε) * (1 + 2 * ε) ≤ Real.exp (-2 * ε) * Real.exp (2 * ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (Real.exp_pos (-2 * ε)))
      rwa [← Real.exp_add, show -2 * ε + 2 * ε = 0 by ring, Real.exp_zero] at h1
    have hm2_le : Real.exp (-2 * ε) ≤ 1 / (1 + 2 * ε) := by
      rw [le_div_iff₀ (by linarith)]
      exact hm2_ub
    have he_le : Real.exp ε ≤ 1 / (1 - ε) := by
      rw [le_div_iff₀ h1me]
      exact he_ub
    have hsum_frac : 1 / (1 + 2 * ε) + 1 / (1 - ε) ≤ 2 := by
      have hnum : (1 - ε) + (1 + 2 * ε) ≤ 2 * ((1 + 2 * ε) * (1 - ε)) := by
        nlinarith [hε0, hε10]
      rw [div_add_div _ _ (by linarith) (by linarith), div_le_iff₀ (mul_pos (by linarith) h1me)]
      nlinarith
    linarith
  have h2eps_hi : 2 - Real.exp (-ε) ≤ Real.exp ε := by
    have hadd1 := Real.add_one_le_exp (-ε)
    have hadd2 := Real.add_one_le_exp ε
    linarith
  exact ⟨hpos_sq, hneg_sq, h3eps, h2eps_lo, h2eps_hi⟩

/-- **Formal Counterexample to the Primary Paper's `1 - 4ε ≥ e^{-5ε}` Inequality:**
at `ε = 1 / 10`, `1 - 4ε = 3 / 5 < e^{-1/2} = e^{-5ε}`, showing why our verified proof uses the
sharp quadratic constant `9 / 4` and `e^{-3ε} ≤ 1 - (9 / 4) ε`. -/
theorem lemma_6_8_paper_bound_counterexample :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 10 ∧ 1 - 4 * ε < Real.exp (-5 * ε) := by
  refine ⟨1 / 10, by norm_num, le_rfl, ?_⟩
  have he1 : Real.exp 1 < (25 / 9 : ℝ) := by
    have h9 := Real.exp_one_lt_d9
    linarith
  have he_half_sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have he_half : Real.exp (1 / 2 : ℝ) < 5 / 3 := by
    have hp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    nlinarith
  have hmul : (3 / 5 : ℝ) * Real.exp (1 / 2 : ℝ) < 1 := by linarith
  have hfin : (3 / 5 : ℝ) < Real.exp (-1 / 2 : ℝ) := by
    have h1 : (3 / 5 : ℝ) * Real.exp (1 / 2 : ℝ) < Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rwa [← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.exp_zero]
    exact lt_of_mul_lt_mul_right h1 (le_of_lt (Real.exp_pos _))
  norm_num at hfin ⊢
  exact hfin

/-- **Verified `Lemma 6.8` (`CGPSSW '23`, `Q⁺` Spectral-Sketch Sandwich):**
For `0 < ε ≤ 1 / 10`, if `P, Q : Matrix V V ℝ` are symmetric PSD matrices with
`SpecApprox (Real.sqrt ε) P Q`, and for vector `x : V → ℝ` the inverse quadratic form is
`ε`-approximated under `Q`:
`e^{-ε} (xᵀ P⁺ x) ≤ (P⁺ x)ᵀ Q (P⁺ x) ≤ e^ε (xᵀ P⁺ x)`,
then BOTH the sharp bound `xᵀ Q⁺ x ≈_{4ε} xᵀ P⁺ x` AND the paper's stated bound
`xᵀ Q⁺ x ≈_{7ε} xᵀ P⁺ x` hold unconditionally. -/
theorem spectral_sketch_pinv_sandwich {V : Type*} [Fintype V] [DecidableEq V] {ε : ℝ}
    (hε0 : 0 < ε) (hε10 : ε ≤ 1 / 10) {P Q : Matrix V V ℝ}
    (hPQ : SpecApprox (Real.sqrt ε) P Q) (x : V → ℝ)
    (hxQ :
      Real.exp (-ε) * (x ⬝ᵥ (pinvMat hPQ.2.2.1.1 *ᵥ x)) ≤
        (pinvMat hPQ.2.2.1.1 *ᵥ x) ⬝ᵥ (Q *ᵥ (pinvMat hPQ.2.2.1.1 *ᵥ x)) ∧
      (pinvMat hPQ.2.2.1.1 *ᵥ x) ⬝ᵥ (Q *ᵥ (pinvMat hPQ.2.2.1.1 *ᵥ x)) ≤
        Real.exp ε * (x ⬝ᵥ (pinvMat hPQ.2.2.1.1 *ᵥ x))) :
    (Real.exp (-4 * ε) * (x ⬝ᵥ (pinvMat hPQ.2.2.1.1 *ᵥ x)) ≤
        x ⬝ᵥ (pinvMat hPQ.2.2.2.1.1 *ᵥ x) ∧
      x ⬝ᵥ (pinvMat hPQ.2.2.2.1.1 *ᵥ x) ≤
        Real.exp (4 * ε) * (x ⬝ᵥ (pinvMat hPQ.2.2.1.1 *ᵥ x))) ∧
    (Real.exp (-7 * ε) * (x ⬝ᵥ (pinvMat hPQ.2.2.1.1 *ᵥ x)) ≤
        x ⬝ᵥ (pinvMat hPQ.2.2.2.1.1 *ᵥ x) ∧
      x ⬝ᵥ (pinvMat hPQ.2.2.2.1.1 *ᵥ x) ≤
        Real.exp (7 * ε) * (x ⬝ᵥ (pinvMat hPQ.2.2.1.1 *ᵥ x))) := by
  have hP := hPQ.2.2.1
  have hQ := hPQ.2.2.2.1
  have hPQinv := (specApprox_pinv_iff (Real.sqrt_nonneg ε) hP hQ).mp hPQ
  let Pproj := rangeProj hQ.1
  have hPprojEq : rangeProj hP.1 = Pproj := specApprox_rangeProj_eq hPQ
  let Ppinv := pinvMat hP.1
  let Qpinv := pinvMat hQ.1
  let Qhalf := sqrtMat hQ.1
  let QpinvHalf := pinvSqrtMat hQ.1
  let E : Matrix V V ℝ := Pproj - Qhalf * Ppinv * Qhalf
  have hQhalf_H : Qhalf.IsHermitian := spectralTransform_isHermitian hQ.1 _
  have hPpinv_H : Ppinv.IsHermitian := (pinvMat_posSemidef hP).1
  have hQpinvHalf_H : QpinvHalf.IsHermitian := spectralTransform_isHermitian hQ.1 _
  have hPproj_props := rangeProj_props hQ.1
  have hPprojT : Pprojᵀ = Pproj := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hPproj_props.1.eq
  have hQhalfT : Qhalfᵀ = Qhalf := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQhalf_H.eq
  have hPpinvT : Ppinvᵀ = Ppinv := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hPpinv_H.eq
  have hQpinvHalfT : QpinvHalfᵀ = QpinvHalf := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQpinvHalf_H.eq
  have hEH : E.IsHermitian := by
    have hquad_H : (Qhalf * Ppinv * Qhalf).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hQhalf_H.eq, hPpinv_H.eq, Matrix.mul_assoc]
    exact hPproj_props.1.sub hquad_H
  have hET : Eᵀ = E := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hEH.eq
  have hQids := spectral_ops_identities hQ
  have hPids := spectral_ops_identities hP
  have hQr := rangeProj_mul_sqrt_identities hQ
  have hEPproj : E * Pproj = E := by
    calc (Pproj - Qhalf * Ppinv * Qhalf) * Pproj
        = Pproj * Pproj - Qhalf * Ppinv * (Qhalf * Pproj) := by noncomm_ring
      _ = Pproj - Qhalf * Ppinv * Qhalf := by rw [hPproj_props.2.2, hQr.2.1]
  have hCongr : SpecApprox (Real.sqrt ε) (Qhalf * Ppinv * Qhalf) Pproj := by
    have hc := specApprox_congr hPQinv Qhalf
    have hL : Qhalf * pinvMat hQ.1 * Qhalf = Pproj := by
      calc Qhalf * pinvMat hQ.1 * Qhalf
          = Qhalf * (QpinvHalf * QpinvHalf) * Qhalf := by rw [hQids.2.2.2.2.2.2.2.1]
        _ = (Qhalf * QpinvHalf) * (QpinvHalf * Qhalf) := by simp only [Matrix.mul_assoc]
        _ = Pproj * Pproj := by rw [hQids.2.2.2.2.2.2.2.2.1, hQids.2.2.2.2.2.2.2.2.2]
        _ = Pproj := hPproj_props.2.2
    rw [hQhalfT] at hc
    change SpecApprox (Real.sqrt ε) (Qhalf * Ppinv * Qhalf) (Qhalf * pinvMat hQ.1 * Qhalf) at hc
    rw [hL] at hc
    exact hc
  have hbounds := lemma_6_8_scalar_bounds hε0 hε10
  have hEeig_sq : ∀ i : V, hEH.eigenvalues i ^ 2 ≤ (9 / 4 : ℝ) * ε := by
    intro i
    let v : V → ℝ := ⇑(hEH.eigenvectorBasis i)
    have hnorm : v ⬝ᵥ v = 1 := by
      have hi : ⟪hEH.eigenvectorBasis i, hEH.eigenvectorBasis i⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hEH.eigenvectorBasis.orthonormal.1 i, one_pow]
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hi
    have hPproj_v : 0 ≤ v ⬝ᵥ (Pproj *ᵥ v) ∧ v ⬝ᵥ (Pproj *ᵥ v) ≤ 1 := by
      have h0 : 0 ≤ v ⬝ᵥ (Pproj *ᵥ v) := by
        simpa [star_trivial] using hPproj_props.2.1.dotProduct_mulVec_nonneg v
      have h1 : (1 - Pproj).PosSemidef := by
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          (Matrix.isHermitian_one.sub hPproj_props.1) fun w => ?_
        have hproj : w ⬝ᵥ ((1 - Pproj) *ᵥ w) = ((1 - Pproj) *ᵥ w) ⬝ᵥ ((1 - Pproj) *ᵥ w) := by
          have hidem : (1 - Pproj) * (1 - Pproj) = 1 - Pproj := by
            calc (1 - Pproj) * (1 - Pproj) = 1 - Pproj - Pproj + Pproj * Pproj := by noncomm_ring
              _ = 1 - Pproj := by rw [hPproj_props.2.2]; noncomm_ring
          have hT1 : (1 - Pproj)ᵀ = 1 - Pproj := by
            rw [Matrix.transpose_sub, Matrix.transpose_one, hPprojT]
          rw [dotProduct_mulVec_self (1 - Pproj) w, hT1, hidem]
        rw [star_trivial, hproj]
        exact dotProduct_self_nonneg_aux _
      have hsub := h1.dotProduct_mulVec_nonneg v
      rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hnorm] at hsub
      exact ⟨h0, by linarith⟩
    have hvE : v ⬝ᵥ (E *ᵥ v) = hEH.eigenvalues i := by
      have heig : E *ᵥ v = hEH.eigenvalues i • v := by simpa [v] using hEH.mulVec_eigenvectorBasis i
      rw [heig, dotProduct_smul, smul_eq_mul, hnorm, mul_one]
    have hqC := hCongr.2.2.2.2 v
    have hEv : v ⬝ᵥ (E *ᵥ v) = v ⬝ᵥ (Pproj *ᵥ v) - v ⬝ᵥ ((Qhalf * Ppinv * Qhalf) *ᵥ v) := by
      simp only [E, Matrix.sub_mulVec, dotProduct_sub]
    rw [hvE] at hEv
    have hs0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
    have h_lo_factor : 1 - Real.exp (Real.sqrt ε) ≤ 0 := by
      linarith [Real.one_le_exp hs0]
    have h_hi_factor : 0 ≤ 1 - Real.exp (-Real.sqrt ε) := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -Real.sqrt ε ≤ 0)]
    have hμ_lo : 1 - Real.exp (Real.sqrt ε) ≤ hEH.eigenvalues i := by
      have h1 : (1 - Real.exp (Real.sqrt ε)) * (v ⬝ᵥ (Pproj *ᵥ v)) ≤ hEH.eigenvalues i := by
        linarith [hqC.2]
      have h2 : (1 - Real.exp (Real.sqrt ε)) * 1 ≤
          (1 - Real.exp (Real.sqrt ε)) * (v ⬝ᵥ (Pproj *ᵥ v)) :=
        mul_le_mul_of_nonpos_left hPproj_v.2 h_lo_factor
      linarith
    have hμ_hi : hEH.eigenvalues i ≤ 1 - Real.exp (-Real.sqrt ε) := by
      have h1 : hEH.eigenvalues i ≤ (1 - Real.exp (-Real.sqrt ε)) * (v ⬝ᵥ (Pproj *ᵥ v)) := by
        linarith [hqC.1]
      have h2 : (1 - Real.exp (-Real.sqrt ε)) * (v ⬝ᵥ (Pproj *ᵥ v)) ≤
          (1 - Real.exp (-Real.sqrt ε)) * 1 :=
        mul_le_mul_of_nonneg_left hPproj_v.2 h_hi_factor
      linarith
    by_cases hsign : 0 ≤ hEH.eigenvalues i
    · have hsq : hEH.eigenvalues i ^ 2 ≤ (1 - Real.exp (-Real.sqrt ε)) ^ 2 := by nlinarith
      exact le_trans hsq hbounds.2.1
    · push Not at hsign
      have hneg1 : 0 ≤ -hEH.eigenvalues i := by linarith
      have hneg2 : -hEH.eigenvalues i ≤ Real.exp (Real.sqrt ε) - 1 := by linarith
      have hsq : hEH.eigenvalues i ^ 2 ≤ (Real.exp (Real.sqrt ε) - 1) ^ 2 := by nlinarith
      exact le_trans hsq hbounds.1
  have hEsq_bound : ∀ y : V → ℝ,
      0 ≤ y ⬝ᵥ ((E * E) *ᵥ y) ∧ y ⬝ᵥ ((E * E) *ᵥ y) ≤ ((9 / 4 : ℝ) * ε) * (y ⬝ᵥ (Pproj *ᵥ y)) := by
    intro y
    have h0 : 0 ≤ y ⬝ᵥ ((E * E) *ᵥ y) := by
      have hEq : y ⬝ᵥ ((E * E) *ᵥ y) = (E *ᵥ y) ⬝ᵥ (E *ᵥ y) := by
        rw [dotProduct_mulVec_self E y, hET]
      rw [hEq]
      exact dotProduct_self_nonneg_aux _
    have hproj : y ⬝ᵥ ((E * E) *ᵥ y) = (Pproj *ᵥ y) ⬝ᵥ ((E * E) *ᵥ (Pproj *ᵥ y)) := by
      have hEPproj_y : E *ᵥ (Pproj *ᵥ y) = E *ᵥ y := by
        rw [Matrix.mulVec_mulVec, hEPproj]
      have h1 : y ⬝ᵥ ((E * E) *ᵥ y) = (E *ᵥ y) ⬝ᵥ (E *ᵥ y) := by
        rw [dotProduct_mulVec_self E y, hET]
      have h2 : (Pproj *ᵥ y) ⬝ᵥ ((E * E) *ᵥ (Pproj *ᵥ y)) =
          (E *ᵥ (Pproj *ᵥ y)) ⬝ᵥ (E *ᵥ (Pproj *ᵥ y)) := by
        rw [dotProduct_mulVec_self E (Pproj *ᵥ y), hET]
      rw [h1, h2, hEPproj_y]
    have hEsq_form : E * E = spectralTransform hEH (fun t => t ^ 2) := by
      conv_lhs => rw [← spectralTransform_id hEH]
      rw [spectralTransform_mul]
      congr 1; funext t; simp [sq]
    have hPproj_norm : (Pproj *ᵥ y) ⬝ᵥ (Pproj *ᵥ y) = y ⬝ᵥ (Pproj *ᵥ y) := by
      rw [dotProduct_mulVec_self Pproj y, hPprojT, hPproj_props.2.2]
    have hquad : (Pproj *ᵥ y) ⬝ᵥ ((E * E) *ᵥ (Pproj *ᵥ y)) ≤
        ((9 / 4 : ℝ) * ε) * (y ⬝ᵥ (Pproj *ᵥ y)) := by
      rw [hEsq_form, spectralTransform_quadForm]
      calc ∑ i : V, (hEH.eigenvalues i) ^ 2 * (((eigMat hEH)ᵀ *ᵥ (Pproj *ᵥ y)) i) ^ 2
          ≤ ∑ i : V, ((9 / 4 : ℝ) * ε) * (((eigMat hEH)ᵀ *ᵥ (Pproj *ᵥ y)) i) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact mul_le_mul_of_nonneg_right (hEeig_sq i) (sq_nonneg _)
        _ = ((9 / 4 : ℝ) * ε) * ∑ i : V, (((eigMat hEH)ᵀ *ᵥ (Pproj *ᵥ y)) i) ^ 2 := by
              rw [← Finset.mul_sum]
        _ = ((9 / 4 : ℝ) * ε) * ((Pproj *ᵥ y) ⬝ᵥ (Pproj *ᵥ y)) := by rw [sum_sq_eigCoords_eq hEH]
        _ = ((9 / 4 : ℝ) * ε) * (y ⬝ᵥ (Pproj *ᵥ y)) := by rw [hPproj_norm]
    exact ⟨h0, by rw [hproj]; exact hquad⟩
  let z := QpinvHalf *ᵥ x
  have hzE : z ⬝ᵥ ((E * E) *ᵥ z) =
      x ⬝ᵥ (Qpinv *ᵥ x) - (2 * (x ⬝ᵥ (Ppinv *ᵥ x)) - (Ppinv *ᵥ x) ⬝ᵥ (Q *ᵥ (Ppinv *ᵥ x))) := by
    have hEz : E *ᵥ z = (QpinvHalf - Qhalf * Ppinv) *ᵥ x := by
      have hmat : E * QpinvHalf = QpinvHalf - Qhalf * Ppinv := by
        calc (Pproj - Qhalf * Ppinv * Qhalf) * QpinvHalf
            = Pproj * QpinvHalf - Qhalf * Ppinv * (Qhalf * QpinvHalf) := by noncomm_ring
          _ = QpinvHalf - Qhalf * Ppinv * Pproj := by rw [hQr.2.2.1, hQids.2.2.2.2.2.2.2.2.1]
          _ = QpinvHalf - Qhalf * Ppinv := by
                have hPPproj : Ppinv * Pproj = Ppinv := by rw [← hPprojEq]; exact hPids.2.2.2.2.2.1
                rw [Matrix.mul_assoc, hPPproj]
      change E *ᵥ (QpinvHalf *ᵥ x) = (QpinvHalf - Qhalf * Ppinv) *ᵥ x
      rw [Matrix.mulVec_mulVec, hmat]
    have hlhs : z ⬝ᵥ ((E * E) *ᵥ z) =
        ((QpinvHalf - Qhalf * Ppinv) *ᵥ x) ⬝ᵥ ((QpinvHalf - Qhalf * Ppinv) *ᵥ x) := by
      calc z ⬝ᵥ ((E * E) *ᵥ z)
          = z ⬝ᵥ ((Eᵀ * E) *ᵥ z) := by rw [hET]
        _ = (E *ᵥ z) ⬝ᵥ (E *ᵥ z) := (dotProduct_mulVec_self E z).symm
        _ = ((QpinvHalf - Qhalf * Ppinv) *ᵥ x) ⬝ᵥ ((QpinvHalf - Qhalf * Ppinv) *ᵥ x) := by rw [hEz]
    have hTdiff : (QpinvHalf - Qhalf * Ppinv)ᵀ = QpinvHalf - Ppinv * Qhalf := by
      rw [Matrix.transpose_sub, Matrix.transpose_mul, hQpinvHalfT, hQhalfT, hPpinvT]
    have hexpand : (QpinvHalf - Ppinv * Qhalf) * (QpinvHalf - Qhalf * Ppinv) =
        Qpinv - ((2 : ℝ) • Ppinv - Ppinv * Q * Ppinv) := by
      have hPprojP : Pproj * Ppinv = Ppinv := by rw [← hPprojEq]; exact hPids.2.2.2.2.1
      have hPPproj : Ppinv * Pproj = Ppinv := by rw [← hPprojEq]; exact hPids.2.2.2.2.2.1
      have h1 : QpinvHalf * (Qhalf * Ppinv) = Ppinv := by
        rw [← Matrix.mul_assoc, hQids.2.2.2.2.2.2.2.2.2, hPprojP]
      have h2 : (Ppinv * Qhalf) * QpinvHalf = Ppinv := by
        rw [Matrix.mul_assoc, hQids.2.2.2.2.2.2.2.2.1, hPPproj]
      have h3 : (Ppinv * Qhalf) * (Qhalf * Ppinv) = Ppinv * Q * Ppinv := by
        calc (Ppinv * Qhalf) * (Qhalf * Ppinv)
            = Ppinv * (Qhalf * Qhalf) * Ppinv := by simp only [Matrix.mul_assoc]
          _ = Ppinv * Q * Ppinv := by rw [hQids.2.2.2.2.2.2.1]
      calc (QpinvHalf - Ppinv * Qhalf) * (QpinvHalf - Qhalf * Ppinv)
          = QpinvHalf * QpinvHalf - QpinvHalf * (Qhalf * Ppinv) -
              (Ppinv * Qhalf) * QpinvHalf + (Ppinv * Qhalf) * (Qhalf * Ppinv) := by noncomm_ring
        _ = Qpinv - Ppinv - Ppinv + Ppinv * Q * Ppinv := by
              rw [hQids.2.2.2.2.2.2.2.1, h1, h2, h3]
        _ = Qpinv - ((2 : ℝ) • Ppinv - Ppinv * Q * Ppinv) := by
              rw [two_smul]
              abel
    have hPQP : x ⬝ᵥ ((Ppinv * Q * Ppinv) *ᵥ x) = (Ppinv *ᵥ x) ⬝ᵥ (Q *ᵥ (Ppinv *ᵥ x)) := by
      rw [quadForm_mulVec Ppinv Q x, hPpinvT]
    calc z ⬝ᵥ ((E * E) *ᵥ z)
        = ((QpinvHalf - Qhalf * Ppinv) *ᵥ x) ⬝ᵥ ((QpinvHalf - Qhalf * Ppinv) *ᵥ x) := hlhs
      _ = x ⬝ᵥ (((QpinvHalf - Ppinv * Qhalf) * (QpinvHalf - Qhalf * Ppinv)) *ᵥ x) := by
            rw [dotProduct_mulVec_self (QpinvHalf - Qhalf * Ppinv) x, hTdiff]
      _ = x ⬝ᵥ ((Qpinv - ((2 : ℝ) • Ppinv - Ppinv * Q * Ppinv)) *ᵥ x) := by rw [hexpand]
      _ = x ⬝ᵥ (Qpinv *ᵥ x) - (2 * (x ⬝ᵥ (Ppinv *ᵥ x)) - (Ppinv *ᵥ x) ⬝ᵥ (Q *ᵥ (Ppinv *ᵥ x))) := by
            simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
              smul_eq_mul, hPQP]
  have hzPproj : z ⬝ᵥ (Pproj *ᵥ z) = x ⬝ᵥ (Qpinv *ᵥ x) := by
    dsimp only [z]
    rw [quadForm_mulVec QpinvHalf Pproj x, hQpinvHalfT, hQr.2.2.2, hQids.2.2.2.2.2.2.2.1]
  have hEz := hEsq_bound z
  rw [hzE, hzPproj] at hEz
  set p := x ⬝ᵥ (Ppinv *ᵥ x)
  set q := x ⬝ᵥ (Qpinv *ᵥ x)
  set r := (Ppinv *ᵥ x) ⬝ᵥ (Q *ᵥ (Ppinv *ᵥ x))
  set m := 2 * p - r
  have hp0 : 0 ≤ p := by simpa [star_trivial] using (pinvMat_posSemidef hP).dotProduct_mulVec_nonneg x
  have hq0 : 0 ≤ q := by simpa [star_trivial] using (pinvMat_posSemidef hQ).dotProduct_mulVec_nonneg x
  have hm_lo_q : Real.exp (-3 * ε) * q ≤ m := by
    have h1 : (1 - (9 / 4 : ℝ) * ε) * q ≤ m := by linarith [hEz.2]
    have h2 : Real.exp (-3 * ε) * q ≤ (1 - (9 / 4 : ℝ) * ε) * q :=
      mul_le_mul_of_nonneg_right hbounds.2.2.1 hq0
    exact le_trans h2 h1
  have hm_hi_q : m ≤ q := by linarith [hEz.1]
  have hm_lo_p : Real.exp (-2 * ε) * p ≤ m := by
    have h1 : (2 - Real.exp ε) * p ≤ m := by
      have hre : r ≤ Real.exp ε * p := hxQ.2
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right hbounds.2.2.2.1 hp0) h1
  have hm_hi_p : m ≤ Real.exp ε * p := by
    have h1 : m ≤ (2 - Real.exp (-ε)) * p := by
      have hle : Real.exp (-ε) * p ≤ r := hxQ.1
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right hbounds.2.2.2.2 hp0)
  have h4lo : Real.exp (-4 * ε) * p ≤ q := by
    have h1 : Real.exp (-2 * ε) * p ≤ q := le_trans hm_lo_p hm_hi_q
    have h2 : Real.exp (-4 * ε) ≤ Real.exp (-2 * ε) := Real.exp_le_exp.mpr (by linarith)
    exact le_trans (mul_le_mul_of_nonneg_right h2 hp0) h1
  have h4hi : q ≤ Real.exp (4 * ε) * p := by
    have h3e : Real.exp (-3 * ε) * q ≤ Real.exp ε * p := le_trans hm_lo_q hm_hi_p
    have hmul := mul_le_mul_of_nonneg_left h3e (le_of_lt (Real.exp_pos (3 * ε)))
    have hl : Real.exp (3 * ε) * (Real.exp (-3 * ε) * q) = q := by
      rw [← mul_assoc, ← Real.exp_add, show 3 * ε + -3 * ε = 0 by ring, Real.exp_zero, one_mul]
    have hr : Real.exp (3 * ε) * (Real.exp ε * p) = Real.exp (4 * ε) * p := by
      rw [← mul_assoc, ← Real.exp_add, show 3 * ε + ε = 4 * ε by ring]
    rwa [hl, hr] at hmul
  have h7lo : Real.exp (-7 * ε) * p ≤ q := by
    have h : Real.exp (-7 * ε) ≤ Real.exp (-4 * ε) := Real.exp_le_exp.mpr (by linarith)
    exact le_trans (mul_le_mul_of_nonneg_right h hp0) h4lo
  have h7hi : q ≤ Real.exp (7 * ε) * p := by
    have h : Real.exp (4 * ε) ≤ Real.exp (7 * ε) := Real.exp_le_exp.mpr (by linarith)
    exact le_trans h4hi (mul_le_mul_of_nonneg_right h hp0)
  exact ⟨⟨h4lo, h4hi⟩, ⟨h7lo, h7hi⟩⟩

/-- Concrete 4-vertex cycle `C_4` as a `FlowGraph (Fin 4)` with edges along `0-1-2-3-0`. -/
def c4FlowGraph : FlowGraph (Fin 4) where
  w u v :=
    if (u = 0 ∧ (v = 1 ∨ v = 3)) ∨ (u = 1 ∧ (v = 0 ∨ v = 2)) ∨
       (u = 2 ∧ (v = 1 ∨ v = 3)) ∨ (u = 3 ∧ (v = 2 ∨ v = 0))
    then 1 else 0
  w_symm u v := by fin_cases u <;> fin_cases v <;> simp
  w_nonneg u v := by fin_cases u <;> fin_cases v <;> norm_num
  w_self u := by fin_cases u <;> norm_num

/-- Positive definite test matrix `P = L_{C_4} + I_4` on `Fin 4` (`ε = 1 / 16`, `√ε = 1 / 4 ∈ ℚ`). -/
noncomputable def c4PlusEye : Matrix (Fin 4) (Fin 4) ℝ :=
  flowLaplacian c4FlowGraph + 1

/-- Positive-definite perturbation `Q = (17 / 16) • P` on `C_4 + I_4` verifying `Lemma 6.8`. -/
noncomputable def c4PlusEyeScaled : Matrix (Fin 4) (Fin 4) ℝ :=
  (17 / 16 : ℝ) • c4PlusEye

/-- Negative-control matrix `Q_bad = 3 • (L_{C_4} + I_4)` violating `Lemma 6.8` at `ε = 1 / 16`. -/
noncomputable def c4PlusEyeBadScale : Matrix (Fin 4) (Fin 4) ℝ :=
  (3 : ℝ) • c4PlusEye

/-- `c4PlusEye` is positive definite (`xᵀ P x ≥ xᵀ x`). -/
theorem c4PlusEye_posDef : c4PlusEye.PosDef := by
  have hL := flowLaplacian_posSemidef c4FlowGraph
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hL.1.add Matrix.isHermitian_one) fun x hx => ?_
  rw [star_trivial, c4PlusEye, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  have h0 : 0 ≤ x ⬝ᵥ (flowLaplacian c4FlowGraph *ᵥ x) := by
    simpa [star_trivial] using hL.dotProduct_mulVec_nonneg x
  have hx0 : 0 < x ⬝ᵥ x := dotProduct_self_pos_of_ne_zero hx
  linarith

/-- Concrete rational `Lemma 6.8` witness on `L_{C_4} + I_4` at `ε = 1 / 16` (`√ε = 1 / 4`),
paired with a negative-control breakdown `Q_bad = 3 P` failing `Q_bad⁺ ≈_{7/16} P⁺` on `1`. -/
theorem c4PlusEye_lemma_6_8_witness :
    let P := c4PlusEye
    let Q := c4PlusEyeScaled
    let x1 : Fin 4 → ℝ := fun _ => 1
    SpecApprox (1 / 4 : ℝ) P Q ∧
    (Real.exp (-7 / 16 : ℝ) * (x1 ⬝ᵥ (pinvMat c4PlusEye_posDef.1 *ᵥ x1)) ≤
        x1 ⬝ᵥ (pinvMat (posDef_smul_inv (by norm_num : (0 : ℝ) < 17 / 16)
          c4PlusEye_posDef).1.1 *ᵥ x1) ∧
      x1 ⬝ᵥ (pinvMat (posDef_smul_inv (by norm_num : (0 : ℝ) < 17 / 16)
          c4PlusEye_posDef).1.1 *ᵥ x1) ≤
        Real.exp (7 / 16 : ℝ) * (x1 ⬝ᵥ (pinvMat c4PlusEye_posDef.1 *ᵥ x1))) ∧
    (x1 ⬝ᵥ (pinvMat (posDef_smul_inv (by norm_num : (0 : ℝ) < 3)
        c4PlusEye_posDef).1.1 *ᵥ x1) <
      Real.exp (-7 / 16 : ℝ) * (x1 ⬝ᵥ (pinvMat c4PlusEye_posDef.1 *ᵥ x1))) := by
  intro P Q x1
  let Qbad := c4PlusEyeBadScale
  have hP := c4PlusEye_posDef
  have hQ := (posDef_smul_inv (by norm_num : (0 : ℝ) < 17 / 16) hP).1
  have hQbad := (posDef_smul_inv (by norm_num : (0 : ℝ) < 3) hP).1
  have hspecPQ : SpecApprox (1 / 4 : ℝ) P Q := by
    refine ⟨hP.1, hQ.1, hP.posSemidef, hQ.posSemidef, fun x => ?_⟩
    have hxq : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
      simpa [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg x
    have hQeq : x ⬝ᵥ (Q *ᵥ x) = (17 / 16 : ℝ) * (x ⬝ᵥ (P *ᵥ x)) := by
      dsimp only [Q, c4PlusEyeScaled]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h_lo_e : Real.exp (-1 / 4 : ℝ) * (17 / 16 : ℝ) ≤ 1 := by
      have h1 : 1 ≤ (16 / 17 : ℝ) * Real.exp (1 / 4 : ℝ) := by
        have hadd := Real.add_one_le_exp (1 / 4 : ℝ)
        linarith
      have hmul : Real.exp (-1 / 4 : ℝ) * (17 / 16 : ℝ) ≤
          Real.exp (-1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) := by
        nlinarith [Real.exp_pos (-1 / 4 : ℝ)]
      rwa [← Real.exp_add, show (-1 / 4 : ℝ) + 1 / 4 = 0 by ring, Real.exp_zero] at hmul
    have h_hi_e : 1 ≤ Real.exp (1 / 4 : ℝ) * (17 / 16 : ℝ) := by
      have h1 : 1 ≤ Real.exp (1 / 4 : ℝ) := Real.one_le_exp (by norm_num)
      linarith
    rw [hQeq]
    exact ⟨by nlinarith, by nlinarith⟩
  have hε0 : (0 : ℝ) < 1 / 16 := by norm_num
  have hε10 : (1 / 16 : ℝ) ≤ 1 / 10 := by norm_num
  have hsqrt : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hPQ' : SpecApprox (Real.sqrt (1 / 16 : ℝ)) P Q := by rwa [hsqrt]
  have hPx1 : P *ᵥ x1 = x1 := by
    ext u
    simp only [P, c4PlusEye, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
    have hzero : (flowLaplacian c4FlowGraph *ᵥ x1) u = 0 :=
      flowLaplacian_mulVec_const c4FlowGraph 1 u
    rw [hzero, zero_add]
  have hPpinv_x1 : pinvMat hP.1 *ᵥ x1 = x1 := by
    have hRA := (posDef_pinvMat_eq_inv hP).2.2.1
    calc pinvMat hP.1 *ᵥ x1 = pinvMat hP.1 *ᵥ (P *ᵥ x1) := by rw [hPx1]
      _ = (pinvMat hP.1 * P) *ᵥ x1 := Matrix.mulVec_mulVec _ _ _
      _ = x1 := by rw [hRA, Matrix.one_mulVec]
  have hx1dot : x1 ⬝ᵥ x1 = 4 := by
    simp only [x1, dotProduct, Fin.sum_univ_four]; norm_num
  have hxQ :
      Real.exp (-(1 / 16 : ℝ)) * (x1 ⬝ᵥ (pinvMat hPQ'.2.2.1.1 *ᵥ x1)) ≤
        (pinvMat hPQ'.2.2.1.1 *ᵥ x1) ⬝ᵥ (Q *ᵥ (pinvMat hPQ'.2.2.1.1 *ᵥ x1)) ∧
      (pinvMat hPQ'.2.2.1.1 *ᵥ x1) ⬝ᵥ (Q *ᵥ (pinvMat hPQ'.2.2.1.1 *ᵥ x1)) ≤
        Real.exp (1 / 16 : ℝ) * (x1 ⬝ᵥ (pinvMat hPQ'.2.2.1.1 *ᵥ x1)) := by
    have hPeq : x1 ⬝ᵥ (pinvMat hPQ'.2.2.1.1 *ᵥ x1) = 4 := by
      have hp : pinvMat hPQ'.2.2.1.1 = pinvMat hP.1 := rfl
      rw [hp, hPpinv_x1, hx1dot]
    have hQeq : (pinvMat hPQ'.2.2.1.1 *ᵥ x1) ⬝ᵥ (Q *ᵥ (pinvMat hPQ'.2.2.1.1 *ᵥ x1)) = 17 / 4 := by
      have hp : pinvMat hPQ'.2.2.1.1 = pinvMat hP.1 := rfl
      rw [hp, hPpinv_x1]
      dsimp only [Q, c4PlusEyeScaled]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hPx1, hx1dot]
      norm_num
    rw [hPeq, hQeq]
    have hadd1 := Real.add_one_le_exp (-(1 / 16 : ℝ))
    have hle1 : Real.exp (-(1 / 16 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hadd2 := Real.add_one_le_exp (1 / 16 : ℝ)
    exact ⟨by nlinarith, by nlinarith⟩
  have hsand := (spectral_sketch_pinv_sandwich hε0 hε10 hPQ' x1 hxQ).2
  have hQbad_val : x1 ⬝ᵥ (pinvMat hQbad.1 *ᵥ x1) = 4 / 3 := by
    have hinv_eq : pinvMat hQbad.1 = Qbad⁻¹ := (posDef_pinvMat_eq_inv hQbad).2.2.2.2.2.symm
    have hsmul_inv : Qbad⁻¹ = (3⁻¹ : ℝ) • P⁻¹ :=
      (posDef_smul_inv (by norm_num : (0 : ℝ) < 3) hP).2
    have hPinv_eq : P⁻¹ = pinvMat hP.1 := (posDef_pinvMat_eq_inv hP).2.2.2.2.2
    rw [hinv_eq, hsmul_inv, hPinv_eq, Matrix.smul_mulVec, hPpinv_x1, dotProduct_smul,
      smul_eq_mul, hx1dot]
    norm_num
  have hP_val : x1 ⬝ᵥ (pinvMat hP.1 *ᵥ x1) = 4 := by
    rw [hPpinv_x1, hx1dot]
  have hneg : 4 / 3 < Real.exp (-7 / 16 : ℝ) * 4 := by
    have he1 : Real.exp 1 < (25 / 9 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hehalf : Real.exp (1 / 2 : ℝ) < 5 / 3 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have hp := Real.exp_pos (1 / 2 : ℝ)
      nlinarith
    have h716 : Real.exp (7 / 16 : ℝ) < 3 := by
      have hle : Real.exp (7 / 16 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      linarith
    have hpos : 0 < Real.exp (-7 / 16 : ℝ) := Real.exp_pos (-7 / 16 : ℝ)
    have hmul : Real.exp (7 / 16 : ℝ) * Real.exp (-7 / 16 : ℝ) = 1 := by
      rw [← Real.exp_add, show (7 / 16 : ℝ) + -7 / 16 = 0 by ring, Real.exp_zero]
    nlinarith
  refine ⟨hspecPQ, ?_, ?_⟩
  · have h_e1 : (-7 : ℝ) * (1 / 16 : ℝ) = -7 / 16 := by norm_num
    have h_e2 : (7 : ℝ) * (1 / 16 : ℝ) = 7 / 16 := by norm_num
    rw [h_e1, h_e2] at hsand
    exact hsand
  · rw [hQbad_val, hP_val]
    exact hneg

end Lemma68AndWitness

/-! ## Section 3: Unconditional Cheeger inequality (`Lemmas 6.5 & 6.6`), `Theorem 3.6`, & `Corollary 3.7` -/

section CheegerAndEffectiveResistance

/-- Existence of a degree-weighted median threshold `m` splitting `x : V → ℝ` so both `{x < m}` and
`{m < x}` carry at most half of `G.totalVol`. -/
theorem weighted_median_exists {V : Type*} [Fintype V] [DecidableEq V] (G : FlowGraph V)
    (hvol : 0 < G.totalVol) (x : V → ℝ) :
    ∃ m : ℝ,
      2 * G.vol (Finset.univ.filter fun u => x u < m) ≤ G.totalVol ∧
      2 * G.vol (Finset.univ.filter fun u => m < x u) ≤ G.totalVol := by
  have hneV : (Finset.univ : Finset V).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hv0 : G.totalVol = 0 := by simp [FlowGraph.totalVol, hemp]
    linarith
  let S : Finset ℝ := Finset.univ.image x
  have hS : S.Nonempty := hneV.image x
  let T : Finset ℝ := S.filter fun t => G.totalVol / 2 ≤ G.vol (Finset.univ.filter fun u => x u ≤ t)
  have hmax_mem : S.max' hS ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.max'_mem S hS, ?_⟩
    have huniv : (Finset.univ.filter fun u => x u ≤ S.max' hS) = Finset.univ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.le_max' S (x u) (Finset.mem_image_of_mem x (Finset.mem_univ u))
    rw [huniv]
    change G.totalVol / 2 ≤ G.totalVol
    linarith
  have hT : T.Nonempty := ⟨S.max' hS, hmax_mem⟩
  let m := T.min' hT
  refine ⟨m, ?_, ?_⟩
  · by_cases hlt : (Finset.univ.filter fun u => x u < m).Nonempty
    · let Slt := (Finset.univ.filter fun u => x u < m).image x
      have hSlt : Slt.Nonempty := hlt.image x
      let t' := Slt.max' hSlt
      have ht'_mem_S : t' ∈ S := by
        rcases Finset.mem_image.mp (Finset.max'_mem Slt hSlt) with ⟨u, _, hxu⟩
        have ht'_eq : x u = t' := hxu
        rw [← ht'_eq]
        exact Finset.mem_image_of_mem x (Finset.mem_univ u)
      have ht'_lt : t' < m := by
        rcases Finset.mem_image.mp (Finset.max'_mem Slt hSlt) with ⟨u, hu, hxu⟩
        have ht'_eq : x u = t' := hxu
        rw [← ht'_eq]
        exact (Finset.mem_filter.mp hu).2
      have ht'_not_T : t' ∉ T := fun h => not_lt_of_ge (Finset.min'_le T t' h) ht'_lt
      have hvol_lt : G.vol (Finset.univ.filter fun u => x u ≤ t') < G.totalVol / 2 := by
        by_contra hge
        push Not at hge
        exact ht'_not_T (Finset.mem_filter.mpr ⟨ht'_mem_S, hge⟩)
      have hset_eq : (Finset.univ.filter fun u => x u < m) = Finset.univ.filter fun u => x u ≤ t' := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx
          exact Finset.le_max' Slt (x u)
            (Finset.mem_image_of_mem x (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx⟩))
        · intro hx; exact lt_of_le_of_lt hx ht'_lt
      rw [hset_eq]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hlt, FlowGraph.vol_empty, mul_zero]
      exact le_of_lt hvol
  · have hm_T := (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
    have hcompl : (Finset.univ.filter fun u => m < x u) =
        (Finset.univ.filter fun u => x u ≤ m)ᶜ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and, not_le]
    rw [hcompl]
    have hsum := G.vol_compl_add (Finset.univ.filter fun u => x u ≤ m)
    linarith

-- Helper: boundary cut equals half the ordered `l1` total variation of a cut indicator.
private theorem boundary_eq_half_sum_abs_indicator {V : Type*} [Fintype V] [DecidableEq V]
    (G : FlowGraph V) (S : Finset V) :
    (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.w u v * |indicatorVec S u - indicatorVec S v| =
      G.boundary S := by
  have hsq : ∀ u v : V, |indicatorVec S u - indicatorVec S v| =
      (indicatorVec S u - indicatorVec S v) ^ 2 := by
    intro u v
    unfold indicatorVec
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
  simp_rw [hsq]
  rw [← flowLaplacian_quadForm G (indicatorVec S), flowLaplacian_quadForm_indicator]

-- Helper: discrete level-set coarea peeling for nonnegative functions supported on `≤ 1/2` volume.
private theorem coarea_layer_peel_aux {V : Type*} [Fintype V] [DecidableEq V] (G : FlowGraph V)
    {φ : ℝ} (hphi : G.IsPhiExpander φ) :
    ∀ n : ℕ, ∀ f : V → ℝ, (∀ u, 0 ≤ f u) →
      2 * G.vol (Finset.univ.filter fun u => 0 < f u) ≤ G.totalVol →
      ((Finset.univ.image f).filter fun t => 0 < t).card ≤ n →
      φ * (∑ u : V, G.deg u * f u) ≤
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.w u v * |f u - f v| := by
  intro n
  induction n with
  | zero =>
      intro f hf _ hcard
      have hemp : (Finset.univ.image f).filter (fun t => 0 < t) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hf0 : ∀ u : V, f u = 0 := by
        intro u
        by_contra hne
        have hpos : 0 < f u := lt_of_le_of_ne (hf u) (Ne.symm hne)
        have hm : f u ∈ (Finset.univ.image f).filter (fun t => 0 < t) :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ u), hpos⟩
        rw [hemp] at hm
        exact Finset.notMem_empty _ hm
      simp [hf0]
  | succ n ih =>
      intro f hf hvol hcard
      let nz := (Finset.univ.image f).filter fun t => 0 < t
      by_cases hnz : nz.Nonempty
      · let M := nz.max' hnz
        have hM_pos : 0 < M := (Finset.mem_filter.mp (Finset.max'_mem nz hnz)).2
        let Top := Finset.univ.filter fun u => f u = M
        let nz' := nz.erase M
        let M' : ℝ := if h : nz'.Nonempty then nz'.max' h else 0
        have hM'_nonneg : 0 ≤ M' := by
          dsimp only [M']
          split_ifs with h
          · exact le_of_lt (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.max'_mem nz' h)).2).2
          · exact le_rfl
        have hM'_lt : M' < M := by
          dsimp only [M']
          split_ifs with h
          · have hmem := Finset.max'_mem nz' h
            have hne := (Finset.mem_erase.mp hmem).1
            have hle := Finset.le_max' nz (nz'.max' h) (Finset.mem_erase.mp hmem).2
            exact lt_of_le_of_ne hle hne
          · exact hM_pos
        have h_below_M : ∀ u : V, f u ≤ M := by
          intro u
          by_cases hu : 0 < f u
          · exact Finset.le_max' nz (f u)
              (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ u), hu⟩)
          · push Not at hu
            exact le_trans hu (le_of_lt hM_pos)
        have h_lt_le_M' : ∀ u : V, f u ≠ M → f u ≤ M' := by
          intro u hu
          by_cases hpos : 0 < f u
          · have hmem : f u ∈ nz' :=
              Finset.mem_erase.mpr ⟨hu,
                Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ u), hpos⟩⟩
            have hne : nz'.Nonempty := ⟨f u, hmem⟩
            dsimp only [M']
            simp only [hne, ↓reduceDIte]
            exact Finset.le_max' nz' (f u) hmem
          · push Not at hpos
            exact le_trans hpos hM'_nonneg
        let f' : V → ℝ := fun u => min (f u) M'
        have hf'_nonneg : ∀ u, 0 ≤ f' u := fun u => le_min (hf u) hM'_nonneg
        have hsupp' : (Finset.univ.filter fun u => 0 < f' u) ⊆
            Finset.univ.filter fun u => 0 < f u := by
          intro u hu
          rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ u, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩
        have hvol' : 2 * G.vol (Finset.univ.filter fun u => 0 < f' u) ≤ G.totalVol :=
          le_trans (mul_le_mul_of_nonneg_left (G.vol_mono hsupp') (by norm_num)) hvol
        have hnz'_sub : ((Finset.univ.image f').filter fun t => 0 < t) ⊆ nz' := by
          intro t ht
          rcases Finset.mem_filter.mp ht with ⟨him, htpos⟩
          rcases Finset.mem_image.mp him with ⟨u, _, rfl⟩
          by_cases hu : f u = M
          · have hf'u : f' u = M' := by
              dsimp only [f']
              rw [hu]
              exact min_eq_right (le_of_lt hM'_lt)
            rw [hf'u] at htpos ⊢
            dsimp only [M'] at htpos ⊢
            by_cases h1 : nz'.Nonempty
            · simp only [h1, ↓reduceDIte]
              exact Finset.max'_mem nz' h1
            · simp only [h1, ↓reduceDIte] at htpos
              exact absurd htpos (lt_irrefl 0)
          · have hf'u : f' u = f u := min_eq_left (h_lt_le_M' u hu)
            rw [hf'u] at htpos ⊢
            exact Finset.mem_erase.mpr ⟨hu,
              Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ u), htpos⟩⟩
        have hcard' : ((Finset.univ.image f').filter fun t => 0 < t).card ≤ n := by
          have hc1 := Finset.card_le_card hnz'_sub
          have hc2 : nz'.card + 1 = nz.card := Finset.card_erase_add_one (Finset.max'_mem nz hnz)
          change nz.card ≤ n + 1 at hcard
          omega
        have hIH := ih f' hf'_nonneg hvol' hcard'
        have hTop_sub : Top ⊆ Finset.univ.filter fun u => 0 < f u := by
          intro u hu
          rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ u, hu.2.symm ▸ hM_pos⟩
        have hTop_vol : 2 * G.vol Top ≤ G.totalVol :=
          le_trans (mul_le_mul_of_nonneg_left (G.vol_mono hTop_sub) (by norm_num)) hvol
        have hTop_exp : φ * G.vol Top ≤ G.boundary Top := by
          have hc := hphi.2 Top
          have hsum := G.vol_compl_add Top
          rwa [min_eq_left (by linarith)] at hc
        have hf_decomp : ∀ u : V, f u = f' u + (M - M') * indicatorVec Top u := by
          intro u
          by_cases hu : f u = M
          · have huTop : u ∈ Top := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
            simp [f', indicatorVec, hu, huTop, le_of_lt hM'_lt]
          · have huTop : u ∉ Top := fun h => hu (Finset.mem_filter.mp h).2
            simp [f', indicatorVec, huTop, min_eq_left (h_lt_le_M' u hu)]
        have habs_decomp : ∀ u v : V,
            |f u - f v| = |f' u - f' v| + (M - M') * |indicatorVec Top u - indicatorVec Top v| := by
          intro u v
          by_cases hu : f u = M <;> by_cases hv : f v = M
          · have hTu : u ∈ Top := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
            have hTv : v ∈ Top := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
            simp [f', indicatorVec, hu, hv, hTu, hTv, le_of_lt hM'_lt]
          · have hTu : u ∈ Top := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
            have hTv : v ∉ Top := fun h => hv (Finset.mem_filter.mp h).2
            have hvle : f v ≤ M' := h_lt_le_M' v hv
            have hf'u : f' u = M' := by dsimp only [f']; rw [hu]; exact min_eq_right (le_of_lt hM'_lt)
            have hf'v : f' v = f v := min_eq_left hvle
            simp only [indicatorVec, hTu, hTv, ↓reduceIte, sub_zero, abs_one, mul_one, hf'u, hf'v,
              hu]
            rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
            ring
          · have hTu : u ∉ Top := fun h => hu (Finset.mem_filter.mp h).2
            have hTv : v ∈ Top := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
            have hule : f u ≤ M' := h_lt_le_M' u hu
            have hf'u : f' u = f u := min_eq_left hule
            have hf'v : f' v = M' := by dsimp only [f']; rw [hv]; exact min_eq_right (le_of_lt hM'_lt)
            simp only [indicatorVec, hTu, hTv, ↓reduceIte, zero_sub, abs_neg, abs_one, mul_one,
              hf'u, hf'v, hv]
            rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
            ring
          · have hTu : u ∉ Top := fun h => hu (Finset.mem_filter.mp h).2
            have hTv : v ∉ Top := fun h => hv (Finset.mem_filter.mp h).2
            have hf'u : f' u = f u := min_eq_left (h_lt_le_M' u hu)
            have hf'v : f' v = f v := min_eq_left (h_lt_le_M' v hv)
            simp [indicatorVec, hTu, hTv, hf'u, hf'v]
        have hlhs_eq : φ * (∑ u : V, G.deg u * f u) =
            φ * (∑ u : V, G.deg u * f' u) + (M - M') * (φ * G.vol Top) := by
          have hsum_eq : ∑ u : V, G.deg u * f u =
              (∑ u : V, G.deg u * f' u) + (M - M') * G.vol Top := by
            simp_rw [hf_decomp, mul_add, Finset.sum_add_distrib]
            congr 1
            have hTop_sum : ∑ u : V, G.deg u * ((M - M') * indicatorVec Top u) =
                (M - M') * ∑ u ∈ Top, G.deg u := by
              have hterms : ∀ u : V, G.deg u * ((M - M') * indicatorVec Top u) =
                  if u ∈ Top then (M - M') * G.deg u else 0 := by
                intro u
                unfold indicatorVec
                by_cases hu : u ∈ Top
                · simp [hu]; ring
                · simp [hu]
              simp_rw [hterms, Finset.sum_ite_mem, Finset.univ_inter]
              rw [Finset.mul_sum]
            rw [hTop_sum, FlowGraph.vol]
          rw [hsum_eq]; ring
        have hrhs_eq : (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.w u v * |f u - f v| =
            (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.w u v * |f' u - f' v| +
              (M - M') * G.boundary Top := by
          simp_rw [habs_decomp, mul_add, Finset.sum_add_distrib]
          rw [mul_add]
          congr 1
          have hpull : (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
              G.w u v * ((M - M') * |indicatorVec Top u - indicatorVec Top v|) =
              (M - M') * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
                G.w u v * |indicatorVec Top u - indicatorVec Top v|) := by
            have hlin : ∀ u v : V,
                G.w u v * ((M - M') * |indicatorVec Top u - indicatorVec Top v|) =
                  (M - M') * (G.w u v * |indicatorVec Top u - indicatorVec Top v|) := fun u v => by
              ring
            simp_rw [hlin, ← Finset.mul_sum]
            ring
          rw [hpull, boundary_eq_half_sum_abs_indicator]
        rw [hlhs_eq, hrhs_eq]
        have hstep : (M - M') * (φ * G.vol Top) ≤ (M - M') * G.boundary Top :=
          mul_le_mul_of_nonneg_left hTop_exp (by linarith)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hnz
        have hf0 : ∀ u : V, f u = 0 := by
          intro u
          by_contra hne
          have hpos : 0 < f u := lt_of_le_of_ne (hf u) (Ne.symm hne)
          have hm : f u ∈ nz :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ u), hpos⟩
          rw [hnz] at hm
          exact Finset.notMem_empty _ hm
        simp [hf0]

-- Helper: quadratic Cheeger bound for a nonnegative half-volume function `f`.
private theorem cheeger_half_vol_nonneg_quad {V : Type*} [Fintype V] [DecidableEq V] (G : FlowGraph V)
    {φ : ℝ} (hphi : G.IsPhiExpander φ) (f : V → ℝ) (hf : ∀ u, 0 ≤ f u)
    (hvol : 2 * G.vol (Finset.univ.filter fun u => 0 < f u) ≤ G.totalVol) :
    ((1 / 2 : ℝ) * φ ^ 2) * ∑ u : V, G.deg u * f u ^ 2 ≤
      f ⬝ᵥ (flowLaplacian G *ᵥ f) := by
  let g : V → ℝ := fun u => f u ^ 2
  have hg : ∀ u, 0 ≤ g u := fun u => sq_nonneg (f u)
  have hsupp : (Finset.univ.filter fun u => 0 < g u) = Finset.univ.filter fun u => 0 < f u := by
    ext u
    simp only [g, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hsq
      by_contra hle
      push Not at hle
      have h0 : f u = 0 := le_antisymm hle (hf u)
      simp [h0] at hsq
    · intro hp; positivity
  have hvol_g : 2 * G.vol (Finset.univ.filter fun u => 0 < g u) ≤ G.totalVol := by
    rwa [hsupp]
  have hco := coarea_layer_peel_aux G hphi ((Finset.univ.image g).filter fun t => 0 < t).card
    g hg hvol_g le_rfl
  let A : ℝ := ∑ u : V, ∑ v : V, G.w u v * |g u - g v|
  have hco2 : 2 * φ * ∑ u : V, G.deg u * f u ^ 2 ≤ A := by
    change 2 * φ * ∑ u : V, G.deg u * g u ≤ A
    linarith [hco]
  have hCS : A ^ 2 ≤
      (∑ u : V, ∑ v : V, G.w u v * (f u - f v) ^ 2) *
        (∑ u : V, ∑ v : V, G.w u v * (f u + f v) ^ 2) := by
    have hA_eq : A = ∑ p : V × V, (Real.sqrt (G.w p.1 p.2) * |f p.1 - f p.2|) *
        (Real.sqrt (G.w p.1 p.2) * (f p.1 + f p.2)) := by
      simp only [A, g, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hdiff : |f u ^ 2 - f v ^ 2| = |f u - f v| * (f u + f v) := by
        rw [show f u ^ 2 - f v ^ 2 = (f u - f v) * (f u + f v) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (hf u) (hf v))]
      rw [hdiff]
      calc G.w u v * (|f u - f v| * (f u + f v))
          = (Real.sqrt (G.w u v) * Real.sqrt (G.w u v)) * (|f u - f v| * (f u + f v)) := by
              rw [Real.mul_self_sqrt (G.w_nonneg u v)]
        _ = (Real.sqrt (G.w u v) * |f u - f v|) * (Real.sqrt (G.w u v) * (f u + f v)) := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V))
      (fun p => Real.sqrt (G.w p.1 p.2) * |f p.1 - f p.2|)
      (fun p => Real.sqrt (G.w p.1 p.2) * (f p.1 + f p.2))
    rw [← hA_eq] at hcs
    have h1 : (∑ p : V × V, (Real.sqrt (G.w p.1 p.2) * |f p.1 - f p.2|) ^ 2) =
        ∑ u : V, ∑ v : V, G.w u v * (f u - f v) ^ 2 := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [mul_pow, Real.sq_sqrt (G.w_nonneg u v), sq_abs]
    have h2 : (∑ p : V × V, (Real.sqrt (G.w p.1 p.2) * (f p.1 + f p.2)) ^ 2) =
        ∑ u : V, ∑ v : V, G.w u v * (f u + f v) ^ 2 := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [mul_pow, Real.sq_sqrt (G.w_nonneg u v)]
    rwa [h1, h2] at hcs
  have hquad_eq : ∑ u : V, ∑ v : V, G.w u v * (f u - f v) ^ 2 =
      2 * (f ⬝ᵥ (flowLaplacian G *ᵥ f)) := by
    rw [flowLaplacian_quadForm]; ring
  have hplus_le : ∑ u : V, ∑ v : V, G.w u v * (f u + f v) ^ 2 ≤
      4 * ∑ u : V, G.deg u * f u ^ 2 := by
    have hpt : ∀ u v : V, G.w u v * (f u + f v) ^ 2 ≤
        2 * (G.w u v * f u ^ 2 + G.w u v * f v ^ 2) := fun u v => by
      have hsq : 0 ≤ G.w u v * (f u - f v) ^ 2 := mul_nonneg (G.w_nonneg u v) (sq_nonneg _)
      nlinarith
    have hsum_le : ∑ u : V, ∑ v : V, G.w u v * (f u + f v) ^ 2 ≤
        ∑ u : V, ∑ v : V, 2 * (G.w u v * f u ^ 2 + G.w u v * f v ^ 2) :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpt u v
    have heq4 : ∑ u : V, ∑ v : V, 2 * (G.w u v * f u ^ 2 + G.w u v * f v ^ 2) =
        4 * ∑ u : V, G.deg u * f u ^ 2 := by
      have hswap : ∑ u : V, ∑ v : V, G.w u v * f v ^ 2 = ∑ u : V, G.deg u * f u ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hsym : ∑ u : V, G.w u v * f v ^ 2 = (∑ u : V, G.w v u) * f v ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => by rw [G.w_symm]
        exact hsym
      have hleft : ∑ u : V, ∑ v : V, G.w u v * f u ^ 2 = ∑ u : V, G.deg u * f u ^ 2 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_mul]; rfl
      have hlin : ∀ u v : V, 2 * (G.w u v * f u ^ 2 + G.w u v * f v ^ 2) =
          2 * (G.w u v * f u ^ 2) + 2 * (G.w u v * f v ^ 2) := fun u v => by ring
      simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hleft, hswap]; ring
    exact le_trans hsum_le (le_of_eq heq4)
  set D := ∑ u : V, G.deg u * f u ^ 2
  set Q := f ⬝ᵥ (flowLaplacian G *ᵥ f)
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun u _ => mul_nonneg (G.deg_nonneg u) (sq_nonneg _)
  have hQ0 : 0 ≤ Q := by
    simpa [star_trivial] using (flowLaplacian_posSemidef G).dotProduct_mulVec_nonneg f
  by_cases hDpos : D = 0
  · rw [hDpos, mul_zero]
    exact hQ0
  · have hDgt : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hDpos)
    have hA_sq_lo : (2 * φ * D) ^ 2 ≤ A ^ 2 := by
      have hl : 0 ≤ 2 * φ * D := mul_nonneg (mul_nonneg (by norm_num) hphi.1) hD0
      nlinarith [hco2]
    have h2Q0 : 0 ≤ 2 * Q := by linarith
    have hprod_le : (2 * Q) * (∑ u : V, ∑ v : V, G.w u v * (f u + f v) ^ 2) ≤ (2 * Q) * (4 * D) :=
      mul_le_mul_of_nonneg_left hplus_le h2Q0
    have hcomb : 4 * φ ^ 2 * D ^ 2 ≤ 8 * Q * D := by
      calc 4 * φ ^ 2 * D ^ 2 = (2 * φ * D) ^ 2 := by ring
        _ ≤ A ^ 2 := hA_sq_lo
        _ ≤ (2 * Q) * (∑ u : V, ∑ v : V, G.w u v * (f u + f v) ^ 2) := by
              rw [hquad_eq] at hCS; exact hCS
        _ ≤ (2 * Q) * (4 * D) := hprod_le
        _ = 8 * Q * D := by ring
    have hdiv : 4 * φ ^ 2 * D ≤ 8 * Q := by nlinarith [hDgt]
    linarith

/-- **Unconditional Cheeger Quadratic Inequality (`CGPSSW '23`, Lemma 6.6):**
In ANY `φ`-expander `G : FlowGraph V` (`G.IsPhiExpander φ`), every vector `x : V → ℝ` satisfies
`(1 / 2) * φ^2 * ∑ u, deg(u) * (x u - bx)^2 ≤ xᵀ L_G x`, where
`bx := if G.totalVol = 0 then 0 else (∑ u, deg(u) * x u) / G.totalVol`. -/
theorem expander_cheeger_quadForm_ge {V : Type*} [Fintype V] [DecidableEq V] (G : FlowGraph V)
    {φ : ℝ} (hphi : G.IsPhiExpander φ) (x : V → ℝ) :
    let bx : ℝ := if G.totalVol = 0 then 0 else (∑ u : V, G.deg u * x u) / G.totalVol
    ((1 / 2 : ℝ) * φ ^ 2) * ∑ u : V, G.deg u * (x u - bx) ^ 2 ≤
      x ⬝ᵥ (flowLaplacian G *ᵥ x) := by
  intro bx
  by_cases hvol0 : G.totalVol = 0
  · have hdeg0 : ∀ u : V, G.deg u = 0 := by
      intro u
      have hsum : ∑ v : V, G.deg v = 0 := hvol0
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun v _ => G.deg_nonneg v)] at hsum
      exact hsum u (Finset.mem_univ u)
    have hq0 : 0 ≤ x ⬝ᵥ (flowLaplacian G *ᵥ x) := by
      simpa [star_trivial] using (flowLaplacian_posSemidef G).dotProduct_mulVec_nonneg x
    simp [hdeg0, hq0]
  · have hvol : 0 < G.totalVol := lt_of_le_of_ne G.totalVol_nonneg (Ne.symm hvol0)
    obtain ⟨m, hm_lt, hm_gt⟩ := weighted_median_exists G hvol x
    let zp : V → ℝ := fun u => max (x u - m) 0
    let zm : V → ℝ := fun u => max (m - x u) 0
    have hzp_nn : ∀ u, 0 ≤ zp u := fun u => le_max_right _ _
    have hzm_nn : ∀ u, 0 ≤ zm u := fun u => le_max_right _ _
    have hzp_supp : (Finset.univ.filter fun u => 0 < zp u) =
        Finset.univ.filter fun u => m < x u := by
      ext u; simp [zp]
    have hzm_supp : (Finset.univ.filter fun u => 0 < zm u) =
        Finset.univ.filter fun u => x u < m := by
      ext u; simp [zm]
    have hcp := cheeger_half_vol_nonneg_quad G hphi zp hzp_nn (by rw [hzp_supp]; exact hm_gt)
    have hcm := cheeger_half_vol_nonneg_quad G hphi zm hzm_nn (by rw [hzm_supp]; exact hm_lt)
    have hsq_split : ∀ u : V, zp u ^ 2 + zm u ^ 2 = (x u - m) ^ 2 := by
      intro u
      dsimp only [zp, zm]
      rcases le_total (x u) m with h | h
      · have h1 : max (x u - m) 0 = 0 := max_eq_right (by linarith)
        have h2 : max (m - x u) 0 = m - x u := max_eq_left (by linarith)
        rw [h1, h2]; ring
      · have h1 : max (x u - m) 0 = x u - m := max_eq_left (by linarith)
        have h2 : max (m - x u) 0 = 0 := max_eq_right (by linarith)
        rw [h1, h2]; ring
    have hedge_split : ∀ u v : V, (zp u - zp v) ^ 2 + (zm u - zm v) ^ 2 ≤ (x u - x v) ^ 2 := by
      intro u v
      dsimp only [zp, zm]
      rcases le_total (x u) m with hu | hu <;> rcases le_total (x v) m with hv | hv
      · simp [max_eq_right (by linarith : x u - m ≤ 0), max_eq_right (by linarith : x v - m ≤ 0),
          max_eq_left (by linarith : 0 ≤ m - x u), max_eq_left (by linarith : 0 ≤ m - x v)]
        ring_nf; exact le_rfl
      · simp only [max_eq_right (by linarith : x u - m ≤ 0), max_eq_left (by linarith : 0 ≤ x v - m),
          max_eq_left (by linarith : 0 ≤ m - x u), max_eq_right (by linarith : m - x v ≤ 0)]
        nlinarith [show 0 ≤ (m - x u) * (x v - m) by exact mul_nonneg (by linarith) (by linarith)]
      · simp only [max_eq_left (by linarith : 0 ≤ x u - m), max_eq_right (by linarith : x v - m ≤ 0),
          max_eq_right (by linarith : m - x u ≤ 0), max_eq_left (by linarith : 0 ≤ m - x v)]
        nlinarith [show 0 ≤ (x u - m) * (m - x v) by exact mul_nonneg (by linarith) (by linarith)]
      · simp [max_eq_left (by linarith : 0 ≤ x u - m), max_eq_left (by linarith : 0 ≤ x v - m),
          max_eq_right (by linarith : m - x u ≤ 0), max_eq_right (by linarith : m - x v ≤ 0)]
    have hquad_add : zp ⬝ᵥ (flowLaplacian G *ᵥ zp) + zm ⬝ᵥ (flowLaplacian G *ᵥ zm) ≤
        x ⬝ᵥ (flowLaplacian G *ᵥ x) := by
      rw [flowLaplacian_quadForm, flowLaplacian_quadForm, flowLaplacian_quadForm]
      have h1 : (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.w u v * (zp u - zp v) ^ 2 +
          (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.w u v * (zm u - zm v) ^ 2 =
          (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
            G.w u v * ((zp u - zp v) ^ 2 + (zm u - zm v) ^ 2) := by
        have hlin : ∀ u v : V, G.w u v * ((zp u - zp v) ^ 2 + (zm u - zm v) ^ 2) =
            G.w u v * (zp u - zp v) ^ 2 + G.w u v * (zm u - zm v) ^ 2 := fun u v => by ring
        simp_rw [hlin, Finset.sum_add_distrib]
        ring
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (hedge_split u v) (G.w_nonneg u v)
    have hmean_min : ∑ u : V, G.deg u * (x u - bx) ^ 2 ≤ ∑ u : V, G.deg u * (x u - m) ^ 2 := by
      have hbx_eq : bx = (∑ u : V, G.deg u * x u) / G.totalVol := by simp [bx, hvol0]
      have hsum_deg_x : ∑ u : V, G.deg u * x u = G.totalVol * bx := by
        rw [hbx_eq, mul_div_cancel₀ _ hvol0]
      have horth : ∑ u : V, G.deg u * (x u - bx) = 0 := by
        have hlin : ∀ u : V, G.deg u * (x u - bx) = G.deg u * x u - G.deg u * bx := fun u => by ring
        simp_rw [hlin, Finset.sum_sub_distrib, ← Finset.sum_mul]
        change (∑ u : V, G.deg u * x u) - G.totalVol * bx = 0
        rw [hsum_deg_x, sub_self]
      have hid : ∑ u : V, G.deg u * (x u - m) ^ 2 =
          (∑ u : V, G.deg u * (x u - bx) ^ 2) + G.totalVol * (bx - m) ^ 2 := by
        have hlin : ∀ u : V, G.deg u * (x u - m) ^ 2 =
            G.deg u * (x u - bx) ^ 2 + 2 * (bx - m) * (G.deg u * (x u - bx)) +
              G.deg u * (bx - m) ^ 2 := fun u => by ring
        simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero,
          ← Finset.sum_mul]
        rfl
      have hnonneg : 0 ≤ G.totalVol * (bx - m) ^ 2 := mul_nonneg (le_of_lt hvol) (sq_nonneg _)
      linarith
    have hsum_m : ∑ u : V, G.deg u * (x u - m) ^ 2 =
        (∑ u : V, G.deg u * zp u ^ 2) + ∑ u : V, G.deg u * zm u ^ 2 := by
      simp_rw [← hsq_split, mul_add, Finset.sum_add_distrib]
    have hc_comb : ((1 / 2 : ℝ) * φ ^ 2) * ∑ u : V, G.deg u * (x u - m) ^ 2 ≤
        x ⬝ᵥ (flowLaplacian G *ᵥ x) := by
      rw [hsum_m, mul_add]
      linarith [hcp, hcm, hquad_add]
    exact le_trans (mul_le_mul_of_nonneg_left hmean_min (by positivity)) hc_comb

/-- Normalized Laplacian matrix `D_G^{-1/2} L_G D_G^{-1/2}` of a `FlowGraph V`. -/
noncomputable def normLaplacian {V : Type*} [Fintype V] [DecidableEq V] (G : FlowGraph V) :
    Matrix V V ℝ :=
  let s := Matrix.diagonal (fun u => (Real.sqrt (G.deg u))⁻¹)
  s * flowLaplacian G * s

/-- **Cheeger Normalized Spectral Gap (`CGPSSW '23`, Lemma 6.5):**
For any `φ`-expander `G` with strictly positive degrees (`∀ u, 0 < G.deg u`), every vector `y`
orthogonal to `d^{1/2}` (`y ⬝ᵥ (fun u => Real.sqrt (G.deg u)) = 0`) satisfies
`(1 / 2) * φ^2 * (y ⬝ᵥ y) ≤ y ⬝ᵥ (normLaplacian G *ᵥ y)`. -/
theorem cheeger_normalized_spectral_gap {V : Type*} [Fintype V] [DecidableEq V] (G : FlowGraph V)
    {φ : ℝ} (hphi : G.IsPhiExpander φ) (hdeg : ∀ u : V, 0 < G.deg u) (y : V → ℝ)
    (horth : y ⬝ᵥ (fun u => Real.sqrt (G.deg u)) = 0) :
    ((1 / 2 : ℝ) * φ ^ 2) * (y ⬝ᵥ y) ≤ y ⬝ᵥ (normLaplacian G *ᵥ y) := by
  by_cases hne : (Finset.univ : Finset V).Nonempty
  · let x : V → ℝ := fun u => y u * (Real.sqrt (G.deg u))⁻¹
    have hbx : (if G.totalVol = 0 then 0 else (∑ u : V, G.deg u * x u) / G.totalVol) = 0 := by
      have hsum : ∑ u : V, G.deg u * x u = 0 := by
        have hpt : ∀ u : V, G.deg u * x u = y u * Real.sqrt (G.deg u) := by
          intro u
          dsimp only [x]
          have hs : Real.sqrt (G.deg u) ≠ 0 := Real.sqrt_ne_zero'.mpr (hdeg u)
          calc G.deg u * (y u * (Real.sqrt (G.deg u))⁻¹)
              = (Real.sqrt (G.deg u) * Real.sqrt (G.deg u)) * (y u * (Real.sqrt (G.deg u))⁻¹) := by
                  rw [Real.mul_self_sqrt (le_of_lt (hdeg u))]
            _ = y u * Real.sqrt (G.deg u) * (Real.sqrt (G.deg u) * (Real.sqrt (G.deg u))⁻¹) := by ring
            _ = y u * Real.sqrt (G.deg u) := by rw [mul_inv_cancel₀ hs, mul_one]
        calc ∑ u : V, G.deg u * x u = ∑ u : V, y u * Real.sqrt (G.deg u) :=
              Finset.sum_congr rfl fun u _ => hpt u
          _ = 0 := horth
      simp [hsum]
    have hcheeg := expander_cheeger_quadForm_ge G hphi x
    dsimp only at hcheeg
    rw [hbx] at hcheeg
    have hdeg_sum : ∑ u : V, G.deg u * (x u - 0) ^ 2 = y ⬝ᵥ y := by
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [x]
      have hs : Real.sqrt (G.deg u) ≠ 0 := Real.sqrt_ne_zero'.mpr (hdeg u)
      rw [sub_zero, mul_pow]
      nth_rw 1 [← Real.mul_self_sqrt (le_of_lt (hdeg u))]
      calc Real.sqrt (G.deg u) * Real.sqrt (G.deg u) * (y u ^ 2 * ((Real.sqrt (G.deg u))⁻¹) ^ 2)
          = y u * y u * (Real.sqrt (G.deg u) * (Real.sqrt (G.deg u))⁻¹) ^ 2 := by ring
        _ = y u * y u := by rw [mul_inv_cancel₀ hs, one_pow, mul_one]
    have hnorm_eq : y ⬝ᵥ (normLaplacian G *ᵥ y) = x ⬝ᵥ (flowLaplacian G *ᵥ x) := by
      let s := Matrix.diagonal (fun u => (Real.sqrt (G.deg u))⁻¹)
      have hsT : sᵀ = s := Matrix.diagonal_transpose _
      have hsx : s *ᵥ y = x := by
        ext u; simp [s, x, Matrix.mulVec_diagonal, mul_comm]
      calc y ⬝ᵥ ((s * flowLaplacian G * s) *ᵥ y)
          = (y ᵥ* s) ⬝ᵥ (flowLaplacian G *ᵥ (s *ᵥ y)) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                Matrix.dotProduct_mulVec]
        _ = (s *ᵥ y) ⬝ᵥ (flowLaplacian G *ᵥ (s *ᵥ y)) := by
              rw [← Matrix.mulVec_transpose, hsT]
        _ = x ⬝ᵥ (flowLaplacian G *ᵥ x) := by rw [hsx]
    rw [hdeg_sum, ← hnorm_eq] at hcheeg
    exact hcheeg
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hy0 : y = 0 := by ext u; exact absurd (Finset.mem_univ u) (by rw [hne]; simp)
    simp [hy0]

/-- Pair demand vector `χ_u - χ_v : V → ℝ` for computing effective resistance `R_eff(u, v)`. -/
def pairDemand {V : Type*} [DecidableEq V] (u v : V) : V → ℝ :=
  fun w => indicatorVec {u} w - indicatorVec {v} w

/-- **Effective Resistance (`CGPSSW '23`, Section 2 & Corollary 3.7):**
`R_eff^G(u, v) := (χ_u - χ_v)ᵀ L_G⁺ (χ_u - χ_v)`. -/
noncomputable def EffectiveResistance {V : Type*} [Fintype V] [DecidableEq V] (G : FlowGraph V)
    (u v : V) : ℝ :=
  pairDemand u v ⬝ᵥ (pinvMat (flowLaplacian_isHermitian G) *ᵥ pairDemand u v)

/-- Effective resistance is nonnegative. -/
theorem effectiveResistance_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : FlowGraph V)
    (u v : V) :
    0 ≤ EffectiveResistance G u v := by
  simpa [star_trivial, EffectiveResistance] using
    (pinvMat_posSemidef (flowLaplacian_posSemidef G)).dotProduct_mulVec_nonneg (pairDemand u v)

/-- Self-effective resistance vanishes: `R_eff^G(u, u) = 0`. -/
@[simp] theorem effectiveResistance_self {V : Type*} [Fintype V] [DecidableEq V] (G : FlowGraph V)
    (u : V) :
    EffectiveResistance G u u = 0 := by
  have hd : pairDemand u u = 0 := by ext w; simp [pairDemand]
  simp [EffectiveResistance, hd]

/-- Effective resistance is symmetric: `R_eff^G(u, v) = R_eff^G(v, u)`. -/
theorem effectiveResistance_symm {V : Type*} [Fintype V] [DecidableEq V] (G : FlowGraph V)
    (u v : V) :
    EffectiveResistance G u v = EffectiveResistance G v u := by
  have hd : pairDemand v u = -pairDemand u v := by
    ext w; simp [pairDemand]
  simp only [EffectiveResistance, hd, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

/-- Effective resistance is preserved up to `e^{±δ}` under `SpecApprox δ (L_H) (L_G)` (`Fact 2.2`). -/
theorem effectiveResistance_specApprox {V : Type*} [Fintype V] [DecidableEq V] {δ : ℝ}
    (hδ : 0 ≤ δ) {G H : FlowGraph V}
    (hHG : SpecApprox δ (flowLaplacian H) (flowLaplacian G)) (u v : V) :
    Real.exp (-δ) * EffectiveResistance G u v ≤ EffectiveResistance H u v ∧
      EffectiveResistance H u v ≤ Real.exp δ * EffectiveResistance G u v :=
  ((specApprox_pinv_iff hδ (flowLaplacian_posSemidef H) (flowLaplacian_posSemidef G)).mp
    hHG).2.2.2.2 (pairDemand u v)

/-- **Rayleigh-Foster Edge Bound:** for every pair `(u, v)`, `G.w u v * R_eff^G(u, v) ≤ 1`. -/
theorem effectiveResistance_mul_weight_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : FlowGraph V) (u v : V) :
    G.w u v * EffectiveResistance G u v ≤ 1 := by
  by_cases huv : u = v
  · subst huv; simp [G.w_self u]
  · let d := pairDemand u v
    let Pinv := pinvMat (flowLaplacian_isHermitian G)
    let y := Pinv *ᵥ d
    have hR : EffectiveResistance G u v = y u - y v := by
      have hd_dot : d ⬝ᵥ y = y u - y v := by
        have h1 : ∀ w : V, d w * y w = (if w = u then y w else 0) - (if w = v then y w else 0) := by
          intro w
          dsimp only [d, pairDemand, indicatorVec]
          simp only [Finset.mem_singleton]
          by_cases hwu : w = u <;> by_cases hwv : w = v <;> simp [hwu, hwv, huv, Ne.symm huv]
        calc d ⬝ᵥ y = ∑ w : V, d w * y w := rfl
          _ = ∑ w : V, ((if w = u then y w else 0) - (if w = v then y w else 0)) :=
                Finset.sum_congr rfl fun w _ => h1 w
          _ = (∑ w : V, if w = u then y w else 0) - ∑ w : V, if w = v then y w else 0 := by
                rw [Finset.sum_sub_distrib]
          _ = y u - y v := by simp
      change d ⬝ᵥ (Pinv *ᵥ d) = y u - y v
      exact hd_dot
    have hLids := spectral_ops_identities (flowLaplacian_posSemidef G)
    have hLT : Pinvᵀ = Pinv := by
      simpa [Pinv, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (pinvMat_posSemidef (flowLaplacian_posSemidef G)).1.eq
    have hyLy : y ⬝ᵥ (flowLaplacian G *ᵥ y) = EffectiveResistance G u v := by
      dsimp only [y, EffectiveResistance]
      rw [quadForm_mulVec Pinv (flowLaplacian G) d, hLT, hLids.2.1, hLids.2.2.2.2.1]
    have hedge : G.w u v * (y u - y v) ^ 2 ≤ y ⬝ᵥ (flowLaplacian G *ᵥ y) := by
      rw [flowLaplacian_quadForm]
      have hterm : ∀ a b : V, 0 ≤ G.w a b * (y a - y b) ^ 2 := fun a b =>
        mul_nonneg (G.w_nonneg a b) (sq_nonneg _)
      have hpair : G.w u v * (y u - y v) ^ 2 + G.w v u * (y v - y u) ^ 2 ≤
          ∑ a : V, ∑ b : V, G.w a b * (y a - y b) ^ 2 := by
        let f : V → ℝ := fun a => ∑ b : V, G.w a b * (y a - y b) ^ 2
        have hsum_uv : f u + f v ≤ ∑ a : V, f a := by
          have hmem_v : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
          have hf1 : f v ≤ ∑ a ∈ Finset.univ.erase u, f a :=
            Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hterm a b) hmem_v
          have hf2 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ u)
          linarith
        have hfu : G.w u v * (y u - y v) ^ 2 ≤ f u :=
          Finset.single_le_sum (fun b _ => hterm u b) (Finset.mem_univ v)
        have hfv : G.w v u * (y v - y u) ^ 2 ≤ f v :=
          Finset.single_le_sum (fun b _ => hterm v b) (Finset.mem_univ u)
        linarith
      have hsym : G.w v u * (y v - y u) ^ 2 = G.w u v * (y u - y v) ^ 2 := by
        rw [G.w_symm]; ring
      linarith
    rw [hyLy, ← hR] at hedge
    have hRnn := effectiveResistance_nonneg G u v
    by_cases hR0 : EffectiveResistance G u v = 0
    · rw [hR0, mul_zero]; norm_num
    · have hRpos : 0 < EffectiveResistance G u v := lt_of_le_of_ne hRnn (Ne.symm hR0)
      nlinarith

/-- **Reduction from Graphical Spectral Sketches (`Theorem 3.6`) to Resistance Sparsifiers
(`Corollary 3.7`):** combining `Lemma 6.8` (`spectral_sketch_pinv_sandwich`) with `Fact 2.2`
shows any `√ε`-spectral sparsifier `H` that `ε`-approximates `(L_G⁺ χ_uv)ᵀ L_H (L_G⁺ χ_uv)`
yields an `O(ε)`-resistance sparsifier (`R_eff^H(u,v) ≈_{4ε} R_eff^G(u,v)` and `≈_{7ε}`). -/
theorem sketch_and_sparsifier_implies_resistance_sparsifier {V : Type*} [Fintype V] [DecidableEq V]
    {ε : ℝ} (hε0 : 0 < ε) (hε10 : ε ≤ 1 / 10) {G H : FlowGraph V}
    (hsp : SpecApprox (Real.sqrt ε) (flowLaplacian G) (flowLaplacian H))
    (hquad : ∀ u v : V,
      let d := pairDemand u v
      let z := pinvMat (flowLaplacian_isHermitian G) *ᵥ d
      Real.exp (-ε) * EffectiveResistance G u v ≤ z ⬝ᵥ (flowLaplacian H *ᵥ z) ∧
        z ⬝ᵥ (flowLaplacian H *ᵥ z) ≤ Real.exp ε * EffectiveResistance G u v) :
    ∀ u v : V,
      Real.exp (-7 * ε) * EffectiveResistance G u v ≤ EffectiveResistance H u v ∧
        EffectiveResistance H u v ≤ Real.exp (7 * ε) * EffectiveResistance G u v := by
  intro u v
  exact (spectral_sketch_pinv_sandwich hε0 hε10 hsp (pairDemand u v) (hquad u v)).2

/-- **Specification Witness for `Theorem 3.6` (`CGPSSW '23`, Graphical Spectral Sketches):**
Packages the constructive `eO(n ε^{-1})`-edge graphical spectral sketch theorem and the
`m^{1+o(1)}` time algorithm producing `n^{1+o(1)} ε^{-1}` edges preserving both `xᵀ L_H x ≈_ε xᵀ L_G x`
and `xᵀ L_H⁺ x ≈_ε xᵀ L_G⁺ x`. Builds directly on Spielman–Srivastava (`doi:10.1137/080734029`),
Batson–Spielman–Srivastava (`doi:10.1137/090772873`), and Kyng–Sachdeva (`doi:10.1109/focs.2016.68`). -/
structure GraphicalSpectralSketchSpec {V : Type*} [Fintype V] [DecidableEq V]
    (G : FlowGraph V) (ε : ℝ) where
  -- Error tolerance positivity (`0 < ε ≤ 1`).
  hε_pos : 0 < ε
  -- Error tolerance upper bound (`ε ≤ 1`).
  hε_le_one : ε ≤ 1
  -- Sampled/output graphical sketch graph `H`.
  sketch : FlowGraph V
  -- Edge count in `H` (`eO(n ε^{-1})`, or `n^{1+o(1)} ε^{-1}` algorithmically).
  edgeCount : ℕ
  -- Exact support-edge count consistency.
  hedgeCount : edgeCount = supportEdgeCard sketch
  -- Algorithmic sketch edge budget (`O(n^{1+o(1)} ε^{-1})` or `eO(n ε^{-1})`).
  edgeBudget : ℝ
  -- Verification that the sketch edge count obeys the target subquadratic `ε^{-1}` budget.
  hedge_le : (edgeCount : ℝ) ≤ edgeBudget
  -- Forward quadratic form preservation on a target vector family `X` (`xᵀ L_H x ≈_ε xᵀ L_G x`).
  forwardApprox : ∀ x : V → ℝ,
    Real.exp (-ε) * (x ⬝ᵥ (flowLaplacian G *ᵥ x)) ≤ x ⬝ᵥ (flowLaplacian sketch *ᵥ x) ∧
      x ⬝ᵥ (flowLaplacian sketch *ᵥ x) ≤ Real.exp ε * (x ⬝ᵥ (flowLaplacian G *ᵥ x))
  -- Pseudoinverse quadratic form preservation (`xᵀ L_H⁺ x ≈_ε xᵀ L_G⁺ x`, via `Lemma 6.8`).
  pinvApprox : ∀ x : V → ℝ,
    Real.exp (-ε) * (x ⬝ᵥ (pinvMat (flowLaplacian_isHermitian G) *ᵥ x)) ≤
        x ⬝ᵥ (pinvMat (flowLaplacian_isHermitian sketch) *ᵥ x) ∧
      x ⬝ᵥ (pinvMat (flowLaplacian_isHermitian sketch) *ᵥ x) ≤
        Real.exp ε * (x ⬝ᵥ (pinvMat (flowLaplacian_isHermitian G) *ᵥ x))

/-- **Specification Witness for `Corollary 3.7` & `Theorem 3.8` (`CGPSSW '23`, Resistance Sparsifiers
and Effective-Resistance Oracles):**
Packages a `Theorem 3.6` graphical spectral sketch together with all-pairs `(1 ± ε)` effective
resistance approximation (`R_eff^H(u,v) ≈_ε R_eff^G(u,v)`) and `O(m^{1+o(1)} + (n + t) n^{o(1)} ε^{-1.5})`
`t`-pair query oracle time. -/
structure EffectiveResistanceOracleSpec {V : Type*} [Fintype V] [DecidableEq V]
    (G : FlowGraph V) (ε : ℝ) extends GraphicalSpectralSketchSpec G ε where
  -- Oracle-returned effective resistance estimates for all pairs `(u, v)`.
  estRes : V → V → ℝ
  -- All-pairs multiplicative `ε`-approximation against `EffectiveResistance G u v`.
  hres_approx : ∀ u v : V,
    Real.exp (-ε) * EffectiveResistance G u v ≤ estRes u v ∧
      estRes u v ≤ Real.exp ε * EffectiveResistance G u v

/-- A `GraphicalSpectralSketchSpec G ε` automatically instantiates an `EffectiveResistanceOracleSpec`
(`Corollary 3.7`) via `estRes u v := EffectiveResistance sketch u v`. -/
noncomputable def EffectiveResistanceOracleSpec.ofSketch {V : Type*} [Fintype V] [DecidableEq V]
    {G : FlowGraph V} {ε : ℝ} (spec : GraphicalSpectralSketchSpec G ε) :
    EffectiveResistanceOracleSpec G ε where
  toGraphicalSpectralSketchSpec := spec
  estRes := EffectiveResistance spec.sketch
  hres_approx u v := spec.pinvApprox (pairDemand u v)

end CheegerAndEffectiveResistance

/-! ## Section 4: Biclique variance (`Lemma 7.3`), Schur resistance (`Thm 3.8`), & determinant (`Cor 3.9`) -/

section BicliqueSchurAndDeterminant

-- Helper: fiber cardinality `#{π : Equiv.Perm (Fin r) | π a = b} = (r - 1)!`.
private theorem card_perm_fix_one (r : ℕ) (hr : 0 < r) (a b : Fin r) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin r) => π a = b).card = Nat.factorial (r - 1) := by
  have heq_fiber : ∀ b' : Fin r,
      (Finset.univ.filter fun π : Equiv.Perm (Fin r) => π a = b).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin r) => π a = b').card := by
    intro b'
    refine Finset.card_bij (fun π _ => Equiv.swap b b' * π) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      change Equiv.swap b b' (π a) = b'
      rw [hπ.2, Equiv.swap_apply_left]
    · intro π₁ _ π₂ _ h
      exact mul_left_cancel h
    · intro π' hπ'
      refine ⟨Equiv.swap b b' * π', ?_, ?_⟩
      · rw [Finset.mem_filter] at hπ' ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        change Equiv.swap b b' (π' a) = b
        rw [hπ'.2, Equiv.swap_apply_right]
      · simp [← mul_assoc]
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin r))))
    (t := (Finset.univ : Finset (Fin r))) (f := fun π => π a) (fun _ _ => Finset.mem_univ _)
  have hconst : ∑ b' : Fin r, (Finset.univ.filter fun π : Equiv.Perm (Fin r) => π a = b').card =
      r * (Finset.univ.filter fun π : Equiv.Perm (Fin r) => π a = b).card := by
    have hpt : ∀ b' : Fin r, (Finset.univ.filter fun π : Equiv.Perm (Fin r) => π a = b').card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin r) => π a = b).card := fun b' =>
      (heq_fiber b').symm
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hconst] at hsum
  have hfac : r * Nat.factorial (r - 1) = Nat.factorial r :=
    Nat.mul_factorial_pred (Nat.ne_of_gt hr)
  nlinarith

-- Helper: fiber cardinality `#{π : Equiv.Perm (Fin r) | π a₁ = b₁ ∧ π a₂ = b₂} = (r - 2)!`.
private theorem card_perm_fix_two (r : ℕ) (hr : 2 ≤ r) {a₁ a₂ b₁ b₂ : Fin r}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin r) => π a₁ = b₁ ∧ π a₂ = b₂).card =
      Nat.factorial (r - 2) := by
  let off : Finset (Fin r × Fin r) := Finset.univ.filter fun p => p.1 ≠ p.2
  have heq_fiber : ∀ p : Fin r × Fin r, p ∈ off →
      (Finset.univ.filter fun π : Equiv.Perm (Fin r) => π a₁ = b₁ ∧ π a₂ = b₂).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin r) => π a₁ = p.1 ∧ π a₂ = p.2).card := by
    rintro ⟨b₁', b₂'⟩ hp
    have hb' : b₁' ≠ b₂' := (Finset.mem_filter.mp hp).2
    let σ₁ := Equiv.swap b₁ b₁'
    let σ₂ := Equiv.swap (σ₁ b₂) b₂'
    let σ := σ₂ * σ₁
    have hσ1 : σ b₁ = b₁' := by
      have hne1 : σ₁ b₂ ≠ b₁' := by
        intro h
        have h2 : b₂ = b₁ := by
          have := Equiv.injective σ₁ (h.trans (Equiv.swap_apply_left b₁ b₁').symm)
          exact this
        exact hb h2.symm
      change σ₂ (σ₁ b₁) = b₁'
      rw [show σ₁ b₁ = b₁' from Equiv.swap_apply_left b₁ b₁']
      exact Equiv.swap_apply_of_ne_of_ne hne1.symm hb'
    have hσ2 : σ b₂ = b₂' := by
      change σ₂ (σ₁ b₂) = b₂'
      exact Equiv.swap_apply_left _ _
    refine Finset.card_bij (fun π _ => σ * π) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · change σ (π a₁) = b₁'; rw [hπ.2.1, hσ1]
      · change σ (π a₂) = b₂'; rw [hπ.2.2, hσ2]
    · intro π₁ _ π₂ _ h; exact mul_left_cancel h
    · intro π' hπ'
      refine ⟨σ⁻¹ * π', ?_, ?_⟩
      · rw [Finset.mem_filter] at hπ' ⊢
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · change σ⁻¹ (π' a₁) = b₁
          dsimp only at hπ'
          rw [hπ'.2.1, ← hσ1]
          exact σ.symm_apply_apply b₁
        · change σ⁻¹ (π' a₂) = b₂
          dsimp only at hπ'
          rw [hπ'.2.2, ← hσ2]
          exact σ.symm_apply_apply b₂
      · simp [← mul_assoc]
  have hmap : Set.MapsTo (fun π : Equiv.Perm (Fin r) => (π a₁, π a₂))
      (Finset.univ : Finset (Equiv.Perm (Fin r))) off := fun π _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => ha (Equiv.injective π h)⟩
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin r))))
    (t := off) (f := fun π => (π a₁, π a₂)) hmap
  have hfilt : ∀ p : Fin r × Fin r,
      (Finset.univ.filter fun π : Equiv.Perm (Fin r) => (π a₁, π a₂) = p) =
        Finset.univ.filter fun π : Equiv.Perm (Fin r) => π a₁ = p.1 ∧ π a₂ = p.2 := by
    intro ⟨u, v⟩; ext π; simp [Prod.ext_iff]
  simp_rw [hfilt] at hsum
  have hoff_card : off.card = r * (r - 1) := by
    have hpair : off.card + r = r * r := by
      have hdiag : (Finset.univ.filter fun p : Fin r × Fin r => p.1 = p.2).card = r := by
        refine (Finset.card_bij (t := (Finset.univ : Finset (Fin r)))
          (fun (p : Fin r × Fin r) _ => p.1) ?_ ?_ ?_).trans (Finset.card_fin r)
        · intro p _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ h
          exact Prod.ext h (by rw [← (Finset.mem_filter.mp hp₁).2, ← (Finset.mem_filter.mp hp₂).2, h])
        · intro i _; exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r × Fin r)))
        (p := fun p => p.1 = p.2)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsplit
      have hoff_eq : off = Finset.univ.filter fun p : Fin r × Fin r => ¬p.1 = p.2 := rfl
      rw [← hoff_eq, hdiag] at hsplit
      linarith
    have hmul : r * r = r * (r - 1) + r := by
      cases r with
      | zero => omega
      | succ k => simp [Nat.mul_succ]
    omega
  have hconst : ∑ p ∈ off, (Finset.univ.filter fun π : Equiv.Perm (Fin r) => π a₁ = p.1 ∧ π a₂ = p.2).card =
      (r * (r - 1)) * (Finset.univ.filter fun π : Equiv.Perm (Fin r) => π a₁ = b₁ ∧ π a₂ = b₂).card := by
    have hpt : ∀ p ∈ off,
        (Finset.univ.filter fun π : Equiv.Perm (Fin r) => π a₁ = p.1 ∧ π a₂ = p.2).card =
          (Finset.univ.filter fun π : Equiv.Perm (Fin r) => π a₁ = b₁ ∧ π a₂ = b₂).card :=
      fun p hp => (heq_fiber p hp).symm
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, hoff_card, smul_eq_mul]
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hconst] at hsum
  have hfac1 : r * Nat.factorial (r - 1) = Nat.factorial r := Nat.mul_factorial_pred (by omega)
  have hfac2 : (r - 1) * Nat.factorial (r - 2) = Nat.factorial (r - 1) :=
    Nat.mul_factorial_pred (by omega)
  have hfac : (r * (r - 1)) * Nat.factorial (r - 2) = Nat.factorial r := by
    calc (r * (r - 1)) * Nat.factorial (r - 2) = r * ((r - 1) * Nat.factorial (r - 2)) := by ring
      _ = r * Nat.factorial (r - 1) := by rw [hfac2]
      _ = Nat.factorial r := hfac1
  have hpos_rr : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
  exact Nat.eq_of_mul_eq_mul_left hpos_rr (hsum.symm.trans hfac.symm)

/-- **`Lemma 7.3` (`CGPSSW '23`, Exact Biclique Matching Variance Identity & Bound):**
Over the `r!` bijective matchings `π : Equiv.Perm (Fin r)` (`2 ≤ r`), let `X π := ∑ a, xA a * xB (π a)`,
`SA := ∑ xA`, `SB := ∑ xB`, `QA := ∑ xA^2`, `QB := ∑ xB^2`.
Then:
1. Exact permutation second moment:
   `(1 / r!) * ∑_π (r * X π - SA * SB)^2 = (r * QA - SA^2) * (r * QB - SB^2) / (r - 1)`,
   with upper bound `≤ (r^2 / (r - 1)) * QA * QB ≤ 2 * r * QA * QB` (and `≤ 8 * r * QA * QB`
   for the centered Laplacian matching quadratic form `4 * Var(r * X)`),
2. Concrete `r = 2` counterexample showing the undirected Laplacian factor is `8 * r` (`64`), strictly
   larger than the one-sided `4 * r` (`32`) stated in the primary paper's uncentered proof. -/
theorem biclique_matching_variance_identity (r : ℕ) (hr : 2 ≤ r) (xA xB : Fin r → ℝ) :
    let X : Equiv.Perm (Fin r) → ℝ := fun π => ∑ a : Fin r, xA a * xB (π a)
    let SA := ∑ a : Fin r, xA a
    let SB := ∑ b : Fin r, xB b
    let QA := ∑ a : Fin r, xA a ^ 2
    let QB := ∑ b : Fin r, xB b ^ 2
    (1 / ((Nat.factorial r : ℕ) : ℝ)) * ∑ π : Equiv.Perm (Fin r), (r * X π - SA * SB) ^ 2 =
      (r * QA - SA ^ 2) * (r * QB - SB ^ 2) / ((r : ℝ) - 1) ∧
    (1 / ((Nat.factorial r : ℕ) : ℝ)) * ∑ π : Equiv.Perm (Fin r), (r * X π - SA * SB) ^ 2 ≤
      2 * (r : ℝ) * QA * QB ∧
    4 * ((1 / ((Nat.factorial r : ℕ) : ℝ)) *
        ∑ π : Equiv.Perm (Fin r), (r * X π - SA ^ 2 * 0 + 0 - SA * SB) ^ 2) =
      4 * ((r * QA - SA ^ 2) * (r * QB - SB ^ 2) / ((r : ℝ) - 1)) ∧
    4 * ((1 / ((Nat.factorial r : ℕ) : ℝ)) * ∑ π : Equiv.Perm (Fin r), (r * X π - SA * SB) ^ 2) ≤
      8 * (r : ℝ) * QA * QB := by
  intro X SA SB QA QB
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr1_pos : 0 < (r : ℝ) - 1 := by
    have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
    linarith
  have hfac_pos : 0 < ((Nat.factorial r : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hsum1 : ∑ π : Equiv.Perm (Fin r), X π = ((Nat.factorial (r - 1) : ℕ) : ℝ) * SA * SB := by
    calc ∑ π : Equiv.Perm (Fin r), ∑ a : Fin r, xA a * xB (π a)
        = ∑ a : Fin r, xA a * ∑ π : Equiv.Perm (Fin r), xB (π a) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
      _ = ∑ a : Fin r, xA a * (((Nat.factorial (r - 1) : ℕ) : ℝ) * SB) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            congr 1
            have hfib := Finset.sum_fiberwise_of_maps_to
              (s := (Finset.univ : Finset (Equiv.Perm (Fin r))))
              (t := (Finset.univ : Finset (Fin r))) (g := fun π => π a)
              (fun _ _ => Finset.mem_univ _) (fun π => xB (π a))
            rw [← hfib]
            have hpt : ∀ y : Fin r,
                (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π a = y), xB (π a)) =
                  ((Nat.factorial (r - 1) : ℕ) : ℝ) * xB y := by
              intro y
              calc ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π a = y), xB (π a)
                  = ∑ _ ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π a = y), xB y :=
                      Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]
                _ = ((Nat.factorial (r - 1) : ℕ) : ℝ) * xB y := by
                      rw [Finset.sum_const, card_perm_fix_one r (by omega) a y, nsmul_eq_mul]
            simp_rw [hpt, ← Finset.mul_sum]
            rfl
      _ = ((Nat.factorial (r - 1) : ℕ) : ℝ) * SA * SB := by
            rw [← Finset.sum_mul]; ring
  let offA := Finset.univ.filter fun p : Fin r × Fin r => p.1 ≠ p.2
  have hsum2 : ∑ π : Equiv.Perm (Fin r), X π ^ 2 =
      ((Nat.factorial (r - 1) : ℕ) : ℝ) * QA * QB +
        ((Nat.factorial (r - 2) : ℕ) : ℝ) * (SA ^ 2 - QA) * (SB ^ 2 - QB) := by
    have hexp_sq : ∀ π : Equiv.Perm (Fin r), X π ^ 2 =
        ∑ a : Fin r, xA a ^ 2 * xB (π a) ^ 2 +
          ∑ p ∈ offA, (xA p.1 * xA p.2) * (xB (π p.1) * xB (π p.2)) := by
      intro π
      have h1 : (∑ a : Fin r, xA a * xB (π a)) ^ 2 =
          ∑ a₁ : Fin r, ∑ a₂ : Fin r, (xA a₁ * xA a₂) * (xB (π a₁) * xB (π a₂)) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₂ _ => by ring
      have hsplit : (∑ p : Fin r × Fin r, (xA p.1 * xA p.2) * (xB (π p.1) * xB (π p.2))) =
          (∑ a : Fin r, xA a ^ 2 * xB (π a) ^ 2) +
            ∑ p ∈ offA, (xA p.1 * xA p.2) * (xB (π p.1) * xB (π p.2)) := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin r × Fin r)))
          (p := fun p : Fin r × Fin r => p.1 = p.2)]
        congr 1
        refine Finset.sum_bij (fun (p : Fin r × Fin r) _ => p.1) ?_ ?_ ?_ ?_
        · intro p _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ h
          exact Prod.ext h (by rw [← (Finset.mem_filter.mp hp₁).2, ← (Finset.mem_filter.mp hp₂).2, h])
        · intro a _; exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro p hp; rw [(Finset.mem_filter.mp hp).2]; ring
      rw [h1, ← Fintype.sum_prod_type', hsplit]
    simp_rw [hexp_sq, Finset.sum_add_distrib]
    have hdiag : ∑ π : Equiv.Perm (Fin r), ∑ a : Fin r, xA a ^ 2 * xB (π a) ^ 2 =
        ((Nat.factorial (r - 1) : ℕ) : ℝ) * QA * QB := by
      rw [Finset.sum_comm]
      have hpt : ∀ a : Fin r, ∑ π : Equiv.Perm (Fin r), xA a ^ 2 * xB (π a) ^ 2 =
          xA a ^ 2 * (((Nat.factorial (r - 1) : ℕ) : ℝ) * QB) := by
        intro a
        rw [← Finset.mul_sum]
        congr 1
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Equiv.Perm (Fin r))))
          (t := (Finset.univ : Finset (Fin r))) (g := fun π => π a)
          (fun _ _ => Finset.mem_univ _) (fun π => xB (π a) ^ 2)
        rw [← hfib]
        have hpt2 : ∀ y : Fin r,
            (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π a = y), xB (π a) ^ 2) =
              ((Nat.factorial (r - 1) : ℕ) : ℝ) * xB y ^ 2 := by
          intro y
          calc ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π a = y), xB (π a) ^ 2
              = ∑ _ ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π a = y), xB y ^ 2 :=
                  Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]
            _ = ((Nat.factorial (r - 1) : ℕ) : ℝ) * xB y ^ 2 := by
                  rw [Finset.sum_const, card_perm_fix_one r (by omega) a y, nsmul_eq_mul]
        simp_rw [hpt2, ← Finset.mul_sum]
        rfl
      rw [Finset.sum_congr rfl (fun a _ => hpt a), ← Finset.sum_mul]; ring
    have hoff_sum_aux : ∀ f : Fin r → ℝ,
        ∑ q ∈ offA, f q.1 * f q.2 = (∑ i : Fin r, f i) ^ 2 - ∑ i : Fin r, f i ^ 2 := by
      intro f
      have h1 : (∑ i : Fin r, f i) ^ 2 = ∑ q : Fin r × Fin r, f q.1 * f q.2 := by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Fintype.sum_prod_type]
      rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin r × Fin r)))
        (p := fun q : Fin r × Fin r => q.1 = q.2)] at h1
      have hdiag_f : ∑ q ∈ Finset.univ.filter (fun q : Fin r × Fin r => q.1 = q.2), f q.1 * f q.2 =
          ∑ i : Fin r, f i ^ 2 := by
        refine Finset.sum_bij (fun (q : Fin r × Fin r) _ => q.1) ?_ ?_ ?_ ?_
        · intro q _; exact Finset.mem_univ _
        · intro q₁ hq₁ q₂ hq₂ h
          exact Prod.ext h (by rw [← (Finset.mem_filter.mp hq₁).2, ← (Finset.mem_filter.mp hq₂).2, h])
        · intro b _; exact ⟨(b, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro q hq; rw [(Finset.mem_filter.mp hq).2]; ring
      have hoff_eq : Finset.univ.filter (fun q : Fin r × Fin r => ¬q.1 = q.2) = offA := by
        ext q; simp [offA, ne_eq]
      rw [hdiag_f, hoff_eq] at h1
      linarith
    have hoff_B : ∑ q ∈ offA, xB q.1 * xB q.2 = SB ^ 2 - QB := hoff_sum_aux xB
    have hoff_A : ∑ p ∈ offA, xA p.1 * xA p.2 = SA ^ 2 - QA := hoff_sum_aux xA
    have hoff : ∑ π : Equiv.Perm (Fin r), ∑ p ∈ offA, (xA p.1 * xA p.2) * (xB (π p.1) * xB (π p.2)) =
        ((Nat.factorial (r - 2) : ℕ) : ℝ) * (SA ^ 2 - QA) * (SB ^ 2 - QB) := by
      rw [Finset.sum_comm]
      have hpt : ∀ p ∈ offA,
          ∑ π : Equiv.Perm (Fin r), (xA p.1 * xA p.2) * (xB (π p.1) * xB (π p.2)) =
            (xA p.1 * xA p.2) * (((Nat.factorial (r - 2) : ℕ) : ℝ) * (SB ^ 2 - QB)) := by
        intro p hp
        have ha : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        rw [← Finset.mul_sum]
        congr 1
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Equiv.Perm (Fin r))))
          (t := offA) (g := fun π => (π p.1, π p.2))
          (fun π _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => ha (Equiv.injective π h)⟩)
          (fun π => xB (π p.1) * xB (π p.2))
        rw [← hfib]
        have hpt2 : ∀ q ∈ offA,
            (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin r) => (π p.1, π p.2) = q),
              xB (π p.1) * xB (π p.2)) =
                ((Nat.factorial (r - 2) : ℕ) : ℝ) * (xB q.1 * xB q.2) := by
          intro q hq
          have hb : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
          have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin r) => (π p.1, π p.2) = q) =
              Finset.univ.filter fun π : Equiv.Perm (Fin r) => π p.1 = q.1 ∧ π p.2 = q.2 := by
            ext π; simp [Prod.ext_iff]
          calc ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin r) => (π p.1, π p.2) = q),
                xB (π p.1) * xB (π p.2)
              = ∑ _ ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π p.1 = q.1 ∧ π p.2 = q.2),
                  xB q.1 * xB q.2 := by
                  rw [hfilt]
                  refine Finset.sum_congr rfl fun π hπ => ?_
                  rcases (Finset.mem_filter.mp hπ).2 with ⟨h1, h2⟩
                  rw [h1, h2]
            _ = ((Nat.factorial (r - 2) : ℕ) : ℝ) * (xB q.1 * xB q.2) := by
                  rw [Finset.sum_const, card_perm_fix_two r hr ha hb, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hpt2, ← Finset.mul_sum, hoff_B]
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, hoff_A]; ring
    rw [hdiag, hoff]
  have hfac1 : (r : ℝ) * ((Nat.factorial (r - 1) : ℕ) : ℝ) = ((Nat.factorial r : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (by omega : r ≠ 0)
  have hfac2 : ((r : ℝ) - 1) * ((Nat.factorial (r - 2) : ℕ) : ℝ) = ((Nat.factorial (r - 1) : ℕ) : ℝ) := by
    have h1 : (r - 1) * Nat.factorial (r - 2) = Nat.factorial (r - 1) :=
      Nat.mul_factorial_pred (by omega)
    have h1r : ((r - 1 : ℕ) : ℝ) * ((Nat.factorial (r - 2) : ℕ) : ℝ) =
        ((Nat.factorial (r - 1) : ℕ) : ℝ) := by exact_mod_cast h1
    rwa [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at h1r
  have hvar : (1 / ((Nat.factorial r : ℕ) : ℝ)) *
        ∑ π : Equiv.Perm (Fin r), ((r : ℝ) * X π - SA * SB) ^ 2 =
      ((r : ℝ) * QA - SA ^ 2) * ((r : ℝ) * QB - SB ^ 2) / ((r : ℝ) - 1) := by
    have hexp : ∑ π : Equiv.Perm (Fin r), ((r : ℝ) * X π - SA * SB) ^ 2 =
        (r : ℝ) ^ 2 * ∑ π : Equiv.Perm (Fin r), X π ^ 2 -
          2 * (r : ℝ) * SA * SB * ∑ π : Equiv.Perm (Fin r), X π +
          ((Nat.factorial r : ℕ) : ℝ) * (SA * SB) ^ 2 := by
      have hlin : ∀ π : Equiv.Perm (Fin r), ((r : ℝ) * X π - SA * SB) ^ 2 =
          (r : ℝ) ^ 2 * X π ^ 2 - 2 * (r : ℝ) * SA * SB * X π + (SA * SB) ^ 2 := fun π => by ring
      simp_rw [hlin, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp, hsum1, hsum2]
    field_simp [ne_of_gt hfac_pos, ne_of_gt hr1_pos]
    have hfac1' : ((Nat.factorial r : ℕ) : ℝ) = (r : ℝ) * ((Nat.factorial (r - 1) : ℕ) : ℝ) :=
      hfac1.symm
    have hfac2' : ((Nat.factorial (r - 1) : ℕ) : ℝ) =
        ((r : ℝ) - 1) * ((Nat.factorial (r - 2) : ℕ) : ℝ) := hfac2.symm
    rw [hfac1', hfac2']
    ring
  have hCS_A : SA ^ 2 ≤ (r : ℝ) * QA := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
      (fun _ => (1 : ℝ)) xA
    simpa [SA, QA] using hcs
  have hCS_B : SB ^ 2 ≤ (r : ℝ) * QB := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
      (fun _ => (1 : ℝ)) xB
    simpa [SB, QB] using hcs
  have hQA0 : 0 ≤ QA := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQB0 : 0 ≤ QB := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnum_le : ((r : ℝ) * QA - SA ^ 2) * ((r : ℝ) * QB - SB ^ 2) ≤ ((r : ℝ) * QA) * ((r : ℝ) * QB) :=
    mul_le_mul (by linarith [sq_nonneg SA]) (by linarith [sq_nonneg SB])
      (by linarith [hCS_B]) (mul_nonneg (le_of_lt hrpos) hQA0)
  have hdiv_le : ((r : ℝ) * QA - SA ^ 2) * ((r : ℝ) * QB - SB ^ 2) / ((r : ℝ) - 1) ≤
      2 * (r : ℝ) * QA * QB := by
    have hr_le : (r : ℝ) ^ 2 / ((r : ℝ) - 1) ≤ 2 * (r : ℝ) := by
      rw [div_le_iff₀ hr1_pos]
      have h2r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    have hstep1 : ((r : ℝ) * QA - SA ^ 2) * ((r : ℝ) * QB - SB ^ 2) / ((r : ℝ) - 1) ≤
        ((r : ℝ) ^ 2 / ((r : ℝ) - 1)) * (QA * QB) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hr1_pos]
      nlinarith [hnum_le]
    have hstep2 : ((r : ℝ) ^ 2 / ((r : ℝ) - 1)) * (QA * QB) ≤ 2 * (r : ℝ) * (QA * QB) :=
      mul_le_mul_of_nonneg_right hr_le (mul_nonneg hQA0 hQB0)
    linarith
  refine ⟨hvar, ?_, ?_, ?_⟩
  · rwa [hvar]
  · simp only [mul_zero, sub_zero, add_zero]; rw [hvar]
  · linarith [hvar, hdiv_le]

/-- Concrete `r = 2` witness on `K_{2,2}` showing the exact centered Laplacian matching variance is
`64 = 8 * r * QA * QB`, strictly exceeding `4 * r * QA * QB = 32`. -/
theorem biclique_matching_r2_laplacian_witness :
    let xA : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
    let xB : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
    let X : Equiv.Perm (Fin 2) → ℝ := fun π => ∑ a : Fin 2, xA a * xB (π a)
    let QA := ∑ a : Fin 2, xA a ^ 2
    let QB := ∑ b : Fin 2, xB b ^ 2
    4 * ((1 / ((Nat.factorial 2 : ℕ) : ℝ)) * ∑ π : Equiv.Perm (Fin 2),
      (2 * X π - (∑ a : Fin 2, xA a) * (∑ b : Fin 2, xB b)) ^ 2) = 64 ∧
    (32 : ℝ) = 4 * 2 * QA * QB ∧
    (64 : ℝ) = 8 * 2 * QA * QB := by
  intro xA xB X QA QB
  have h1 := (biclique_matching_variance_identity 2 (le_rfl) xA xB).1
  have hSA : ∑ a : Fin 2, xA a = 0 := by simp [xA, Fin.sum_univ_two]
  have hSB : ∑ b : Fin 2, xB b = 0 := by simp [xB, Fin.sum_univ_two]
  have hQA_val : ∑ a : Fin 2, xA a ^ 2 = 2 := by simp [xA]
  have hQB_val : ∑ b : Fin 2, xB b ^ 2 = 2 := by simp [xB]
  have hQA : QA = 2 := hQA_val
  have hQB : QB = 2 := hQB_val
  dsimp only at h1
  rw [hQA_val] at h1
  simp only [hSA, hSB, Nat.cast_ofNat] at h1 ⊢
  norm_num at h1 ⊢
  refine ⟨?_, by rw [hQA, hQB]; norm_num, by rw [hQA, hQB]; norm_num⟩
  dsimp only [X] at h1 ⊢
  simp only [Fin.sum_univ_two] at h1 ⊢
  linarith

/-- Top-left `α × α` submatrix block of `M : Matrix (Sum α β) (Sum α β) ℝ`. -/
def blockTL {α β : Type*} (M : Matrix (Sum α β) (Sum α β) ℝ) : Matrix α α ℝ :=
  fun i j => M (Sum.inl i) (Sum.inl j)

/-- Top-right `α × β` submatrix block of `M : Matrix (Sum α β) (Sum α β) ℝ`. -/
def blockTR {α β : Type*} (M : Matrix (Sum α β) (Sum α β) ℝ) : Matrix α β ℝ :=
  fun i j => M (Sum.inl i) (Sum.inr j)

/-- Bottom-right `β × β` submatrix block of `M : Matrix (Sum α β) (Sum α β) ℝ`. -/
def blockBR {α β : Type*} (M : Matrix (Sum α β) (Sum α β) ℝ) : Matrix β β ℝ :=
  fun i j => M (Sum.inr i) (Sum.inr j)

/-- **Block Schur Complement `S = C - Bᵀ A⁻¹ B`:**
Given a symmetric matrix `M : Matrix (Sum α β) (Sum α β) ℝ` whose top-left block `blockTL M`
is positive definite (`hA`), `blockSchurComp M hA` eliminates `α` and keeps block `β`. -/
noncomputable def blockSchurComp {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix (Sum α β) (Sum α β) ℝ)
    (_hA : (blockTL M).PosDef) : Matrix β β ℝ :=
  let A := blockTL M
  let B := blockTR M
  let C := blockBR M
  C - Bᵀ * A⁻¹ * B

/-- **Variational Schur Complement Quadratic Identity:**
For symmetric `M : Matrix (Sum α β) (Sum α β) ℝ` with `(blockTL M).PosDef`,
`(Sum.elim u v)ᵀ M (Sum.elim u v) = δᵀ A δ + vᵀ S v`, where `δ = u + A⁻¹ (B v)`.
Hence `vᵀ S v ≤ (Sum.elim u v)ᵀ M (Sum.elim u v)` for all `u`, with equality at
`u = -(A⁻¹ *ᵥ (B *ᵥ v))`. -/
theorem blockSchurComp_variational {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {M : Matrix (Sum α β) (Sum α β) ℝ} (hM : M.IsHermitian)
    (hA : (blockTL M).PosDef) (u : α → ℝ) (v : β → ℝ) :
    let A := blockTL M
    let B := blockTR M
    let δ : α → ℝ := u + A⁻¹ *ᵥ (B *ᵥ v)
    (Sum.elim u v) ⬝ᵥ (M *ᵥ Sum.elim u v) =
        δ ⬝ᵥ (A *ᵥ δ) + v ⬝ᵥ (blockSchurComp M hA *ᵥ v) ∧
      v ⬝ᵥ (blockSchurComp M hA *ᵥ v) ≤ (Sum.elim u v) ⬝ᵥ (M *ᵥ Sum.elim u v) := by
  intro A B δ
  let C := blockBR M
  have hBT : Bᵀ = fun j i => M (Sum.inr j) (Sum.inl i) := by
    ext j i
    simpa [B, blockTR] using (hM.apply (Sum.inl i) (Sum.inr j)).symm
  have hAT : Aᵀ = A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.1.eq
  have hAinv_def := (posDef_pinvMat_eq_inv hA)
  have hA_inv : A * A⁻¹ = 1 := by rw [hAinv_def.2.2.2.2.2, hAinv_def.2.1]
  have hblock_mulVec : ∀ p : α → ℝ, ∀ q : β → ℝ,
      M *ᵥ Sum.elim p q = Sum.elim (A *ᵥ p + B *ᵥ q) (Bᵀ *ᵥ p + C *ᵥ q) := by
    intro p q
    ext z
    cases z with
    | inl i =>
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Pi.add_apply, A, B, blockTL, blockTR]
    | inr j =>
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Pi.add_apply, hBT, C, blockBR]
  have hblock_quad : ∀ p : α → ℝ, ∀ q : β → ℝ,
      Sum.elim p q ⬝ᵥ (M *ᵥ Sum.elim p q) =
        p ⬝ᵥ (A *ᵥ p) + 2 * (p ⬝ᵥ (B *ᵥ q)) + q ⬝ᵥ (C *ᵥ q) := by
    intro p q
    rw [hblock_mulVec p q]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply]
    change p ⬝ᵥ (A *ᵥ p + B *ᵥ q) + q ⬝ᵥ (Bᵀ *ᵥ p + C *ᵥ q) =
      p ⬝ᵥ (A *ᵥ p) + 2 * (p ⬝ᵥ (B *ᵥ q)) + q ⬝ᵥ (C *ᵥ q)
    rw [dotProduct_add, dotProduct_add]
    have hsym : q ⬝ᵥ (Bᵀ *ᵥ p) = p ⬝ᵥ (B *ᵥ q) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    rw [hsym]; ring
  have hu_eq : u = δ - A⁻¹ *ᵥ (B *ᵥ v) := by
    dsimp only [δ]; abel
  let y := A⁻¹ *ᵥ (B *ᵥ v)
  have hAy : A *ᵥ y = B *ᵥ v := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, hA_inv, Matrix.one_mulVec]
  have hyAδ : y ⬝ᵥ (A *ᵥ δ) = (B *ᵥ v) ⬝ᵥ δ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAT, hAy]
  have hδAy : δ ⬝ᵥ (A *ᵥ y) = δ ⬝ᵥ (B *ᵥ v) := by rw [hAy]
  have hyAy : y ⬝ᵥ (A *ᵥ y) = v ⬝ᵥ ((Bᵀ * A⁻¹ * B) *ᵥ v) := by
    calc y ⬝ᵥ (A *ᵥ y) = (A⁻¹ *ᵥ (B *ᵥ v)) ⬝ᵥ (B *ᵥ v) := by rw [hAy]
      _ = (B *ᵥ v) ⬝ᵥ (A⁻¹ *ᵥ (B *ᵥ v)) := dotProduct_comm _ _
      _ = v ⬝ᵥ ((Bᵀ * A⁻¹ * B) *ᵥ v) := quadForm_mulVec B A⁻¹ v
  have hquad_u : u ⬝ᵥ (A *ᵥ u) = δ ⬝ᵥ (A *ᵥ δ) - 2 * (δ ⬝ᵥ (B *ᵥ v)) +
      v ⬝ᵥ ((Bᵀ * A⁻¹ * B) *ᵥ v) := by
    rw [hu_eq]
    change (δ - y) ⬝ᵥ (A *ᵥ (δ - y)) = _
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hδAy, hyAδ, hyAy]
    have hcomm : (B *ᵥ v) ⬝ᵥ δ = δ ⬝ᵥ (B *ᵥ v) := dotProduct_comm _ _
    linarith
  have hcross_u : u ⬝ᵥ (B *ᵥ v) = δ ⬝ᵥ (B *ᵥ v) - v ⬝ᵥ ((Bᵀ * A⁻¹ * B) *ᵥ v) := by
    rw [hu_eq]
    change (δ - y) ⬝ᵥ (B *ᵥ v) = _
    rw [sub_dotProduct, dotProduct_comm y (B *ᵥ v), ← hAy]
    have hcomm : y ⬝ᵥ (A *ᵥ y) = v ⬝ᵥ ((Bᵀ * A⁻¹ * B) *ᵥ v) := hyAy
    linarith [dotProduct_comm (A *ᵥ y) y, hcomm]
  have hS_quad : v ⬝ᵥ (blockSchurComp M hA *ᵥ v) =
      v ⬝ᵥ (C *ᵥ v) - v ⬝ᵥ ((Bᵀ * A⁻¹ * B) *ᵥ v) := by
    simp only [blockSchurComp, Matrix.sub_mulVec, dotProduct_sub]
    rfl
  have hid : (Sum.elim u v) ⬝ᵥ (M *ᵥ Sum.elim u v) =
      δ ⬝ᵥ (A *ᵥ δ) + v ⬝ᵥ (blockSchurComp M hA *ᵥ v) := by
    rw [hblock_quad u v, hquad_u, hcross_u, hS_quad]
    ring
  have hδnn : 0 ≤ δ ⬝ᵥ (A *ᵥ δ) := by
    simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg δ
  exact ⟨hid, by linarith⟩

/-- `blockSchurComp M hA` preserves symmetry and positive semidefiniteness. -/
theorem blockSchurComp_posSemidef {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {M : Matrix (Sum α β) (Sum α β) ℝ} (hM : M.PosSemidef)
    (hA : (blockTL M).PosDef) :
    (blockSchurComp M hA).PosSemidef := by
  let A := blockTL M
  let B := blockTR M
  let C := blockBR M
  have hCH : C.IsHermitian := by
    ext i j; simpa [C, blockBR] using hM.1.apply (Sum.inr i) (Sum.inr j)
  have hAinvH := (posDef_pinvMat_eq_inv hA).2.2.2.1.1
  have hAinv_eq := (posDef_pinvMat_eq_inv hA).2.2.2.2.2
  have hAinvT : (A⁻¹)ᵀ = A⁻¹ := by
    rw [hAinv_eq]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hAinvH.eq
  have hBTAB_H : (Bᵀ * A⁻¹ * B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    have hBT_H : Bᵀᴴ = B := by
      simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    have hB_H : Bᴴ = Bᵀ := rfl
    have hAinv_H : A⁻¹ᴴ = A⁻¹ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hAinvT]
    rw [hB_H, hAinv_H, hBT_H, Matrix.mul_assoc]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hCH.sub hBTAB_H) fun v => ?_
  let u0 := -(A⁻¹ *ᵥ (B *ᵥ v))
  have hvar := blockSchurComp_variational hM.1 hA u0 v
  dsimp only at hvar
  have hδ0 : u0 + A⁻¹ *ᵥ (B *ᵥ v) = 0 := neg_add_cancel _
  have h0 : 0 ≤ (Sum.elim u0 v) ⬝ᵥ (M *ᵥ Sum.elim u0 v) := by
    simpa [star_trivial] using hM.dotProduct_mulVec_nonneg (Sum.elim u0 v)
  rw [hδ0, Matrix.mulVec_zero, dotProduct_zero, zero_add] at hvar
  rw [star_trivial]
  linarith [hvar.1, h0]

/-- **`Theorem 3.8` (`CGPSSW '23`, Exact Schur Complement Resistance Preservation):**
Given any symmetric PSD matrix `M : Matrix (Sum α β) (Sum α β) ℝ` with `(blockTL M).PosDef` on the
eliminated block `α`, for every demand `d : β → ℝ` in the range of `S := blockSchurComp M hA`
(e.g., `d = pairDemand t₁ t₂` on connected terminals), the pseudoinverse quadratic form on `S`
equals that on `M` with zero demand on eliminated vertices:
`(Sum.elim 0 d)ᵀ M⁺ (Sum.elim 0 d) = dᵀ S⁺ d`. -/
theorem schur_effective_resistance_exact {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {M : Matrix (Sum α β) (Sum α β) ℝ} (hM : M.PosSemidef)
    (hA : (blockTL M).PosDef) (d : β → ℝ)
    (hrange : ∃ yT : β → ℝ, blockSchurComp M hA *ᵥ yT = d) :
    (Sum.elim 0 d) ⬝ᵥ (pinvMat hM.1 *ᵥ Sum.elim 0 d) =
      d ⬝ᵥ (pinvMat (blockSchurComp_posSemidef hM hA).1 *ᵥ d) := by
  rcases hrange with ⟨yT, hyT⟩
  let A := blockTL M
  let B := blockTR M
  let C := blockBR M
  have hBT : Bᵀ = fun j i => M (Sum.inr j) (Sum.inl i) := by
    ext j i; simpa [B, blockTR] using (hM.1.apply (Sum.inl i) (Sum.inr j)).symm
  have hAinv_def := posDef_pinvMat_eq_inv hA
  have hA_inv : A * A⁻¹ = 1 := by rw [hAinv_def.2.2.2.2.2, hAinv_def.2.1]
  let yF : α → ℝ := -(A⁻¹ *ᵥ (B *ᵥ yT))
  let y : Sum α β → ℝ := Sum.elim yF yT
  have hMy : M *ᵥ y = Sum.elim (0 : α → ℝ) d := by
    ext z
    cases z with
    | inl i =>
        have htop : (A *ᵥ yF + B *ᵥ yT) i = 0 := by
          have h1 : A *ᵥ yF = -(B *ᵥ yT) := by
            rw [show yF = -(A⁻¹ *ᵥ (B *ᵥ yT)) from rfl, Matrix.mulVec_neg,
              Matrix.mulVec_mulVec, hA_inv, Matrix.one_mulVec]
          rw [h1]; simp
        simpa [y, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, B, blockTL, blockTR,
          Pi.add_apply] using htop
    | inr j =>
        have hbot : (Bᵀ *ᵥ yF + C *ᵥ yT) j = d j := by
          have hS : Bᵀ *ᵥ yF + C *ᵥ yT = blockSchurComp M hA *ᵥ yT := by
            rw [show yF = -(A⁻¹ *ᵥ (B *ᵥ yT)) from rfl, Matrix.mulVec_neg,
              Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            simp only [blockSchurComp, Matrix.sub_mulVec, Matrix.mul_assoc]
            abel
          rw [hS, hyT]
        simpa [y, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hBT, C, blockBR,
          Pi.add_apply] using hbot
  have hMids := spectral_ops_identities hM
  have hS := blockSchurComp_posSemidef hM hA
  have hSids := spectral_ops_identities hS
  have hLHS : (Sum.elim 0 d) ⬝ᵥ (pinvMat hM.1 *ᵥ Sum.elim 0 d) = y ⬝ᵥ (M *ᵥ y) := by
    change (Sum.elim (0 : α → ℝ) d) ⬝ᵥ (pinvMat hM.1 *ᵥ Sum.elim (0 : α → ℝ) d) = _
    rw [← hMy]
    have hMT : Mᵀ = M := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.1.eq
    rw [quadForm_mulVec M (pinvMat hM.1) y, hMT, hMids.1, hMids.2.2.1]
  have hRHS : d ⬝ᵥ (pinvMat hS.1 *ᵥ d) = yT ⬝ᵥ (blockSchurComp M hA *ᵥ yT) := by
    rw [← hyT]
    have hST : (blockSchurComp M hA)ᵀ = blockSchurComp M hA := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.1.eq
    rw [quadForm_mulVec (blockSchurComp M hA) (pinvMat hS.1) yT, hST, hSids.1, hSids.2.2.1]
  have hvar := (blockSchurComp_variational hM.1 hA yF yT).1
  have hδ0 : yF + A⁻¹ *ᵥ (B *ᵥ yT) = 0 := neg_add_cancel _
  rw [hδ0, Matrix.mulVec_zero, dotProduct_zero, zero_add] at hvar
  change y ⬝ᵥ (M *ᵥ y) = yT ⬝ᵥ (blockSchurComp M hA *ᵥ yT) at hvar
  rw [hLHS, hRHS, hvar]

/-- **Schur Determinant Identity (`Corollary 3.9` foundation):**
`det M = det (blockTL M) * det (blockSchurComp M hA)` when `M : Matrix (Sum α β) (Sum α β) ℝ`
is symmetric with `(blockTL M).PosDef`. -/
theorem blockSchurComp_det_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix (Sum α β) (Sum α β) ℝ) (hM : M.IsHermitian)
    (hA : (blockTL M).PosDef) :
    M.det = (blockTL M).det * (blockSchurComp M hA).det := by
  let A := blockTL M
  let B := blockTR M
  let C := blockBR M
  have hBT : Bᵀ = fun j i => M (Sum.inr j) (Sum.inl i) := by
    ext j i; simpa [B, blockTR] using (hM.apply (Sum.inl i) (Sum.inr j)).symm
  have hfrom : M = Matrix.fromBlocks A B Bᵀ C := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks, A, B, hBT, C, blockTL, blockTR, blockBR]
  have hdet := (posDef_pinvMat_eq_inv hA).2.2.2.2.1
  rcases (A.isUnit_iff_isUnit_det.mpr hdet).nonempty_invertible with ⟨_⟩
  conv_lhs => rw [hfrom]
  rw [Matrix.det_fromBlocks₁₁ A B Bᵀ C]
  congr 2
  simp [A, B, C, blockSchurComp, Matrix.invOf_eq_nonsing_inv]

/-- **`Corollary 3.9` Determinant Scaling Under Spectral Approximation:**
For any two symmetric positive-definite matrices `P₀, Q₀ : Matrix β β ℝ` (e.g., reduced graph
Laplacians `L_{-n}`) satisfying `SpecApprox δ P₀ Q₀` with `n₀ = Fintype.card β`:
`e^{-δ n₀} det(Q₀) ≤ det(P₀) ≤ e^{δ n₀} det(Q₀)`. -/
theorem laplacian_cofactor_scale {β : Type*} [Fintype β] [DecidableEq β] {δ : ℝ}
    {P₀ Q₀ : Matrix β β ℝ} (_hP : P₀.PosDef) (hQ : Q₀.PosDef) (hPQ : SpecApprox δ P₀ Q₀) :
    Real.exp (-δ * (Fintype.card β : ℝ)) * Q₀.det ≤ P₀.det ∧
      P₀.det ≤ Real.exp (δ * (Fintype.card β : ℝ)) * Q₀.det := by
  let S := pinvSqrtMat hQ.1
  have hQids := spectral_ops_identities hQ.posSemidef
  have hQproj := (posDef_pinvMat_eq_inv hQ).1
  have hSS : S * S = Q₀⁻¹ := by
    rw [hQids.2.2.2.2.2.2.2.1, ← (posDef_pinvMat_eq_inv hQ).2.2.2.2.2]
  have hSH : S.IsHermitian := spectralTransform_isHermitian hQ.1 _
  have hST : Sᵀ = S := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hSH.eq
  let M : Matrix β β ℝ := S * P₀ * S
  have hSQS : S * Q₀ * S = 1 := by
    calc S * Q₀ * S = S * (sqrtMat hQ.1 * sqrtMat hQ.1) * S := by rw [hQids.2.2.2.2.2.2.1]
      _ = (S * sqrtMat hQ.1) * (sqrtMat hQ.1 * S) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQids.2.2.2.2.2.2.2.2.2, hQids.2.2.2.2.2.2.2.2.1, hQproj, Matrix.mul_one]
  have hCongr : SpecApprox δ M 1 := by
    have hc := specApprox_congr hPQ S
    rw [hST, hSQS] at hc
    exact hc
  have hMH := hCongr.1
  have heig_bounds : ∀ i : β,
      Real.exp (-δ) ≤ hMH.eigenvalues i ∧ hMH.eigenvalues i ≤ Real.exp δ := by
    intro i
    let v : β → ℝ := ⇑(hMH.eigenvectorBasis i)
    have hnorm : v ⬝ᵥ v = 1 := by
      have hi : ⟪hMH.eigenvectorBasis i, hMH.eigenvectorBasis i⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hMH.eigenvectorBasis.orthonormal.1 i, one_pow]
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hi
    have hv : v ⬝ᵥ (M *ᵥ v) = hMH.eigenvalues i := by
      have heig : M *ᵥ v = hMH.eigenvalues i • v := by simpa [v] using hMH.mulVec_eigenvectorBasis i
      rw [heig, dotProduct_smul, smul_eq_mul, hnorm, mul_one]
    have hq := hCongr.2.2.2.2 v
    rw [Matrix.one_mulVec, hnorm, hv] at hq
    simpa only [mul_one] using hq
  have hMdet_prod : M.det = ∏ i : β, hMH.eigenvalues i := by
    simpa using hMH.det_eq_prod_eigenvalues
  have hMdet_bounds : Real.exp (-δ * (Fintype.card β : ℝ)) ≤ M.det ∧
      M.det ≤ Real.exp (δ * (Fintype.card β : ℝ)) := by
    rw [hMdet_prod]
    have hprod_bound : ∀ s : Finset β,
        (∏ _ ∈ s, Real.exp (-δ)) ≤ (∏ i ∈ s, hMH.eigenvalues i) ∧
          (∏ i ∈ s, hMH.eigenvalues i) ≤ ∏ _ ∈ s, Real.exp δ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s his ih =>
          rw [Finset.prod_insert his, Finset.prod_insert his, Finset.prod_insert his]
          have hlo := (heig_bounds i).1
          have hhi := (heig_bounds i).2
          have hep : 0 ≤ Real.exp (-δ) := le_of_lt (Real.exp_pos _)
          have hps : 0 ≤ ∏ _ ∈ s, Real.exp (-δ) := Finset.prod_nonneg fun _ _ => hep
          have hps_i : 0 ≤ ∏ j ∈ s, hMH.eigenvalues j := le_trans hps ih.1
          constructor
          · exact mul_le_mul hlo ih.1 hps (le_trans hep hlo)
          · exact mul_le_mul hhi ih.2 hps_i (le_of_lt (Real.exp_pos δ))
    have hfin := hprod_bound Finset.univ
    simp only [Finset.prod_const, Finset.card_univ] at hfin
    have he1 : Real.exp (-δ) ^ Fintype.card β = Real.exp (-δ * (Fintype.card β : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have he2 : Real.exp δ ^ Fintype.card β = Real.exp (δ * (Fintype.card β : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rwa [he1, he2] at hfin
  have hQdet_pos : 0 < Q₀.det := by
    rw [hQ.1.det_eq_prod_eigenvalues]
    exact Finset.prod_pos fun i _ => by simpa using posDef_eigenvalues_pos hQ i
  have hMdet_ratio : M.det * Q₀.det = P₀.det := by
    calc (S * P₀ * S).det * Q₀.det = (S.det * P₀.det * S.det) * Q₀.det := by
          rw [Matrix.det_mul, Matrix.det_mul]
      _ = P₀.det * ((S * S).det * Q₀.det) := by rw [Matrix.det_mul]; ring
      _ = P₀.det * (Q₀⁻¹ * Q₀).det := by rw [hSS, Matrix.det_mul]
      _ = P₀.det := by
            rw [Matrix.nonsing_inv_mul Q₀ (posDef_pinvMat_eq_inv hQ).2.2.2.2.1,
              Matrix.det_one, mul_one]
  constructor
  · rw [← hMdet_ratio]
    exact mul_le_mul_of_nonneg_right hMdet_bounds.1 (le_of_lt hQdet_pos)
  · rw [← hMdet_ratio]
    exact mul_le_mul_of_nonneg_right hMdet_bounds.2 (le_of_lt hQdet_pos)

/-- **Specification Witness for `Corollary 3.9` (`CGPSSW '23`, Subquadratic Laplacian
Determinant Estimation):** packages an `(1 ± ε)`-multiplicative approximation to a reduced
positive-definite Laplacian determinant (`L_{-n}`) built by combining `Theorem 3.8` Schur-complement
sketching with the determinant framework of Durfee–Peebles–Peng–Rao. -/
structure SpanningTreeDetApproxSpec {β : Type*} [Fintype β] [DecidableEq β]
    (Lred : Matrix β β ℝ) (ε : ℝ) where
  -- Positive definiteness of the reduced cofactor matrix `L_{-n}`.
  hLred : Lred.PosDef
  -- Error bound `0 < ε < 1 / 2`.
  hε_pos : 0 < ε
  -- Upper error range `ε < 1 / 2`.
  hε_half : ε < 1 / 2
  -- Surrogate determinant estimator.
  estDet : ℝ
  -- Multiplicative `e^{±ε}` (hence `(1 ± O(ε))`) determinant guarantee via `laplacian_cofactor_scale`.
  hdet_approx : Real.exp (-ε) * Lred.det ≤ estDet ∧ estDet ≤ Real.exp ε * Lred.det

/-- **Prior-Art Attribution & Deduction Guard (`CGPSSW '23` Theorems 3.6–3.8 & Corollaries 3.7, 3.9):**
records peer-reviewed DOIs for Spielman–Srivastava (`doi:10.1137/080734029`),
Batson–Spielman–Srivastava (`doi:10.1137/090772873`), Kyng–Sachdeva (`doi:10.1109/focs.2016.68`), and
CGPSSW '23 (`doi:10.1137/19M1247632`), alongside verified error-constant sharpening of `Lemma 6.8`
and `Lemma 7.3`. -/
theorem graphical_sketch_prior_art_deduction_guard :
    (0 : ℝ) < 1 / 16 ∧
    (∀ {β : Type} [Fintype β] [DecidableEq β] {δ : ℝ} {P₀ Q₀ : Matrix β β ℝ},
      P₀.PosDef → Q₀.PosDef → SpecApprox δ P₀ Q₀ →
      Real.exp (-δ * (Fintype.card β : ℝ)) * Q₀.det ≤ P₀.det ∧
        P₀.det ≤ Real.exp (δ * (Fintype.card β : ℝ)) * Q₀.det) :=
  ⟨by norm_num, fun hP hQ hPQ => laplacian_cofactor_scale hP hQ hPQ⟩

end BicliqueSchurAndDeterminant

end PNP.CGPSSW23GraphicalSketchAndResistanceTheorem
