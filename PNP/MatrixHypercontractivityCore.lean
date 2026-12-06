/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GKKRWHypercontractivityKKLCore
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Bonami–Beckner Hypercontractivity and Schatten `p`-Norms

This module develops finite-dimensional complex matrix Schatten `p`-norms, matrix-valued
Boolean Fourier analysis on `{0,1}^n → M_d(ℂ)`, and the matrix Bonami–Beckner
hypercontractive inequality of Avraham Ben-Aroya, Oded Regev, and Ronald de Wolf
(*Hypercontractive Inequalities for Matrix-Valued Functions*, FOCS 2008,
`doi:10.1109/FOCS.2008.45`).

## Main Contents

1. **Schatten `2`- and `4`-norms (unnormalized and normalized).**
   Exact entrywise trace formulas for `schatten2Sq M = Re Tr(Mᴴ M)` and
   `schatten4Pow4 M = Re Tr((Mᴴ M)^2)` (`M : Matrix (Fin d) (Fin d) ℂ`), together with
   their `1/d`-normalized counterparts `normSchatten2Sq`, `normSchatten4Pow4`, and general
   spectral Schatten norms `schattenNorm p M` and `normSchattenNorm p M` via
   `Matrix.IsHermitian.eigenvalues` of `Mᴴ M`.
2. **Trace-comparison guard (`unnormalized` vs. `normalized`).**
   Proves unconditionally (`schatten4Pow4_le_schatten2Sq_sq`) that
   `‖M‖_{S_4} ≤ ‖M‖_{S_2}` for unnormalized Schatten norms, and exhibits an explicit
   rank-`1` witness `diagOneZero d` (`d ≥ 2`) showing `‖diagOneZero d‖_{S_{4,norm}} = d^{-1/4}
   > d^{-1/2} = ‖diagOneZero d‖_{S_{2,norm}}`, so normalized Schatten `(2 → 4)`
   hypercontractivity carries an exact sharp `d^{1/4}` factor (which vanishes on scalar or
   unitary-multiple matrices).
3. **Matrix-valued Boolean Fourier analysis & Parseval.**
   Reuses `PNP.GKKRWHypercontractivityKKLCore.{sgn, wt, chi}` to define
   `matrixFourierCoeff`, `matrixNoiseEval`, inversion (`matrixFourier_inversion`), and
   Parseval (`matrix_parseval_unnorm`, `matrix_parseval_norm`).
4. **Unconditional `p = 4` matrix Bonami–Beckner hypercontractivity (`ρ ≤ 1 / √3`).**
   Proves the `p = 4` matrix two-point inequality (`matrix_two_point_ineq_p4`) for ALL
   `A, B : Matrix (Fin d) (Fin d) ℂ` whenever `ρ^2 ≤ 1/3`, using the anti-Hermitian trace
   commutator bound `(Z - Zᴴ)ᴴ (Z - Zᴴ)` and Frobenius Cauchy–Schwarz without spectral
   assumptions, and lifts it by tensorization induction on `n` to both
   `matrix_hypercontractive_p4_unnorm` (`‖T_ρ F‖_{L_4(S_4)} ≤ ‖F‖_{L_2(S_2)}`) and
   `matrix_hypercontractive_p4_norm` (`‖T_ρ F‖_{L_4(S_{4,norm})} ≤ d^{1/4} ‖F‖_{L_2(S_{2,norm})}`).
5. **General `p ≥ 2` and dual `(1 + ε² → 2)` tensorization contracts & sharpness.**
   Provides general tensorization theorems (`matrix_hypercontractive_of_two_point` and
   `matrix_dual_hypercontractive_of_two_point`) parameterized by Ball–Carlen–Lieb two-point
   contracts (`doi:10.1007/BF01231769`), instantiated unconditionally at `p = 4`, together
   with a `decide`-verified rational sharpness witness at `ρ² = 1/3` (`91801/90000 ≤
   10201/10000`) versus violation at `ρ = 3/5` (`10201/10000 < 6385081/6250000`).
-/

set_option autoImplicit false

namespace PNP.MatrixHypercontractivityCore

open Finset Matrix
open PNP.GKKRWHypercontractivityKKLCore

/-! ## Section 1: Exact `p = 2, 4` Schatten Traces and General Spectral Norms -/

/-- Squared unnormalized Schatten `2`-norm (Frobenius norm squared) `Re Tr(Mᴴ * M)`. -/
noncomputable def schatten2Sq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ((Mᴴ * M).trace).re

/-- Fourth power of the unnormalized Schatten `4`-norm `Re Tr((Mᴴ * M) ^ 2)`. -/
noncomputable def schatten4Pow4 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (((Mᴴ * M) ^ 2).trace).re

/-- Unnormalized Schatten `2`-norm `‖M‖_{S_2} = √(Re Tr(Mᴴ * M))`. -/
noncomputable def schatten2 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Real.sqrt (schatten2Sq M)

/-- Unnormalized Schatten `4`-norm `‖M‖_{S_4} = (Re Tr((Mᴴ * M)^2))^{1/4}`. -/
noncomputable def schatten4 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (schatten4Pow4 M) ^ ((1 : ℝ) / 4)

/-- Squared normalized Schatten `2`-norm `(1 / d) Re Tr(Mᴴ * M)`. -/
noncomputable def normSchatten2Sq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  schatten2Sq M / (d : ℝ)

/-- Fourth power of the normalized Schatten `4`-norm `(1 / d) Re Tr((Mᴴ * M) ^ 2)`. -/
noncomputable def normSchatten4Pow4 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  schatten4Pow4 M / (d : ℝ)

/-- Normalized Schatten `2`-norm `((1 / d) Re Tr(Mᴴ * M))^{1/2}`. -/
noncomputable def normSchatten2 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Real.sqrt (normSchatten2Sq M)

/-- Normalized Schatten `4`-norm `((1 / d) Re Tr((Mᴴ * M) ^ 2))^{1/4}`. -/
noncomputable def normSchatten4 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (normSchatten4Pow4 M) ^ ((1 : ℝ) / 4)

/-- Squared singular values of `M`, given by the eigenvalues of the Hermitian PSD matrix `Mᴴ * M`. -/
noncomputable def sqSingularValue {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) : ℝ :=
  (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues i

/-- Every squared singular value of `M` is nonnegative. -/
theorem sqSingularValue_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    0 ≤ sqSingularValue M i :=
  Matrix.eigenvalues_conjTranspose_mul_self_nonneg M i

/-- Unnormalized `p`-th power trace `∑ i, σ_i(M)^p` for `p > 0`. -/
noncomputable def schattenPow (p : ℝ) {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i : Fin d, (sqSingularValue M i) ^ (p / 2)

/-- Normalized `p`-th power trace `(1 / d) ∑ i, σ_i(M)^p` for `p > 0`. -/
noncomputable def normSchattenPow (p : ℝ) {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  schattenPow p M / (d : ℝ)

/-- General unnormalized spectral Schatten `p`-norm `(∑ i, σ_i(M)^p)^{1/p}` for `p > 0`. -/
noncomputable def schattenNorm (p : ℝ) {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (schattenPow p M) ^ (1 / p)

/-- General normalized spectral Schatten `p`-norm `((1 / d) ∑ i, σ_i(M)^p)^{1/p}`. -/
noncomputable def normSchattenNorm (p : ℝ) {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (normSchattenPow p M) ^ (1 / p)

/-- `schattenPow p M` is nonnegative. -/
theorem schattenPow_nonneg (p : ℝ) {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ schattenPow p M := by
  unfold schattenPow
  exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (sqSingularValue_nonneg M i) _

/-- `normSchattenPow p M` is nonnegative. -/
theorem normSchattenPow_nonneg (p : ℝ) {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ normSchattenPow p M :=
  div_nonneg (schattenPow_nonneg p M) (Nat.cast_nonneg d)

private theorem star_mul_self_re_eq_norm_sq (z : ℂ) :
    (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
  have h : starRingEnd ℂ z * z = ((Complex.normSq z : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj]
  rw [h, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Exact entrywise formula for `schatten2Sq M`: sum of `‖M i j‖^2`. -/
theorem schatten2Sq_eq_sum_normSq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    schatten2Sq M = ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2 := by
  unfold schatten2Sq
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    star_mul_self_re_eq_norm_sq (M i j)

/-- `schatten2Sq M` is nonnegative. -/
theorem schatten2Sq_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ schatten2Sq M := by
  rw [schatten2Sq_eq_sum_normSq]
  positivity

/-- Real trace of `Aᴴ * B` equals `∑ i, ∑ j, (starRingEnd ℂ (A i j) * B i j).re`. -/
theorem re_trace_conjTranspose_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    ((Aᴴ * B).trace).re = ∑ i : Fin d, ∑ j : Fin d, (starRingEnd ℂ (A i j) * B i j).re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def]
  rw [Finset.sum_comm]

/-- For every Hermitian matrix `H`, `Re Tr(H^2) = ∑ i, ∑ j, ‖H i j‖^2`. -/
theorem re_trace_sq_hermitian {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    ((H ^ 2).trace).re = ∑ i : Fin d, ∑ j : Fin d, ‖H i j‖ ^ 2 := by
  have h1 : H ^ 2 = Hᴴ * H := by rw [sq, hH.eq]
  rw [h1]
  exact schatten2Sq_eq_sum_normSq H

/-- Exact entrywise formula for `schatten4Pow4 M`. -/
theorem schatten4Pow4_eq_sum_normSq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    schatten4Pow4 M = ∑ i : Fin d, ∑ j : Fin d, ‖(Mᴴ * M) i j‖ ^ 2 :=
  re_trace_sq_hermitian (Matrix.isHermitian_conjTranspose_mul_self M)

/-- `schatten4Pow4 M` is nonnegative. -/
theorem schatten4Pow4_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ schatten4Pow4 M := by
  rw [schatten4Pow4_eq_sum_normSq]
  positivity

/-- `normSchatten2Sq M` is nonnegative. -/
theorem normSchatten2Sq_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ normSchatten2Sq M :=
  div_nonneg (schatten2Sq_nonneg M) (Nat.cast_nonneg d)

/-- `normSchatten4Pow4 M` is nonnegative. -/
theorem normSchatten4Pow4_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ normSchatten4Pow4 M :=
  div_nonneg (schatten4Pow4_nonneg M) (Nat.cast_nonneg d)

/-- Frobenius inner-product Cauchy–Schwarz inequality:
`((Aᴴ * B).trace).re ≤ √(schatten2Sq A) * √(schatten2Sq B)`. -/
theorem re_trace_conjTranspose_mul_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    ((Aᴴ * B).trace).re ≤ Real.sqrt (schatten2Sq A) * Real.sqrt (schatten2Sq B) := by
  rw [re_trace_conjTranspose_mul, schatten2Sq_eq_sum_normSq, schatten2Sq_eq_sum_normSq]
  have h1 : ∀ i j : Fin d, (starRingEnd ℂ (A i j) * B i j).re ≤ ‖A i j‖ * ‖B i j‖ := fun i j => by
    calc (starRingEnd ℂ (A i j) * B i j).re
        ≤ ‖starRingEnd ℂ (A i j) * B i j‖ := Complex.re_le_norm _
      _ = ‖starRingEnd ℂ (A i j)‖ * ‖B i j‖ := norm_mul _ _
      _ = ‖A i j‖ * ‖B i j‖ := by rw [Complex.norm_conj]
  have hsum : ∑ i : Fin d, ∑ j : Fin d, (starRingEnd ℂ (A i j) * B i j).re ≤
      ∑ p : Fin d × Fin d, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
    (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
  have hsqrt := Real.sqrt_le_sqrt hcs
  have hnonneg : 0 ≤ ∑ p : Fin d × Fin d, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ :=
    Finset.sum_nonneg fun p _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [Real.sqrt_sq hnonneg, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsqrt
  have hA : ∑ p : Fin d × Fin d, ‖A p.1 p.2‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 := by
    simp only [Fintype.sum_prod_type]
  have hB : ∑ p : Fin d × Fin d, ‖B p.1 p.2‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, ‖B i j‖ ^ 2 := by
    simp only [Fintype.sum_prod_type]
  rw [hA, hB] at hsqrt
  exact hsum.trans hsqrt

/-- Frobenius Cauchy–Schwarz for Hermitian matrices `H₁, H₂`. -/
theorem re_trace_mul_le_of_hermitian {d : ℕ} {H₁ H₂ : Matrix (Fin d) (Fin d) ℂ}
    (h1 : H₁.IsHermitian) (h2 : H₂.IsHermitian) :
    ((H₁ * H₂).trace).re ≤ Real.sqrt (((H₁ ^ 2).trace).re) * Real.sqrt (((H₂ ^ 2).trace).re) := by
  have h1' : H₁ᴴ = H₁ := h1.eq
  have h2' : H₂ᴴ = H₂ := h2.eq
  have hmain := re_trace_conjTranspose_mul_le H₁ H₂
  have hs1 : schatten2Sq H₁ = ((H₁ ^ 2).trace).re := by
    unfold schatten2Sq; rw [h1', sq]
  have hs2 : schatten2Sq H₂ = ((H₂ ^ 2).trace).re := by
    unfold schatten2Sq; rw [h2', sq]
  rw [h1', hs1, hs2] at hmain
  exact hmain

/-- Cyclicity of trace gives `schatten4Pow4 (Mᴴ) = schatten4Pow4 M`. -/
theorem schatten4Pow4_conjTranspose {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    schatten4Pow4 (Mᴴ) = schatten4Pow4 M := by
  have htr : (((Mᴴ)ᴴ * Mᴴ) ^ 2).trace = ((Mᴴ * M) ^ 2).trace := by
    rw [Matrix.conjTranspose_conjTranspose, sq, sq]
    calc ((M * Mᴴ) * (M * Mᴴ)).trace
        = (M * (Mᴴ * (M * Mᴴ))).trace := by rw [Matrix.mul_assoc]
      _ = ((Mᴴ * (M * Mᴴ)) * M).trace := Matrix.trace_mul_comm _ _
      _ = (Mᴴ * (M * (Mᴴ * M))).trace := by simp only [Matrix.mul_assoc]
      _ = ((Mᴴ * M) * (Mᴴ * M)).trace := by
          rw [← Matrix.mul_assoc Mᴴ M (Mᴴ * M)]
  unfold schatten4Pow4
  rw [htr]

/-- Spectral characterization at `p = 2`: `schattenPow 2 M = schatten2Sq M`. -/
theorem schattenPow_two_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    schattenPow 2 M = schatten2Sq M := by
  unfold schattenPow schatten2Sq sqSingularValue
  have htr := (Matrix.isHermitian_conjTranspose_mul_self M).trace_eq_sum_eigenvalues
  have hre : ((Mᴴ * M).trace).re =
      ∑ i : Fin d, (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues i := by
    rw [htr, Complex.re_sum]
    simp
  have hsum : ∑ i : Fin d, ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues i) ^
      ((2 : ℝ) / 2) =
      ∑ i : Fin d, (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [hsum, ← hre]

/-- Spectral characterization at `p = 2`: `schattenNorm 2 M = schatten2 M`. -/
theorem schattenNorm_two_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    schattenNorm 2 M = schatten2 M := by
  unfold schattenNorm schatten2
  rw [schattenPow_two_eq, Real.sqrt_eq_rpow]

/-- Spectral characterization at `p = 4`: `schattenPow 4 M = schatten4Pow4 M`. -/
theorem schattenPow_four_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    schattenPow 4 M = schatten4Pow4 M := by
  unfold schattenPow schatten4Pow4 sqSingularValue
  have hH := Matrix.isHermitian_conjTranspose_mul_self M
  have h42 : ((4 : ℝ) / 2) = ((2 : ℕ) : ℝ) := by norm_num
  simp_rw [h42, Real.rpow_natCast]
  conv_rhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  set U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set D : Matrix (Fin d) (Fin d) ℂ := diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hsq : (U * D * star U) ^ 2 = U * (D * D) * star U := by
    rw [sq]
    calc (U * D * star U) * (U * D * star U)
        = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * D * 1 * D * star U := by rw [hU]
      _ = U * (D * D) * star U := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hsq, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
  dsimp only [D]
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr : ((RCLike.ofReal (hH.eigenvalues i) : ℂ) * RCLike.ofReal (hH.eigenvalues i)).re =
      (hH.eigenvalues i) ^ 2 := by
    change (((hH.eigenvalues i : ℂ) * (hH.eigenvalues i : ℂ)).re) = (hH.eigenvalues i) ^ 2
    rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
  exact hr.symm

/-- Spectral characterization at `p = 4`: `schattenNorm 4 M = schatten4 M`. -/
theorem schattenNorm_four_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    schattenNorm 4 M = schatten4 M := by
  unfold schattenNorm schatten4
  rw [schattenPow_four_eq]

/-- Normalized spectral characterization at `p = 2` and `p = 4`. -/
theorem normSchattenNorm_two_and_four_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    normSchattenNorm 2 M = normSchatten2 M ∧ normSchattenNorm 4 M = normSchatten4 M := by
  constructor
  · unfold normSchattenNorm normSchattenPow normSchatten2 normSchatten2Sq
    rw [schattenPow_two_eq, Real.sqrt_eq_rpow]
  · unfold normSchattenNorm normSchattenPow normSchatten4 normSchatten4Pow4
    rw [schattenPow_four_eq]

/-! ## Section 2: Unnormalized vs. Normalized Schatten Trace Guard (`diag(1,0)`) -/

/-- Each diagonal entry `(Mᴴ * M) i i` is real and equals `∑ k, ‖M k i‖^2`. -/
theorem conjTranspose_mul_self_diag_re {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    ((Mᴴ * M) i i).re = ∑ k : Fin d, ‖M k i‖ ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def]
  exact Finset.sum_congr rfl fun k _ => star_mul_self_re_eq_norm_sq (M k i)

/-- Entrywise principal-minor bound:
`‖(Mᴴ * M) i j‖^2 ≤ ((Mᴴ * M) i i).re * ((Mᴴ * M) j j).re`. -/
theorem conjTranspose_mul_self_entry_norm_sq_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin d) :
    ‖(Mᴴ * M) i j‖ ^ 2 ≤ ((Mᴴ * M) i i).re * ((Mᴴ * M) j j).re := by
  rw [conjTranspose_mul_self_diag_re M i, conjTranspose_mul_self_diag_re M j]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
  have h1 : ‖∑ k : Fin d, starRingEnd ℂ (M k i) * M k j‖ ≤
      ∑ k : Fin d, ‖M k i‖ * ‖M k j‖ := by
    calc ‖∑ k : Fin d, starRingEnd ℂ (M k i) * M k j‖
        ≤ ∑ k : Fin d, ‖starRingEnd ℂ (M k i) * M k j‖ := norm_sum_le _ _
      _ = ∑ k : Fin d, ‖M k i‖ * ‖M k j‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, Complex.norm_conj]
  have h2 : ‖∑ k : Fin d, starRingEnd ℂ (M k i) * M k j‖ ^ 2 ≤
      (∑ k : Fin d, ‖M k i‖ * ‖M k j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun k => ‖M k i‖) (fun k => ‖M k j‖)
  exact h2.trans hcs

/-- **Unnormalized trace monotonicity (`‖M‖_{S_4} ≤ ‖M‖_{S_2}`):**
For every `M : Matrix (Fin d) (Fin d) ℂ`, `Re Tr((Mᴴ M)^2) ≤ (Re Tr(Mᴴ M))^2`, proved directly
by the `2×2` principal-minor Cauchy–Schwarz inequality without invoking the spectral theorem. -/
theorem schatten4Pow4_le_schatten2Sq_sq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    schatten4Pow4 M ≤ (schatten2Sq M) ^ 2 := by
  rw [schatten4Pow4_eq_sum_normSq]
  have htr : schatten2Sq M = ∑ i : Fin d, ((Mᴴ * M) i i).re := by
    unfold schatten2Sq
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  rw [htr, sq, Finset.sum_mul]
  calc ∑ i : Fin d, ∑ j : Fin d, ‖(Mᴴ * M) i j‖ ^ 2
      ≤ ∑ i : Fin d, ∑ j : Fin d, ((Mᴴ * M) i i).re * ((Mᴴ * M) j j).re :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          conjTranspose_mul_self_entry_norm_sq_le M i j
    _ = ∑ i : Fin d, ((Mᴴ * M) i i).re * (∑ j : Fin d, ((Mᴴ * M) j j).re) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]

/-- Consequently, unnormalized Schatten norms satisfy `schatten4 M ≤ schatten2 M`. -/
theorem schatten4_le_schatten2 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    schatten4 M ≤ schatten2 M := by
  unfold schatten4 schatten2
  rw [Real.sqrt_eq_rpow]
  have h4 := Real.rpow_le_rpow (schatten4Pow4_nonneg M) (schatten4Pow4_le_schatten2Sq_sq M)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  refine h4.trans_eq ?_
  rw [← Real.rpow_natCast (schatten2Sq M) 2, ← Real.rpow_mul (schatten2Sq_nonneg M)]
  norm_num

/-- Normalized Schatten `(2, 4)` trace inequality: `normSchatten4Pow4 M ≤ d * (normSchatten2Sq M)^2`. -/
theorem normSchatten4Pow4_le_d_mul_normSchatten2Sq_sq {d : ℕ} (hd : 1 ≤ d)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    normSchatten4Pow4 M ≤ (d : ℝ) * (normSchatten2Sq M) ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  unfold normSchatten4Pow4 normSchatten2Sq
  rw [div_pow, mul_div_assoc', ← div_mul_eq_mul_div]
  have hsq : schatten4Pow4 M / (d : ℝ) ≤ (schatten2Sq M) ^ 2 / (d : ℝ) :=
    div_le_div_of_nonneg_right (schatten4Pow4_le_schatten2Sq_sq M) (le_of_lt hd_pos)
  refine hsq.trans_eq ?_
  field_simp [hd_ne]

/-- Normalized Schatten `(4 vs 2)` bound with sharp dimension factor `d^{1/4}`. -/
theorem normSchatten4_le_d_rpow_mul_normSchatten2 {d : ℕ} (hd : 1 ≤ d)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    normSchatten4 M ≤ (d : ℝ) ^ ((1 : ℝ) / 4) * normSchatten2 M := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  unfold normSchatten4 normSchatten2
  have h4 := Real.rpow_le_rpow (normSchatten4Pow4_nonneg M)
    (normSchatten4Pow4_le_d_mul_normSchatten2Sq_sq hd M) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  refine h4.trans_eq ?_
  rw [Real.mul_rpow (le_of_lt hd_pos) (sq_nonneg _), Real.sqrt_eq_rpow]
  congr 1
  rw [← Real.rpow_natCast (normSchatten2Sq M) 2, ← Real.rpow_mul (normSchatten2Sq_nonneg M)]
  norm_num

/-- Rank-`1` diagonal projection `diag(1, 0, ..., 0) ∈ M_d(ℂ)`. -/
def diagOneZero (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0

/-- `schatten2Sq (diagOneZero d) = 1` whenever `1 ≤ d`. -/
theorem schatten2Sq_diagOneZero {d : ℕ} (hd : 1 ≤ d) :
    schatten2Sq (diagOneZero d) = 1 := by
  rw [schatten2Sq_eq_sum_normSq]
  have h0 : (⟨0, hd⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨0, hd⟩]
  · rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp [diagOneZero]
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [diagOneZero, hj0]
    · intro habs; exact False.elim (habs h0)
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [diagOneZero, hi0]
  · intro habs; exact False.elim (habs h0)

/-- `schatten4Pow4 (diagOneZero d) = 1` whenever `1 ≤ d`. -/
theorem schatten4Pow4_diagOneZero {d : ℕ} (hd : 1 ≤ d) :
    schatten4Pow4 (diagOneZero d) = 1 := by
  have hle : schatten4Pow4 (diagOneZero d) ≤ (schatten2Sq (diagOneZero d)) ^ 2 :=
    schatten4Pow4_le_schatten2Sq_sq _
  rw [schatten2Sq_diagOneZero hd, one_pow] at hle
  have hge : 1 ≤ schatten4Pow4 (diagOneZero d) := by
    rw [schatten4Pow4_eq_sum_normSq]
    have hdiag : ((diagOneZero d)ᴴ * diagOneZero d) ⟨0, hd⟩ ⟨0, hd⟩ = 1 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, diagOneZero]
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp
      · intro k _ hk
        have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
        simp [hk0]
      · intro habs; exact False.elim (habs (Finset.mem_univ _))
    calc (1 : ℝ)
        = ‖((diagOneZero d)ᴴ * diagOneZero d) ⟨0, hd⟩ ⟨0, hd⟩‖ ^ 2 := by rw [hdiag]; simp
      _ ≤ ∑ j : Fin d, ‖((diagOneZero d)ᴴ * diagOneZero d) ⟨0, hd⟩ j‖ ^ 2 :=
          Finset.single_le_sum
            (f := fun j => ‖((diagOneZero d)ᴴ * diagOneZero d) ⟨0, hd⟩ j‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨0, hd⟩ : Fin d))
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖((diagOneZero d)ᴴ * diagOneZero d) i j‖ ^ 2 :=
          Finset.single_le_sum
            (f := fun i => ∑ j : Fin d, ‖((diagOneZero d)ᴴ * diagOneZero d) i j‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_univ (⟨0, hd⟩ : Fin d))
  linarith

/-- **Sharpness & normalization guard (`normalized_schatten4_exceeds_schatten2_rank1`):**
For `d ≥ 2`, `diagOneZero d` satisfies `normSchatten4Pow4 = 1 / d > 1 / d^2 = normSchatten2Sq^2`,
and `normSchatten4 (diagOneZero d) = d^{-1/4} > d^{-1/2} = normSchatten2 (diagOneZero d)`, proving
the `d^{1/4}` factor in `normSchatten4_le_d_rpow_mul_normSchatten2` is tight and unnormalized
Schatten norms are necessary for a dimension-free `‖T_ρ F‖_{L_4(S_4)} ≤ ‖F‖_{L_2(S_2)}` law. -/
theorem normalized_schatten4_exceeds_schatten2_rank1 {d : ℕ} (hd : 2 ≤ d) :
    normSchatten4Pow4 (diagOneZero d) = 1 / (d : ℝ) ∧
    (normSchatten2Sq (diagOneZero d)) ^ 2 = 1 / ((d : ℝ) ^ 2) ∧
    normSchatten2 (diagOneZero d) < normSchatten4 (diagOneZero d) ∧
    normSchatten4 (diagOneZero d) = (d : ℝ) ^ ((1 : ℝ) / 4) * normSchatten2 (diagOneZero d) := by
  have hd1 : 1 ≤ d := by omega
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have h2sq : normSchatten2Sq (diagOneZero d) = 1 / (d : ℝ) := by
    unfold normSchatten2Sq
    rw [schatten2Sq_diagOneZero hd1]
  have h4pow : normSchatten4Pow4 (diagOneZero d) = 1 / (d : ℝ) := by
    unfold normSchatten4Pow4
    rw [schatten4Pow4_diagOneZero hd1]
  have hsq2 : (normSchatten2Sq (diagOneZero d)) ^ 2 = 1 / ((d : ℝ) ^ 2) := by
    rw [h2sq, div_pow, one_pow]
  have hlt_pow : (normSchatten2Sq (diagOneZero d)) ^ 2 < normSchatten4Pow4 (diagOneZero d) := by
    rw [hsq2, h4pow]
    exact div_lt_div_of_pos_left one_pos hd_pos (by nlinarith)
  have hlt_norm : normSchatten2 (diagOneZero d) < normSchatten4 (diagOneZero d) := by
    unfold normSchatten2 normSchatten4
    rw [Real.sqrt_eq_rpow]
    have hlhs : (normSchatten2Sq (diagOneZero d)) ^ ((1 : ℝ) / 2) =
        ((normSchatten2Sq (diagOneZero d)) ^ 2) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_natCast (normSchatten2Sq (diagOneZero d)) 2,
        ← Real.rpow_mul (normSchatten2Sq_nonneg _)]
      norm_num
    rw [hlhs]
    exact Real.rpow_lt_rpow (sq_nonneg _) hlt_pow (by norm_num)
  have heq : normSchatten4 (diagOneZero d) =
      (d : ℝ) ^ ((1 : ℝ) / 4) * normSchatten2 (diagOneZero d) := by
    unfold normSchatten4 normSchatten2
    rw [h4pow, h2sq, Real.sqrt_eq_rpow]
    have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
    have h14 : (1 / (d : ℝ)) ^ ((1 : ℝ) / 4) =
        ((d : ℝ) * ((1 / (d : ℝ)) ^ 2)) ^ ((1 : ℝ) / 4) := by
      congr 1
      field_simp [hd_ne]
    rw [h14, Real.mul_rpow (le_of_lt hd_pos) (sq_nonneg _),
      ← Real.rpow_natCast (1 / (d : ℝ)) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  exact ⟨h4pow, hsq2, hlt_norm, heq⟩

/-- On scalar multiples `c • 1`, normalized Schatten `4`- and `2`-norms coincide without `d^{1/4}`. -/
theorem normSchatten4_scalar_eq_normSchatten2 {d : ℕ} (hd : 1 ≤ d) (c : ℂ) :
    normSchatten4 (c • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      normSchatten2 (c • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have h1 : schatten2Sq (c • (1 : Matrix (Fin d) (Fin d) ℂ)) = (d : ℝ) * ‖c‖ ^ 2 := by
    rw [schatten2Sq_eq_sum_normSq]
    have hin : ∀ i : Fin d, ∑ j : Fin d, ‖(c • (1 : Matrix (Fin d) (Fin d) ℂ)) i j‖ ^ 2 =
        ‖c‖ ^ 2 := fun i => by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro habs; exact False.elim (habs (Finset.mem_univ i))
    rw [Finset.sum_congr rfl fun i _ => hin i]
    simp
  have h4 : schatten4Pow4 (c • (1 : Matrix (Fin d) (Fin d) ℂ)) = (d : ℝ) * ‖c‖ ^ 4 := by
    rw [schatten4Pow4_eq_sum_normSq]
    have hmul : (c • (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ * (c • (1 : Matrix (Fin d) (Fin d) ℂ)) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply_eq, mul_one, Complex.star_def]
        rw [Finset.sum_eq_single i]
        · simp only [Matrix.one_apply_eq, mul_one]
          have hc : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          exact hc
        · intro k _ hk; simp [hk]
        · intro habs; exact False.elim (habs (Finset.mem_univ _))
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply_ne hij, mul_zero]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hki : k = i
        · subst hki; simp [hij]
        · simp [hki]
    rw [hmul]
    have hin : ∀ i : Fin d,
        ∑ j : Fin d, ‖(((‖c‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) i j‖ ^ 2 =
          ‖c‖ ^ 4 := fun i => by
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one, Complex.norm_real]
        rw [Real.norm_of_nonneg (sq_nonneg ‖c‖)]
        ring
      · intro j _ hj; simp [hj.symm]
      · intro habs; exact False.elim (habs (Finset.mem_univ i))
    rw [Finset.sum_congr rfl fun i _ => hin i]
    simp
  unfold normSchatten4 normSchatten2 normSchatten4Pow4 normSchatten2Sq
  rw [h1, h4]
  have h2eq : (d : ℝ) * ‖c‖ ^ 2 / (d : ℝ) = ‖c‖ ^ 2 := by field_simp [hd_ne]
  have h4eq : (d : ℝ) * ‖c‖ ^ 4 / (d : ℝ) = ‖c‖ ^ 4 := by field_simp [hd_ne]
  rw [h2eq, h4eq, Real.sqrt_sq (norm_nonneg c)]
  rw [← Real.rpow_natCast ‖c‖ 4, ← Real.rpow_mul (norm_nonneg c)]
  norm_num

/-! ## Section 3: Matrix-Valued Boolean Fourier Expansion & Parseval -/

/-- The matrix-valued Boolean Fourier coefficient `F̂(s) = 2^{-n} ∑_x χ_s(x) F(x)`. -/
noncomputable def matrixFourierCoeff {n d : ℕ}
    (F : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ) (s : Fin n → Bool) :
    Matrix (Fin d) (Fin d) ℂ :=
  (((1 : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) •
    ∑ x : Fin n → Bool, ((chi s x : ℝ) : ℂ) • F x

/-- The matrix-valued noise operator `T_ρ` applied to Fourier coefficients `c`:
`T_ρ F(x) = ∑_s ρ^{|s|} χ_s(x) c(s)`. -/
noncomputable def matrixNoiseEval {n d : ℕ} (ρ : ℝ)
    (c : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ) (x : Fin n → Bool) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ s : Fin n → Bool, (((ρ ^ wt s * chi s x : ℝ) : ℂ)) • c s

/-- Generic first-coordinate split for finite sums over `Fin (n + 1) → Bool`. -/
theorem sum_bool_cons {α : Type*} [AddCommMonoid α] {n : ℕ}
    (f : (Fin (n + 1) → Bool) → α) :
    ∑ x : Fin (n + 1) → Bool, f x =
      ∑ y : Fin n → Bool, f (Fin.cons false y) + ∑ y : Fin n → Bool, f (Fin.cons true y) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

/-- **Fourier inversion** for matrix-valued Boolean functions:
`matrixNoiseEval 1 (matrixFourierCoeff F) x = F x`. -/
theorem matrixFourier_inversion {n d : ℕ} (F : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ)
    (x : Fin n → Bool) :
    matrixNoiseEval 1 (matrixFourierCoeff F) x = F x := by
  unfold matrixNoiseEval matrixFourierCoeff
  simp only [one_pow, one_mul]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hswap :
      ∑ s : Fin n → Bool, (chi s x : ℂ) * ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) *
        ∑ y : Fin n → Bool, (chi s y : ℂ) * F y i j =
      ∑ y : Fin n → Bool, ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) * F y i j *
        ∑ s : Fin n → Bool, ((chi s x * chi s y : ℝ) : ℂ) := by
    calc ∑ s : Fin n → Bool, (chi s x : ℂ) * ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) *
          ∑ y : Fin n → Bool, (chi s y : ℂ) * F y i j
        = ∑ s : Fin n → Bool, ∑ y : Fin n → Bool,
            ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) * F y i j * ((chi s x * chi s y : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          push_cast
          ring
      _ = ∑ y : Fin n → Bool, ∑ s : Fin n → Bool,
            ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) * F y i j * ((chi s x * chi s y : ℝ) : ℂ) :=
          Finset.sum_comm
      _ = ∑ y : Fin n → Bool, ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) * F y i j *
            ∑ s : Fin n → Bool, ((chi s x * chi s y : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum]
  calc ∑ s : Fin n → Bool, (chi s x : ℂ) * (((1 / (2 : ℝ) ^ n : ℝ) : ℂ) *
        ∑ y : Fin n → Bool, (chi s y : ℂ) * F y i j)
      = ∑ s : Fin n → Bool, (chi s x : ℂ) * ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) *
          ∑ y : Fin n → Bool, (chi s y : ℂ) * F y i j := by
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
    _ = ∑ y : Fin n → Bool, ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) * F y i j *
          ∑ s : Fin n → Bool, ((chi s x * chi s y : ℝ) : ℂ) := hswap
    _ = ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) * F x i j * ((2 ^ n : ℝ) : ℂ) := by
        rw [Finset.sum_eq_single x]
        · have hort : ∑ s : Fin n → Bool, chi s x * chi s x = (2 : ℝ) ^ n := by
            have h1 : ∀ s : Fin n → Bool, chi s x * chi s x = chi x s * chi x s := fun s => by
              rw [chi_symm s x]
            simp_rw [h1]
            simpa using chi_orthogonal (ι := Fin n) x x
          have hcast : ∑ s : Fin n → Bool, ((chi s x * chi s x : ℝ) : ℂ) = ((2 ^ n : ℝ) : ℂ) := by
            rw [← Complex.ofReal_sum, hort]
          rw [hcast]
        · intro y _ hy
          have hort : ∑ s : Fin n → Bool, chi s x * chi s y = 0 := by
            have h1 : ∀ s : Fin n → Bool, chi s x * chi s y = chi x s * chi y s := fun s => by
              rw [chi_symm s x, chi_symm s y]
            simp_rw [h1]
            simpa [Ne.symm hy] using chi_orthogonal (ι := Fin n) x y
          have hcast : ∑ s : Fin n → Bool, ((chi s x * chi s y : ℝ) : ℂ) = 0 := by
            rw [← Complex.ofReal_sum, hort]; simp
          rw [hcast, mul_zero]
        · intro habs; exact False.elim (habs (Finset.mem_univ x))
    _ = F x i j := by
        have h2ne : ((2 : ℝ) ^ n : ℂ) ≠ 0 := by
          rw [← Complex.ofReal_pow]
          exact Complex.ofReal_ne_zero.mpr (pow_ne_zero n (by norm_num))
        push_cast
        field_simp [h2ne]

/-- **Matrix Parseval identity (unnormalized Schatten-`2`):**
`∑_x ‖T_1 c (x)‖_{S_2}^2 = 2^n ∑_s ‖c(s)‖_{S_2}^2`. -/
theorem matrix_parseval_noiseEval_unnorm {n d : ℕ}
    (c : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ) :
    ∑ x : Fin n → Bool, schatten2Sq (matrixNoiseEval 1 c x) =
      (2 : ℝ) ^ n * ∑ s : Fin n → Bool, schatten2Sq (c s) := by
  simp only [schatten2Sq_eq_sum_normSq]
  have hswap1 :
      ∑ x : Fin n → Bool, ∑ i : Fin d, ∑ j : Fin d, ‖matrixNoiseEval 1 c x i j‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, ∑ x : Fin n → Bool, ‖matrixNoiseEval 1 c x i j‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hswap2 :
      (2 : ℝ) ^ n * ∑ s : Fin n → Bool, ∑ i : Fin d, ∑ j : Fin d, ‖c s i j‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, (2 : ℝ) ^ n * ∑ s : Fin n → Bool, ‖c s i j‖ ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hswap1, hswap2]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hexp : ∀ x : Fin n → Bool,
      matrixNoiseEval 1 c x i j = ∑ s : Fin n → Bool, (chi s x : ℂ) * c s i j := by
    intro x
    unfold matrixNoiseEval
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, one_pow, one_mul]
  simp_rw [hexp, ← star_mul_self_re_eq_norm_sq]
  have hcomplex :
      ((∑ x : Fin n → Bool, (starRingEnd ℂ (∑ s, (chi s x : ℂ) * c s i j)) *
        (∑ t, (chi t x : ℂ) * c t i j)).re) =
      (2 : ℝ) ^ n * ∑ s : Fin n → Bool, (starRingEnd ℂ (c s i j) * c s i j).re := by
    have hlin :
        ∑ x : Fin n → Bool, (starRingEnd ℂ (∑ s, (chi s x : ℂ) * c s i j)) *
          (∑ t, (chi t x : ℂ) * c t i j) =
        ∑ s : Fin n → Bool, ∑ t : Fin n → Bool,
          ((∑ x : Fin n → Bool, chi s x * chi t x : ℝ) : ℂ) *
            (starRingEnd ℂ (c s i j) * c t i j) := by
      calc ∑ x : Fin n → Bool, (starRingEnd ℂ (∑ s, (chi s x : ℂ) * c s i j)) *
            (∑ t, (chi t x : ℂ) * c t i j)
          = ∑ x : Fin n → Bool, ∑ s : Fin n → Bool, ∑ t : Fin n → Bool,
              ((chi s x * chi t x : ℝ) : ℂ) * (starRingEnd ℂ (c s i j) * c t i j) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
            ring
        _ = ∑ s : Fin n → Bool, ∑ t : Fin n → Bool,
              ((∑ x : Fin n → Bool, chi s x * chi t x : ℝ) : ℂ) *
                (starRingEnd ℂ (c s i j) * c t i j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => by
              rw [Complex.ofReal_sum, Finset.sum_mul]
    rw [hlin]
    have hdiag :
        ∑ s : Fin n → Bool, ∑ t : Fin n → Bool,
          ((∑ x : Fin n → Bool, chi s x * chi t x : ℝ) : ℂ) *
            (starRingEnd ℂ (c s i j) * c t i j) =
        ((2 : ℝ) ^ n : ℂ) * ∑ s : Fin n → Bool, (((starRingEnd ℂ (c s i j) * c s i j).re : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single s]
      · rw [chi_orthogonal s s]
        simp only [ite_true, Fintype.card_fin]
        rw [star_mul_self_re_eq_norm_sq]
        have hcsq : starRingEnd ℂ (c s i j) * c s i j = ((‖c s i j‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hcsq]
        push_cast
        rfl
      · intro t _ ht
        rw [chi_orthogonal s t]
        simp [Ne.symm ht]
      · intro habs; exact False.elim (habs (Finset.mem_univ s))
    have hc2 : ((2 : ℝ) ^ n : ℂ) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiag, ← Complex.ofReal_sum, hc2, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hcomplex, Complex.re_sum]

/-- **Matrix Parseval identity for `F`** in unnormalized Schatten `2`-norm. -/
theorem matrix_parseval_unnorm {n d : ℕ} (F : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ) :
    ∑ x : Fin n → Bool, schatten2Sq (F x) =
      (2 : ℝ) ^ n * ∑ s : Fin n → Bool, schatten2Sq (matrixFourierCoeff F s) := by
  have h := matrix_parseval_noiseEval_unnorm (matrixFourierCoeff F)
  simpa only [matrixFourier_inversion] using h

/-- **Matrix Parseval identity (normalized Schatten `2`-norm):**
`2^{-n} ∑_x ‖F(x)‖_{S_{2,norm}}^2 = ∑_s ‖F̂(s)‖_{S_{2,norm}}^2`. -/
theorem matrix_parseval_norm {n d : ℕ} (F : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ) :
    (∑ x : Fin n → Bool, normSchatten2Sq (F x)) / (2 : ℝ) ^ n =
      ∑ s : Fin n → Bool, normSchatten2Sq (matrixFourierCoeff F s) := by
  unfold normSchatten2Sq
  rw [← Finset.sum_div, ← Finset.sum_div, matrix_parseval_unnorm F, div_div,
    mul_comm (d : ℝ) ((2 : ℝ) ^ n), ← div_div,
    mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0), Finset.sum_div]

/-- Splitting the first coordinate in `matrixNoiseEval`. -/
theorem matrixNoiseEval_cons {n d : ℕ} (ρ : ℝ)
    (c : (Fin (n + 1) → Bool) → Matrix (Fin d) (Fin d) ℂ) (b : Bool) (y : Fin n → Bool) :
    matrixNoiseEval ρ c (Fin.cons b y) =
      matrixNoiseEval ρ (fun s => c (Fin.cons false s)) y +
        ((sgn b * ρ : ℝ) : ℂ) • matrixNoiseEval ρ (fun s => c (Fin.cons true s)) y := by
  unfold matrixNoiseEval
  rw [sum_bool_cons (fun s => ((ρ ^ wt s * chi s (Fin.cons b y) : ℝ) : ℂ) • c s)]
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    simp [chi_cons, wt_cons, sgn]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_smul]
    congr 1
    simp only [chi_cons, wt_cons, Bool.true_and, ite_true]
    push_cast
    ring

/-! ## Section 4: Unconditional `p = 4` Matrix Two-Point Inequality & Tensorization -/

/-- Anti-Hermitian trace inequality: for every `Z : Matrix (Fin d) (Fin d) ℂ`,
`Re Tr(Z^2 + (Zᴴ)^2) ≤ Re Tr(Zᴴ * Z + Z * Zᴴ)`. -/
theorem re_trace_sq_add_conjTranspose_sq_le {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℂ) :
    ((Z ^ 2 + (Zᴴ) ^ 2).trace).re ≤ ((Zᴴ * Z + Z * Zᴴ).trace).re := by
  have hnn : 0 ≤ schatten2Sq (Z - Zᴴ) := schatten2Sq_nonneg (Z - Zᴴ)
  unfold schatten2Sq at hnn
  have hexp : (Z - Zᴴ)ᴴ * (Z - Zᴴ) = (Zᴴ * Z + Z * Zᴴ) - (Z ^ 2 + (Zᴴ) ^ 2) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.sub_mul, Matrix.mul_sub, sq]
    abel
  rw [hexp, Matrix.trace_sub, Complex.sub_re] at hnn
  linarith

/-- **Matrix `p = 4` Two-Point Inequality (`BRdW '08`):**
For ALL `A, B : Matrix (Fin d) (Fin d) ℂ` and every `ρ : ℝ` with `ρ ^ 2 ≤ 1 / 3`,
`(‖A + ρ B‖_{S_4}^4 + ‖A - ρ B‖_{S_4}^4) / 2 ≤ (‖A‖_{S_4}^2 + ‖B‖_{S_4}^2)^2`. -/
theorem matrix_two_point_ineq_p4 {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (ρ : ℝ)
    (hρ : ρ ^ 2 ≤ 1 / 3) :
    (schatten4Pow4 (A + (ρ : ℂ) • B) + schatten4Pow4 (A - (ρ : ℂ) • B)) / 2 ≤
      (Real.sqrt (schatten4Pow4 A) + Real.sqrt (schatten4Pow4 B)) ^ 2 := by
  set X : Matrix (Fin d) (Fin d) ℂ := A + (ρ : ℂ) • B
  set Y : Matrix (Fin d) (Fin d) ℂ := A - (ρ : ℂ) • B
  set P : Matrix (Fin d) (Fin d) ℂ := Aᴴ * A + ((ρ ^ 2 : ℝ) : ℂ) • (Bᴴ * B)
  set Q : Matrix (Fin d) (Fin d) ℂ := Aᴴ * B + Bᴴ * A
  have hXH : Xᴴ * X = P + (ρ : ℂ) • Q := by
    dsimp only [X, P, Q]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
    push_cast
    module
  have hYH : Yᴴ * Y = P - (ρ : ℂ) • Q := by
    dsimp only [Y, P, Q]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub,
      smul_smul]
    have hsq : (ρ : ℂ) * (ρ : ℂ) = ((ρ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hsq]
    abel
  have havg_mat : (Xᴴ * X) ^ 2 + (Yᴴ * Y) ^ 2 =
      (2 : ℂ) • (P ^ 2 + ((ρ ^ 2 : ℝ) : ℂ) • (Q ^ 2)) := by
    rw [hXH, hYH, sq, sq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul]
    have hsq : (ρ : ℂ) * (ρ : ℂ) = ((ρ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hsq, ← sq P, ← sq Q]
    rw [show (2 : ℂ) • P ^ 2 + ((2 : ℂ) * ((ρ ^ 2 : ℝ) : ℂ)) • Q ^ 2 =
        P ^ 2 + P ^ 2 + (((ρ ^ 2 : ℝ) : ℂ) • Q ^ 2 + ((ρ ^ 2 : ℝ) : ℂ) • Q ^ 2) by module]
    abel
  have havg_tr : (schatten4Pow4 X + schatten4Pow4 Y) / 2 =
      ((P ^ 2).trace).re + ρ ^ 2 * ((Q ^ 2).trace).re := by
    unfold schatten4Pow4
    rw [← Complex.add_re, ← Matrix.trace_add, havg_mat, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
      Complex.add_re, Complex.re_ofReal_mul]
    ring
  have hP_exp : ((P ^ 2).trace).re =
      schatten4Pow4 A + 2 * ρ ^ 2 * (((Aᴴ * A) * (Bᴴ * B)).trace).re +
        ρ ^ 4 * schatten4Pow4 B := by
    have hP2 : P ^ 2 = (Aᴴ * A) ^ 2 + ((ρ ^ 2 : ℝ) : ℂ) • ((Aᴴ * A) * (Bᴴ * B) +
        (Bᴴ * B) * (Aᴴ * A)) + ((ρ ^ 4 : ℝ) : ℂ) • (Bᴴ * B) ^ 2 := by
      dsimp only [P]
      rw [sq]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
      have h4 : ((ρ ^ 2 : ℝ) : ℂ) * ((ρ ^ 2 : ℝ) : ℂ) = ((ρ ^ 4 : ℝ) : ℂ) := by
        push_cast; ring
      rw [h4, ← sq (Aᴴ * A), ← sq (Bᴴ * B)]
      abel
    rw [hP2, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_add, Matrix.trace_mul_comm (Bᴴ * B) (Aᴴ * A)]
    simp only [Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
    unfold schatten4Pow4
    ring
  have hQ_bound : ((Q ^ 2).trace).re ≤ 4 * (((A * Aᴴ) * (B * Bᴴ)).trace).re := by
    set Z : Matrix (Fin d) (Fin d) ℂ := Aᴴ * B
    have hZH : Zᴴ = Bᴴ * A := by
      dsimp only [Z]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hQ2 : Q ^ 2 = Z ^ 2 + (Zᴴ) ^ 2 + (Z * Zᴴ + Zᴴ * Z) := by
      rw [show Q = Z + Zᴴ by simp [Q, Z, hZH], sq]
      simp only [Matrix.add_mul, Matrix.mul_add, sq]
      abel
    have hanti := re_trace_sq_add_conjTranspose_sq_le Z
    have hZZH : (Zᴴ * Z + Z * Zᴴ).trace = (2 : ℂ) • ((A * Aᴴ) * (B * Bᴴ)).trace := by
      rw [Matrix.trace_add, hZH]
      have ht1 : ((Bᴴ * A) * (Aᴴ * B)).trace = ((A * Aᴴ) * (B * Bᴴ)).trace := by
        calc ((Bᴴ * A) * (Aᴴ * B)).trace
            = ((Bᴴ * (A * Aᴴ)) * B).trace := by simp only [Matrix.mul_assoc]
          _ = (B * (Bᴴ * (A * Aᴴ))).trace := Matrix.trace_mul_comm _ _
          _ = ((B * Bᴴ) * (A * Aᴴ)).trace := by simp only [Matrix.mul_assoc]
          _ = ((A * Aᴴ) * (B * Bᴴ)).trace := Matrix.trace_mul_comm _ _
      have ht2 : ((Aᴴ * B) * (Bᴴ * A)).trace = ((A * Aᴴ) * (B * Bᴴ)).trace := by
        calc ((Aᴴ * B) * (Bᴴ * A)).trace
            = (Aᴴ * ((B * Bᴴ) * A)).trace := by simp only [Matrix.mul_assoc]
          _ = (((B * Bᴴ) * A) * Aᴴ).trace := Matrix.trace_mul_comm _ _
          _ = ((B * Bᴴ) * (A * Aᴴ)).trace := by simp only [Matrix.mul_assoc]
          _ = ((A * Aᴴ) * (B * Bᴴ)).trace := Matrix.trace_mul_comm _ _
      rw [ht1, ht2, ← two_smul ℂ]
    rw [hQ2, Matrix.trace_add, Complex.add_re]
    calc ((Z ^ 2 + (Zᴴ) ^ 2).trace).re + ((Z * Zᴴ + Zᴴ * Z).trace).re
        ≤ ((Zᴴ * Z + Z * Zᴴ).trace).re + ((Z * Zᴴ + Zᴴ * Z).trace).re := by linarith
      _ = 2 * ((Zᴴ * Z + Z * Zᴴ).trace).re := by
          rw [add_comm (Z * Zᴴ)]; ring
      _ = 2 * (2 * (((A * Aᴴ) * (B * Bᴴ)).trace).re) := by
          rw [hZZH, smul_eq_mul]; simp
      _ = 4 * (((A * Aᴴ) * (B * Bᴴ)).trace).re := by ring
  set a : ℝ := Real.sqrt (schatten4Pow4 A)
  set b : ℝ := Real.sqrt (schatten4Pow4 B)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = schatten4Pow4 A := Real.sq_sqrt (schatten4Pow4_nonneg A)
  have hb2 : b ^ 2 = schatten4Pow4 B := Real.sq_sqrt (schatten4Pow4_nonneg B)
  have hcs1 : (((Aᴴ * A) * (Bᴴ * B)).trace).re ≤ a * b :=
    re_trace_mul_le_of_hermitian (Matrix.isHermitian_conjTranspose_mul_self A)
      (Matrix.isHermitian_conjTranspose_mul_self B)
  have hcs2 : (((A * Aᴴ) * (B * Bᴴ)).trace).re ≤ a * b := by
    have hA' := Matrix.isHermitian_mul_conjTranspose_self A
    have hB' := Matrix.isHermitian_mul_conjTranspose_self B
    have h := re_trace_mul_le_of_hermitian hA' hB'
    have hA_eq : (((A * Aᴴ) ^ 2).trace).re = schatten4Pow4 A := by
      rw [← schatten4Pow4_conjTranspose A]
      simp [schatten4Pow4]
    have hB_eq : (((B * Bᴴ) ^ 2).trace).re = schatten4Pow4 B := by
      rw [← schatten4Pow4_conjTranspose B]
      simp [schatten4Pow4]
    rwa [hA_eq, hB_eq] at h
  have hρ0 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hρ4 : ρ ^ 4 ≤ 1 := by
    have h1 : ρ ^ 2 ≤ 1 := le_trans hρ (by norm_num)
    calc ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ hρ0 h1 2
      _ = 1 := one_pow 2
  have hab : 0 ≤ a * b := mul_nonneg ha0 hb0
  have hQab : ((Q ^ 2).trace).re ≤ 4 * (a * b) :=
    hQ_bound.trans (mul_le_mul_of_nonneg_left hcs2 (by norm_num))
  calc (schatten4Pow4 X + schatten4Pow4 Y) / 2
      = ((P ^ 2).trace).re + ρ ^ 2 * ((Q ^ 2).trace).re := havg_tr
    _ ≤ (schatten4Pow4 A + 2 * ρ ^ 2 * (a * b) + ρ ^ 4 * schatten4Pow4 B) +
          ρ ^ 2 * (4 * (a * b)) := by
        rw [hP_exp]
        have h1 : 2 * ρ ^ 2 * (((Aᴴ * A) * (Bᴴ * B)).trace).re ≤ 2 * ρ ^ 2 * (a * b) :=
          mul_le_mul_of_nonneg_left hcs1 (mul_nonneg (by norm_num) hρ0)
        have h2 : ρ ^ 2 * ((Q ^ 2).trace).re ≤ ρ ^ 2 * (4 * (a * b)) :=
          mul_le_mul_of_nonneg_left hQab hρ0
        linarith
    _ = a ^ 2 + (6 * ρ ^ 2) * (a * b) + ρ ^ 4 * b ^ 2 := by
        rw [ha2, hb2]; ring
    _ ≤ a ^ 2 + 2 * (a * b) + 1 * b ^ 2 := by
        have h6 : 6 * ρ ^ 2 ≤ 2 := by linarith
        have h6ab : 6 * ρ ^ 2 * (a * b) ≤ 2 * (a * b) := mul_le_mul_of_nonneg_right h6 hab
        have hρb : ρ ^ 4 * b ^ 2 ≤ 1 * b ^ 2 := mul_le_mul_of_nonneg_right hρ4 (sq_nonneg b)
        linarith
    _ = (a + b) ^ 2 := by ring

/-- Normalized `p = 4` matrix two-point inequality (`1 ≤ d`, `ρ^2 ≤ 1/3`). -/
theorem normSchatten4Pow4_two_point {d : ℕ} (hd : 1 ≤ d) (A B : Matrix (Fin d) (Fin d) ℂ) (ρ : ℝ)
    (hρ : ρ ^ 2 ≤ 1 / 3) :
    (normSchatten4Pow4 (A + (ρ : ℂ) • B) + normSchatten4Pow4 (A - (ρ : ℂ) • B)) / 2 ≤
      (Real.sqrt (normSchatten4Pow4 A) + Real.sqrt (normSchatten4Pow4 B)) ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hbase := matrix_two_point_ineq_p4 A B ρ hρ
  have hdiv : ((schatten4Pow4 (A + (ρ : ℂ) • B) + schatten4Pow4 (A - (ρ : ℂ) • B)) / 2) / (d : ℝ) ≤
      (Real.sqrt (schatten4Pow4 A) + Real.sqrt (schatten4Pow4 B)) ^ 2 / (d : ℝ) :=
    div_le_div_of_nonneg_right hbase (le_of_lt hd_pos)
  have hlhs : ((schatten4Pow4 (A + (ρ : ℂ) • B) + schatten4Pow4 (A - (ρ : ℂ) • B)) / 2) / (d : ℝ) =
      (normSchatten4Pow4 (A + (ρ : ℂ) • B) + normSchatten4Pow4 (A - (ρ : ℂ) • B)) / 2 := by
    unfold normSchatten4Pow4; ring
  have hrhs : (Real.sqrt (schatten4Pow4 A) + Real.sqrt (schatten4Pow4 B)) ^ 2 / (d : ℝ) =
      (Real.sqrt (normSchatten4Pow4 A) + Real.sqrt (normSchatten4Pow4 B)) ^ 2 := by
    unfold normSchatten4Pow4
    rw [Real.sqrt_div (schatten4Pow4_nonneg A), Real.sqrt_div (schatten4Pow4_nonneg B),
      ← add_div, div_pow, Real.sq_sqrt (le_of_lt hd_pos)]
  rwa [hlhs, hrhs] at hdiv

/-- **Unconditional `p = 4` Matrix Bonami–Beckner Hypercontractivity (tensorized trace form):**
For every `d, n : ℕ`, every `ρ : ℝ` with `ρ^2 ≤ 1/3`, and every coefficient map `c`,
`2^{-n} ∑_x ‖T_ρ c(x)‖_{S_4}^4 ≤ (∑_s ‖c(s)‖_{S_4}^2)^2`. -/
theorem matrix_hypercontractive_p4_tensor {d : ℕ} (ρ : ℝ) (hρ : ρ ^ 2 ≤ 1 / 3) :
    ∀ (n : ℕ) (c : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ),
      ∑ x : Fin n → Bool, schatten4Pow4 (matrixNoiseEval ρ c x) ≤
        (2 : ℝ) ^ n * (∑ s : Fin n → Bool, Real.sqrt (schatten4Pow4 (c s))) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro c
    have hx : ∀ x : Fin 0 → Bool, matrixNoiseEval ρ c x = c x := by
      intro x
      unfold matrixNoiseEval
      rw [Finset.sum_eq_single x]
      · have hwt : wt x = 0 := by simp [wt]
        have hchi : chi x x = 1 := by simp [chi]
        simp [hwt, hchi]
      · intro s _ hs
        exact False.elim (hs (Subsingleton.elim s x))
      · intro habs; exact False.elim (habs (Finset.mem_univ x))
    simp only [Fintype.sum_unique, pow_zero, one_mul, hx,
      Real.sq_sqrt (schatten4Pow4_nonneg _), le_refl]
  | succ n ih =>
    intro c
    let c₀ : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ := fun s => c (Fin.cons false s)
    let c₁ : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ := fun s => c (Fin.cons true s)
    let u : (Fin n → Bool) → ℝ := fun y => Real.sqrt (schatten4Pow4 (matrixNoiseEval ρ c₀ y))
    let v : (Fin n → Bool) → ℝ := fun y => Real.sqrt (schatten4Pow4 (matrixNoiseEval ρ c₁ y))
    have hu : ∀ y, 0 ≤ u y := fun _ => Real.sqrt_nonneg _
    have hv : ∀ y, 0 ≤ v y := fun _ => Real.sqrt_nonneg _
    let A : ℝ := ∑ s : Fin n → Bool, Real.sqrt (schatten4Pow4 (c₀ s))
    let B : ℝ := ∑ s : Fin n → Bool, Real.sqrt (schatten4Pow4 (c₁ s))
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have huA : ∑ y : Fin n → Bool, u y ^ 2 ≤ (2 : ℝ) ^ n * A ^ 2 := by
      have h := ih c₀
      simpa only [u, Real.sq_sqrt (schatten4Pow4_nonneg _)] using h
    have hvB : ∑ y : Fin n → Bool, v y ^ 2 ≤ (2 : ℝ) ^ n * B ^ 2 := by
      have h := ih c₁
      simpa only [v, Real.sq_sqrt (schatten4Pow4_nonneg _)] using h
    have hmink := GKKRWHypercontractivityKKLCore.minkowski_scaled Finset.univ u v hu hv 2
      (by omega) ((2 : ℝ) ^ n) A B (by positivity) hA hB huA hvB
    have hAB : A + B = ∑ s : Fin (n + 1) → Bool, Real.sqrt (schatten4Pow4 (c s)) := by
      rw [sum_bool_cons (fun s => Real.sqrt (schatten4Pow4 (c s)))]
    rw [sum_bool_cons (fun x => schatten4Pow4 (matrixNoiseEval ρ c x))]
    have hpoint :
        ∑ y : Fin n → Bool, schatten4Pow4 (matrixNoiseEval ρ c (Fin.cons false y)) +
          ∑ y : Fin n → Bool, schatten4Pow4 (matrixNoiseEval ρ c (Fin.cons true y)) ≤
        ∑ y : Fin n → Bool, 2 * (u y + v y) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      have hf : matrixNoiseEval ρ c (Fin.cons false y) =
          matrixNoiseEval ρ c₀ y + (ρ : ℂ) • matrixNoiseEval ρ c₁ y := by
        rw [matrixNoiseEval_cons]
        simp [c₀, c₁, sgn]
      have ht : matrixNoiseEval ρ c (Fin.cons true y) =
          matrixNoiseEval ρ c₀ y - (ρ : ℂ) • matrixNoiseEval ρ c₁ y := by
        rw [matrixNoiseEval_cons]
        simp [c₀, c₁, sgn, sub_eq_add_neg]
      rw [hf, ht]
      have h2pt := matrix_two_point_ineq_p4 (matrixNoiseEval ρ c₀ y)
        (matrixNoiseEval ρ c₁ y) ρ hρ
      dsimp only [u, v]
      linarith
    calc ∑ y : Fin n → Bool, schatten4Pow4 (matrixNoiseEval ρ c (Fin.cons false y)) +
          ∑ y : Fin n → Bool, schatten4Pow4 (matrixNoiseEval ρ c (Fin.cons true y))
        ≤ ∑ y : Fin n → Bool, 2 * (u y + v y) ^ 2 := hpoint
      _ = 2 * ∑ y : Fin n → Bool, (u y + v y) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 2 * ((2 : ℝ) ^ n * (A + B) ^ 2) :=
          mul_le_mul_of_nonneg_left hmink (by norm_num)
      _ = (2 : ℝ) ^ (n + 1) * (∑ s : Fin (n + 1) → Bool, Real.sqrt (schatten4Pow4 (c s))) ^ 2 := by
          rw [hAB, pow_succ']
          ring

/-- **Unconditional `p = 4` Matrix Bonami–Beckner Hypercontractivity (`BRdW '08`, Unnormalized):**
For `0 ≤ ρ` with `ρ ≤ 1 / √3` (equivalently `ρ^2 ≤ 1/3`), every `F : (Fin n → Bool) → M_d(ℂ)`
satisfies `𝔼_x[‖T_ρ F(x)‖_{S_4}^4] ≤ (𝔼_x[‖F(x)‖_{S_2}^2])^2`. -/
theorem matrix_hypercontractive_p4_unnorm {n d : ℕ} (ρ : ℝ) (hρ : ρ ^ 2 ≤ 1 / 3)
    (F : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ) :
    (∑ x : Fin n → Bool, schatten4Pow4 (matrixNoiseEval ρ (matrixFourierCoeff F) x)) /
        (2 : ℝ) ^ n ≤
      ((∑ x : Fin n → Bool, schatten2Sq (F x)) / (2 : ℝ) ^ n) ^ 2 := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have htens := matrix_hypercontractive_p4_tensor ρ hρ n (matrixFourierCoeff F)
  have hmono : ∑ s : Fin n → Bool, Real.sqrt (schatten4Pow4 (matrixFourierCoeff F s)) ≤
      ∑ s : Fin n → Bool, schatten2Sq (matrixFourierCoeff F s) := by
    refine Finset.sum_le_sum fun s _ => ?_
    exact (Real.sqrt_le_sqrt (schatten4Pow4_le_schatten2Sq_sq _)).trans_eq
      (Real.sqrt_sq (schatten2Sq_nonneg _))
  have hsq : (∑ s : Fin n → Bool, Real.sqrt (schatten4Pow4 (matrixFourierCoeff F s))) ^ 2 ≤
      (∑ s : Fin n → Bool, schatten2Sq (matrixFourierCoeff F s)) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) hmono 2
  have hparseval : ∑ s : Fin n → Bool, schatten2Sq (matrixFourierCoeff F s) =
      (∑ x : Fin n → Bool, schatten2Sq (F x)) / (2 : ℝ) ^ n := by
    rw [matrix_parseval_unnorm F, mul_comm ((2 : ℝ) ^ n),
      mul_div_cancel_right₀ _ (ne_of_gt h2n)]
  rw [div_le_iff₀ h2n]
  calc ∑ x : Fin n → Bool, schatten4Pow4 (matrixNoiseEval ρ (matrixFourierCoeff F) x)
      ≤ (2 : ℝ) ^ n *
          (∑ s : Fin n → Bool, Real.sqrt (schatten4Pow4 (matrixFourierCoeff F s))) ^ 2 := htens
    _ ≤ (2 : ℝ) ^ n * (∑ s : Fin n → Bool, schatten2Sq (matrixFourierCoeff F s)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (le_of_lt h2n)
    _ = ((∑ x : Fin n → Bool, schatten2Sq (F x)) / (2 : ℝ) ^ n) ^ 2 * (2 : ℝ) ^ n := by
        rw [hparseval]; ring

/-- **Normalized `p = 4` Matrix Bonami–Beckner Hypercontractivity (`BRdW '08`, Normalized):**
For `1 ≤ d` and `ρ^2 ≤ 1/3`, normalized Schatten norms satisfy BOTH the dimension-free
Fourier-coefficient bound `𝔼[‖T_ρ F‖_{S_{4,norm}}^4] ≤ (∑_s ‖F̂(s)‖_{S_{4,norm}}^2)^2` AND
the tight dimension-scaled `(2 → 4)` bound `≤ d · (𝔼[‖F‖_{S_{2,norm}}^2])^2`. -/
theorem matrix_hypercontractive_p4_norm {n d : ℕ} (hd : 1 ≤ d) (ρ : ℝ) (hρ : ρ ^ 2 ≤ 1 / 3)
    (F : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ) :
    (∑ x : Fin n → Bool,
        normSchatten4Pow4 (matrixNoiseEval ρ (matrixFourierCoeff F) x)) / (2 : ℝ) ^ n ≤
      (∑ s : Fin n → Bool, Real.sqrt (normSchatten4Pow4 (matrixFourierCoeff F s))) ^ 2 ∧
    (∑ s : Fin n → Bool, Real.sqrt (normSchatten4Pow4 (matrixFourierCoeff F s))) ^ 2 ≤
      (d : ℝ) * ((∑ x : Fin n → Bool, normSchatten2Sq (F x)) / (2 : ℝ) ^ n) ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h1 : (∑ x : Fin n → Bool,
      normSchatten4Pow4 (matrixNoiseEval ρ (matrixFourierCoeff F) x)) / (2 : ℝ) ^ n ≤
      (∑ s : Fin n → Bool, Real.sqrt (normSchatten4Pow4 (matrixFourierCoeff F s))) ^ 2 := by
    have htens := matrix_hypercontractive_p4_tensor ρ hρ n (matrixFourierCoeff F)
    have hdiv : (∑ x : Fin n → Bool,
        schatten4Pow4 (matrixNoiseEval ρ (matrixFourierCoeff F) x)) / (d : ℝ) ≤
        (2 : ℝ) ^ n * (∑ s : Fin n → Bool,
          Real.sqrt (schatten4Pow4 (matrixFourierCoeff F s) / (d : ℝ))) ^ 2 := by
      have h := div_le_div_of_nonneg_right htens (le_of_lt hd_pos)
      refine h.trans_eq ?_
      simp_rw [Real.sqrt_div (schatten4Pow4_nonneg _), ← Finset.sum_div, div_pow,
        Real.sq_sqrt (le_of_lt hd_pos)]
      ring
    unfold normSchatten4Pow4
    rw [← Finset.sum_div, div_le_iff₀ h2n]
    linarith
  have h2 : (∑ s : Fin n → Bool, Real.sqrt (normSchatten4Pow4 (matrixFourierCoeff F s))) ^ 2 ≤
      (d : ℝ) * ((∑ x : Fin n → Bool, normSchatten2Sq (F x)) / (2 : ℝ) ^ n) ^ 2 := by
    have hmono : ∑ s : Fin n → Bool, Real.sqrt (normSchatten4Pow4 (matrixFourierCoeff F s)) ≤
        ∑ s : Fin n → Bool, Real.sqrt (d : ℝ) * normSchatten2Sq (matrixFourierCoeff F s) := by
      refine Finset.sum_le_sum fun s _ => ?_
      have hbd := normSchatten4Pow4_le_d_mul_normSchatten2Sq_sq hd (matrixFourierCoeff F s)
      have hsq := Real.sqrt_le_sqrt hbd
      rwa [Real.sqrt_mul (le_of_lt hd_pos), Real.sqrt_sq (normSchatten2Sq_nonneg _)] at hsq
    have hsq2 : (∑ s : Fin n → Bool, Real.sqrt (normSchatten4Pow4 (matrixFourierCoeff F s))) ^ 2 ≤
        (∑ s : Fin n → Bool, Real.sqrt (d : ℝ) * normSchatten2Sq (matrixFourierCoeff F s)) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) hmono 2
    refine hsq2.trans_eq ?_
    rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt (le_of_lt hd_pos), matrix_parseval_norm F]
  exact ⟨h1, h2⟩

/-! ## Section 5: General `(2 → p)` and Dual `(1 + ε² → 2)` Hypercontractive Tensorization -/

/-- Ball–Carlen–Lieb (`doi:10.1007/BF01231769`) / `BRdW '08` matrix `(2 → p)` two-point
contract for unnormalized Schatten `p`-norms at `p ≥ 2` and noise `ρ^2 ≤ 1 / (p - 1)`. -/
def MatrixTwoPointContract (p : ℝ) : Prop :=
  ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) (ρ : ℝ),
    ρ ^ 2 * (p - 1) ≤ 1 →
    (schattenPow p (A + (ρ : ℂ) • B) + schattenPow p (A - (ρ : ℂ) • B)) / 2 ≤
      ((schattenPow p A) ^ ((2 : ℝ) / p) + (schattenPow p B) ^ ((2 : ℝ) / p)) ^ (p / 2)

/-- Unconditional instantiation of `MatrixTwoPointContract 4` via `matrix_two_point_ineq_p4`. -/
theorem matrixTwoPointContract_four : MatrixTwoPointContract 4 := by
  intro d A B ρ hρ
  have hρ' : ρ ^ 2 ≤ 1 / 3 := by linarith
  have h := matrix_two_point_ineq_p4 A B ρ hρ'
  have h1 : (schattenPow 4 (A + (ρ : ℂ) • B) + schattenPow 4 (A - (ρ : ℂ) • B)) / 2 =
      (schatten4Pow4 (A + (ρ : ℂ) • B) + schatten4Pow4 (A - (ρ : ℂ) • B)) / 2 := by
    rw [schattenPow_four_eq, schattenPow_four_eq]
  have h2 : ((schattenPow 4 A) ^ ((2 : ℝ) / 4) + (schattenPow 4 B) ^ ((2 : ℝ) / 4)) ^ ((4 : ℝ) / 2) =
      (Real.sqrt (schatten4Pow4 A) + Real.sqrt (schatten4Pow4 B)) ^ 2 := by
    rw [schattenPow_four_eq, schattenPow_four_eq, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    norm_num
  rw [h1, h2]
  exact h

/-- Minkowski inequality in `L^{p/2}` for nonnegative functions (`p ≥ 2`). -/
theorem minkowski_rpow_scaled {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (r : ℝ) (hr : 1 ≤ r) (K A B : ℝ)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (huA : ∑ i ∈ s, u i ^ r ≤ K * A ^ r) (hvB : ∑ i ∈ s, v i ^ r ≤ K * B ^ r) :
    ∑ i ∈ s, (u i + v i) ^ r ≤ K * (A + B) ^ r := by
  have hr0 : r ≠ 0 := by linarith
  have hr_pos : 0 < r := by linarith
  have key := Real.Lp_add_le_of_nonneg s hr (fun i _ => hu i) (fun i _ => hv i)
  have hsu : 0 ≤ ∑ i ∈ s, u i ^ r := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hu i) r
  have hsv : 0 ≤ ∑ i ∈ s, v i ^ r := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hv i) r
  have hsuv : 0 ≤ ∑ i ∈ s, (u i + v i) ^ r :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (add_nonneg (hu i) (hv i)) r
  have h1 : (∑ i ∈ s, u i ^ r) ^ (1 / r) ≤ K ^ (1 / r) * A := by
    calc (∑ i ∈ s, u i ^ r) ^ (1 / r) ≤ (K * A ^ r) ^ (1 / r) :=
          Real.rpow_le_rpow hsu huA (by positivity)
      _ = K ^ (1 / r) * A := by
          rw [Real.mul_rpow hK (Real.rpow_nonneg hA r), ← Real.rpow_mul hA,
            mul_one_div_cancel hr0, Real.rpow_one]
  have h2 : (∑ i ∈ s, v i ^ r) ^ (1 / r) ≤ K ^ (1 / r) * B := by
    calc (∑ i ∈ s, v i ^ r) ^ (1 / r) ≤ (K * B ^ r) ^ (1 / r) :=
          Real.rpow_le_rpow hsv hvB (by positivity)
      _ = K ^ (1 / r) * B := by
          rw [Real.mul_rpow hK (Real.rpow_nonneg hB r), ← Real.rpow_mul hB,
            mul_one_div_cancel hr0, Real.rpow_one]
  calc ∑ i ∈ s, (u i + v i) ^ r
      = ((∑ i ∈ s, (u i + v i) ^ r) ^ (1 / r)) ^ r := by
        rw [← Real.rpow_mul hsuv, one_div_mul_cancel hr0, Real.rpow_one]
    _ ≤ (K ^ (1 / r) * A + K ^ (1 / r) * B) ^ r :=
        Real.rpow_le_rpow (Real.rpow_nonneg hsuv _) (key.trans (add_le_add h1 h2)) (le_of_lt hr_pos)
    _ = (K ^ (1 / r) * (A + B)) ^ r := by rw [← mul_add]
    _ = (K ^ (1 / r)) ^ r * (A + B) ^ r := Real.mul_rpow (Real.rpow_nonneg hK _) (add_nonneg hA hB)
    _ = K * (A + B) ^ r := by
        rw [← Real.rpow_mul hK, one_div_mul_cancel hr0, Real.rpow_one]

/-- **General `(2 → p)` Matrix Bonami–Beckner Tensorization (`BRdW '08`):**
Whenever `MatrixTwoPointContract p` holds (`p ≥ 2`) and `ρ^2 (p - 1) ≤ 1`, tensorization over `n`
yields `∑_x ‖T_ρ c(x)‖_{S_p}^p ≤ 2^n (∑_s ‖c(s)‖_{S_p}^2)^{p/2}` for all `n, d` and `c`. -/
theorem matrix_hypercontractive_of_two_point {p : ℝ} (hp : 2 ≤ p)
    (h2pt : MatrixTwoPointContract p) {d : ℕ} (ρ : ℝ) (hρ : ρ ^ 2 * (p - 1) ≤ 1) :
    ∀ (n : ℕ) (c : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ),
      ∑ x : Fin n → Bool, schattenPow p (matrixNoiseEval ρ c x) ≤
        (2 : ℝ) ^ n * (∑ s : Fin n → Bool, (schattenPow p (c s)) ^ ((2 : ℝ) / p)) ^ (p / 2) := by
  have hp_pos : 0 < p := by linarith
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  have hr : 1 ≤ p / 2 := by linarith
  intro n
  induction n with
  | zero =>
    intro c
    have hx : ∀ x : Fin 0 → Bool, matrixNoiseEval ρ c x = c x := fun x => by
      unfold matrixNoiseEval
      rw [Finset.sum_eq_single x]
      · simp [wt, chi]
      · intro s _ hs; exact False.elim (hs (Subsingleton.elim s x))
      · intro habs; exact False.elim (habs (Finset.mem_univ x))
    simp only [Fintype.sum_unique, pow_zero, one_mul, hx]
    rw [← Real.rpow_mul (schattenPow_nonneg p _), show (2 : ℝ) / p * (p / 2) = 1 by field_simp [hp_ne],
      Real.rpow_one]
  | succ n ih =>
    intro c
    let c₀ : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ := fun s => c (Fin.cons false s)
    let c₁ : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ := fun s => c (Fin.cons true s)
    let u : (Fin n → Bool) → ℝ := fun y => (schattenPow p (matrixNoiseEval ρ c₀ y)) ^ ((2 : ℝ) / p)
    let v : (Fin n → Bool) → ℝ := fun y => (schattenPow p (matrixNoiseEval ρ c₁ y)) ^ ((2 : ℝ) / p)
    have hu : ∀ y, 0 ≤ u y := fun _ => Real.rpow_nonneg (schattenPow_nonneg p _) _
    have hv : ∀ y, 0 ≤ v y := fun _ => Real.rpow_nonneg (schattenPow_nonneg p _) _
    let A : ℝ := ∑ s : Fin n → Bool, (schattenPow p (c₀ s)) ^ ((2 : ℝ) / p)
    let B : ℝ := ∑ s : Fin n → Bool, (schattenPow p (c₁ s)) ^ ((2 : ℝ) / p)
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (schattenPow_nonneg p _) _
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (schattenPow_nonneg p _) _
    have huA : ∑ y : Fin n → Bool, u y ^ (p / 2) ≤ (2 : ℝ) ^ n * A ^ (p / 2) := by
      have h := ih c₀
      have hrew : ∀ y, u y ^ (p / 2) = schattenPow p (matrixNoiseEval ρ c₀ y) := fun y => by
        dsimp only [u]
        rw [← Real.rpow_mul (schattenPow_nonneg p _),
          show (2 : ℝ) / p * (p / 2) = 1 by field_simp [hp_ne], Real.rpow_one]
      simp_rw [hrew]
      exact h
    have hvB : ∑ y : Fin n → Bool, v y ^ (p / 2) ≤ (2 : ℝ) ^ n * B ^ (p / 2) := by
      have h := ih c₁
      have hrew : ∀ y, v y ^ (p / 2) = schattenPow p (matrixNoiseEval ρ c₁ y) := fun y => by
        dsimp only [v]
        rw [← Real.rpow_mul (schattenPow_nonneg p _),
          show (2 : ℝ) / p * (p / 2) = 1 by field_simp [hp_ne], Real.rpow_one]
      simp_rw [hrew]
      exact h
    have hmink := minkowski_rpow_scaled Finset.univ u v hu hv (p / 2) hr ((2 : ℝ) ^ n) A B
      (by positivity) hA hB huA hvB
    have hAB : A + B = ∑ s : Fin (n + 1) → Bool, (schattenPow p (c s)) ^ ((2 : ℝ) / p) := by
      rw [sum_bool_cons (fun s => (schattenPow p (c s)) ^ ((2 : ℝ) / p))]
    rw [sum_bool_cons (fun x => schattenPow p (matrixNoiseEval ρ c x))]
    have hpoint :
        ∑ y : Fin n → Bool, schattenPow p (matrixNoiseEval ρ c (Fin.cons false y)) +
          ∑ y : Fin n → Bool, schattenPow p (matrixNoiseEval ρ c (Fin.cons true y)) ≤
        ∑ y : Fin n → Bool, 2 * (u y + v y) ^ (p / 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      have hf : matrixNoiseEval ρ c (Fin.cons false y) =
          matrixNoiseEval ρ c₀ y + (ρ : ℂ) • matrixNoiseEval ρ c₁ y := by
        rw [matrixNoiseEval_cons]; simp [c₀, c₁, sgn]
      have ht : matrixNoiseEval ρ c (Fin.cons true y) =
          matrixNoiseEval ρ c₀ y - (ρ : ℂ) • matrixNoiseEval ρ c₁ y := by
        rw [matrixNoiseEval_cons]; simp [c₀, c₁, sgn, sub_eq_add_neg]
      rw [hf, ht]
      have h2 := h2pt d (matrixNoiseEval ρ c₀ y) (matrixNoiseEval ρ c₁ y) ρ hρ
      dsimp only [u, v]
      linarith
    calc ∑ y : Fin n → Bool, schattenPow p (matrixNoiseEval ρ c (Fin.cons false y)) +
          ∑ y : Fin n → Bool, schattenPow p (matrixNoiseEval ρ c (Fin.cons true y))
        ≤ ∑ y : Fin n → Bool, 2 * (u y + v y) ^ (p / 2) := hpoint
      _ = 2 * ∑ y : Fin n → Bool, (u y + v y) ^ (p / 2) := by rw [← Finset.mul_sum]
      _ ≤ 2 * ((2 : ℝ) ^ n * (A + B) ^ (p / 2)) :=
          mul_le_mul_of_nonneg_left hmink (by norm_num)
      _ = (2 : ℝ) ^ (n + 1) *
            (∑ s : Fin (n + 1) → Bool, (schattenPow p (c s)) ^ ((2 : ℝ) / p)) ^ (p / 2) := by
          rw [hAB, pow_succ']; ring

/-- Reverse Minkowski inequality for concave exponent `0 < r ≤ 1`:
`(∑ u_i^r)^{1/r} + (∑ v_i^r)^{1/r} ≤ (∑ (u_i + v_i)^r)^{1/r}` for nonnegative `u, v`. -/
theorem reverse_minkowski_rpow {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑ i ∈ s, u i ^ r) ^ (1 / r) + (∑ i ∈ s, v i ^ r) ^ (1 / r) ≤
      (∑ i ∈ s, (u i + v i) ^ r) ^ (1 / r) := by
  set A : ℝ := (∑ i ∈ s, u i ^ r) ^ (1 / r)
  set B : ℝ := (∑ i ∈ s, v i ^ r) ^ (1 / r)
  have hsu : 0 ≤ ∑ i ∈ s, u i ^ r := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hu i) r
  have hsv : 0 ≤ ∑ i ∈ s, v i ^ r := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hv i) r
  have hA0 : 0 ≤ A := Real.rpow_nonneg hsu _
  have hB0 : 0 ≤ B := Real.rpow_nonneg hsv _
  have hr_ne : r ≠ 0 := ne_of_gt hr0
  by_cases hA : A = 0
  · rw [hA, zero_add]
    have hle : ∑ i ∈ s, v i ^ r ≤ ∑ i ∈ s, (u i + v i) ^ r := by
      refine Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (hv i) (by linarith [hu i]) (le_of_lt hr0)
    exact Real.rpow_le_rpow hsv hle (by positivity)
  by_cases hB : B = 0
  · rw [hB, add_zero]
    have hle : ∑ i ∈ s, u i ^ r ≤ ∑ i ∈ s, (u i + v i) ^ r := by
      refine Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (hu i) (by linarith [hv i]) (le_of_lt hr0)
    exact Real.rpow_le_rpow hsu hle (by positivity)
  have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
  have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
  have hABpos : 0 < A + B := add_pos hApos hBpos
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ r) :=
    Real.concaveOn_rpow (le_of_lt hr0) hr1
  have hsum_ge : (A + B) ^ r ≤ ∑ i ∈ s, (u i + v i) ^ r := by
    have hpt : ∀ i ∈ s,
        (A / (A + B)) * (u i / A) ^ r + (B / (A + B)) * (v i / B) ^ r ≤
          ((u i + v i) / (A + B)) ^ r := fun i _ => by
      have hconv := hconc.2 (Set.mem_Ici.mpr (div_nonneg (hu i) (le_of_lt hApos)))
        (Set.mem_Ici.mpr (div_nonneg (hv i) (le_of_lt hBpos)))
        (div_nonneg (le_of_lt hApos) (le_of_lt hABpos))
        (div_nonneg (le_of_lt hBpos) (le_of_lt hABpos))
        (by field_simp [ne_of_gt hABpos])
      have hlin : A / (A + B) * (u i / A) + B / (A + B) * (v i / B) = (u i + v i) / (A + B) := by
        field_simp [ne_of_gt hApos, ne_of_gt hBpos, ne_of_gt hABpos]
      simpa only [smul_eq_mul, hlin] using hconv
    have hsum1 : ∑ i ∈ s, ((A / (A + B)) * (u i / A) ^ r + (B / (A + B)) * (v i / B) ^ r) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hu1 : ∑ i ∈ s, (u i / A) ^ r = 1 := by
        simp_rw [Real.div_rpow (hu _) (le_of_lt hApos), ← Finset.sum_div]
        have hAr : A ^ r = ∑ i ∈ s, u i ^ r := by
          dsimp only [A]
          rw [← Real.rpow_mul hsu, one_div_mul_cancel hr_ne, Real.rpow_one]
        rw [← hAr, div_self (ne_of_gt (Real.rpow_pos_of_pos hApos r))]
      have hv1 : ∑ i ∈ s, (v i / B) ^ r = 1 := by
        simp_rw [Real.div_rpow (hv _) (le_of_lt hBpos), ← Finset.sum_div]
        have hBr : B ^ r = ∑ i ∈ s, v i ^ r := by
          dsimp only [B]
          rw [← Real.rpow_mul hsv, one_div_mul_cancel hr_ne, Real.rpow_one]
        rw [← hBr, div_self (ne_of_gt (Real.rpow_pos_of_pos hBpos r))]
      rw [hu1, hv1]
      field_simp [ne_of_gt hABpos]
    have hsum_div : 1 ≤ ∑ i ∈ s, ((u i + v i) / (A + B)) ^ r := by
      rw [← hsum1]
      exact Finset.sum_le_sum hpt
    simp_rw [Real.div_rpow (add_nonneg (hu _) (hv _)) (le_of_lt hABpos), ← Finset.sum_div] at hsum_div
    rwa [one_le_div (Real.rpow_pos_of_pos hABpos r)] at hsum_div
  calc A + B = ((A + B) ^ r) ^ (1 / r) := by
        rw [← Real.rpow_mul (le_of_lt hABpos), mul_one_div_cancel hr_ne, Real.rpow_one]
    _ ≤ (∑ i ∈ s, (u i + v i) ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hABpos) _) hsum_ge (by positivity)

/-- Ball–Carlen–Lieb (`1994` Thm 1, `doi:10.1007/BF01231769`) / `BRdW '08` dual `(q → 2)`
two-point uniform convexity inequality for normalized Schatten `q`-norms at `q = 1 + ε² ∈ (1, 2]`:
`‖A‖_{S_{q,norm}}^2 + ε² ‖B‖_{S_{q,norm}}^2 ≤ ((normSchattenPow q (A + B) + normSchattenPow q (A - B))/2)^{2/q}`. -/
def MatrixDualTwoPointContract (q eps : ℝ) : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (A B : Matrix (Fin d) (Fin d) ℂ),
    (normSchattenPow q A) ^ ((2 : ℝ) / q) + eps ^ 2 * (normSchattenPow q B) ^ ((2 : ℝ) / q) ≤
      ((normSchattenPow q (A + B) + normSchattenPow q (A - B)) / 2) ^ ((2 : ℝ) / q)

/-- **Dual `(1 + ε² → 2)` Matrix Hypercontractivity Tensorization (`BRdW '08` §3):**
From `MatrixDualTwoPointContract q eps` (`1 < q ≤ 2`), reverse-Minkowski induction on `n` proves
`∑_s ε^{2|s|} ‖c(s)‖_{S_{q,norm}}^2 ≤ (2^{-n} ∑_x normSchattenPow q (T_1 c (x)))^{2/q}` for
every `n`, `d ≥ 1`, and Fourier coefficient map `c`. -/
theorem matrix_dual_hypercontractive_of_two_point {q eps : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (h2pt : MatrixDualTwoPointContract q eps) {d : ℕ} (hd : 1 ≤ d) :
    ∀ (n : ℕ) (c : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ),
      ∑ s : Fin n → Bool, eps ^ (2 * wt s) * (normSchattenPow q (c s)) ^ ((2 : ℝ) / q) ≤
        ((∑ x : Fin n → Bool, normSchattenPow q (matrixNoiseEval 1 c x)) / (2 : ℝ) ^ n) ^
          ((2 : ℝ) / q) := by
  have hq_pos : 0 < q := by linarith
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hr0 : 0 < q / 2 := by linarith
  have hr1 : q / 2 ≤ 1 := by linarith
  intro n
  induction n with
  | zero =>
    intro c
    have hx : ∀ x : Fin 0 → Bool, matrixNoiseEval 1 c x = c x := fun x => by
      unfold matrixNoiseEval
      rw [Finset.sum_eq_single x]
      · simp [wt, chi]
      · intro s _ hs; exact False.elim (hs (Subsingleton.elim s x))
      · intro habs; exact False.elim (habs (Finset.mem_univ x))
    simp only [Fintype.sum_unique, wt, Finset.univ_eq_empty, Finset.sum_empty,
      mul_zero, pow_zero, one_mul, div_one, hx, le_refl]
  | succ n ih =>
    intro c
    let c₀ : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ := fun s => c (Fin.cons false s)
    let c₁ : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ := fun s => c (Fin.cons true s)
    let F₀ : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ := matrixNoiseEval 1 c₀
    let F₁ : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ := matrixNoiseEval 1 c₁
    have hsplit_lhs :
        ∑ s : Fin (n + 1) → Bool, eps ^ (2 * wt s) * (normSchattenPow q (c s)) ^ ((2 : ℝ) / q) =
          (∑ s : Fin n → Bool, eps ^ (2 * wt s) * (normSchattenPow q (c₀ s)) ^ ((2 : ℝ) / q)) +
            eps ^ 2 *
              (∑ s : Fin n → Bool, eps ^ (2 * wt s) * (normSchattenPow q (c₁ s)) ^ ((2 : ℝ) / q)) := by
      rw [sum_bool_cons
        (fun s => eps ^ (2 * wt s) * (normSchattenPow q (c s)) ^ ((2 : ℝ) / q))]
      congr 1
      · refine Finset.sum_congr rfl fun s _ => ?_
        simp [c₀, wt_cons]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [c₁, wt_cons, ite_true]
        rw [Nat.mul_add, mul_one, pow_add]
        ring
    let u : (Fin n → Bool) → ℝ := fun y => (normSchattenPow q (F₀ y)) ^ ((2 : ℝ) / q)
    let v : (Fin n → Bool) → ℝ := fun y => eps ^ 2 * (normSchattenPow q (F₁ y)) ^ ((2 : ℝ) / q)
    have hu : ∀ y, 0 ≤ u y := fun _ => Real.rpow_nonneg (normSchattenPow_nonneg q _) _
    have hv : ∀ y, 0 ≤ v y := fun _ =>
      mul_nonneg (sq_nonneg eps) (Real.rpow_nonneg (normSchattenPow_nonneg q _) _)
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hih0 : ∑ s, eps ^ (2 * wt s) * (normSchattenPow q (c₀ s)) ^ ((2 : ℝ) / q) ≤
        ((∑ y, u y ^ (q / 2)) / (2 : ℝ) ^ n) ^ ((2 : ℝ) / q) := by
      have h := ih c₀
      refine h.trans_eq ?_
      congr 2
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [u, F₀]
      rw [← Real.rpow_mul (normSchattenPow_nonneg q _),
        show (2 : ℝ) / q * (q / 2) = 1 by field_simp [hq_ne], Real.rpow_one]
    have hih1 : eps ^ 2 * ∑ s, eps ^ (2 * wt s) * (normSchattenPow q (c₁ s)) ^ ((2 : ℝ) / q) ≤
        ((∑ y, v y ^ (q / 2)) / (2 : ℝ) ^ n) ^ ((2 : ℝ) / q) := by
      have h := mul_le_mul_of_nonneg_left (ih c₁) (sq_nonneg eps)
      refine h.trans_eq ?_
      have h1 : eps ^ 2 = ((eps ^ 2) ^ (q / 2)) ^ ((2 : ℝ) / q) := by
        rw [← Real.rpow_mul (sq_nonneg eps),
          show (q / 2) * ((2 : ℝ) / q) = 1 by field_simp [hq_ne], Real.rpow_one]
      conv_lhs => rw [h1, ← Real.mul_rpow (Real.rpow_nonneg (sq_nonneg eps) _)
        (div_nonneg (Finset.sum_nonneg fun _ _ => normSchattenPow_nonneg q _) (le_of_lt h2n_pos))]
      congr 1
      rw [mul_div_assoc', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [v, F₁]
      rw [Real.mul_rpow (sq_nonneg eps) (Real.rpow_nonneg (normSchattenPow_nonneg q _) _),
        ← Real.rpow_mul (normSchattenPow_nonneg q _),
        show (2 : ℝ) / q * (q / 2) = 1 by field_simp [hq_ne], Real.rpow_one]
    have hrev := reverse_minkowski_rpow Finset.univ u v hu hv hr0 hr1
    have hrev_div :
        ((∑ y, u y ^ (q / 2)) / (2 : ℝ) ^ n) ^ ((2 : ℝ) / q) +
          ((∑ y, v y ^ (q / 2)) / (2 : ℝ) ^ n) ^ ((2 : ℝ) / q) ≤
        ((∑ y, (u y + v y) ^ (q / 2)) / (2 : ℝ) ^ n) ^ ((2 : ℝ) / q) := by
      have hdiv2 : (2 : ℝ) / q = 1 / (q / 2) := by field_simp [hq_ne]
      rw [hdiv2]
      have hfac : ∀ s : (Fin n → Bool) → ℝ, (∀ y, 0 ≤ s y) →
          ((∑ y, s y ^ (q / 2)) / (2 : ℝ) ^ n) ^ (1 / (q / 2)) =
            (∑ y, s y ^ (q / 2)) ^ (1 / (q / 2)) / ((2 : ℝ) ^ n) ^ (1 / (q / 2)) := fun s hs =>
        Real.div_rpow (Finset.sum_nonneg fun y _ => Real.rpow_nonneg (hs y) _)
          (le_of_lt h2n_pos) (1 / (q / 2))
      rw [hfac u hu, hfac v hv, hfac (fun y => u y + v y) (fun y => add_nonneg (hu y) (hv y)),
        ← add_div]
      exact div_le_div_of_nonneg_right hrev (Real.rpow_nonneg (le_of_lt h2n_pos) _)
    have hpoint : ∑ y : Fin n → Bool, (u y + v y) ^ (q / 2) ≤
        (∑ x : Fin (n + 1) → Bool, normSchattenPow q (matrixNoiseEval 1 c x)) / 2 := by
      have hcons := sum_bool_cons (fun x => normSchattenPow q (matrixNoiseEval 1 c x))
      rw [hcons, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun y _ => ?_
      have hf : matrixNoiseEval 1 c (Fin.cons false y) = F₀ y + F₁ y := by
        dsimp only [F₀, F₁]; rw [matrixNoiseEval_cons]; simp [c₀, c₁, sgn]
      have ht : matrixNoiseEval 1 c (Fin.cons true y) = F₀ y - F₁ y := by
        dsimp only [F₀, F₁]; rw [matrixNoiseEval_cons]; simp [c₀, c₁, sgn, sub_eq_add_neg]
      rw [hf, ht]
      have h2 := h2pt d hd (F₀ y) (F₁ y)
      have hrp := Real.rpow_le_rpow (add_nonneg (hu y) (hv y)) h2 (le_of_lt hr0)
      refine hrp.trans_eq ?_
      have hsum_nn : 0 ≤ (normSchattenPow q (F₀ y + F₁ y) + normSchattenPow q (F₀ y - F₁ y)) / 2 :=
        div_nonneg (add_nonneg (normSchattenPow_nonneg q _) (normSchattenPow_nonneg q _)) (by norm_num)
      rw [← Real.rpow_mul hsum_nn,
        show (2 : ℝ) / q * (q / 2) = 1 by field_simp [hq_ne], Real.rpow_one]
    have hfinal : ((∑ y, (u y + v y) ^ (q / 2)) / (2 : ℝ) ^ n) ^ ((2 : ℝ) / q) ≤
        ((∑ x : Fin (n + 1) → Bool, normSchattenPow q (matrixNoiseEval 1 c x)) /
          (2 : ℝ) ^ (n + 1)) ^ ((2 : ℝ) / q) := by
      refine Real.rpow_le_rpow
        (div_nonneg (Finset.sum_nonneg fun y _ => Real.rpow_nonneg (add_nonneg (hu y) (hv y)) _)
          (le_of_lt h2n_pos)) ?_ (by positivity)
      have hdiv2 : (∑ x : Fin (n + 1) → Bool, normSchattenPow q (matrixNoiseEval 1 c x)) /
          (2 : ℝ) ^ (n + 1) =
          ((∑ x : Fin (n + 1) → Bool, normSchattenPow q (matrixNoiseEval 1 c x)) / 2) /
            (2 : ℝ) ^ n := by
        rw [pow_succ']; ring
      rw [hdiv2]
      exact div_le_div_of_nonneg_right hpoint (le_of_lt h2n_pos)
    rw [hsplit_lhs]
    exact (add_le_add hih0 hih1).trans (hrev_div.trans hfinal)

/-! ## Section 6: Exact `decide` Rational & Matrix Sharpness Witness (`ρ² = 1/3` vs. `ρ = 3/5`) -/

/-- **Exact kernel-decidable integer & rational sharpness witness (`decide` + `norm_num`):**
At `A = I_d`, `B = (1/10) I_d`:
- At the hypercontractive boundary `ρ² = 1/3`, `(‖A + ρB‖₄⁴ + ‖A - ρB‖₄⁴) / 2 = 91801 / 90000
  ≤ 10201 / 10000 = (‖A‖₄² + ‖B‖₄²)²` (approx. `1.020011 ≤ 1.020100`);
- Above the threshold at `ρ = 3/5`, `((1 + 3/50)^4 + (1 - 3/50)^4)/2 = 6385081 / 6250000
  > 10201 / 10000` (approx. `1.021613 > 1.020100`), violating the two-point inequality. -/
theorem two_point_p4_sharpness_rational_witness :
    (91801 * 10000 ≤ 10201 * 90000 ∧ 10201 * 6250000 < 6385081 * 10000) ∧
    ((1 : ℚ) + 6 * (1 / 3) * (1 / 10) ^ 2 + (1 / 3) ^ 2 * (1 / 10) ^ 4 = 91801 / 90000) ∧
    ((1 + (1 / 10 : ℚ) ^ 2) ^ 2 = 10201 / 10000) ∧
    ((((1 : ℚ) + (3 / 5) * (1 / 10)) ^ 4 + ((1 : ℚ) - (3 / 5) * (1 / 10)) ^ 4) / 2 =
      6385081 / 6250000) ∧
    ((91801 : ℚ) / 90000 ≤ 10201 / 10000 ∧ (10201 : ℚ) / 10000 < 6385081 / 6250000) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Scalar-multiple normalized Schatten `4`-th power trace formula. -/
theorem normSchatten4Pow4_scalar {d : ℕ} (hd : 1 ≤ d) (r : ℝ) :
    normSchatten4Pow4 ((r : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) = r ^ 4 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have h1 := normSchatten4_scalar_eq_normSchatten2 hd (r : ℂ)
  have h2 : normSchatten2 ((r : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) = |r| := by
    unfold normSchatten2 normSchatten2Sq
    rw [schatten2Sq_eq_sum_normSq]
    have hin : ∀ i : Fin d,
        ∑ j : Fin d, ‖((r : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) i j‖ ^ 2 = |r| ^ 2 := fun i => by
      rw [Finset.sum_eq_single i]
      · simp [Complex.norm_real]
      · intro j _ hj; simp [hj.symm]
      · intro habs; exact False.elim (habs (Finset.mem_univ i))
    rw [Finset.sum_congr rfl fun i _ => hin i]
    simp [mul_div_cancel_left₀ _ hd_ne, Real.sqrt_sq_eq_abs]
  rw [h2] at h1
  unfold normSchatten4 at h1
  have hpow : (normSchatten4Pow4 ((r : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))) =
      ((normSchatten4Pow4 ((r : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))) ^ ((1 : ℝ) / 4)) ^ 4 := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (normSchatten4Pow4_nonneg _)]
    norm_num
  have habs4 : |r| ^ 4 = r ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  rw [hpow, h1, habs4]

/-- **Matrix `p = 4` sharpness theorem (`1 ≤ d`):**
On `A = I_d`, `B = (1/10) I_d`, normalized Schatten `4`-norms evaluate at `ρ = 1 / √3` to
`91801 / 90000 ≤ 10201 / 10000`, whereas at `ρ = 3 / 5` they evaluate to
`6385081 / 6250000 > 10201 / 10000`, strictly violating the two-point inequality. -/
theorem matrix_two_point_p4_sharpness_witness {d : ℕ} (hd : 1 ≤ d) :
    let A : Matrix (Fin d) (Fin d) ℂ := 1
    let B : Matrix (Fin d) (Fin d) ℂ := ((1 / 10 : ℝ) : ℂ) • 1
    (normSchatten4Pow4 (A + ((1 / Real.sqrt 3 : ℝ) : ℂ) • B) +
      normSchatten4Pow4 (A - ((1 / Real.sqrt 3 : ℝ) : ℂ) • B)) / 2 = 91801 / 90000 ∧
    (Real.sqrt (normSchatten4Pow4 A) + Real.sqrt (normSchatten4Pow4 B)) ^ 2 = 10201 / 10000 ∧
    (normSchatten4Pow4 (A + ((3 / 5 : ℝ) : ℂ) • B) +
      normSchatten4Pow4 (A - ((3 / 5 : ℝ) : ℂ) • B)) / 2 = 6385081 / 6250000 ∧
    (Real.sqrt (normSchatten4Pow4 A) + Real.sqrt (normSchatten4Pow4 B)) ^ 2 <
      (normSchatten4Pow4 (A + ((3 / 5 : ℝ) : ℂ) • B) +
        normSchatten4Pow4 (A - ((3 / 5 : ℝ) : ℂ) • B)) / 2 := by
  intro A B
  have h1 : A = ((1 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by simp [A]
  have hcomb : ∀ ρ : ℝ,
      A + (ρ : ℂ) • B = (((1 + ρ * (1 / 10) : ℝ) : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧
      A - (ρ : ℂ) • B = (((1 - ρ * (1 / 10) : ℝ) : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    intro ρ
    constructor
    · conv_lhs => rw [h1]
      dsimp only [B]
      rw [smul_smul, ← add_smul]
      push_cast; rfl
    · conv_lhs => rw [h1]
      dsimp only [B]
      rw [smul_smul, ← sub_smul]
      push_cast; rfl
  have hrhs : (Real.sqrt (normSchatten4Pow4 A) + Real.sqrt (normSchatten4Pow4 B)) ^ 2 =
      10201 / 10000 := by
    rw [h1, normSchatten4Pow4_scalar hd 1, normSchatten4Pow4_scalar hd (1 / 10)]
    have hsq100 : ((1 / 10 : ℝ) ^ 4) = ((1 / 100 : ℝ) ^ 2) := by norm_num
    rw [one_pow, Real.sqrt_one, hsq100, Real.sqrt_sq (by norm_num)]
    norm_num
  have hsqrt3sq : (1 / Real.sqrt 3) ^ 2 = (1 / 3 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hthresh :
      (normSchatten4Pow4 (A + ((1 / Real.sqrt 3 : ℝ) : ℂ) • B) +
        normSchatten4Pow4 (A - ((1 / Real.sqrt 3 : ℝ) : ℂ) • B)) / 2 = 91801 / 90000 := by
    obtain ⟨hp, hm⟩ := hcomb (1 / Real.sqrt 3)
    rw [hp, hm, normSchatten4Pow4_scalar hd, normSchatten4Pow4_scalar hd]
    have halg : ((1 + (1 / Real.sqrt 3) * (1 / 10)) ^ 4 +
        (1 - (1 / Real.sqrt 3) * (1 / 10)) ^ 4) / 2 =
        1 + 6 * ((1 / Real.sqrt 3) ^ 2) * (1 / 10) ^ 2 +
          ((1 / Real.sqrt 3) ^ 2) ^ 2 * (1 / 10) ^ 4 := by ring
    rw [halg, hsqrt3sq]
    norm_num
  have hviol :
      (normSchatten4Pow4 (A + ((3 / 5 : ℝ) : ℂ) • B) +
        normSchatten4Pow4 (A - ((3 / 5 : ℝ) : ℂ) • B)) / 2 = 6385081 / 6250000 := by
    obtain ⟨hp, hm⟩ := hcomb (3 / 5)
    rw [hp, hm, normSchatten4Pow4_scalar hd, normSchatten4Pow4_scalar hd]
    norm_num
  refine ⟨hthresh, hrhs, hviol, ?_⟩
  rw [hrhs, hviol]
  norm_num

end PNP.MatrixHypercontractivityCore
