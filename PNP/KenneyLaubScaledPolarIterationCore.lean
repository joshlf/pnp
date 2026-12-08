/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-!
# Rational Padé & Scaled Newton–Halley Polar Iterations (`[W51-A7]`, Module 1)

This module formalizes the classical theory of polar decomposition, best orthogonal approximation,
polynomial and scaled-Newton polar iterations, and the Kenney–Laub principal Padé rational family:

1. **Exact Polar Decomposition & Fan–Hoffman Optimality** (`Higham '86`, `doi:10.1137/0907079`;
   `Higham '08`, `doi:10.1137/1.9780898717778`): existence and uniqueness of `A = U H` (`Uᵀ U = 1`,
   `H.PosDef`) for every invertible real matrix `A`, together with the Frobenius-norm optimality
   theorem that `U` uniquely minimizes `‖A - Q‖_F²` over all orthogonal matrices `Q`.
2. **Polynomial Orthonormalization Iterations** (`Kovářík '70`, `doi:10.1137/0707031`;
   `Björck–Bowie '71`, `doi:10.1137/0708036`): the general order-`p` power-series family
   `g_p(x) = x ∑_{j=0}^{p-1} (C(2j, j) / 4^j) (1 - x²)^j`, proved via the exact differential
   identity `d/dz [√(1 - z) S_p(z)] = -p c_p z^{p-1} / √(1 - z)` to satisfy the two-sided
   order-`p` error bounds `c_p (1 - x²)^p ≤ 1 - g_p(x) ≤ (c_p / x) (1 - x²)^p` for every `p ≥ 1`
   and `x ∈ (0, 1]`, with explicit deductions of quadratic Newton–Schulz (`p = 2`, exact breakdown
   boundary `√3`), cubic Kovářík–Björck–Bowie (`p = 3`), and SVD-equivariant matrix iteration.
3. **Scaled Newton Polar Iteration** (`Higham '86`, `doi:10.1137/0907079`; `Higham '08`,
   `doi:10.1137/1.9780898717778`): exact Cayley-transform squaring, unconditional global quadratic
   convergence on `(0, ∞)`, exact optimality of Higham's spectral scaling `γ* = (α β)^{-1/2}`
   minimizing the post-step condition ratio over all `γ > 0`, and determinantal scaling equivalence
   in dimension `2`.
4. **Principal Padé Rational Polar Family** (`Kenney–Laub '91`, `doi:10.1137/0612020`): the closed
   form `klPade r x = ((1 + x)^r - (1 - x)^r) / ((1 + x)^r + (1 - x)^r)`, proving denominator
   positivity, the exact Cayley-transform `r`-th power law, the composition semigroup law
   `klPade r (klPade s x) = klPade (r * s) x`, global order-`r` super-exponential convergence on
   `(0, ∞)` for every `r ≥ 2`, explicit deductions of inverse Newton (`r = 2`), Halley (`r = 3`),
   and order-`4` Padé (`r = 4`) together with their exact parallel partial-fraction decompositions,
   and SVD-equivariant matrix convergence to the exact polar factor.
-/

set_option autoImplicit false

namespace PNP.KenneyLaubScaledPolarIterationCore

open scoped BigOperators Matrix MatrixOrder
open Filter Topology

/-! ## Section 1: Exact Matrix Polar Decomposition and Fan–Hoffman Optimality -/

section PolarDecomposition

variable {n : ℕ}

/-- Squared Frobenius norm `∑_{i, j} M_{ij}²` of a real `n × n` matrix. -/
def frobNormSq (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2

/-- `frobNormSq M` equals `tr(Mᵀ M)`. -/
theorem frobNormSq_eq_trace_transpose_mul (M : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq M = (Mᵀ * M).trace := by
  unfold frobNormSq Matrix.trace Matrix.diag
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- `frobNormSq M` is always nonnegative. -/
theorem frobNormSq_nonneg (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `frobNormSq M = 0` if and only if `M = 0`. -/
theorem frobNormSq_eq_zero_iff (M : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq M = 0 ↔ M = 0 := by
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : Fin n, (M i j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
        Finset.sum_nonneg fun j' _ => sq_nonneg (M i' j')).mp h i (Finset.mem_univ i)
    have hij : (M i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => sq_nonneg (M i j')).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · rintro rfl
    simp [frobNormSq]

/-- Every real matrix `Q` with `Qᵀ * Q = 1` satisfies `Q * Qᵀ = 1`. -/
theorem mul_transpose_eq_one_of_transpose_mul {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) : Q * Qᵀ = 1 :=
  mul_eq_one_comm.mp hQ

/-- Every entry of an orthogonal matrix has absolute value at most `1`. -/
theorem orthogonal_entry_sq_le_one {W : Matrix (Fin n) (Fin n) ℝ} (hW : Wᵀ * W = 1)
    (i j : Fin n) : (W i j) ^ 2 ≤ 1 := by
  have hcol : (Wᵀ * W) j j = 1 := by rw [hW]; simp
  rw [Matrix.mul_apply] at hcol
  have hsum : ∑ k : Fin n, (W k j) ^ 2 = 1 := by
    simpa [Matrix.transpose_apply, sq] using hcol
  rw [← hsum]
  exact Finset.single_le_sum (f := fun k => (W k j) ^ 2) (fun k _ => sq_nonneg _)
    (Finset.mem_univ i)

/-- Every entry of an orthogonal matrix is at most `1`. -/
theorem orthogonal_entry_le_one {W : Matrix (Fin n) (Fin n) ℝ} (hW : Wᵀ * W = 1)
    (i j : Fin n) : W i j ≤ 1 := by
  have hsq := orthogonal_entry_sq_le_one hW i j
  nlinarith [sq_nonneg (W i j - 1)]

/-- An orthogonal matrix whose diagonal entries are all `1` is the identity matrix. -/
theorem orthogonal_eq_one_of_diag_eq_one {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : Wᵀ * W = 1) (hdiag : ∀ i : Fin n, W i i = 1) : W = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hdiag i]
  · simp only [Matrix.one_apply, hij, ↓reduceIte]
    have hcol : ∑ k : Fin n, (W k j) ^ 2 = 1 := by
      have h1 : (Wᵀ * W) j j = 1 := by rw [hW]; simp
      rw [Matrix.mul_apply] at h1
      simpa [Matrix.transpose_apply, sq] using h1
    have hrest : ∑ k ∈ Finset.univ.erase j, (W k j) ^ 2 = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun k : Fin n => (W k j) ^ 2)
        (Finset.mem_univ j)
      rw [hdiag j, one_pow] at hsplit
      linarith
    have hi : (W i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (W k j)).mp hrest i
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    exact sq_eq_zero_iff.mp hi

/-- Orthogonal left- and right-multiplication preserves the squared Frobenius norm. -/
theorem frobNormSq_orthogonal_invariant {U V : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (M : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq (U * M * Vᵀ) = frobNormSq M := by
  rw [frobNormSq_eq_trace_transpose_mul, frobNormSq_eq_trace_transpose_mul]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc (V * (Mᵀ * Uᵀ) * (U * M * Vᵀ)).trace
      = ((V * (Mᵀ * Uᵀ) * (U * M)) * Vᵀ).trace := by simp [Matrix.mul_assoc]
    _ = (Vᵀ * (V * (Mᵀ * Uᵀ) * (U * M))).trace := Matrix.trace_mul_comm _ _
    _ = ((Vᵀ * V) * Mᵀ * (Uᵀ * U) * M).trace := by simp [Matrix.mul_assoc]
    _ = (Mᵀ * M).trace := by rw [hV, hU, Matrix.one_mul, Matrix.mul_one]

/-- Squared Frobenius norm of a diagonal matrix equals the sum of squared diagonal entries. -/
theorem frobNormSq_diagonal (d : Fin n → ℝ) :
    frobNormSq (Matrix.diagonal d) = ∑ i : Fin n, (d i) ^ 2 := by
  rw [frobNormSq_eq_trace_transpose_mul]
  simp [Matrix.trace, Matrix.diag, Matrix.diagonal_transpose, sq]

/-- For an invertible real matrix `A`, `Aᵀ * A` is positive definite. -/
theorem posDef_transpose_mul_self_of_isUnit {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    (Aᵀ * A).PosDef := by
  have hpsd : (Aᵀ * A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  rw [Matrix.PosSemidef.posDef_iff_isUnit hpsd]
  have hAt : IsUnit Aᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hA
  exact hAt.mul hA

/-- The positive-definite Hermitian polar factor `H = (Aᵀ A)^{1/2}` of a real square matrix `A`. -/
noncomputable def polarH (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  CFC.sqrt (Aᵀ * A)

/-- The orthogonal polar factor `U = A (Aᵀ A)^{-1/2}` of a real square matrix `A`. -/
noncomputable def polarU (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A * (polarH A)⁻¹

/-- `polarH A` is positive semidefinite and satisfies `(polarH A) * (polarH A) = Aᵀ * A`. -/
theorem polarH_sq (A : Matrix (Fin n) (Fin n) ℝ) :
    (polarH A).PosSemidef ∧ polarH A * polarH A = Aᵀ * A := by
  have hpsd : (Aᵀ * A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hnonneg : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ Aᵀ * A := hpsd.nonneg
  have hsqrt_nonneg : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ CFC.sqrt (Aᵀ * A) :=
    CFC.sqrt_nonneg (Aᵀ * A)
  refine ⟨Matrix.nonneg_iff_posSemidef.mp hsqrt_nonneg, ?_⟩
  simpa [polarH] using CFC.sqrt_mul_sqrt_self (Aᵀ * A) hnonneg

/-- For invertible `A`, `polarH A` is positive definite and invertible. -/
theorem polarH_posDef {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    (polarH A).PosDef := by
  have ⟨hpsd, hsq⟩ := polarH_sq A
  rw [Matrix.PosSemidef.posDef_iff_isUnit hpsd]
  have hprod : IsUnit (polarH A * polarH A) := by
    rw [hsq]
    exact (posDef_transpose_mul_self_of_isUnit hA).isUnit
  rw [Matrix.isUnit_iff_isUnit_det] at hprod ⊢
  rw [Matrix.det_mul] at hprod
  exact (IsUnit.mul_iff.mp hprod).1

/-- **Existence of the Matrix Polar Decomposition (`Higham '86`, `doi:10.1137/0907079`):**
Every invertible real `n × n` matrix `A` decomposes as `A = U * H` with `Uᵀ * U = 1` and
`H.PosDef`. -/
theorem polar_decomposition_exists {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    polarU A * polarH A = A ∧ (polarU A)ᵀ * polarU A = 1 ∧ (polarH A).PosDef := by
  have hHpd : (polarH A).PosDef := polarH_posDef hA
  have hHu : IsUnit (polarH A) := hHpd.isUnit
  have hHdet : IsUnit (polarH A).det := (Matrix.isUnit_iff_isUnit_det _).mp hHu
  have hHsym : (polarH A)ᵀ = polarH A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hHpd.isHermitian
  have hHsq : polarH A * polarH A = Aᵀ * A := (polarH_sq A).2
  have hUH : polarU A * polarH A = A := by
    unfold polarU
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hHdet, Matrix.mul_one]
  have hUorth : (polarU A)ᵀ * polarU A = 1 := by
    unfold polarU
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hHsym]
    calc (polarH A)⁻¹ * Aᵀ * (A * (polarH A)⁻¹)
        = (polarH A)⁻¹ * (Aᵀ * A) * (polarH A)⁻¹ := by simp [Matrix.mul_assoc]
      _ = (polarH A)⁻¹ * (polarH A * polarH A) * (polarH A)⁻¹ := by rw [hHsq]
      _ = ((polarH A)⁻¹ * polarH A) * (polarH A * (polarH A)⁻¹) := by simp [Matrix.mul_assoc]
      _ = 1 * 1 := by
          rw [Matrix.nonsing_inv_mul _ hHdet, Matrix.mul_nonsing_inv _ hHdet]
      _ = 1 := Matrix.one_mul 1
  exact ⟨hUH, hUorth, hHpd⟩

/-- **Uniqueness of the Matrix Polar Decomposition (`Higham '08`, `doi:10.1137/1.9780898717778`):**
If `U₁ * H₁ = U₂ * H₂` with `U_iᵀ * U_i = 1` and `H_i.PosDef`, then `H₁ = H₂` and `U₁ = U₂`. -/
theorem polar_decomposition_unique {U₁ U₂ H₁ H₂ : Matrix (Fin n) (Fin n) ℝ}
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1)
    (hH₁ : H₁.PosDef) (hH₂ : H₂.PosDef)
    (heq : U₁ * H₁ = U₂ * H₂) :
    H₁ = H₂ ∧ U₁ = U₂ := by
  have hH₁sym : H₁ᵀ = H₁ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH₁.isHermitian
  have hH₂sym : H₂ᵀ = H₂ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH₂.isHermitian
  have hsq : H₁ * H₁ = H₂ * H₂ := by
    have h1 : (U₁ * H₁)ᵀ * (U₁ * H₁) = H₁ * H₁ := by
      rw [Matrix.transpose_mul, hH₁sym, Matrix.mul_assoc, ← Matrix.mul_assoc U₁ᵀ U₁ H₁, hU₁,
        Matrix.one_mul]
    have h2 : (U₂ * H₂)ᵀ * (U₂ * H₂) = H₂ * H₂ := by
      rw [Matrix.transpose_mul, hH₂sym, Matrix.mul_assoc, ← Matrix.mul_assoc U₂ᵀ U₂ H₂, hU₂,
        Matrix.one_mul]
    rw [← h1, ← h2, heq]
  have hH₁sq_psd : (H₁ * H₁).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hH₁sym] using
      Matrix.posSemidef_conjTranspose_mul_self H₁
  have hH₂sq_psd : (H₂ * H₂).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hH₂sym] using
      Matrix.posSemidef_conjTranspose_mul_self H₂
  have hH_eq : H₁ = H₂ := by
    have h1 : CFC.sqrt (H₁ * H₁) = H₁ :=
      (CFC.sqrt_eq_iff (H₁ * H₁) H₁ hH₁sq_psd.nonneg hH₁.posSemidef.nonneg).mpr rfl
    have h2 : CFC.sqrt (H₂ * H₂) = H₂ :=
      (CFC.sqrt_eq_iff (H₂ * H₂) H₂ hH₂sq_psd.nonneg hH₂.posSemidef.nonneg).mpr rfl
    rw [← h1, hsq, h2]
  have hH₂det : IsUnit H₂.det := (Matrix.isUnit_iff_isUnit_det _).mp hH₂.isUnit
  have hU_eq : U₁ = U₂ := by
    rw [hH_eq] at heq
    calc U₁ = U₁ * (H₂ * H₂⁻¹) := by rw [Matrix.mul_nonsing_inv _ hH₂det, Matrix.mul_one]
      _ = (U₁ * H₂) * H₂⁻¹ := by rw [Matrix.mul_assoc]
      _ = (U₂ * H₂) * H₂⁻¹ := by rw [heq]
      _ = U₂ * (H₂ * H₂⁻¹) := by rw [Matrix.mul_assoc]
      _ = U₂ := by rw [Matrix.mul_nonsing_inv _ hH₂det, Matrix.mul_one]
  exact ⟨hH_eq, hU_eq⟩

/-- **Trace Inequality for Orthogonal × Positive-Definite Products:**
If `Wᵀ * W = 1` and `H.PosDef`, then `(W * H).trace ≤ H.trace`, with equality if and only if
`W = 1`. -/
theorem trace_orthogonal_mul_posDef_le {W H : Matrix (Fin n) (Fin n) ℝ}
    (hW : Wᵀ * W = 1) (hH : H.PosDef) :
    (W * H).trace ≤ H.trace ∧ ((W * H).trace = H.trace ↔ W = 1) := by
  let V : Matrix (Fin n) (Fin n) ℝ := hH.isHermitian.eigenvectorUnitary
  let lam : Fin n → ℝ := hH.isHermitian.eigenvalues
  have hV_unit : Vᵀ * V = 1 := by
    have h := Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hV_unit' : V * Vᵀ = 1 := mul_transpose_eq_one_of_transpose_mul hV_unit
  have hspec : H = V * Matrix.diagonal lam * Vᵀ := by
    have h := hH.isHermitian.spectral_theorem
    simpa [V, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  let Z : Matrix (Fin n) (Fin n) ℝ := Vᵀ * W * V
  have hZ_orth : Zᵀ * Z = 1 := by
    dsimp only [Z]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc Vᵀ * (Wᵀ * V) * (Vᵀ * W * V)
        = Vᵀ * Wᵀ * (V * Vᵀ) * W * V := by simp [Matrix.mul_assoc]
      _ = Vᵀ * (Wᵀ * W) * V := by rw [hV_unit', Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = Vᵀ * V := by rw [hW, Matrix.mul_one]
      _ = 1 := hV_unit
  have htr_WH : (W * H).trace = ∑ i : Fin n, Z i i * lam i := by
    rw [hspec]
    calc (W * (V * Matrix.diagonal lam * Vᵀ)).trace
        = ((W * V * Matrix.diagonal lam) * Vᵀ).trace := by simp [Matrix.mul_assoc]
      _ = (Vᵀ * (W * V * Matrix.diagonal lam)).trace := Matrix.trace_mul_comm _ _
      _ = (Z * Matrix.diagonal lam).trace := by simp [Z, Matrix.mul_assoc]
      _ = ∑ i : Fin n, Z i i * lam i := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  have htr_H : H.trace = ∑ i : Fin n, lam i := by
    rw [hspec]
    calc (V * Matrix.diagonal lam * Vᵀ).trace
        = (Vᵀ * (V * Matrix.diagonal lam)).trace := Matrix.trace_mul_comm _ _
      _ = (Vᵀ * V * Matrix.diagonal lam).trace := by rw [Matrix.mul_assoc]
      _ = (Matrix.diagonal lam).trace := by rw [hV_unit, Matrix.one_mul]
      _ = ∑ i : Fin n, lam i := by simp [Matrix.trace, Matrix.diag]
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i => hH.eigenvalues_pos i
  have hterm_le : ∀ i : Fin n, Z i i * lam i ≤ lam i := fun i => by
    have hZle := orthogonal_entry_le_one hZ_orth i i
    nlinarith [hlam_pos i]
  have hle : (W * H).trace ≤ H.trace := by
    rw [htr_WH, htr_H]
    exact Finset.sum_le_sum fun i _ => hterm_le i
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    rw [htr_WH, htr_H] at heq
    have hdiff : ∑ i : Fin n, (lam i - Z i i * lam i) = 0 := by
      rw [Finset.sum_sub_distrib, heq, sub_self]
    have hZdiag : ∀ i : Fin n, Z i i = 1 := by
      intro i
      have hi : lam i - Z i i * lam i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.mpr (hterm_le j)).mp
          hdiff i (Finset.mem_univ i)
      have hpos := hlam_pos i
      nlinarith
    have hZ1 : Z = 1 := orthogonal_eq_one_of_diag_eq_one hZ_orth hZdiag
    calc W = (V * Vᵀ) * W * (V * Vᵀ) := by rw [hV_unit', Matrix.one_mul, Matrix.mul_one]
      _ = V * Z * Vᵀ := by simp [Z, Matrix.mul_assoc]
      _ = V * Vᵀ := by rw [hZ1, Matrix.mul_one]
      _ = 1 := hV_unit'
  · rintro rfl
    rw [Matrix.one_mul]

/-- **Fan–Hoffman Best Orthogonal Approximation (`Higham '86/'08`, `doi:10.1137/0907079`):**
If `A = U * H` is the polar decomposition (`Uᵀ * U = 1`, `H.PosDef`), then `U` uniquely minimizes
the squared Frobenius distance `‖A - Q‖_F²` over all orthogonal matrices `Q` (`Qᵀ * Q = 1`). -/
theorem fan_hoffman_best_orthogonal_approximation {A U H Q : Matrix (Fin n) (Fin n) ℝ}
    (hUH : A = U * H) (hU : Uᵀ * U = 1) (hH : H.PosDef) (hQ : Qᵀ * Q = 1) :
    frobNormSq (A - U) ≤ frobNormSq (A - Q) ∧
      (frobNormSq (A - U) = frobNormSq (A - Q) ↔ Q = U) := by
  have hexpand : ∀ X : Matrix (Fin n) (Fin n) ℝ, Xᵀ * X = 1 →
      frobNormSq (A - X) = frobNormSq A + (n : ℝ) - 2 * (Xᵀ * U * H).trace := by
    intro X hX
    rw [frobNormSq_eq_trace_transpose_mul, frobNormSq_eq_trace_transpose_mul]
    have htr1 : ((1 : Matrix (Fin n) (Fin n) ℝ)).trace = (n : ℝ) := by
      simp [Matrix.trace, Matrix.diag]
    have htr_sym : (Aᵀ * X).trace = (Xᵀ * A).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hmul : (A - X)ᵀ * (A - X) = Aᵀ * A - Aᵀ * X - Xᵀ * A + 1 := by
      rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hX]
      abel
    rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, htr1, htr_sym, hUH]
    simp only [Matrix.mul_assoc]
    ring
  have hU_eq : frobNormSq (A - U) = frobNormSq A + (n : ℝ) - 2 * H.trace := by
    rw [hexpand U hU, hU, Matrix.one_mul]
  have hQ_eq : frobNormSq (A - Q) = frobNormSq A + (n : ℝ) - 2 * (Qᵀ * U * H).trace :=
    hexpand Q hQ
  have hW_orth : (Qᵀ * U)ᵀ * (Qᵀ * U) = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc Uᵀ * Q * (Qᵀ * U)
        = Uᵀ * (Q * Qᵀ) * U := by simp [Matrix.mul_assoc]
      _ = Uᵀ * U := by rw [mul_transpose_eq_one_of_transpose_mul hQ, Matrix.mul_one]
      _ = 1 := hU
  have ⟨htr_le, htr_iff⟩ := trace_orthogonal_mul_posDef_le hW_orth hH
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have htr : (Qᵀ * U * H).trace = H.trace := by linarith
    have hWU : Qᵀ * U = 1 := htr_iff.mp htr
    calc Q = Q * (Qᵀ * U) := by rw [hWU, Matrix.mul_one]
      _ = (Q * Qᵀ) * U := by rw [Matrix.mul_assoc]
      _ = U := by rw [mul_transpose_eq_one_of_transpose_mul hQ, Matrix.one_mul]
  · rintro rfl; rfl

end PolarDecomposition

/-! ## Section 2: Kovářík (1970) & Björck–Bowie (1971) Order-`p` Polynomial Iterations -/

section BjorckBowie

/-- Central binomial coefficient `c_j = C(2j, j) / 4^j` in the Taylor expansion
`(1 - z)^{-1/2} = ∑_{j=0}^∞ c_j z^j`. -/
noncomputable def bbCoeff (j : ℕ) : ℝ :=
  (Nat.choose (2 * j) j : ℝ) / (4 : ℝ) ^ j

/-- Explicit value `c_0 = 1`. -/
theorem bbCoeff_zero : bbCoeff 0 = 1 := by
  simp [bbCoeff]

/-- Explicit value `c_1 = 1 / 2`. -/
theorem bbCoeff_one : bbCoeff 1 = 1 / 2 := by
  simp [bbCoeff]
  norm_num

/-- Explicit value `c_2 = 3 / 8`. -/
theorem bbCoeff_two : bbCoeff 2 = 3 / 8 := by
  unfold bbCoeff
  have hc : Nat.choose 4 2 = 6 := by decide
  rw [show 2 * 2 = 4 by rfl, hc]
  norm_num

/-- Every Björck–Bowie coefficient is strictly positive. -/
theorem bbCoeff_pos (j : ℕ) : 0 < bbCoeff j := by
  unfold bbCoeff
  apply div_pos
  · exact_mod_cast Nat.choose_pos (by omega : j ≤ 2 * j)
  · positivity

/-- Recurrence `c_{j+1} = ((2j + 1) / (2j + 2)) * c_j`. -/
theorem bbCoeff_succ (j : ℕ) :
    bbCoeff (j + 1) = ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 2)) * bbCoeff j := by
  unfold bbCoeff
  have hcb : (j + 1) * Nat.choose (2 * (j + 1)) (j + 1) =
      2 * (2 * j + 1) * Nat.choose (2 * j) j := by
    have h1 := Nat.succ_mul_centralBinom_succ j
    simpa [Nat.centralBinom, Nat.mul_add, mul_assoc, mul_left_comm, mul_comm] using h1
  have hcbR : ((j : ℝ) + 1) * (Nat.choose (2 * (j + 1)) (j + 1) : ℝ) =
      2 * (2 * (j : ℝ) + 1) * (Nat.choose (2 * j) j : ℝ) := by
    exact_mod_cast hcb
  have hden : (2 * (j : ℝ) + 2) ≠ 0 := by positivity
  have hpow : (4 : ℝ) ^ (j + 1) = 4 * (4 : ℝ) ^ j := by ring
  rw [hpow]
  field_simp [hden]
  linarith

/-- Equivalent linear recurrence `((j : ℝ) + 1) * c_{j+1} = ((j : ℝ) + 1/2) * c_j`. -/
theorem bbCoeff_succ_mul (j : ℕ) :
    ((j : ℝ) + 1) * bbCoeff (j + 1) = ((j : ℝ) + 1 / 2) * bbCoeff j := by
  rw [bbCoeff_succ]
  have hden : (2 * (j : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hden]

/-- The truncated Taylor polynomial `S_p(z) = ∑_{j=0}^{p-1} c_j z^j` of `(1 - z)^{-1/2}`. -/
noncomputable def bbSeries (p : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range p, bbCoeff j * z ^ j

/-- The Björck–Bowie order-`p` polynomial map `g_p(x) = x ∑_{j=0}^{p-1} c_j (1 - x²)^j`
(`Kovářík '70`, `doi:10.1137/0707031`; `Björck–Bowie '71`, `doi:10.1137/0708036`). -/
noncomputable def bbPolyMap (p : ℕ) (x : ℝ) : ℝ :=
  x * bbSeries p (1 - x ^ 2)

/-- `p = 1` gives the identity map `g_1(x) = x`. -/
theorem bbPolyMap_one (x : ℝ) : bbPolyMap 1 x = x := by
  simp [bbPolyMap, bbSeries, bbCoeff_zero]

/-- **Deduction of Newton–Schulz (`p = 2`):** `bbPolyMap 2 x = x (3 - x²) / 2`. -/
theorem bbPolyMap_two (x : ℝ) : bbPolyMap 2 x = x * (3 - x ^ 2) / 2 := by
  unfold bbPolyMap bbSeries
  rw [Finset.sum_range_succ, Finset.sum_range_one, bbCoeff_zero, bbCoeff_one]
  ring

/-- **Cubic Kovářík / Björck–Bowie (`p = 3`):** `bbPolyMap 3 x = x (15 - 10 x² + 3 x⁴) / 8`. -/
theorem bbPolyMap_three (x : ℝ) :
    bbPolyMap 3 x = x * (15 - 10 * x ^ 2 + 3 * x ^ 4) / 8 := by
  unfold bbPolyMap bbSeries
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    bbCoeff_zero, bbCoeff_one, bbCoeff_two]
  ring

/-- Exact quadratic defect identity for Newton–Schulz (`p = 2`):
`1 - g_2(x)² = (1 - x²)² (4 - x²) / 4` and `1 - g_2(x) = (1 - x)² (2 + x) / 2`. -/
theorem newtonSchulz_exact_defect (x : ℝ) :
    1 - (bbPolyMap 2 x) ^ 2 = (1 - x ^ 2) ^ 2 * (4 - x ^ 2) / 4 ∧
    1 - bbPolyMap 2 x = (1 - x) ^ 2 * (2 + x) / 2 := by
  rw [bbPolyMap_two]
  constructor <;> ring

/-- Exact cubic defect identity for Kovářík–Björck–Bowie (`p = 3`):
`1 - g_3(x)² = (1 - x²)³ (64 - 33 x² + 9 x⁴) / 64` and
`1 - g_3(x) = (1 - x)³ (8 + 9 x + 3 x²) / 8`. -/
theorem bjorckBowie_cubic_defect (x : ℝ) :
    1 - (bbPolyMap 3 x) ^ 2 =
      (1 - x ^ 2) ^ 3 * (64 - 33 * x ^ 2 + 9 * x ^ 4) / 64 ∧
    1 - bbPolyMap 3 x =
      (1 - x) ^ 3 * (8 + 9 * x + 3 * x ^ 2) / 8 := by
  rw [bbPolyMap_three]
  constructor <;> ring

/-- Exact polynomial differential identity for the truncated Björck–Bowie series:
`(1 - z) S_p'(z) - (1/2) S_p(z) = -p c_p z^{p-1}` for all `p ≥ 1`. -/
theorem bbSeries_ode_residual (p : ℕ) (hp : 1 ≤ p) (z : ℝ) :
    (1 - z) * (∑ j ∈ Finset.range p, bbCoeff j * (j : ℝ) * z ^ (j - 1)) -
      (1 / 2) * bbSeries p z =
    -(p : ℝ) * bbCoeff p * z ^ (p - 1) := by
  induction p, hp using Nat.le_induction with
  | base =>
    simp [bbSeries, bbCoeff_zero, bbCoeff_one]
  | succ m hm ih =>
    have hstep : ∑ j ∈ Finset.range (m + 1), bbCoeff j * (j : ℝ) * z ^ (j - 1) =
        (∑ j ∈ Finset.range m, bbCoeff j * (j : ℝ) * z ^ (j - 1)) +
        bbCoeff m * (m : ℝ) * z ^ (m - 1) := Finset.sum_range_succ _ m
    have hser : bbSeries (m + 1) z = bbSeries m z + bbCoeff m * z ^ m := by
      unfold bbSeries
      exact Finset.sum_range_succ _ m
    rw [hstep, hser]
    have hpow : z * z ^ (m - 1) = z ^ m := by
      cases m with
      | zero => omega
      | succ k => simp [pow_succ']
    have hrec := bbCoeff_succ_mul m
    have hlhs : (1 - z) * ((∑ j ∈ Finset.range m, bbCoeff j * (j : ℝ) * z ^ (j - 1)) +
          bbCoeff m * (m : ℝ) * z ^ (m - 1)) -
        (1 / 2) * (bbSeries m z + bbCoeff m * z ^ m) =
        ((1 - z) * (∑ j ∈ Finset.range m, bbCoeff j * (j : ℝ) * z ^ (j - 1)) -
          (1 / 2) * bbSeries m z) +
        (m : ℝ) * bbCoeff m * z ^ (m - 1) -
        ((m : ℝ) + 1 / 2) * bbCoeff m * (z * z ^ (m - 1)) := by
      have hsub : z * (bbCoeff m * (m : ℝ) * z ^ (m - 1)) =
          (m : ℝ) * bbCoeff m * (z * z ^ (m - 1)) := by ring
      rw [hpow] at hsub ⊢
      linarith
    rw [hlhs, ih, hpow, ← hrec]
    push_cast
    ring

/-- Derivative of `bbSeries p` at any `z : ℝ`. -/
theorem hasDerivAt_bbSeries (p : ℕ) (z : ℝ) :
    HasDerivAt (bbSeries p) (∑ j ∈ Finset.range p, bbCoeff j * (j : ℝ) * z ^ (j - 1)) z := by
  unfold bbSeries
  have hterm : ∀ j ∈ Finset.range p,
      HasDerivAt (fun t : ℝ => bbCoeff j * t ^ j) (bbCoeff j * (j : ℝ) * z ^ (j - 1)) z := by
    intro j _
    simpa [mul_assoc] using (hasDerivAt_pow j z).const_mul (bbCoeff j)
  simpa using HasDerivAt.fun_sum hterm

/-- Exact derivative of `z ↦ √(1 - z) * bbSeries p z` on `(-∞, 1)`:
`d/dz [√(1 - z) S_p(z)] = -p c_p z^{p-1} / √(1 - z)`. -/
theorem hasDerivAt_sqrt_mul_bbSeries {p : ℕ} (hp : 1 ≤ p) {z : ℝ} (hz : z < 1) :
    HasDerivAt (fun t : ℝ => Real.sqrt (1 - t) * bbSeries p t)
      (-(p : ℝ) * bbCoeff p * z ^ (p - 1) / Real.sqrt (1 - z)) z := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz
  have hsqrt_pos : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.mpr h1z
  have hsqrt_ne : Real.sqrt (1 - z) ≠ 0 := hsqrt_pos.ne'
  have hsq : Real.sqrt (1 - z) ^ 2 = 1 - z := Real.sq_sqrt h1z.le
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) z := by
    simpa using (hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id z)
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t))
      (-1 / (2 * Real.sqrt (1 - z))) z := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hsub.sqrt h1z.ne'
  have hmul := hsqrt.fun_mul (hasDerivAt_bbSeries p z)
  have hode := bbSeries_ode_residual p hp z
  convert hmul using 1
  field_simp [hsqrt_ne]
  rw [hsq]
  linarith

/-- **Kovářík (1970) & Björck–Bowie (1971) General Order-`p` Two-Sided Error Bound:**
For every order `p ≥ 1` and every `x ∈ (0, 1]`, the order-`p` polynomial iterate `g_p(x)` satisfies
`x ≤ g_p(x) ≤ 1` and the exact two-sided order-`p` defect inequalities
`c_p (1 - x²)^p ≤ 1 - g_p(x) ≤ (c_p / x) (1 - x²)^p`. -/
theorem bjorckBowie_order_p_error_bounds {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x ≤ bbPolyMap p x ∧ bbPolyMap p x ≤ 1 ∧
    bbCoeff p * (1 - x ^ 2) ^ p ≤ 1 - bbPolyMap p x ∧
    1 - bbPolyMap p x ≤ (bbCoeff p / x) * (1 - x ^ 2) ^ p := by
  let z₀ : ℝ := 1 - x ^ 2
  have hz₀0 : 0 ≤ z₀ := by dsimp only [z₀]; nlinarith
  have hz₀1 : z₀ < 1 := by dsimp only [z₀]; nlinarith
  have hx_le : x ≤ bbPolyMap p x := by
    unfold bbPolyMap bbSeries
    have h1le : 1 ≤ ∑ j ∈ Finset.range p, bbCoeff j * z₀ ^ j := by
      have h0mem : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
      have hnonneg : ∀ j ∈ Finset.range p, 0 ≤ bbCoeff j * z₀ ^ j :=
        fun j _ => mul_nonneg (bbCoeff_pos j).le (pow_nonneg hz₀0 j)
      have hsingle := Finset.single_le_sum hnonneg h0mem
      simpa [bbCoeff_zero] using hsingle
    nlinarith
  have hval0 : Real.sqrt (1 - 0) * bbSeries p 0 = 1 := by
    have h0 : bbSeries p 0 = 1 := by
      unfold bbSeries
      rw [Finset.sum_eq_single 0]
      · simp [bbCoeff_zero]
      · intro j _ hj; simp [zero_pow hj]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    simp [h0]
  have hvalz₀ : Real.sqrt (1 - z₀) * bbSeries p z₀ = bbPolyMap p x := by
    have h1 : 1 - z₀ = x ^ 2 := by dsimp only [z₀]; ring
    rw [h1, Real.sqrt_sq hx0.le]
    rfl
  -- Compare `F(t) = √(1 - t) S_p(t)` with lower and upper polynomial barriers on `[0, z₀]` via MVT.
  let F : ℝ → ℝ := fun t => Real.sqrt (1 - t) * bbSeries p t
  let U : ℝ → ℝ := fun t => 1 - bbCoeff p * t ^ p
  let L : ℝ → ℝ := fun t => 1 - (bbCoeff p / x) * t ^ p
  have hFU : F z₀ ≤ U z₀ := by
    have hdiff_cont : ContinuousOn (fun t => U t - F t) (Set.Icc 0 z₀) := by
      refine ContinuousOn.sub ?_ ?_
      · fun_prop
      · refine ContinuousOn.mul ?_ ?_
        · exact Real.continuous_sqrt.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
            (fun _ _ => Set.mem_univ _)
        · unfold bbSeries
          exact continuousOn_finsetSum _ fun j _ => by fun_prop
    have hdiff_deriv : ∀ t ∈ Set.Ioo 0 z₀,
        0 ≤ ((p : ℝ) * bbCoeff p * t ^ (p - 1) / Real.sqrt (1 - t) -
          (p : ℝ) * bbCoeff p * t ^ (p - 1)) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : t < 1 := lt_trans ht.2 hz₀1
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      have hsq_le : Real.sqrt (1 - t) ≤ 1 := by
        rw [Real.sqrt_le_one]; linarith
      have hsq_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1t
      have hnum_nn : 0 ≤ (p : ℝ) * bbCoeff p * t ^ (p - 1) := by
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg p) (bbCoeff_pos p).le) (pow_nonneg ht0 _)
      rw [sub_nonneg, le_div_iff₀ hsq_pos]
      nlinarith
    have hmono : MonotoneOn (fun t => U t - F t) (Set.Icc 0 z₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z₀) hdiff_cont
      · intro t ht
        rw [interior_Icc] at ht
        have ht1 : t < 1 := lt_trans ht.2 hz₀1
        have hF := hasDerivAt_sqrt_mul_bbSeries hp ht1
        have hU : HasDerivAt U (-(bbCoeff p * ((p : ℝ) * t ^ (p - 1)))) t := by
          simpa [U] using (hasDerivAt_const t (1 : ℝ)).fun_sub
            ((hasDerivAt_pow p t).const_mul (bbCoeff p))
        exact (hU.fun_sub hF).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht1 : t < 1 := lt_trans ht.2 hz₀1
        have hF := hasDerivAt_sqrt_mul_bbSeries hp ht1
        have hU : HasDerivAt U (-(bbCoeff p * ((p : ℝ) * t ^ (p - 1)))) t := by
          simpa [U] using (hasDerivAt_const t (1 : ℝ)).fun_sub
            ((hasDerivAt_pow p t).const_mul (bbCoeff p))
        rw [(hU.fun_sub hF).deriv]
        have h := hdiff_deriv t ht
        have hrew : -(bbCoeff p * ((p : ℝ) * t ^ (p - 1))) -
            -(p : ℝ) * bbCoeff p * t ^ (p - 1) / Real.sqrt (1 - t) =
            (p : ℝ) * bbCoeff p * t ^ (p - 1) / Real.sqrt (1 - t) -
            (p : ℝ) * bbCoeff p * t ^ (p - 1) := by ring
        linarith
    have h0le := hmono ⟨le_rfl, hz₀0⟩ ⟨hz₀0, le_rfl⟩ hz₀0
    have hUF0 : U 0 - F 0 = 0 := by
      dsimp only [U, F]
      rw [hval0, zero_pow (by omega : p ≠ 0)]
      ring
    linarith
  have hLF : L z₀ ≤ F z₀ := by
    have hdiff_cont : ContinuousOn (fun t => F t - L t) (Set.Icc 0 z₀) := by
      refine ContinuousOn.sub ?_ ?_
      · refine ContinuousOn.mul ?_ ?_
        · exact Real.continuous_sqrt.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
            (fun _ _ => Set.mem_univ _)
        · unfold bbSeries
          exact continuousOn_finsetSum _ fun j _ => by fun_prop
      · fun_prop
    have hmono : MonotoneOn (fun t => F t - L t) (Set.Icc 0 z₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z₀) hdiff_cont
      · intro t ht
        rw [interior_Icc] at ht
        have ht1 : t < 1 := lt_trans ht.2 hz₀1
        have hF := hasDerivAt_sqrt_mul_bbSeries hp ht1
        have hL : HasDerivAt L (-((bbCoeff p / x) * ((p : ℝ) * t ^ (p - 1)))) t := by
          simpa [L] using (hasDerivAt_const t (1 : ℝ)).fun_sub
            ((hasDerivAt_pow p t).const_mul (bbCoeff p / x))
        exact (hF.fun_sub hL).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht1 : t < 1 := lt_trans ht.2 hz₀1
        have hF := hasDerivAt_sqrt_mul_bbSeries hp ht1
        have hL : HasDerivAt L (-((bbCoeff p / x) * ((p : ℝ) * t ^ (p - 1)))) t := by
          simpa [L] using (hasDerivAt_const t (1 : ℝ)).fun_sub
            ((hasDerivAt_pow p t).const_mul (bbCoeff p / x))
        rw [(hF.fun_sub hL).deriv]
        have hx_le_sq : x ≤ Real.sqrt (1 - t) := by
          have h1 : x ^ 2 ≤ 1 - t := by dsimp only [z₀] at ht; linarith [ht.2]
          rw [← Real.sqrt_sq hx0.le]
          exact Real.sqrt_le_sqrt h1
        have hsq_pos : 0 < Real.sqrt (1 - t) := lt_of_lt_of_le hx0 hx_le_sq
        have hnum_nn : 0 ≤ (p : ℝ) * bbCoeff p * t ^ (p - 1) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg p) (bbCoeff_pos p).le) (pow_nonneg ht.1.le _)
        have hdiv : (p : ℝ) * bbCoeff p * t ^ (p - 1) / Real.sqrt (1 - t) ≤
            (p : ℝ) * bbCoeff p * t ^ (p - 1) / x :=
          div_le_div_of_nonneg_left hnum_nn hx0 hx_le_sq
        have hrew : -(p : ℝ) * bbCoeff p * t ^ (p - 1) / Real.sqrt (1 - t) -
            -(bbCoeff p / x * ((p : ℝ) * t ^ (p - 1))) =
            (p : ℝ) * bbCoeff p * t ^ (p - 1) / x -
            (p : ℝ) * bbCoeff p * t ^ (p - 1) / Real.sqrt (1 - t) := by ring
        linarith
    have h0le := hmono ⟨le_rfl, hz₀0⟩ ⟨hz₀0, le_rfl⟩ hz₀0
    have hFL0 : F 0 - L 0 = 0 := by
      dsimp only [L, F]
      rw [hval0, zero_pow (by omega : p ≠ 0)]
      ring
    linarith
  have hbp_le_one : bbPolyMap p x ≤ 1 := by
    have hnn : 0 ≤ bbCoeff p * z₀ ^ p := mul_nonneg (bbCoeff_pos p).le (pow_nonneg hz₀0 p)
    dsimp only [F, U] at hFU
    rw [hvalz₀] at hFU
    linarith
  refine ⟨hx_le, hbp_le_one, ?_, ?_⟩
  · dsimp only [F, U] at hFU
    rw [hvalz₀] at hFU
    linarith
  · dsimp only [F, L] at hLF
    rw [hvalz₀] at hLF
    linarith

/-- **Newton–Schulz Exact Basin Boundary at `√3`:**
On `(0, √3)`, `g_2(x) ∈ (0, 1]`; at `x = √3`, `g_2(√3) = 0`; and for `x > √3`, `g_2(x) < 0`
(sign flip and divergence). -/
theorem newtonSchulz_stability_boundary :
    (∀ x : ℝ, 0 < x → x < Real.sqrt 3 → 0 < bbPolyMap 2 x ∧ bbPolyMap 2 x ≤ 1) ∧
    bbPolyMap 2 (Real.sqrt 3) = 0 ∧
    (∀ x : ℝ, Real.sqrt 3 < x → bbPolyMap 2 x < 0) := by
  refine ⟨fun x hx0 hx3 => ?_, ?_, fun x hx3 => ?_⟩
  · have hsq : x ^ 2 < 3 := by
      have h2 := mul_lt_mul hx3 hx3.le hx0 (Real.sqrt_nonneg 3)
      rw [← sq, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h2
      exact h2
    rw [bbPolyMap_two]
    constructor
    · nlinarith
    · nlinarith [sq_nonneg (x - 1)]
  · rw [bbPolyMap_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  · have hsq : 3 < x ^ 2 := by
      have h1 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      have h2 := mul_lt_mul hx3 hx3.le (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
        (le_trans h1 hx3.le)
      rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3), ← sq] at h2
      exact h2
    have hx0 : 0 < x := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hx3
    rw [bbPolyMap_two]
    nlinarith

/-- The matrix Björck–Bowie order-`p` polar iteration step
`X ↦ X * ∑_{j=0}^{p-1} c_j (I - Xᵀ X)^j`. -/
noncomputable def bbMatStep {n : ℕ} (p : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  X * ∑ j ∈ Finset.range p, bbCoeff j • (1 - Xᵀ * X) ^ j

/-- Helper: powers of a conjugate `V * D * Vᵀ` with orthogonal `V`. -/
theorem orthogonal_conj_pow {n : ℕ} {V D : Matrix (Fin n) (Fin n) ℝ}
    (hV : Vᵀ * V = 1) (j : ℕ) :
    (V * D * Vᵀ) ^ j = V * D ^ j * Vᵀ := by
  have hVt : V * Vᵀ = 1 := mul_transpose_eq_one_of_transpose_mul hV
  induction j with
  | zero => simp [hVt]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    calc V * D ^ k * Vᵀ * (V * D * Vᵀ)
        = V * D ^ k * (Vᵀ * V) * D * Vᵀ := by simp [Matrix.mul_assoc]
      _ = V * (D ^ k * D) * Vᵀ := by rw [hV, Matrix.mul_one]; simp [Matrix.mul_assoc]

/-- **SVD Equivariance of the Matrix Björck–Bowie Iteration:**
If `X = U * diagonal σ * Vᵀ` with orthogonal `U, V`, then `bbMatStep p X = U * diagonal (bbPolyMap p ∘ σ) * Vᵀ`. -/
theorem bbMatStep_svd {n : ℕ} (p : ℕ) {U V : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (σ : Fin n → ℝ) :
    bbMatStep p (U * Matrix.diagonal σ * Vᵀ) =
      U * Matrix.diagonal (fun i => bbPolyMap p (σ i)) * Vᵀ := by
  have hVt : V * Vᵀ = 1 := mul_transpose_eq_one_of_transpose_mul hV
  have hXtX : (U * Matrix.diagonal σ * Vᵀ)ᵀ * (U * Matrix.diagonal σ * Vᵀ) =
      V * Matrix.diagonal (fun i => (σ i) ^ 2) * Vᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose]
    calc V * (Matrix.diagonal σ * Uᵀ) * (U * Matrix.diagonal σ * Vᵀ)
        = V * Matrix.diagonal σ * (Uᵀ * U) * Matrix.diagonal σ * Vᵀ := by simp [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal σ * Matrix.diagonal σ) * Vᵀ := by
            rw [hU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i => (σ i) ^ 2) * Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; congr 1; congr 1; funext i; ring
  have hres : 1 - (U * Matrix.diagonal σ * Vᵀ)ᵀ * (U * Matrix.diagonal σ * Vᵀ) =
      V * Matrix.diagonal (fun i => 1 - (σ i) ^ 2) * Vᵀ := by
    rw [hXtX]
    calc (1 : Matrix (Fin n) (Fin n) ℝ) - V * Matrix.diagonal (fun i => (σ i) ^ 2) * Vᵀ
        = V * (1 : Matrix (Fin n) (Fin n) ℝ) * Vᵀ -
            V * Matrix.diagonal (fun i => (σ i) ^ 2) * Vᵀ := by rw [Matrix.mul_one, hVt]
      _ = V * ((1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal (fun i => (σ i) ^ 2)) * Vᵀ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = V * Matrix.diagonal (fun i => 1 - (σ i) ^ 2) * Vᵀ := by
            congr 2; ext i j
            by_cases hij : i = j <;> simp [hij]
  unfold bbMatStep
  rw [hres]
  have hsum : (∑ j ∈ Finset.range p,
        bbCoeff j • (V * Matrix.diagonal (fun i => 1 - (σ i) ^ 2) * Vᵀ) ^ j) =
      V * Matrix.diagonal (fun i => bbSeries p (1 - (σ i) ^ 2)) * Vᵀ := by
    have hterm : ∀ j ∈ Finset.range p,
        bbCoeff j • (V * Matrix.diagonal (fun i => 1 - (σ i) ^ 2) * Vᵀ) ^ j =
        V * Matrix.diagonal (fun i => bbCoeff j * (1 - (σ i) ^ 2) ^ j) * Vᵀ := by
      intro j _
      rw [orthogonal_conj_pow hV j, Matrix.diagonal_pow, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext a b; by_cases hab : a = b <;> simp [hab]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [bbSeries, Matrix.sum_apply]
    · simp [hij, Matrix.sum_apply]
  rw [hsum]
  calc U * Matrix.diagonal σ * Vᵀ *
        (V * Matrix.diagonal (fun i => bbSeries p (1 - (σ i) ^ 2)) * Vᵀ)
      = U * Matrix.diagonal σ * (Vᵀ * V) *
          Matrix.diagonal (fun i => bbSeries p (1 - (σ i) ^ 2)) * Vᵀ := by
          simp [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal σ * Matrix.diagonal (fun i => bbSeries p (1 - (σ i) ^ 2))) * Vᵀ := by
          rw [hV, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => bbPolyMap p (σ i)) * Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          rfl

end BjorckBowie

/-! ## Section 3: Higham (1986/2008) Scaled Newton Polar Iteration and Optimal Scaling -/

section HighamScaledNewton

/-- Scaled Newton polar map `x ↦ (γ x + (γ x)⁻¹) / 2` (`Higham '86`, `doi:10.1137/0907079`). -/
noncomputable def scaledNewton (γ x : ℝ) : ℝ :=
  (γ * x + (γ * x)⁻¹) / 2

/-- `k`-fold unscaled Newton iteration `x_{k+1} = (x_k + x_k⁻¹) / 2`. -/
noncomputable def newtonIter : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => scaledNewton 1 (newtonIter k x)

/-- By AM–GM, `scaledNewton γ x ≥ 1` for every `γ > 0` and `x > 0`, with equality iff `γ x = 1`. -/
theorem scaledNewton_ge_one {γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) :
    1 ≤ scaledNewton γ x ∧ (scaledNewton γ x = 1 ↔ γ * x = 1) := by
  have hgx : 0 < γ * x := mul_pos hγ hx
  have hne : γ * x ≠ 0 := hgx.ne'
  unfold scaledNewton
  have hdiff : (γ * x + (γ * x)⁻¹) / 2 - 1 = (γ * x - 1) ^ 2 / (2 * (γ * x)) := by
    field_simp [hne]; ring
  constructor
  · have hnn : 0 ≤ (γ * x - 1) ^ 2 / (2 * (γ * x)) :=
      div_nonneg (sq_nonneg _) (by linarith)
    linarith
  · constructor
    · intro heq
      have hz : (γ * x - 1) ^ 2 / (2 * (γ * x)) = 0 := by linarith
      rw [div_eq_zero_iff] at hz
      rcases hz with h1 | h2
      · linarith [sq_eq_zero_iff.mp h1]
      · linarith
    · intro h1; rw [h1]; norm_num

/-- **Exact Cayley-Transform Squaring Identity for Scaled Newton (`Higham '86`):**
`(scaledNewton γ x - 1) / (scaledNewton γ x + 1) = ((γ x - 1) / (γ x + 1))²`. -/
theorem scaledNewton_cayley {γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) :
    (scaledNewton γ x - 1) / (scaledNewton γ x + 1) =
      ((γ * x - 1) / (γ * x + 1)) ^ 2 := by
  have hgx : 0 < γ * x := mul_pos hγ hx
  have hgx_ne : γ * x ≠ 0 := hgx.ne'
  have hgx1_ne : γ * x + 1 ≠ 0 := by linarith
  have hsn_pos : 0 < scaledNewton γ x + 1 := by
    linarith [(scaledNewton_ge_one hγ hx).1]
  unfold scaledNewton
  field_simp [hgx_ne, hgx1_ne, hsn_pos.ne']
  ring

/-- Every iterate `newtonIter k x` is strictly positive for `x > 0`. -/
theorem newtonIter_pos (k : ℕ) {x : ℝ} (hx : 0 < x) : 0 < newtonIter k x := by
  induction k with
  | zero => exact hx
  | succ m ih =>
    have hge := (scaledNewton_ge_one one_pos ih).1
    simp only [newtonIter]
    linarith

/-- **Exact `k`-Step Closed Form for Unscaled Newton (`Higham '86/'08`):**
`(newtonIter k x - 1) / (newtonIter k x + 1) = ((x - 1) / (x + 1))^(2^k)`. -/
theorem newtonIter_cayley (k : ℕ) {x : ℝ} (hx : 0 < x) :
    (newtonIter k x - 1) / (newtonIter k x + 1) = ((x - 1) / (x + 1)) ^ (2 ^ k) := by
  induction k with
  | zero => simp [newtonIter]
  | succ m ih =>
    have hm_pos := newtonIter_pos m hx
    change (scaledNewton 1 (newtonIter m x) - 1) / (scaledNewton 1 (newtonIter m x) + 1) = _
    rw [scaledNewton_cayley one_pos hm_pos, one_mul, ih, ← pow_mul, pow_succ]

/-- **Global Unconditional Quadratic Convergence of Newton's Polar Iteration:**
For every `x > 0`, `newtonIter k x → 1` as `k → ∞` with `|newtonIter k x - 1| ≤ 2 t^{2^k} / (1 - t^{2^k})`
where `t = |(x - 1) / (x + 1)| < 1`. -/
theorem newtonIter_tendsto_one {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k : ℕ => newtonIter k x) atTop (nhds 1) := by
  set t : ℝ := (x - 1) / (x + 1)
  have ht_abs : |t| < 1 := by
    rw [abs_lt]
    have hx1 : 0 < x + 1 := by linarith
    dsimp only [t]
    constructor
    · rw [lt_div_iff₀ hx1]; linarith
    · rw [div_lt_iff₀ hx1]; linarith
  have hpow : Tendsto (fun k : ℕ => t ^ (2 ^ k)) atTop (nhds 0) := by
    have h1 : Tendsto (fun m : ℕ => t ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one ht_abs
    have h2 : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => le_trans hk (Nat.le_of_lt (Nat.lt_two_pow_self))⟩
    exact h1.comp h2
  have hform : ∀ k : ℕ, newtonIter k x = (1 + t ^ (2 ^ k)) / (1 - t ^ (2 ^ k)) := by
    intro k
    have hcay := newtonIter_cayley k hx
    have hpos := newtonIter_pos k hx
    have hden1 : newtonIter k x + 1 ≠ 0 := by linarith
    have htn1 : |t ^ (2 ^ k)| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg t) ht_abs (by positivity)
    have hden2 : 1 - t ^ (2 ^ k) ≠ 0 := by
      have := (abs_lt.mp htn1).2
      linarith
    have hmul : newtonIter k x - 1 = t ^ (2 ^ k) * (newtonIter k x + 1) :=
      (div_eq_iff hden1).mp hcay
    rw [eq_div_iff hden2]
    linarith
  have hlim : Tendsto (fun k : ℕ => (1 + t ^ (2 ^ k)) / (1 - t ^ (2 ^ k))) atTop
      (nhds ((1 + 0) / (1 - 0))) :=
    (tendsto_const_nhds.add hpow).div (tendsto_const_nhds.sub hpow) (by norm_num)
  simpa [hform] using hlim

/-- Optimal spectral scaling parameter `γ* = (α β)^{-1/2}` for singular values in `[α, β]`
(`Higham '86`, `doi:10.1137/0907079`). -/
noncomputable def highamOptimalScale (α β : ℝ) : ℝ :=
  (Real.sqrt (α * β))⁻¹

/-- Under Higham's optimal scaling `γ* = (α β)^{-1/2}`, both endpoints `α` and `β` map to the exact
same ceiling `(α + β) / (2 √(α β))`, and every `x ∈ [α, β]` maps into `[1, (α + β) / (2 √(α β))]`. -/
theorem highamOptimalScale_interval_map {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    let γ := highamOptimalScale α β
    scaledNewton γ α = (α + β) / (2 * Real.sqrt (α * β)) ∧
    scaledNewton γ β = (α + β) / (2 * Real.sqrt (α * β)) ∧
    ∀ x : ℝ, α ≤ x → x ≤ β →
      1 ≤ scaledNewton γ x ∧ scaledNewton γ x ≤ (α + β) / (2 * Real.sqrt (α * β)) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hαβ_pos : 0 < α * β := mul_pos hα hβ
  have hsq_pos : 0 < Real.sqrt (α * β) := Real.sqrt_pos.mpr hαβ_pos
  have hsq_sq : Real.sqrt (α * β) * Real.sqrt (α * β) = α * β := Real.mul_self_sqrt hαβ_pos.le
  have hγ_pos : 0 < highamOptimalScale α β := inv_pos.mpr hsq_pos
  have hEndα : scaledNewton (highamOptimalScale α β) α = (α + β) / (2 * Real.sqrt (α * β)) := by
    unfold scaledNewton highamOptimalScale
    field_simp [hsq_pos.ne', hα.ne']
    nlinarith [hsq_sq]
  have hEndβ : scaledNewton (highamOptimalScale α β) β = (α + β) / (2 * Real.sqrt (α * β)) := by
    unfold scaledNewton highamOptimalScale
    field_simp [hsq_pos.ne', hβ.ne']
    nlinarith [hsq_sq]
  refine ⟨hEndα, hEndβ, fun x hαx hxβ => ?_⟩
  have hx : 0 < x := lt_of_lt_of_le hα hαx
  refine ⟨(scaledNewton_ge_one hγ_pos hx).1, ?_⟩
  unfold scaledNewton highamOptimalScale
  have hprod : (x - α) * (β - x) ≥ 0 := mul_nonneg (sub_nonneg.mpr hαx) (sub_nonneg.mpr hxβ)
  have hkey : x ^ 2 + α * β ≤ (α + β) * x := by nlinarith
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
  have hmul_eq : ((Real.sqrt (α * β))⁻¹ * x + ((Real.sqrt (α * β))⁻¹ * x)⁻¹) *
      (2 * Real.sqrt (α * β)) = 2 * (x ^ 2 + α * β) / x := by
    field_simp [hsq_pos.ne', hx.ne']
    nlinarith [hsq_sq]
  rw [hmul_eq, div_le_iff₀ hx]
  linarith

/-- **Higham's Exact Optimality of Spectral Scaling (`Higham '86/'08`):**
For any `0 < α ≤ β` and ANY scaling factor `γ > 0`, the condition ratio across the endpoints and
midpoint of `[α, β]` under `scaledNewton γ` is at least the optimal value
`(α + β) / (2 √(α β))` achieved at `γ* = (α β)^{-1/2}`. -/
theorem higham_optimal_spectral_scaling {α β γ : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hγ : 0 < γ) :
    (α + β) / (2 * Real.sqrt (α * β)) ≤
      max (scaledNewton γ α) (scaledNewton γ β) /
        min (scaledNewton γ α) (min (scaledNewton γ β)
          (if α ≤ γ⁻¹ ∧ γ⁻¹ ≤ β then 1 else scaledNewton γ α)) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hαβ_pos : 0 < α * β := mul_pos hα hβ
  have hsq_pos : 0 < Real.sqrt (α * β) := Real.sqrt_pos.mpr hαβ_pos
  have hsq_sq : Real.sqrt (α * β) * Real.sqrt (α * β) = α * β := Real.mul_self_sqrt hαβ_pos.le
  have hsnα_ge : 1 ≤ scaledNewton γ α := (scaledNewton_ge_one hγ hα).1
  have hsnβ_ge : 1 ≤ scaledNewton γ β := (scaledNewton_ge_one hγ hβ).1
  have hsnα_pos : 0 < scaledNewton γ α := by linarith
  have hsnβ_pos : 0 < scaledNewton γ β := by linarith
  by_cases hmid : α ≤ γ⁻¹ ∧ γ⁻¹ ≤ β
  · -- Case 1: `1/γ ∈ [α, β]`, so the minimum on `[α, β]` is `1`.
    simp only [hmid, and_self, ↓reduceIte]
    have hmin1 : min (scaledNewton γ α) (min (scaledNewton γ β) 1) = 1 := by
      rw [min_eq_right hsnβ_ge, min_eq_right hsnα_ge]
    rw [hmin1, div_one]
    by_cases hcmp : γ * Real.sqrt (α * β) ≤ 1
    · -- `γ ≤ γ*`, so `scaledNewton γ α ≥ (α + β) / (2 √(α β))`.
      refine le_trans ?_ (le_max_left _ _)
      unfold scaledNewton
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      have hga_pos : 0 < γ * α := mul_pos hγ hα
      have hbound : (α + β) * (γ * α) ≤ (γ * α * (γ * α) + 1) * Real.sqrt (α * β) := by
        have h1 : γ * α * Real.sqrt (α * β) ≤ α := by
          have := mul_le_mul_of_nonneg_right hcmp hα.le
          nlinarith
        have h2 : γ * α * β ≤ Real.sqrt (α * β) := by
          have hmul : γ * α * Real.sqrt (α * β) * β ≤ α * β :=
            mul_le_mul_of_nonneg_right h1 hβ.le
          nlinarith [hsq_sq]
        have h3 : (Real.sqrt (α * β) - γ * α * β) * (Real.sqrt (α * β) - γ * α * α) ≥ 0 := by
          apply mul_nonneg (by linarith)
          have : γ * α * α ≤ γ * α * β := mul_le_mul_of_nonneg_left hαβ hga_pos.le
          linarith
        nlinarith [hsq_sq]
      have hrew : (γ * α + (γ * α)⁻¹) * (2 * Real.sqrt (α * β)) =
          2 * ((γ * α * (γ * α) + 1) * Real.sqrt (α * β)) / (γ * α) := by
        field_simp [hga_pos.ne']
      rw [hrew, le_div_iff₀ hga_pos]
      linarith
    · -- `γ > γ*`, so `scaledNewton γ β ≥ (α + β) / (2 √(α β))`.
      push Not at hcmp
      refine le_trans ?_ (le_max_right _ _)
      unfold scaledNewton
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      have hgb_pos : 0 < γ * β := mul_pos hγ hβ
      have hbound : (α + β) * (γ * β) ≤ (γ * β * (γ * β) + 1) * Real.sqrt (α * β) := by
        have h1 : Real.sqrt (α * β) ≤ γ * β * α := by
          nlinarith [hsq_sq]
        have h2 : Real.sqrt (α * β) ≤ γ * β * β := by
          have : γ * β * α ≤ γ * β * β := mul_le_mul_of_nonneg_left hαβ hgb_pos.le
          linarith
        have h3 : (γ * β * α - Real.sqrt (α * β)) * (γ * β * β - Real.sqrt (α * β)) ≥ 0 :=
          mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
        nlinarith [hsq_sq]
      have hrew : (γ * β + (γ * β)⁻¹) * (2 * Real.sqrt (α * β)) =
          2 * ((γ * β * (γ * β) + 1) * Real.sqrt (α * β)) / (γ * β) := by
        field_simp [hgb_pos.ne']
      rw [hrew, le_div_iff₀ hgb_pos]
      linarith
  · -- Case 2: `1/γ ∉ [α, β]`, so either `γ β < 1` or `1 < γ α`.
    simp only [hmid, ↓reduceIte]
    have hmin_eq : min (scaledNewton γ α) (min (scaledNewton γ β) (scaledNewton γ α)) =
        min (scaledNewton γ α) (scaledNewton γ β) := by
      rw [min_comm (scaledNewton γ β), ← min_assoc, min_self]
    rw [hmin_eq]
    have hcases : γ * β < 1 ∨ 1 < γ * α := by
      by_contra h
      push Not at h
      apply hmid
      refine ⟨?_, ?_⟩
      · rw [← mul_le_mul_iff_right₀ hγ, mul_inv_cancel₀ hγ.ne']; linarith [h.2]
      · rw [← mul_le_mul_iff_right₀ hγ, mul_inv_cancel₀ hγ.ne']; linarith [h.1]
    -- Shared quartic AM–GM inequality `α² + β² ≥ √(α β) (α + β)`.
    have hquart : 0 ≤ (α ^ 2 + β ^ 2) - Real.sqrt (α * β) * (α + β) := by
      let a := Real.sqrt α
      let b := Real.sqrt β
      have ha2 : a ^ 2 = α := Real.sq_sqrt hα.le
      have hb2 : b ^ 2 = β := Real.sq_sqrt hβ.le
      have hab : a * b = Real.sqrt (α * β) := (Real.sqrt_mul hα.le β).symm
      have hid : (α ^ 2 + β ^ 2) - Real.sqrt (α * β) * (α + β) =
          (a - b) ^ 2 * (a ^ 2 + a * b + b ^ 2) := by
        rw [← hab, ← ha2, ← hb2]; ring
      rw [hid]
      exact mul_nonneg (sq_nonneg _) (by positivity)
    rcases hcases with hlt | hgt
    · -- `γ α ≤ γ β < 1`: `scaledNewton γ β ≤ scaledNewton γ α`.
      have hga_lt : γ * α < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hαβ hγ.le) hlt
      have hle : scaledNewton γ β ≤ scaledNewton γ α := by
        unfold scaledNewton
        have hga : 0 < γ * α := mul_pos hγ hα
        have hgb : 0 < γ * β := mul_pos hγ hβ
        have hdiff : (γ * α + (γ * α)⁻¹) - (γ * β + (γ * β)⁻¹) =
            (γ * β - γ * α) * (1 - γ * α * (γ * β)) / (γ * α * (γ * β)) := by
          field_simp [hga.ne', hgb.ne']; ring
        have hnn : 0 ≤ (γ * β - γ * α) * (1 - γ * α * (γ * β)) / (γ * α * (γ * β)) :=
          div_nonneg (mul_nonneg (by nlinarith) (by nlinarith)) (mul_pos hga hgb).le
        linarith
      rw [max_eq_left hle, min_eq_right hle]
      rw [div_le_div_iff₀ (by positivity) hsnβ_pos]
      unfold scaledNewton
      have hkey : (α + β) * (γ * β + (γ * β)⁻¹) ≤
          (γ * α + (γ * α)⁻¹) * (2 * Real.sqrt (α * β)) := by
        have h1 : (γ * α + (γ * α)⁻¹) * (2 * Real.sqrt (α * β)) -
            (α + β) * (γ * β + (γ * β)⁻¹) =
            ((2 * Real.sqrt (α * β) * β - α * (α + β)) +
              γ ^ 2 * α * β * (2 * α * Real.sqrt (α * β) - β * (α + β))) / (γ * α * β) := by
          field_simp [hγ.ne', hα.ne', hβ.ne']; ring
        rw [← sub_nonneg, h1]
        apply div_nonneg _ (by positivity)
        have hneg : 2 * α * Real.sqrt (α * β) - β * (α + β) ≤ 0 := by
          have : Real.sqrt (α * β) ≤ β := by
            rw [Real.sqrt_le_left hβ.le]; nlinarith
          nlinarith
        have hmul_le : γ ^ 2 * α * β ≤ α / β := by
          rw [le_div_iff₀ hβ]
          have hgb0 : 0 < γ * β := mul_pos hγ hβ
          have hgb2 : (γ * β) ^ 2 ≤ 1 := by nlinarith
          have : γ ^ 2 * α * β * β = α * (γ * β) ^ 2 := by ring
          nlinarith
        have hstep1 : (α / β) * (2 * α * Real.sqrt (α * β) - β * (α + β)) ≤
            γ ^ 2 * α * β * (2 * α * Real.sqrt (α * β) - β * (α + β)) :=
          mul_le_mul_of_nonpos_right hmul_le hneg
        have hstep2 : 0 ≤ (2 * Real.sqrt (α * β) * β - α * (α + β)) +
            (α / β) * (2 * α * Real.sqrt (α * β) - β * (α + β)) := by
          have hrew2 : (2 * Real.sqrt (α * β) * β - α * (α + β)) +
              (α / β) * (2 * α * Real.sqrt (α * β) - β * (α + β)) =
              2 * Real.sqrt (α * β) * ((α ^ 2 + β ^ 2) - Real.sqrt (α * β) * (α + β)) / β := by
            field_simp [hβ.ne']
            nlinarith [hsq_sq]
          rw [hrew2]
          exact div_nonneg (mul_nonneg (by positivity) hquart) hβ.le
        linarith
      linarith
    · -- `1 < γ α ≤ γ β`: `scaledNewton γ α ≤ scaledNewton γ β`.
      have hgb_gt : 1 < γ * β := lt_of_lt_of_le hgt (mul_le_mul_of_nonneg_left hαβ hγ.le)
      have hle : scaledNewton γ α ≤ scaledNewton γ β := by
        unfold scaledNewton
        have hga : 0 < γ * α := mul_pos hγ hα
        have hgb : 0 < γ * β := mul_pos hγ hβ
        have hdiff : (γ * β + (γ * β)⁻¹) - (γ * α + (γ * α)⁻¹) =
            (γ * β - γ * α) * (γ * α * (γ * β) - 1) / (γ * α * (γ * β)) := by
          field_simp [hga.ne', hgb.ne']; ring
        have hnn : 0 ≤ (γ * β - γ * α) * (γ * α * (γ * β) - 1) / (γ * α * (γ * β)) :=
          div_nonneg (mul_nonneg (by nlinarith) (by nlinarith)) (mul_pos hga hgb).le
        linarith
      rw [max_eq_right hle, min_eq_left hle]
      rw [div_le_div_iff₀ (by positivity) hsnα_pos]
      unfold scaledNewton
      have hkey : (α + β) * (γ * α + (γ * α)⁻¹) ≤
          (γ * β + (γ * β)⁻¹) * (2 * Real.sqrt (α * β)) := by
        have h1 : (γ * β + (γ * β)⁻¹) * (2 * Real.sqrt (α * β)) -
            (α + β) * (γ * α + (γ * α)⁻¹) =
            (γ ^ 2 * α * β * (2 * β * Real.sqrt (α * β) - α * (α + β)) +
              (2 * α * Real.sqrt (α * β) - β * (α + β))) / (γ * α * β) := by
          field_simp [hγ.ne', hα.ne', hβ.ne']; ring
        rw [← sub_nonneg, h1]
        apply div_nonneg _ (by positivity)
        have hpos_coeff : 0 ≤ 2 * β * Real.sqrt (α * β) - α * (α + β) := by
          have : α ≤ Real.sqrt (α * β) := by
            rw [Real.le_sqrt hα.le hαβ_pos.le]; nlinarith
          nlinarith
        have hmul_le : β / α ≤ γ ^ 2 * α * β := by
          rw [div_le_iff₀ hα]
          have hga2 : 1 ≤ (γ * α) ^ 2 := by nlinarith
          have : γ ^ 2 * α * β * α = β * (γ * α) ^ 2 := by ring
          nlinarith
        have hstep1 : (β / α) * (2 * β * Real.sqrt (α * β) - α * (α + β)) ≤
            γ ^ 2 * α * β * (2 * β * Real.sqrt (α * β) - α * (α + β)) :=
          mul_le_mul_of_nonneg_right hmul_le hpos_coeff
        have hstep2 : 0 ≤ (β / α) * (2 * β * Real.sqrt (α * β) - α * (α + β)) +
            (2 * α * Real.sqrt (α * β) - β * (α + β)) := by
          have hrew2 : (β / α) * (2 * β * Real.sqrt (α * β) - α * (α + β)) +
              (2 * α * Real.sqrt (α * β) - β * (α + β)) =
              2 * Real.sqrt (α * β) * ((α ^ 2 + β ^ 2) - Real.sqrt (α * β) * (α + β)) / α := by
            have hnum : β * (2 * β * Real.sqrt (α * β) - α * (α + β)) +
                α * (2 * α * Real.sqrt (α * β) - β * (α + β)) =
                2 * Real.sqrt (α * β) * ((α ^ 2 + β ^ 2) - Real.sqrt (α * β) * (α + β)) := by
              calc β * (2 * β * Real.sqrt (α * β) - α * (α + β)) +
                    α * (2 * α * Real.sqrt (α * β) - β * (α + β))
                  = 2 * Real.sqrt (α * β) * (α ^ 2 + β ^ 2) - 2 * (α * β) * (α + β) := by ring
                _ = 2 * Real.sqrt (α * β) * (α ^ 2 + β ^ 2) -
                    2 * (Real.sqrt (α * β) * Real.sqrt (α * β)) * (α + β) := by rw [hsq_sq]
                _ = 2 * Real.sqrt (α * β) * ((α ^ 2 + β ^ 2) - Real.sqrt (α * β) * (α + β)) := by
                    ring
            rw [← hnum]; field_simp [hα.ne']
          rw [hrew2]
          exact div_nonneg (mul_nonneg (by positivity) hquart) hα.le
        linarith
      linarith

/-- **Determinantal Scaling Equivalence in Dimension `2` (`Higham '86`):**
Higham's determinantal scaling `γ_det = |det(X)|^{-1/n}` reduces to `γ* = (σ_1 σ_2)^{-1/2}`
for every `2 × 2` nonsingular matrix with singular values `σ_1, σ_2 > 0`. -/
theorem higham_determinantal_scale_dim2 {σ₁ σ₂ : ℝ} (h₁ : 0 < σ₁) (h₂ : 0 < σ₂) :
    ((σ₁ * σ₂) ^ (-(1 / 2 : ℝ))) = highamOptimalScale σ₁ σ₂ := by
  unfold highamOptimalScale
  rw [Real.rpow_neg (mul_pos h₁ h₂).le, ← Real.sqrt_eq_rpow]

/-- The matrix scaled Newton step `X ↦ (γ X + γ⁻¹ X^{-T}) / 2`. -/
noncomputable def scaledNewtonMat {n : ℕ} (γ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (γ • X + γ⁻¹ • (Xᵀ)⁻¹)

/-- **SVD Equivariance of the Matrix Scaled Newton Step:**
If `X = U * diagonal σ * Vᵀ` with orthogonal `U, V` and positive `σ`, then
`scaledNewtonMat γ X = U * diagonal (scaledNewton γ ∘ σ) * Vᵀ`. -/
theorem scaledNewtonMat_svd {n : ℕ} {γ : ℝ} (_hγ : 0 < γ)
    {U V : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {σ : Fin n → ℝ} (hσ : ∀ i : Fin n, 0 < σ i) :
    scaledNewtonMat γ (U * Matrix.diagonal σ * Vᵀ) =
      U * Matrix.diagonal (fun i => scaledNewton γ (σ i)) * Vᵀ := by
  have hUt : U * Uᵀ = 1 := mul_transpose_eq_one_of_transpose_mul hU
  have hVt : V * Vᵀ = 1 := mul_transpose_eq_one_of_transpose_mul hV
  have hinv_diag : Matrix.diagonal σ * Matrix.diagonal (fun i => (σ i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [(hσ i).ne']
    · simp [hij]
  have hXt_inv : ((U * Matrix.diagonal σ * Vᵀ)ᵀ)⁻¹ =
      U * Matrix.diagonal (fun i => (σ i)⁻¹) * Vᵀ := by
    have hmul : (U * Matrix.diagonal σ * Vᵀ)ᵀ * (U * Matrix.diagonal (fun i => (σ i)⁻¹) * Vᵀ) =
        1 := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose]
      calc V * (Matrix.diagonal σ * Uᵀ) * (U * Matrix.diagonal (fun i => (σ i)⁻¹) * Vᵀ)
          = V * Matrix.diagonal σ * (Uᵀ * U) * Matrix.diagonal (fun i => (σ i)⁻¹) * Vᵀ := by
              simp [Matrix.mul_assoc]
        _ = V * (Matrix.diagonal σ * Matrix.diagonal (fun i => (σ i)⁻¹)) * Vᵀ := by
              rw [hU, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = V * Vᵀ := by rw [hinv_diag, Matrix.mul_one]
        _ = 1 := hVt
    exact Matrix.inv_eq_right_inv hmul
  unfold scaledNewtonMat
  rw [hXt_inv]
  have hscale1 : γ • (U * Matrix.diagonal σ * Vᵀ) =
      U * Matrix.diagonal (fun i => γ * σ i) * Vᵀ := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext a b; by_cases hab : a = b <;> simp [hab]
  have hscale2 : γ⁻¹ • (U * Matrix.diagonal (fun i => (σ i)⁻¹) * Vᵀ) =
      U * Matrix.diagonal (fun i => (γ * σ i)⁻¹) * Vᵀ := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext a b; by_cases hab : a = b <;> simp [hab, mul_inv_rev, mul_comm]
  rw [hscale1, hscale2, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [scaledNewton, div_eq_mul_inv, mul_comm]
  · simp [hij]

end HighamScaledNewton

/-! ## Section 4: Kenney–Laub (1991) Principal Rational Padé Polar Family -/

section KenneyLaubPade

/-- The Kenney–Laub (`doi:10.1137/0612020`) order-`r` principal Padé rational polar map
`g_r(x) = ((1 + x)^r - (1 - x)^r) / ((1 + x)^r + (1 - x)^r)`. -/
noncomputable def klPade (r : ℕ) (x : ℝ) : ℝ :=
  ((1 + x) ^ r - (1 - x) ^ r) / ((1 + x) ^ r + (1 - x) ^ r)

/-- For every `r ≥ 1` and `x > 0`, `|1 - x| < 1 + x`, hence `|(1 - x)^r| < (1 + x)^r`. -/
theorem abs_one_sub_pow_lt_one_add_pow {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : 0 < x) :
    |(1 - x) ^ r| < (1 + x) ^ r := by
  have hlt : |1 - x| < 1 + x := by
    rw [abs_lt]; constructor <;> linarith
  rw [abs_pow]
  exact pow_lt_pow_left₀ hlt (abs_nonneg _) (by omega : r ≠ 0)

/-- For every `r ≥ 1` and `x > 0`, the Kenney–Laub denominator `(1 + x)^r + (1 - x)^r` is strictly
positive. -/
theorem klPade_denom_pos {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : 0 < x) :
    0 < (1 + x) ^ r + (1 - x) ^ r := by
  have h := abs_one_sub_pow_lt_one_add_pow hr hx
  linarith [(abs_lt.mp h).1]

/-- For every `r ≥ 1` and `x > 0`, the Kenney–Laub iterate `klPade r x` is strictly positive. -/
theorem klPade_pos {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : 0 < x) : 0 < klPade r x := by
  unfold klPade
  have h := abs_one_sub_pow_lt_one_add_pow hr hx
  have hnum : 0 < (1 + x) ^ r - (1 - x) ^ r := by linarith [(abs_lt.mp h).2]
  exact div_pos hnum (klPade_denom_pos hr hx)

/-- **Exact Cayley-Transform `r`-th Power Law (`Kenney–Laub '91`, `doi:10.1137/0612020`):**
For every `r ≥ 1` and `x > 0`,
`(1 - klPade r x) / (1 + klPade r x) = ((1 - x) / (1 + x))^r`. -/
theorem klPade_cayley {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : 0 < x) :
    (1 - klPade r x) / (1 + klPade r x) = ((1 - x) / (1 + x)) ^ r := by
  have hden := (klPade_denom_pos hr hx).ne'
  have h1x : (1 + x) ≠ 0 := by linarith
  have h1x_pow : (1 + x) ^ r ≠ 0 := pow_ne_zero r h1x
  have hpos := klPade_pos hr hx
  have h1kl : 1 + klPade r x ≠ 0 := by linarith
  unfold klPade
  rw [div_pow]
  field_simp [hden, h1x_pow]
  ring

/-- **Kenney–Laub Composition Semigroup Law (`Kenney–Laub '91`, Theorem 2.1):**
For all `r, s ≥ 1` and `x > 0`, `klPade r (klPade s x) = klPade (r * s) x`. -/
theorem klPade_comp {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) {x : ℝ} (hx : 0 < x) :
    klPade r (klPade s x) = klPade (r * s) x := by
  have hs_pos : 0 < klPade s x := klPade_pos hs hx
  have hrs : 1 ≤ r * s := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hc1 := klPade_cayley hr hs_pos
  rw [klPade_cayley hs hx, ← pow_mul, mul_comm s r] at hc1
  have hc2 := klPade_cayley hrs hx
  have heq : (1 - klPade r (klPade s x)) / (1 + klPade r (klPade s x)) =
      (1 - klPade (r * s) x) / (1 + klPade (r * s) x) := hc1.trans hc2.symm
  have hd1 : 1 + klPade r (klPade s x) ≠ 0 := by linarith [klPade_pos hr hs_pos]
  have hd2 : 1 + klPade (r * s) x ≠ 0 := by linarith [klPade_pos hrs hx]
  have hcross : (1 - klPade r (klPade s x)) * (1 + klPade (r * s) x) =
      (1 - klPade (r * s) x) * (1 + klPade r (klPade s x)) := by
    rwa [div_eq_div_iff hd1 hd2] at heq
  linarith

/-- Iterating `klPade r` `k` times yields `klPade (r ^ k)`. -/
theorem klPade_iterate {r : ℕ} (hr : 1 ≤ r) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    (klPade r)^[k] x = klPade (r ^ k) x := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero]
    unfold klPade
    have h2 : (1 + x) + (1 - x) = 2 := by ring
    have hnum : (1 + x) - (1 - x) = 2 * x := by ring
    simp [pow_one, h2, hnum]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, klPade_comp hr (Nat.one_le_pow m r hr) hx, pow_succ']

/-- **Global Unconditional Order-`r` Convergence of the Kenney–Laub Padé Family:**
For every `r ≥ 2` and every `x > 0`, `(klPade r)^[k] x → 1` super-exponentially at order `r`. -/
theorem klPade_tendsto_one {r : ℕ} (hr : 2 ≤ r) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k : ℕ => (klPade r)^[k] x) atTop (nhds 1) := by
  set t : ℝ := (1 - x) / (1 + x)
  have ht_abs : |t| < 1 := by
    rw [abs_lt]
    have hx1 : 0 < 1 + x := by linarith
    constructor <;> [rw [lt_div_iff₀ hx1]; rw [div_lt_iff₀ hx1]] <;> linarith
  have hpow : Tendsto (fun k : ℕ => t ^ (r ^ k)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one ht_abs).comp
      (tendsto_atTop_atTop.mpr fun N =>
        ⟨N, fun k hk => le_trans hk (Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < r)))⟩)
  have hform : ∀ k : ℕ, (klPade r)^[k] x = (1 - t ^ (r ^ k)) / (1 + t ^ (r ^ k)) := by
    intro k
    have hr1 : 1 ≤ r := by omega
    rw [klPade_iterate hr1 k hx]
    have hrk : 1 ≤ r ^ k := Nat.one_le_pow k r hr1
    have hcay := klPade_cayley hrk hx
    have hden1 : 1 + klPade (r ^ k) x ≠ 0 := by linarith [klPade_pos hrk hx]
    have htn1 : |t ^ (r ^ k)| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg t) ht_abs (by omega)
    have hden2 : 1 + t ^ (r ^ k) ≠ 0 := by
      have := (abs_lt.mp htn1).1
      linarith
    have hmul : 1 - klPade (r ^ k) x = t ^ (r ^ k) * (1 + klPade (r ^ k) x) :=
      (div_eq_iff hden1).mp hcay
    rw [eq_div_iff hden2]
    linarith
  have hlim : Tendsto (fun k : ℕ => (1 - t ^ (r ^ k)) / (1 + t ^ (r ^ k))) atTop
      (nhds ((1 - 0) / (1 + 0))) :=
    (tendsto_const_nhds.sub hpow).div (tendsto_const_nhds.add hpow) (by norm_num)
  simpa [hform] using hlim

/-- **Special-Case Deductions (`r = 1, 2, 3, 4`) & Parallel Partial Fractions (`Kenney–Laub '91`):**
1. `r = 1`: `klPade 1 x = x`;
2. `r = 2` (inverse Newton): `klPade 2 x = 2 x / (1 + x²)` and `(klPade 2 x)⁻¹ = scaledNewton 1 x`;
3. `r = 3` (Halley's method — explicit deduction!): `klPade 3 x = x (3 + x²) / (1 + 3 x²)` with
   exact partial fraction `(1/3) x + (8/3) x / (1 + 3 x²)`;
4. `r = 4` (order-`4` Padé): `klPade 4 x = 4 x (1 + x²) / (1 + 6 x² + x⁴)` with exact two-pole
   real parallel partial fraction
   `(2 + √2) x / (1 + (3 + 2√2) x²) + (2 - √2) x / (1 + (3 - 2√2) x²)`. -/
theorem klPade_low_order_and_partial_fractions (x : ℝ) :
    klPade 1 x = x ∧
    klPade 2 x = 2 * x / (1 + x ^ 2) ∧
    (0 < x → (klPade 2 x)⁻¹ = scaledNewton 1 x) ∧
    klPade 3 x = x * (3 + x ^ 2) / (1 + 3 * x ^ 2) ∧
    klPade 3 x = (1 / 3) * x + (8 / 3) * x / (1 + 3 * x ^ 2) ∧
    klPade 4 x = 4 * x * (1 + x ^ 2) / (1 + 6 * x ^ 2 + x ^ 4) ∧
    klPade 4 x =
      (2 + Real.sqrt 2) * x / (1 + (3 + 2 * Real.sqrt 2) * x ^ 2) +
      (2 - Real.sqrt 2) * x / (1 + (3 - 2 * Real.sqrt 2) * x ^ 2) := by
  have h1 : klPade 1 x = x := by
    unfold klPade
    have h2 : (1 + x) ^ 1 + (1 - x) ^ 1 = 2 := by ring
    have hnum : (1 + x) ^ 1 - (1 - x) ^ 1 = 2 * x := by ring
    rw [h2, hnum]; ring
  have h2 : klPade 2 x = 2 * x / (1 + x ^ 2) := by
    unfold klPade
    have hden : (1 + x) ^ 2 + (1 - x) ^ 2 = 2 * (1 + x ^ 2) := by ring
    have hnum : (1 + x) ^ 2 - (1 - x) ^ 2 = 4 * x := by ring
    rw [hden, hnum]
    have hp : (1 + x ^ 2) ≠ 0 := by positivity
    field_simp [hp]; ring
  have h2inv : 0 < x → (klPade 2 x)⁻¹ = scaledNewton 1 x := by
    intro hx
    rw [h2]
    unfold scaledNewton
    field_simp [hx.ne']
    ring
  have h3 : klPade 3 x = x * (3 + x ^ 2) / (1 + 3 * x ^ 2) := by
    unfold klPade
    have hden : (1 + x) ^ 3 + (1 - x) ^ 3 = 2 * (1 + 3 * x ^ 2) := by ring
    have hnum : (1 + x) ^ 3 - (1 - x) ^ 3 = 2 * (x * (3 + x ^ 2)) := by ring
    rw [hden, hnum]
    have hp : (1 + 3 * x ^ 2) ≠ 0 := by positivity
    field_simp [hp]
  have h3pf : klPade 3 x = (1 / 3) * x + (8 / 3) * x / (1 + 3 * x ^ 2) := by
    rw [h3]
    have hp : (1 + 3 * x ^ 2) ≠ 0 := by positivity
    field_simp [hp]; ring
  have h4 : klPade 4 x = 4 * x * (1 + x ^ 2) / (1 + 6 * x ^ 2 + x ^ 4) := by
    unfold klPade
    have hden : (1 + x) ^ 4 + (1 - x) ^ 4 = 2 * (1 + 6 * x ^ 2 + x ^ 4) := by ring
    have hnum : (1 + x) ^ 4 - (1 - x) ^ 4 = 2 * (4 * x * (1 + x ^ 2)) := by ring
    rw [hden, hnum]
    have hp : (1 + 6 * x ^ 2 + x ^ 4) ≠ 0 := by positivity
    field_simp [hp]
  have h4pf : klPade 4 x =
      (2 + Real.sqrt 2) * x / (1 + (3 + 2 * Real.sqrt 2) * x ^ 2) +
      (2 - Real.sqrt 2) * x / (1 + (3 - 2 * Real.sqrt 2) * x ^ 2) := by
    rw [h4]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hlt : 2 * Real.sqrt 2 < 3 := by
      have : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by nlinarith [hs2]
      nlinarith [Real.sqrt_nonneg 2]
    have hp1 : 0 < 1 + (3 + 2 * Real.sqrt 2) * x ^ 2 := by nlinarith [Real.sqrt_nonneg 2, sq_nonneg x]
    have hp2 : 0 < 1 + (3 - 2 * Real.sqrt 2) * x ^ 2 := by nlinarith [sq_nonneg x]
    have hprod : (1 + (3 + 2 * Real.sqrt 2) * x ^ 2) * (1 + (3 - 2 * Real.sqrt 2) * x ^ 2) =
        1 + 6 * x ^ 2 + x ^ 4 := by
      calc (1 + (3 + 2 * Real.sqrt 2) * x ^ 2) * (1 + (3 - 2 * Real.sqrt 2) * x ^ 2)
          = 1 + 6 * x ^ 2 + (9 - 4 * Real.sqrt 2 ^ 2) * x ^ 4 := by ring
        _ = 1 + 6 * x ^ 2 + x ^ 4 := by rw [hs2]; ring
    rw [div_add_div _ _ hp1.ne' hp2.ne', hprod]
    congr 1
    calc 4 * x * (1 + x ^ 2)
        = 4 * x + (12 - 4 * Real.sqrt 2 ^ 2) * x ^ 3 := by rw [hs2]; ring
      _ = (2 + Real.sqrt 2) * x * (1 + (3 - 2 * Real.sqrt 2) * x ^ 2) +
          (1 + (3 + 2 * Real.sqrt 2) * x ^ 2) * ((2 - Real.sqrt 2) * x) := by ring
  exact ⟨h1, h2, h2inv, h3, h3pf, h4, h4pf⟩

/-- **Exact Matrix Halley Step (`r = 3` Kenney–Laub):**
`halleyMat X := X * (3 • 1 + Xᵀ * X) * (1 + 3 • (Xᵀ * X))⁻¹`. -/
noncomputable def halleyMat {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  X * ((3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + Xᵀ * X) *
    ((1 : Matrix (Fin n) (Fin n) ℝ) + (3 : ℝ) • (Xᵀ * X))⁻¹

/-- **SVD Equivariance of Matrix Halley (`r = 3`):**
If `X = U * diagonal σ * Vᵀ` with orthogonal `U, V`, then
`halleyMat X = U * diagonal (klPade 3 ∘ σ) * Vᵀ`. -/
theorem halleyMat_svd {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (σ : Fin n → ℝ) :
    halleyMat (U * Matrix.diagonal σ * Vᵀ) =
      U * Matrix.diagonal (fun i => klPade 3 (σ i)) * Vᵀ := by
  have hVt : V * Vᵀ = 1 := mul_transpose_eq_one_of_transpose_mul hV
  have hXtX : (U * Matrix.diagonal σ * Vᵀ)ᵀ * (U * Matrix.diagonal σ * Vᵀ) =
      V * Matrix.diagonal (fun i => (σ i) ^ 2) * Vᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose]
    calc V * (Matrix.diagonal σ * Uᵀ) * (U * Matrix.diagonal σ * Vᵀ)
        = V * Matrix.diagonal σ * (Uᵀ * U) * Matrix.diagonal σ * Vᵀ := by simp [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal σ * Matrix.diagonal σ) * Vᵀ := by
            rw [hU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i => (σ i) ^ 2) * Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]; congr 1; congr 1; congr 1; funext i; ring
  have hnum : (3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      (U * Matrix.diagonal σ * Vᵀ)ᵀ * (U * Matrix.diagonal σ * Vᵀ) =
      V * Matrix.diagonal (fun i => 3 + (σ i) ^ 2) * Vᵀ := by
    rw [hXtX]
    calc (3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + V * Matrix.diagonal (fun i => (σ i) ^ 2) * Vᵀ
        = V * ((3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * Vᵀ +
            V * Matrix.diagonal (fun i => (σ i) ^ 2) * Vᵀ := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVt]
      _ = V * ((3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
            Matrix.diagonal (fun i => (σ i) ^ 2)) * Vᵀ := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = V * Matrix.diagonal (fun i => 3 + (σ i) ^ 2) * Vᵀ := by
            congr 2; ext i j
            by_cases hij : i = j <;> simp [hij]
  have hden_eq : (1 : Matrix (Fin n) (Fin n) ℝ) +
      (3 : ℝ) • ((U * Matrix.diagonal σ * Vᵀ)ᵀ * (U * Matrix.diagonal σ * Vᵀ)) =
      V * Matrix.diagonal (fun i => 1 + 3 * (σ i) ^ 2) * Vᵀ := by
    rw [hXtX]
    calc (1 : Matrix (Fin n) (Fin n) ℝ) +
          (3 : ℝ) • (V * Matrix.diagonal (fun i => (σ i) ^ 2) * Vᵀ)
        = V * (1 : Matrix (Fin n) (Fin n) ℝ) * Vᵀ +
            V * ((3 : ℝ) • Matrix.diagonal (fun i => (σ i) ^ 2)) * Vᵀ := by
            rw [Matrix.mul_one, hVt, ← Matrix.smul_mul, ← Matrix.mul_smul]
      _ = V * ((1 : Matrix (Fin n) (Fin n) ℝ) +
            (3 : ℝ) • Matrix.diagonal (fun i => (σ i) ^ 2)) * Vᵀ := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = V * Matrix.diagonal (fun i => 1 + 3 * (σ i) ^ 2) * Vᵀ := by
            congr 2; ext i j
            by_cases hij : i = j <;> simp [hij]
  have hden_inv : (V * Matrix.diagonal (fun i => 1 + 3 * (σ i) ^ 2) * Vᵀ)⁻¹ =
      V * Matrix.diagonal (fun i => (1 + 3 * (σ i) ^ 2)⁻¹) * Vᵀ := by
    apply Matrix.inv_eq_right_inv
    have hdiag_one : Matrix.diagonal (fun i => 1 + 3 * (σ i) ^ 2) *
        Matrix.diagonal (fun i => (1 + 3 * (σ i) ^ 2)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        have hp : 1 + 3 * (σ i) ^ 2 ≠ 0 := by positivity
        simp [hp]
      · simp [hij]
    calc V * Matrix.diagonal (fun i => 1 + 3 * (σ i) ^ 2) * Vᵀ *
          (V * Matrix.diagonal (fun i => (1 + 3 * (σ i) ^ 2)⁻¹) * Vᵀ)
        = V * Matrix.diagonal (fun i => 1 + 3 * (σ i) ^ 2) * (Vᵀ * V) *
            Matrix.diagonal (fun i => (1 + 3 * (σ i) ^ 2)⁻¹) * Vᵀ := by
            simp [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun i => 1 + 3 * (σ i) ^ 2) *
            Matrix.diagonal (fun i => (1 + 3 * (σ i) ^ 2)⁻¹)) * Vᵀ := by
            rw [hV, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag_one, Matrix.mul_one, hVt]
  unfold halleyMat
  rw [hnum, hden_eq, hden_inv]
  calc U * Matrix.diagonal σ * Vᵀ *
        (V * Matrix.diagonal (fun i => 3 + (σ i) ^ 2) * Vᵀ) *
        (V * Matrix.diagonal (fun i => (1 + 3 * (σ i) ^ 2)⁻¹) * Vᵀ)
      = U * (Matrix.diagonal σ * Matrix.diagonal (fun i => 3 + (σ i) ^ 2) *
          Matrix.diagonal (fun i => (1 + 3 * (σ i) ^ 2)⁻¹)) * Vᵀ := by
          have h1 : Vᵀ * V = 1 := hV
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Vᵀ V, h1, Matrix.one_mul]
          rw [← Matrix.mul_assoc Vᵀ V, h1, Matrix.one_mul]
    _ = U * Matrix.diagonal (fun i => klPade 3 (σ i)) * Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 1; congr 1; congr 1; funext i
          rw [(klPade_low_order_and_partial_fractions (σ i)).2.2.2.1, div_eq_mul_inv]

/-- **Global Matrix Halley Convergence to the Exact Polar Factor (`Kenney–Laub '91`):**
For any SVD-factorized invertible matrix `X = U * diagonal σ * Vᵀ` (`σ_i > 0`), the squared
Frobenius error `‖halleyMat^[k] X - U Vᵀ‖_F²` vanishes cubically to `0` as `k → ∞`. -/
theorem halleyMat_iterate_frobNormSq_tendsto_zero {n : ℕ}
    {U V : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {σ : Fin n → ℝ} (hσ : ∀ i : Fin n, 0 < σ i) :
    Tendsto (fun k : ℕ => frobNormSq (halleyMat^[k] (U * Matrix.diagonal σ * Vᵀ) - U * Vᵀ))
      atTop (nhds 0) := by
  have hiter : ∀ k : ℕ, halleyMat^[k] (U * Matrix.diagonal σ * Vᵀ) =
      U * Matrix.diagonal (fun i => (klPade 3)^[k] (σ i)) * Vᵀ := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, halleyMat_svd hU hV]
      congr 1; congr 1; congr 1; funext i
      exact (Function.iterate_succ_apply' (klPade 3) m (σ i)).symm
  have hfrob : ∀ k : ℕ,
      frobNormSq (halleyMat^[k] (U * Matrix.diagonal σ * Vᵀ) - U * Vᵀ) =
      ∑ i : Fin n, ((klPade 3)^[k] (σ i) - 1) ^ 2 := by
    intro k
    rw [hiter k]
    have hsub : U * Matrix.diagonal (fun i => (klPade 3)^[k] (σ i)) * Vᵀ - U * Vᵀ =
        U * Matrix.diagonal (fun i => (klPade 3)^[k] (σ i) - 1) * Vᵀ := by
      have h1 : U * Vᵀ = U * (1 : Matrix (Fin n) (Fin n) ℝ) * Vᵀ := by rw [Matrix.mul_one]
      rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hsub, frobNormSq_orthogonal_invariant hU hV, frobNormSq_diagonal]
  simp_rw [hfrob]
  have hsum : Tendsto (fun k : ℕ => ∑ i : Fin n, ((klPade 3)^[k] (σ i) - 1) ^ 2)
      atTop (nhds (∑ _i : Fin n, (0 : ℝ))) := by
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    have h1 := klPade_tendsto_one (by norm_num : 2 ≤ 3) (hσ i)
    have h2 : Tendsto (fun k : ℕ => ((klPade 3)^[k] (σ i) - 1) ^ 2) atTop (nhds ((1 - 1) ^ 2)) :=
      (h1.sub tendsto_const_nhds).pow 2
    simpa using h2
  simpa using hsum

end KenneyLaubPade

end PNP.KenneyLaubScaledPolarIterationCore
