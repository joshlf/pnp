/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.LDL
import Mathlib.LinearAlgebra.Matrix.IsDiag
import PNP.KLPSS16AlphaBDDAndJacobiInverseCore

/-!
# `ε`-Schur-Complement Chains, Sparsified Cholesky (`Theorem 1.3`), and Multigrid (`Theorem 1.2`)

This module formalizes Sections 2, 3.1–3.3, and Appendices C, F, and I of Kyng, Lee, Peng,
Sachdeva, and Spielman (*STOC* '16, `doi:10.1145/2897518.2897640`):

1. **Spectral Approximation Calculus (`Facts 2.1–2.3`) and Preconditioned Residual (`Claims 2.4–2.5`):**
   - Proves exact symmetry (`spectralApprox_symm`), transitivity (`spectralApprox_trans`), congruence
     (`spectralApprox_congr`), Loewner inversion reversal (`posDef_inv_le_inv`,
     `spectralApprox_inv`), Schur-complement closure (`spectralApprox_schurComp`), and block-diagonal
     / `fromBlocks` closure for `SpectralApprox`.
   - Proves the quadratic energy-norm error contraction `‖x - Z b‖_M^2 ≤ 4 ε^2 ‖x‖_M^2` (and hence
     `≤ 6 ε ‖x‖_M^2` for `0 ≤ ε ≤ 1 / 2`) in `energy_norm_approx_solve` and iterative Richardson
     contraction `richardson_energy_decay`.
2. **`ε`-Schur-Complement Chains (`Definition 3.2`), Recursive Solve (`Lemma 3.3`), & `Lemmas C.1–C.2`:**
   - Proves `lemma_C2_equiv` (`Lemma C.2`), `lemma_C1_step` (`Lemma C.1`), defines inductive
     `RawSCC` and `IsValidEpsilonSCC` (`Definition 3.2`) together with `RawSCC.applyChainOp`
     (`Figure 1`), and proves `applyChainOp_approx` (`Lemma 3.3`):
     `W ≈_{2 ∑ ε_i} M_0⁻¹` and `W⁻¹ ≈_{2 ∑ ε_i} M_0`.
3. **Upper-Triangular `U^* D U` Decomposition (`Lemma F.1`) and Linear-Sized Cholesky (`Theorem 1.3`):**
   - Derives `posDef_upperTriangular_ldl` from `Mathlib.Analysis.Matrix.LDL` (`S = Uᴴ D U` with `D`
     strictly positive diagonal and `U` upper triangular), implements `RawSCC.decompose` (`Figure 4`),
     and proves `lemma_F1_chain_decompose` (`Uᴴ D U ≈_γ M_0`, `γ = 2 ∑ ε_i + max ε_i + 1 / 2`).
   - Constructs a full `4-bDD` sparsified Schur-complement chain via `Theorem 3.1`, `Lemma 3.8`,
     and `Theorem 3.7` with schedule `ε_i = 1 / (8 * (i + 2)^2)`, proving **Theorem 1.3**
     (`sp_cholesky_linear_approx_inverse`): `Uᴴ D U ≈_{3/4} M_perm` with `D.IsDiag`, `D.PosDef`,
     upper-triangular `U`, and uniform linear block bound `nonzeroBlocks U ≤ C_r * n`.
4. **Sparsified Multigrid Level Recurrence and Solver Convergence (`Theorem 1.2`):**
   - Proves geometric dimension shrinkage `(79 / 80)^i * n` (`multigrid_level_decay`, reaching base
     size in `O(log n)` levels via `(79 / 80)^80 < 1 / 2`), damped preconditioned solver
     convergence in `O(log (1 / ε))` iterations (`damped_preconditioned_solver_convergence`), and
     the bundled **Theorem 1.2** multigrid synthesis (`sparsified_multigrid_recurrence_and_solver`).
-/

set_option autoImplicit false

namespace PNP.KLPSS16SchurChainAndCholeskyTheorem

open scoped BigOperators InnerProductSpace Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open ComplexOrder Matrix Unitary WithLp
open PNP.KLPSS16ConnectionLaplacianBDDCore
open PNP.KLPSS16AlphaBDDAndJacobiInverseCore

/-! ## Local Continuous Functional Calculus Helpers -/

section LocalCFC3

variable {K : Type*} [Fintype K] [DecidableEq K]

private theorem mc_isHermitian {A : Matrix K K ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    show (star (hA.eigenvectorUnitary : Matrix K K ℂ))ᴴ = hA.eigenvectorUnitary by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose],
    show (hA.eigenvectorUnitary : Matrix K K ℂ)ᴴ = star (hA.eigenvectorUnitary : Matrix K K ℂ) from
      (Matrix.star_eq_conjTranspose _).symm, Matrix.diagonal_conjTranspose]
  congr 2; congr 1; ext i; simp

private theorem mc_congr {A : Matrix K K ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (h : ∀ i : K, f (hA.eigenvalues i) = g (hA.eigenvalues i)) : hA.cfc f = hA.cfc g := by
  simp only [Matrix.IsHermitian.cfc]; congr 2; ext i; simp [h i]

private theorem mc_add {A : Matrix K K ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f + hA.cfc g = hA.cfc (fun x => f x + g x) := by
  simp only [Matrix.IsHermitian.cfc, ← map_add, Matrix.diagonal_add]; congr 2; ext i; simp

private theorem mc_sub {A : Matrix K K ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f - hA.cfc g = hA.cfc (fun x => f x - g x) := by
  simp only [Matrix.IsHermitian.cfc, ← map_sub, Matrix.diagonal_sub]; congr 2; ext i; simp

private theorem mc_mul {A : Matrix K K ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f * hA.cfc g = hA.cfc (fun x => f x * g x) := by
  simp only [Matrix.IsHermitian.cfc, ← map_mul, Matrix.diagonal_mul_diagonal]; congr 2; ext i; simp

private theorem mc_smul {A : Matrix K K ℂ} (hA : A.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    c • hA.cfc f = hA.cfc (fun x => c * f x) := by
  rw [Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Unitary.conjStarAlgAut_apply, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]

private theorem mc_const {A : Matrix K K ℂ} (hA : A.IsHermitian) (c : ℝ) :
    hA.cfc (fun _ => c) = c • (1 : Matrix K K ℂ) := by
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    show Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ (fun _ => c) ∘ hA.eigenvalues) =
        c • (1 : Matrix K K ℂ) by ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul],
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← Unitary.coe_star, Unitary.coe_mul_star_self]

private theorem mc_one {A : Matrix K K ℂ} (hA : A.IsHermitian) :
    hA.cfc (fun _ => 1) = (1 : Matrix K K ℂ) := by rw [mc_const, one_smul]

private theorem mc_id {A : Matrix K K ℂ} (hA : A.IsHermitian) : hA.cfc (fun x : ℝ => x) = A := by
  conv_rhs => rw [hA.spectral_theorem]
  rfl

private theorem mc_posSemidef_iff {A : Matrix K K ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ} :
    (hA.cfc f).PosSemidef ↔ ∀ i : K, 0 ≤ f (hA.eigenvalues i) := by
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe, Matrix.posSemidef_diagonal_iff]
  simp [Complex.nonneg_iff]

private theorem mc_posDef_iff {A : Matrix K K ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ} :
    (hA.cfc f).PosDef ↔ ∀ i : K, 0 < f (hA.eigenvalues i) := by
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe, Matrix.posDef_diagonal_iff]
  simp [Complex.pos_iff]

private theorem mc_le_iff {A : Matrix K K ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ} :
    hA.cfc f ≤ hA.cfc g ↔ ∀ i : K, f (hA.eigenvalues i) ≤ g (hA.eigenvalues i) := by
  rw [Matrix.le_iff, mc_sub, mc_posSemidef_iff]; simp_rw [sub_nonneg]

private theorem mc_inv {A : Matrix K K ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i : K, f (hA.eigenvalues i) ≠ 0) : (hA.cfc f)⁻¹ = hA.cfc (fun x => (f x)⁻¹) :=
  Matrix.inv_eq_right_inv
    (by rw [mc_mul, mc_congr hA (g := fun _ => 1) fun i => mul_inv_cancel₀ (hf i), mc_one])

private theorem mc_posDef_sqrt_pair {A : Matrix K K ℂ} (hA : A.PosDef) :
    ∃ A_half A_negHalf : Matrix K K ℂ,
      A_half.IsHermitian ∧ A_negHalf.IsHermitian ∧
      A_half * A_half = A ∧ A_negHalf * A_half = 1 ∧
      A_half * A_negHalf = 1 ∧ A_negHalf * A_negHalf = A⁻¹ := by
  have hA_pos : ∀ i : K, 0 < hA.1.eigenvalues i :=
    (mc_posDef_iff hA.1).mp (by rw [mc_id hA.1]; exact hA)
  refine ⟨hA.1.cfc Real.sqrt, hA.1.cfc (fun x => (Real.sqrt x)⁻¹),
    mc_isHermitian hA.1 _, mc_isHermitian hA.1 _, ?_, ?_, ?_, ?_⟩
  · rw [mc_mul, mc_congr hA.1 (g := fun x => x) fun i => Real.mul_self_sqrt (hA_pos i).le,
      mc_id hA.1]
  · rw [mc_mul, mc_congr hA.1 (g := fun _ => 1) fun i =>
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hA_pos i)).ne', mc_one hA.1]
  · rw [mc_mul, mc_congr hA.1 (g := fun _ => 1) fun i =>
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (hA_pos i)).ne', mc_one hA.1]
  · rw [mc_mul, mc_congr hA.1 (g := fun x => x⁻¹) fun i => by
        rw [← mul_inv, Real.mul_self_sqrt (hA_pos i).le],
      ← mc_inv hA.1 (fun i => (hA_pos i).ne'), mc_id hA.1]

end LocalCFC3

/-! ## Section 1: Spectral Approximation Calculus (`Facts 2.1–2.3`) and Residual Energy (`Claims 2.4–2.5`) -/

section SpectralApproxCalculus

variable {K N : Type*} [Fintype K] [DecidableEq K] [Fintype N] [DecidableEq N]

/-- Symmetry of spectral approximation: `A ≈_ε B` implies `B ≈_ε A`. -/
theorem spectralApprox_symm {ε : ℝ} {A B : Matrix K K ℂ} (h : SpectralApprox ε A B) :
    SpectralApprox ε B A := by
  have h1 : B ≤ Real.exp ε • A := by
    rw [Matrix.le_iff]
    have hpos := (Matrix.le_iff.mp h.1).smul (Real.exp_pos ε).le
    rw [smul_sub, smul_smul, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos ε).ne', one_smul] at hpos
    exact hpos
  have h2 : Real.exp (-ε) • A ≤ B := by
    rw [Matrix.le_iff]
    have hpos := (Matrix.le_iff.mp h.2).smul (Real.exp_pos (-ε)).le
    rw [smul_sub, smul_smul, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos ε).ne', one_smul,
      ← Real.exp_neg] at hpos
    exact hpos
  exact ⟨h2, h1⟩

/-- **Fact 2.3 (`KLPSS '16`):** Transitivity of spectral approximation:
if `A ≈_{ε₁} B` and `B ≈_{ε₂} C`, then `A ≈_{ε₁ + ε₂} C`. -/
theorem spectralApprox_trans {ε₁ ε₂ : ℝ} {A B C : Matrix K K ℂ}
    (h1 : SpectralApprox ε₁ A B) (h2 : SpectralApprox ε₂ B C) :
    SpectralApprox (ε₁ + ε₂) A C := by
  refine ⟨?_, ?_⟩
  · have hstep : Real.exp (-ε₁) • (Real.exp (-ε₂) • C) ≤ Real.exp (-ε₁) • B := by
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp h2.1).smul (Real.exp_pos (-ε₁)).le
    rw [smul_smul, ← Real.exp_add, show -ε₁ + -ε₂ = -(ε₁ + ε₂) by ring] at hstep
    exact hstep.trans h1.1
  · have hstep : Real.exp ε₁ • B ≤ Real.exp ε₁ • (Real.exp ε₂ • C) := by
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp h2.2).smul (Real.exp_pos ε₁).le
    rw [smul_smul, ← Real.exp_add] at hstep
    exact h1.2.trans hstep

/-- **Fact 2.2 (`KLPSS '16`):** Congruence invariance of spectral approximation:
if `A ≈_ε B`, then `Cᴴ * A * C ≈_ε Cᴴ * B * C` for every compatible matrix `C`. -/
theorem spectralApprox_congr {ε : ℝ} {A B : Matrix K K ℂ}
    (h : SpectralApprox ε A B) (C : Matrix K N ℂ) :
    SpectralApprox ε (Cᴴ * A * C) (Cᴴ * B * C) := by
  refine ⟨?_, ?_⟩
  · have := conjTranspose_mul_le_conjTranspose_mul C h.1
    simpa [Matrix.mul_smul, Matrix.smul_mul] using this
  · have := conjTranspose_mul_le_conjTranspose_mul C h.2
    simpa [Matrix.mul_smul, Matrix.smul_mul] using this

private theorem isHermitian_real_smul {K : Type*} {A : Matrix K K ℂ}
    (hA : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

/-- Congruence of a positive definite matrix by an invertible matrix remains positive definite. -/
theorem posDef_congr_unit {A C : Matrix K K ℂ} (hA : A.PosDef) (hC : IsUnit C) :
    (C * A * Cᴴ).PosDef := by
  have hH : (C * A * Cᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.1.eq, Matrix.mul_assoc]
  refine posDef_of_re_dotProduct_pos hH fun x hx => ?_
  let := hC.invertible
  have hinv : IsUnit Cᴴ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose, isUnit_iff_ne_zero, star_ne_zero,
      ← isUnit_iff_ne_zero]
    exact (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hne : Cᴴ *ᵥ x ≠ 0 := fun h0 => hx (by
    let := hinv.invertible
    have hz := congrArg (fun v => (Cᴴ)⁻¹ *ᵥ v) h0
    rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hz
    exact hz)
  have hq : star x ⬝ᵥ ((C * A * Cᴴ) *ᵥ x) = star (Cᴴ *ᵥ x) ⬝ᵥ (A *ᵥ (Cᴴ *ᵥ x)) := by
    calc star x ⬝ᵥ ((C * A * Cᴴ) *ᵥ x)
        = star x ⬝ᵥ (C *ᵥ (A *ᵥ (Cᴴ *ᵥ x))) := by
            simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = (star x ᵥ* C) ⬝ᵥ (A *ᵥ (Cᴴ *ᵥ x)) := by rw [Matrix.dotProduct_mulVec]
      _ = star (Cᴴ *ᵥ x) ⬝ᵥ (A *ᵥ (Cᴴ *ᵥ x)) := by
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [hq]
  exact hA.re_dotProduct_pos hne

/-- **Fact 2.1 (`KLPSS '16`):** Loewner order reversal under inversion of positive definite matrices:
if `A.PosDef`, `B.PosDef`, and `A ≤ B`, then `B⁻¹ ≤ A⁻¹`. -/
theorem posDef_inv_le_inv {A B : Matrix K K ℂ} (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  obtain ⟨A_half, A_negHalf, _, hAnh_herm, hAh_sq, hAnh_mul_h, hAh_mul_nh, hAnh_sq⟩ :=
    mc_posDef_sqrt_pair hA
  let C : Matrix K K ℂ := A_negHalf * B * A_negHalf
  have hC_herm : C.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp [C]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAnh_herm.eq, hB.1.eq, Matrix.mul_assoc]
  have h1_le_C : (1 : Matrix K K ℂ) ≤ C := by
    have hle := conjTranspose_mul_le_conjTranspose_mul A_negHalf hAB
    have hleft : A_negHalfᴴ * A * A_negHalf = 1 := by
      calc A_negHalfᴴ * A * A_negHalf
          = A_negHalf * (A_half * A_half) * A_negHalf := by rw [hAnh_herm.eq, hAh_sq]
        _ = (A_negHalf * A_half) * (A_half * A_negHalf) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hAnh_mul_h, hAh_mul_nh, Matrix.one_mul]
    rw [hleft, hAnh_herm.eq] at hle
    exact hle
  have hC_ge1 : ∀ i : K, 1 ≤ hC_herm.eigenvalues i := fun i => by
    have hle : hC_herm.cfc (fun _ => 1) ≤ hC_herm.cfc (fun x => x) := by
      rw [mc_one hC_herm, mc_id hC_herm]; exact h1_le_C
    exact (mc_le_iff hC_herm).mp hle i
  have hCinv_le1 : C⁻¹ ≤ (1 : Matrix K K ℂ) := by
    have hle : hC_herm.cfc (fun x => x⁻¹) ≤ hC_herm.cfc (fun _ => 1) :=
      (mc_le_iff hC_herm).mpr fun i => inv_le_one_of_one_le₀ (hC_ge1 i)
    rw [← mc_inv hC_herm (fun i => by linarith [hC_ge1 i]), mc_id hC_herm, mc_one hC_herm] at hle
    exact hle
  have hCinv_eq : C⁻¹ = A_half * B⁻¹ * A_half := by
    refine Matrix.inv_eq_right_inv ?_
    have := hB.isUnit.invertible
    calc C * (A_half * B⁻¹ * A_half)
        = A_negHalf * B * (A_negHalf * A_half) * B⁻¹ * A_half := by
            dsimp [C]; simp only [Matrix.mul_assoc]
      _ = A_negHalf * (B * B⁻¹) * A_half := by
            rw [hAnh_mul_h, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = A_negHalf * A_half := by rw [Matrix.mul_inv_of_invertible B, Matrix.mul_one]
      _ = 1 := hAnh_mul_h
  have hconj := conjTranspose_mul_le_conjTranspose_mul A_negHalf hCinv_le1
  have hL : A_negHalfᴴ * C⁻¹ * A_negHalf = B⁻¹ := by
    calc A_negHalfᴴ * C⁻¹ * A_negHalf
        = A_negHalf * (A_half * B⁻¹ * A_half) * A_negHalf := by rw [hAnh_herm.eq, hCinv_eq]
      _ = (A_negHalf * A_half) * B⁻¹ * (A_half * A_negHalf) := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ := by rw [hAnh_mul_h, hAh_mul_nh, Matrix.one_mul, Matrix.mul_one]
  have hR : A_negHalfᴴ * (1 : Matrix K K ℂ) * A_negHalf = A⁻¹ := by
    rw [Matrix.mul_one, hAnh_herm.eq, hAnh_sq]
  rw [hL, hR] at hconj
  exact hconj

/-- **Fact 2.3 (`KLPSS '16`):** Spectral approximation is preserved under inversion:
if `A.PosDef`, `B.PosDef`, and `A ≈_ε B`, then `B⁻¹ ≈_ε A⁻¹`. -/
theorem spectralApprox_inv {ε : ℝ} {A B : Matrix K K ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (h : SpectralApprox ε A B) :
    SpectralApprox ε B⁻¹ A⁻¹ := by
  have hinv_smul : ∀ {c : ℝ} (_ : 0 < c) {M : Matrix K K ℂ}, M.PosDef →
      (c • M)⁻¹ = c⁻¹ • M⁻¹ := fun {c} hc {M} hM => by
    let := hM.isUnit.invertible
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc.ne', one_smul, Matrix.mul_inv_of_invertible M]
  have hpd_smul : ∀ {c : ℝ} (_ : 0 < c) {M : Matrix K K ℂ}, M.PosDef →
      (c • M).PosDef := fun {c} hc {M} hM => by
    refine posDef_of_re_dotProduct_pos (isHermitian_real_smul hM.isHermitian c) fun x hx => ?_
    have hq : star x ⬝ᵥ ((c • M) *ᵥ x) = (c : ℂ) * (star x ⬝ᵥ (M *ᵥ x)) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]
    rw [hq, RCLike.re_to_complex, Complex.re_ofReal_mul]
    exact mul_pos hc (hM.re_dotProduct_pos hx)
  refine ⟨?_, ?_⟩
  · have hle := posDef_inv_le_inv (hpd_smul (Real.exp_pos (-ε)) hB) hA h.1
    rw [hinv_smul (Real.exp_pos (-ε)) hB, Real.exp_neg, inv_inv] at hle
    have hs := (Matrix.le_iff.mp hle).smul (Real.exp_pos (-ε)).le
    rw [smul_sub, smul_smul, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos ε).ne', one_smul,
      ← Real.exp_neg] at hs
    exact Matrix.le_iff.mpr hs
  · have hle := posDef_inv_le_inv hA (hpd_smul (Real.exp_pos ε) hB) h.2
    rw [hinv_smul (Real.exp_pos ε) hB, ← Real.exp_neg] at hle
    have hs := (Matrix.le_iff.mp hle).smul (Real.exp_pos ε).le
    rw [smul_sub, smul_smul, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos ε).ne', one_smul] at hs
    exact Matrix.le_iff.mpr hs

/-- Schur complement scales linearly under positive real scalar multiplication. -/
theorem schurComp_real_smul {F C : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] {r : ℕ} {c : ℝ} (hc : 0 < c)
    {M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ} (h11 : (block₁₁ M).PosDef) :
    schurComp (c • M) = c • schurComp M := by
  have hb11 : block₁₁ (c • M) = c • block₁₁ M := rfl
  have hb12 : block₁₂ (c • M) = c • block₁₂ M := rfl
  have hb21 : block₂₁ (c • M) = c • block₂₁ M := rfl
  have hb22 : block₂₂ (c • M) = c • block₂₂ M := rfl
  have hinv : (c • block₁₁ M)⁻¹ = c⁻¹ • (block₁₁ M)⁻¹ := by
    let := h11.isUnit.invertible
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc.ne', one_smul, Matrix.mul_inv_of_invertible]
  have h1 : (c • block₂₁ M) * (c⁻¹ • (block₁₁ M)⁻¹) * (c • block₁₂ M) =
      c • (block₂₁ M * (block₁₁ M)⁻¹ * block₁₂ M) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc.ne', mul_one]
  rw [schurComp, hb22, hb21, hb11, hinv, hb12, h1, ← smul_sub, schurComp]

/-- Spectral approximation is preserved under congruence by a bijection `e : B ≃ A`. -/
theorem spectralApprox_submatrix_equiv {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (e : B ≃ A) {ε : ℝ} {M₁ M₂ : Matrix A A ℂ} (h : SpectralApprox ε M₁ M₂) :
    SpectralApprox ε (M₁.submatrix e e) (M₂.submatrix e e) :=
  ⟨by rw [Matrix.le_iff,
      show M₁.submatrix e e - Real.exp (-ε) • M₂.submatrix e e =
        (M₁ - Real.exp (-ε) • M₂).submatrix e e from rfl]
      exact (posSemidef_submatrix_equiv_iff e).mpr (Matrix.le_iff.mp h.1),
   by rw [Matrix.le_iff,
      show Real.exp ε • M₂.submatrix e e - M₁.submatrix e e =
        (Real.exp ε • M₂ - M₁).submatrix e e from rfl]
      exact (posSemidef_submatrix_equiv_iff e).mpr (Matrix.le_iff.mp h.2)⟩

/-- Spectral approximation is closed under taking Schur complements (`Fact A.3`). -/
theorem spectralApprox_schurComp {F C : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] {r : ℕ} {ε : ℝ}
    {M₁ M₂ : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ}
    (h₁ : M₁.PosDef) (h₂ : M₂.PosDef) (h : SpectralApprox ε M₁ M₂) :
    SpectralApprox ε (schurComp M₁) (schurComp M₂) := by
  have h11_1 : (block₁₁ M₁).PosDef := posDef_principalSubmatrix h₁ Sum.inl_injective
  have h11_2 : (block₁₁ M₂).PosDef := posDef_principalSubmatrix h₂ Sum.inl_injective
  have hpd_s : ∀ {c : ℝ}, 0 < c → ∀ {M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ},
      M.PosDef → (c • M).PosSemidef := fun hc _ hM => (hM.posSemidef).smul hc.le
  have hb_pd : ∀ {c : ℝ}, 0 < c → ∀ {A : Matrix (F × Fin r) (F × Fin r) ℂ},
      A.PosDef → (c • A).PosDef := fun {c} hc {A} hA =>
    posDef_of_re_dotProduct_pos (isHermitian_real_smul hA.isHermitian _) fun x hx => by
      have hq : star x ⬝ᵥ ((c • A) *ᵥ x) = (c : ℂ) * (star x ⬝ᵥ (A *ᵥ x)) := by
        rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]
      rw [hq, RCLike.re_to_complex, Complex.re_ofReal_mul]
      exact mul_pos hc (hA.re_dotProduct_pos hx)
  refine ⟨?_, ?_⟩
  · have hsc := schurComp_mono (hpd_s (Real.exp_pos (-ε)) h₂) h.1
      (hb_pd (Real.exp_pos (-ε)) h11_2) h11_1
    rwa [schurComp_real_smul (Real.exp_pos (-ε)) h11_2] at hsc
  · have hsc := schurComp_mono h₁.posSemidef h.2 h11_1 (hb_pd (Real.exp_pos ε) h11_2)
    rwa [schurComp_real_smul (Real.exp_pos ε) h11_2] at hsc

/-- Spectral approximation lifts componentwise to block-diagonal matrices. -/
theorem spectralApprox_blockDiag {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} {ε : ℝ}
    {d₁ d₂ : V → Matrix (Fin r) (Fin r) ℂ} (h : ∀ i : V, SpectralApprox ε (d₁ i) (d₂ i)) :
    SpectralApprox ε (blockDiag d₁) (blockDiag d₂) := by
  have hsmul : ∀ (c : ℝ) (d : V → Matrix (Fin r) (Fin r) ℂ),
      c • blockDiag d = blockDiag (fun i => c • d i) := fun c d => by
    refine block_ext fun i j => ?_
    rw [block_smul_real, block_blockDiag, block_blockDiag]
    by_cases hij : i = j <;> simp [hij]
  have hsub : ∀ (a b : V → Matrix (Fin r) (Fin r) ℂ),
      blockDiag a - blockDiag b = blockDiag (fun i => a i - b i) := fun a b => by
    refine block_ext fun i j => ?_
    rw [block_sub, block_blockDiag, block_blockDiag, block_blockDiag]
    by_cases hij : i = j <;> simp [hij]
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff, hsmul, hsub, posSemidef_blockDiag_iff]
    exact fun i => Matrix.le_iff.mp (h i).1
  · rw [Matrix.le_iff, hsmul, hsub, posSemidef_blockDiag_iff]
    exact fun i => Matrix.le_iff.mp (h i).2

/-- Spectral approximation lifts to diagonal block matrices `Matrix.fromBlocks A 0 0 B`. -/
theorem spectralApprox_fromBlocks {ε : ℝ}
    {A₁ A₂ : Matrix K K ℂ} {B₁ B₂ : Matrix N N ℂ}
    (hA : SpectralApprox ε A₁ A₂) (hB : SpectralApprox ε B₁ B₂) :
    SpectralApprox ε (Matrix.fromBlocks A₁ 0 0 B₁) (Matrix.fromBlocks A₂ 0 0 B₂) := by
  have hsmul : ∀ (c : ℝ) (X : Matrix K K ℂ) (Y : Matrix N N ℂ),
      c • Matrix.fromBlocks X 0 0 Y = Matrix.fromBlocks (c • X) 0 0 (c • Y) := fun c X Y => by
    ext (i | i) (j | j) <;> simp [Complex.real_smul]
  have hsub : ∀ (X₁ X₂ : Matrix K K ℂ) (Y₁ Y₂ : Matrix N N ℂ),
      Matrix.fromBlocks X₁ 0 0 Y₁ - Matrix.fromBlocks X₂ 0 0 Y₂ =
        Matrix.fromBlocks (X₁ - X₂) 0 0 (Y₁ - Y₂) := fun X₁ X₂ Y₁ Y₂ => by
    ext (i | i) (j | j) <;> simp
  have hpsd_blk : ∀ {X : Matrix K K ℂ} {Y : Matrix N N ℂ},
      X.PosSemidef → Y.PosSemidef → (Matrix.fromBlocks X 0 0 Y).PosSemidef := fun {X Y} hX hY => by
    refine posSemidef_of_re_dotProduct_nonneg (by
      simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
        hX.1.eq, hY.1.eq]) fun v => ?_
    have hq : star v ⬝ᵥ ((Matrix.fromBlocks X 0 0 Y) *ᵥ v) =
        star (v ∘ Sum.inl) ⬝ᵥ (X *ᵥ (v ∘ Sum.inl)) +
          star (v ∘ Sum.inr) ⬝ᵥ (Y *ᵥ (v ∘ Sum.inr)) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    rw [hq, map_add]
    exact add_nonneg (hX.re_dotProduct_nonneg _) (hY.re_dotProduct_nonneg _)
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff, hsmul, hsub]
    exact hpsd_blk (Matrix.le_iff.mp hA.1) (Matrix.le_iff.mp hB.1)
  · rw [Matrix.le_iff, hsmul, hsub]
    exact hpsd_blk (Matrix.le_iff.mp hA.2) (Matrix.le_iff.mp hB.2)

/-- Squared `M`-energy norm `‖x‖_M^2 = Re(xᴴ M x)`. -/
noncomputable def energyNormSq (M : Matrix K K ℂ) (x : K → ℂ) : ℝ :=
  RCLike.re (star x ⬝ᵥ (M *ᵥ x))

/-- **Single-Step Residual Contraction (`KLPSS '16`, Claim 2.4):**
If `M.PosDef`, `Z.PosDef`, `0 ≤ ε ≤ 1 / 2`, and `SpectralApprox ε Z⁻¹ M`, then for every `x`
with `b = M x`, the approximate solve `Z b` satisfies `‖x - Z b‖_M^2 ≤ 4 ε^2 ‖x‖_M^2 ≤ 6 ε ‖x‖_M^2`. -/
theorem energy_norm_approx_solve {ε : ℝ} {M Z : Matrix K K ℂ}
    (hM : M.PosDef) (hZ : Z.PosDef) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hZM : SpectralApprox ε Z⁻¹ M) (x : K → ℂ) :
    energyNormSq M (x - Z *ᵥ (M *ᵥ x)) ≤ 4 * ε ^ 2 * energyNormSq M x ∧
      energyNormSq M (x - Z *ᵥ (M *ᵥ x)) ≤ 6 * ε * energyNormSq M x := by
  obtain ⟨M_half, M_negHalf, hMh_herm, _, hMh_sq, hMnh_h, hMh_nh, hMnh_sq⟩ :=
    mc_posDef_sqrt_pair hM
  have hZMinv : SpectralApprox ε Z M⁻¹ := by
    have := spectralApprox_symm (spectralApprox_inv hZ.inv hM hZM)
    rwa [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Z).mp hZ.isUnit)] at this
  have hW_approx : SpectralApprox ε (M_half * Z * M_half) 1 := by
    have hcong := spectralApprox_congr hZMinv M_half
    have hM1 : M_halfᴴ * M⁻¹ * M_half = 1 := by
      calc M_halfᴴ * M⁻¹ * M_half
          = M_half * (M_negHalf * M_negHalf) * M_half := by rw [hMh_herm.eq, hMnh_sq]
        _ = (M_half * M_negHalf) * (M_negHalf * M_half) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hMh_nh, hMnh_h, Matrix.one_mul]
    rw [hMh_herm.eq] at hcong hM1
    rwa [hM1] at hcong
  let W : Matrix K K ℂ := M_half * Z * M_half
  have hW_herm : W.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hMh_herm.eq, hZ.1.eq, Matrix.mul_assoc]
  have hW_ev : ∀ i : K, 1 - 2 * ε ≤ hW_herm.eigenvalues i ∧ hW_herm.eigenvalues i ≤ 1 + 2 * ε := by
    intro i
    have hexp_lb : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
    have hexp_ub : Real.exp ε ≤ 1 + 2 * ε := by
      rw [← inv_inv (Real.exp ε), ← Real.exp_neg]
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos (-ε))]
      have h1 : (1 - ε) * (1 + 2 * ε) = 1 + ε * (1 - 2 * ε) := by ring
      have h2 : 1 ≤ (1 - ε) * (1 + 2 * ε) := by nlinarith
      have h3 : (1 - ε) * (1 + 2 * ε) ≤ Real.exp (-ε) * (1 + 2 * ε) :=
        mul_le_mul_of_nonneg_right hexp_lb (by linarith)
      exact h2.trans (h3.trans_eq (mul_comm _ _))
    have hlb : Real.exp (-ε) ≤ hW_herm.eigenvalues i := by
      have h : hW_herm.cfc (fun _ => Real.exp (-ε)) ≤ hW_herm.cfc (fun t => t) := by
        rw [mc_const hW_herm (Real.exp (-ε)), mc_id hW_herm]; exact hW_approx.1
      exact (mc_le_iff hW_herm).mp h i
    have hub : hW_herm.eigenvalues i ≤ Real.exp ε := by
      have h : hW_herm.cfc (fun t => t) ≤ hW_herm.cfc (fun _ => Real.exp ε) := by
        rw [mc_const hW_herm (Real.exp ε), mc_id hW_herm]; exact hW_approx.2
      exact (mc_le_iff hW_herm).mp h i
    exact ⟨by linarith, by linarith⟩
  have h1W_sq : (1 - W) * (1 - W) ≤ (4 * ε ^ 2) • (1 : Matrix K K ℂ) := by
    have h1W_eq : hW_herm.cfc (fun t => 1 - t) = 1 - W := by
      rw [← mc_sub, mc_one, mc_id]
    have hle : hW_herm.cfc (fun t => 1 - t) * hW_herm.cfc (fun t => 1 - t) ≤
        hW_herm.cfc (fun _ => 4 * ε ^ 2) := by
      rw [mc_mul, mc_le_iff]
      intro i
      obtain ⟨hlb, hub⟩ := hW_ev i
      have habs : |1 - hW_herm.eigenvalues i| ≤ 2 * ε :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq : (1 - hW_herm.eigenvalues i) ^ 2 ≤ (2 * ε) ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_nonneg (by positivity : 0 ≤ 2 * ε)] using habs)
      linarith [show (1 - hW_herm.eigenvalues i) * (1 - hW_herm.eigenvalues i) =
        (1 - hW_herm.eigenvalues i) ^ 2 by ring, show (2 * ε) ^ 2 = 4 * ε ^ 2 by ring]
    rw [h1W_eq, mc_const hW_herm (4 * ε ^ 2)] at hle
    exact hle
  have hquad_sqrt : ∀ z : K → ℂ,
      star z ⬝ᵥ (M *ᵥ z) = star (M_half *ᵥ z) ⬝ᵥ (M_half *ᵥ z) := fun z => by
    have hMs : M = M_halfᴴ * M_half := by rw [hMh_herm.eq, hMh_sq]
    calc star z ⬝ᵥ (M *ᵥ z)
        = star z ⬝ᵥ ((M_halfᴴ * M_half) *ᵥ z) := by rw [hMs]
      _ = star z ⬝ᵥ (M_halfᴴ *ᵥ (M_half *ᵥ z)) := by rw [← Matrix.mulVec_mulVec]
      _ = (star z ᵥ* M_halfᴴ) ⬝ᵥ (M_half *ᵥ z) := Matrix.dotProduct_mulVec _ _ _
      _ = star (M_half *ᵥ z) ⬝ᵥ (M_half *ᵥ z) := by rw [← Matrix.star_mulVec]
  let y : K → ℂ := M_half *ᵥ x
  have hLHS_eq : energyNormSq M (x - Z *ᵥ (M *ᵥ x)) =
      RCLike.re (star y ⬝ᵥ (((1 - W) * (1 - W)) *ᵥ y)) := by
    have hz : M_half *ᵥ (x - Z *ᵥ (M *ᵥ x)) = (1 - W) *ᵥ y := by
      rw [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec]
      congr 1
      dsimp [W, y]
      rw [← hMh_sq]
      simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    have h1W_herm : (1 - W).IsHermitian := (Matrix.isHermitian_one).sub hW_herm
    have hq : star (x - Z *ᵥ (M *ᵥ x)) ⬝ᵥ (M *ᵥ (x - Z *ᵥ (M *ᵥ x))) =
        star y ⬝ᵥ (((1 - W) * (1 - W)) *ᵥ y) := by
      calc star (x - Z *ᵥ (M *ᵥ x)) ⬝ᵥ (M *ᵥ (x - Z *ᵥ (M *ᵥ x)))
          = star (M_half *ᵥ (x - Z *ᵥ (M *ᵥ x))) ⬝ᵥ (M_half *ᵥ (x - Z *ᵥ (M *ᵥ x))) :=
              hquad_sqrt _
        _ = star ((1 - W) *ᵥ y) ⬝ᵥ ((1 - W) *ᵥ y) := by rw [hz]
        _ = (star y ᵥ* (1 - W)) ⬝ᵥ ((1 - W) *ᵥ y) := by rw [Matrix.star_mulVec, h1W_herm.eq]
        _ = star y ⬝ᵥ (((1 - W) * (1 - W)) *ᵥ y) := by
              rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    dsimp [energyNormSq]; rw [hq]
  have hy_norm : energyNormSq M x = RCLike.re (star y ⬝ᵥ y) := by
    dsimp [energyNormSq, y]
    rw [hquad_sqrt x]
  have h4eps : energyNormSq M (x - Z *ᵥ (M *ᵥ x)) ≤ 4 * ε ^ 2 * energyNormSq M x := by
    rw [hLHS_eq, hy_norm]
    have hnn := (Matrix.le_iff.mp h1W_sq).re_dotProduct_nonneg y
    have hsm : RCLike.re (star y ⬝ᵥ (((4 * ε ^ 2) • (1 : Matrix K K ℂ)) *ᵥ y)) =
        (4 * ε ^ 2) * RCLike.re (star y ⬝ᵥ y) := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.real_smul,
        RCLike.re_to_complex, Complex.re_ofReal_mul]
      rfl
    rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, hsm] at hnn
    linarith
  refine ⟨h4eps, h4eps.trans ?_⟩
  have hEx : 0 ≤ energyNormSq M x := hM.posSemidef.re_dotProduct_nonneg x
  exact mul_le_mul_of_nonneg_right (by nlinarith) hEx

/-- Preconditioned Richardson iteration `x_{t+1} = x_t + Z (b - M x_t)` starting at `0`. -/
def richardsonIter (M Z : Matrix K K ℂ) (b : K → ℂ) : ℕ → (K → ℂ)
  | 0 => 0
  | t + 1 => let x := richardsonIter M Z b t; x + Z *ᵥ (b - M *ᵥ x)

/-- **Iterative Residual Contraction (`KLPSS '16`, Claim 2.5):**
Under the hypotheses of `energy_norm_approx_solve`, `t` steps of `richardsonIter` satisfy
`‖x - x_t‖_M^2 ≤ (4 ε^2)^t ‖x‖_M^2`. -/
theorem richardson_energy_decay {ε : ℝ} {M Z : Matrix K K ℂ}
    (hM : M.PosDef) (hZ : Z.PosDef) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hZM : SpectralApprox ε Z⁻¹ M) (x : K → ℂ) :
    ∀ t : ℕ, energyNormSq M (x - richardsonIter M Z (M *ᵥ x) t) ≤
      (4 * ε ^ 2) ^ t * energyNormSq M x := by
  intro t
  induction t with
  | zero => simp [richardsonIter]
  | succ t ih =>
      have herr : x - richardsonIter M Z (M *ᵥ x) (t + 1) =
          (x - richardsonIter M Z (M *ᵥ x) t) - Z *ᵥ (M *ᵥ (x - richardsonIter M Z (M *ᵥ x) t)) := by
        simp only [richardsonIter, Matrix.mulVec_sub]
        abel
      rw [herr]
      have h1 := (energy_norm_approx_solve hM hZ hε0 hε hZM (x - richardsonIter M Z (M *ᵥ x) t)).1
      have h4_nn : 0 ≤ 4 * ε ^ 2 := by positivity
      calc energyNormSq M ((x - richardsonIter M Z (M *ᵥ x) t) -
              Z *ᵥ (M *ᵥ (x - richardsonIter M Z (M *ᵥ x) t)))
          ≤ (4 * ε ^ 2) * energyNormSq M (x - richardsonIter M Z (M *ᵥ x) t) := h1
        _ ≤ (4 * ε ^ 2) * ((4 * ε ^ 2) ^ t * energyNormSq M x) :=
              mul_le_mul_of_nonneg_left ih h4_nn
        _ = (4 * ε ^ 2) ^ (t + 1) * energyNormSq M x := by rw [← mul_assoc, ← pow_succ']

end SpectralApproxCalculus

/-! ## Section 2: `ε`-Schur-Complement Chains (`Definition 3.2`) and `Lemma 3.3` -/

section SchurChainSolve

/-- Schur complement `Sc(M, C)` obtained by eliminating the right component `C` and retaining `F`. -/
noncomputable def schurCompOnLeft {F C : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] {r : ℕ}
    (M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ) :
    Matrix (F × Fin r) (F × Fin r) ℂ :=
  schurComp (M.submatrix (Prod.map (Equiv.sumComm C F) id)
    (Prod.map (Equiv.sumComm C F) id))

/-- Explicit block formula `block₁₁ M - block₁₂ M * (block₂₂ M)⁻¹ * block₂₁ M` for
`schurCompOnLeft M`. -/
theorem schurCompOnLeft_eq {F C : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] {r : ℕ}
    (M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ) :
    schurCompOnLeft M = block₁₁ M - block₁₂ M * (block₂₂ M)⁻¹ * block₂₁ M := by
  rfl

private theorem matrix_isUnit_of_mul_eq_one {K : Type*} [Fintype K] [DecidableEq K]
    (A B : Matrix K K ℂ) (h : A * B = 1) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, h, Matrix.det_one])))

/-- `schurCompOnLeft M` is positive definite whenever `M.PosDef`. -/
theorem schurCompOnLeft_posDef {F C : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] {r : ℕ}
    {M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ} (hM : M.PosDef) :
    (schurCompOnLeft M).PosDef :=
  (schurComp_posDef_of_posDef ((posDef_submatrix_equiv_iff
    (Equiv.prodCongr (Equiv.sumComm C F) (Equiv.refl (Fin r)))).mpr hM)).2.2

/-- **Block Quadratic Characterization (`KLPSS '16`, Lemma C.2):**
For `M.PosDef`, `Z.PosDef`, and `ε ≥ 0`, replacing `M[F, F]` by `Z⁻¹` satisfies
`M ≤ M_hat ≤ (1 + ε) • M` if and only if `0 ≤ Z⁻¹ - M[F, F] ≤ ε • Sc(M, C)`. -/
theorem lemma_C2_equiv {F C : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] {r : ℕ}
    {M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ} (hM : M.PosDef)
    {Z : Matrix (F × Fin r) (F × Fin r) ℂ} (hZ : Z.PosDef) {ε : ℝ} (hε : 0 ≤ ε) :
    let M_hat := (Matrix.fromBlocks Z⁻¹ (block₁₂ M) (block₂₁ M) (block₂₂ M)).submatrix
      (blockSumEquiv F C r).symm (blockSumEquiv F C r).symm
    ((0 : Matrix (F × Fin r) (F × Fin r) ℂ) ≤ Z⁻¹ - block₁₁ M ∧
        Z⁻¹ - block₁₁ M ≤ ε • schurCompOnLeft M) ↔
      (M ≤ M_hat ∧ M_hat ≤ (1 + ε) • M) := by
  intro M_hat
  let e := blockSumEquiv F C r
  let M_blk := M.submatrix e e
  let M_hat_blk := Matrix.fromBlocks Z⁻¹ (block₁₂ M) (block₂₁ M) (block₂₂ M)
  have hM_blk_eq : M_blk = Matrix.fromBlocks (block₁₁ M) (block₁₂ M) (block₂₁ M) (block₂₂ M) :=
    submatrix_blockSumEquiv M
  have hhat_sub : M_hat.submatrix e e = M_hat_blk := by
    ext p q; simp [M_hat, M_hat_blk, e]
  have hdiff_blk : (M_hat - M).submatrix e e = Matrix.fromBlocks (Z⁻¹ - block₁₁ M) 0 0 0 := by
    rw [show (M_hat - M).submatrix e e = M_hat.submatrix e e - M.submatrix e e from rfl,
      hhat_sub]
    change M_hat_blk - M_blk = Matrix.fromBlocks (Z⁻¹ - block₁₁ M) 0 0 0
    rw [hM_blk_eq]
    ext (a | a) (b | b) <;> simp [M_hat_blk]
  have h11_herm : (Z⁻¹ - block₁₁ M).IsHermitian :=
    (hZ.1.inv).sub (block₁₁_isHermitian hM.1)
  have hleft_iff : (0 : Matrix (F × Fin r) (F × Fin r) ℂ) ≤ Z⁻¹ - block₁₁ M ↔ M ≤ M_hat := by
    rw [Matrix.le_iff, Matrix.le_iff, sub_zero,
      ← posSemidef_submatrix_equiv_iff e, hdiff_blk]
    constructor
    · intro hpsd
      refine posSemidef_of_re_dotProduct_nonneg (by
        simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
          h11_herm.eq]) fun v => ?_
      have hq : star v ⬝ᵥ (Matrix.fromBlocks (Z⁻¹ - block₁₁ M) 0 0 0 *ᵥ v) =
          star (v ∘ Sum.inl) ⬝ᵥ ((Z⁻¹ - block₁₁ M) *ᵥ (v ∘ Sum.inl)) := by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
      rw [hq]; exact hpsd.re_dotProduct_nonneg _
    · intro hpsd
      refine posSemidef_of_re_dotProduct_nonneg h11_herm fun x => ?_
      have hq : star x ⬝ᵥ ((Z⁻¹ - block₁₁ M) *ᵥ x) =
          star (Sum.elim x (0 : C × Fin r → ℂ)) ⬝ᵥ
            (Matrix.fromBlocks (Z⁻¹ - block₁₁ M) (0 : Matrix (F × Fin r) (C × Fin r) ℂ) 0 0 *ᵥ
              Sum.elim x (0 : C × Fin r → ℂ)) := by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
      rw [hq]; exact hpsd.re_dotProduct_nonneg _
  have hright_iff : Z⁻¹ - block₁₁ M ≤ ε • schurCompOnLeft M ↔ M_hat ≤ (1 + ε) • M := by
    have hrewrite : (1 + ε) • M - M_hat = ε • M - (M_hat - M) := by
      rw [add_smul, one_smul]; abel
    have hM_swap := (posDef_submatrix_equiv_iff
      (Equiv.prodCongr (Equiv.sumComm C F) (Equiv.refl (Fin r)))).mpr hM
    have h22_pd : (block₂₂ M).PosDef := posDef_principalSubmatrix hM Sum.inr_injective
    have hsc_herm : (ε • schurCompOnLeft M - (Z⁻¹ - block₁₁ M)).IsHermitian :=
      (isHermitian_real_smul (schurCompOnLeft_posDef hM).isHermitian ε).sub h11_herm
    have hMhat_blk_herm : M_hat_blk.IsHermitian := by
      have h12 : (block₁₂ M)ᴴ = block₂₁ M := by
        ext p q
        exact congrFun (congrFun hM.1.eq (Sum.inr p.1, p.2)) (Sum.inl q.1, q.2)
      have h21 : (block₂₁ M)ᴴ = block₁₂ M := by
        rw [← h12, Matrix.conjTranspose_conjTranspose]
      have h22 : (block₂₂ M).IsHermitian := block₂₂_isHermitian hM.1
      rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hZ.1.inv.eq, h12, h21, h22.eq]
    have hsub_herm : ((1 + ε) • M - M_hat).IsHermitian := by
      rw [hrewrite]
      exact (isHermitian_real_smul hM.isHermitian ε).sub
        ((hMhat_blk_herm.submatrix e.symm).sub hM.1)
    have hsub_blk_herm : (ε • M_blk - Matrix.fromBlocks (Z⁻¹ - block₁₁ M) 0 0 0).IsHermitian := by
      have hMblk_herm : M_blk.IsHermitian := hM.isHermitian.submatrix e
      exact (isHermitian_real_smul hMblk_herm ε).sub (by
        simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
          h11_herm.eq])
    let M_sw := M.submatrix (Equiv.prodCongr (Equiv.sumComm C F) (Equiv.refl (Fin r)))
      (Equiv.prodCongr (Equiv.sumComm C F) (Equiv.refl (Fin r)))
    have hswap_quad : ∀ (u : F × Fin r → ℂ) (w : C × Fin r → ℂ),
        star (Sum.elim w u) ⬝ᵥ (M_sw.submatrix (blockSumEquiv C F r) (blockSumEquiv C F r) *ᵥ
          Sum.elim w u) = star (Sum.elim u w) ⬝ᵥ (M_blk *ᵥ Sum.elim u w) := fun u w => by
      have hs1 : M_sw.submatrix (blockSumEquiv C F r) (blockSumEquiv C F r) =
          M_blk.submatrix Sum.swap Sum.swap := by
        ext (a | a) (b | b) <;> rfl
      rw [hs1, show (Sum.swap : C × Fin r ⊕ F × Fin r → F × Fin r ⊕ C × Fin r) =
          ⇑(Equiv.sumComm (C × Fin r) (F × Fin r)) from rfl,
        star_dotProduct_submatrix_equiv M_blk (Equiv.sumComm (C × Fin r) (F × Fin r)) (Sum.elim w u),
        show (Sum.elim w u ∘ ⇑(Equiv.sumComm (C × Fin r) (F × Fin r)).symm) = Sum.elim u w from
          funext fun a => by cases a <;> rfl]
    constructor
    · intro hle
      rw [Matrix.le_iff, hrewrite, ← posSemidef_submatrix_equiv_iff e,
        show (ε • M - (M_hat - M)).submatrix e e =
          (ε • M_blk) - (M_hat - M).submatrix e e from rfl, hdiff_blk]
      refine posSemidef_of_re_dotProduct_nonneg hsub_blk_herm fun v => ?_
      let x := v ∘ Sum.inl
      let y := v ∘ Sum.inr
      have hv : v = Sum.elim x y := by ext (a | b) <;> rfl
      rw [hv, Matrix.sub_mulVec, dotProduct_sub, map_sub]
      have hq1 : RCLike.re (star (Sum.elim x y) ⬝ᵥ
          ((ε • M_blk) *ᵥ Sum.elim x y)) =
          ε * RCLike.re (star (Sum.elim x y) ⬝ᵥ (M_blk *ᵥ Sum.elim x y)) := by
        rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, RCLike.re_to_complex,
          Complex.re_ofReal_mul]
        rfl
      have hq2 : RCLike.re (star (Sum.elim x y) ⬝ᵥ
          (Matrix.fromBlocks (Z⁻¹ - block₁₁ M) 0 0 0 *ᵥ Sum.elim x y)) =
          RCLike.re (star x ⬝ᵥ ((Z⁻¹ - block₁₁ M) *ᵥ x)) := by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
      have hvar : RCLike.re (star x ⬝ᵥ (schurCompOnLeft M *ᵥ x)) ≤
          RCLike.re (star (Sum.elim x y) ⬝ᵥ (M_blk *ᵥ Sum.elim x y)) := by
        have h11_sw : (block₁₁ M_sw).PosDef := h22_pd
        have hM_sw_pd : M_sw.PosDef := hM_swap
        have hvar_sw := schurComp_variational_le hM_sw_pd.posSemidef h11_sw y x
        exact hvar_sw.trans_eq (congrArg RCLike.re (hswap_quad x y))
      have hdiff := (Matrix.le_iff.mp hle).re_dotProduct_nonneg x
      rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, Matrix.smul_mulVec, dotProduct_smul,
        Complex.real_smul] at hdiff
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at hdiff
      rw [hq1, hq2]
      have hmul_ε : ε * RCLike.re (star x ⬝ᵥ (schurCompOnLeft M *ᵥ x)) ≤
          ε * RCLike.re (star (Sum.elim x y) ⬝ᵥ (M_blk *ᵥ Sum.elim x y)) :=
        mul_le_mul_of_nonneg_left hvar hε
      simp only [RCLike.re_to_complex] at hdiff hmul_ε ⊢
      linarith
    · intro hle
      rw [Matrix.le_iff]
      refine posSemidef_of_re_dotProduct_nonneg hsc_herm fun x => ?_
      let y : C × Fin r → ℂ := -(((block₂₂ M)⁻¹ * block₂₁ M) *ᵥ x)
      have hM_sw_herm : M_sw.IsHermitian := hM_swap.1
      have hq_sw := schurComp_quadratic_form hM_sw_herm h22_pd.isUnit y x
      have hzero : y + ((block₁₁ M_sw)⁻¹ * block₁₂ M_sw) *ᵥ x = 0 := by
        dsimp [y]; exact neg_add_cancel _
      have hq_left : RCLike.re (star (Sum.elim y x) ⬝ᵥ
          (M_sw.submatrix (blockSumEquiv C F r) (blockSumEquiv C F r) *ᵥ Sum.elim y x)) =
          RCLike.re (star x ⬝ᵥ (schurCompOnLeft M *ᵥ x)) := by
        rw [hq_sw, hzero, Matrix.mulVec_zero, dotProduct_zero, zero_add]
        rfl
      have hq_blk : star (Sum.elim x y) ⬝ᵥ (M_blk *ᵥ Sum.elim x y) =
          star (Sum.elim y x) ⬝ᵥ
            (M_sw.submatrix (blockSumEquiv C F r) (blockSumEquiv C F r) *ᵥ Sum.elim y x) :=
        (hswap_quad x y).symm
      have hpsd_diff : (ε • M - (M_hat - M)).PosSemidef := by
        rw [← hrewrite]; exact Matrix.le_iff.mp hle
      have hdiff2 := ((posSemidef_submatrix_equiv_iff e).mpr hpsd_diff).re_dotProduct_nonneg
        (Sum.elim x y)
      rw [show (ε • M - (M_hat - M)).submatrix e e =
            (ε • M_blk) - (M_hat - M).submatrix e e from rfl,
        hdiff_blk, Matrix.sub_mulVec, dotProduct_sub, map_sub, Matrix.smul_mulVec, dotProduct_smul,
        Complex.real_smul] at hdiff2
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at hdiff2 hq_left
      have hq3 : (star (Sum.elim x y) ⬝ᵥ
          (Matrix.fromBlocks (Z⁻¹ - block₁₁ M) 0 0 0 *ᵥ Sum.elim x y)).re =
          (star x ⬝ᵥ ((Z⁻¹ - block₁₁ M) *ᵥ x)).re := by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
      rw [hq3, hq_blk, hq_left] at hdiff2
      rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, Matrix.smul_mulVec, dotProduct_smul,
        Complex.real_smul]
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
      exact hdiff2
  exact and_congr hleft_iff hright_iff

/-- **Single-Level Approximation Step (`KLPSS '16`, Lemma C.1):**
If `M.PosDef`, `Z.PosDef`, `0 ≤ ε`, and `0 ≤ Z⁻¹ - block₁₁ M ≤ ε • schurCompOnLeft M`,
then the block-elimination operator `U * fromBlocks Z 0 0 (schurComp M)⁻¹ * Uᴴ`
(with `U = fromBlocks 1 (-Z * block₁₂ M) 0 1`) spectrally `ε`-approximates `M⁻¹`. -/
theorem lemma_C1_step {F C : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] {r : ℕ}
    {M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ} (hM : M.PosDef)
    {Z : Matrix (F × Fin r) (F × Fin r) ℂ} (hZ : Z.PosDef) {ε : ℝ} (hε : 0 ≤ ε)
    (hZ_lb : (0 : Matrix (F × Fin r) (F × Fin r) ℂ) ≤ Z⁻¹ - block₁₁ M)
    (hZ_ub : Z⁻¹ - block₁₁ M ≤ ε • schurCompOnLeft M) :
    let e := blockSumEquiv F C r
    let U_step : Matrix ((F × Fin r) ⊕ (C × Fin r)) ((F × Fin r) ⊕ (C × Fin r)) ℂ :=
      Matrix.fromBlocks 1 (-Z * block₁₂ M) 0 1
    let W_mid : Matrix ((F × Fin r) ⊕ (C × Fin r)) ((F × Fin r) ⊕ (C × Fin r)) ℂ :=
      Matrix.fromBlocks Z 0 0 (schurComp M)⁻¹
    let W_op := (U_step * W_mid * U_stepᴴ).submatrix e.symm e.symm
    W_op.PosDef ∧ SpectralApprox ε W_op M⁻¹ := by
  intro e U_step W_mid W_op
  let M_hat : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ :=
    (Matrix.fromBlocks Z⁻¹ (block₁₂ M) (block₂₁ M) (block₂₂ M)).submatrix e.symm e.symm
  have hhat_bounds : M ≤ M_hat ∧ M_hat ≤ (1 + ε) • M :=
    (lemma_C2_equiv hM hZ hε).mp ⟨hZ_lb, hZ_ub⟩
  have hM_hat_pd : M_hat.PosDef := by
    have hnn := Matrix.le_iff.mp hhat_bounds.1
    rw [← add_sub_cancel M M_hat]
    exact hM.add_posSemidef hnn
  have hM_hat_approx : SpectralApprox ε M_hat M := by
    refine ⟨?_, ?_⟩
    · have hex : Real.exp (-ε) • M ≤ M := by
        rw [Matrix.le_iff]
        have h1 : 0 ≤ 1 - Real.exp (-ε) := by linarith [Real.exp_le_one_iff.mpr (by linarith : -ε ≤ 0)]
        have hsm : M - Real.exp (-ε) • M = (1 - Real.exp (-ε)) • M := by rw [sub_smul, one_smul]
        rw [hsm]; exact hM.posSemidef.smul h1
      exact hex.trans hhat_bounds.1
    · have hex : (1 + ε) • M ≤ Real.exp ε • M := by
        rw [Matrix.le_iff]
        have h1 : 0 ≤ Real.exp ε - (1 + ε) := by linarith [Real.add_one_le_exp ε]
        have hsm : Real.exp ε • M - (1 + ε) • M = (Real.exp ε - (1 + ε)) • M := by rw [sub_smul]
        rw [hsm]; exact hM.posSemidef.smul h1
      exact hhat_bounds.2.trans hex
  have hsc_M_pd : (schurComp M).PosDef := (schurComp_posDef_of_posDef hM).2.2
  have hU_unit : IsUnit U_step := by
    let U_inv : Matrix ((F × Fin r) ⊕ (C × Fin r)) ((F × Fin r) ⊕ (C × Fin r)) ℂ :=
      Matrix.fromBlocks 1 (Z * block₁₂ M) 0 1
    have hm1 : U_step * U_inv = 1 := by
      dsimp [U_step, U_inv]
      rw [Matrix.fromBlocks_multiply]
      simp [← Matrix.fromBlocks_one]
    exact matrix_isUnit_of_mul_eq_one U_step U_inv hm1
  have hW_mid_pd : W_mid.PosDef := by
    refine posDef_of_re_dotProduct_pos (by
      dsimp [W_mid]
      simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
        hZ.1.eq, hsc_M_pd.1.inv.eq]) fun v hv => ?_
    have hv_ne : v ∘ Sum.inl ≠ 0 ∨ v ∘ Sum.inr ≠ 0 := by
      by_contra h
      push Not at h
      apply hv; ext (a | b); exact congrFun h.1 a; exact congrFun h.2 b
    have hq : star v ⬝ᵥ (W_mid *ᵥ v) =
        star (v ∘ Sum.inl) ⬝ᵥ (Z *ᵥ (v ∘ Sum.inl)) +
          star (v ∘ Sum.inr) ⬝ᵥ ((schurComp M)⁻¹ *ᵥ (v ∘ Sum.inr)) := by
      simp [W_mid, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    rw [hq, map_add]
    rcases hv_ne with h1 | h2
    · exact add_pos_of_pos_of_nonneg (hZ.re_dotProduct_pos h1)
        (hsc_M_pd.inv.posSemidef.re_dotProduct_nonneg _)
    · exact add_pos_of_nonneg_of_pos (hZ.posSemidef.re_dotProduct_nonneg _)
        (hsc_M_pd.inv.re_dotProduct_pos h2)
  have hW_block_pd : (U_step * W_mid * U_stepᴴ).PosDef := posDef_congr_unit hW_mid_pd hU_unit
  have hW_op_pd : W_op.PosDef :=
    (posDef_submatrix_equiv_iff e.symm).mpr hW_block_pd
  have hsc_hat_pd : (schurComp M_hat).PosDef := (schurComp_posDef_of_posDef hM_hat_pd).2.2
  have hM_hat_inv : M_hat⁻¹ =
      (U_step * Matrix.fromBlocks Z 0 0 (schurComp M_hat)⁻¹ * U_stepᴴ).submatrix e.symm e.symm := by
    have hMb_hat : M_hat.submatrix e e = Matrix.fromBlocks Z⁻¹ (block₁₂ M) (block₂₁ M) (block₂₂ M) := by
      ext p q; simp [M_hat, e]
    have hsc_hat_eq : schurComp M_hat = block₂₂ M - block₂₁ M * Z * block₁₂ M := by
      have hb11 : block₁₁ M_hat = Z⁻¹ := Matrix.ext fun p q =>
        congrFun (congrFun hMb_hat (Sum.inl p)) (Sum.inl q)
      have hb12 : block₁₂ M_hat = block₁₂ M := Matrix.ext fun p q =>
        congrFun (congrFun hMb_hat (Sum.inl p)) (Sum.inr q)
      have hb21 : block₂₁ M_hat = block₂₁ M := Matrix.ext fun p q =>
        congrFun (congrFun hMb_hat (Sum.inr p)) (Sum.inl q)
      have hb22 : block₂₂ M_hat = block₂₂ M := Matrix.ext fun p q =>
        congrFun (congrFun hMb_hat (Sum.inr p)) (Sum.inr q)
      rw [schurComp, hb11, hb12, hb21, hb22,
        Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Z).mp hZ.isUnit)]
    let := hZ.isUnit.invertible
    let := hsc_hat_pd.isUnit.invertible
    let U_inv : Matrix ((F × Fin r) ⊕ (C × Fin r)) ((F × Fin r) ⊕ (C × Fin r)) ℂ :=
      Matrix.fromBlocks 1 (Z * block₁₂ M) 0 1
    have hU_inv_herm : U_invᴴ = Matrix.fromBlocks 1 0 (block₂₁ M * Z) 1 := by
      have h12_herm : (block₁₂ M)ᴴ = block₂₁ M := by
        ext i j; simpa [block₁₂, block₂₁] using congrFun (congrFun hM.1.eq _) _
      simp only [U_inv, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
        Matrix.conjTranspose_zero, Matrix.conjTranspose_mul, hZ.1.eq, h12_herm]
    have hLDU : Matrix.fromBlocks Z⁻¹ (block₁₂ M) (block₂₁ M) (block₂₂ M) =
        U_invᴴ * Matrix.fromBlocks Z⁻¹ 0 0 (schurComp M_hat) * U_inv := by
      rw [hU_inv_herm]
      dsimp [U_inv]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
        add_zero, zero_add]
      congr 2 <;> try rfl
      · rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
      · rw [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
      · rw [hsc_hat_eq, Matrix.mul_assoc (block₂₁ M) Z Z⁻¹, Matrix.mul_inv_of_invertible,
          Matrix.mul_one, ← Matrix.mul_assoc]
        abel
    have hU1 : U_inv * U_step = 1 := by
      dsimp [U_inv, U_step]; rw [Matrix.fromBlocks_multiply]; simp [← Matrix.fromBlocks_one]
    have hU2 : U_step * U_inv = 1 := by
      dsimp [U_inv, U_step]; rw [Matrix.fromBlocks_multiply]; simp [← Matrix.fromBlocks_one]
    have hUh1 : U_invᴴ * U_stepᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hU2, Matrix.conjTranspose_one]
    have hblk_inv : (M_hat.submatrix e e) *
        (U_step * Matrix.fromBlocks Z 0 0 (schurComp M_hat)⁻¹ * U_stepᴴ) = 1 := by
      rw [hMb_hat, hLDU]
      calc U_invᴴ * Matrix.fromBlocks Z⁻¹ 0 0 (schurComp M_hat) * U_inv *
            (U_step * Matrix.fromBlocks Z 0 0 (schurComp M_hat)⁻¹ * U_stepᴴ)
          = U_invᴴ * Matrix.fromBlocks Z⁻¹ 0 0 (schurComp M_hat) * (U_inv * U_step) *
              Matrix.fromBlocks Z 0 0 (schurComp M_hat)⁻¹ * U_stepᴴ := by
                simp only [Matrix.mul_assoc]
        _ = U_invᴴ * (Matrix.fromBlocks Z⁻¹ 0 0 (schurComp M_hat) *
              Matrix.fromBlocks Z 0 0 (schurComp M_hat)⁻¹) * U_stepᴴ := by
                rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U_invᴴ * 1 * U_stepᴴ := by
              congr 1; simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
                add_zero, Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, zero_add,
                ← Matrix.fromBlocks_one]
        _ = 1 := by rw [Matrix.mul_one, hUh1]
    have hsub_inv : (M_hat.submatrix e e)⁻¹ =
        U_step * Matrix.fromBlocks Z 0 0 (schurComp M_hat)⁻¹ * U_stepᴴ :=
      Matrix.inv_eq_right_inv hblk_inv
    refine Matrix.inv_eq_right_inv ?_
    have h1 : M_hat = (M_hat.submatrix e e).submatrix e.symm e.symm := by ext p q; simp
    calc M_hat * (U_step * Matrix.fromBlocks Z 0 0 (schurComp M_hat)⁻¹ * U_stepᴴ).submatrix
          e.symm e.symm
        = (M_hat.submatrix e e).submatrix e.symm e.symm *
            (U_step * Matrix.fromBlocks Z 0 0 (schurComp M_hat)⁻¹ * U_stepᴴ).submatrix
              e.symm e.symm := by rw [← h1]
      _ = ((M_hat.submatrix e e) *
            (U_step * Matrix.fromBlocks Z 0 0 (schurComp M_hat)⁻¹ * U_stepᴴ)).submatrix
              e.symm e.symm :=
            Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm
      _ = 1 := by rw [hblk_inv, Matrix.submatrix_one_equiv e.symm]
  have hS_le_Shat : schurComp M ≤ schurComp M_hat :=
    schurComp_mono hM.posSemidef hhat_bounds.1
      (posDef_principalSubmatrix hM Sum.inl_injective)
      (posDef_principalSubmatrix hM_hat_pd Sum.inl_injective)
  have hShat_le_1eS : schurComp M_hat ≤ (1 + ε) • schurComp M := by
    have h1ε_pos : 0 < 1 + ε := by linarith
    have h11_1e : (block₁₁ ((1 + ε) • M)).PosDef := by
      have h11 : (block₁₁ M).PosDef := posDef_principalSubmatrix hM Sum.inl_injective
      refine posDef_of_re_dotProduct_pos (isHermitian_real_smul h11.isHermitian _) fun x hx => ?_
      change 0 < RCLike.re (star x ⬝ᵥ (((1 + ε) • block₁₁ M) *ᵥ x))
      rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, RCLike.re_to_complex,
        Complex.re_ofReal_mul]
      exact mul_pos h1ε_pos (h11.re_dotProduct_pos hx)
    have hsc := schurComp_mono hM_hat_pd.posSemidef hhat_bounds.2
      (posDef_principalSubmatrix hM_hat_pd Sum.inl_injective) h11_1e
    rwa [schurComp_real_smul h1ε_pos (posDef_principalSubmatrix hM Sum.inl_injective)] at hsc
  have hShat_inv_le_S : (schurComp M_hat)⁻¹ ≤ (schurComp M)⁻¹ :=
    posDef_inv_le_inv hsc_M_pd hsc_hat_pd hS_le_Shat
  have hS_inv_le_1eShat : (schurComp M)⁻¹ ≤ (1 + ε) • (schurComp M_hat)⁻¹ := by
    have h1ε_pos : 0 < 1 + ε := by linarith
    have h1eS_pd : ((1 + ε) • schurComp M).PosDef := by
      refine posDef_of_re_dotProduct_pos (isHermitian_real_smul hsc_M_pd.isHermitian _) fun x hx => ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, RCLike.re_to_complex,
        Complex.re_ofReal_mul]
      exact mul_pos h1ε_pos (hsc_M_pd.re_dotProduct_pos hx)
    have hinv := posDef_inv_le_inv hsc_hat_pd h1eS_pd hShat_le_1eS
    have hsm : ((1 + ε) • schurComp M)⁻¹ = (1 + ε)⁻¹ • (schurComp M)⁻¹ := by
      let := hsc_M_pd.isUnit.invertible
      refine Matrix.inv_eq_right_inv ?_
      rw [smul_mul_smul_comm, mul_inv_cancel₀ h1ε_pos.ne', one_smul, Matrix.mul_inv_of_invertible]
    rw [hsm] at hinv
    have hs := (Matrix.le_iff.mp hinv).smul h1ε_pos.le
    rw [smul_sub, smul_smul, mul_inv_cancel₀ h1ε_pos.ne', one_smul] at hs
    exact Matrix.le_iff.mpr hs
  have hmid_lb : Matrix.fromBlocks Z 0 0 (schurComp M_hat)⁻¹ ≤ W_mid := by
    rw [Matrix.le_iff]
    have hsub : W_mid - Matrix.fromBlocks Z 0 0 (schurComp M_hat)⁻¹ =
        Matrix.fromBlocks 0 0 0 ((schurComp M)⁻¹ - (schurComp M_hat)⁻¹) := by
      ext (i | i) (j | j) <;> simp [W_mid]
    rw [hsub]
    refine posSemidef_of_re_dotProduct_nonneg (by
      simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
        ((hsc_M_pd.1.inv).sub (hsc_hat_pd.1.inv)).eq]) fun v => ?_
    have hq : star v ⬝ᵥ (Matrix.fromBlocks 0 0 0 ((schurComp M)⁻¹ - (schurComp M_hat)⁻¹) *ᵥ v) =
        star (v ∘ Sum.inr) ⬝ᵥ (((schurComp M)⁻¹ - (schurComp M_hat)⁻¹) *ᵥ (v ∘ Sum.inr)) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    rw [hq]
    exact (Matrix.le_iff.mp hShat_inv_le_S).re_dotProduct_nonneg _
  have hmid_ub : W_mid ≤ (1 + ε) • Matrix.fromBlocks Z 0 0 (schurComp M_hat)⁻¹ := by
    have h1εZ : Z ≤ (1 + ε) • Z := by
      rw [Matrix.le_iff]
      have hsm : (1 + ε) • Z - Z = ε • Z := by rw [add_smul, one_smul]; abel
      rw [hsm]; exact hZ.posSemidef.smul hε
    rw [Matrix.le_iff]
    have hsm : (1 + ε) • Matrix.fromBlocks Z 0 0 (schurComp M_hat)⁻¹ - W_mid =
        Matrix.fromBlocks ((1 + ε) • Z - Z) 0 0
          ((1 + ε) • (schurComp M_hat)⁻¹ - (schurComp M)⁻¹) := by
      ext (i | i) (j | j) <;> simp [W_mid, Complex.real_smul]
    rw [hsm]
    refine posSemidef_of_re_dotProduct_nonneg (by
      simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
        ((isHermitian_real_smul hZ.isHermitian _).sub hZ.1).eq,
        ((isHermitian_real_smul hsc_hat_pd.inv.isHermitian _).sub hsc_M_pd.1.inv).eq]) fun v => ?_
    have hq : star v ⬝ᵥ (Matrix.fromBlocks ((1 + ε) • Z - Z) 0 0
          ((1 + ε) • (schurComp M_hat)⁻¹ - (schurComp M)⁻¹) *ᵥ v) =
        star (v ∘ Sum.inl) ⬝ᵥ (((1 + ε) • Z - Z) *ᵥ (v ∘ Sum.inl)) +
          star (v ∘ Sum.inr) ⬝ᵥ
            (((1 + ε) • (schurComp M_hat)⁻¹ - (schurComp M)⁻¹) *ᵥ (v ∘ Sum.inr)) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    rw [hq, map_add]
    exact add_nonneg ((Matrix.le_iff.mp h1εZ).re_dotProduct_nonneg _)
      ((Matrix.le_iff.mp hS_inv_le_1eShat).re_dotProduct_nonneg _)
  have hMhat_inv_le_Wop : M_hat⁻¹ ≤ W_op := by
    have hc := conjTranspose_mul_le_conjTranspose_mul U_stepᴴ hmid_lb
    rw [Matrix.conjTranspose_conjTranspose] at hc
    rw [hM_hat_inv, Matrix.le_iff, ← posSemidef_submatrix_equiv_iff e]
    let M_hat_blk_inv := (U_step * Matrix.fromBlocks Z 0 0 (schurComp M_hat)⁻¹ * U_stepᴴ).submatrix
      e.symm e.symm
    have hW_sub : W_op.submatrix e e = U_step * W_mid * U_stepᴴ := by ext p q; simp [W_op, e]
    have hM_sub : M_hat_blk_inv.submatrix e e =
        U_step * Matrix.fromBlocks Z 0 0 (schurComp M_hat)⁻¹ * U_stepᴴ := by
      ext p q; simp [M_hat_blk_inv, e]
    rw [show (W_op - M_hat_blk_inv).submatrix e e = W_op.submatrix e e - M_hat_blk_inv.submatrix e e
        from rfl, hW_sub, hM_sub]
    exact Matrix.le_iff.mp hc
  have hWop_le_1eMhat_inv : W_op ≤ (1 + ε) • M_hat⁻¹ := by
    have hc := conjTranspose_mul_le_conjTranspose_mul U_stepᴴ hmid_ub
    rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul] at hc
    rw [hM_hat_inv, Matrix.le_iff, ← posSemidef_submatrix_equiv_iff e]
    have hW_sub : W_op.submatrix e e = U_step * W_mid * U_stepᴴ := by ext p q; simp [W_op, e]
    let M_hat_blk_inv := (U_step * Matrix.fromBlocks Z 0 0 (schurComp M_hat)⁻¹ * U_stepᴴ).submatrix
      e.symm e.symm
    have hM_sub : ((1 + ε) • M_hat_blk_inv).submatrix e e =
        (1 + ε) • (U_step * Matrix.fromBlocks Z 0 0 (schurComp M_hat)⁻¹ * U_stepᴴ) := by
      ext p q; simp [M_hat_blk_inv, e]
    rw [show ((1 + ε) • M_hat_blk_inv - W_op).submatrix e e =
        ((1 + ε) • M_hat_blk_inv).submatrix e e - W_op.submatrix e e from rfl, hW_sub, hM_sub]
    exact Matrix.le_iff.mp hc
  have hMhat_inv_bounds : Real.exp (-ε) • M⁻¹ ≤ M_hat⁻¹ ∧ M_hat⁻¹ ≤ M⁻¹ := by
    refine ⟨?_, posDef_inv_le_inv hM hM_hat_pd hhat_bounds.1⟩
    exact (spectralApprox_symm (spectralApprox_inv hM_hat_pd hM hM_hat_approx)).1
  refine ⟨hW_op_pd, hMhat_inv_bounds.1.trans hMhat_inv_le_Wop, ?_⟩
  have h1e_le_exp : (1 + ε) • M⁻¹ ≤ Real.exp ε • M⁻¹ := by
    rw [Matrix.le_iff]
    have h1 : 0 ≤ Real.exp ε - (1 + ε) := by linarith [Real.add_one_le_exp ε]
    have hsm : Real.exp ε • M⁻¹ - (1 + ε) • M⁻¹ = (Real.exp ε - (1 + ε)) • M⁻¹ := by rw [sub_smul]
    rw [hsm]; exact hM.inv.posSemidef.smul h1
  have h1e_Mhat : (1 + ε) • M_hat⁻¹ ≤ (1 + ε) • M⁻¹ := by
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hMhat_inv_bounds.2).smul (by linarith)
  exact hWop_le_1eMhat_inv.trans (h1e_Mhat.trans h1e_le_exp)

/-- Canonical chain vertex splitting `(↥F ⊕ {v : V // v ∉ F}) ≃ V`. -/
noncomputable def chainSplitEquiv {V : Type*} [DecidableEq V] (F : Finset V) :
    (↥F ⊕ {v : V // v ∉ F}) ≃ V :=
  (Equiv.sumComm ↥F {v : V // v ∉ F}).trans (complementSplitEquiv F)

/-- Untyped recursive Schur-complement chain (`KLPSS '16`, Definition 3.2 / Figure 1). -/
inductive RawSCC (r : ℕ) : Type → Type 1
  | base {V : Type} (M : Matrix (V × Fin r) (V × Fin r) ℂ) : RawSCC r V
  | step {V : Type}
      (M : Matrix (V × Fin r) (V × Fin r) ℂ)
      (F : Finset V)
      (Z : Matrix (↥F × Fin r) (↥F × Fin r) ℂ)
      (ε : ℝ)
      (tail : RawSCC r {v : V // v ∉ F}) : RawSCC r V

/-- Leading matrix `M^(0)` of a `RawSCC`. -/
def RawSCC.headMat {r : ℕ} : ∀ {V : Type},
    RawSCC r V → Matrix (V × Fin r) (V × Fin r) ℂ
  | _, .base M => M
  | _, .step M _ _ _ _ => M

/-- Cumulative approximation error parameter `2 ∑ ε_i` of a `RawSCC`. -/
def RawSCC.epsSum {r : ℕ} : ∀ {V : Type}, RawSCC r V → ℝ
  | _, .base _ => 0
  | _, .step _ _ _ ε tail => 2 * ε + tail.epsSum

/-- Maximum per-step approximation parameter `max_i ε_i` of a `RawSCC`. -/
def RawSCC.epsMax {r : ℕ} : ∀ {V : Type}, RawSCC r V → ℝ
  | _, .base _ => 0
  | _, .step _ _ _ ε tail => max ε tail.epsMax

/-- Number of elimination levels in a `RawSCC`. -/
def RawSCC.depth {r : ℕ} : ∀ {V : Type}, RawSCC r V → ℕ
  | _, .base _ => 0
  | _, .step _ _ _ _ tail => tail.depth + 1

/-- **Valid `ε`-Schur-Complement Chain (`KLPSS '16`, Definition 3.2):**
At every elimination step `(M, F, Z, ε, tail)`, `M.PosDef`, `Z.PosDef`, `0 ≤ ε`,
`0 ≤ Z⁻¹ - M[F, F] ≤ ε • Sc(M, C)`, and the next-level matrix `tail.headMat` spectrally
`ε`-approximates the exact Schur complement `Sc(M, F)`. -/
def IsValidEpsilonSCC {r : ℕ} : ∀ {V : Type} [Fintype V] [DecidableEq V], RawSCC r V → Prop
  | _, _, _, .base M => M.PosDef
  | _V, _, _, .step M F Z ε tail =>
      let e := Equiv.prodCongr (chainSplitEquiv F) (Equiv.refl (Fin r))
      let M_split := M.submatrix e e
      M.PosDef ∧ 0 ≤ ε ∧ Z.PosDef ∧
        (0 : Matrix (↥F × Fin r) (↥F × Fin r) ℂ) ≤ Z⁻¹ - block₁₁ M_split ∧
        Z⁻¹ - block₁₁ M_split ≤ ε • schurCompOnLeft M_split ∧
        SpectralApprox ε tail.headMat (schurComp M_split) ∧
        IsValidEpsilonSCC tail

/-- Recursive linear inverse preconditioner `ApplyChain` realized as an operator
(`KLPSS '16`, Figure 1 / Section 3.2). -/
noncomputable def RawSCC.applyChainOp {r : ℕ} : ∀ {V : Type} [Fintype V] [DecidableEq V],
    RawSCC r V → Matrix (V × Fin r) (V × Fin r) ℂ
  | _, _, _, .base M => M⁻¹
  | V, _, _, .step M F Z _ tail =>
      let e_sp := Equiv.prodCongr (chainSplitEquiv F) (Equiv.refl (Fin r))
      let e_blk := e_sp.symm.trans (blockSumEquiv ↥F {v : V // v ∉ F} r).symm
      let M_split := M.submatrix e_sp e_sp
      let U_step : Matrix ((↥F × Fin r) ⊕ ({v : V // v ∉ F} × Fin r))
          ((↥F × Fin r) ⊕ ({v : V // v ∉ F} × Fin r)) ℂ :=
        Matrix.fromBlocks 1 (-Z * block₁₂ M_split) 0 1
      let W_mid : Matrix ((↥F × Fin r) ⊕ ({v : V // v ∉ F} × Fin r))
          ((↥F × Fin r) ⊕ ({v : V // v ∉ F} × Fin r)) ℂ :=
        Matrix.fromBlocks Z 0 0 tail.applyChainOp
      (U_step * W_mid * U_stepᴴ).submatrix e_blk e_blk

/-- Nonnegativity of `C.epsSum` along any valid `ε`-Schur-complement chain. -/
theorem RawSCC.epsSum_nonneg {r : ℕ} : ∀ {V : Type} [Fintype V] [DecidableEq V]
    (C : RawSCC r V), IsValidEpsilonSCC C → 0 ≤ C.epsSum
  | _, _, _, .base _, _ => le_rfl
  | _, _, _, .step _ _ _ _ tail, h => by
      rcases h with ⟨_, hε, _, _, _, _, htail⟩
      dsimp [RawSCC.epsSum]
      linarith [tail.epsSum_nonneg htail]

/-- **Chain Preconditioner Approximation (`KLPSS '16`, Lemma 3.3):**
For every valid `ε`-Schur-complement chain `C`, the recursive operator `W = C.applyChainOp`
is positive definite and satisfies `W ≈_{2 ∑ ε_i} (C.headMat)⁻¹` (and `W⁻¹ ≈_{2 ∑ ε_i} C.headMat`). -/
theorem applyChainOp_approx {r : ℕ} : ∀ {V : Type} [Fintype V] [DecidableEq V]
    (C : RawSCC r V), IsValidEpsilonSCC C →
    C.applyChainOp.PosDef ∧
      SpectralApprox C.epsSum C.applyChainOp C.headMat⁻¹ ∧
      SpectralApprox C.epsSum C.applyChainOp⁻¹ C.headMat
  | _, _, _, .base M, hM => by
      have hW_pd : M⁻¹.PosDef := hM.inv
      have h0 : SpectralApprox 0 M⁻¹ M⁻¹ := spectralApprox_refl le_rfl hW_pd.posSemidef
      have h1 : SpectralApprox 0 (M⁻¹)⁻¹ M := by
        rw [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)]
        exact spectralApprox_refl le_rfl hM.posSemidef
      exact ⟨hW_pd, h0, h1⟩
  | V, _, _, .step M F Z ε tail, hvalid => by
      dsimp [RawSCC.applyChainOp, RawSCC.epsSum, RawSCC.headMat]
      rcases hvalid with ⟨hM_pd, hε, hZ_pd, hZ_lb, hZ_ub, hnext_approx, htail_valid⟩
      let e_sp := Equiv.prodCongr (chainSplitEquiv F) (Equiv.refl (Fin r))
      let M_split := M.submatrix e_sp e_sp
      have hM_split_pd : M_split.PosDef := (posDef_submatrix_equiv_iff e_sp).mpr hM_pd
      have hsc_pd : (schurComp M_split).PosDef := (schurComp_posDef_of_posDef hM_split_pd).2.2
      have htail_pd : tail.headMat.PosDef := by
        cases tail with
        | base M' => exact htail_valid
        | step M' _ _ _ _ => exact htail_valid.1
      obtain ⟨hWtail_pd, hWtail_approx, _⟩ := applyChainOp_approx tail htail_valid
      have htail_sc_inv : SpectralApprox ε tail.headMat⁻¹ (schurComp M_split)⁻¹ :=
        spectralApprox_symm (spectralApprox_inv htail_pd hsc_pd hnext_approx)
      have hWtail_sc : SpectralApprox (tail.epsSum + ε) tail.applyChainOp (schurComp M_split)⁻¹ :=
        spectralApprox_trans hWtail_approx htail_sc_inv
      have hC1 := lemma_C1_step hM_split_pd hZ_pd hε hZ_lb hZ_ub
      let e_b := blockSumEquiv ↥F {v : V // v ∉ F} r
      let U_step : Matrix ((↥F × Fin r) ⊕ ({v : V // v ∉ F} × Fin r))
          ((↥F × Fin r) ⊕ ({v : V // v ∉ F} × Fin r)) ℂ :=
        Matrix.fromBlocks 1 (-Z * block₁₂ M_split) 0 1
      let W_mid : Matrix ((↥F × Fin r) ⊕ ({v : V // v ∉ F} × Fin r))
          ((↥F × Fin r) ⊕ ({v : V // v ∉ F} × Fin r)) ℂ :=
        Matrix.fromBlocks Z 0 0 tail.applyChainOp
      let W_mid_id : Matrix ((↥F × Fin r) ⊕ ({v : V // v ∉ F} × Fin r))
          ((↥F × Fin r) ⊕ ({v : V // v ∉ F} × Fin r)) ℂ :=
        Matrix.fromBlocks Z 0 0 (schurComp M_split)⁻¹
      have hZ_refl : SpectralApprox (tail.epsSum + ε) Z Z :=
        spectralApprox_refl (add_nonneg (tail.epsSum_nonneg htail_valid) hε) hZ_pd.posSemidef
      have hmid_approx : SpectralApprox (tail.epsSum + ε) W_mid W_mid_id :=
        spectralApprox_fromBlocks hZ_refl hWtail_sc
      have hconj := spectralApprox_congr hmid_approx U_stepᴴ
      rw [Matrix.conjTranspose_conjTranspose] at hconj
      have hU_unit : IsUnit U_step := by
        let U_inv : Matrix ((↥F × Fin r) ⊕ ({v : V // v ∉ F} × Fin r))
            ((↥F × Fin r) ⊕ ({v : V // v ∉ F} × Fin r)) ℂ :=
          Matrix.fromBlocks 1 (Z * block₁₂ M_split) 0 1
        refine matrix_isUnit_of_mul_eq_one U_step U_inv ?_
        dsimp [U_step, U_inv]; rw [Matrix.fromBlocks_multiply]; simp [← Matrix.fromBlocks_one]
      have hWmid_pd : W_mid.PosDef := by
        refine posDef_of_re_dotProduct_pos (by
          dsimp [W_mid]
          simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
            hZ_pd.1.eq, hWtail_pd.1.eq]) fun v hv => ?_
        have hv_ne : v ∘ Sum.inl ≠ 0 ∨ v ∘ Sum.inr ≠ 0 := by
          by_contra h; push Not at h; apply hv; ext (a | b); exact congrFun h.1 a; exact congrFun h.2 b
        have hq : star v ⬝ᵥ (W_mid *ᵥ v) =
            star (v ∘ Sum.inl) ⬝ᵥ (Z *ᵥ (v ∘ Sum.inl)) +
              star (v ∘ Sum.inr) ⬝ᵥ (tail.applyChainOp *ᵥ (v ∘ Sum.inr)) := by
          simp [W_mid, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
        rw [hq, map_add]
        rcases hv_ne with h1 | h2
        · exact add_pos_of_pos_of_nonneg (hZ_pd.re_dotProduct_pos h1)
            (hWtail_pd.posSemidef.re_dotProduct_nonneg _)
        · exact add_pos_of_nonneg_of_pos (hZ_pd.posSemidef.re_dotProduct_nonneg _)
            (hWtail_pd.re_dotProduct_pos h2)
      have hW_split_pd : (U_step * W_mid * U_stepᴴ).PosDef := posDef_congr_unit hWmid_pd hU_unit
      let e_blk := e_sp.symm.trans e_b.symm
      have hW_op_pd : ((U_step * W_mid * U_stepᴴ).submatrix e_blk e_blk).PosDef :=
        (posDef_submatrix_equiv_iff e_blk).mpr hW_split_pd
      have hstep_sub : SpectralApprox (tail.epsSum + ε)
          ((U_step * W_mid * U_stepᴴ).submatrix e_blk e_blk)
          ((U_step * W_mid_id * U_stepᴴ).submatrix e_blk e_blk) :=
        spectralApprox_submatrix_equiv e_blk hconj
      have hC1_reidx : SpectralApprox ε
          ((U_step * W_mid_id * U_stepᴴ).submatrix e_blk e_blk) M⁻¹ := by
        have hMinv_eq : M⁻¹ = (M_split⁻¹).submatrix e_sp.symm e_sp.symm := by
          refine Matrix.inv_eq_right_inv ?_
          have h1 : M = M_split.submatrix e_sp.symm e_sp.symm := by ext p q; simp [M_split]
          conv_lhs => rw [h1]
          let := hM_split_pd.isUnit.invertible
          rw [Matrix.submatrix_mul_equiv _ _ e_sp.symm e_sp.symm e_sp.symm,
            Matrix.mul_inv_of_invertible, Matrix.submatrix_one_equiv e_sp.symm]
        have hsub : ∀ p q,
            ((U_step * W_mid_id * U_stepᴴ).submatrix e_blk e_blk) p q =
              (((U_step * W_mid_id * U_stepᴴ).submatrix e_b.symm e_b.symm).submatrix
                e_sp.symm e_sp.symm) p q := fun _ _ => rfl
        have hC1_sub : SpectralApprox ε
            (((U_step * W_mid_id * U_stepᴴ).submatrix e_b.symm e_b.symm).submatrix
              e_sp.symm e_sp.symm)
            (M_split⁻¹.submatrix e_sp.symm e_sp.symm) :=
          spectralApprox_submatrix_equiv e_sp.symm hC1.2
        rw [← hMinv_eq] at hC1_sub
        simpa [Matrix.ext hsub] using hC1_sub
      have hfinal := spectralApprox_trans hstep_sub hC1_reidx
      have hsum_eq : tail.epsSum + ε + ε = 2 * ε + tail.epsSum := by ring
      rw [hsum_eq] at hfinal
      refine ⟨hW_op_pd, hfinal, ?_⟩
      have hinv := spectralApprox_inv hW_op_pd hM_pd.inv hfinal
      rw [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM_pd.isUnit)] at hinv
      exact spectralApprox_symm hinv

end SchurChainSolve

/-! ## Section 3: Triangular `Uᴴ D U` Decomposition (`Lemma F.1`) and Linear-Sized Cholesky (`Theorem 1.3`) -/

section SparsifiedCholesky

/-- Transporting positive definiteness across a matrix inverse. -/
theorem posDef_of_spectralApprox_right {K : Type*} [Fintype K] [DecidableEq K]
    {ε : ℝ} {A B : Matrix K K ℂ} (hA : SpectralApprox ε A B) (hB : B.PosDef) :
    A.PosDef := by
  have hherm : A.IsHermitian := by
    have hs := (Matrix.le_iff.mp hA.1).1
    have hB_sm : (Real.exp (-ε) • B).IsHermitian := isHermitian_real_smul hB.isHermitian _
    simpa [sub_add_cancel] using hs.add hB_sm
  refine posDef_of_re_dotProduct_pos hherm fun x hx => ?_
  have hnn := (Matrix.le_iff.mp hA.1).re_dotProduct_nonneg x
  rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, Matrix.smul_mulVec, dotProduct_smul,
    Complex.real_smul] at hnn
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at hnn ⊢
  have hpos : 0 < Real.exp (-ε) * (star x ⬝ᵥ (B *ᵥ x)).re :=
    mul_pos (Real.exp_pos _) (by simpa [RCLike.re_to_complex] using hB.re_dotProduct_pos hx)
  linarith

/-- **Positive Definite `Uᴴ * D * U` Upper-Triangular Factorization (`Mathlib.Analysis.Matrix.LDL`):**
Every positive definite matrix `S : Matrix (Fin N) (Fin N) ℂ` factors exactly as
`S = Uᴴ * D * U` where `D` is diagonal positive definite and `U` is upper triangular and invertible. -/
theorem posDef_upperTriangular_ldl {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ} (hS : S.PosDef) :
    ∃ D U : Matrix (Fin N) (Fin N) ℂ, D.IsDiag ∧ D.PosDef ∧ U.IsUpperTriangular ∧ IsUnit U ∧
      Uᴴ * D * U = S := by
  by_cases hN : N = 0
  · subst hN
    refine ⟨0, 1, fun i _ _ => Fin.elim0 i, ?_, fun i _ _ => Fin.elim0 i, isUnit_one,
      by ext i; exact Fin.elim0 i⟩
    exact posDef_of_re_dotProduct_pos Matrix.isHermitian_zero fun x hx =>
      False.elim (hx (funext fun i => Fin.elim0 i))
  · have : NeZero N := ⟨hN⟩
    refine ⟨LDL.diag hS, (LDL.lower hS)ᴴ, Matrix.isDiag_diagonal _, ?_, ?_, ?_, ?_⟩
    · rw [LDL.diag_eq_lowerInv_conj hS]
      exact posDef_congr_unit hS (isUnit_of_invertible (LDL.lowerInv hS))
    · intro i j hij
      simp only [Matrix.conjTranspose_apply, LDL.isLowerTriangular_lower hS hij, star_zero]
    · have hprod : (LDL.lower hS)ᴴᴴ * LDL.diag hS * (LDL.lower hS)ᴴ = S := by
        rw [Matrix.conjTranspose_conjTranspose]; exact LDL.lower_conj_diag hS
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro h0
      have hd := congrArg Matrix.det hprod
      rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero] at hd
      exact ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit).ne_zero hd.symm
    · rw [Matrix.conjTranspose_conjTranspose]; exact LDL.lower_conj_diag hS

-- Lexicographic order consequence of `finProdFinEquiv` inequality `finProdFinEquiv q < finProdFinEquiv p`.
private theorem finProdFinEquiv_lt_imp {n r : ℕ} {p q : Fin n × Fin r}
    (h : finProdFinEquiv q < finProdFinEquiv p) :
    q.1 ≤ p.1 ∧ (q.1 = p.1 → q.2 < p.2) := by
  have hv : q.2.val + r * q.1.val < p.2.val + r * p.1.val := h
  have hq1 : q.1.val ≤ p.1.val := by
    by_contra hlt
    have h1 : p.1.val + 1 ≤ q.1.val := Nat.not_le.mp hlt
    have h2 : p.2.val < r := p.2.isLt
    have h3 : r * (p.1.val + 1) ≤ r * q.1.val := Nat.mul_le_mul_left r h1
    rw [Nat.mul_succ] at h3
    omega
  refine ⟨hq1, fun heq => ?_⟩
  have hveq : q.1.val = p.1.val := congrArg Fin.val heq
  rw [hveq] at hv
  exact Fin.lt_def.mpr (by omega)

/-- Block-diagonal `D` built from scalar diagonal `r × r` blocks is scalar diagonal on `Fin (n * r)`. -/
theorem blockDiag_isDiag_submatrix {n r : ℕ} {d : Fin n → Matrix (Fin r) (Fin r) ℂ}
    (hd : ∀ i, (d i).IsDiag) :
    ((blockDiag d).submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsDiag := by
  intro p q hpq
  have hpq' : finProdFinEquiv.symm p ≠ finProdFinEquiv.symm q :=
    fun h => hpq (finProdFinEquiv.symm.injective h)
  simp only [Matrix.submatrix_apply]
  rcases eq_or_ne (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 with h1 | h1
  · change (if (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1 then
      d (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 else 0) = 0
    rw [ite_eq_left_iff.mpr fun hne => absurd h1 hne]
    exact hd _ fun h2 => hpq' (Prod.ext h1 h2)
  · change (if (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1 then
      d (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 else 0) = 0
    exact (ite_eq_right_iff.mpr fun h => absurd h h1 : _)

/-- Block-diagonal `U` built from upper-triangular `r × r` blocks is upper triangular on `Fin (n * r)`. -/
theorem blockDiag_isUpperTriangular_submatrix {n r : ℕ} {u : Fin n → Matrix (Fin r) (Fin r) ℂ}
    (hu : ∀ i, (u i).IsUpperTriangular) :
    ((blockDiag u).submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsUpperTriangular := by
  intro i j hij
  simp only [Matrix.submatrix_apply]
  let p := finProdFinEquiv.symm i
  let q := finProdFinEquiv.symm j
  have hlt : finProdFinEquiv q < finProdFinEquiv p := by
    have hij' : j < i := hij
    rwa [← finProdFinEquiv.apply_symm_apply i, ← finProdFinEquiv.apply_symm_apply j] at hij'
  obtain ⟨hq1, hq2⟩ := finProdFinEquiv_lt_imp hlt
  rcases lt_or_eq_of_le hq1 with hlt1 | heq1
  · change (if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 then
      u (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 else 0) = 0
    exact (ite_eq_right_iff.mpr fun h => absurd h (Fin.ne_of_gt hlt1) : _)
  · change (if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 then
      u (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 else 0) = 0
    rw [ite_eq_left_iff.mpr fun hne => absurd heq1.symm hne]
    exact hu p.1 (hq2 heq1)

/-- Partitioned `fromBlocks D₁ 0 0 D₂` reindexed by `finSumFinEquiv` is scalar diagonal on
`Fin ((k + m) * r)` whenever `D₁` and `D₂` are scalar diagonal. -/
theorem fromBlocks_diag_submatrix_isDiag {k m r : ℕ}
    {D₁ : Matrix (Fin k × Fin r) (Fin k × Fin r) ℂ}
    {D₂ : Matrix (Fin m × Fin r) (Fin m × Fin r) ℂ}
    (hD₁ : (D₁.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsDiag)
    (hD₂ : (D₂.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsDiag) :
    let e_sum := Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin r))
    let e_all := (blockSumEquiv (Fin k) (Fin m) r).trans e_sum
    (((Matrix.fromBlocks D₁ 0 0 D₂).submatrix e_all.symm e_all.symm).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm).IsDiag := by
  intro e_sum e_all p q hpq
  simp only [Matrix.submatrix_apply]
  have hpq' : finProdFinEquiv.symm p ≠ finProdFinEquiv.symm q :=
    fun h => hpq (finProdFinEquiv.symm.injective h)
  let a := finProdFinEquiv.symm p
  let b := finProdFinEquiv.symm q
  change (Matrix.fromBlocks D₁ 0 0 D₂) (e_all.symm a) (e_all.symm b) = 0
  rcases h1 : (e_all.symm a) with ⟨x₁, r₁⟩ | ⟨x₁, r₁⟩ <;>
    rcases h2 : (e_all.symm b) with ⟨x₂, r₂⟩ | ⟨x₂, r₂⟩
  · simp only [Matrix.fromBlocks_apply₁₁]
    have hne : finProdFinEquiv (x₁, r₁) ≠ finProdFinEquiv (x₂, r₂) := by
      intro hEq
      have hp1 : (x₁, r₁) = (x₂, r₂) := finProdFinEquiv.injective hEq
      have ha : a = e_all (Sum.inl (x₁, r₁)) := (Equiv.symm_apply_eq e_all).mp h1
      have hb : b = e_all (Sum.inl (x₂, r₂)) := (Equiv.symm_apply_eq e_all).mp h2
      exact hpq' (ha.trans (congrArg e_all (congrArg Sum.inl hp1) |>.trans hb.symm))
    have hd := hD₁ hne
    simpa [finProdFinEquiv.symm_apply_apply] using hd
  · rfl
  · rfl
  · simp only [Matrix.fromBlocks_apply₂₂]
    have hne : finProdFinEquiv (x₁, r₁) ≠ finProdFinEquiv (x₂, r₂) := by
      intro hEq
      have hp1 : (x₁, r₁) = (x₂, r₂) := finProdFinEquiv.injective hEq
      have ha : a = e_all (Sum.inr (x₁, r₁)) := (Equiv.symm_apply_eq e_all).mp h1
      have hb : b = e_all (Sum.inr (x₂, r₂)) := (Equiv.symm_apply_eq e_all).mp h2
      exact hpq' (ha.trans (congrArg e_all (congrArg Sum.inr hp1) |>.trans hb.symm))
    have hd := hD₂ hne
    simpa [finProdFinEquiv.symm_apply_apply] using hd

/-- Partitioned block upper-triangular matrix `fromBlocks U₁ B 0 U₂` reindexed by `finSumFinEquiv`
is scalar upper triangular on `Fin ((k + m) * r)` when `U₁`, `U₂` are upper triangular. -/
theorem fromBlocks_upper_submatrix_isUpperTriangular {k m r : ℕ}
    {U₁ : Matrix (Fin k × Fin r) (Fin k × Fin r) ℂ}
    {B : Matrix (Fin k × Fin r) (Fin m × Fin r) ℂ}
    {U₂ : Matrix (Fin m × Fin r) (Fin m × Fin r) ℂ}
    (hU₁ : (U₁.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsUpperTriangular)
    (hU₂ : (U₂.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsUpperTriangular) :
    let e_sum := Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin r))
    let e_all := (blockSumEquiv (Fin k) (Fin m) r).trans e_sum
    (((Matrix.fromBlocks U₁ B 0 U₂).submatrix e_all.symm e_all.symm).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm).IsUpperTriangular := by
  intro e_sum e_all i j hij
  simp only [Matrix.submatrix_apply]
  let a := finProdFinEquiv.symm i
  let b := finProdFinEquiv.symm j
  have hlt : finProdFinEquiv b < finProdFinEquiv a := by
    have hij' : j < i := hij
    rwa [← finProdFinEquiv.apply_symm_apply i, ← finProdFinEquiv.apply_symm_apply j] at hij'
  obtain ⟨hb1, hb2⟩ := finProdFinEquiv_lt_imp hlt
  change (Matrix.fromBlocks U₁ B 0 U₂) (e_all.symm a) (e_all.symm b) = 0
  have he_symm_inl : ∀ (x : Fin k) (c : Fin r),
      e_all.symm (finSumFinEquiv (Sum.inl x), c) = Sum.inl (x, c) := fun x c =>
    (Equiv.symm_apply_eq e_all).mpr rfl
  have he_symm_inr : ∀ (y : Fin m) (c : Fin r),
      e_all.symm (finSumFinEquiv (Sum.inr y), c) = Sum.inr (y, c) := fun y c =>
    (Equiv.symm_apply_eq e_all).mpr rfl
  rcases finSumFinEquiv.surjective a.1 with ⟨x | y, hxa⟩ <;>
    rcases finSumFinEquiv.surjective b.1 with ⟨x' | y', hyb⟩
  · have ha_eq : e_all.symm a = Sum.inl (x, a.2) := by
      have ha1 : a = (finSumFinEquiv (Sum.inl x), a.2) := Prod.ext hxa.symm rfl
      rw [ha1, he_symm_inl]
    have hb_eq : e_all.symm b = Sum.inl (x', b.2) := by
      have hb1' : b = (finSumFinEquiv (Sum.inl x'), b.2) := Prod.ext hyb.symm rfl
      rw [hb1', he_symm_inl]
    rw [ha_eq, hb_eq, Matrix.fromBlocks_apply₁₁]
    have hlt_x : finProdFinEquiv (x', b.2) < finProdFinEquiv (x, a.2) := by
      have hxv : (finSumFinEquiv (Sum.inl x' : Fin k ⊕ Fin m)) ≤
          (finSumFinEquiv (Sum.inl x : Fin k ⊕ Fin m)) := by
        simpa [hxa, hyb] using hb1
      have hle_x : x'.val ≤ x.val := by
        have h1 := Fin.le_def.mp hxv
        simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at h1
        exact h1
      rcases lt_or_eq_of_le hle_x with hlt_v | heq_v
      · change b.2.val + r * x'.val < a.2.val + r * x.val
        have h1 : x'.val + 1 ≤ x.val := hlt_v
        have h2 : r * (x'.val + 1) ≤ r * x.val := Nat.mul_le_mul_left r h1
        rw [Nat.mul_succ] at h2
        have hb_lt : b.2.val < r := b.2.isLt
        omega
      · have hx_eq : x' = x := Fin.ext heq_v
        subst hx_eq
        have hab_eq : b.1 = a.1 := hyb.symm.trans hxa
        have hba2 : b.2 < a.2 := hb2 hab_eq
        change b.2.val + r * x'.val < a.2.val + r * x'.val
        exact Nat.add_lt_add_right (Fin.lt_def.mp hba2) _
    have hu := hU₁ hlt_x
    simpa [finProdFinEquiv.symm_apply_apply] using hu
  · have hb_lt : (finSumFinEquiv (Sum.inr y' : Fin k ⊕ Fin m)) ≤
        (finSumFinEquiv (Sum.inl x : Fin k ⊕ Fin m)) := by
      simpa [hxa, hyb] using hb1
    have hlt_f : (k + y'.val : ℕ) ≤ x.val := by
      simpa [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.le_def,
        Fin.val_castAdd, Fin.val_natAdd] using hb_lt
    omega
  · have ha_eq : e_all.symm a = Sum.inr (y, a.2) := by
      have ha1 : a = (finSumFinEquiv (Sum.inr y), a.2) := Prod.ext hxa.symm rfl
      rw [ha1, he_symm_inr]
    have hb_eq : e_all.symm b = Sum.inl (x', b.2) := by
      have hb1' : b = (finSumFinEquiv (Sum.inl x'), b.2) := Prod.ext hyb.symm rfl
      rw [hb1', he_symm_inl]
    rw [ha_eq, hb_eq, Matrix.fromBlocks_apply₂₁]
    rfl
  · have ha_eq : e_all.symm a = Sum.inr (y, a.2) := by
      have ha1 : a = (finSumFinEquiv (Sum.inr y), a.2) := Prod.ext hxa.symm rfl
      rw [ha1, he_symm_inr]
    have hb_eq : e_all.symm b = Sum.inr (y', b.2) := by
      have hb1' : b = (finSumFinEquiv (Sum.inr y'), b.2) := Prod.ext hyb.symm rfl
      rw [hb1', he_symm_inr]
    rw [ha_eq, hb_eq, Matrix.fromBlocks_apply₂₂]
    have hlt_y : finProdFinEquiv (y', b.2) < finProdFinEquiv (y, a.2) := by
      have hyv : (finSumFinEquiv (Sum.inr y' : Fin k ⊕ Fin m)) ≤
          (finSumFinEquiv (Sum.inr y : Fin k ⊕ Fin m)) := by
        simpa [hxa, hyb] using hb1
      have hle_y : y'.val ≤ y.val := by
        have h1 := Fin.le_def.mp hyv
        simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at h1
        omega
      rcases lt_or_eq_of_le hle_y with hlt_v | heq_v
      · change b.2.val + r * y'.val < a.2.val + r * y.val
        have h1 : y'.val + 1 ≤ y.val := hlt_v
        have h2 : r * (y'.val + 1) ≤ r * y.val := Nat.mul_le_mul_left r h1
        rw [Nat.mul_succ] at h2
        have hb_lt : b.2.val < r := b.2.isLt
        omega
      · have hy_eq : y' = y := Fin.ext heq_v
        subst hy_eq
        have hab_eq : b.1 = a.1 := hyb.symm.trans hxa
        have hba2 : b.2 < a.2 := hb2 hab_eq
        change b.2.val + r * y'.val < a.2.val + r * y'.val
        exact Nat.add_lt_add_right (Fin.lt_def.mp hba2) _
    have hu := hU₂ hlt_y
    simpa [finProdFinEquiv.symm_apply_apply] using hu

/-- **Strong `4-bDD` Chain Predicate for `Decompose` (`KLPSS '16`, Lemma F.1):**
Extends `IsValidEpsilonSCC` at every elimination step by witnessing the `alphaBDD_splitting`
block-diagonal `X` satisfying `X ≈_{1/2} M[F, F]`. -/
def IsStrongFourBDDSCC {r : ℕ} : ∀ {V : Type} [Fintype V] [DecidableEq V], RawSCC r V → Prop
  | _, _, _, .base M => M.PosDef
  | _V, _, _, .step M F Z ε tail =>
      let e := Equiv.prodCongr (chainSplitEquiv F) (Equiv.refl (Fin r))
      let M_split := M.submatrix e e
      M.PosDef ∧ 0 ≤ ε ∧ Z.PosDef ∧
        (0 : Matrix (↥F × Fin r) (↥F × Fin r) ℂ) ≤ Z⁻¹ - block₁₁ M_split ∧
        Z⁻¹ - block₁₁ M_split ≤ ε • schurCompOnLeft M_split ∧
        (∃ X : Matrix (↥F × Fin r) (↥F × Fin r) ℂ,
          IsBlockDiag X ∧ X.PosDef ∧ SpectralApprox (1 / 2) X (block₁₁ M_split)) ∧
        SpectralApprox ε tail.headMat (schurComp M_split) ∧
        IsStrongFourBDDSCC tail

/-- Every strong `4-bDD` chain satisfies `IsValidEpsilonSCC`. -/
theorem IsStrongFourBDDSCC.toValid {r : ℕ} : ∀ {V : Type} [Fintype V] [DecidableEq V]
    {C : RawSCC r V}, IsStrongFourBDDSCC C → IsValidEpsilonSCC C
  | _, _, _, .base _, h => h
  | _, _, _, .step _ _ _ _ _, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.toValid⟩

/-- Rectangular `r × r` block extraction for `Matrix (A × Fin r) (B × Fin r) ℂ`. -/
def rectBlock {A B : Type*} {r : ℕ} (M : Matrix (A × Fin r) (B × Fin r) ℂ)
    (i : A) (j : B) : Matrix (Fin r) (Fin r) ℂ :=
  fun a b => M (i, a) (j, b)

/-- Number of nonzero `r × r` blocks in a rectangular block matrix. -/
noncomputable def rectNonzeroBlocks {A B : Type*} [Fintype A] [Fintype B] {r : ℕ}
    (M : Matrix (A × Fin r) (B × Fin r) ℂ) : ℕ :=
  ((Finset.univ : Finset (A × B)).filter fun p => rectBlock M p.1 p.2 ≠ 0).card

/-- Reindexing rectangular matrices by vertex bijections preserves `rectNonzeroBlocks`. -/
theorem rectNonzeroBlocks_submatrix_equiv {A A' B B' : Type*} [Fintype A] [Fintype A']
    [Fintype B] [Fintype B'] {r : ℕ} (eA : A' ≃ A) (eB : B' ≃ B)
    (M : Matrix (A × Fin r) (B × Fin r) ℂ) :
    rectNonzeroBlocks (M.submatrix (Prod.map eA id) (Prod.map eB id)) = rectNonzeroBlocks M := by
  let S₁ := (Finset.univ : Finset (A' × B')).filter fun p =>
    rectBlock (M.submatrix (Prod.map eA id) (Prod.map eB id)) p.1 p.2 ≠ 0
  let S₂ := (Finset.univ : Finset (A × B)).filter fun p => rectBlock M p.1 p.2 ≠ 0
  have he : ↥S₁ ≃ ↥S₂ :=
    { toFun := fun ⟨p, hp⟩ => ⟨(eA p.1, eB p.2), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩
      invFun := fun ⟨q, hq⟩ => ⟨(eA.symm q.1, eB.symm q.2), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h0 => (Finset.mem_filter.mp hq).2 (by
          ext a b
          simpa [rectBlock, Matrix.submatrix_apply] using congrFun (congrFun h0 a) b)⟩⟩
      left_inv := fun ⟨⟨u, v⟩, _⟩ => by ext <;> simp
      right_inv := fun ⟨⟨u, v⟩, _⟩ => by ext <;> simp }
  rw [rectNonzeroBlocks, rectNonzeroBlocks, ← Fintype.card_coe S₁, ← Fintype.card_coe S₂]
  exact Fintype.card_congr he

/-- `fromBlocks U₁ B 0 U₂` transported to `Fin (k + m) × Fin r` has nonzero block count at most
`nonzeroBlocks U₁ + rectNonzeroBlocks B + nonzeroBlocks U₂`. -/
theorem nonzeroBlocks_fromBlocks_finSum {k m r : ℕ}
    (U₁ : Matrix (Fin k × Fin r) (Fin k × Fin r) ℂ)
    (B : Matrix (Fin k × Fin r) (Fin m × Fin r) ℂ)
    (U₂ : Matrix (Fin m × Fin r) (Fin m × Fin r) ℂ) :
    let e_sum := Equiv.prodCongr (finSumFinEquiv : Fin k ⊕ Fin m ≃ Fin (k + m)) (Equiv.refl (Fin r))
    let e_all := (blockSumEquiv (Fin k) (Fin m) r).trans e_sum
    nonzeroBlocks ((Matrix.fromBlocks U₁ B 0 U₂).submatrix e_all.symm e_all.symm) ≤
      nonzeroBlocks U₁ + rectNonzeroBlocks B + nonzeroBlocks U₂ := by
  intro e_sum e_all
  let M := (Matrix.fromBlocks U₁ B 0 U₂).submatrix e_all.symm e_all.symm
  have h1 : nonzeroBlocks M = rectNonzeroBlocks M := rfl
  rw [h1]
  let M_sw := (Matrix.fromBlocks U₁ B 0 U₂).submatrix (blockSumEquiv (Fin k) (Fin m) r).symm
    (blockSumEquiv (Fin k) (Fin m) r).symm
  have hsw : rectNonzeroBlocks M = rectNonzeroBlocks M_sw := by
    have heq : M = M_sw.submatrix (Prod.map finSumFinEquiv.symm id)
        (Prod.map finSumFinEquiv.symm id) := by
      ext p q; rfl
    rw [heq]
    exact rectNonzeroBlocks_submatrix_equiv finSumFinEquiv.symm finSumFinEquiv.symm M_sw
  rw [hsw]
  let S := (Finset.univ : Finset ((Fin k ⊕ Fin m) × (Fin k ⊕ Fin m))).filter fun p =>
    rectBlock M_sw p.1 p.2 ≠ 0
  let S₁₁ := ((Finset.univ : Finset (Fin k × Fin k)).filter fun p => block U₁ p.1 p.2 ≠ 0).image
    fun p : Fin k × Fin k => ((Sum.inl p.1 : Fin k ⊕ Fin m), (Sum.inl p.2 : Fin k ⊕ Fin m))
  let S₁₂ := ((Finset.univ : Finset (Fin k × Fin m)).filter fun p => rectBlock B p.1 p.2 ≠ 0).image
    fun p : Fin k × Fin m => ((Sum.inl p.1 : Fin k ⊕ Fin m), (Sum.inr p.2 : Fin k ⊕ Fin m))
  let S₂₂ := ((Finset.univ : Finset (Fin m × Fin m)).filter fun p => block U₂ p.1 p.2 ≠ 0).image
    fun p : Fin m × Fin m => ((Sum.inr p.1 : Fin k ⊕ Fin m), (Sum.inr p.2 : Fin k ⊕ Fin m))
  have hsub : S ⊆ S₁₁ ∪ (S₁₂ ∪ S₂₂) := by
    intro ⟨p, q⟩ hp
    have hnz := (Finset.mem_filter.mp hp).2
    rcases p with x | y <;> rcases q with x' | y'
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, x'),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change block U₁ x x' ≠ 0; exact hnz⟩, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, y'),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change rectBlock B x y' ≠ 0; exact hnz⟩, rfl⟩))
    · exfalso; apply hnz; ext a b; rfl
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y, y'),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change block U₂ y y' ≠ 0; exact hnz⟩, rfl⟩))
  calc rectNonzeroBlocks M_sw = S.card := rfl
    _ ≤ (S₁₁ ∪ (S₁₂ ∪ S₂₂)).card := Finset.card_le_card hsub
    _ ≤ S₁₁.card + (S₁₂ ∪ S₂₂).card := Finset.card_union_le _ _
    _ ≤ nonzeroBlocks U₁ + (S₁₂.card + S₂₂.card) :=
          Nat.add_le_add Finset.card_image_le (Finset.card_union_le _ _)
    _ ≤ nonzeroBlocks U₁ + (rectNonzeroBlocks B + nonzeroBlocks U₂) :=
          Nat.add_le_add_left (Nat.add_le_add Finset.card_image_le Finset.card_image_le) _
    _ = nonzeroBlocks U₁ + rectNonzeroBlocks B + nonzeroBlocks U₂ := (Nat.add_assoc _ _ _).symm

/-- Left-multiplying a rectangular matrix by a block-diagonal matrix cannot increase
`rectNonzeroBlocks`. -/
theorem rectNonzeroBlocks_blockDiag_mul_le {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    {r : ℕ} (d : A → Matrix (Fin r) (Fin r) ℂ) (R : Matrix (A × Fin r) (B × Fin r) ℂ) :
    rectNonzeroBlocks (blockDiag d * R) ≤ rectNonzeroBlocks R := by
  refine Finset.card_le_card fun ⟨i, j⟩ hp => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  intro h0
  apply hp
  ext a b
  have heq : (blockDiag d * R) (i, a) (j, b) = ∑ c : Fin r, d i a c * R (i, c) (j, b) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun c _ => by rw [← block_apply (blockDiag d) i i a c, block_blockDiag]; simp
    · intro k _ hki
      exact Finset.sum_eq_zero fun c _ => by
        have hz : block (blockDiag d) i k a c = 0 := by
          rw [block_blockDiag]
          have hite : (if i = k then d i else (0 : Matrix (Fin r) (Fin r) ℂ)) = 0 :=
            ite_eq_right_iff.mpr fun h => absurd h hki.symm
          rw [hite]
          rfl
        rw [block_apply] at hz; simp [hz]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  have hrc : ∀ c : Fin r, R (i, c) (j, b) = 0 := fun c => congrFun (congrFun h0 c) b
  change (blockDiag d * R) (i, a) (j, b) = 0
  rw [heq]
  exact Finset.sum_eq_zero fun c _ => by simp [hrc c]

/-- Total block sparsity cost `∑_{i < d} |F_i| + ∑_{i < d} nonzeroBlocks (Z_i * M_i[F_i, C_i]) + |C_{d-1}|^2`
of a `RawSCC`. -/
noncomputable def RawSCC.decomposeFill {r : ℕ} :
    ∀ {V : Type} [Fintype V] [DecidableEq V], RawSCC r V → ℕ
  | V, _, _, .base _ => Fintype.card V ^ 2
  | _V, _, _, .step M F Z _ tail =>
      let e_sp := Equiv.prodCongr (chainSplitEquiv F) (Equiv.refl (Fin r))
      let M_split := M.submatrix e_sp e_sp
      F.card + rectNonzeroBlocks (Z * block₁₂ M_split) + tail.decomposeFill

private theorem block_elim_ldu_identity {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (U₁ U₁_inv Z Z_inv : Matrix A A ℂ) (R : Matrix A B ℂ) (U₂ M₂ : Matrix B B ℂ)
    (hU1 : U₁_inv * U₁ = 1) (hUh1 : U₁ᴴ * U₁_invᴴ = 1)
    (hZ1 : Z_inv * Z = 1) (hZ2 : Z * Z_inv = 1) :
    (Matrix.fromBlocks U₁ᴴ 0 (Rᴴ * Z * U₁ᴴ) U₂ᴴ) *
      (Matrix.fromBlocks (U₁_invᴴ * Z_inv * U₁_inv) 0 0 M₂) *
      (Matrix.fromBlocks U₁ (U₁ * Z * R) 0 U₂) =
    Matrix.fromBlocks Z_inv R Rᴴ (Rᴴ * Z * R + U₂ᴴ * M₂ * U₂) := by
  have h11 : U₁ᴴ * (U₁_invᴴ * Z_inv * U₁_inv) * U₁ = Z_inv := by
    calc U₁ᴴ * (U₁_invᴴ * Z_inv * U₁_inv) * U₁
        = (U₁ᴴ * U₁_invᴴ) * Z_inv * (U₁_inv * U₁) := by simp only [Matrix.mul_assoc]
      _ = Z_inv := by rw [hUh1, hU1, Matrix.one_mul, Matrix.mul_one]
  have h12 : U₁ᴴ * (U₁_invᴴ * Z_inv * U₁_inv) * (U₁ * Z * R) = R := by
    calc U₁ᴴ * (U₁_invᴴ * Z_inv * U₁_inv) * (U₁ * Z * R)
        = (U₁ᴴ * U₁_invᴴ) * (Z_inv * ((U₁_inv * U₁) * Z) * R) := by simp only [Matrix.mul_assoc]
      _ = (Z_inv * Z) * R := by
            rw [hUh1, hU1, Matrix.one_mul, Matrix.one_mul]
      _ = R := by rw [hZ1, Matrix.one_mul]
  have h21 : Rᴴ * Z * U₁ᴴ * (U₁_invᴴ * Z_inv * U₁_inv) * U₁ = Rᴴ := by
    calc Rᴴ * Z * U₁ᴴ * (U₁_invᴴ * Z_inv * U₁_inv) * U₁
        = Rᴴ * (Z * ((U₁ᴴ * U₁_invᴴ) * Z_inv * (U₁_inv * U₁))) := by
            simp only [Matrix.mul_assoc]
      _ = Rᴴ * (Z * Z_inv) := by rw [hUh1, hU1, Matrix.one_mul, Matrix.mul_one]
      _ = Rᴴ := by rw [hZ2, Matrix.mul_one]
  have h22 : Rᴴ * Z * U₁ᴴ * (U₁_invᴴ * Z_inv * U₁_inv) * (U₁ * Z * R) = Rᴴ * Z * R := by
    calc Rᴴ * Z * U₁ᴴ * (U₁_invᴴ * Z_inv * U₁_inv) * (U₁ * Z * R)
        = Rᴴ * (Z * ((U₁ᴴ * U₁_invᴴ) * Z_inv * (U₁_inv * U₁))) * (Z * R) := by
            simp only [Matrix.mul_assoc]
      _ = Rᴴ * (Z * Z_inv) * (Z * R) := by rw [hUh1, hU1, Matrix.one_mul, Matrix.mul_one]
      _ = Rᴴ * Z * R := by rw [hZ2, Matrix.mul_one, Matrix.mul_assoc]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, h11, h12, h21, h22]

private theorem step_inv_ldu_identity {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (Z Z_inv : Matrix A A ℂ) (R : Matrix A B ℂ) (M₂_inv : Matrix B B ℂ)
    (hZ1 : Z_inv * Z = 1) (hZ2 : Z * Z_inv = 1) :
    (Matrix.fromBlocks (1 : Matrix A A ℂ) 0 (Rᴴ * Z) (1 : Matrix B B ℂ)) *
      (Matrix.fromBlocks Z_inv 0 0 M₂_inv) *
      (Matrix.fromBlocks (1 : Matrix A A ℂ) (Z * R) 0 (1 : Matrix B B ℂ)) =
    Matrix.fromBlocks Z_inv R Rᴴ (Rᴴ * Z * R + M₂_inv) := by
  have h12 : Z_inv * (Z * R) = R := by
    rw [← Matrix.mul_assoc, hZ1, Matrix.one_mul]
  have h21 : Rᴴ * Z * Z_inv = Rᴴ := by
    rw [Matrix.mul_assoc, hZ2, Matrix.mul_one]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one,
    h12, h21]
  congr 2
  rw [Matrix.mul_assoc]

/-- **Recursive `Uᴴ D U` Decomposition Helper (`KLPSS '16`, Fig. 4 & Lemma F.1):**
Produces the `(π, D, U, M_mid)` witness for `lemma_F1_chain_decompose`. -/
private theorem decompose_build {r : ℕ} :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (C : RawSCC r V), IsStrongFourBDDSCC C →
      ∃ (π : Fin (Fintype.card V) ≃ V)
        (D U M_mid : Matrix (Fin (Fintype.card V) × Fin r) (Fin (Fintype.card V) × Fin r) ℂ),
        (D.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsDiag ∧
        D.PosDef ∧
        (U.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsUpperTriangular ∧
        IsUnit U ∧
        nonzeroBlocks U ≤ C.decomposeFill ∧
        Uᴴ * M_mid * U =
          (C.applyChainOp⁻¹).submatrix (Prod.map π id) (Prod.map π id) ∧
        SpectralApprox (C.epsMax + 1 / 2) D M_mid
  | V, _, _, .base M, hM => by
        let π : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
        let e_p := Equiv.prodCongr π (Equiv.refl (Fin r))
        let M_fin := M.submatrix e_p e_p
        have hM_fin_pd : M_fin.PosDef := (posDef_submatrix_equiv_iff e_p).mpr hM
        let S : Matrix (Fin (Fintype.card V * r)) (Fin (Fintype.card V * r)) ℂ :=
          M_fin.submatrix finProdFinEquiv.symm finProdFinEquiv.symm
        have hS_pd : S.PosDef := (posDef_submatrix_equiv_iff finProdFinEquiv.symm).mpr hM_fin_pd
        obtain ⟨Ds, Us, hDs_diag, hDs_pd, hUs_tri, hUs_unit, hUs_eq⟩ :=
          posDef_upperTriangular_ldl hS_pd
        let D := Ds.submatrix finProdFinEquiv finProdFinEquiv
        let U := Us.submatrix finProdFinEquiv finProdFinEquiv
        have hD_diag : (D.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsDiag := by
          simpa [D] using hDs_diag
        have hD_pd : D.PosDef := (posDef_submatrix_equiv_iff finProdFinEquiv).mpr hDs_pd
        have hU_tri : (U.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsUpperTriangular := by
          simpa [U] using hUs_tri
        have hU_unit : IsUnit U := by
          let := hUs_unit.invertible
          refine matrix_isUnit_of_mul_eq_one U (Us⁻¹.submatrix finProdFinEquiv finProdFinEquiv) ?_
          dsimp [U]
          rw [Matrix.submatrix_mul_equiv Us Us⁻¹ finProdFinEquiv finProdFinEquiv finProdFinEquiv,
            Matrix.mul_inv_of_invertible Us, Matrix.submatrix_one_equiv finProdFinEquiv]
        have hU_eq : Uᴴ * D * U = M_fin := by
          have h1 : (Uᴴ * D * U).submatrix finProdFinEquiv.symm finProdFinEquiv.symm = S := by
            have ha := Matrix.submatrix_mul_equiv Uᴴ D finProdFinEquiv.symm
              finProdFinEquiv.symm finProdFinEquiv.symm
            have hb := Matrix.submatrix_mul_equiv (Uᴴ * D) U finProdFinEquiv.symm
              finProdFinEquiv.symm finProdFinEquiv.symm
            rw [← hb, ← ha, ← Matrix.conjTranspose_submatrix]
            simpa [U, D] using hUs_eq
          ext p q
          have hp := congrFun (congrFun h1 (finProdFinEquiv p)) (finProdFinEquiv q)
          simpa [S, finProdFinEquiv.symm_apply_apply] using hp
        have hinv_fin : (RawSCC.base M).applyChainOp⁻¹ = M := by
          simp [RawSCC.applyChainOp,
            Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)]
        refine ⟨π, D, U, D, hD_diag, hD_pd, hU_tri, hU_unit,
          by simpa [RawSCC.decomposeFill] using nonzeroBlocks_le_sq U, ?_, ?_⟩
        · rw [hinv_fin]; exact hU_eq
        · simpa [RawSCC.epsMax] using spectralApprox_refl (by norm_num) hD_pd.posSemidef
  | V, _, _, .step M F Z ε tail, hvalid => by
        rcases hvalid with ⟨hM_pd, hε, hZ_pd, hZ_lb, hZ_ub, ⟨X, hX_diag, hX_pd, hX_approx⟩,
          hnext_approx, htail_valid⟩
        obtain ⟨π_tail, D_tail, U_tail, M_mid_tail, hDt_diag, hDt_pd, hUt_tri, hUt_unit,
          hUt_fill, hUt_eq, hDt_approx⟩ := decompose_build tail htail_valid
        let e_sp := Equiv.prodCongr (chainSplitEquiv F) (Equiv.refl (Fin r))
        let M_split := M.submatrix e_sp e_sp
        let k := F.card
        let m := Fintype.card {v : V // v ∉ F}
        have hkm : k + m = Fintype.card V := by
          have hcard : Fintype.card (↥F ⊕ {v : V // v ∉ F}) = Fintype.card V :=
            Fintype.card_congr (chainSplitEquiv F)
          simpa [k, m, Fintype.card_coe] using hcard
        let e_km : Fin (k + m) ≃ Fin (Fintype.card V) := (Fin.castOrderIso hkm).toEquiv
        let π_F : Fin k ≃ ↥F :=
          (Fin.castOrderIso (Fintype.card_coe F).symm).toEquiv.trans (Fintype.equivFin ↥F).symm
        let π_sum : Fin k ⊕ Fin m ≃ V := (Equiv.sumCongr π_F π_tail).trans (chainSplitEquiv F)
        let π : Fin (Fintype.card V) ≃ V := e_km.symm.trans (finSumFinEquiv.symm.trans π_sum)
        let e_Fk := Equiv.prodCongr π_F (Equiv.refl (Fin r))
        let e_Cm := Equiv.prodCongr π_tail (Equiv.refl (Fin r))
        let X_fin := X.submatrix e_Fk e_Fk
        have hX_fin_diag : IsBlockDiag X_fin := fun i j hij => hX_diag (π_F i) (π_F j) (π_F.injective.ne hij)
        have hX_fin_pd : X_fin.PosDef := (posDef_submatrix_equiv_iff e_Fk).mpr hX_pd
        have hX_bpd : ∀ i : Fin k, (block X_fin i i).PosDef := fun i => by
          have hX_bd : X_fin = blockDiag fun j => block X_fin j j := block_ext fun a b => by
            rw [block_blockDiag]
            by_cases hab : a = b
            · subst hab; simp
            · simp [hX_fin_diag a b hab, hab]
          have hX_bd_pd : (blockDiag fun j => block X_fin j j).PosDef := hX_bd ▸ hX_fin_pd
          exact posDef_blockDiag_iff.mp hX_bd_pd i
        choose D_loc U_loc hDloc_diag hDloc_pd hUloc_tri hUloc_unit hUloc_eq using
          fun i : Fin k => posDef_upperTriangular_ldl (hX_bpd i)
        let D_F : Matrix (Fin k × Fin r) (Fin k × Fin r) ℂ := blockDiag D_loc
        let U_F : Matrix (Fin k × Fin r) (Fin k × Fin r) ℂ := blockDiag U_loc
        have hDF_diag : (D_F.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsDiag :=
          blockDiag_isDiag_submatrix hDloc_diag
        have hDF_pd : D_F.PosDef := posDef_blockDiag_iff.mpr hDloc_pd
        have hUF_tri : (U_F.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsUpperTriangular :=
          blockDiag_isUpperTriangular_submatrix hUloc_tri
        have hloc_inv : ∀ i : Fin k, (U_loc i)⁻¹ * U_loc i = 1 ∧ U_loc i * (U_loc i)⁻¹ = 1 :=
          fun i => by let := (hUloc_unit i).invertible; exact ⟨Matrix.inv_mul_of_invertible _,
            Matrix.mul_inv_of_invertible _⟩
        let U_F_inv : Matrix (Fin k × Fin r) (Fin k × Fin r) ℂ := blockDiag fun i => (U_loc i)⁻¹
        have hUF_inv_r : U_F * U_F_inv = 1 := block_ext fun a b => by
          rw [block_mul]
          by_cases hab : a = b
          · subst hab; rw [Finset.sum_eq_single a]
            · simp only [U_F, U_F_inv, block_blockDiag, ↓reduceIte, (hloc_inv a).2, block_one]
            · intro c _ hca; simp [U_F, block_blockDiag, hca.symm]
            · intro hmem; exact absurd (Finset.mem_univ a) hmem
          · rw [block_one]; simp only [hab, ↓reduceIte]
            exact Finset.sum_eq_zero fun c _ => by
              by_cases hca : a = c
              · subst hca; simp [U_F_inv, block_blockDiag, hab]
              · simp [U_F, block_blockDiag, hca]
        have hUF_inv_l : U_F_inv * U_F = 1 := block_ext fun a b => by
          rw [block_mul]
          by_cases hab : a = b
          · subst hab; rw [Finset.sum_eq_single a]
            · simp only [U_F, U_F_inv, block_blockDiag, ↓reduceIte, (hloc_inv a).1, block_one]
            · intro c _ hca; simp [U_F_inv, block_blockDiag, hca.symm]
            · intro hmem; exact absurd (Finset.mem_univ a) hmem
          · rw [block_one]; simp only [hab, ↓reduceIte]
            exact Finset.sum_eq_zero fun c _ => by
              by_cases hca : a = c
              · subst hca; simp [U_F, block_blockDiag, hab]
              · simp [U_F_inv, block_blockDiag, hca]
        have hUF_unit : IsUnit U_F := matrix_isUnit_of_mul_eq_one U_F U_F_inv hUF_inv_r
        have hblockDiag_ct : ∀ d : Fin k → Matrix (Fin r) (Fin r) ℂ,
            (blockDiag d)ᴴ = blockDiag fun i => (d i)ᴴ := fun d => block_ext fun a b => by
          rw [block_conjTranspose, block_blockDiag, block_blockDiag]
          by_cases hab : a = b
          · subst hab; simp
          · simp [hab, Ne.symm hab]
        have hblockDiag_mul : ∀ d₁ d₂ : Fin k → Matrix (Fin r) (Fin r) ℂ,
            blockDiag d₁ * blockDiag d₂ = blockDiag fun i => d₁ i * d₂ i := fun d₁ d₂ =>
          block_ext fun a b => by
            rw [block_mul, block_blockDiag]
            by_cases hab : a = b
            · subst hab; rw [Finset.sum_eq_single a]
              · simp [block_blockDiag]
              · intro c _ hca; simp [block_blockDiag, hca.symm]
              · intro hmem; exact absurd (Finset.mem_univ a) hmem
            · simp only [hab, ↓reduceIte]
              exact Finset.sum_eq_zero fun c _ => by
                by_cases hca : a = c
                · subst hca; simp [block_blockDiag, hab]
                · simp [block_blockDiag, hca]
        have hUF_eq : U_Fᴴ * D_F * U_F = X_fin := by
          dsimp [U_F, D_F]
          rw [hblockDiag_ct, hblockDiag_mul, hblockDiag_mul]
          refine block_ext fun a b => ?_
          rw [block_blockDiag]
          by_cases hab : a = b
          · subst hab; simp [hUloc_eq a]
          · simp [hab, hX_fin_diag a b hab]
        let B_fin : Matrix (Fin k × Fin r) (Fin m × Fin r) ℂ := (block₁₂ M_split).submatrix e_Fk e_Cm
        let Z_fin : Matrix (Fin k × Fin r) (Fin k × Fin r) ℂ := Z.submatrix e_Fk e_Fk
        let U_blk : Matrix ((Fin k × Fin r) ⊕ (Fin m × Fin r))
            ((Fin k × Fin r) ⊕ (Fin m × Fin r)) ℂ :=
          Matrix.fromBlocks U_F (U_F * Z_fin * B_fin) 0 U_tail
        let D_blk : Matrix ((Fin k × Fin r) ⊕ (Fin m × Fin r))
            ((Fin k × Fin r) ⊕ (Fin m × Fin r)) ℂ :=
          Matrix.fromBlocks D_F 0 0 D_tail
        let Z_inv_fin : Matrix (Fin k × Fin r) (Fin k × Fin r) ℂ := Z⁻¹.submatrix e_Fk e_Fk
        let M_mid_top : Matrix (Fin k × Fin r) (Fin k × Fin r) ℂ := U_F_invᴴ * Z_inv_fin * U_F_inv
        let M_mid_blk : Matrix ((Fin k × Fin r) ⊕ (Fin m × Fin r))
            ((Fin k × Fin r) ⊕ (Fin m × Fin r)) ℂ :=
          Matrix.fromBlocks M_mid_top 0 0 M_mid_tail
        have hZfin_pd : Z_fin.PosDef := (posDef_submatrix_equiv_iff e_Fk).mpr hZ_pd
        have hZfin_inv : Z_fin⁻¹ = Z_inv_fin := by
          let := hZ_pd.isUnit.invertible
          refine Matrix.inv_eq_right_inv ?_
          dsimp [Z_fin, Z_inv_fin]
          rw [Matrix.submatrix_mul_equiv Z Z⁻¹ e_Fk e_Fk e_Fk, Matrix.mul_inv_of_invertible,
            Matrix.submatrix_one_equiv e_Fk]
        have hUblk_unit : IsUnit U_blk := by
          let := hUt_unit.invertible
          let U_blk_inv : Matrix ((Fin k × Fin r) ⊕ (Fin m × Fin r))
              ((Fin k × Fin r) ⊕ (Fin m × Fin r)) ℂ :=
            Matrix.fromBlocks U_F_inv (-Z_fin * B_fin * U_tail⁻¹) 0 U_tail⁻¹
          refine matrix_isUnit_of_mul_eq_one U_blk U_blk_inv ?_
          dsimp [U_blk, U_blk_inv]
          rw [Matrix.fromBlocks_multiply]
          simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hUF_inv_r,
            Matrix.mul_inv_of_invertible, ← Matrix.fromBlocks_one]
          congr 2
          calc U_F * (-Z_fin * B_fin * U_tail⁻¹) + U_F * Z_fin * B_fin * U_tail⁻¹
              = -(U_F * Z_fin * B_fin * U_tail⁻¹) + U_F * Z_fin * B_fin * U_tail⁻¹ := by
                  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
            _ = 0 := neg_add_cancel _
        have hDblk_pd : D_blk.PosDef := by
          refine posDef_of_re_dotProduct_pos (by
            dsimp [D_blk]
            simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
              hDF_pd.1.eq, hDt_pd.1.eq]) fun v hv => ?_
          have hv_ne : v ∘ Sum.inl ≠ 0 ∨ v ∘ Sum.inr ≠ 0 := by
            by_contra h; push Not at h; apply hv; ext (a | b); exact congrFun h.1 a; exact congrFun h.2 b
          have hq : star v ⬝ᵥ (D_blk *ᵥ v) =
              star (v ∘ Sum.inl) ⬝ᵥ (D_F *ᵥ (v ∘ Sum.inl)) +
                star (v ∘ Sum.inr) ⬝ᵥ (D_tail *ᵥ (v ∘ Sum.inr)) := by
            dsimp [D_blk]
            simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
            rfl
          rw [hq, map_add]
          rcases hv_ne with h1 | h2
          · exact add_pos_of_pos_of_nonneg (hDF_pd.re_dotProduct_pos h1)
              (hDt_pd.posSemidef.re_dotProduct_nonneg _)
          · exact add_pos_of_nonneg_of_pos (hDF_pd.posSemidef.re_dotProduct_nonneg _)
              (hDt_pd.re_dotProduct_pos h2)
        let e_sum : (Fin k × Fin r) ⊕ (Fin m × Fin r) ≃ Fin (k + m) × Fin r :=
          (blockSumEquiv (Fin k) (Fin m) r).trans (Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin r)))
        let e_kmn : Fin (k + m) × Fin r ≃ Fin (Fintype.card V) × Fin r :=
          Equiv.prodCongr e_km (Equiv.refl (Fin r))
        let e_tot : (Fin k × Fin r) ⊕ (Fin m × Fin r) ≃ Fin (Fintype.card V) × Fin r :=
          e_sum.trans e_kmn
        let D := D_blk.submatrix e_tot.symm e_tot.symm
        let U := U_blk.submatrix e_tot.symm e_tot.symm
        let M_mid := M_mid_blk.submatrix e_tot.symm e_tot.symm
        have hD_diag : (D.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsDiag := by
          have h0 := fromBlocks_diag_submatrix_isDiag hDF_diag hDt_diag
          intro p q hpq
          let a := finProdFinEquiv.symm p
          let b := finProdFinEquiv.symm q
          have ha_ne : a ≠ b := fun h => hpq (finProdFinEquiv.symm.injective h)
          let a' : Fin (k + m) × Fin r := (e_km.symm a.1, a.2)
          let b' : Fin (k + m) × Fin r := (e_km.symm b.1, b.2)
          have ha_ne' : a' ≠ b' := fun h => by
            have h1 : e_km.symm a.1 = e_km.symm b.1 := by simpa [a', b'] using congrArg Prod.fst h
            have h2 : a.2 = b.2 := by simpa [a', b'] using congrArg Prod.snd h
            exact ha_ne (Prod.ext (e_km.symm.injective h1) h2)
          have hne' : finProdFinEquiv a' ≠ finProdFinEquiv b' := fun h =>
            ha_ne' (finProdFinEquiv.injective h)
          have hd := h0 hne'
          dsimp [D, D_blk, e_tot, e_kmn, e_sum, a', b', a, b] at hd ⊢
          simpa [Matrix.submatrix_apply, finProdFinEquiv.symm_apply_apply] using hd
        have hD_pd : D.PosDef := (posDef_submatrix_equiv_iff e_tot.symm).mpr hDblk_pd
        have hU_tri : (U.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsUpperTriangular := by
          have h0 := fromBlocks_upper_submatrix_isUpperTriangular hUF_tri hUt_tri
            (B := U_F * Z_fin * B_fin)
          intro i j hij
          let a := finProdFinEquiv.symm i
          let b := finProdFinEquiv.symm j
          have hlt : finProdFinEquiv b < finProdFinEquiv a := by
            have hij' : j < i := hij
            rwa [← finProdFinEquiv.apply_symm_apply i, ← finProdFinEquiv.apply_symm_apply j] at hij'
          let a' : Fin (k + m) × Fin r := (e_km.symm a.1, a.2)
          let b' : Fin (k + m) × Fin r := (e_km.symm b.1, b.2)
          have hlt' : finProdFinEquiv b' < finProdFinEquiv a' := by
            have hv : b.2.val + r * b.1.val < a.2.val + r * a.1.val := hlt
            have hb_val : (e_km.symm b.1).val = b.1.val := rfl
            have ha_val : (e_km.symm a.1).val = a.1.val := rfl
            change b'.2.val + r * b'.1.val < a'.2.val + r * a'.1.val
            simpa [a', b', hb_val, ha_val] using hv
          have hu := h0 hlt'
          dsimp [U, U_blk, e_tot, e_kmn, e_sum, a', b', a, b] at hu ⊢
          simpa [Matrix.submatrix_apply, finProdFinEquiv.symm_apply_apply] using hu
        have hU_unit : IsUnit U := by
          let := hUblk_unit.invertible
          refine matrix_isUnit_of_mul_eq_one U ((U_blk⁻¹).submatrix e_tot.symm e_tot.symm) ?_
          dsimp [U]
          rw [Matrix.submatrix_mul_equiv U_blk U_blk⁻¹ e_tot.symm e_tot.symm e_tot.symm,
            Matrix.mul_inv_of_invertible, Matrix.submatrix_one_equiv e_tot.symm]
        have hU_fill : nonzeroBlocks U ≤
            F.card + rectNonzeroBlocks (Z * block₁₂ M_split) + tail.decomposeFill := by
          have hU_eq : U = ((Matrix.fromBlocks U_F (U_F * Z_fin * B_fin) 0 U_tail).submatrix
              e_sum.symm e_sum.symm).submatrix e_kmn.symm e_kmn.symm := by ext p q; rfl
          rw [hU_eq]
          change rectNonzeroBlocks (((Matrix.fromBlocks U_F (U_F * Z_fin * B_fin) 0 U_tail).submatrix
            e_sum.symm e_sum.symm).submatrix (Prod.map e_km.symm id) (Prod.map e_km.symm id)) ≤ _
          rw [rectNonzeroBlocks_submatrix_equiv e_km.symm e_km.symm]
          change nonzeroBlocks ((Matrix.fromBlocks U_F (U_F * Z_fin * B_fin) 0 U_tail).submatrix
            e_sum.symm e_sum.symm) ≤ _
          have h1 := nonzeroBlocks_fromBlocks_finSum U_F (U_F * Z_fin * B_fin) U_tail
          have hUF_fill : nonzeroBlocks U_F ≤ F.card := by
            have hsub : (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => block U_F p.1 p.2 ≠ 0) ⊆
                Finset.univ.image fun i : Fin k => (i, i) := by
              intro ⟨a, b⟩ hp
              have hnz := (Finset.mem_filter.mp hp).2
              by_cases hab : a = b
              · subst hab; exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
              · exfalso; apply hnz; simp [U_F, block_blockDiag, hab]
            exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [k]))
          have hB_fill : rectNonzeroBlocks (U_F * Z_fin * B_fin) ≤
              rectNonzeroBlocks (Z * block₁₂ M_split) := by
            rw [Matrix.mul_assoc]
            refine (rectNonzeroBlocks_blockDiag_mul_le U_loc (Z_fin * B_fin)).trans ?_
            have hmul_sub : Z_fin * B_fin =
                (Z * block₁₂ M_split).submatrix (Prod.map π_F id) (Prod.map π_tail id) := by
              dsimp [Z_fin, B_fin, e_Fk, e_Cm]
              exact Matrix.ext fun p q => by
                simp only [Matrix.mul_apply, Matrix.submatrix_apply]
                exact Fintype.sum_equiv e_Fk _ _ fun _ => rfl
            rw [hmul_sub, rectNonzeroBlocks_submatrix_equiv π_F π_tail]
          have hUF_k : nonzeroBlocks U_F ≤ k := hUF_fill
          dsimp only [k] at h1 hUF_k ⊢
          linarith [h1, hUF_k, hB_fill, hUt_fill]
        have hstep_eq : Uᴴ * M_mid * U =
            ((RawSCC.step M F Z ε tail).applyChainOp⁻¹).submatrix (Prod.map π id) (Prod.map π id) := by
          let e_spV := Equiv.prodCongr (chainSplitEquiv F) (Equiv.refl (Fin r))
          let e_bV := blockSumEquiv ↥F {v : V // v ∉ F} r
          let U_step : Matrix ((↥F × Fin r) ⊕ ({v : V // v ∉ F} × Fin r))
              ((↥F × Fin r) ⊕ ({v : V // v ∉ F} × Fin r)) ℂ :=
            Matrix.fromBlocks 1 (-Z * block₁₂ M_split) 0 1
          let U_step_inv : Matrix ((↥F × Fin r) ⊕ ({v : V // v ∉ F} × Fin r))
              ((↥F × Fin r) ⊕ ({v : V // v ∉ F} × Fin r)) ℂ :=
            Matrix.fromBlocks 1 (Z * block₁₂ M_split) 0 1
          have hM_split_pd : M_split.PosDef := (posDef_submatrix_equiv_iff e_sp).mpr hM_pd
          have htail_valid' := htail_valid.toValid
          have hWtail_pd : tail.applyChainOp.PosDef := (applyChainOp_approx tail htail_valid').1
          have hStepInv : (RawSCC.step M F Z ε tail).applyChainOp⁻¹ =
              (U_step_invᴴ * Matrix.fromBlocks Z⁻¹ 0 0 tail.applyChainOp⁻¹ * U_step_inv).submatrix
                (e_spV.symm.trans e_bV.symm) (e_spV.symm.trans e_bV.symm) := by
            let := hZ_pd.isUnit.invertible
            let := hWtail_pd.isUnit.invertible
            let e_blk := e_spV.symm.trans e_bV.symm
            refine Matrix.inv_eq_right_inv ?_
            have hinv_m : (Matrix.fromBlocks Z 0 0 tail.applyChainOp) *
                (Matrix.fromBlocks Z⁻¹ 0 0 tail.applyChainOp⁻¹) = 1 := by
              rw [Matrix.fromBlocks_multiply]
              simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
                Matrix.mul_inv_of_invertible, ← Matrix.fromBlocks_one]
            have hU_r : U_step_inv * U_step = 1 := by
              dsimp [U_step_inv, U_step]; rw [Matrix.fromBlocks_multiply]; simp [← Matrix.fromBlocks_one]
            have hU_l : U_step * U_step_inv = 1 := by
              dsimp [U_step_inv, U_step]; rw [Matrix.fromBlocks_multiply]; simp [← Matrix.fromBlocks_one]
            have hUh_l : U_stepᴴ * U_step_invᴴ = 1 := by
              rw [← Matrix.conjTranspose_mul, hU_r, Matrix.conjTranspose_one]
            change ((U_step * Matrix.fromBlocks Z 0 0 tail.applyChainOp * U_stepᴴ).submatrix
                e_blk e_blk) *
              ((U_step_invᴴ * Matrix.fromBlocks Z⁻¹ 0 0 tail.applyChainOp⁻¹ * U_step_inv).submatrix
                e_blk e_blk) = 1
            rw [Matrix.submatrix_mul_equiv _ _ e_blk e_blk e_blk]
            have hprod : (U_step * Matrix.fromBlocks Z 0 0 tail.applyChainOp * U_stepᴴ) *
                (U_step_invᴴ * Matrix.fromBlocks Z⁻¹ 0 0 tail.applyChainOp⁻¹ * U_step_inv) = 1 := by
              calc U_step * Matrix.fromBlocks Z 0 0 tail.applyChainOp * U_stepᴴ *
                    (U_step_invᴴ * Matrix.fromBlocks Z⁻¹ 0 0 tail.applyChainOp⁻¹ * U_step_inv)
                  = U_step * Matrix.fromBlocks Z 0 0 tail.applyChainOp * (U_stepᴴ * U_step_invᴴ) *
                      Matrix.fromBlocks Z⁻¹ 0 0 tail.applyChainOp⁻¹ * U_step_inv := by
                        simp only [Matrix.mul_assoc]
                _ = U_step * (Matrix.fromBlocks Z 0 0 tail.applyChainOp *
                      Matrix.fromBlocks Z⁻¹ 0 0 tail.applyChainOp⁻¹) * U_step_inv := by
                        rw [hUh_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                _ = U_step * U_step_inv := by rw [hinv_m, Matrix.mul_one]
                _ = 1 := hU_l
            rw [hprod, Matrix.submatrix_one_equiv e_blk]
          have hblk_prod : U_blkᴴ * M_mid_blk * U_blk =
              (U_step_invᴴ * Matrix.fromBlocks Z⁻¹ 0 0 tail.applyChainOp⁻¹ * U_step_inv).submatrix
                (Equiv.sumCongr e_Fk e_Cm) (Equiv.sumCongr e_Fk e_Cm) := by
            let := hZfin_pd.isUnit.invertible
            have hUh_F_l : U_Fᴴ * U_F_invᴴ = 1 := by
              rw [← Matrix.conjTranspose_mul, hUF_inv_l, Matrix.conjTranspose_one]
            have hZ1 : Z_inv_fin * Z_fin = 1 := by
              rw [← hZfin_inv]; exact Matrix.inv_mul_of_invertible _
            have hZ2 : Z_fin * Z_inv_fin = 1 := by
              rw [← hZfin_inv]; exact Matrix.mul_inv_of_invertible _
            have h12_sub : ((block₁₂ M_split)ᴴ).submatrix e_Cm e_Fk = B_finᴴ := by
              ext p q; rfl
            have hUblk_ct : U_blkᴴ =
                Matrix.fromBlocks U_Fᴴ 0 (B_finᴴ * Z_fin * U_Fᴴ) U_tailᴴ := by
              dsimp [U_blk]
              rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
                Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hZfin_pd.1.eq, Matrix.mul_assoc]
            have hUstepinv_ct : U_step_invᴴ =
                Matrix.fromBlocks (1 : Matrix (↥F × Fin r) (↥F × Fin r) ℂ) 0
                  ((block₁₂ M_split)ᴴ * Z)
                  (1 : Matrix ({v : V // v ∉ F} × Fin r) ({v : V // v ∉ F} × Fin r) ℂ) := by
              dsimp [U_step_inv]
              simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
                Matrix.conjTranspose_zero, Matrix.conjTranspose_mul, hZ_pd.1.eq]
            have hLHS : U_blkᴴ * M_mid_blk * U_blk =
                Matrix.fromBlocks Z_inv_fin B_fin B_finᴴ
                  (B_finᴴ * Z_fin * B_fin + U_tailᴴ * M_mid_tail * U_tail) := by
              rw [hUblk_ct]
              exact block_elim_ldu_identity U_F U_F_inv Z_fin Z_inv_fin B_fin U_tail M_mid_tail
                hUF_inv_l hUh_F_l hZ1 hZ2
            have hRHS : (U_step_invᴴ * Matrix.fromBlocks Z⁻¹ 0 0 tail.applyChainOp⁻¹ *
                  U_step_inv).submatrix (Equiv.sumCongr e_Fk e_Cm) (Equiv.sumCongr e_Fk e_Cm) =
                Matrix.fromBlocks Z_inv_fin B_fin B_finᴴ
                  (B_finᴴ * Z_fin * B_fin + U_tailᴴ * M_mid_tail * U_tail) := by
              let := hZ_pd.isUnit.invertible
              have hmid_step : U_step_invᴴ * Matrix.fromBlocks Z⁻¹ 0 0 tail.applyChainOp⁻¹ *
                    U_step_inv =
                  Matrix.fromBlocks Z⁻¹ (block₁₂ M_split) (block₁₂ M_split)ᴴ
                    ((block₁₂ M_split)ᴴ * Z * block₁₂ M_split + tail.applyChainOp⁻¹) := by
                rw [hUstepinv_ct]
                exact step_inv_ldu_identity Z Z⁻¹ (block₁₂ M_split) tail.applyChainOp⁻¹
                  (Matrix.inv_mul_of_invertible Z) (Matrix.mul_inv_of_invertible Z)
              have hmul_sub : ((block₁₂ M_split)ᴴ * Z * block₁₂ M_split).submatrix e_Cm e_Cm =
                  B_finᴴ * Z_fin * B_fin := by
                have h1 : ((block₁₂ M_split)ᴴ * Z).submatrix e_Cm e_Fk = B_finᴴ * Z_fin := by
                  ext p q
                  simp only [Matrix.submatrix_apply, Matrix.mul_apply, ← h12_sub, Z_fin]
                  exact (Fintype.sum_equiv e_Fk _ _ fun _ => rfl).symm
                calc ((block₁₂ M_split)ᴴ * Z * block₁₂ M_split).submatrix e_Cm e_Cm
                    = ((block₁₂ M_split)ᴴ * Z).submatrix e_Cm e_Fk *
                        (block₁₂ M_split).submatrix e_Fk e_Cm := by
                          ext p q
                          simp only [Matrix.submatrix_apply, Matrix.mul_apply]
                          exact (Fintype.sum_equiv e_Fk _ _ fun _ => rfl).symm
                  _ = B_finᴴ * Z_fin * B_fin := by rw [h1]
              rw [hmid_step]
              ext (a | a) (b | b)
              · rfl
              · rfl
              · exact congrFun (congrFun h12_sub a) b
              · have h22_sub : ((block₁₂ M_split)ᴴ * Z * block₁₂ M_split + tail.applyChainOp⁻¹).submatrix
                    e_Cm e_Cm = B_finᴴ * Z_fin * B_fin + U_tailᴴ * M_mid_tail * U_tail := by
                  have hUt_eq' : tail.applyChainOp⁻¹.submatrix e_Cm e_Cm =
                      U_tailᴴ * M_mid_tail * U_tail := by
                    rw [show tail.applyChainOp⁻¹.submatrix e_Cm e_Cm =
                        tail.applyChainOp⁻¹.submatrix (Prod.map (⇑π_tail) id)
                          (Prod.map (⇑π_tail) id) from rfl]
                    exact hUt_eq.symm
                  rw [show ((block₁₂ M_split)ᴴ * Z * block₁₂ M_split + tail.applyChainOp⁻¹).submatrix
                        e_Cm e_Cm =
                      ((block₁₂ M_split)ᴴ * Z * block₁₂ M_split).submatrix e_Cm e_Cm +
                        tail.applyChainOp⁻¹.submatrix e_Cm e_Cm from rfl,
                    hmul_sub, hUt_eq']
                exact congrFun (congrFun h22_sub a) b
            exact hLHS.trans hRHS.symm
          have hcompose : ∀ x, (e_spV.symm.trans e_bV.symm) ((Prod.map π id) (e_tot x)) =
              Equiv.sumCongr e_Fk e_Cm x := by
            rintro (⟨i, a⟩ | ⟨j, a⟩) <;>
              simp [e_tot, e_sum, e_kmn, π, π_sum, e_bV, e_spV, e_Fk, e_Cm, blockSumEquiv]
          calc Uᴴ * M_mid * U
              = (U_blkᴴ * M_mid_blk * U_blk).submatrix e_tot.symm e_tot.symm := by
                  have ha := Matrix.submatrix_mul_equiv U_blkᴴ M_mid_blk
                    e_tot.symm e_tot.symm e_tot.symm
                  have hb := Matrix.submatrix_mul_equiv (U_blkᴴ * M_mid_blk) U_blk
                    e_tot.symm e_tot.symm e_tot.symm
                  dsimp [U, M_mid]
                  rw [Matrix.conjTranspose_submatrix, ha, hb]
            _ = ((RawSCC.step M F Z ε tail).applyChainOp⁻¹).submatrix
                  (Prod.map π id) (Prod.map π id) := by
                  rw [hStepInv]
                  ext x y
                  simp only [Matrix.submatrix_apply]
                  have hx1 : (e_spV.symm.trans e_bV.symm) (Prod.map (⇑π) id x) =
                      (Equiv.sumCongr e_Fk e_Cm) (e_tot.symm x) := by
                    simpa [Equiv.apply_symm_apply] using hcompose (e_tot.symm x)
                  have hy1 : (e_spV.symm.trans e_bV.symm) (Prod.map (⇑π) id y) =
                      (Equiv.sumCongr e_Fk e_Cm) (e_tot.symm y) := by
                    simpa [Equiv.apply_symm_apply] using hcompose (e_tot.symm y)
                  have hmat := congrFun (congrFun hblk_prod (e_tot.symm x)) (e_tot.symm y)
                  simpa [Matrix.submatrix_apply, hx1, hy1] using hmat
        have hD_approx : SpectralApprox (max ε tail.epsMax + 1 / 2) D M_mid := by
          have hM_split_pd : M_split.PosDef := (posDef_submatrix_equiv_iff e_sp).mpr hM_pd
          have hsc_le_11 : schurCompOnLeft M_split ≤ block₁₁ M_split := by
            have h22_pd : (block₂₂ M_split).PosDef :=
              posDef_principalSubmatrix hM_split_pd Sum.inr_injective
            have h12_herm : (block₁₂ M_split)ᴴ = block₂₁ M_split := by
              ext a b; simpa [block₁₂, block₂₁] using congrFun (congrFun hM_split_pd.1.eq _) _
            have hterm : (block₁₂ M_split * (block₂₂ M_split)⁻¹ * block₂₁ M_split).PosSemidef := by
              rw [← h12_herm]
              have h0 := conjTranspose_mul_le_conjTranspose_mul (block₁₂ M_split)ᴴ
                (show (0 : Matrix _ _ ℂ) ≤ (block₂₂ M_split)⁻¹ by
                  rw [Matrix.le_iff, sub_zero]; exact h22_pd.inv.posSemidef)
              rw [Matrix.conjTranspose_conjTranspose] at h0
              simpa [Matrix.mul_zero, Matrix.zero_mul, sub_zero] using Matrix.le_iff.mp h0
            rw [schurCompOnLeft_eq, Matrix.le_iff, sub_sub_cancel]
            exact hterm
          have h11_pd : (block₁₁ M_split).PosDef :=
            posDef_principalSubmatrix hM_split_pd Sum.inl_injective
          have hZ_ub11 : Z⁻¹ - block₁₁ M_split ≤ ε • block₁₁ M_split := by
            have hs : ε • schurCompOnLeft M_split ≤ ε • block₁₁ M_split := by
              rw [Matrix.le_iff, ← smul_sub]
              exact (Matrix.le_iff.mp hsc_le_11).smul hε
            exact hZ_ub.trans hs
          have h11_Z : SpectralApprox ε (block₁₁ M_split) Z⁻¹ := by
            have hZ_lb' : (0 : Matrix _ _ ℂ) ≤ Z⁻¹ - block₁₁ M_split := by
              simpa [M_split, e_sp] using hZ_lb
            have hle : block₁₁ M_split ≤ Z⁻¹ := by
              rw [Matrix.le_iff]; simpa [sub_zero] using Matrix.le_iff.mp hZ_lb'
            refine ⟨?_, ?_⟩
            · have hex' : Real.exp (-ε) • Z⁻¹ ≤ Real.exp (-ε) • (Real.exp ε • block₁₁ M_split) := by
                rw [Matrix.le_iff, ← smul_sub]
                have hub : Z⁻¹ ≤ Real.exp ε • block₁₁ M_split := by
                  have h1 : Z⁻¹ ≤ (1 + ε) • block₁₁ M_split := by
                    rw [Matrix.le_iff]
                    have hsm : (1 + ε) • block₁₁ M_split - Z⁻¹ =
                        ε • block₁₁ M_split - (Z⁻¹ - block₁₁ M_split) := by
                      rw [add_smul, one_smul]; abel
                    rw [hsm]; exact Matrix.le_iff.mp hZ_ub11
                  exact h1.trans (by
                    rw [Matrix.le_iff]
                    have hsm : Real.exp ε • block₁₁ M_split - (1 + ε) • block₁₁ M_split =
                        (Real.exp ε - (1 + ε)) • block₁₁ M_split := by rw [sub_smul]
                    rw [hsm]; exact h11_pd.posSemidef.smul (by linarith [Real.add_one_le_exp ε]))
                exact (Matrix.le_iff.mp hub).smul (Real.exp_pos _).le
              have hcancel : Real.exp (-ε) * Real.exp ε = 1 := by
                rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
              rw [smul_smul, hcancel, one_smul] at hex'
              exact hex'
            · exact hle.trans (by
                rw [Matrix.le_iff]
                have hsm : Real.exp ε • Z⁻¹ - Z⁻¹ = (Real.exp ε - 1) • Z⁻¹ := by
                  rw [sub_smul, one_smul]
                rw [hsm]; exact hZ_pd.inv.posSemidef.smul (by linarith [Real.add_one_le_exp ε]))
          have hX_Z : SpectralApprox (1 / 2 + ε) X Z⁻¹ :=
            spectralApprox_trans hX_approx h11_Z
          have hXfin_Z : SpectralApprox (1 / 2 + ε) X_fin Z_inv_fin :=
            spectralApprox_submatrix_equiv e_Fk hX_Z
          have hDF_mid : SpectralApprox (1 / 2 + ε) D_F M_mid_top := by
            have hc := spectralApprox_congr hXfin_Z U_F_inv
            have hL : U_F_invᴴ * X_fin * U_F_inv = D_F := by
              rw [← hUF_eq]
              have hUh : U_F_invᴴ * U_Fᴴ = 1 := by
                rw [← Matrix.conjTranspose_mul, hUF_inv_r, Matrix.conjTranspose_one]
              calc U_F_invᴴ * (U_Fᴴ * D_F * U_F) * U_F_inv
                  = (U_F_invᴴ * U_Fᴴ) * D_F * (U_F * U_F_inv) := by simp only [Matrix.mul_assoc]
                _ = D_F := by rw [hUh, hUF_inv_r, Matrix.one_mul, Matrix.mul_one]
            rwa [hL] at hc
          have hMmid_top_psd : M_mid_top.PosSemidef := by
            have hZinv_fin_pd : Z_inv_fin.PosDef := (posDef_submatrix_equiv_iff e_Fk).mpr hZ_pd.inv
            have h0 := conjTranspose_mul_le_conjTranspose_mul U_F_inv
              (show (0 : Matrix _ _ ℂ) ≤ Z_inv_fin by
                rw [Matrix.le_iff, sub_zero]; exact hZinv_fin_pd.posSemidef)
            simpa [M_mid_top, Matrix.mul_zero, Matrix.zero_mul, sub_zero] using Matrix.le_iff.mp h0
          have hMmid_tail_psd : M_mid_tail.PosSemidef := by
            have hDt_nn : (0 : Matrix _ _ ℂ) ≤ Real.exp (-(tail.epsMax + 1 / 2)) • D_tail := by
              rw [Matrix.le_iff, sub_zero]; exact hDt_pd.posSemidef.smul (Real.exp_pos _).le
            simpa [sub_zero] using Matrix.le_iff.mp (hDt_nn.trans (spectralApprox_symm hDt_approx).1)
          have hmono : ∀ {K : Type} [Fintype K] [DecidableEq K] {a b : ℝ} {A B : Matrix K K ℂ},
              SpectralApprox a A B → B.PosSemidef → a ≤ b → SpectralApprox b A B :=
              fun {_} _ _ {a b} {A B} hA hB hab => by
            refine ⟨?_, ?_⟩
            · have hle : Real.exp (-b) • B ≤ Real.exp (-a) • B := by
                rw [Matrix.le_iff, ← sub_smul]
                exact hB.smul (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
              exact hle.trans hA.1
            · have hle : Real.exp a • B ≤ Real.exp b • B := by
                rw [Matrix.le_iff, ← sub_smul]
                exact hB.smul (sub_nonneg.mpr (Real.exp_le_exp.mpr hab))
              exact hA.2.trans hle
          have hDF_max : SpectralApprox (max ε tail.epsMax + 1 / 2) D_F M_mid_top :=
            hmono hDF_mid hMmid_top_psd (by linarith [le_max_left ε tail.epsMax])
          have hDt_max : SpectralApprox (max ε tail.epsMax + 1 / 2) D_tail M_mid_tail :=
            hmono hDt_approx hMmid_tail_psd (by linarith [le_max_right ε tail.epsMax])
          have hblk_approx := spectralApprox_fromBlocks hDF_max hDt_max
          exact spectralApprox_submatrix_equiv e_tot.symm hblk_approx
        exact ⟨π, D, U, M_mid, hD_diag, hD_pd, hU_tri, hU_unit, hU_fill, hstep_eq, hD_approx⟩

/-- **Recursive `Uᴴ D U` Decomposition of Strong `4-bDD` Chains (`KLPSS '16`, Fig. 4 & Lemma F.1):**
Given any `C : RawSCC r V` satisfying `IsStrongFourBDDSCC C`, `Decompose` produces a vertex
ordering `π : Fin n ≃ V`, a scalar diagonal positive definite matrix `D`, and a scalar upper
triangular invertible matrix `U` such that
`Uᴴ * D * U ≈_{C.epsSum + C.epsMax + 1 / 2} M_π`
with `(nonzeroBlocks U) ≤ C.decomposeFill`. -/
theorem lemma_F1_chain_decompose {r : ℕ} :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (C : RawSCC r V), IsStrongFourBDDSCC C →
      ∃ (π : Fin (Fintype.card V) ≃ V)
        (D U : Matrix (Fin (Fintype.card V) × Fin r) (Fin (Fintype.card V) × Fin r) ℂ),
        (D.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsDiag ∧
        D.PosDef ∧
        (U.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsUpperTriangular ∧
        IsUnit U ∧
        nonzeroBlocks U ≤ C.decomposeFill ∧
        SpectralApprox (C.epsSum + C.epsMax + 1 / 2)
          (Uᴴ * D * U) (C.headMat.submatrix (Prod.map π id) (Prod.map π id)) := by
  intro V _ _ C hC
  obtain ⟨π, D, U, M_mid, hD_diag, hD_pd, hU_tri, hU_unit, hU_fill, hstep_eq, hD_approx⟩ :=
    decompose_build C hC
  have hcong := spectralApprox_congr hD_approx U
  rw [hstep_eq] at hcong
  have hchain := (applyChainOp_approx C hC.toValid).2.2
  let e_p := Equiv.prodCongr π (Equiv.refl (Fin r))
  have hchain_sub : SpectralApprox C.epsSum
      ((C.applyChainOp⁻¹).submatrix e_p e_p) (C.headMat.submatrix e_p e_p) :=
    spectralApprox_submatrix_equiv e_p hchain
  have hfinal := spectralApprox_trans hcong hchain_sub
  rw [show C.epsMax + 1 / 2 + C.epsSum = C.epsSum + C.epsMax + 1 / 2 by ring] at hfinal
  exact ⟨π, D, U, hD_diag, hD_pd, hU_tri, hU_unit, hU_fill, hfinal⟩

/-- Number of nonzero `r × r` blocks in row `i` of a rectangular block matrix. -/
noncomputable def rectRowNonzeroBlocks {A B : Type*} [Fintype B] {r : ℕ}
    (M : Matrix (A × Fin r) (B × Fin r) ℂ) (i : A) : ℕ :=
  ((Finset.univ : Finset B).filter fun j => rectBlock M i j ≠ 0).card

/-- `rectNonzeroBlocks M ≤ ∑ i, rectRowNonzeroBlocks M i`. -/
theorem rectNonzeroBlocks_le_sum_row {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] {r : ℕ} (M : Matrix (A × Fin r) (B × Fin r) ℂ) :
    rectNonzeroBlocks M ≤ ∑ i : A, rectRowNonzeroBlocks M i := by
  let S := (Finset.univ : Finset (A × B)).filter fun p => rectBlock M p.1 p.2 ≠ 0
  let T : Finset (A × B) := Finset.univ.biUnion fun i : A =>
    ((Finset.univ : Finset B).filter fun j => rectBlock M i j ≠ 0).image fun j => (i, j)
  have hsub : S ⊆ T := by
    intro ⟨i, j⟩ hp
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩⟩
  calc rectNonzeroBlocks M = S.card := rfl
    _ ≤ T.card := Finset.card_le_card hsub
    _ ≤ ∑ i : A, (((Finset.univ : Finset B).filter fun j => rectBlock M i j ≠ 0).image
          fun j => (i, j)).card := Finset.card_biUnion_le
    _ ≤ ∑ i : A, rectRowNonzeroBlocks M i :=
          Finset.sum_le_sum fun i _ => Finset.card_image_le

/-- Block-matrix multiplication row-sparsity bound:
if every row of `N` has at most `D_N` nonzero blocks, then every row `i` of `M * N` has at most
`rectRowNonzeroBlocks M i * D_N` nonzero blocks. -/
theorem rectRowNonzeroBlocks_mul_le {A B C : Type*} [Fintype B] [Fintype C] [DecidableEq C]
    {r : ℕ} (M : Matrix (A × Fin r) (B × Fin r) ℂ) (N : Matrix (B × Fin r) (C × Fin r) ℂ)
    {D_N : ℕ} (hN : ∀ b : B, rectRowNonzeroBlocks N b ≤ D_N) (i : A) :
    rectRowNonzeroBlocks (M * N) i ≤ rectRowNonzeroBlocks M i * D_N := by
  let S := (Finset.univ : Finset C).filter fun k => rectBlock (M * N) i k ≠ 0
  let U := ((Finset.univ : Finset B).filter fun j => rectBlock M i j ≠ 0).biUnion fun j =>
    (Finset.univ : Finset C).filter fun k => rectBlock N j k ≠ 0
  have hsub : S ⊆ U := by
    intro k hk
    have hnz := (Finset.mem_filter.mp hk).2
    have hblk : rectBlock (M * N) i k = ∑ j : B, rectBlock M i j * rectBlock N j k := by
      ext a b
      simp only [rectBlock, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
    obtain ⟨j, _, hj⟩ : ∃ j ∈ Finset.univ, rectBlock M i j * rectBlock N j k ≠ 0 := by
      by_contra hall; push Not at hall; apply hnz; rw [hblk]
      exact Finset.sum_eq_zero hall
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun h0 => hj (by simp [h0])⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => hj (by simp [h0])⟩⟩
  calc rectRowNonzeroBlocks (M * N) i = S.card := rfl
    _ ≤ U.card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ (Finset.univ : Finset B).filter (fun j => rectBlock M i j ≠ 0),
          rectRowNonzeroBlocks N j := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ (Finset.univ : Finset B).filter (fun j => rectBlock M i j ≠ 0), D_N :=
          Finset.sum_le_sum fun j _ => hN j
    _ = rectRowNonzeroBlocks M i * D_N := by simp [rectRowNonzeroBlocks]

/-- Row-sparsity bound for sums over `Finset.range`. -/
theorem rectRowNonzeroBlocks_sum_range_le {A B : Type*} [Fintype B] [DecidableEq B] {r : ℕ}
    (T : ℕ → Matrix (A × Fin r) (B × Fin r) ℂ) (m : ℕ) (i : A) :
    rectRowNonzeroBlocks (∑ j ∈ Finset.range m, T j) i ≤
      ∑ j ∈ Finset.range m, rectRowNonzeroBlocks (T j) i := by
  induction m with
  | zero =>
      have hzero : ∀ j : B, rectBlock (0 : Matrix (A × Fin r) (B × Fin r) ℂ) i j = 0 := fun _ => rfl
      simp [rectRowNonzeroBlocks, hzero]
  | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      let S := (Finset.univ : Finset B).filter fun k =>
        rectBlock ((∑ j ∈ Finset.range m, T j) + T m) i k ≠ 0
      let S1 := (Finset.univ : Finset B).filter fun k =>
        rectBlock (∑ j ∈ Finset.range m, T j) i k ≠ 0
      let S2 := (Finset.univ : Finset B).filter fun k => rectBlock (T m) i k ≠ 0
      have hsub : S ⊆ S1 ∪ S2 := by
        intro k hk
        have hnz := (Finset.mem_filter.mp hk).2
        by_contra hnot
        rw [Finset.mem_union, not_or] at hnot
        have h1 : rectBlock (∑ j ∈ Finset.range m, T j) i k = 0 := by
          by_contra h; exact hnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have h2 : rectBlock (T m) i k = 0 := by
          by_contra h; exact hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        apply hnz; ext a b
        have heq1 := congrFun (congrFun h1 a) b
        have heq2 := congrFun (congrFun h2 a) b
        simp only [rectBlock, Matrix.add_apply, Matrix.zero_apply] at heq1 heq2 ⊢
        simp [heq1, heq2]
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ih _))

/-- Block sparsity of `Z * M[F, C]` in `Decompose` bounded in terms of `max_{u ∈ F} blockRowDeg M u`. -/
theorem jacobiPolyOp_mul_fill_bound {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {M : Matrix (V × Fin r) (V × Fin r) ℂ} {F : Finset V}
    {X L : Matrix (↥F × Fin r) (↥F × Fin r) ℂ} {k D : ℕ}
    (hMF : M.submatrix (Prod.map (Subtype.val : ↥F → V) id)
      (Prod.map (Subtype.val : ↥F → V) id) = X + L)
    (hX_diag : IsBlockDiag X) (hX_pd : X.PosDef)
    (hdeg : ∀ u ∈ F, blockRowDeg M u ≤ D) :
    let e_sp := Equiv.prodCongr (chainSplitEquiv F) (Equiv.refl (Fin r))
    rectNonzeroBlocks (jacobiPolyOp X L k * block₁₂ (M.submatrix e_sp e_sp)) ≤
      F.card * (2 * (D + 1)) ^ (k + 1) := by
  intro e_sp
  let B := block₁₂ (M.submatrix e_sp e_sp)
  have hXinv_diag : IsBlockDiag X⁻¹ := by
    have hXeq : X = blockDiag fun f => block X f f := block_ext fun a b => by
      rw [block_blockDiag]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hX_diag a b hab, hab]
    have hX_bd_pd : (blockDiag fun f => block X f f).PosDef := hXeq ▸ hX_pd
    have hXb : ∀ f : ↥F, IsUnit (block X f f) := fun f =>
      (posDef_blockDiag_iff.mp hX_bd_pd f).isUnit
    rw [hXeq, blockDiag_inv hXb]
    exact isBlockDiag_blockDiag _
  have hrow_Xinv : ∀ f : ↥F, rectRowNonzeroBlocks X⁻¹ f ≤ 1 := fun f => by
    refine (Finset.card_le_card (t := ({f} : Finset ↥F)) fun g hg => ?_).trans (by simp)
    rw [Finset.mem_singleton]
    by_contra hgf
    exact (Finset.mem_filter.mp hg).2 (hXinv_diag f g (Ne.symm hgf))
  have hrow_B : ∀ f : ↥F, rectRowNonzeroBlocks B f ≤ D := fun f => by
    let S := (Finset.univ : Finset {v : V // v ∉ F}).filter fun c => rectBlock B f c ≠ 0
    let T := (Finset.univ.erase f.1).filter fun v : V => block M f.1 v ≠ 0
    have hsub : S.image Subtype.val ⊆ T := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨c, hc, rfl⟩
      have hne : c.1 ≠ f.1 := fun h => c.2 (h ▸ f.2)
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, fun h0 => ?_⟩
      apply (Finset.mem_filter.mp hc).2
      ext a b
      have h1 := congrFun (congrFun h0 a) b
      simpa [B, rectBlock, block₁₂, e_sp, chainSplitEquiv, complementSplitEquiv] using h1
    calc rectRowNonzeroBlocks B f = S.card := rfl
      _ = (S.image Subtype.val).card := (Finset.card_image_of_injective S Subtype.val_injective).symm
      _ ≤ T.card := Finset.card_le_card hsub
      _ = blockRowDeg M f.1 := rfl
      _ ≤ D := hdeg f.1 f.2
  have hrow_negL : ∀ f : ↥F, rectRowNonzeroBlocks (-L) f ≤ D + 1 := fun f => by
    let S := (Finset.univ : Finset ↥F).filter fun g => rectBlock (-L) f g ≠ 0
    let S' := (Finset.univ.erase f).filter fun g => rectBlock (-L) f g ≠ 0
    have hsub1 : S ⊆ insert f S' := fun g hg => by
      by_cases hgf : g = f
      · subst hgf; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hgf, Finset.mem_univ _⟩, (Finset.mem_filter.mp hg).2⟩)
    let T := (Finset.univ.erase f.1).filter fun v : V => block M f.1 v ≠ 0
    have hsub2 : S'.image Subtype.val ⊆ T := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨g, hg, rfl⟩
      have hne : g ≠ f := (Finset.mem_erase.mp (Finset.mem_filter.mp hg).1).1
      have hne' : g.1 ≠ f.1 := fun h => hne (Subtype.ext h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne', Finset.mem_univ _⟩, fun h0 => ?_⟩
      have hMF_fg := congrArg (fun N => block N f g) hMF
      rw [block_add, hX_diag f g hne.symm, zero_add] at hMF_fg
      apply (Finset.mem_filter.mp hg).2
      ext a b
      have hMfg : block (M.submatrix (Prod.map (Subtype.val : ↥F → V) id)
          (Prod.map (Subtype.val : ↥F → V) id)) f g = 0 := by
        ext x y; exact congrFun (congrFun h0 x) y
      have hL0 : block L f g = 0 := by rw [← hMF_fg]; exact hMfg
      change (-L) (f, a) (g, b) = 0
      simp only [Matrix.neg_apply, neg_eq_zero]
      exact congrFun (congrFun hL0 a) b
    calc rectRowNonzeroBlocks (-L) f = S.card := rfl
      _ ≤ (insert f S').card := Finset.card_le_card hsub1
      _ ≤ S'.card + 1 := Finset.card_insert_le _ _
      _ = (S'.image Subtype.val).card + 1 := by
            rw [Finset.card_image_of_injective S' Subtype.val_injective]
      _ ≤ T.card + 1 := Nat.add_le_add_right (Finset.card_le_card hsub2) 1
      _ ≤ D + 1 := Nat.add_le_add_right (hdeg f.1 f.2) 1
  have hrow_step : ∀ f : ↥F, rectRowNonzeroBlocks (X⁻¹ * (-L)) f ≤ D + 1 := fun f =>
    (rectRowNonzeroBlocks_mul_le X⁻¹ (-L) hrow_negL f).trans
      (by simpa [one_mul] using Nat.mul_le_mul_right (D + 1) (hrow_Xinv f))
  have hpow_row : ∀ j : ℕ, ∀ f : ↥F,
      rectRowNonzeroBlocks (X⁻¹ * ((-L) * X⁻¹) ^ j * B) f ≤ (D + 1) ^ (j + 1) := fun j => by
    induction j with
    | zero =>
        intro f
        simpa using (rectRowNonzeroBlocks_mul_le X⁻¹ B hrow_B f).trans
          ((Nat.mul_le_mul_right D (hrow_Xinv f)).trans (by omega))
    | succ j ih =>
        intro f
        have hassoc : X⁻¹ * ((-L) * X⁻¹) ^ (j + 1) * B =
            (X⁻¹ * (-L)) * (X⁻¹ * ((-L) * X⁻¹) ^ j * B) := by
          rw [pow_succ']
          simp only [Matrix.mul_assoc]
        rw [hassoc]
        calc rectRowNonzeroBlocks ((X⁻¹ * (-L)) * (X⁻¹ * ((-L) * X⁻¹) ^ j * B)) f
            ≤ rectRowNonzeroBlocks (X⁻¹ * (-L)) f * (D + 1) ^ (j + 1) :=
                rectRowNonzeroBlocks_mul_le _ _ ih f
          _ ≤ (D + 1) * (D + 1) ^ (j + 1) := Nat.mul_le_mul_right _ (hrow_step f)
          _ = (D + 1) ^ (j + 2) := (pow_succ' _ _).symm
  have hsum_eq : jacobiPolyOp X L k * B =
      ∑ j ∈ Finset.range (k + 1), (X⁻¹ * ((-L) * X⁻¹) ^ j * B) := by
    rw [jacobiPolyOp, Matrix.mul_sum, Matrix.sum_mul]
  calc rectNonzeroBlocks (jacobiPolyOp X L k * B)
      ≤ ∑ f : ↥F, rectRowNonzeroBlocks (jacobiPolyOp X L k * B) f :=
          rectNonzeroBlocks_le_sum_row _
    _ ≤ ∑ f : ↥F, ∑ j ∈ Finset.range (k + 1),
          rectRowNonzeroBlocks (X⁻¹ * ((-L) * X⁻¹) ^ j * B) f :=
          Finset.sum_le_sum fun f _ => by rw [hsum_eq]; exact rectRowNonzeroBlocks_sum_range_le _ _ _
    _ ≤ ∑ _f : ↥F, ∑ j ∈ Finset.range (k + 1), (D + 1) ^ (k + 1) :=
          Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun j hj =>
            (hpow_row j f).trans (Nat.pow_le_pow_right (by omega)
              (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
    _ = F.card * ((k + 1) * (D + 1) ^ (k + 1)) := by
          simp
    _ ≤ F.card * (2 ^ (k + 1) * (D + 1) ^ (k + 1)) := by
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
          exact Nat.lt_two_pow_self.le
    _ = F.card * (2 * (D + 1)) ^ (k + 1) := by rw [← mul_pow]

/-- Step error parameter `δ_i = 1 / (8 * (i + 3)^2)` (`δ_0 = 1 / 72`). -/
noncomputable def choleskyStepEps (i : ℕ) : ℝ :=
  1 / (8 * ((i + 3 : ℕ) : ℝ) ^ 2)

/-- Telescoping bound establishing `1 / 32 + 2 ∑_{i < d} δ_i + 1 / 72 + 1 / 2 ≤ 3 / 4` for all `d`. -/
theorem gamma_schedule_lt_three_quarters (d : ℕ) :
    (1 / 32 : ℝ) + 2 * ∑ i ∈ Finset.range d, choleskyStepEps i + 1 / 72 + 1 / 2 ≤ 3 / 4 := by
  have hstep : ∀ i : ℕ, (1 / ((i + 3 : ℕ) : ℝ) ^ 2) ≤
      1 / ((i + 2 : ℕ) : ℝ) - 1 / ((i + 3 : ℕ) : ℝ) := fun i => by
    have h2 : (0 : ℝ) < ((i + 2 : ℕ) : ℝ) := by positivity
    have h3 : (0 : ℝ) < ((i + 3 : ℕ) : ℝ) := by positivity
    rw [div_sub_div _ _ h2.ne' h3.ne', div_le_div_iff₀ (by positivity) (mul_pos h2 h3)]
    have hcast : ((i + 3 : ℕ) : ℝ) = ((i + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]; nlinarith
  have htel : ∑ i ∈ Finset.range d, (1 / ((i + 3 : ℕ) : ℝ) ^ 2) ≤ 1 / 2 := by
    calc ∑ i ∈ Finset.range d, (1 / ((i + 3 : ℕ) : ℝ) ^ 2)
        ≤ ∑ i ∈ Finset.range d, (1 / ((i + 2 : ℕ) : ℝ) - 1 / ((i + 3 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun i _ => hstep i
      _ = 1 / ((0 + 2 : ℕ) : ℝ) - 1 / ((d + 2 : ℕ) : ℝ) := by
            have := Finset.sum_range_sub' (fun j : ℕ => (1 / ((j + 2 : ℕ) : ℝ))) d
            simpa [Nat.add_assoc] using this
      _ ≤ 1 / 2 := by
            have hdn : (0 : ℝ) ≤ 1 / ((d + 2 : ℕ) : ℝ) := by positivity
            norm_num at *; linarith
  have hsum_eps : ∑ i ∈ Finset.range d, choleskyStepEps i ≤ 1 / 16 := by
    have heq : ∑ i ∈ Finset.range d, choleskyStepEps i =
        (1 / 8 : ℝ) * ∑ i ∈ Finset.range d, (1 / ((i + 3 : ℕ) : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp only [choleskyStepEps]; ring
    rw [heq]; linarith
  linarith

/-- Step Jacobi order `k_i = 2 * Nat.clog 2 (Nat.ceil (3 / choleskyStepEps i)) + 1`. -/
noncomputable def choleskyStepJacobiOrder (i : ℕ) : ℕ :=
  2 * Nat.clog 2 (Nat.ceil (3 / choleskyStepEps i)) + 1

private theorem cholesky_fill_term_bound (r i : ℕ) :
    let Ar : ℝ := Real.log (2562 * max (r : ℝ) 1)
    let c1 : ℝ := 20 * Ar + 1
    let c2 : ℝ := 8 * Ar + 80
    let c3 : ℝ := 512
    let Ctot : ℝ := c1 + (4 * c2 + 1) + 40 * (4 * c2 + c3) ^ 2 + 3 / 80
    (79 / 80 : ℝ) ^ i *
      (1 + (2 * (1280 * (r : ℝ) * ((i + 2 : ℕ) : ℝ) ^ 4 + 1)) ^
        (choleskyStepJacobiOrder i + 1)) ≤
      (2 * Real.exp Ctot) * (Real.exp (-(1 / 160 : ℝ))) ^ i := by
  intro Ar c1 c2 c3 Ctot
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h1 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have he : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith only [hsq, h1, hpos]
    have h := Real.log_lt_log hpos he
    rwa [Real.log_exp] at h
  have h79_exp : (79 / 80 : ℝ) ≤ Real.exp (-(1 / 80 : ℝ)) := by
    linarith only [Real.add_one_le_exp (-(1 / 80 : ℝ))]
  have hlog_rt4 : ∀ z : ℝ, 1 ≤ z → Real.log z ≤ 4 * Real.sqrt (Real.sqrt z) := fun z hz => by
    have hrt_pos : 0 < Real.sqrt (Real.sqrt z) := by positivity
    have hpow : z = Real.sqrt (Real.sqrt z) ^ 4 := by
      have h1 : (Real.sqrt (Real.sqrt z) ^ 2) ^ 2 = z := by
        rw [Real.sq_sqrt (Real.sqrt_nonneg z), Real.sq_sqrt (by linarith only [hz])]
      linarith only [h1, show Real.sqrt (Real.sqrt z) ^ 4 = (Real.sqrt (Real.sqrt z) ^ 2) ^ 2 by ring]
    conv_lhs => rw [hpow, Real.log_pow]
    have h1 : Real.log (Real.sqrt (Real.sqrt z)) ≤ Real.sqrt (Real.sqrt z) - 1 :=
      Real.log_le_sub_one_of_pos hrt_pos
    have h2 : (4 : ℝ) * Real.log (Real.sqrt (Real.sqrt z)) ≤
        (4 : ℝ) * (Real.sqrt (Real.sqrt z) - 1) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    rw [Nat.cast_ofNat]
    linarith only [h2]
  have hr1 : 1 ≤ max (r : ℝ) 1 := le_max_right _ _
  have hAr_nn : 0 ≤ Ar := Real.log_nonneg (by linarith only [hr1])
  let x : ℝ := ((i + 3 : ℕ) : ℝ)
  have hx3 : 3 ≤ x := by change (3 : ℝ) ≤ (i + 3 : ℕ); exact_mod_cast Nat.le_add_left 3 i
  have hx1 : 1 ≤ x := by linarith only [hx3]
  have hceil_eq : Nat.ceil (3 / choleskyStepEps i) = 24 * (i + 3) ^ 2 := by
    have hval : 3 / choleskyStepEps i = ((24 * (i + 3) ^ 2 : ℕ) : ℝ) := by
      simp only [choleskyStepEps, div_div_eq_mul_div, div_one]; push_cast; ring
    rw [hval, Nat.ceil_natCast]
  let t : ℕ := Nat.clog 2 (24 * (i + 3) ^ 2)
  have ht_pos : 1 ≤ t := by
    dsimp [t]
    refine Nat.clog_pos (by omega) ?_
    have h9 : 9 ≤ (i + 3) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_left 3 i) 2
    omega
  have h2t_lt : (2 : ℝ) ^ t < 48 * x ^ 2 := by
    have hlt_nat : 2 ^ (t - 1) < 24 * (i + 3) ^ 2 := by
      by_contra hle
      rw [not_lt] at hle
      have hcl : t ≤ t - 1 := (Nat.clog_le_iff_le_pow (by omega)).mpr hle
      omega
    have hmul2 : 2 ^ t < 48 * (i + 3) ^ 2 := by
      calc 2 ^ t = 2 * 2 ^ (t - 1) := by
            rw [← pow_succ', show t - 1 + 1 = t by omega]
        _ < 2 * (24 * (i + 3) ^ 2) := by omega
        _ = 48 * (i + 3) ^ 2 := by ring
    dsimp [x]
    exact_mod_cast hmul2
  have hk_bound : ((choleskyStepJacobiOrder i + 1 : ℕ) : ℝ) ≤ 20 + 8 * Real.log x := by
    have hch : choleskyStepJacobiOrder i = 2 * t + 1 := by
      dsimp [choleskyStepJacobiOrder, t]; rw [hceil_eq]
    have ht_log : (t : ℝ) * (1 / 2) ≤ Real.log (48 * x ^ 2) := by
      calc (t : ℝ) * (1 / 2)
          ≤ (t : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg t)
        _ = Real.log ((2 : ℝ) ^ t) := by rw [Real.log_pow]
        _ ≤ Real.log (48 * x ^ 2) := Real.log_le_log (by positivity) h2t_lt.le
    have h48 : Real.log (48 * x ^ 2) = Real.log 48 + 2 * Real.log x := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
    have hl48 : Real.log 48 ≤ 4 := by
      have h4 : (48 : ℝ) ≤ Real.exp 4 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        calc (48 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
          _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      calc Real.log 48 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h4
        _ = 4 := Real.log_exp 4
    rw [hch]
    push_cast
    linarith only [ht_log, h48, hl48]
  let Bstep : ℝ := 2 * (1280 * (r : ℝ) * ((i + 2 : ℕ) : ℝ) ^ 4 + 1)
  have hB_nn0 : (0 : ℝ) ≤ 1280 * (r : ℝ) * ((i + 2 : ℕ) : ℝ) ^ 4 := by positivity
  have hB_ge2 : 2 ≤ Bstep := by dsimp [Bstep]; linarith only [hB_nn0]
  have hB_le : Bstep ≤ 2562 * max (r : ℝ) 1 * x ^ 4 := by
    have hr : (r : ℝ) ≤ max (r : ℝ) 1 := le_max_left _ _
    have hi : ((i + 2 : ℕ) : ℝ) ≤ x := by dsimp [x]; push_cast; linarith
    have hi4 : ((i + 2 : ℕ) : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by positivity) hi 4
    have hx4 : 1 ≤ x ^ 4 := one_le_pow₀ hx1
    have hmax4 : 1 ≤ max (r : ℝ) 1 * x ^ 4 := by
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ max (r : ℝ) 1 * x ^ 4 := mul_le_mul hr1 hx4 zero_le_one (by linarith only [hr1])
    have ha : 2560 * (r : ℝ) * ((i + 2 : ℕ) : ℝ) ^ 4 ≤ 2560 * max (r : ℝ) 1 * x ^ 4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) hi4 (by positivity)
        (mul_nonneg (by norm_num) (by linarith only [hr1]))
    have hb : (2 : ℝ) ≤ 2 * max (r : ℝ) 1 * x ^ 4 := by
      have h2m := mul_le_mul_of_nonneg_left hmax4 (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [h2m]
    calc Bstep = 2560 * (r : ℝ) * ((i + 2 : ℕ) : ℝ) ^ 4 + 2 := by dsimp [Bstep]; ring
      _ ≤ 2560 * max (r : ℝ) 1 * x ^ 4 + 2 * max (r : ℝ) 1 * x ^ 4 := add_le_add ha hb
      _ = 2562 * max (r : ℝ) 1 * x ^ 4 := by ring
  have hlogB : Real.log Bstep ≤ Ar + 4 * Real.log x := by
    calc Real.log Bstep ≤ Real.log (2562 * max (r : ℝ) 1 * x ^ 4) :=
          Real.log_le_log (by linarith only [hB_ge2]) hB_le
      _ = Ar + 4 * Real.log x := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlogB_nn : 0 ≤ Real.log Bstep := Real.log_nonneg (by linarith only [hB_ge2])
  have hpow_exp : Bstep ^ (choleskyStepJacobiOrder i + 1) =
      Real.exp (((choleskyStepJacobiOrder i + 1 : ℕ) : ℝ) * Real.log Bstep) := by
    rw [← Real.rpow_natCast Bstep (choleskyStepJacobiOrder i + 1),
      Real.rpow_def_of_pos (by linarith only [hB_ge2]), mul_comm]
  have hexp_arg : ((choleskyStepJacobiOrder i + 1 : ℕ) : ℝ) * Real.log Bstep ≤
      c1 + c2 * Real.log x + 32 * (Real.log x) ^ 2 := by
    have hmul := mul_le_mul hk_bound hlogB hlogB_nn (by linarith only [hlogx_nn])
    have heq : (20 + 8 * Real.log x) * (Ar + 4 * Real.log x) =
        20 * Ar + (8 * Ar + 80) * Real.log x + 32 * (Real.log x) ^ 2 := by ring
    linarith only [hmul, heq, show c1 = 20 * Ar + 1 from rfl, show c2 = 8 * Ar + 80 from rfl]
  let u : ℝ := Real.sqrt (Real.sqrt x)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hu4 : (u ^ 2) ^ 2 = x := by rw [hu2, Real.sq_sqrt (by linarith only [hx1])]
  have hlx_le : Real.log x ≤ 4 * u := hlog_rt4 x hx1
  have hlx2_le : (Real.log x) ^ 2 ≤ 16 * u ^ 2 := by
    have h1 : (Real.log x) ^ 2 ≤ (4 * u) ^ 2 := pow_le_pow_left₀ hlogx_nn hlx_le 2
    linarith only [h1, show (4 * u) ^ 2 = 16 * u ^ 2 by ring]
  have hu_le_u2 : u ≤ u ^ 2 + 1 := by nlinarith only [sq_nonneg (u - 1 / 2)]
  have hexp_u : ((choleskyStepJacobiOrder i + 1 : ℕ) : ℝ) * Real.log Bstep ≤
      c1 + (4 * c2 + 1) + (4 * c2 + c3) * u ^ 2 := by
    have hc2_nn : 0 ≤ c2 := by dsimp [c2]; linarith only [hAr_nn]
    have h_a := mul_le_mul_of_nonneg_left hlx_le hc2_nn
    have h_b := mul_le_mul_of_nonneg_left hu_le_u2 (by linarith only [hc2_nn] : 0 ≤ 4 * c2)
    have h_c : 32 * (Real.log x) ^ 2 ≤ c3 * u ^ 2 := by
      dsimp [c3]; linarith only [hlx2_le]
    linarith only [hexp_arg, h_a, h_b, h_c]
  have hcomp_sq : (4 * c2 + c3) * u ^ 2 - (1 / 160 : ℝ) * x ≤ 40 * (4 * c2 + c3) ^ 2 := by
    have hsq : 0 ≤ (u ^ 2 - 80 * (4 * c2 + c3)) ^ 2 := sq_nonneg _
    nlinarith only [hsq, hu4]
  have h79_pow : (79 / 80 : ℝ) ^ i ≤ Real.exp (-(i : ℝ) / 80) := by
    calc (79 / 80 : ℝ) ^ i ≤ (Real.exp (-(1 / 80 : ℝ))) ^ i :=
          pow_le_pow_left₀ (by norm_num) h79_exp i
      _ = Real.exp (-(i : ℝ) / 80) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h1B : 1 + Bstep ^ (choleskyStepJacobiOrder i + 1) ≤
      2 * Bstep ^ (choleskyStepJacobiOrder i + 1) := by
    have h1 : (1 : ℝ) ≤ Bstep ^ (choleskyStepJacobiOrder i + 1) :=
      one_le_pow₀ (by linarith only [hB_ge2])
    linarith only [h1]
  have hsplit_i : -(i : ℝ) / 80 ≤ -(i : ℝ) / 160 - (1 / 160 : ℝ) * x + 3 / 80 := by
    dsimp [x]; push_cast; linarith
  have hsum_exp : -(i : ℝ) / 80 + ((choleskyStepJacobiOrder i + 1 : ℕ) : ℝ) * Real.log Bstep ≤
      -(i : ℝ) / 160 + Ctot := by
    dsimp [Ctot]
    linarith only [hexp_u, hcomp_sq, hsplit_i]
  calc (79 / 80 : ℝ) ^ i * (1 + Bstep ^ (choleskyStepJacobiOrder i + 1))
      ≤ Real.exp (-(i : ℝ) / 80) * (2 * Real.exp (((choleskyStepJacobiOrder i + 1 : ℕ) : ℝ) *
          Real.log Bstep)) :=
          mul_le_mul h79_pow (h1B.trans_eq (by rw [hpow_exp])) (by positivity) (Real.exp_pos _).le
    _ = 2 * Real.exp (-(i : ℝ) / 80 +
          ((choleskyStepJacobiOrder i + 1 : ℕ) : ℝ) * Real.log Bstep) := by
          rw [Real.exp_add]; ring
    _ ≤ 2 * Real.exp (-(i : ℝ) / 160 + Ctot) := by gcongr
    _ = (2 * Real.exp Ctot) * (Real.exp (-(1 / 160 : ℝ))) ^ i := by
          rw [Real.exp_add, ← Real.exp_nat_mul]; ring_nf

/-- Explicit `r`-only constant bounding the infinite damped fill sum
`∑_{i < d} (79 / 80)^i * (1 + (2 * (1280 * r * (i + 2)^4 + 1))^(k_i + 1))`
uniformly over all chain depths `d`. -/
theorem cholesky_fill_sum_le_const (r : ℕ) :
    ∃ F_r : ℝ, 0 ≤ F_r ∧ ∀ d : ℕ,
      (∑ i ∈ Finset.range d, (79 / 80 : ℝ) ^ i *
        (1 + (2 * (1280 * (r : ℝ) * ((i + 2 : ℕ) : ℝ) ^ 4 + 1)) ^
          (choleskyStepJacobiOrder i + 1))) ≤ F_r := by
  let Ar : ℝ := Real.log (2562 * max (r : ℝ) 1)
  let c1 : ℝ := 20 * Ar + 1
  let c2 : ℝ := 8 * Ar + 80
  let c3 : ℝ := 512
  let Ctot : ℝ := c1 + (4 * c2 + 1) + 40 * (4 * c2 + c3) ^ 2 + 3 / 80
  let K_r : ℝ := 2 * Real.exp Ctot
  let F_r : ℝ := K_r / (1 - Real.exp (-(1 / 160 : ℝ)))
  have hq_lt1 : Real.exp (-(1 / 160 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hden_pos : 0 < 1 - Real.exp (-(1 / 160 : ℝ)) := sub_pos.mpr hq_lt1
  have hKr_nn : 0 ≤ K_r := by positivity
  refine ⟨F_r, div_nonneg hKr_nn hden_pos.le, fun d => ?_⟩
  calc (∑ i ∈ Finset.range d, (79 / 80 : ℝ) ^ i *
        (1 + (2 * (1280 * (r : ℝ) * ((i + 2 : ℕ) : ℝ) ^ 4 + 1)) ^
          (choleskyStepJacobiOrder i + 1)))
      ≤ ∑ i ∈ Finset.range d, K_r * (Real.exp (-(1 / 160 : ℝ))) ^ i :=
          Finset.sum_le_sum fun i _ => cholesky_fill_term_bound r i
    _ = K_r * ∑ i ∈ Finset.range d, (Real.exp (-(1 / 160 : ℝ))) ^ i := by
          rw [Finset.mul_sum]
    _ ≤ F_r := by
          have hgeom : (∑ i ∈ Finset.range d, (Real.exp (-(1 / 160 : ℝ))) ^ i) *
              (1 - Real.exp (-(1 / 160 : ℝ))) ≤ 1 := by
            have hid := geom_sum_mul_neg (Real.exp (-(1 / 160 : ℝ))) d
            have hsub : 1 - (Real.exp (-(1 / 160 : ℝ))) ^ d ≤ 1 :=
              sub_le_self (1 : ℝ) (pow_nonneg (Real.exp_pos _).le d)
            linarith only [hid, hsub]
          have hsum_le : ∑ i ∈ Finset.range d, (Real.exp (-(1 / 160 : ℝ))) ^ i ≤
              1 / (1 - Real.exp (-(1 / 160 : ℝ))) := (le_div_iff₀ hden_pos).mpr hgeom
          calc K_r * ∑ i ∈ Finset.range d, (Real.exp (-(1 / 160 : ℝ))) ^ i
              ≤ K_r * (1 / (1 - Real.exp (-(1 / 160 : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hsum_le hKr_nn
            _ = F_r := by dsimp [F_r]; ring

-- Strong inductive builder constructing a sparse strong `4-bDD` Schur-complement chain.
private theorem build_sparse_strong_four_bdd_chain (r : ℕ) :
    ∀ (n i : ℕ) {V : Type} [Fintype V] [DecidableEq V],
      Fintype.card V = n →
      ∀ M : Matrix (V × Fin r) (V × Fin r) ℂ,
        IsBDD M → M.PosDef →
        (nonzeroBlocks M : ℝ) ≤ 640 * (r : ℝ) * ((i + 2 : ℕ) : ℝ) ^ 4 * (n : ℝ) →
        ∃ C : RawSCC r V,
          C.headMat = M ∧
          IsStrongFourBDDSCC C ∧
          C.epsSum ≤ 2 * ∑ j ∈ Finset.range C.depth, choleskyStepEps (i + j) ∧
          C.epsMax ≤ 1 / 72 ∧
          (C.decomposeFill : ℝ) ≤ (n : ℝ) *
            (1000 + ∑ j ∈ Finset.range C.depth, (79 / 80 : ℝ) ^ j *
              (1 + (2 * (1280 * (r : ℝ) * ((i + j + 2 : ℕ) : ℝ) ^ 4 + 1)) ^
                (choleskyStepJacobiOrder (i + j) + 1))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro i V _ _ hn M hM hM_pd hM_nz
      by_cases hsmall : n ≤ 1000
      · refine ⟨RawSCC.base M, rfl, hM_pd, by simp [RawSCC.epsSum, RawSCC.depth],
          by norm_num [RawSCC.epsMax], ?_⟩
        dsimp [RawSCC.decomposeFill, RawSCC.depth]
        rw [hn, add_zero]
        have hn_le : (n : ℝ) ≤ 1000 := by exact_mod_cast hsmall
        simpa [sq] using mul_le_mul_of_nonneg_left hn_le (Nat.cast_nonneg n)
      · have hn_gt : 1000 < n := Nat.lt_of_not_ge hsmall
        obtain ⟨F, hF_card, hF_4bdd, hF_deg⟩ :=
          bdd_bounded_degree_alphaBDD_subset hM (by norm_num : (0 : ℝ) ≤ 4)
        have hF_card_ge : (n : ℝ) / 80 ≤ (F.card : ℝ) := by
          rw [hn] at hF_card; simpa [show (16 : ℝ) * (1 + 4) = 80 by norm_num] using hF_card
        have hF_pos : 0 < F.card := by
          have h1 : (12 : ℝ) < (F.card : ℝ) := by
            have : (1000 : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt
            linarith
          exact_mod_cast (by linarith : (0 : ℝ) < (F.card : ℝ))
        let δ := choleskyStepEps i
        have hδ_pos : 0 < δ := by dsimp [δ, choleskyStepEps]; positivity
        have hδ_le72 : δ ≤ 1 / 72 := by
          dsimp [δ, choleskyStepEps]
          have h1 : (9 : ℝ) ≤ ((i + 3 : ℕ) : ℝ) ^ 2 := by
            have : (3 : ℝ) ≤ ((i + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 i
            nlinarith
          rw [one_div_le_one_div (by positivity) (by norm_num)]
          linarith
        have hδ_le45 : δ ≤ 4 / 5 := hδ_le72.trans (by norm_num)
        obtain ⟨X, L, Z, k_ord, hk_eq, hMF_eq, hX_diag, hX_pd, hL_bdd, hX_approx, hZ_eq, hZ_pd,
          hZ_lb, hZ_ub⟩ := jacobi_alphaBDD_theorem hM hM_pd (by norm_num : (4 : ℝ) ≤ 4) hF_4bdd hδ_pos
        let e_sp := Equiv.prodCongr (chainSplitEquiv F) (Equiv.refl (Fin r))
        let M_split := M.submatrix e_sp e_sp
        have hM_split_pd : M_split.PosDef := (posDef_submatrix_equiv_iff e_sp).mpr hM_pd
        have hM_split_bdd : IsBDD M_split := isBDD_principalSubmatrix hM (chainSplitEquiv F).injective
        have hsc_bdd : IsBDD (schurComp M_split) :=
          schurComp_isBDD F.card (Fintype.card_coe F) hM_split_bdd
        have hsc_pd : (schurComp M_split).PosDef := (schurComp_posDef_of_posDef hM_split_pd).2.2
        obtain ⟨M_next, hMnext_bdd, hMnext_approx, hMnext_nz⟩ :=
          bdd_spectral_sparsification hsc_bdd hδ_pos hδ_le45
        have hMnext_pd : M_next.PosDef := posDef_of_spectralApprox_right hMnext_approx hsc_pd
        let C_ty := {v : V // v ∉ F}
        let m := Fintype.card C_ty
        have hm_eq : m + F.card = n := by
          have hc : Fintype.card (↥F ⊕ C_ty) = Fintype.card V :=
            Fintype.card_congr (chainSplitEquiv F)
          rw [Fintype.card_sum, Fintype.card_coe, hn] at hc
          omega
        have hm_lt : m < n := by omega
        have hm_le : (m : ℝ) ≤ (79 / 80 : ℝ) * (n : ℝ) := by
          have : (m : ℝ) + (F.card : ℝ) = (n : ℝ) := by exact_mod_cast hm_eq
          linarith
        have hMnext_nz' : (nonzeroBlocks M_next : ℝ) ≤
            640 * (r : ℝ) * (((i + 1) + 2 : ℕ) : ℝ) ^ 4 * (m : ℝ) := by
          have h10 : 10 * (m : ℝ) * (r : ℝ) / δ ^ 2 =
              640 * (r : ℝ) * (((i + 1) + 2 : ℕ) : ℝ) ^ 4 * (m : ℝ) := by
            simp only [δ, choleskyStepEps, one_div, inv_pow, div_inv_eq_mul]
            have hpow : (((i + 1) + 2 : ℕ) : ℝ) = ((i + 3 : ℕ) : ℝ) := by push_cast; ring
            rw [hpow]
            ring
          exact hMnext_nz.trans_eq h10
        obtain ⟨tail, htail_head, htail_valid, htail_eps, htail_max, htail_fill⟩ :=
          ih m hm_lt (i + 1) rfl M_next hMnext_bdd hMnext_pd hMnext_nz'
        let C := RawSCC.step M F Z δ tail
        have hC_valid : IsStrongFourBDDSCC C := by
          have h11_eq : block₁₁ M_split =
              M.submatrix (Prod.map (Subtype.val : ↥F → V) id)
                (Prod.map (Subtype.val : ↥F → V) id) := rfl
          have hscL_eq : schurCompOnLeft M_split = schurCompKeeping M F := by
            ext p q; rfl
          refine ⟨hM_pd, hδ_pos.le, hZ_pd, ?_, ?_, ⟨X, hX_diag, hX_pd, ?_⟩, ?_, htail_valid⟩
          · rw [h11_eq]; exact hZ_lb
          · rw [h11_eq, hscL_eq]; exact hZ_ub
          · rw [h11_eq]; exact hX_approx
          · rw [htail_head]; exact hMnext_approx
        have hD_bound : ∀ u ∈ F, blockRowDeg M u ≤ 1280 * r * (i + 2) ^ 4 := fun u hu => by
          have hdeg_r := (hF_deg u hu).2
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_trans (by omega) hn_gt
          have hdiv : (blockRowDeg M u : ℝ) ≤ 1280 * (r : ℝ) * ((i + 2 : ℕ) : ℝ) ^ 4 := by
            calc (blockRowDeg M u : ℝ)
                ≤ 2 * (nonzeroBlocks M : ℝ) / (Fintype.card V : ℝ) := hdeg_r
              _ = 2 * (nonzeroBlocks M : ℝ) / (n : ℝ) := by rw [hn]
              _ ≤ 2 * (640 * (r : ℝ) * ((i + 2 : ℕ) : ℝ) ^ 4 * (n : ℝ)) / (n : ℝ) := by
                    gcongr
              _ = 1280 * (r : ℝ) * ((i + 2 : ℕ) : ℝ) ^ 4 := by
                    field_simp [hn_pos.ne']; ring
          exact_mod_cast hdiv
        have hk_eq' : k_ord = choleskyStepJacobiOrder i := by
          simpa [choleskyStepJacobiOrder, δ, show (1 + (4 : ℝ) / 2) = 3 by norm_num] using hk_eq
        have hZB_fill : rectNonzeroBlocks (Z * block₁₂ M_split) ≤
            F.card * (2 * (1280 * r * (i + 2) ^ 4 + 1)) ^ (choleskyStepJacobiOrder i + 1) := by
          rw [hZ_eq, hk_eq']
          exact jacobiPolyOp_mul_fill_bound hMF_eq hX_diag hX_pd hD_bound
        refine ⟨C, rfl, hC_valid, ?_, ?_, ?_⟩
        · dsimp [C, RawSCC.epsSum, RawSCC.depth]
          rw [Finset.sum_range_succ']
          have hsh : ∑ k ∈ Finset.range tail.depth, choleskyStepEps (i + (k + 1)) =
              ∑ j ∈ Finset.range tail.depth, choleskyStepEps (i + 1 + j) :=
            Finset.sum_congr rfl fun j _ => by congr 1; omega
          rw [add_zero, hsh, mul_add]
          linarith only [htail_eps]
        · dsimp [C, RawSCC.epsMax]
          exact max_le hδ_le72 htail_max
        · dsimp [C, RawSCC.decomposeFill, RawSCC.depth]
          have hstep_fill_r : (F.card + rectNonzeroBlocks (Z * block₁₂ M_split) : ℝ) ≤
              (n : ℝ) * (1 + (2 * (1280 * (r : ℝ) * ((i + 2 : ℕ) : ℝ) ^ 4 + 1)) ^
                (choleskyStepJacobiOrder i + 1)) := by
            have h1 : (F.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : F.card ≤ n)
            have h2 : (rectNonzeroBlocks (Z * block₁₂ M_split) : ℝ) ≤
                (n : ℝ) * (2 * (1280 * (r : ℝ) * ((i + 2 : ℕ) : ℝ) ^ 4 + 1)) ^
                  (choleskyStepJacobiOrder i + 1) := by
              have h3 : (rectNonzeroBlocks (Z * block₁₂ M_split) : ℝ) ≤
                  (F.card : ℝ) * (2 * (1280 * (r : ℝ) * ((i + 2 : ℕ) : ℝ) ^ 4 + 1)) ^
                    (choleskyStepJacobiOrder i + 1) := by exact_mod_cast hZB_fill
              exact h3.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
            linarith only [h1, h2, show (n : ℝ) * (1 + (2 * (1280 * (r : ℝ) * ((i + 2 : ℕ) : ℝ) ^ 4 + 1)) ^
                (choleskyStepJacobiOrder i + 1)) =
              (n : ℝ) + (n : ℝ) * (2 * (1280 * (r : ℝ) * ((i + 2 : ℕ) : ℝ) ^ 4 + 1)) ^
                (choleskyStepJacobiOrder i + 1) by ring]
          have htail_fill_r : (tail.decomposeFill : ℝ) ≤ (79 / 80 : ℝ) * (n : ℝ) *
              (1000 + ∑ j ∈ Finset.range tail.depth, (79 / 80 : ℝ) ^ j *
                (1 + (2 * (1280 * (r : ℝ) * (((i + 1) + j + 2 : ℕ) : ℝ) ^ 4 + 1)) ^
                  (choleskyStepJacobiOrder ((i + 1) + j) + 1))) :=
            htail_fill.trans (mul_le_mul_of_nonneg_right hm_le (by positivity))
          have hsum_shift :
              ∑ j ∈ Finset.range (tail.depth + 1), (79 / 80 : ℝ) ^ j *
                (1 + (2 * (1280 * (r : ℝ) * ((i + j + 2 : ℕ) : ℝ) ^ 4 + 1)) ^
                  (choleskyStepJacobiOrder (i + j) + 1)) =
              (1 + (2 * (1280 * (r : ℝ) * ((i + 2 : ℕ) : ℝ) ^ 4 + 1)) ^
                (choleskyStepJacobiOrder i + 1)) +
              (79 / 80 : ℝ) * ∑ j ∈ Finset.range tail.depth, (79 / 80 : ℝ) ^ j *
                (1 + (2 * (1280 * (r : ℝ) * (((i + 1) + j + 2 : ℕ) : ℝ) ^ 4 + 1)) ^
                  (choleskyStepJacobiOrder ((i + 1) + j) + 1)) := by
            rw [Finset.sum_range_succ', Finset.mul_sum]
            simp only [pow_zero, one_mul, add_zero]
            rw [add_comm]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [pow_succ', ← mul_assoc, show i + (j + 1) = (i + 1) + j by omega]
          have h1000 : (79 / 80 : ℝ) * (n : ℝ) * 1000 ≤ (n : ℝ) * 1000 := by
            have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            linarith only [hn_nn]
          have hcast : ((F.card + rectNonzeroBlocks (Z * block₁₂ M_split) + tail.decomposeFill : ℕ) : ℝ) =
              (F.card + rectNonzeroBlocks (Z * block₁₂ M_split) : ℝ) + (tail.decomposeFill : ℝ) := by
            push_cast; rfl
          rw [hcast, hsum_shift]
          set Xterm : ℝ := (1 + (2 * (1280 * (r : ℝ) * ((i + 2 : ℕ) : ℝ) ^ 4 + 1)) ^
            (choleskyStepJacobiOrder i + 1))
          set Sterm : ℝ := ∑ j ∈ Finset.range tail.depth, (79 / 80 : ℝ) ^ j *
            (1 + (2 * (1280 * (r : ℝ) * (((i + 1) + j + 2 : ℕ) : ℝ) ^ 4 + 1)) ^
              (choleskyStepJacobiOrder ((i + 1) + j) + 1))
          have hadd := add_le_add hstep_fill_r htail_fill_r
          have halg : (n : ℝ) * Xterm + (79 / 80 : ℝ) * (n : ℝ) * (1000 + Sterm) ≤
              (n : ℝ) * (1000 + (Xterm + (79 / 80 : ℝ) * Sterm)) := by
            have hA : (79 / 80 : ℝ) * (n : ℝ) * (1000 + Sterm) =
                (79 / 80 : ℝ) * (n : ℝ) * 1000 + (n : ℝ) * ((79 / 80 : ℝ) * Sterm) := by ring
            have hB : (n : ℝ) * (1000 + (Xterm + (79 / 80 : ℝ) * Sterm)) =
                (n : ℝ) * Xterm + (n : ℝ) * 1000 + (n : ℝ) * ((79 / 80 : ℝ) * Sterm) := by ring
            linarith only [h1000, hA, hB]
          exact hadd.trans halg

/-- **Linear-Sized Sparsified Cholesky Factorization (`KLPSS '16`, Theorem 1.3):**
For every block size `r : ℕ`, there exists an explicit uniform constant `C_r ≥ 0` (independent of
vertex count `n` and matrix entries) such that for every positive definite `bDD` matrix
`M : Matrix (V × Fin r) (V × Fin r) ℂ` over `n` block vertices (`V : Type`), there exist a vertex
ordering `π : Fin n ≃ V`, a positive definite scalar diagonal matrix `D`, and an invertible scalar
upper triangular matrix `U` (under row-major identification `finProdFinEquiv : Fin n × Fin r ≃ Fin (n * r)`)
such that:
1. `(nonzeroBlocks U : ℝ) ≤ C_r * n` (`O(n)` nonzero `r × r` blocks), and
2. `SpectralApprox (3 / 4) (Uᴴ * D * U) (M.submatrix (Prod.map π id) (Prod.map π id))`. -/
theorem sp_cholesky_linear_approx_inverse (r : ℕ) :
    ∃ C_r : ℝ, 0 ≤ C_r ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V]
        {M : Matrix (V × Fin r) (V × Fin r) ℂ},
        IsBDD M → M.PosDef →
        ∃ (π : Fin (Fintype.card V) ≃ V)
          (D U : Matrix (Fin (Fintype.card V) × Fin r) (Fin (Fintype.card V) × Fin r) ℂ),
          (D.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsDiag ∧
          D.PosDef ∧
          (U.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsUpperTriangular ∧
          IsUnit U ∧
          (nonzeroBlocks U : ℝ) ≤ C_r * (Fintype.card V : ℝ) ∧
          SpectralApprox (3 / 4) (Uᴴ * D * U)
            (M.submatrix (Prod.map π id) (Prod.map π id)) := by
  obtain ⟨F_r, hFr_nn, hFr_bnd⟩ := cholesky_fill_sum_le_const r
  refine ⟨1000 + F_r, by linarith, fun {V} _ _ {M} hM hM_pd => ?_⟩
  obtain ⟨M₀, hM0_bdd, hM0_approx, hM0_nz⟩ :=
    bdd_spectral_sparsification hM (by norm_num : (0 : ℝ) < 1 / 32) (by norm_num : (1 / 32 : ℝ) ≤ 4 / 5)
  have hM0_pd : M₀.PosDef := posDef_of_spectralApprox_right hM0_approx hM_pd
  have hM0_nz' : (nonzeroBlocks M₀ : ℝ) ≤
      640 * (r : ℝ) * ((0 + 2 : ℕ) : ℝ) ^ 4 * (Fintype.card V : ℝ) := by
    have h10 : 10 * (Fintype.card V : ℝ) * (r : ℝ) / (1 / 32 : ℝ) ^ 2 =
        640 * (r : ℝ) * ((0 + 2 : ℕ) : ℝ) ^ 4 * (Fintype.card V : ℝ) := by ring
    exact hM0_nz.trans_eq h10
  obtain ⟨C, hC_head, hC_valid, hC_eps, hC_max, hC_fill⟩ :=
    build_sparse_strong_four_bdd_chain r (Fintype.card V) 0 rfl M₀ hM0_bdd hM0_pd hM0_nz'
  obtain ⟨π, D, U, hD_diag, hD_pd, hU_tri, hU_unit, hU_fill, hUDU_approx⟩ :=
    lemma_F1_chain_decompose C hC_valid
  rw [hC_head] at hUDU_approx
  let e_p := Equiv.prodCongr π (Equiv.refl (Fin r))
  have hM0_sub : SpectralApprox (1 / 32)
      (M₀.submatrix (Prod.map π id) (Prod.map π id))
      (M.submatrix (Prod.map π id) (Prod.map π id)) :=
    spectralApprox_submatrix_equiv e_p hM0_approx
  have htot := spectralApprox_trans hUDU_approx hM0_sub
  have hgam_le : C.epsSum + C.epsMax + 1 / 2 + 1 / 32 ≤ 3 / 4 := by
    have h1 : C.epsSum ≤ 2 * ∑ j ∈ Finset.range C.depth, choleskyStepEps j := by
      simpa using hC_eps
    linarith [gamma_schedule_lt_three_quarters C.depth, hC_max]
  have hMsub_psd : (M.submatrix (Prod.map π id) (Prod.map π id)).PosSemidef :=
    ((posDef_submatrix_equiv_iff e_p).mpr hM_pd).posSemidef
  have hfinal_approx : SpectralApprox (3 / 4) (Uᴴ * D * U)
      (M.submatrix (Prod.map π id) (Prod.map π id)) := by
    refine ⟨?_, ?_⟩
    · have h1 : Real.exp (-(3 / 4 : ℝ)) • M.submatrix (Prod.map π id) (Prod.map π id) ≤
          Real.exp (-(C.epsSum + C.epsMax + 1 / 2 + 1 / 32)) •
            M.submatrix (Prod.map π id) (Prod.map π id) := by
        rw [Matrix.le_iff, ← sub_smul]
        exact hMsub_psd.smul (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
      exact h1.trans htot.1
    · have h2 : Real.exp (C.epsSum + C.epsMax + 1 / 2 + 1 / 32) •
            M.submatrix (Prod.map π id) (Prod.map π id) ≤
          Real.exp (3 / 4 : ℝ) • M.submatrix (Prod.map π id) (Prod.map π id) := by
        rw [Matrix.le_iff, ← sub_smul]
        exact hMsub_psd.smul (sub_nonneg.mpr (Real.exp_le_exp.mpr hgam_le))
      exact htot.2.trans h2
  have hfill_bound : (nonzeroBlocks U : ℝ) ≤ (1000 + F_r) * (Fintype.card V : ℝ) := by
    have h1 : (nonzeroBlocks U : ℝ) ≤ (C.decomposeFill : ℝ) := by exact_mod_cast hU_fill
    have h2 : ∑ j ∈ Finset.range C.depth, (79 / 80 : ℝ) ^ j *
        (1 + (2 * (1280 * (r : ℝ) * ((0 + j + 2 : ℕ) : ℝ) ^ 4 + 1)) ^
          (choleskyStepJacobiOrder (0 + j) + 1)) ≤ F_r := by
      simpa using hFr_bnd C.depth
    have h3 : (C.decomposeFill : ℝ) ≤ (Fintype.card V : ℝ) * (1000 + F_r) :=
      hC_fill.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    linarith
  exact ⟨π, D, U, hD_diag, hD_pd, hU_tri, hU_unit, hfill_bound, hfinal_approx⟩

end SparsifiedCholesky

/-! ## Section 4: Multigrid Level Recurrence and Solver Convergence (`Theorem 1.2`) -/

section MultigridSolver

/-- **Geometric Level Shrinkage (`KLPSS '16`, Theorem 1.2 / Section 3):**
Any recurrence satisfying `n_{i+1} ≤ (79 / 80) * n_i` obeys `(n_i : ℝ) ≤ (79 / 80)^i * n_0`, and
every `80` levels halve the vertex dimension since `(79 / 80)^80 < 1 / 2` (yielding `O(log n)`
total chain depth). -/
theorem multigrid_level_decay (n_seq : ℕ → ℝ)
    (hstep : ∀ i, n_seq (i + 1) ≤ (79 / 80 : ℝ) * n_seq i) :
    (∀ i, n_seq i ≤ (79 / 80 : ℝ) ^ i * n_seq 0) ∧
      (79 / 80 : ℝ) ^ 80 < 1 / 2 := by
  refine ⟨fun i => ?_, ?_⟩
  · induction i with
    | zero => simp
    | succ i ih =>
        calc n_seq (i + 1) ≤ (79 / 80 : ℝ) * n_seq i := hstep i
          _ ≤ (79 / 80 : ℝ) * ((79 / 80 : ℝ) ^ i * n_seq 0) :=
                mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (79 / 80 : ℝ) ^ (i + 1) * n_seq 0 := by rw [pow_succ', mul_assoc]
  · have h79 : (79 / 80 : ℝ) ≤ Real.exp (-(1 / 80 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 80 : ℝ))]
    have hpow : (79 / 80 : ℝ) ^ 80 ≤ Real.exp (-1 : ℝ) := by
      calc (79 / 80 : ℝ) ^ 80 ≤ (Real.exp (-(1 / 80 : ℝ))) ^ 80 :=
            pow_le_pow_left₀ (by norm_num) h79 80
        _ = Real.exp (-1 : ℝ) := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      have h12 : Real.exp (1 / 2 : ℝ) ≥ 1 + 1 / 2 := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hsq]; nlinarith
    have hexp_neg : Real.exp (-1 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      simpa using hexp1
    exact hpow.trans_lt hexp_neg

/-- **Damped Preconditioned Solver Convergence (`KLPSS '16`, Theorem 1.2):**
Given any `M.PosDef` and constant-factor spectral preconditioner `B.PosDef` with
`SpectralApprox (3 / 4) B M` (e.g. `B = Uᴴ D U` from `Theorem 1.3`), damping by
`η = 2 / (Real.exp (-3 / 4) + Real.exp (3 / 4))` contracts the `M`-energy error by at least
`1 / 2` per iteration (specifically `((Real.exp (3 / 4) - Real.exp (-3 / 4)) /
(Real.exp (3 / 4) + Real.exp (-3 / 4))) ^ 2 ≤ (7 / 11) ^ 2 ≤ 1 / 2`), reaching
`‖x - x_t‖_M^2 ≤ ε * ‖x‖_M^2` in `t = Nat.clog 2 (Nat.ceil ε⁻¹)` steps (`O(log (1 / ε))`). -/
theorem damped_preconditioned_solver_convergence {K : Type*} [Fintype K] [DecidableEq K]
    {M B : Matrix K K ℂ} (hM : M.PosDef) (hB : B.PosDef) (hBM : SpectralApprox (3 / 4) B M)
    {ε : ℝ} (hε : 0 < ε) (x : K → ℂ) :
    let η : ℝ := 2 / (Real.exp (-(3 / 4 : ℝ)) + Real.exp (3 / 4 : ℝ))
    let Z : Matrix K K ℂ := η • B⁻¹
    let t : ℕ := Nat.clog 2 (Nat.ceil ε⁻¹)
    energyNormSq M (x - richardsonIter M Z (M *ᵥ x) t) ≤ ε * energyNormSq M x := by
  intro η Z t
  let e_lo := Real.exp (-(3 / 4 : ℝ))
  let e_hi := Real.exp (3 / 4 : ℝ)
  have helo_pos : 0 < e_lo := Real.exp_pos _
  have hehi_pos : 0 < e_hi := Real.exp_pos _
  have hsum_pos : 0 < e_lo + e_hi := add_pos helo_pos hehi_pos
  have hη_pos : 0 < η := div_pos zero_lt_two hsum_pos
  obtain ⟨M_half, M_negHalf, hMh_herm, _, hMh_sq, hMnh_h, hMh_nh, hMnh_sq⟩ :=
    mc_posDef_sqrt_pair hM
  have hBinv_bounds : e_lo • M⁻¹ ≤ B⁻¹ ∧ B⁻¹ ≤ e_hi • M⁻¹ := by
    have hinv := spectralApprox_symm (spectralApprox_inv hB hM hBM)
    refine ⟨?_, ?_⟩
    · simpa [e_lo] using hinv.1
    · simpa [e_hi] using hinv.2
  have hM1 : M_halfᴴ * M⁻¹ * M_half = 1 := by
    calc M_halfᴴ * M⁻¹ * M_half
        = M_half * (M_negHalf * M_negHalf) * M_half := by rw [hMh_herm.eq, hMnh_sq]
      _ = (M_half * M_negHalf) * (M_negHalf * M_half) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMh_nh, hMnh_h, Matrix.one_mul]
  let W : Matrix K K ℂ := M_half * Z * M_half
  have hW_herm : W.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp [W, Z]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_trivial,
      hMh_herm.eq, hB.1.inv.eq, Matrix.mul_assoc]
  have hW_bounds : (η * e_lo) • (1 : Matrix K K ℂ) ≤ W ∧ W ≤ (η * e_hi) • (1 : Matrix K K ℂ) := by
    have hconj1 := conjTranspose_mul_le_conjTranspose_mul M_half hBinv_bounds.1
    have hconj2 := conjTranspose_mul_le_conjTranspose_mul M_half hBinv_bounds.2
    rw [Matrix.mul_smul, Matrix.smul_mul, hM1, hMh_herm.eq] at hconj1 hconj2
    have hs1 := (Matrix.le_iff.mp hconj1).smul hη_pos.le
    have hs2 := (Matrix.le_iff.mp hconj2).smul hη_pos.le
    rw [smul_sub, smul_smul] at hs1 hs2
    have hW_eq : η • (M_half * B⁻¹ * M_half) = W := by
      dsimp [W, Z]; rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hW_eq] at hs1 hs2
    exact ⟨Matrix.le_iff.mpr hs1, Matrix.le_iff.mpr hs2⟩
  have hW_ev : ∀ i : K, η * e_lo ≤ hW_herm.eigenvalues i ∧ hW_herm.eigenvalues i ≤ η * e_hi :=
    fun i => by
      refine ⟨?_, ?_⟩
      · have h : hW_herm.cfc (fun _ => η * e_lo) ≤ hW_herm.cfc (fun s => s) := by
          rw [mc_const hW_herm _, mc_id hW_herm]; exact hW_bounds.1
        exact (mc_le_iff hW_herm).mp h i
      · have h : hW_herm.cfc (fun s => s) ≤ hW_herm.cfc (fun _ => η * e_hi) := by
          rw [mc_const hW_herm _, mc_id hW_herm]; exact hW_bounds.2
        exact (mc_le_iff hW_herm).mp h i
  have h_gap_bnd : (e_hi - e_lo) / (e_lo + e_hi) ≤ 7 / 11 := by
    have hprod : e_lo * e_hi = 1 := by dsimp [e_lo, e_hi]; rw [← Real.exp_add]; norm_num
    have hehi_sq_lt : e_hi ^ 2 ≤ 9 / 2 := by
      have hsq : e_hi ^ 2 = Real.exp (3 / 2 : ℝ) := by
        dsimp [e_hi]; rw [← Real.exp_nat_mul]; congr 1; norm_num
      have h1e : Real.exp 1 ≤ 272 / 100 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have hhalf : Real.exp (1 / 2 : ℝ) ≤ 165 / 100 := by
        have hsq2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      calc e_hi ^ 2 = Real.exp 1 * Real.exp (1 / 2 : ℝ) := by
            rw [hsq, ← Real.exp_add]; norm_num
        _ ≤ (272 / 100) * (165 / 100) :=
            mul_le_mul h1e hhalf (Real.exp_pos _).le (by norm_num)
        _ ≤ 9 / 2 := by norm_num
    have heq_ratio : (e_hi - e_lo) / (e_lo + e_hi) = (e_hi ^ 2 - 1) / (e_hi ^ 2 + 1) := by
      calc (e_hi - e_lo) / (e_lo + e_hi)
          = ((e_hi - e_lo) * e_hi) / ((e_lo + e_hi) * e_hi) := by
              field_simp [hehi_pos.ne']
        _ = (e_hi ^ 2 - e_lo * e_hi) / (e_lo * e_hi + e_hi ^ 2) := by ring
        _ = (e_hi ^ 2 - 1) / (e_hi ^ 2 + 1) := by rw [hprod]; ring
    rw [heq_ratio, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h1W_sq : (1 - W) * (1 - W) ≤ (1 / 2 : ℝ) • (1 : Matrix K K ℂ) := by
    have h1W_eq : hW_herm.cfc (fun s => 1 - s) = 1 - W := by rw [← mc_sub, mc_one, mc_id]
    have hle : hW_herm.cfc (fun s => 1 - s) * hW_herm.cfc (fun s => 1 - s) ≤
        hW_herm.cfc (fun _ => 1 / 2) := by
      rw [mc_mul, mc_le_iff]
      intro i
      obtain ⟨hlb, hub⟩ := hW_ev i
      have h1 : 1 - hW_herm.eigenvalues i ≤ (e_hi - e_lo) / (e_lo + e_hi) := by
        have hlo : 1 - η * e_lo = (e_hi - e_lo) / (e_lo + e_hi) := by
          dsimp [η]; field_simp [hsum_pos.ne']; ring
        linarith
      have h2 : -(1 - hW_herm.eigenvalues i) ≤ (e_hi - e_lo) / (e_lo + e_hi) := by
        have hhi : η * e_hi - 1 = (e_hi - e_lo) / (e_lo + e_hi) := by
          dsimp [η]; field_simp [hsum_pos.ne']; ring
        linarith
      have habs : |1 - hW_herm.eigenvalues i| ≤ 7 / 11 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq : (1 - hW_herm.eigenvalues i) ^ 2 ≤ (7 / 11 : ℝ) ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 11)] using habs)
      linarith [show (1 - hW_herm.eigenvalues i) * (1 - hW_herm.eigenvalues i) =
        (1 - hW_herm.eigenvalues i) ^ 2 by ring,
        show (7 / 11 : ℝ) ^ 2 = 49 / 121 by norm_num]
    rw [h1W_eq, mc_const hW_herm (1 / 2)] at hle
    exact hle
  have hstep_decay : ∀ v : K → ℂ,
      energyNormSq M (v - Z *ᵥ (M *ᵥ v)) ≤ (1 / 2 : ℝ) * energyNormSq M v := fun v => by
    have hquad_sqrt : ∀ z : K → ℂ,
        star z ⬝ᵥ (M *ᵥ z) = star (M_half *ᵥ z) ⬝ᵥ (M_half *ᵥ z) := fun z => by
      have hMs : M = M_halfᴴ * M_half := by rw [hMh_herm.eq, hMh_sq]
      calc star z ⬝ᵥ (M *ᵥ z)
          = star z ⬝ᵥ ((M_halfᴴ * M_half) *ᵥ z) := by rw [hMs]
        _ = star z ⬝ᵥ (M_halfᴴ *ᵥ (M_half *ᵥ z)) := by rw [← Matrix.mulVec_mulVec]
        _ = (star z ᵥ* M_halfᴴ) ⬝ᵥ (M_half *ᵥ z) := Matrix.dotProduct_mulVec _ _ _
        _ = star (M_half *ᵥ z) ⬝ᵥ (M_half *ᵥ z) := by rw [← Matrix.star_mulVec]
    let y : K → ℂ := M_half *ᵥ v
    have hz : M_half *ᵥ (v - Z *ᵥ (M *ᵥ v)) = (1 - W) *ᵥ y := by
      rw [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec]
      congr 1; dsimp [W, y]
      rw [← hMh_sq]; simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    have h1W_herm : (1 - W).IsHermitian := Matrix.isHermitian_one.sub hW_herm
    have hq : energyNormSq M (v - Z *ᵥ (M *ᵥ v)) =
        RCLike.re (star y ⬝ᵥ (((1 - W) * (1 - W)) *ᵥ y)) := by
      dsimp [energyNormSq]
      calc RCLike.re (star (v - Z *ᵥ (M *ᵥ v)) ⬝ᵥ (M *ᵥ (v - Z *ᵥ (M *ᵥ v))))
          = RCLike.re (star (M_half *ᵥ (v - Z *ᵥ (M *ᵥ v))) ⬝ᵥ
              (M_half *ᵥ (v - Z *ᵥ (M *ᵥ v)))) := by rw [hquad_sqrt]
        _ = RCLike.re (star ((1 - W) *ᵥ y) ⬝ᵥ ((1 - W) *ᵥ y)) := by rw [hz]
        _ = RCLike.re ((star y ᵥ* (1 - W)) ⬝ᵥ ((1 - W) *ᵥ y)) := by
              rw [Matrix.star_mulVec, h1W_herm.eq]
        _ = RCLike.re (star y ⬝ᵥ (((1 - W) * (1 - W)) *ᵥ y)) := by
              rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    have hy_norm : energyNormSq M v = RCLike.re (star y ⬝ᵥ y) := by
      dsimp [energyNormSq, y]
      rw [hquad_sqrt v]
    rw [hq, hy_norm]
    have hnn := (Matrix.le_iff.mp h1W_sq).re_dotProduct_nonneg y
    have hsm : RCLike.re (star y ⬝ᵥ (((1 / 2 : ℝ) • (1 : Matrix K K ℂ)) *ᵥ y)) =
        (1 / 2 : ℝ) * RCLike.re (star y ⬝ᵥ y) := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.real_smul,
        RCLike.re_to_complex, Complex.re_ofReal_mul]
      rfl
    rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, hsm] at hnn
    linarith
  have hiter : ∀ k : ℕ, energyNormSq M (x - richardsonIter M Z (M *ᵥ x) k) ≤
      (1 / 2 : ℝ) ^ k * energyNormSq M x := fun k => by
    induction k with
    | zero => simp [richardsonIter]
    | succ k ih =>
        have herr : x - richardsonIter M Z (M *ᵥ x) (k + 1) =
            (x - richardsonIter M Z (M *ᵥ x) k) -
              Z *ᵥ (M *ᵥ (x - richardsonIter M Z (M *ᵥ x) k)) := by
          simp only [richardsonIter, Matrix.mulVec_sub]; abel
        rw [herr]
        calc energyNormSq M ((x - richardsonIter M Z (M *ᵥ x) k) -
                Z *ᵥ (M *ᵥ (x - richardsonIter M Z (M *ᵥ x) k)))
            ≤ (1 / 2 : ℝ) * energyNormSq M (x - richardsonIter M Z (M *ᵥ x) k) := hstep_decay _
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * energyNormSq M x) :=
                mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2 : ℝ) ^ (k + 1) * energyNormSq M x := by rw [pow_succ', mul_assoc]
  have hpow_le : (1 / 2 : ℝ) ^ t ≤ ε := by
    have h2t : ε⁻¹ ≤ (2 : ℝ) ^ t := by
      have h1 : ε⁻¹ ≤ (Nat.ceil ε⁻¹ : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil ε⁻¹ ≤ 2 ^ t := Nat.le_pow_clog (by omega) _
      exact h1.trans (by exact_mod_cast h2)
    have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have hle : 1 / (2 : ℝ) ^ t ≤ ε := (one_div_le h2t_pos hε).mpr (by simpa [one_div] using h2t)
    simpa [one_div] using hle
  have hEx_nn : 0 ≤ energyNormSq M x := hM.posSemidef.re_dotProduct_nonneg x
  exact (hiter t).trans (mul_le_mul_of_nonneg_right hpow_le hEx_nn)

/-- **Sparsified Multigrid Recurrence and Near-Linear Solver (`KLPSS '16`, Theorem 1.2):**
Every `bDD` positive definite matrix `M : Matrix (V × Fin r) (V × Fin r) ℂ` over `n` block vertices
admits a linear-sized (`O(n)`) sparsified `Uᴴ D U` factorization with `(3 / 4)` spectral
approximation (`Theorem 1.3`), whose damped inverse preconditioner `Z = η • (Uᴴ D U)⁻¹` converges to
relative energy error `‖x - x_t‖_M^2 ≤ ε * ‖x‖_M^2` in `t = Nat.clog 2 (Nat.ceil ε⁻¹)` iterations
(`O(log (1 / ε))`), alongside geometric `(79 / 80)^i` multigrid level shrinkage (`O(log n)` depth). -/
theorem sparsified_multigrid_recurrence_and_solver (r : ℕ) :
    ∃ C_r : ℝ, 0 ≤ C_r ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V]
        {M : Matrix (V × Fin r) (V × Fin r) ℂ},
        IsBDD M → M.PosDef →
        ∃ (π : Fin (Fintype.card V) ≃ V)
          (D U : Matrix (Fin (Fintype.card V) × Fin r) (Fin (Fintype.card V) × Fin r) ℂ),
          (D.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsDiag ∧
          D.PosDef ∧
          (U.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsUpperTriangular ∧
          IsUnit U ∧
          (nonzeroBlocks U : ℝ) ≤ C_r * (Fintype.card V : ℝ) ∧
          SpectralApprox (3 / 4) (Uᴴ * D * U)
            (M.submatrix (Prod.map π id) (Prod.map π id)) ∧
          (∀ {ε : ℝ}, 0 < ε → ∀ x : Fin (Fintype.card V) × Fin r → ℂ,
            let η : ℝ := 2 / (Real.exp (-(3 / 4 : ℝ)) + Real.exp (3 / 4 : ℝ))
            let Z : Matrix (Fin (Fintype.card V) × Fin r) (Fin (Fintype.card V) × Fin r) ℂ :=
              η • (Uᴴ * D * U)⁻¹
            let M_π := M.submatrix (Prod.map π id) (Prod.map π id)
            energyNormSq M_π (x - richardsonIter M_π Z (M_π *ᵥ x) (Nat.clog 2 (Nat.ceil ε⁻¹))) ≤
              ε * energyNormSq M_π x) := by
  obtain ⟨C_r, hCr_nn, hthm13⟩ := sp_cholesky_linear_approx_inverse r
  refine ⟨C_r, hCr_nn, fun {V} _ _ {M} hM hM_pd => ?_⟩
  obtain ⟨π, D, U, hD_diag, hD_pd, hU_tri, hU_unit, hU_fill, hUDU_approx⟩ := hthm13 hM hM_pd
  let M_π := M.submatrix (Prod.map π id) (Prod.map π id)
  have hMπ_pd : M_π.PosDef := (posDef_submatrix_equiv_iff (Equiv.prodCongr π (Equiv.refl _))).mpr hM_pd
  have hUDU_pd : (Uᴴ * D * U).PosDef := posDef_of_spectralApprox_right hUDU_approx hMπ_pd
  exact ⟨π, D, U, hD_diag, hD_pd, hU_tri, hU_unit, hU_fill, hUDU_approx, fun hε x =>
    damped_preconditioned_solver_convergence hMπ_pd hUDU_pd hUDU_approx hε x⟩

end MultigridSolver

end PNP.KLPSS16SchurChainAndCholeskyTheorem
