/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.FS04ProbabilisticAdviceMachineCore
/-!
# Gentle Measurement, Sequential Postselection, & Weak Parallel Amplification
Finite-dimensional quantum-information foundations for Aaronson's classical-advice simulation of
`BQP/qpoly` (*Theory of Computing* 1:1–28, 2005, `doi:10.4086/toc.2005.v001a001`; *CCC* 2004,
`doi:10.1109/ccc.2004.1313854`):
1. **Density Matrices, POVM Effects, & Trace Norm (`Section 1`):** `IsDensityMatrix`, `IsPOVMEffect`,
   `effectProb`, `maxMixedMatrix` Loewner dominance, `traceNorm`, polar decomposition
   (`exists_unitary_mul_sqrt_eq`), Frobenius Cauchy–Schwarz, and `|Tr(E(ρ - σ))| ≤ (1/2) ‖ρ - σ‖_1`.
2. **Winter's Gentle Measurement & Sequential Stability (`Section 2`):** `winter_gentle_measurement`
   (`Tr(E ρ) ≥ 1 - ε ⇒ ‖ρ - √E ρ √E‖_1 ≤ 2 √ε`), `seq_gentle_frob_dist`, and `seq_gentle_trace_lower`.
3. **Sequential Postselection & Loewner Trace Sandwich (`Section 3`):** `postselectFromMaxMixed`,
   `loewner_postselection_trace_sandwich` (`2^{-m'}(1 - T √ε)^2 ≤ Tr(ρ̃_T) ≤ (2/3)^T`), and
   `postselection_terminates_within_bound` (`T ≤ ⌈(m' + 1) / log₂(3/2)⌉`).
4. **Weak Parallel Amplification & Collapse Negative Control (`Section 4`):** `m' = O(m log m)` qubit
   amplification (`amplifiedError_le_inv_16_sq`), bridge `fs04_parallel_amplification_bridge` to
   `PNP.FS04ProbabilisticAdviceMachineCore`, and `unamplified_ten_step_collapse_negative_control`
   (`ε = 1/3, T = 10 ⇒ (2/3)^10 = 1024 / 59049`, `1 - 10/√3 < 0`).
5. **Quantum Circuits, Feynman Paths, & Reversible Compilers (`Section 5`):** `QuantumGate` unitarity,
   `circuitMatrix_entry_eq_feynman`, tensor-power majority POVMs (`majorityTensorEffect`),
   `majCircuit`, `allZeroCircuit`, `ppBlkCircuit`, `equivOfInj`, and `compileFeynmanRev`.
*Prior-art note:* credits `https://github.com/cslib-community/cslib-frontier` (`f85d5f9e`,
`cslib-frontier #11748`, commit `948641c5`, `Quantum/DensityMatrix/`) for its independent Gentle
Measurement Lemma formalization; this self-contained file supplies our polar-decomposition & Loewner stack.
-/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PNP.QuantumAdviceGentlePostselCore
open Matrix Unitary PNP.FS04ProbabilisticAdviceMachineCore
open scoped MatrixOrder ComplexOrder BigOperators

/-! ## Section 1: Density Matrices, POVM Effects, Maximally Mixed Dominance, & Trace Norm -/
/-- A finite-dimensional complex density matrix `ρ`: positive semidefinite with unit trace. -/
def IsDensityMatrix {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1
/-- A two-outcome POVM acceptance effect `E`: Hermitian with spectrum in `[0, 1]`, equivalently `0 ≤ E` and `0 ≤ 1 - E`
in the matrix Loewner order. -/
def IsPOVMEffect {d : ℕ} (E : Matrix (Fin d) (Fin d) ℂ) : Prop := E.PosSemidef ∧ (1 - E).PosSemidef
/-- Born-rule acceptance probability `Re Tr(E * ρ)` of POVM effect `E` on state `ρ`. -/
noncomputable def effectProb {d : ℕ} (E ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ := (E * ρ).trace.re
/-- For any two positive semidefinite matrices `A, B`, `Tr(A * B)` has nonnegative real part and zero imaginary part (in
fact `0 ≤ (A * B).trace` in `ComplexOrder`). -/
theorem posSemidef_mul_trace_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re ∧ (A * B).trace.im = 0 := by
  let S := CFC.sqrt A; have hS_psd : S.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hS_sq : S * S = A := by have hsq := CFC.sq_sqrt A hA.nonneg; simpa [S, sq] using hsq
  have hconj : Sᴴ * B * S = (Sᴴ * B * S) := rfl
  have hpsd_prod : (S * B * Sᴴ).PosSemidef := hB.mul_mul_conjTranspose_same S
  have htr : (A * B).trace = (S * B * Sᴴ).trace := by
    calc (A * B).trace = ((S * S) * B).trace := by rw [hS_sq]
      _ = (S * (S * B)).trace := by rw [mul_assoc]
      _ = ((S * B) * S).trace := trace_mul_comm _ _
      _ = (S * B * Sᴴ).trace := by rw [hS_psd.isHermitian.eq]
  have hnonneg : 0 ≤ (S * B * Sᴴ).trace := hpsd_prod.trace_nonneg; rw [← htr] at hnonneg
  have hre := Complex.nonneg_iff.mp hnonneg; exact ⟨hre.1, hre.2.symm⟩
/-- Loewner order `A ≤ B` is preserved by left-and-right conjugation `X ↦ K * X * Kᴴ`. -/
theorem loewner_conj_mono {n m : Type*} [Fintype n] [Finite m] {A B : Matrix n n ℂ} (hAB : A ≤ B) (K : Matrix m n ℂ) :
    K * A * Kᴴ ≤ K * B * Kᴴ := by
  rw [Matrix.le_iff] at hAB ⊢
  have heq : K * B * Kᴴ - K * A * Kᴴ = K * (B - A) * Kᴴ := by rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [heq]; exact hAB.mul_mul_conjTranspose_same K
/-- Real part of trace is monotone in the matrix Loewner order. -/
theorem loewner_trace_re_mono {n : Type*} [Fintype n] {A B : Matrix n n ℂ} (hAB : A ≤ B) : A.trace.re ≤ B.trace.re := by
  rw [Matrix.le_iff] at hAB; have hnn := (Complex.nonneg_iff.mp hAB.trace_nonneg).1
  rw [trace_sub, Complex.sub_re] at hnn; linarith
/-- Effect probability is nonnegative for PSD `E` and `ρ`. -/
theorem effectProb_nonneg {d : ℕ} {E ρ : Matrix (Fin d) (Fin d) ℂ}
    (hE : E.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ effectProb E ρ := (posSemidef_mul_trace_nonneg hE hρ).1
/-- Effect probability is at most `Re Tr(ρ)` (and hence `≤ 1` on density matrices). -/
theorem effectProb_le_trace {d : ℕ} {E ρ : Matrix (Fin d) (Fin d) ℂ} (hE : IsPOVMEffect E) (hρ : ρ.PosSemidef) :
    effectProb E ρ ≤ ρ.trace.re := by
  have hnn : 0 ≤ ((1 - E) * ρ).trace.re := (posSemidef_mul_trace_nonneg hE.2 hρ).1
  rw [sub_mul, one_mul, trace_sub, Complex.sub_re] at hnn; dsimp [effectProb]; linarith
/-- On a density matrix `ρ`, every POVM effect satisfies `0 ≤ effectProb E ρ ≤ 1`. -/
theorem effectProb_mem_unit {d : ℕ} {E ρ : Matrix (Fin d) (Fin d) ℂ} (hE : IsPOVMEffect E) (hρ : IsDensityMatrix ρ) :
    0 ≤ effectProb E ρ ∧ effectProb E ρ ≤ 1 := by
  have htr : ρ.trace.re = 1 := by rw [hρ.2, Complex.one_re]
  exact ⟨effectProb_nonneg hE.1 hρ.1, htr ▸ effectProb_le_trace hE hρ.1⟩
/-- The `d × d` maximally mixed state `I_d / d`. -/
noncomputable def maxMixedMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  ((1 : ℂ) / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)
/-- For every `d ≥ 1`, `maxMixedMatrix d` is a valid density matrix. -/
theorem maxMixedMatrix_isDensityMatrix {d : ℕ} (hd : 0 < d) : IsDensityMatrix (maxMixedMatrix d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hcoeff_nn : (0 : ℂ) ≤ (1 : ℂ) / (d : ℂ) := by rw [Complex.nonneg_iff]; refine ⟨by simp [hd_pos.le], by simp⟩
  constructor
  · exact Matrix.PosSemidef.one.smul hcoeff_nn
  · simp only [maxMixedMatrix, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'; field_simp [hd_ne]
/-- Every positive semidefinite matrix `A` satisfies `A ≤ (Re Tr(A)) • 1` in Loewner order. -/
theorem posSemidef_le_trace_smul_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    A ≤ (A.trace.re : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (IsHermitian.sub (IsSelfAdjoint.smul
    (show IsSelfAdjoint (A.trace.re : ℂ) from Complex.conj_ofReal _)
    (show IsSelfAdjoint (1 : Matrix (Fin d) (Fin d) ℂ) from isHermitian_one)) hA.1) fun x => ?_
  let U : Matrix (Fin d) (Fin d) ℂ := hA.1.eigenvectorUnitary; let u : Fin d → ℂ := Uᴴ *ᵥ x
  have hstar : star x ᵥ* U = star u := by simp only [u, star_mulVec, conjTranspose_conjTranspose]
  have hdiag : star x ⬝ᵥ (A *ᵥ x) = ∑ i : Fin d, (hA.1.eigenvalues i : ℂ) * (star (u i) * u i) := by
    conv_lhs => rw [hA.1.spectral_theorem, conjStarAlgAut_apply]
    change star x ⬝ᵥ ((U * diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) * star U) *ᵥ x) = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hstar,
      show star U *ᵥ x = u from rfl, show diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) *ᵥ u =
        fun i => (hA.1.eigenvalues i : ℂ) * u i by ext i; simp [Matrix.mulVec_diagonal], dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    change star (u i) * ((hA.1.eigenvalues i : ℂ) * u i) = (hA.1.eigenvalues i : ℂ) * (star (u i) * u i); ring
  have hnorm_u : star x ⬝ᵥ x = ∑ i : Fin d, star (u i) * u i := by
    have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
    rw [show star x ⬝ᵥ x = star x ⬝ᵥ ((U * Uᴴ) *ᵥ x) by rw [hU_mul, one_mulVec],
      ← mulVec_mulVec, dotProduct_mulVec, hstar]; rfl
  have hle_eig : ∀ i : Fin d, hA.1.eigenvalues i ≤ A.trace.re := fun i => by
    have hre := congrArg Complex.re hA.1.trace_eq_sum_eigenvalues; simp only [Complex.re_sum, Complex.ofReal_re] at hre
    rw [hre]; exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, hnorm_u,
    hdiag, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [show (A.trace.re : ℂ) * (star (u i) * u i) - (hA.1.eigenvalues i : ℂ) * (star (u i) * u i) =
      ((A.trace.re - hA.1.eigenvalues i : ℝ) : ℂ) * (star (u i) * u i) by push_cast; ring]
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hle_eig i), rfl⟩) (star_mul_self_nonneg (u i))
/-- Loewner dominance of `maxMixedMatrix d`: for any density matrix `ρ`, `(1 / d) • ρ ≤ maxMixedMatrix d`. -/
theorem inv_dim_smul_density_le_maxMixed {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    ((1 : ℂ) / (d : ℂ)) • ρ ≤ maxMixedMatrix d := by
  have hle := posSemidef_le_trace_smul_one hρ.1
  rw [show ρ.trace.re = 1 by rw [hρ.2, Complex.one_re], Complex.ofReal_one, one_smul, Matrix.le_iff] at hle
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hcoeff_nn : (0 : ℂ) ≤ (1 : ℂ) / (d : ℂ) := by
    rw [Complex.nonneg_iff]; exact ⟨by rw [show ((1 : ℂ) / (d : ℂ)).re = 1 / (d : ℝ) by simp]; positivity, by simp⟩
  rw [Matrix.le_iff, show maxMixedMatrix d - ((1 : ℂ) / (d : ℂ)) • ρ = ((1 : ℂ) / (d : ℂ)) • (1 - ρ) by
    simp only [maxMixedMatrix, smul_sub]]
  exact hle.smul hcoeff_nn
/-- Pure-state rank-1 projector `|ψ⟩⟨ψ| = vecMulVec ψ (star ψ)`. -/
def pureProj {d : ℕ} (ψ : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ := vecMulVec ψ (star ψ)
/-- A rank-1 projector `|ψ⟩⟨ψ|` of a unit vector `star ψ ⬝ᵥ ψ = 1` is a density matrix. -/
theorem pureProj_isDensityMatrix {d : ℕ} {ψ : Fin d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) : IsDensityMatrix (pureProj ψ) := by
  refine ⟨posSemidef_vecMulVec_self_star ψ, ?_⟩
  simp only [pureProj, trace_vecMulVec, dotProduct_comm ψ (star ψ), hψ]
/-- Singular-value / Schatten-1 trace norm `‖A‖_1 = Re Tr(√(Aᴴ * A))` on `Matrix n n ℂ`. -/
noncomputable def traceNorm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ℝ :=
  (CFC.sqrt (Aᴴ * A)).trace.re
/-- `traceNorm A` equals the sum of singular values `∑ i, √(λ_i(Aᴴ * A))`. -/
theorem traceNorm_eq_sum_singularValues {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    traceNorm A = ∑ i : n, Real.sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues i) := by
  unfold traceNorm; let H := Aᴴ * A; have hH_psd : H.PosSemidef := posSemidef_conjTranspose_mul_self A
  have hcfc : CFC.sqrt H = hH_psd.1.cfc (fun x => Real.sqrt (max x 0)) := by
    rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ H, hH_psd.1.cfc_eq]; refine congrArg hH_psd.1.cfc (funext fun x => ?_)
    simp [Real.coe_toNNReal']
  rw [hcfc, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  simp only [Function.comp_apply, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  change (Real.sqrt (max (hH_psd.1.eigenvalues i) 0) : ℂ).re = Real.sqrt (hH_psd.1.eigenvalues i)
  rw [Complex.ofReal_re, max_eq_left (hH_psd.eigenvalues_nonneg i)]
/-- `traceNorm A` is always nonnegative. -/
theorem traceNorm_nonneg {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : 0 ≤ traceNorm A := by
  rw [traceNorm_eq_sum_singularValues]; exact Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
/-- Trace norm of a Hermitian matrix equals the sum of absolute values of its eigenvalues. -/
theorem traceNorm_hermitian_eq_sum_abs {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : traceNorm A = ∑ i : n, |hA.eigenvalues i| := by
  unfold traceNorm; have hnn := (posSemidef_conjTranspose_mul_self A).nonneg
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have h_cfc_def : hA.cfc abs = U * diagonal (RCLike.ofReal ∘ abs ∘ hA.eigenvalues) * star U := by
    dsimp [IsHermitian.cfc, Unitary.conjStarAlgAut_apply, U]
  have h_abs_psd : (hA.cfc abs).PosSemidef := by
    change ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.eigenvectorUnitary)
      (diagonal (RCLike.ofReal (K := ℂ) ∘ abs ∘ hA.eigenvalues))).PosSemidef
    rw [Unitary.conjStarAlgAut_apply, Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff, posSemidef_diagonal_iff]
    intro i; simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    exact Complex.nonneg_iff.mpr ⟨abs_nonneg _, rfl⟩
  have h_abs_sq : hA.cfc abs * hA.cfc abs = Aᴴ * A := by
    have hU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hA_spec : A = U * diagonal (RCLike.ofReal (K := ℂ) ∘ hA.eigenvalues) * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
    have hdiag_sq : diagonal (RCLike.ofReal (K := ℂ) ∘ abs ∘ hA.eigenvalues) *
        diagonal (RCLike.ofReal (K := ℂ) ∘ abs ∘ hA.eigenvalues) =
        diagonal (RCLike.ofReal (K := ℂ) ∘ hA.eigenvalues) * diagonal (RCLike.ofReal (K := ℂ) ∘ hA.eigenvalues) := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; ext i
      simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]; norm_cast; rw [← sq, ← sq, sq_abs]
    rw [h_cfc_def, hA.eq]; conv_rhs => rw [hA_spec]
    simp only [mul_assoc, ← mul_assoc (star U) U _, hU, one_mul]
    rw [← mul_assoc _ (diagonal _) (star U), hdiag_sq, mul_assoc]
  rw [(CFC.sqrt_eq_iff (Aᴴ * A) (hA.cfc abs) hnn h_abs_psd.nonneg).mpr h_abs_sq, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  simp only [Function.comp_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re |hA.eigenvalues i|
private lemma norm_sq_eq_re_dotProduct {n : Type*} [Fintype n] (v : EuclideanSpace ℂ n) :
    ‖v‖ ^ 2 = (star v.ofLp ⬝ᵥ v.ofLp).re := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  calc ‖v‖ ^ 2 = ((‖v‖ ^ 2 : ℝ) : ℂ).re := (Complex.ofReal_re _).symm
    _ = ((‖v‖ : ℂ) ^ 2).re := by congr 1; push_cast; rfl
    _ = (star v.ofLp ⬝ᵥ v.ofLp).re := congrArg Complex.re h.symm
/-- **Finite-Dimensional Polar Decomposition (`exists_unitary_mul_sqrt_eq`):** For every `A : Matrix n n ℂ`, there
exists `U ∈ unitaryGroup n ℂ` with `(U : Matrix n n ℂ) * CFC.sqrt (Aᴴ * A) = A`. -/
theorem exists_unitary_mul_sqrt_eq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    ∃ U : unitaryGroup n ℂ, (U : Matrix n n ℂ) * CFC.sqrt (Aᴴ * A) = A := by
  let H := CFC.sqrt (Aᴴ * A); have hH_psd : H.PosSemidef := (CFC.sqrt_nonneg (Aᴴ * A)).posSemidef
  have hH_sq : H * H = Aᴴ * A :=
    by simpa [H, sq] using CFC.sq_sqrt (Aᴴ * A) (posSemidef_conjTranspose_mul_self A).nonneg
  let v := hH_psd.1.eigenvectorBasis; let s := hH_psd.1.eigenvalues; let S : Set n := {i : n | s i ≠ 0}
  let w : n → EuclideanSpace ℂ n := fun i => ((1 / s i : ℝ) : ℂ) • WithLp.toLp 2 (A *ᵥ (v i).ofLp)
  have hAHA : ∀ j : n, (Aᴴ * A) *ᵥ (v j).ofLp = ((s j ^ 2 : ℝ) : ℂ) • (v j).ofLp := fun j => by
    dsimp only [v, s]; rw [← hH_sq, ← mulVec_mulVec, hH_psd.1.mulVec_eigenvectorBasis j, mulVec_smul,
      hH_psd.1.mulVec_eigenvectorBasis j, smul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]; push_cast [sq]; rfl
  have hw_ortho : Orthonormal ℂ (S.domRestrict w) := by
    rw [orthonormal_iff_ite]; intro ⟨i, hi⟩ ⟨j, _⟩
    simp only [Set.domRestrict_apply, w, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, Complex.coe_algebraMap]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have hdot : star (A *ᵥ (v i).ofLp) ⬝ᵥ (A *ᵥ (v j).ofLp) = ((s i * s j : ℝ) : ℂ) * (if i = j then 1 else 0) := by
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec, hAHA j, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (star (v i).ofLp), ← EuclideanSpace.inner_eq_star_dotProduct,
        orthonormal_iff_ite.mp v.orthonormal i j]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, mul_one]; push_cast [sq]; rfl
      · simp [hij]
    rw [hdot]; by_cases hij : i = j
    · subst hij; have hsi_c : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
      simp only [↓reduceIte, mul_one, RCLike.star_def, Complex.conj_ofReal]; push_cast; field_simp [hsi_c]
    · simp [hij]
  obtain ⟨b, hb⟩ := hw_ortho.exists_orthonormalBasis_extension_of_card_eq (finrank_euclideanSpace (𝕜 := ℂ) (ι := n))
  let U_b := (EuclideanSpace.basisFun n ℂ).toBasis.toMatrix b.toBasis
  let U_v := (EuclideanSpace.basisFun n ℂ).toBasis.toMatrix v.toBasis
  let Ub_u : unitaryGroup n ℂ := ⟨U_b, (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  let Uv_u : unitaryGroup n ℂ := ⟨U_v, (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_mem_unitary v⟩
  let U : unitaryGroup n ℂ := Ub_u * star Uv_u; refine ⟨U, ?_⟩
  apply Matrix.toEuclideanLin.injective; apply v.toBasis.ext; intro i
  have hU_vi : (U : Matrix n n ℂ) *ᵥ (v i).ofLp = (b i).ofLp := by
    have hUv : (star U_v) *ᵥ (v i).ofLp = Pi.single i 1 := by
      rw [← show U_v *ᵥ Pi.single i 1 = (v i).ofLp from by ext j; rw [Matrix.mulVec_single_one]; rfl, mulVec_mulVec,
        show star U_v * U_v = 1 from Unitary.coe_star_mul_self Uv_u, one_mulVec]
    change (U_b * star U_v) *ᵥ (v i).ofLp = (b i).ofLp
    rw [← mulVec_mulVec, hUv]; ext j; rw [Matrix.mulVec_single_one]; rfl
  have h_lhs : (((U : Matrix n n ℂ) * H).toEuclideanLin (v i)).ofLp = (s i : ℂ) • (b i).ofLp := by
    change ((U : Matrix n n ℂ) * H) *ᵥ (v i).ofLp = _; dsimp only [v, s]
    rw [← mulVec_mulVec, hH_psd.1.mulVec_eigenvectorBasis i, mulVec_smul,
      RCLike.real_smul_eq_coe_smul (K := ℂ), hU_vi]; simp only [Complex.coe_algebraMap]
  have h_rhs : (A.toEuclideanLin (v i)).ofLp = (s i : ℂ) • (b i).ofLp := by
    change A *ᵥ (v i).ofLp = _; by_cases hi : s i = 0
    · have hz : ‖WithLp.toLp 2 (A *ᵥ (v i).ofLp)‖ ^ 2 = 0 := by
        rw [norm_sq_eq_re_dotProduct, star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec,
          hAHA i, hi]; simp
      have hraw : A *ᵥ (v i).ofLp = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
      rw [hraw, hi, Complex.ofReal_zero, zero_smul]
    · rw [congrArg WithLp.ofLp (hb i hi)]
      change A *ᵥ (v i).ofLp = (s i : ℂ) • (((1 / s i : ℝ) : ℂ) • (A *ᵥ (v i).ofLp))
      rw [smul_smul, show (s i : ℂ) * ((1 / s i : ℝ) : ℂ) = 1 by
        have hsi_c : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi; push_cast; field_simp [hsi_c], one_smul]
  exact WithLp.ofLp_injective 2 (h_lhs.trans h_rhs.symm)
private lemma norm_unitary_diag_le_one {n : Type*} [Fintype n] [DecidableEq n] (W : unitaryGroup n ℂ) (i : n) :
    ‖(W : Matrix n n ℂ) i i‖ ≤ 1 := by
  have hmul : (W : Matrix n n ℂ) * star (W : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self W
  have hre := congrArg Complex.re (show ((W : Matrix n n ℂ) * star (W : Matrix n n ℂ)) i i = 1 by
    rw [hmul, Matrix.one_apply_eq])
  rw [Matrix.mul_apply, Complex.re_sum, Complex.one_re, Finset.sum_congr rfl fun j _ =>
    show ((W : Matrix n n ℂ) i j * (star (W : Matrix n n ℂ)) j i).re = ‖(W : Matrix n n ℂ) i j‖ ^ 2 by
      change ((W : Matrix n n ℂ) i j * star ((W : Matrix n n ℂ) i j)).re = _
      rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]] at hre
  have hsq : ‖(W : Matrix n n ℂ) i i‖ ^ 2 ≤ 1 :=
    hre ▸ Finset.single_le_sum (fun j _ => sq_nonneg ‖(W : Matrix n n ℂ) i j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg ((W : Matrix n n ℂ) i i)]
/-- **Unitary Trace Duality Upper Bound (`norm_trace_unitary_mul_le_traceNorm`):** for every matrix `X` and unitary `W ∈
unitaryGroup n ℂ`, `‖(W * X).trace‖ ≤ traceNorm X`. -/
theorem norm_trace_unitary_mul_le_traceNorm {n : Type*} [Fintype n] [DecidableEq n]
    (W : unitaryGroup n ℂ) (X : Matrix n n ℂ) : ‖((W : Matrix n n ℂ) * X).trace‖ ≤ traceNorm X := by
  obtain ⟨U, hU⟩ := exists_unitary_mul_sqrt_eq X; let H := CFC.sqrt (Xᴴ * X)
  have hH_psd : H.PosSemidef := (CFC.sqrt_nonneg (Xᴴ * X)).posSemidef; let V := hH_psd.1.eigenvectorUnitary
  let M : unitaryGroup n ℂ := star V * W * U * V
  have htr : ((W : Matrix n n ℂ) * X).trace =
      ((M : Matrix n n ℂ) * diagonal (RCLike.ofReal (K := ℂ) ∘ hH_psd.1.eigenvalues)).trace := by
    have hspec : H = (V : Matrix n n ℂ) * diagonal (RCLike.ofReal (K := ℂ) ∘ hH_psd.1.eigenvalues) *
        star (V : Matrix n n ℂ) := by simpa [V, Unitary.conjStarAlgAut_apply] using hH_psd.1.spectral_theorem
    have hU' : (U : Matrix n n ℂ) * H = X := hU
    conv_lhs => rw [← hU', hspec]
    rw [show (W : Matrix n n ℂ) * ((U : Matrix n n ℂ) * ((V : Matrix n n ℂ) *
        diagonal (RCLike.ofReal (K := ℂ) ∘ hH_psd.1.eigenvalues) * star (V : Matrix n n ℂ))) =
        (((W : Matrix n n ℂ) * (U : Matrix n n ℂ) * (V : Matrix n n ℂ)) *
          diagonal (RCLike.ofReal (K := ℂ) ∘ hH_psd.1.eigenvalues)) * star (V : Matrix n n ℂ) by simp only [mul_assoc],
      trace_mul_cycle]; simp only [M, Submonoid.coe_mul, Unitary.coe_star, mul_assoc]
  rw [htr, show ((M : Matrix n n ℂ) * diagonal (RCLike.ofReal (K := ℂ) ∘ hH_psd.1.eigenvalues)).trace =
      ∑ i : n, (M : Matrix n n ℂ) i i * (hH_psd.1.eigenvalues i : ℂ) by simp [Matrix.trace, Matrix.mul_diagonal]]
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (g := fun i => hH_psd.1.eigenvalues i) fun i _ => ?_).trans_eq ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hH_psd.eigenvalues_nonneg i)]
    exact mul_le_of_le_one_left (hH_psd.eigenvalues_nonneg i) (norm_unitary_diag_le_one M i)
  · simpa [traceNorm, H] using (congrArg Complex.re hH_psd.1.trace_eq_sum_eigenvalues).symm

/-! ## Section 2: Frobenius Norms, Trace-Norm Inequalities, & Winter's Gentle Measurement -/
/-- Squared Frobenius (Hilbert–Schmidt) norm `‖A‖_F^2 = ∑_{i, j} ‖A_{i, j}‖^2`. -/
noncomputable def frobNormSq {n : Type*} [Fintype n] (A : Matrix n n ℂ) : ℝ := ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2
/-- Frobenius norm `‖A‖_F = √(‖A‖_F^2)`. -/
noncomputable def frobNorm {n : Type*} [Fintype n] (A : Matrix n n ℂ) : ℝ := Real.sqrt (frobNormSq A)
/-- `frobNormSq` is always nonnegative. -/
theorem frobNormSq_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℂ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
/-- `frobNorm` is always nonnegative. -/
theorem frobNorm_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℂ) : 0 ≤ frobNorm A := Real.sqrt_nonneg _
/-- `(frobNorm A)^2 = frobNormSq A`. -/
theorem frobNorm_sq {n : Type*} [Fintype n] (A : Matrix n n ℂ) : frobNorm A ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)
/-- `frobNormSq A` equals `Re Tr(Aᴴ * A)`. -/
theorem frobNormSq_eq_trace {n : Type*} [Fintype n] (A : Matrix n n ℂ) : frobNormSq A = (Aᴴ * A).trace.re := by
  unfold frobNormSq Matrix.trace Matrix.diag; rw [Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  change ‖A i j‖ ^ 2 = (star (A i j) * A i j).re
  rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
/-- `frobNormSq A` also equals `Re Tr(A * Aᴴ)`. -/
theorem frobNormSq_eq_trace_mul_conjTranspose {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    frobNormSq A = (A * Aᴴ).trace.re := by rw [frobNormSq_eq_trace, trace_mul_comm]
/-- `frobNormSq` is invariant under conjugate transpose. -/
theorem frobNormSq_conjTranspose {n : Type*} [Fintype n] (A : Matrix n n ℂ) : frobNormSq Aᴴ = frobNormSq A := by
  rw [frobNormSq_eq_trace, conjTranspose_conjTranspose, trace_mul_comm, ← frobNormSq_eq_trace]
/-- `frobNorm` is invariant under conjugate transpose. -/
theorem frobNorm_conjTranspose {n : Type*} [Fintype n] (A : Matrix n n ℂ) : frobNorm Aᴴ = frobNorm A := by
  simp only [frobNorm, frobNormSq_conjTranspose]
/-- `frobNormSq` is invariant under right multiplication by a unitary matrix. -/
theorem frobNormSq_mul_unitary {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (U : unitaryGroup n ℂ) :
    frobNormSq (A * (U : Matrix n n ℂ)) = frobNormSq A := by
  rw [frobNormSq_eq_trace_mul_conjTranspose, conjTranspose_mul,
    show ((U : Matrix n n ℂ)ᴴ) = ((star U : unitaryGroup n ℂ) : Matrix n n ℂ) from rfl,
    mul_assoc, ← mul_assoc (U : Matrix n n ℂ), Unitary.coe_mul_star_self U, one_mul,
    ← frobNormSq_eq_trace_mul_conjTranspose]
/-- Matrix Frobenius Cauchy–Schwarz inequality: `‖Tr(Aᴴ * B)‖ ≤ ‖A‖_F * ‖B‖_F`. -/
theorem norm_trace_mul_le_frob {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    ‖(Aᴴ * B).trace‖ ≤ frobNorm A * frobNorm B := by
  have h1 : ‖(Aᴴ * B).trace‖ ≤ ∑ j : n, ∑ i : n, ‖A i j‖ * ‖B i j‖ := by
    rw [Matrix.trace]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    change ‖(Aᴴ * B) j j‖ ≤ ∑ i : n, ‖A i j‖ * ‖B i j‖; rw [Matrix.mul_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_mul, conjTranspose_apply, RCLike.star_def, Complex.norm_conj])
  have hcs : (∑ p : n × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 ≤ frobNormSq A * frobNormSq B := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (n × n))
      (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
    rw [frobNormSq, frobNormSq, ← Fintype.sum_prod_type' (fun i j => ‖A i j‖ ^ 2),
      ← Fintype.sum_prod_type' (fun i j => ‖B i j‖ ^ 2)]
    exact hsq
  have hsum_eq : ∑ j : n, ∑ i : n, ‖A i j‖ * ‖B i j‖ = ∑ p : n × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  have hnn1 : 0 ≤ ∑ p : n × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnn2 : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)
  have hsq2 : (∑ p : n × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
    rw [mul_pow, frobNorm_sq, frobNorm_sq]; exact hcs
  have h2 : ∑ p : n × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ ≤ frobNorm A * frobNorm B := by nlinarith
  exact h1.trans (hsum_eq ▸ h2)
/-- **Frobenius-to-Trace-Norm Bound (`traceNorm_mul_le_frob`):** `‖A * B‖_1 ≤ ‖A‖_F * ‖B‖_F`. -/
theorem traceNorm_mul_le_frob {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    traceNorm (A * B) ≤ frobNorm A * frobNorm B := by
  obtain ⟨U, hU⟩ := exists_unitary_mul_sqrt_eq (A * B)
  have hsqrt : CFC.sqrt ((A * B)ᴴ * (A * B)) = (Aᴴ * (U : Matrix n n ℂ))ᴴ * B := by
    have h1 := congrArg (fun M => (U : Matrix n n ℂ)ᴴ * M) hU
    rw [← mul_assoc, show (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 from Unitary.coe_star_mul_self U, one_mul] at h1
    rw [h1, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
  have hre : traceNorm (A * B) ≤ ‖((Aᴴ * (U : Matrix n n ℂ))ᴴ * B).trace‖ := by
    unfold traceNorm; rw [hsqrt]; exact Complex.re_le_norm _
  have hcs := norm_trace_mul_le_frob (Aᴴ * (U : Matrix n n ℂ)) B
  have hfrob : frobNorm (Aᴴ * (U : Matrix n n ℂ)) = frobNorm A := by
    simp only [frobNorm, frobNormSq_mul_unitary, frobNormSq_conjTranspose]
  exact hre.trans (hcs.trans_eq (by rw [hfrob]))
/-- **Trace-Norm Triangle Inequality (`traceNorm_add_le`):** `‖A + B‖_1 ≤ ‖A‖_1 + ‖B‖_1`. -/
theorem traceNorm_add_le {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  obtain ⟨U, hU⟩ := exists_unitary_mul_sqrt_eq (A + B)
  have hsqrt : CFC.sqrt ((A + B)ᴴ * (A + B)) = star (U : Matrix n n ℂ) * (A + B) := by
    have h1 := congrArg (fun M => star (U : Matrix n n ℂ) * M) hU
    rwa [← mul_assoc, Unitary.coe_star_mul_self U, one_mul] at h1
  unfold traceNorm; rw [hsqrt, Matrix.mul_add, trace_add, Complex.add_re]
  have hA : (star (U : Matrix n n ℂ) * A).trace.re ≤ traceNorm A :=
    (Complex.re_le_norm _).trans (norm_trace_unitary_mul_le_traceNorm (star U) A)
  have hB : (star (U : Matrix n n ℂ) * B).trace.re ≤ traceNorm B :=
    (Complex.re_le_norm _).trans (norm_trace_unitary_mul_le_traceNorm (star U) B)
  change _ ≤ traceNorm A + traceNorm B; linarith
/-- Triangle inequality for Frobenius norm: `‖A + B‖_F ≤ ‖A‖_F + ‖B‖_F`. -/
theorem frobNorm_add_le {n : Type*} [Fintype n] (A B : Matrix n n ℂ) : frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hsq : frobNormSq (A + B) = frobNormSq A + 2 * (Aᴴ * B).trace.re + frobNormSq B := by
    rw [frobNormSq_eq_trace, frobNormSq_eq_trace, frobNormSq_eq_trace, conjTranspose_add, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add, Complex.add_re, Complex.add_re, Complex.add_re]
    have hcross : (Bᴴ * A).trace.re = (Aᴴ * B).trace.re := by
      rw [show Bᴴ * A = (Aᴴ * B)ᴴ by rw [conjTranspose_mul, conjTranspose_conjTranspose], trace_conjTranspose]
      exact Complex.conj_re _
    linarith
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B), ?_⟩
  have hre : (Aᴴ * B).trace.re ≤ frobNorm A * frobNorm B := (Complex.re_le_norm _).trans (norm_trace_mul_le_frob A B)
  rw [hsq, add_sq, frobNorm_sq, frobNorm_sq]; linarith
/-- **POVM Distinguishing Advantage Bound (`abs_effectProb_sub_le_half_traceNorm`):** For any POVM effect `0 ≤ E ≤ I`
and any two density matrices `ρ, σ`, `|Tr(E ρ) - Tr(E σ)| ≤ (1 / 2) ‖ρ - σ‖_1`. -/
theorem abs_effectProb_sub_le_half_traceNorm {d : ℕ} {E ρ σ : Matrix (Fin d) (Fin d) ℂ}
    (hE : IsPOVMEffect E) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    |effectProb E ρ - effectProb E σ| ≤ (1 / 2 : ℝ) * traceNorm (ρ - σ) := by
  let Δ := ρ - σ; have hΔ_herm : Δ.IsHermitian := hρ.1.1.sub hσ.1.1
  let U := hΔ_herm.eigenvectorUnitary; let ev := hΔ_herm.eigenvalues
  have hsum_ev : ∑ i : Fin d, ev i = 0 := by
    have hre := congrArg Complex.re hΔ_herm.trace_eq_sum_eigenvalues
    simp only [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] at hre
    have hΔ_tr : Δ.trace.re = 0 := by rw [trace_sub, hρ.2, hσ.2, sub_self, Complex.zero_re]
    dsimp only [ev]; linarith
  have hpos_neg_sum : ∑ i : Fin d, max (ev i) 0 = (1 / 2 : ℝ) * ∑ i : Fin d, |ev i| := by
    have h2 : ∑ i : Fin d, 2 * max (ev i) 0 = ∑ i : Fin d, (|ev i| + ev i) := Finset.sum_congr rfl fun i _ => by
      rcases le_total 0 (ev i) with h | h <;>
        [rw [max_eq_left h, abs_of_nonneg h]; rw [max_eq_right h, abs_of_nonpos h]] <;> ring
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_ev, add_zero] at h2; linarith
  have hbound : ∀ F : Matrix (Fin d) (Fin d) ℂ, IsPOVMEffect F →
      (F * Δ).trace.re ≤ (1 / 2 : ℝ) * traceNorm Δ := fun F hF => by
    let UM : Matrix (Fin d) (Fin d) ℂ := U; let F' := star UM * F * UM
    have hF'_psd : F'.PosSemidef := hF.1.conjTranspose_mul_mul_same _
    have hF'_le1 : (1 - F').PosSemidef := by
      rw [show 1 - F' = UMᴴ * (1 - F) * UM by
        rw [Matrix.mul_sub, Matrix.sub_mul, mul_one, show UMᴴ * UM = 1 from Unitary.coe_star_mul_self U]; rfl]
      exact hF.2.conjTranspose_mul_mul_same _
    have hdiag_mem : ∀ i : Fin d, 0 ≤ (F' i i).re ∧ (F' i i).re ≤ 1 := fun i => by
      have h1 := hF'_psd.dotProduct_mulVec_nonneg (Pi.single i 1)
      have h2 := hF'_le1.dotProduct_mulVec_nonneg (Pi.single i 1)
      rw [show star (Pi.single i (1 : ℂ)) ⬝ᵥ (F' *ᵥ Pi.single i 1) = F' i i by
        simp [dotProduct, Matrix.mulVec_single_one, Pi.single_apply]] at h1
      rw [show star (Pi.single i (1 : ℂ)) ⬝ᵥ ((1 - F') *ᵥ Pi.single i 1) = 1 - F' i i by
        simp [dotProduct, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_single_one, Pi.single_apply]] at h2
      have hr2 := (Complex.nonneg_iff.mp h2).1; rw [Complex.sub_re, Complex.one_re] at hr2
      exact ⟨(Complex.nonneg_iff.mp h1).1, by linarith⟩
    have hspec : Δ = UM * diagonal (RCLike.ofReal (K := ℂ) ∘ ev) * star UM := by
      simpa [UM, U, ev, Unitary.conjStarAlgAut_apply] using hΔ_herm.spectral_theorem
    have htr_F : (F * Δ).trace = (F' * diagonal (RCLike.ofReal (K := ℂ) ∘ ev)).trace := by
      conv_lhs => rw [hspec]
      rw [show F * (UM * diagonal (RCLike.ofReal (K := ℂ) ∘ ev) * star UM) =
          (F * UM * diagonal (RCLike.ofReal (K := ℂ) ∘ ev)) * star UM by simp only [mul_assoc],
        trace_mul_comm]; simp only [F', mul_assoc]
    rw [htr_F, show (F' * diagonal (RCLike.ofReal (K := ℂ) ∘ ev)).trace.re = ∑ i : Fin d, (F' i i).re * ev i by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
          Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero],
      traceNorm_hermitian_eq_sum_abs hΔ_herm, ← hpos_neg_sum]
    refine Finset.sum_le_sum fun i _ => ?_; rcases le_total 0 (ev i) with h | h
    · rw [max_eq_left h]; exact mul_le_of_le_one_left h (hdiag_mem i).2
    · rw [max_eq_right h]; exact mul_nonpos_of_nonneg_of_nonpos (hdiag_mem i).1 h
  have h1 : effectProb E ρ - effectProb E σ ≤ (1 / 2 : ℝ) * traceNorm Δ := by
    rw [show effectProb E ρ - effectProb E σ = (E * Δ).trace.re by
      dsimp [effectProb, Δ]; rw [Matrix.mul_sub, trace_sub, Complex.sub_re]]; exact hbound E hE
  have h2 : -(effectProb E ρ - effectProb E σ) ≤ (1 / 2 : ℝ) * traceNorm Δ := by
    rw [show -(effectProb E ρ - effectProb E σ) = ((1 - E) * Δ).trace.re by
      dsimp [effectProb, Δ]; rw [sub_mul, one_mul, Matrix.mul_sub, trace_sub, trace_sub, Complex.sub_re,
        Complex.sub_re, hρ.2, hσ.2, sub_self, trace_sub, Complex.sub_re]; ring]
    exact hbound (1 - E) ⟨hE.2, by simpa using hE.1⟩
  exact abs_le.mpr ⟨by linarith, h1⟩
private lemma isPOVMEffect_eigenvalues_le_one {d : ℕ} {E : Matrix (Fin d) (Fin d) ℂ} (hE : IsPOVMEffect E)
    (i : Fin d) : hE.1.1.eigenvalues i ≤ 1 := by
  let v : Fin d → ℂ := (hE.1.1.eigenvectorBasis i).ofLp
  have hdot1 : star v ⬝ᵥ v = 1 := by
    have h := orthonormal_iff_ite.mp hE.1.1.eigenvectorBasis.orthonormal i i
    simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct] at h; rw [dotProduct_comm]; exact h
  have hdotE : star v ⬝ᵥ (E *ᵥ v) = (hE.1.1.eigenvalues i : ℂ) := by
    rw [hE.1.1.mulVec_eigenvectorBasis i, RCLike.real_smul_eq_coe_smul (K := ℂ),
      dotProduct_smul, smul_eq_mul, RCLike.ofReal_eq_complex_ofReal, hdot1, mul_one]
  have hnn := (Complex.nonneg_iff.mp (hE.2.dotProduct_mulVec_nonneg v)).1
  rw [sub_mulVec, one_mulVec, dotProduct_sub, hdot1, hdotE, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hnn
  linarith
/-- Helper lemma: for `0 ≤ E ≤ 1`, `(1 - √E) * (1 - √E) ≤ 1 - E` in the Loewner order. -/
theorem one_sub_sqrt_sq_le_one_sub {d : ℕ} {E : Matrix (Fin d) (Fin d) ℂ} (hE : IsPOVMEffect E) :
    (1 - CFC.sqrt E) * (1 - CFC.sqrt E) ≤ 1 - E := by
  let U : Matrix (Fin d) (Fin d) ℂ := hE.1.1.eigenvectorUnitary; let ev := hE.1.1.eigenvalues
  have hU_mul : star U * U = 1 := Unitary.coe_star_mul_self hE.1.1.eigenvectorUnitary
  have h1_diag : (1 : Matrix (Fin d) (Fin d) ℂ) = U * 1 * star U := by
    rw [mul_one]; exact (Unitary.coe_mul_star_self _).symm
  have hsqrt_diag : CFC.sqrt E = U * diagonal (fun i => ((Real.sqrt (ev i) : ℝ) : ℂ)) * star U := by
    rw [show CFC.sqrt E = hE.1.1.cfc (fun x => Real.sqrt (max x 0)) by
        rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ E hE.1.nonneg, hE.1.1.cfc_eq]
        exact congrArg hE.1.1.cfc (funext fun x => by simp [Real.coe_toNNReal']),
      IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    congr 2; ext i j; simp only [diagonal_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    split_ifs with hij
    · dsimp only [ev]; simp [max_eq_left (hE.1.eigenvalues_nonneg i)]
    · rfl
  let D : Matrix (Fin d) (Fin d) ℂ := diagonal (fun i => ((1 - Real.sqrt (ev i) : ℝ) : ℂ))
  have hsub_diag : 1 - CFC.sqrt E = U * D * star U := by
    rw [hsqrt_diag]; conv_lhs => rw [h1_diag]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, diagonal_apply, D]; split_ifs <;> simp
  have hsq_diag : (1 - CFC.sqrt E) * (1 - CFC.sqrt E) = U * (D * D) * star U := by
    rw [hsub_diag, show (U * D * star U) * (U * D * star U) = U * (D * (star U * U) * D) * star U by
      simp only [mul_assoc], hU_mul, mul_one]
  have hrhs_diag : 1 - E = U * diagonal (fun i => ((1 - ev i : ℝ) : ℂ)) * star U := by
    rw [show E = U * diagonal (fun i => ((ev i : ℝ) : ℂ)) * star U by
      simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def] using hE.1.1.spectral_theorem]
    conv_lhs => rw [h1_diag]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, diagonal_apply]; split_ifs <;> simp
  rw [Matrix.le_iff, hsq_diag, hrhs_diag, ← Matrix.sub_mul, ← Matrix.mul_sub]
  refine PosSemidef.mul_mul_conjTranspose_same ?_ U
  rw [show diagonal (fun i => ((1 - ev i : ℝ) : ℂ)) - D * D =
      diagonal (fun i => (((1 - ev i) - (1 - Real.sqrt (ev i)) ^ 2 : ℝ) : ℂ)) by
    dsimp [D]; rw [diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.sub_apply, diagonal_apply_eq]; push_cast; ring
    · simp only [Matrix.sub_apply, diagonal_apply_ne _ hij, sub_zero], posSemidef_diagonal_iff]
  intro i; rw [Complex.nonneg_iff, Complex.ofReal_re]; refine ⟨?_, rfl⟩
  have h0 := hE.1.eigenvalues_nonneg i; have h1 := isPOVMEffect_eigenvalues_le_one hE i
  have hsq_le : ev i ≤ Real.sqrt (ev i) := by
    have hm := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr h1) (Real.sqrt_nonneg (ev i))
    rwa [← Real.sqrt_mul h0, Real.sqrt_mul_self h0, mul_one] at hm
  nlinarith [Real.sq_sqrt h0]
/-- **Winter's Gentle Measurement Lemma (`winter_gentle_measurement`):** If `ρ` is a density matrix and `0 ≤ E ≤ I` is a
POVM effect with `Tr(E ρ) ≥ 1 - ε`, then `‖ρ - √E ρ √E‖_1 ≤ 2 √ε`. -/
theorem winter_gentle_measurement {d : ℕ} {E ρ : Matrix (Fin d) (Fin d) ℂ}
    (hE : IsPOVMEffect E) (hρ : IsDensityMatrix ρ) {ε : ℝ} (_hε : 0 ≤ ε) (hacc : 1 - ε ≤ effectProb E ρ) :
    traceNorm (ρ - CFC.sqrt E * ρ * CFC.sqrt E) ≤ 2 * Real.sqrt ε := by
  let S := CFC.sqrt E; let R := CFC.sqrt ρ; have hS_h : Sᴴ = S := (CFC.sqrt_nonneg E).posSemidef.1.eq
  have hR_h : Rᴴ = R := (CFC.sqrt_nonneg ρ).posSemidef.1.eq
  have hS_sq : S * S = E := by simpa [S, sq] using CFC.sq_sqrt E hE.1.nonneg
  have hR_sq : R * R = ρ := by simpa [R, sq] using CFC.sq_sqrt ρ hρ.1.nonneg
  have h1S_R : frobNorm ((1 - S) * R) ≤ Real.sqrt ε := Real.sqrt_le_sqrt <| by
    have htr1 : frobNormSq ((1 - S) * R) ≤ (R * (1 - E) * R).trace.re := by
      rw [frobNormSq_eq_trace, show ((1 - S) * R)ᴴ * ((1 - S) * R) = R * ((1 - S) * (1 - S)) * R by
        rw [conjTranspose_mul, hR_h, conjTranspose_sub, conjTranspose_one, hS_h]; simp only [mul_assoc]]
      exact loewner_trace_re_mono (by simpa only [hR_h] using loewner_conj_mono (one_sub_sqrt_sq_le_one_sub hE) R)
    have htr2 : (R * (1 - E) * R).trace.re = 1 - effectProb E ρ := by
      rw [trace_mul_cycle, hR_sq, mul_sub, mul_one, trace_sub, Complex.sub_re, hρ.2, Complex.one_re, trace_mul_comm]
      rfl
    linarith
  have hR_norm : frobNorm R = 1 := by
    unfold frobNorm; rw [frobNormSq_eq_trace, hR_h, hR_sq, hρ.2, Complex.one_re, Real.sqrt_one]
  have hSR_norm : frobNorm (S * R) ≤ 1 := by
    unfold frobNorm; rw [show frobNormSq (S * R) = effectProb E ρ by
      rw [frobNormSq_eq_trace, conjTranspose_mul, hR_h, hS_h, show ((R * S) * (S * R)).trace = (E * ρ).trace by
          rw [show (R * S) * (S * R) = R * ((S * S) * R) by simp only [mul_assoc], trace_mul_comm]
          simp only [mul_assoc, hS_sq, hR_sq]]; rfl]
    exact Real.sqrt_le_one.mpr (effectProb_mem_unit hE hρ).2
  have hR_1S : frobNorm (R * (1 - S)) ≤ Real.sqrt ε := by
    rw [show R * (1 - S) = ((1 - S) * R)ᴴ by rw [conjTranspose_mul, hR_h, conjTranspose_sub, conjTranspose_one, hS_h],
      frobNorm_conjTranspose]; exact h1S_R
  rw [show ρ - CFC.sqrt E * ρ * CFC.sqrt E = ((1 - S) * R) * R + (S * R) * (R * (1 - S)) by
    dsimp only [S]; rw [← hR_sq]; simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]; abel]
  have h1 := traceNorm_mul_le_frob ((1 - S) * R) R; rw [hR_norm, mul_one] at h1
  have h2' := mul_le_mul hSR_norm hR_1S (frobNorm_nonneg _) zero_le_one
  linarith [traceNorm_add_le (((1 - S) * R) * R) ((S * R) * (R * (1 - S))),
    traceNorm_mul_le_frob (S * R) (R * (1 - S)), Real.sqrt_nonneg ε]
/-- Left multiplication by `√E` for a POVM effect `0 ≤ E ≤ I` does not increase Frobenius norm. -/
theorem frobNorm_sqrt_povm_mul_le {d : ℕ} {E Y : Matrix (Fin d) (Fin d) ℂ} (hE : IsPOVMEffect E) :
    frobNorm (CFC.sqrt E * Y) ≤ frobNorm Y := by
  let S := CFC.sqrt E; have hS_psd : S.PosSemidef := (CFC.sqrt_nonneg E).posSemidef
  have hS_herm : Sᴴ = S := hS_psd.1.eq
  have hS_sq : S * S = E := by have hsq := CFC.sq_sqrt E hE.1.nonneg; simpa [S, sq] using hsq
  have hle : (S * Y)ᴴ * (S * Y) ≤ Yᴴ * Y := by
    have h1 : (S * Y)ᴴ * (S * Y) = Yᴴ * E * Y := by
      rw [conjTranspose_mul, hS_herm, mul_assoc, ← mul_assoc S S Y, hS_sq, ← mul_assoc]
    rw [h1]; have hc := loewner_conj_mono (Matrix.le_iff.mpr (by simpa using hE.2)) Yᴴ
    simpa only [conjTranspose_conjTranspose, mul_one] using hc
  unfold frobNorm; apply Real.sqrt_le_sqrt
  rw [frobNormSq_eq_trace, frobNormSq_eq_trace]; exact loewner_trace_re_mono hle
/-- Sequential unnormalized density evolution `ρ̃_{t+1} = √(E t) * ρ̃_t * √(E t)`. -/
noncomputable def seqPostselect {d : ℕ} (E : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ρ0 : Matrix (Fin d) (Fin d) ℂ) : ℕ → Matrix (Fin d) (Fin d) ℂ
  | 0 => ρ0
  | t + 1 => CFC.sqrt (E t) * seqPostselect E ρ0 t * CFC.sqrt (E t)
/-- Sequential Hilbert–Schmidt square-root operator `X_{t+1} = √(E t) * X_t`. -/
noncomputable def seqRoot {d : ℕ} (E : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (X0 : Matrix (Fin d) (Fin d) ℂ) : ℕ → Matrix (Fin d) (Fin d) ℂ
  | 0 => X0
  | t + 1 => CFC.sqrt (E t) * seqRoot E X0 t
/-- For `X_0 = √ρ_*`, `X_t * X_tᴴ` equals `seqPostselect E ρ_* t`. -/
theorem seqRoot_mul_conjTranspose {d : ℕ} {E : ℕ → Matrix (Fin d) (Fin d) ℂ}
    (hE : ∀ t, IsPOVMEffect (E t)) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    ∀ t : ℕ, seqRoot E (CFC.sqrt ρ) t * (seqRoot E (CFC.sqrt ρ) t)ᴴ = seqPostselect E ρ t
  | 0 => by
      have hR_psd : (CFC.sqrt ρ).PosSemidef := (CFC.sqrt_nonneg ρ).posSemidef
      rw [seqRoot, seqPostselect, hR_psd.1.eq]; have hsq := CFC.sq_sqrt ρ hρ.1.nonneg; simpa [sq] using hsq
  | t + 1 => by
      have hS_psd : (CFC.sqrt (E t)).PosSemidef := (CFC.sqrt_nonneg (E t)).posSemidef
      rw [seqRoot, seqPostselect, conjTranspose_mul, hS_psd.1.eq]; have ih := seqRoot_mul_conjTranspose hE hρ t
      rw [mul_assoc, ← mul_assoc (seqRoot E (CFC.sqrt ρ) t), ih, ← mul_assoc]
/-- **Sequential Hilbert–Schmidt Gentle Stability (`seq_gentle_frob_dist`):** if each POVM effect `E t` (`t < T`)
accepts `ρ` with probability `≥ 1 - ε`, then `‖√ρ - X_T‖_F ≤ T √ε`. -/
theorem seq_gentle_frob_dist {d : ℕ} {E : ℕ → Matrix (Fin d) (Fin d) ℂ}
    (hE : ∀ t, IsPOVMEffect (E t)) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ T : ℕ, (∀ t < T, 1 - ε ≤ effectProb (E t) ρ) →
    frobNorm (CFC.sqrt ρ - seqRoot E (CFC.sqrt ρ) T) ≤ (T : ℝ) * Real.sqrt ε
  | 0, _ => by simp [seqRoot, frobNorm, frobNormSq]
  | t + 1, hacc => by
      have hih := seq_gentle_frob_dist hE hρ hε t (fun j hj => hacc j (Nat.lt_succ_of_lt hj))
      let S := CFC.sqrt (E t); let R := CFC.sqrt ρ; have hS_h : Sᴴ = S := (CFC.sqrt_nonneg (E t)).posSemidef.1.eq
      have hR_h : Rᴴ = R := (CFC.sqrt_nonneg ρ).posSemidef.1.eq
      have hR_sq : R * R = ρ := by simpa [R, sq] using CFC.sq_sqrt ρ hρ.1.nonneg
      have hstep : frobNorm ((1 - S) * R) ≤ Real.sqrt ε := Real.sqrt_le_sqrt <| by
        have hlo : frobNormSq ((1 - S) * R) ≤ (R * (1 - E t) * R).trace.re := by
          rw [frobNormSq_eq_trace, show ((1 - S) * R)ᴴ * ((1 - S) * R) = R * ((1 - S) * (1 - S)) * R by
            rw [conjTranspose_mul, hR_h, conjTranspose_sub, conjTranspose_one, hS_h]; simp only [mul_assoc]]
          exact loewner_trace_re_mono
            (by simpa only [hR_h] using loewner_conj_mono (one_sub_sqrt_sq_le_one_sub (hE t)) R)
        have htr2 : (R * (1 - E t) * R).trace.re = 1 - effectProb (E t) ρ := by
          rw [trace_mul_cycle, hR_sq, mul_sub, mul_one, trace_sub, Complex.sub_re, hρ.2, Complex.one_re, trace_mul_comm]
          rfl
        linarith [hacc t (Nat.lt_succ_self t)]
      rw [seqRoot, show R - S * seqRoot E R t = (1 - S) * R + S * (R - seqRoot E R t) by
        simp only [sub_mul, mul_sub, one_mul]; abel]
      have hcast : ((t + 1 : ℕ) : ℝ) * Real.sqrt ε = (t : ℝ) * Real.sqrt ε + Real.sqrt ε := by push_cast; ring
      linarith [frobNorm_add_le ((1 - S) * R) (S * (R - seqRoot E R t)),
        frobNorm_sqrt_povm_mul_le (hE t) (Y := R - seqRoot E R t)]
/-- **Sequential Density Trace Survival Bound (`seq_gentle_trace_lower`):** if each `E t` (`t < T`) accepts `ρ` with
probability `≥ 1 - ε` and `T √ε ≤ 1`, then `Re Tr(seqPostselect E ρ T) ≥ (1 - T √ε)^2`. -/
theorem seq_gentle_trace_lower {d : ℕ} {E : ℕ → Matrix (Fin d) (Fin d) ℂ}
    (hE : ∀ t, IsPOVMEffect (E t)) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ)
    {ε : ℝ} (hε : 0 ≤ ε) (T : ℕ) (hT : (T : ℝ) * Real.sqrt ε ≤ 1) (hacc : ∀ t < T, 1 - ε ≤ effectProb (E t) ρ) :
    (1 - (T : ℝ) * Real.sqrt ε) ^ 2 ≤ (seqPostselect E ρ T).trace.re := by
  let R := CFC.sqrt ρ; let XT := seqRoot E R T
  have hR_norm : frobNorm R = 1 := by
    unfold frobNorm; rw [frobNormSq_eq_trace, (CFC.sqrt_nonneg ρ).posSemidef.1.eq,
      show R * R = ρ by simpa [R, sq] using CFC.sq_sqrt ρ hρ.1.nonneg, hρ.2, Complex.one_re, Real.sqrt_one]
  have htri : frobNorm R ≤ frobNorm (R - XT) + frobNorm XT :=
    by simpa [sub_add_cancel] using frobNorm_add_le (R - XT) XT
  have hlow : 1 - (T : ℝ) * Real.sqrt ε ≤ frobNorm XT := by linarith [seq_gentle_frob_dist hE hρ hε T hacc]
  have hsq_le : (1 - (T : ℝ) * Real.sqrt ε) ^ 2 ≤ frobNormSq XT := by
    rw [← frobNorm_sq]; exact sq_le_sq' (by linarith [frobNorm_nonneg XT]) hlow
  rwa [frobNormSq_eq_trace_mul_conjTranspose, seqRoot_mul_conjTranspose hE hρ T] at hsq_le

/-! ## Section 3: Sequential Postselection from `I_{2^{m'}} / 2^{m'}` & Loewner Trace Sandwich -/
/-- Sequential unnormalized state `ρ̃_t` obtained by applying POVM effects `E 0, …, E (t - 1)` starting from the
`m'`-qubit maximally mixed state `I_{2^{m'}} / 2^{m'}`. -/
noncomputable def postselectFromMaxMixed {m' : ℕ} (E : ℕ → Matrix (Fin (2 ^ m')) (Fin (2 ^ m')) ℂ) (t : ℕ) :
    Matrix (Fin (2 ^ m')) (Fin (2 ^ m')) ℂ := seqPostselect E (maxMixedMatrix (2 ^ m')) t
/-- Each sequentially postselected state `ρ̃_t` remains positive semidefinite. -/
theorem postselectFromMaxMixed_posSemidef {m' : ℕ} (E : ℕ → Matrix (Fin (2 ^ m')) (Fin (2 ^ m')) ℂ) :
    ∀ t : ℕ, (postselectFromMaxMixed E t).PosSemidef
  | 0 => (maxMixedMatrix_isDensityMatrix (Nat.two_pow_pos m')).1
  | t + 1 => by
      have ih := postselectFromMaxMixed_posSemidef E t
      have hS_herm : (CFC.sqrt (E t))ᴴ = CFC.sqrt (E t) := ((CFC.sqrt_nonneg (E t)).posSemidef).1.eq
      rw [postselectFromMaxMixed, seqPostselect]
      change (CFC.sqrt (E t) * postselectFromMaxMixed E t * CFC.sqrt (E t)).PosSemidef
      nth_rw 2 [← hS_herm]
      exact ih.mul_mul_conjTranspose_same _
/-- Sequential Loewner dominance: `2^{-m'} • seqPostselect E ρ_* t ≤ postselectFromMaxMixed E t` for every density
matrix `ρ_*`. -/
theorem inv_two_pow_smul_seqPostselect_le {m' : ℕ} {E : ℕ → Matrix (Fin (2 ^ m')) (Fin (2 ^ m')) ℂ}
    {ρ : Matrix (Fin (2 ^ m')) (Fin (2 ^ m')) ℂ} (hρ : IsDensityMatrix ρ) :
    ∀ t : ℕ, ((1 : ℂ) / ((2 ^ m' : ℕ) : ℂ)) • seqPostselect E ρ t ≤ postselectFromMaxMixed E t
  | 0 => inv_dim_smul_density_le_maxMixed hρ
  | t + 1 => by
      have ih := inv_two_pow_smul_seqPostselect_le (E := E) hρ t; have hconj := loewner_conj_mono ih (CFC.sqrt (E t))
      have hS_herm : (CFC.sqrt (E t))ᴴ = CFC.sqrt (E t) := ((CFC.sqrt_nonneg (E t)).posSemidef).1.eq
      rw [seqPostselect, postselectFromMaxMixed, seqPostselect]
      rw [Matrix.mul_smul, Matrix.smul_mul, hS_herm] at hconj; exact hconj
/-- Upper trace decay across `T` informative postselection steps (`Tr(E_t ρ̃_t) ≤ (2/3) Tr(ρ̃_t)`): `Re Tr(ρ̃_T) ≤ (2 /
3)^T`. -/
theorem postselectFromMaxMixed_trace_le {m' : ℕ} {E : ℕ → Matrix (Fin (2 ^ m')) (Fin (2 ^ m')) ℂ}
    (hE : ∀ t, IsPOVMEffect (E t)) : ∀ T : ℕ, (∀ t < T, effectProb (E t) (postselectFromMaxMixed E t) ≤
    (2 / 3 : ℝ) * (postselectFromMaxMixed E t).trace.re) → (postselectFromMaxMixed E T).trace.re ≤ (2 / 3 : ℝ) ^ T
  | 0, _ => by
      have hd := (maxMixedMatrix_isDensityMatrix (Nat.two_pow_pos m')).2
      rw [postselectFromMaxMixed, seqPostselect, hd, Complex.one_re, pow_zero]
  | t + 1, hinf => by
      have ih := postselectFromMaxMixed_trace_le hE t (fun j hj => hinf j (Nat.lt_succ_of_lt hj))
      have hS_sq : CFC.sqrt (E t) * CFC.sqrt (E t) = E t := by
        have hsq := CFC.sq_sqrt (E t) (hE t).1.nonneg; simpa [sq] using hsq
      have hstep : (postselectFromMaxMixed E (t + 1)).trace.re = effectProb (E t) (postselectFromMaxMixed E t) := by
        dsimp [postselectFromMaxMixed, effectProb]; rw [seqPostselect, trace_mul_cycle, hS_sq]
      have hle_t := hinf t (Nat.lt_succ_self t); rw [hstep]
      calc effectProb (E t) (postselectFromMaxMixed E t)
          ≤ (2 / 3 : ℝ) * (postselectFromMaxMixed E t).trace.re := hle_t
        _ ≤ (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ t := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (2 / 3 : ℝ) ^ (t + 1) := by ring
/-- **Loewner Postselection Trace Sandwich (`loewner_postselection_trace_sandwich`):** If `E 0, …, E (T - 1)` each
accept an honest density matrix `ρ` with probability `≥ 1 - ε` (with `T √ε ≤ 1`) and are informative relative to
`postselectFromMaxMixed E t` (`effectProb (E t) ρ̃_t ≤ (2 / 3) Re Tr(ρ̃_t)`), then: `2^{-m'} (1 - T √ε)^2 ≤ Re Tr(ρ̃_T)
≤ (2 / 3)^T`. -/
theorem loewner_postselection_trace_sandwich {m' : ℕ} {E : ℕ → Matrix (Fin (2 ^ m')) (Fin (2 ^ m')) ℂ}
    (hE : ∀ t, IsPOVMEffect (E t)) {ρ : Matrix (Fin (2 ^ m')) (Fin (2 ^ m')) ℂ} (hρ : IsDensityMatrix ρ)
    {ε : ℝ} (hε : 0 ≤ ε) (T : ℕ) (hT : (T : ℝ) * Real.sqrt ε ≤ 1) (hacc : ∀ t < T, 1 - ε ≤ effectProb (E t) ρ)
    (hinf : ∀ t < T, effectProb (E t) (postselectFromMaxMixed E t) ≤
    (2 / 3 : ℝ) * (postselectFromMaxMixed E t).trace.re) : ((2 : ℝ)⁻¹ ^ m') * (1 - (T : ℝ) * Real.sqrt ε) ^ 2 ≤
    (postselectFromMaxMixed E T).trace.re ∧ (postselectFromMaxMixed E T).trace.re ≤ (2 / 3 : ℝ) ^ T := by
  refine ⟨?_, postselectFromMaxMixed_trace_le hE T hinf⟩
  have hlo := loewner_trace_re_mono (inv_two_pow_smul_seqPostselect_le (E := E) hρ T)
  have hseq := seq_gentle_trace_lower hE hρ hε T hT hacc
  have htr_smul : (((1 : ℂ) / ((2 ^ m' : ℕ) : ℂ)) • seqPostselect E ρ T).trace.re =
      ((2 : ℝ)⁻¹ ^ m') * (seqPostselect E ρ T).trace.re := by
    have hcoeff : ((1 : ℂ) / ((2 ^ m' : ℕ) : ℂ)) = (((2 : ℝ)⁻¹ ^ m' : ℝ) : ℂ) := by push_cast; rw [inv_pow, one_div]
    rw [trace_smul, smul_eq_mul, hcoeff, Complex.re_ofReal_mul]
  rw [htr_smul] at hlo; have hpow_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m' := by positivity
  exact (mul_le_mul_of_nonneg_left hseq hpow_nn).trans hlo
/-- Canonical Aaronson '05 informative-step termination ceiling `⌈(m' + 1) / log₂(3/2)⌉`. -/
noncomputable def postselectionStepCeiling (m' : ℕ) : ℕ := Nat.ceil (((m' : ℝ) + 1) / Real.logb 2 (3 / 2 : ℝ))
/-- Lower bound `4 / 7 < log₂(3 / 2)` from `2^4 < (3 / 2)^7`. -/
theorem four_sevenths_lt_logb_two_three_halves : (4 / 7 : ℝ) < Real.logb 2 (3 / 2 : ℝ) := by
  rw [Real.lt_logb_iff_rpow_lt one_lt_two (by norm_num)]
  have hpow : (2 : ℝ) ^ (4 : ℕ) < (3 / 2 : ℝ) ^ (7 : ℕ) := by norm_num
  have hrpow : ((2 : ℝ) ^ ((4 : ℝ) / 7)) ^ (7 : ℕ) < (3 / 2 : ℝ) ^ (7 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((4 : ℝ) / 7)) 7, ← Real.rpow_mul (by norm_num)]; norm_num at hpow ⊢
  exact lt_of_pow_lt_pow_left₀ 7 (by positivity) hrpow
/-- **Sequential Postselection Termination Bound (`postselection_terminates_within_bound`):** Under `1 ≤ m'` and
amplified gentle error `ε ≤ 1 / (256 * m'^2)` (note `≤ 1 / (16 * m'^2)`), any sequence of informative POVM tests
relative to `postselectFromMaxMixed` cannot run for `T = ⌈(m' + 1) / log₂(3/2)⌉` steps while still accepting an honest
density matrix `ρ` with probability `≥ 1 - ε` at every step; hence the simulation terminates strictly within `T` steps.
-/
theorem postselection_terminates_within_bound {m' : ℕ} (hm' : 1 ≤ m')
    {E : ℕ → Matrix (Fin (2 ^ m')) (Fin (2 ^ m')) ℂ} (hE : ∀ t, IsPOVMEffect (E t))
    {ρ : Matrix (Fin (2 ^ m')) (Fin (2 ^ m')) ℂ} (hρ : IsDensityMatrix ρ)
    {ε : ℝ} (hε : 0 ≤ ε) (hamp : ε ≤ 1 / (256 * (m' : ℝ) ^ 2))
    (hacc : ∀ t < postselectionStepCeiling m', 1 - ε ≤ effectProb (E t) ρ) : ∃ t < postselectionStepCeiling m',
    (2 / 3 : ℝ) * (postselectFromMaxMixed E t).trace.re < effectProb (E t) (postselectFromMaxMixed E t) := by
  by_contra hno; push Not at hno; let T := postselectionStepCeiling m'
  have hlog_pos : 0 < Real.logb 2 (3 / 2 : ℝ) := Real.logb_pos one_lt_two (by norm_num)
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'
  have hm'_ge1 : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'
  have hT_upper : (T : ℝ) ≤ (18 / 4 : ℝ) * (m' : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ ((m' : ℝ) + 1) / Real.logb 2 (3 / 2 : ℝ))
    have hdiv : ((m' : ℝ) + 1) / Real.logb 2 (3 / 2 : ℝ) < ((m' : ℝ) + 1) / (4 / 7 : ℝ) :=
      div_lt_div_of_pos_left (by positivity) (by norm_num) four_sevenths_lt_logb_two_three_halves
    have h7 : ((m' : ℝ) + 1) / (4 / 7 : ℝ) = (7 / 4 : ℝ) * (m' : ℝ) + 7 / 4 := by ring
    dsimp only [T, postselectionStepCeiling] at *; linarith
  have hsqrt_le : Real.sqrt ε ≤ 1 / (16 * (m' : ℝ)) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by rwa [show (1 / (16 * (m' : ℝ))) ^ 2 = 1 / (256 * (m' : ℝ) ^ 2) by ring]⟩
  have hTsqrt : (T : ℝ) * Real.sqrt ε ≤ 9 / 32 := by
    have hm := mul_le_mul hT_upper hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    have hs : ((18 / 4 : ℝ) * (m' : ℝ)) * (1 / (16 * (m' : ℝ))) = 9 / 32 := by field_simp [hm'_pos.ne']; norm_num
    linarith
  have hsand := loewner_postselection_trace_sandwich hE hρ hε T (by linarith) hacc hno
  have hsq_half : (1 / 2 : ℝ) < (1 - (T : ℝ) * Real.sqrt ε) ^ 2 :=
    lt_of_lt_of_le (by norm_num) (sq_le_sq' (by linarith) (by linarith : (23 / 32 : ℝ) ≤ 1 - (T : ℝ) * Real.sqrt ε))
  have hlhs_gt : (2 : ℝ)⁻¹ ^ (m' + 1) < ((2 : ℝ)⁻¹ ^ m') * (1 - (T : ℝ) * Real.sqrt ε) ^ 2 := by
    rw [pow_succ, ← one_div]; exact mul_lt_mul_of_pos_left hsq_half (by positivity)
  have hrhs_le : (2 / 3 : ℝ) ^ T ≤ (2 : ℝ)⁻¹ ^ (m' + 1) := by
    rw [← Real.rpow_natCast (2 / 3 : ℝ) T, ← Real.rpow_natCast (2 : ℝ)⁻¹ (m' + 1), Nat.cast_add, Nat.cast_one]
    have hbase : (2 / 3 : ℝ) ^ (((m' : ℝ) + 1) / Real.logb 2 (3 / 2 : ℝ)) = (2 : ℝ)⁻¹ ^ ((m' : ℝ) + 1) := by
      rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
        show ((m' : ℝ) + 1) / Real.logb 2 (3 / 2 : ℝ) = Real.logb (3 / 2 : ℝ) 2 * ((m' : ℝ) + 1) by
          rw [div_eq_mul_inv, Real.inv_logb 2 (3 / 2 : ℝ), mul_comm],
        Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) zero_lt_two,
        ← Real.inv_rpow (by norm_num)]
    rw [← hbase]; exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (Nat.le_ceil _)
  linarith [hsand.1, hsand.2]

/-! ## Section 4: Weak Parallel Amplification & Unamplified Collapse Negative Control -/
/-- Exact Chernoff–Hoeffding error tail `(2 / 3) * (8 / 9)^k` for `(2 * k + 1)`-copy majority amplification of a
bounded-error (`1/3`) acceptance test. -/
noncomputable def parallelCopyErrorProb (k : ℕ) : ℝ := (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ k
/-- Number of parallel error-reduction repetitions `s = 4 * ⌈log₂(m + 2)⌉ + 28` sufficient to suppress error below `1 /
(256 * m'²)` on `m' = m * (12 * s + 1)` qubits. -/
def amplifiedRepParam (m : ℕ) : ℕ := 4 * Nat.clog 2 (m + 2) + 28
/-- Total amplified advice register size `m' = m * (12 * s + 1) = O(m log m)`. -/
def amplifiedQubits (m : ℕ) : ℕ := m * (12 * amplifiedRepParam m + 1)
/-- Explicit `O(m log m)` upper bound on `amplifiedQubits m`. -/
theorem amplifiedQubits_polylog (m : ℕ) : amplifiedQubits m ≤ m * (48 * Nat.clog 2 (m + 2) + 337) := by
  unfold amplifiedQubits amplifiedRepParam; exact Nat.mul_le_mul_left m (by omega)
/-- For every `m ≥ 1`, `amplifiedQubits m ≥ 1`. -/
theorem one_le_amplifiedQubits {m : ℕ} (hm : 1 ≤ m) : 1 ≤ amplifiedQubits m := by
  unfold amplifiedQubits amplifiedRepParam; exact Nat.mul_pos hm (by omega)
/-- Helper: `48 * c + 337 ≤ 337 * 2^c` for all `c : ℕ`. -/
private lemma linear_le_337_pow_two : ∀ c : ℕ, 48 * c + 337 ≤ 337 * 2 ^ c
  | 0 => by norm_num
  | c + 1 => by
      have ih := linear_le_337_pow_two c
      have hpow : 48 ≤ 337 * 2 ^ c := by have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow; omega
      rw [pow_succ, mul_two]; omega
/-- **Weak Parallel Amplification Bound (`amplifiedError_le_inv_256_sq`):** with `s = amplifiedRepParam m` (`O(log m)`),
`(1 / 2)^s ≤ 1 / (256 * m'²)` where `m' = amplifiedQubits m = O(m log m)`. -/
theorem amplifiedError_le_inv_256_sq {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 : ℝ) ^ amplifiedRepParam m ≤ 1 / (256 * (amplifiedQubits m : ℝ) ^ 2) := by
  set c := Nat.clog 2 (m + 2)
  have hm_le : m ≤ 2 ^ c := by have hle : m + 2 ≤ 2 ^ c := Nat.le_pow_clog (by decide : 1 < 2) (m + 2); omega
  have hK_le : 12 * amplifiedRepParam m + 1 ≤ 337 * 2 ^ c :=
    (show 12 * amplifiedRepParam m + 1 = 48 * c + 337 by unfold amplifiedRepParam; ring) ▸ linear_le_337_pow_two c
  have hq_le : amplifiedQubits m ≤ 337 * (2 ^ c) ^ 2 := (Nat.mul_le_mul hm_le hK_le).trans_eq (by ring)
  have hmul_nat : 256 * amplifiedQubits m ^ 2 ≤ 2 ^ amplifiedRepParam m := by
    calc 256 * amplifiedQubits m ^ 2 ≤ 256 * (337 * (2 ^ c) ^ 2) ^ 2 :=
          Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left hq_le 2)
      _ = (256 * 337 ^ 2) * (2 ^ c) ^ 4 := by ring
      _ ≤ 2 ^ 28 * (2 ^ c) ^ 4 := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ amplifiedRepParam m := by rw [mul_comm, amplifiedRepParam, ← pow_mul, mul_comm c 4, ← pow_add]
  have hm'_pos : (0 : ℝ) < (amplifiedQubits m : ℝ) := by exact_mod_cast one_le_amplifiedQubits hm
  rw [_root_.one_div_pow, one_div, one_div]
  exact inv_anti₀ (mul_pos (by norm_num) (pow_pos hm'_pos 2)) (by exact_mod_cast hmul_nat)
/-- Weak parallel amplification yields the `ε ≤ 1 / (16 * m'²)` guard for `m' = O(m log m)`. -/
theorem amplifiedError_le_inv_16_sq {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 : ℝ) ^ amplifiedRepParam m ≤ 1 / (16 * (amplifiedQubits m : ℝ) ^ 2) :=
  (amplifiedError_le_inv_256_sq hm).trans <|
    have : (0 : ℝ) < (amplifiedQubits m : ℝ) := by exact_mod_cast one_le_amplifiedQubits hm
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
/-- **Bridge to `FS04ProbabilisticAdviceMachineCore`:** `majorityAmplify M (6 * s)` with `s = amplifiedRepParam m`
yields `(1 / 2)^s ≤ 1 / (256 * m'²) ≤ 1 / (16 * m'²)`. -/
theorem fs04_parallel_amplification_bridge (M : ProbAdviceMachine) (L : BitWord → Bool)
    (α : ℕ → BitWord) {m : ℕ} (hm : 1 ≤ m) (h : DecidesBPP M L α) :
    let s := amplifiedRepParam m
    DecidesWithError (majorityAmplify M (6 * s)) L α ((1 / 2 : ℚ) ^ s) ∧
    (∀ x, L x = true → (1 : ℝ) - parallelCopyErrorProb (6 * s) ≤
      ((accProb (majorityAmplify M (6 * s)) x (α x.length) : ℚ) : ℝ)) ∧
    (((1 / 2 : ℚ) ^ s : ℚ) : ℝ) ≤ 1 / (256 * (amplifiedQubits m : ℝ) ^ 2) ∧
    (((1 / 2 : ℚ) ^ s : ℚ) : ℝ) ≤ 1 / (16 * (amplifiedQubits m : ℝ) ^ 2) := by
  intro s; refine ⟨majorityAmplify_exp_error M L α s h, fun x hx => ?_, ?_, ?_⟩
  · have hlow := Rat.cast_le (K := ℝ).mpr
      (majorityAmplify_true_bound M (6 * s) x (α x.length) (by linarith [(h x).1 hx])).le
    push_cast at hlow; simpa [parallelCopyErrorProb] using hlow
  · simpa [show (((1 / 2 : ℚ) ^ s : ℚ) : ℝ) = (1 / 2 : ℝ) ^ s by push_cast; rfl] using amplifiedError_le_inv_256_sq hm
  · simpa [show (((1 / 2 : ℚ) ^ s : ℚ) : ℝ) = (1 / 2 : ℝ) ^ s by push_cast; rfl] using amplifiedError_le_inv_16_sq hm
/-- **Concrete Amplified Witness (`m' = 4`, `ε = 1 / 10000`, `T = 3, 9`):** Under `ε = 10⁻⁴` on `m' = 4`, the lower
bound `2^{-4}(1 - T √ε)^2` beats the uninformative/informative upper bound `(2/3)^T` cleanly: at `T = 9`, `2^{-4}(1 -
9/100)^2 = 8281 / 160000 > (2/3)^9 = 512 / 19683`. -/
theorem concrete_amplified_postselection_witness : let m' : ℕ := 4; let ε : ℝ := 1 / 10000
    ((2 : ℝ)⁻¹ ^ m') * (1 - (3 : ℝ) * Real.sqrt ε) ^ 2 = 9409 / 160000 ∧
    ((2 : ℝ)⁻¹ ^ m') * (1 - (9 : ℝ) * Real.sqrt ε) ^ 2 = 8281 / 160000 ∧
    (2 / 3 : ℝ) ^ (9 : ℕ) < ((2 : ℝ)⁻¹ ^ m') * (1 - (9 : ℝ) * Real.sqrt ε) ^ 2 := by
  have hsqrt : Real.sqrt (1 / 10000 : ℝ) = 1 / 100 := by
    rw [show (1 / 10000 : ℝ) = (1 / 100 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_⟩ <;> rw [hsqrt] <;> norm_num
/-- **Mandatory Wave 26 Negative-Control Witness (`ε = 1 / 3`, `T = 10`):** Without weak parallel amplification (`ε = 1
/ 3`), sequential postselection over `T = 10` informative steps fails: the trace upper bound decays to `(2/3)^{10} =
1024 / 59049` (less than `1 / 50`), and the additive gentle-measurement slack `T √ε = 10 / √3 > 1` drives `1 - T √ε <
0`, collapsing the honest-state norm survival certificate. -/
theorem unamplified_ten_step_collapse_negative_control : ((2 / 3 : ℚ) ^ 10 = 1024 / 59049) ∧
    ((2 / 3 : ℝ) ^ (10 : ℕ) < 1 / 50) ∧ 1 - (10 : ℝ) * Real.sqrt (1 / 3) < 0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hgt : (1 : ℝ) < (10 : ℝ) * Real.sqrt (1 / 3) := by
    have hsq : (1 : ℝ) ^ 2 < ((10 : ℝ) * Real.sqrt (1 / 3)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  linarith

/-! ## Section 5: Universal Quantum Gate Circuits, Feynman Path Sums, & Parallel POVM Effects -/
/-- Universal real quantum gate set `{X, Z, CNOT, CCX, H}` on `q` qubits. -/
inductive QuantumGate (q : ℕ) where
  -- Pauli bit-flip gate `X` on qubit `t`.
  | gateX (t : Fin q)
  -- Pauli phase-flip gate `Z` on qubit `t`.
  | gateZ (t : Fin q)
  -- Controlled-NOT gate `CNOT` with control `c` and target `t` (`c ≠ t`).
  | gateCNOT (c t : Fin q) (hne : c ≠ t)
  -- Toffoli gate `CCX` with controls `c₁, c₂` and target `t` (`c₁ ≠ t`, `c₂ ≠ t`).
  | gateCCX (c₁ c₂ t : Fin q) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
  -- Hadamard gate `H` on qubit `t`.
  | gateH (t : Fin q)
/-- Bitwise complement of bit `t` in a `q`-bit basis index `x : Fin (2 ^ q)`. -/
def flipBit (q : ℕ) (t : Fin q) (x : Fin (2 ^ q)) : Fin (2 ^ q) := ⟨x.val ^^^ 2 ^ t.val,
    Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right one_lt_two t.isLt)⟩
/-- Setting bit `t` of `x : Fin (2 ^ q)` to `b : Bool`. -/
def setBit (q : ℕ) (t : Fin q) (b : Bool) (x : Fin (2 ^ q)) : Fin (2 ^ q) :=
  if x.val.testBit t.val = b then x else flipBit q t x
/-- `flipBit q t` is an involution on `Fin (2 ^ q)`. -/
@[simp] theorem flipBit_flipBit (q : ℕ) (t : Fin q) (x : Fin (2 ^ q)) : flipBit q t (flipBit q t x) = x := by
  ext
  simp [flipBit, Nat.xor_assoc]
/-- Bit test on `flipBit q t x`. -/
@[simp] theorem testBit_flipBit_self (q : ℕ) (t : Fin q) (x : Fin (2 ^ q)) :
    (flipBit q t x).val.testBit t.val = !x.val.testBit t.val := by
  simp [flipBit, Nat.testBit_xor, Nat.testBit_two_pow_self]
/-- Bit test on `flipBit q t x` at any index `j ≠ t.val`. -/
@[simp] theorem testBit_flipBit_of_ne (q : ℕ) (t : Fin q) (x : Fin (2 ^ q)) {j : ℕ} (hj : j ≠ t.val) :
    (flipBit q t x).val.testBit j = x.val.testBit j := by simp [flipBit, Nat.testBit_xor, Nat.testBit_two_pow, hj.symm]
/-- Bit test on `setBit q t b x` at position `t`. -/
@[simp] theorem testBit_setBit_self (q : ℕ) (t : Fin q) (b : Bool) (x : Fin (2 ^ q)) :
    (setBit q t b x).val.testBit t.val = b := by
  unfold setBit; split_ifs with h
  · exact h
  · rw [testBit_flipBit_self]; cases hxb : x.val.testBit t.val <;> cases b <;> simp_all
/-- Bit test on `setBit q t b x` at any other position `j ≠ t.val`. -/
@[simp] theorem testBit_setBit_of_ne (q : ℕ) (t : Fin q) (b : Bool) (x : Fin (2 ^ q)) {j : ℕ} (hj : j ≠ t.val) :
    (setBit q t b x).val.testBit j = x.val.testBit j := by
  unfold setBit; split_ifs with h
  · rfl
  · exact testBit_flipBit_of_ne q t x hj
/-- Equivalence between `setBit q t b x = y` and `(y.val.testBit t.val = b ∧ setBit q t (x.val.testBit t.val) y = x)`.
-/
theorem setBit_eq_iff (q : ℕ) (t : Fin q) (b : Bool) (x y : Fin (2 ^ q)) : setBit q t b x = y ↔
    y.val.testBit t.val = b ∧ setBit q t (x.val.testBit t.val) y = x := by
  constructor
  · intro h; subst h; refine ⟨testBit_setBit_self q t b x, Fin.ext (Nat.eq_of_testBit_eq fun j => ?_)⟩
    by_cases hj : j = t.val
    · subst hj; simp
    · simp [hj]
  · rintro ⟨hyb, hyx⟩; rw [← hyx]; refine Fin.ext (Nat.eq_of_testBit_eq fun j => ?_); by_cases hj : j = t.val
    · subst hj; simp [hyb]
    · simp [hj]
/-- Involutive target permutation induced by `gateCNOT`. -/
def cnotPerm {q : ℕ} (c t : Fin q) (x : Fin (2 ^ q)) : Fin (2 ^ q) := if x.val.testBit c.val then flipBit q t x else x
/-- `cnotPerm` is an involution whenever `c ≠ t`. -/
@[simp] theorem cnotPerm_invol {q : ℕ} {c t : Fin q} (hne : c ≠ t) (x : Fin (2 ^ q)) :
    cnotPerm c t (cnotPerm c t x) = x := by
  unfold cnotPerm; have hne_val : (c.val : ℕ) ≠ t.val := Fin.val_ne_iff.mpr hne
  by_cases h : x.val.testBit c.val = true
  · simp only [h, ↓reduceIte, testBit_flipBit_of_ne q t x hne_val, flipBit_flipBit]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
/-- Involutive Toffoli permutation `ccxPerm`. -/
def ccxPerm {q : ℕ} (c₁ c₂ t : Fin q) (x : Fin (2 ^ q)) : Fin (2 ^ q) :=
  if x.val.testBit c₁.val && x.val.testBit c₂.val then flipBit q t x else x
/-- `ccxPerm` is an involution whenever `c₁ ≠ t` and `c₂ ≠ t`. -/
@[simp] theorem ccxPerm_invol {q : ℕ} {c₁ c₂ t : Fin q} (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (x : Fin (2 ^ q)) : ccxPerm c₁ c₂ t (ccxPerm c₁ c₂ t x) = x := by
  unfold ccxPerm; have h1v : (c₁.val : ℕ) ≠ t.val := Fin.val_ne_iff.mpr h₁
  have h2v : (c₂.val : ℕ) ≠ t.val := Fin.val_ne_iff.mpr h₂
  by_cases h : (x.val.testBit c₁.val && x.val.testBit c₂.val) = true
  · simp only [h, ↓reduceIte, testBit_flipBit_of_ne q t x h1v, testBit_flipBit_of_ne q t x h2v, flipBit_flipBit]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
/-- Unitary `2^q × 2^q` matrix semantics of an elementary quantum gate `QuantumGate q`. -/
noncomputable def gateMatrix {q : ℕ} : QuantumGate q → Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ
  | .gateX t => fun y x => if flipBit q t x = y then 1 else 0
  | .gateZ t => fun y x => if x = y then (if x.val.testBit t.val then (-1 : ℂ) else (1 : ℂ)) else 0
  | .gateCNOT c t _ => fun y x => if cnotPerm c t x = y then 1 else 0
  | .gateCCX c₁ c₂ t _ _ => fun y x => if ccxPerm c₁ c₂ t x = y then 1 else 0
  | .gateH t => fun y x => ((1 / Real.sqrt 2 : ℝ) : ℂ) * if setBit q t (y.val.testBit t.val) x = y then
          (if x.val.testBit t.val && y.val.testBit t.val then (-1 : ℂ) else (1 : ℂ)) else 0
/-- Helper: any involutive permutation matrix `M y x = (if f x = y then 1 else 0)` is unitary. -/
private lemma involPerm_mem_unitary {n : Type*} [Fintype n] [DecidableEq n] (f : n → n) (hf : ∀ x, f (f x) = x) :
    (Matrix.of fun y x : n => if f x = y then (1 : ℂ) else 0) ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : n, (Matrix.of (fun y x : n => if f x = y then (1 : ℂ) else 0))ᴴ i k *
      (Matrix.of (fun y x : n => if f x = y then (1 : ℂ) else 0)) k j = if k = f i ∧ k = f j then (1 : ℂ) else 0 := by
    intro k; simp only [Matrix.conjTranspose_apply, Matrix.of_apply]; by_cases h1 : f i = k <;> by_cases h2 : f j = k
    · simp [h1, h2]
    · simp [h1, h2, Ne.symm h2]
    · simp [h1, h2, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1]
  change ∑ k : n, (Matrix.of (fun y x : n => if f x = y then (1 : ℂ) else 0))ᴴ i k *
      (Matrix.of (fun y x : n => if f x = y then (1 : ℂ) else 0)) k j = if i = j then 1 else 0
  rw [Finset.sum_congr rfl fun k _ => hterm k]; by_cases hij : i = j
  · subst hij; simp only [and_self, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
  · have hfne : f i ≠ f j := fun h => hij (by simpa [hf] using congrArg f h)
    have hzero : ∀ k : n, ¬ (k = f i ∧ k = f j) := fun k ⟨h1, h2⟩ => hfne (h1.symm.trans h2); simp [hij, hzero]
/-- Every elementary quantum gate `gateMatrix g` belongs to `unitaryGroup (Fin (2 ^ q)) ℂ`. -/
theorem gateMatrix_mem_unitary {q : ℕ} (g : QuantumGate q) : gateMatrix g ∈ Matrix.unitaryGroup (Fin (2 ^ q)) ℂ := by
  cases g with
  | gateX t => exact involPerm_mem_unitary (flipBit q t) (flipBit_flipBit q t)
  | gateCNOT c t hne => exact involPerm_mem_unitary (cnotPerm c t) (cnotPerm_invol hne)
  | gateCCX c₁ c₂ t h₁ h₂ => exact involPerm_mem_unitary (ccxPerm c₁ c₂ t) (ccxPerm_invol h₁ h₂)
  | gateZ t =>
      rw [Matrix.mem_unitaryGroup_iff']; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
      change ∑ k : Fin (2 ^ q), (gateMatrix (.gateZ t))ᴴ i k * gateMatrix (.gateZ t) k j = _
      rw [Finset.sum_congr rfl fun k _ => show (gateMatrix (.gateZ t))ᴴ i k * gateMatrix (.gateZ t) k j =
          if k = i ∧ k = j then (1 : ℂ) else 0 by
        rw [Matrix.conjTranspose_apply]; dsimp only [gateMatrix]; by_cases hki : k = i <;> by_cases hkj : k = j
        · subst hki hkj; simp only [↓reduceIte, and_self]; cases k.val.testBit t.val <;> simp [Complex.conj_ofReal]
        · subst hki; simp [hkj, Ne.symm hkj]
        · subst hkj; simp [hki, Ne.symm hki]
        · simp [hki, hkj, Ne.symm hki, Ne.symm hkj]]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, show ∀ k, ¬ (k = i ∧ k = j) from fun k ⟨h1, h2⟩ => hij (h1.symm.trans h2)]
  | gateH t =>
      rw [Matrix.mem_unitaryGroup_iff']; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
      have hsc : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
        rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hsc' : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by simpa [one_div] using hsc
      let b0 := setBit q t false i; let b1 := setBit q t true i
      have hne : b0 ≠ b1 := fun h => by
        have := congrArg (fun z : Fin (2 ^ q) => z.val.testBit t.val) h; simp [b0, b1] at this
      have hct : ∀ a b, (gateMatrix (.gateH t))ᴴ a b = gateMatrix (.gateH t) b a := fun a b => by
        rw [Matrix.conjTranspose_apply]; dsimp only [gateMatrix]; by_cases ha : setBit q t (a.val.testBit t.val) b = a
        · simp only [ha, ((setBit_eq_iff q t _ b a).mp ha).2, ↓reduceIte]
          cases a.val.testBit t.val <;> cases b.val.testBit t.val <;> simp [Complex.conj_ofReal]
        · simp [ha, show setBit q t (b.val.testBit t.val) a ≠ b from fun h => ha ((setBit_eq_iff q t _ a b).mp h).2]
      have hzero : ∀ k ∈ Finset.univ, k ∉ ({b0, b1} : Finset (Fin (2 ^ q))) →
          (gateMatrix (.gateH t))ᴴ i k * gateMatrix (.gateH t) k j = 0 := fun k _ hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hk_ne : setBit q t (k.val.testBit t.val) i ≠ k := fun heq => by
          cases hkb : k.val.testBit t.val <;>
            [exact hk.1 (by simpa [b0, hkb] using heq.symm); exact hk.2 (by simpa [b1, hkb] using heq.symm)]
        rw [hct]; simp [gateMatrix, hk_ne]
      change ∑ k : Fin (2 ^ q), (gateMatrix (.gateH t))ᴴ i k * gateMatrix (.gateH t) k j = _
      rw [← Finset.sum_subset (Finset.subset_univ {b0, b1}) hzero, Finset.sum_pair hne, hct i b0, hct i b1]
      have hset_i : ∀ b : Bool, setBit q t ((setBit q t b i).val.testBit t.val) i = setBit q t b i := fun _ => by simp
      by_cases hcompat : setBit q t (j.val.testBit t.val) i = j
      · have hset_j : ∀ b : Bool, setBit q t ((setBit q t b i).val.testBit t.val) j = setBit q t b i := fun b =>
          Fin.ext (Nat.eq_of_testBit_eq fun m => by
            by_cases hm : m = t.val
            · subst hm; simp
            · have hc := congrArg (fun z : Fin (2 ^ q) => z.val.testBit m) hcompat
              simp only [testBit_setBit_of_ne _ _ _ _ hm] at hc; simp [hm, hc])
        dsimp only [gateMatrix, b0, b1]; rw [hset_i false, hset_i true, hset_j false, hset_j true]
        simp only [↓reduceIte, testBit_setBit_self, Bool.and_false, Bool.and_true, Bool.false_eq_true]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, mul_one]; cases i.val.testBit t.val <;> simp [hsc, hsc'] <;> norm_num
        · have hdiff : i.val.testBit t.val ≠ j.val.testBit t.val := fun hbt => hij <| by
            rw [← hcompat, ← hbt]
            exact Fin.ext (Nat.eq_of_testBit_eq fun m => by by_cases hm : m = t.val <;> simp [hm])
          simp only [hij, ↓reduceIte]
          cases hi : i.val.testBit t.val <;> cases hj : j.val.testBit t.val <;>
            first | exact absurd (hi.trans hj.symm) hdiff | simp [hsc, hsc']
      · have hij : i ≠ j := fun h => hcompat <| by
          subst h; exact Fin.ext (Nat.eq_of_testBit_eq fun m => by by_cases hm : m = t.val <;> simp [hm])
        have hnone : ∀ b : Bool, setBit q t ((setBit q t b i).val.testBit t.val) j ≠ setBit q t b i := fun b heq =>
          hcompat <| Fin.ext (Nat.eq_of_testBit_eq fun m => by
            by_cases hm : m = t.val
            · subst hm; simp
            · have := congrArg (fun z : Fin (2 ^ q) => z.val.testBit m) heq
              simp only [testBit_setBit_of_ne _ _ _ _ hm] at this; simp [hm, this])
        dsimp only [gateMatrix, b0, b1]
        rw [ite_eq_right_iff.mpr fun hc => False.elim (hnone false hc),
          ite_eq_right_iff.mpr fun hc => False.elim (hnone true hc)]; simp [hij]
/-- Sequential unitary matrix of a finite list of quantum gates (applied left-to-right). -/
noncomputable def circuitMatrix {q : ℕ} : List (QuantumGate q) → Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ
  | [] => 1 | g :: rest => circuitMatrix rest * gateMatrix g
/-- Every circuit matrix `circuitMatrix C` belongs to `unitaryGroup (Fin (2 ^ q)) ℂ`. -/
theorem circuitMatrix_mem_unitary {q : ℕ} : ∀ C : List (QuantumGate q),
    circuitMatrix C ∈ Matrix.unitaryGroup (Fin (2 ^ q)) ℂ
  | [] => one_mem _ | g :: rest => Submonoid.mul_mem _ (circuitMatrix_mem_unitary rest) (gateMatrix_mem_unitary g)
/-- Number of Hadamard gates appearing in circuit `C`. -/
def hadamardCount {q : ℕ} : List (QuantumGate q) → ℕ
  | [] => 0 | .gateH _ :: rest => hadamardCount rest + 1 | _ :: rest => hadamardCount rest
/-- Feynman path evaluator: advances `(sgn, state)` through circuit `C` consuming one coin bit per Hadamard gate in `C`.
-/
def evalCircuitPath {q : ℕ} : List (QuantumGate q) → ℤ → Fin (2 ^ q) → List Bool → ℤ × Fin (2 ^ q)
  | [], sgn, st, _ => (sgn, st)
  | .gateX t :: rest, sgn, st, coins => evalCircuitPath rest sgn (flipBit q t st) coins
  | .gateZ t :: rest, sgn, st, coins => evalCircuitPath rest (if st.val.testBit t.val then -sgn else sgn) st coins
  | .gateCNOT c t _ :: rest, sgn, st, coins => evalCircuitPath rest sgn (cnotPerm c t st) coins
  | .gateCCX c₁ c₂ t _ _ :: rest, sgn, st, coins => evalCircuitPath rest sgn (ccxPerm c₁ c₂ t st) coins
  | .gateH t :: rest, sgn, st, b :: coins =>
      evalCircuitPath rest (if st.val.testBit t.val && b then -sgn else sgn) (setBit q t b st) coins
  | .gateH _ :: rest, sgn, st, [] => evalCircuitPath rest sgn st []
/-- Sign consistency of `evalCircuitPath`: pulling initial sign `s` out. -/
theorem evalCircuitPath_sgn {q : ℕ} : ∀ (C : List (QuantumGate q)) (s : ℤ) (st : Fin (2 ^ q)) (coins : List Bool),
    evalCircuitPath C s st coins = (s * (evalCircuitPath C 1 st coins).1, (evalCircuitPath C 1 st coins).2)
  | [], _, _, _ => by simp [evalCircuitPath]
  | .gateX t :: rest, s, st, coins => evalCircuitPath_sgn rest s (flipBit q t st) coins
  | .gateZ t :: rest, s, st, coins => by
      simp only [evalCircuitPath]; split_ifs
      · rw [evalCircuitPath_sgn rest (-s) st coins, evalCircuitPath_sgn rest (-1) st coins]; ext <;> simp
      · exact evalCircuitPath_sgn rest s st coins
  | .gateCNOT c t _ :: rest, s, st, coins => evalCircuitPath_sgn rest s (cnotPerm c t st) coins
  | .gateCCX c₁ c₂ t _ _ :: rest, s, st, coins => evalCircuitPath_sgn rest s (ccxPerm c₁ c₂ t st) coins
  | .gateH t :: rest, s, st, b :: coins => by
      simp only [evalCircuitPath]; split_ifs
      · rw [evalCircuitPath_sgn rest (-s) _ coins, evalCircuitPath_sgn rest (-1) _ coins]; ext <;> simp
      · exact evalCircuitPath_sgn rest s _ coins
  | .gateH _ :: rest, s, st, [] => evalCircuitPath_sgn rest s st []
/-- **Exact Dyadic Feynman Path-Integral Theorem (`circuitMatrix_entry_eq_feynman`):** For every circuit `C : List
(QuantumGate q)` with `h = hadamardCount C` Hadamard gates, every entry `(circuitMatrix C) y x` equals `(1 / √2)^h`
times the integer sum over all `2^h` Feynman paths ending at `y`. -/
theorem circuitMatrix_entry_eq_feynman {q : ℕ} : ∀ (C : List (QuantumGate q)) (y x : Fin (2 ^ q)),
    circuitMatrix C y x = ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ hadamardCount C * ∑ r : Fin (2 ^ hadamardCount C),
      let p := evalCircuitPath C 1 x (bitsOfFin (hadamardCount C) r); if p.2 = y then (p.1 : ℂ) else 0
  | [], y, x => by
      simp only [circuitMatrix, Matrix.one_apply]
      rw [Finset.sum_eq_single (0 : Fin (2 ^ hadamardCount ([] : List (QuantumGate q))))
        (fun r _ hr => absurd (Fin.ext (Nat.lt_one_iff.mp (by simpa [hadamardCount] using r.isLt))) hr)
        (fun h => absurd (Finset.mem_univ _) h)]; simp [evalCircuitPath, hadamardCount, eq_comm]
  | .gateX t :: rest, y, x => by
      rw [circuitMatrix, Matrix.mul_apply, Finset.sum_eq_single (flipBit q t x)
        (fun _ _ hk => by simp [gateMatrix, hk.symm]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [gateMatrix, ↓reduceIte, mul_one]; exact circuitMatrix_entry_eq_feynman rest y (flipBit q t x)
  | .gateCNOT c t _ :: rest, y, x => by
      rw [circuitMatrix, Matrix.mul_apply, Finset.sum_eq_single (cnotPerm c t x)
        (fun _ _ hk => by simp [gateMatrix, hk.symm]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [gateMatrix, ↓reduceIte, mul_one]; exact circuitMatrix_entry_eq_feynman rest y (cnotPerm c t x)
  | .gateCCX c₁ c₂ t _ _ :: rest, y, x => by
      rw [circuitMatrix, Matrix.mul_apply, Finset.sum_eq_single (ccxPerm c₁ c₂ t x)
        (fun _ _ hk => by simp [gateMatrix, hk.symm]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [gateMatrix, ↓reduceIte, mul_one]; exact circuitMatrix_entry_eq_feynman rest y (ccxPerm c₁ c₂ t x)
  | .gateZ t :: rest, y, x => by
      rw [circuitMatrix, Matrix.mul_apply, Finset.sum_eq_single x (fun _ _ hk => by simp [gateMatrix, hk.symm])
        (fun h => absurd (Finset.mem_univ _) h), circuitMatrix_entry_eq_feynman rest y x]
      simp only [gateMatrix, ↓reduceIte]
      change (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ hadamardCount rest * ∑ r : Fin (2 ^ hadamardCount rest),
          let p := evalCircuitPath rest 1 x (bitsOfFin (hadamardCount rest) r); if p.2 = y then (p.1 : ℂ) else 0) *
          (if x.val.testBit t.val = true then (-1 : ℂ) else 1) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ hadamardCount rest * ∑ r : Fin (2 ^ hadamardCount rest),
          let p := evalCircuitPath rest (if x.val.testBit t.val = true then (-1 : ℤ) else 1) x
            (bitsOfFin (hadamardCount rest) r)
          if p.2 = y then (p.1 : ℂ) else 0
      by_cases hxb : x.val.testBit t.val = true
      · simp only [hxb, ↓reduceIte]
        have hcg : ∀ r : Fin (2 ^ hadamardCount rest),
            (let p := evalCircuitPath rest (-1) x (bitsOfFin (hadamardCount rest) r)
             if p.2 = y then (p.1 : ℂ) else 0) =
            -(let p := evalCircuitPath rest 1 x (bitsOfFin (hadamardCount rest) r)
              if p.2 = y then (p.1 : ℂ) else 0) := fun r => by dsimp only; rw [evalCircuitPath_sgn]; split_ifs <;> simp
        rw [Finset.sum_congr rfl fun r _ => hcg r, Finset.sum_neg_distrib]; ring
      · simp [hxb]
  | .gateH t :: rest, y, x => by
      rw [circuitMatrix, Matrix.mul_apply]; let c := ((1 / Real.sqrt 2 : ℝ) : ℂ)
      let b0 := setBit q t false x; let b1 := setBit q t true x
      have hne : b0 ≠ b1 := fun h => by
        have := congrArg (fun z : Fin (2 ^ q) => z.val.testBit t.val) h; simp [b0, b1] at this
      have hsum_pair : ∑ k : Fin (2 ^ q), circuitMatrix rest y k * gateMatrix (.gateH t) k x =
          c * (circuitMatrix rest y b0 + (if x.val.testBit t.val then (-1 : ℂ) else 1) * circuitMatrix rest y b1) := by
        have hzero : ∀ k ∈ Finset.univ, k ∉ ({b0, b1} : Finset (Fin (2 ^ q))) →
            circuitMatrix rest y k * gateMatrix (.gateH t) k x = 0 := fun k _ hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have hk_ne : setBit q t (k.val.testBit t.val) x ≠ k := fun heq => by
            cases hkb : k.val.testBit t.val <;>
              [exact hk.1 (by simpa [b0, hkb] using heq.symm); exact hk.2 (by simpa [b1, hkb] using heq.symm)]
          simp [gateMatrix, hk_ne]
        rw [← Finset.sum_subset (Finset.subset_univ {b0, b1}) hzero, Finset.sum_pair hne,
          show gateMatrix (.gateH t) b0 x = c by simp [gateMatrix, b0, c],
          show gateMatrix (.gateH t) b1 x = c * (if x.val.testBit t.val then (-1 : ℂ) else 1) by
            simp [gateMatrix, b1, c]]; ring
      rw [hsum_pair, circuitMatrix_entry_eq_feynman rest y b0, circuitMatrix_entry_eq_feynman rest y b1]
      let e : Fin (2 ^ hadamardCount (.gateH t :: rest)) ≃ Bool × Fin (2 ^ hadamardCount rest) :=
        { toFun := fun r => (r.val.testBit 0, ⟨r.val / 2, by
            have := r.isLt; simp only [hadamardCount, Nat.pow_succ'] at this; omega⟩)
          invFun := fun p => ⟨(if p.1 then 1 else 0) + 2 * p.2.val, by
            have := p.2.isLt; simp only [hadamardCount, Nat.pow_succ']; split_ifs <;> omega⟩
          left_inv := fun r => Fin.ext <| by
            dsimp only; have hmod : r.val % 2 = if r.val.testBit 0 then 1 else 0 := by
              rw [Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one r.val with h | h <;> simp [h]
            rw [← hmod, Nat.add_comm, Nat.div_add_mod]
          right_inv := fun ⟨b, r'⟩ => by cases b <;> (ext <;> simp [Nat.testBit_zero]; try omega) }
      have htail : ∀ (b : Bool) (r' : Fin (2 ^ hadamardCount rest)),
          bitsOfFin (hadamardCount (.gateH t :: rest)) (e.symm (b, r')) = b :: bitsOfFin (hadamardCount rest) r' :=
        fun b r' => List.ext_getElem (by simp [bitsOfFin, hadamardCount]) fun j hj1 _ => by
          cases j with
          | zero =>
              simp only [bitsOfFin, List.getElem_ofFn, List.getElem_cons_zero, e, Equiv.coe_fn_symm_mk]
              cases b <;> simp [Nat.testBit_zero]
          | succ k =>
              simp only [bitsOfFin, List.getElem_ofFn, List.getElem_cons_succ, e, Equiv.coe_fn_symm_mk]
              rw [show (if b then 1 else 0) + 2 * r'.val = 2 * r'.val + (if b then 1 else 0) by omega,
                Nat.testBit_succ, Nat.mul_add_div (by omega)]
              cases b <;> simp
      have hcoin_sum : (∑ r : Fin (2 ^ hadamardCount (.gateH t :: rest)),
            let p := evalCircuitPath (.gateH t :: rest) 1 x (bitsOfFin (hadamardCount (.gateH t :: rest)) r)
            if p.2 = y then (p.1 : ℂ) else 0) =
          (∑ r' : Fin (2 ^ hadamardCount rest),
            let p := evalCircuitPath rest 1 b0 (bitsOfFin (hadamardCount rest) r'); if p.2 = y then (p.1 : ℂ) else 0) +
          (if x.val.testBit t.val then (-1 : ℂ) else 1) * (∑ r' : Fin (2 ^ hadamardCount rest),
            let p := evalCircuitPath rest 1 b1 (bitsOfFin (hadamardCount rest) r')
            if p.2 = y then (p.1 : ℂ) else 0) := by
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [htail, evalCircuitPath, Bool.and_true, Bool.and_false, ↓reduceIte]
        have hflip : (∑ r' : Fin (2 ^ hadamardCount rest),
              let p := evalCircuitPath rest (-1) b1 (bitsOfFin (hadamardCount rest) r')
              if p.2 = y then (p.1 : ℂ) else 0) =
            (-1 : ℂ) * ∑ r' : Fin (2 ^ hadamardCount rest),
              let p := evalCircuitPath rest 1 b1 (bitsOfFin (hadamardCount rest) r')
              if p.2 = y then (p.1 : ℂ) else 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r' _ => by dsimp only; rw [evalCircuitPath_sgn]; split_ifs <;> simp
        cases hx : x.val.testBit t.val <;> simp [b0, b1, hx, hflip, add_comm]
      rw [hcoin_sum]; change c * (c ^ hadamardCount rest * _ + _ * (c ^ hadamardCount rest * _)) =
        c ^ (hadamardCount rest + 1) * _; rw [pow_succ]; ring
/-- Equivalence splitting an `(m' + a)`-qubit basis into `(m'-qubit advice, a-qubit ancilla)`. -/
def finPowAddEquiv (m' a : ℕ) : Fin (2 ^ m') × Fin (2 ^ a) ≃ Fin (2 ^ (m' + a)) :=
  (finProdFinEquiv (m := 2 ^ m') (n := 2 ^ a)).trans (Fin.castOrderIso (by rw [Nat.pow_add])).toEquiv
/-- Ancilla-lifting isometry `|u⟩ ↦ |u⟩|0^a⟩` from `Fin (2 ^ m')` into `Fin (2 ^ (m' + a))`. -/
noncomputable def ancillaZeroLift (m' a : ℕ) : Matrix (Fin (2 ^ (m' + a))) (Fin (2 ^ m')) ℂ :=
  fun k u => if finPowAddEquiv m' a (u, 0) = k then 1 else 0
/-- `ancillaZeroLift` is an isometry: `(ancillaZeroLift m' a)ᴴ * ancillaZeroLift m' a = 1`. -/
theorem ancillaZeroLift_isometry (m' a : ℕ) : (ancillaZeroLift m' a)ᴴ * ancillaZeroLift m' a = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  change ∑ k : Fin (2 ^ (m' + a)), (ancillaZeroLift m' a)ᴴ i k * ancillaZeroLift m' a k j = _
  rw [Finset.sum_congr rfl fun k _ => show (ancillaZeroLift m' a)ᴴ i k * ancillaZeroLift m' a k j =
      if k = finPowAddEquiv m' a (i, 0) ∧ k = finPowAddEquiv m' a (j, 0) then 1 else 0 by
    simp only [Matrix.conjTranspose_apply, ancillaZeroLift]
    by_cases h1 : finPowAddEquiv m' a (i, 0) = k <;> by_cases h2 : finPowAddEquiv m' a (j, 0) = k <;>
      simp [h1, h2, Ne.symm]]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : finPowAddEquiv m' a (i, 0) ≠ finPowAddEquiv m' a (j, 0) :=
      fun h => hij (congrArg Prod.fst ((finPowAddEquiv m' a).injective h))
    simp [hij, show ∀ k, ¬ (k = finPowAddEquiv m' a (i, 0) ∧ k = finPowAddEquiv m' a (j, 0)) from
      fun k ⟨h1, h2⟩ => hne (h1.symm.trans h2)]
/-- Coherent circuit measurement operator on `m'` advice qubits induced by circuit `C` on `m' + a` qubits. -/
noncomputable def circuitOp {m' a : ℕ} (C : List (QuantumGate (m' + a))) (outMask : Fin (2 ^ (m' + a)) → Bool) :
    Matrix (Fin (2 ^ m')) (Fin (2 ^ m')) ℂ :=
  (ancillaZeroLift m' a)ᴴ * (circuitMatrix C)ᴴ * Matrix.diagonal (fun k => if outMask k then (1 : ℂ) else 0) *
    circuitMatrix C * ancillaZeroLift m' a
/-- `circuitOp C outMask` is always a valid binary POVM effect `0 ≤ K ≤ I`. -/
theorem circuitOp_isPOVMEffect {m' a : ℕ} (C : List (QuantumGate (m' + a))) (outMask : Fin (2 ^ (m' + a)) → Bool) :
    IsPOVMEffect (circuitOp C outMask) := by
  let V : Matrix (Fin (2 ^ (m' + a))) (Fin (2 ^ m')) ℂ := circuitMatrix C * ancillaZeroLift m' a
  let D : Matrix (Fin (2 ^ (m' + a))) (Fin (2 ^ (m' + a))) ℂ :=
    Matrix.diagonal (fun k => if outMask k then (1 : ℂ) else 0)
  have hV_iso : Vᴴ * V = 1 := by
    have hU : (circuitMatrix C)ᴴ * circuitMatrix C = 1 :=
      Unitary.coe_star_mul_self ⟨circuitMatrix C, circuitMatrix_mem_unitary C⟩
    dsimp [V]; rw [conjTranspose_mul, Matrix.mul_assoc (ancillaZeroLift m' a)ᴴ,
      ← Matrix.mul_assoc (circuitMatrix C)ᴴ (circuitMatrix C), hU, Matrix.one_mul]
    exact ancillaZeroLift_isometry m' a
  have hD_psd : D.PosSemidef := by rw [posSemidef_diagonal_iff]; intro k; split_ifs <;> simp
  have h1D_psd : (1 - D).PosSemidef := by
    rw [show 1 - D = Matrix.diagonal (fun k => if outMask k then (0 : ℂ) else 1) by
      ext i j; simp only [D, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]; split_ifs <;> simp,
      posSemidef_diagonal_iff]; intro k; split_ifs <;> simp
  have hK_eq : circuitOp C outMask = Vᴴ * D * V := by dsimp [circuitOp, V, D]; rw [conjTranspose_mul, Matrix.mul_assoc]
  have h1K_eq : 1 - circuitOp C outMask = Vᴴ * (1 - D) * V := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV_iso, ← hK_eq]
  exact ⟨hK_eq ▸ hD_psd.conjTranspose_mul_mul_same V, h1K_eq ▸ h1D_psd.conjTranspose_mul_mul_same V⟩
/-- Squaring a POVM effect `0 ≤ E ≤ I` preserves `IsPOVMEffect`, yields `CFC.sqrt (E * E) = E`, satisfies `E * E ≤ E`,
and loses at most a factor of `2` in error (`1 - 2 ε ≤ Tr(E² ρ)`). -/
theorem povm_sq_properties {d : ℕ} {E : Matrix (Fin d) (Fin d) ℂ} (hE : IsPOVMEffect E) :
    IsPOVMEffect (E * E) ∧ CFC.sqrt (E * E) = E ∧ E * E ≤ E ∧
    ∀ {ρ : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ}, IsDensityMatrix ρ →
    1 - ε ≤ effectProb E ρ → 1 - 2 * ε ≤ effectProb (E * E) ρ := by
  have hEE_psd : (E * E).PosSemidef := by
    have h := Matrix.PosSemidef.one.mul_mul_conjTranspose_same E; rwa [Matrix.mul_one, hE.1.1.eq] at h
  have hEE_le_E : E * E ≤ E := by
    rw [Matrix.le_iff]; have hS_sq : CFC.sqrt E * CFC.sqrt E = E := by simpa [sq] using CFC.sq_sqrt E hE.1.nonneg
    have hsym : E - E * E = CFC.sqrt E * (1 - E) * (CFC.sqrt E)ᴴ := by
      rw [(CFC.sqrt_nonneg E).posSemidef.1.eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hS_sq]; congr 1
      calc E * E = (CFC.sqrt E * CFC.sqrt E) * (CFC.sqrt E * CFC.sqrt E) := by rw [hS_sq]
        _ = CFC.sqrt E * (CFC.sqrt E * CFC.sqrt E) * CFC.sqrt E := by simp only [mul_assoc]
        _ = CFC.sqrt E * E * CFC.sqrt E := by rw [hS_sq]
    rw [hsym]; exact hE.2.mul_mul_conjTranspose_same _
  refine ⟨⟨hEE_psd, (show 1 - E * E = (1 - E) + (E - E * E) by abel) ▸ hE.2.add (Matrix.le_iff.mp hEE_le_E)⟩,
    (CFC.sqrt_eq_iff (E * E) E hEE_psd.nonneg hE.1.nonneg).mpr rfl, hEE_le_E, fun {ρ ε} hρ hacc => ?_⟩
  have hdiff : (1 - E * E) ≤ (2 : ℂ) • (1 - E) := by
    rw [Matrix.le_iff, show (2 : ℂ) • (1 - E) - (1 - E * E) = (1 - E) * (1 - E) by
      rw [two_smul]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel]
    have h := Matrix.PosSemidef.one.mul_mul_conjTranspose_same (1 - E); rwa [Matrix.mul_one, hE.2.1.eq] at h
  have hR_sq : CFC.sqrt ρ * CFC.sqrt ρ = ρ := by simpa [sq] using CFC.sq_sqrt ρ hρ.1.nonneg
  have htr_sub : ∀ X : Matrix (Fin d) (Fin d) ℂ, (CFC.sqrt ρ * (1 - X) * (CFC.sqrt ρ)ᴴ).trace.re = 1 - effectProb X ρ :=
    fun X => by rw [trace_mul_cycle, (CFC.sqrt_nonneg ρ).posSemidef.1.eq, hR_sq, mul_sub, mul_one, trace_sub,
      Complex.sub_re, hρ.2, Complex.one_re, trace_mul_comm]; rfl
  have htr := loewner_trace_re_mono (loewner_conj_mono hdiff (CFC.sqrt ρ))
  rw [htr_sub (E * E), Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.re_ofReal_mul, htr_sub E] at htr; linarith
/-- Real-valued probability weight of `m` i.i.d. Bernoulli(`p`) trials `v : Fin m → Bool`. -/
noncomputable def bernoulliWeight (p : ℝ) {m : ℕ} (v : Fin m → Bool) : ℝ := ∏ i : Fin m, if v i then p else 1 - p
/-- **Real Moment-Generating-Function Majority Upper Bound (`real_mgf_majority_upper_bound`):** If `0 ≤ p ≤ 1 / 3`, then
`(2 * k + 1)`-fold independent majority accepts with probability at most `(2 / 3) * (8 / 9) ^ k`, generalizing
`FS04ProbabilisticAdviceMachineCore.mgf_majority_upper_bound`. -/
theorem real_mgf_majority_upper_bound (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3) :
    (∑ v ∈ Finset.univ.filter (fun v : Fin (2 * k + 1) → Bool => k + 1 ≤ (Finset.univ.filter fun i => v i = true).card),
    bernoulliWeight p v) ≤ (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ k := by
  let m := 2 * k + 1
  let B : Finset (Fin m → Bool) := Finset.univ.filter fun v => k + 1 ≤ (Finset.univ.filter fun i => v i = true).card
  let w : Bool → ℝ := fun b => if b then 2 else 1
  have hprod_eval : (∑ v : Fin m → Bool, ∏ i : Fin m, w (v i) * (if v i then p else 1 - p)) = (1 + p) ^ m := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => w b * (if b then p else 1 - p)), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Fintype.sum_bool]; simp only [w, ↓reduceIte, Bool.false_eq_true]; ring
  have hbad_weight : ∀ v ∈ B, (2 : ℝ) ^ (k + 1) * bernoulliWeight p v ≤
      ∏ i : Fin m, w (v i) * (if v i then p else 1 - p) := fun v hv => by
    rw [Finset.prod_mul_distrib]
    have hw_prod : (∏ i : Fin m, w (v i)) = (2 : ℝ) ^ (Finset.univ.filter fun i : Fin m => v i = true).card := by
      rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun i => v i = true) (f := fun i => w (v i))]
      have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin m => v i = true), w (v i) = 2 :=
        fun i hi => by simp [w, (Finset.mem_filter.mp hi).2]
      have h2 : ∀ i ∈ Finset.univ.filter (fun i : Fin m => ¬ (v i = true)), w (v i) = 1 :=
        fun i hi => by simp [w, (Finset.mem_filter.mp hi).2]
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.prod_congr rfl h2, Finset.prod_const, one_pow, mul_one]
    rw [hw_prod]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hv).2)
      (Finset.prod_nonneg fun i _ => by cases v i <;> simp <;> linarith)
  have hmarkov : (2 : ℝ) ^ (k + 1) * (∑ v ∈ B, bernoulliWeight p v) ≤ (1 + p) ^ m :=
    (Finset.mul_sum _ _ _).trans_le <| (Finset.sum_le_sum hbad_weight).trans <|
      (Finset.sum_le_univ_sum_of_nonneg fun v =>
        Finset.prod_nonneg fun i _ => by cases v i <;> simp [w] <;> linarith).trans_eq hprod_eval
  have halg : (4 / 3 : ℝ) ^ m / (2 : ℝ) ^ (k + 1) = (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ k := by
    dsimp [m]; rw [pow_succ, mul_comm _ (4 / 3 : ℝ), pow_mul, pow_succ (2 : ℝ), mul_comm _ (2 : ℝ),
      show (8 / 9 : ℝ) ^ k = ((4 / 3 : ℝ) ^ 2) ^ k / (2 : ℝ) ^ k by rw [← div_pow]; norm_num]; field_simp; ring
  rw [← halg, le_div_iff₀ (by positivity), mul_comm]
  exact hmarkov.trans (pow_le_pow_left₀ (by linarith) (by linarith) m)
/-- **Real Majority Lower Tail (`real_mgf_majority_lower_bound`):** If `2 / 3 ≤ p ≤ 1`, then `(2 * k + 1)`-fold
independent majority accepts with probability at least `1 - (2 / 3) * (8 / 9) ^ k`. -/
theorem real_mgf_majority_lower_bound (k : ℕ) {p : ℝ} (hp1 : 2 / 3 ≤ p) (hp2 : p ≤ 1) :
    1 - (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ k ≤ (∑ v ∈ Finset.univ.filter (fun v : Fin (2 * k + 1) → Bool =>
    k + 1 ≤ (Finset.univ.filter fun i => v i = true).card), bernoulliWeight p v) := by
  let m := 2 * k + 1; let P : (Fin m → Bool) → Prop := fun v => k + 1 ≤ (Finset.univ.filter fun i => v i = true).card
  have htot : (∑ v : Fin m → Bool, bernoulliWeight p v) = 1 := by
    unfold bernoulliWeight; rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then p else 1 - p)]
    simp [Fintype.sum_bool]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m → Bool)) P (bernoulliWeight p)
  let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
    ⟨fun v i => !v i, fun v i => !v i, fun v => funext fun i => Bool.not_not _, fun v => funext fun i => Bool.not_not _⟩
  have hflip : ∀ v : Fin m → Bool, P (e v) ↔ ¬ P v := fun v => by
    have hnot : (Finset.univ.filter fun i : Fin m => e v i = true) = Finset.univ.filter fun i => ¬ (v i = true) := by
      ext i; simp [e]
    have hcard := Finset.card_filter_add_card_filter_not (s :=
      (Finset.univ : Finset (Fin m))) (p := fun i => v i = true)
    rw [Finset.card_univ, Fintype.card_fin] at hcard; dsimp [P]; rw [hnot]; omega
  have hcomp : (∑ v ∈ Finset.univ.filter fun v => ¬ P v, bernoulliWeight p v) =
      ∑ v ∈ Finset.univ.filter P, bernoulliWeight (1 - p) v :=
    Finset.sum_bij (fun v _ => e v) (fun v hv => by simp [(hflip v).mpr (Finset.mem_filter.mp hv).2])
      (fun _ _ _ _ h => e.injective h)
      (fun w hw => ⟨e w, by
        simp [show ¬ P (e w) from fun hc => (hflip w).mp (by simpa [e] using hc) (Finset.mem_filter.mp hw).2], by
        simp [e]⟩)
      (fun v _ => Finset.prod_congr rfl fun i _ => by cases hvi : v i <;> simp [e, hvi])
  have hup := real_mgf_majority_upper_bound k (p := 1 - p) (by linarith) (by linarith)
  linarith [htot, hsplit, hcomp, hup]
/-- Every elementary quantum gate matrix `gateMatrix g` is Hermitian (`(gateMatrix g)ᴴ = gateMatrix g`). -/
theorem gateMatrix_hermitian {q : ℕ} (g : QuantumGate q) : (gateMatrix g)ᴴ = gateMatrix g := by
  have hinv : ∀ (p : Fin (2 ^ q) → Fin (2 ^ q)) (_ : ∀ z, p (p z) = z) (y x : Fin (2 ^ q)),
      star (if p y = x then (1 : ℂ) else 0) = if p x = y then 1 else 0 := fun p hp y x => by
    by_cases h : p y = x
    · simp [h, show p x = y by rw [← h, hp]]
    · simp [h, show p x ≠ y from fun h' => h (by rw [← h', hp])]
  ext y x; rw [Matrix.conjTranspose_apply]; cases g with
  | gateX t => exact hinv _ (flipBit_flipBit q t) y x
  | gateCNOT c t hne => exact hinv _ (cnotPerm_invol hne) y x
  | gateCCX c₁ c₂ t h₁ h₂ => exact hinv _ (ccxPerm_invol h₁ h₂) y x
  | gateZ t =>
      dsimp only [gateMatrix]; by_cases h : x = y
      · subst h; cases x.val.testBit t.val <;> simp [Complex.conj_ofReal]
      · simp [h, Ne.symm h]
  | gateH t =>
      dsimp only [gateMatrix]
      have hsym : ∀ a b, setBit q t (b.val.testBit t.val) a = b → setBit q t (a.val.testBit t.val) b = a :=
        fun a b h => Fin.ext (Nat.eq_of_testBit_eq fun m => by
          by_cases hm : m = t.val
          · subst hm; simp
          · simpa [testBit_setBit_of_ne _ _ _ _ hm] using (congrArg (fun z : Fin (2 ^ q) => z.val.testBit m) h).symm)
      by_cases h1 : setBit q t (x.val.testBit t.val) y = x
      · simp only [h1, hsym y x h1, ↓reduceIte, Bool.and_comm (y.val.testBit t.val), star_mul', Complex.conj_ofReal]
        cases (x.val.testBit t.val && y.val.testBit t.val) <;> simp [Complex.conj_ofReal]
      · simp [h1, show setBit q t (y.val.testBit t.val) x ≠ y from fun h => h1 (hsym x y h)]
/-- Sequential composition law: `circuitMatrix (C₁ ++ C₂) = circuitMatrix C₂ * circuitMatrix C₁`. -/
@[simp] theorem circuitMatrix_append {q : ℕ} (C₁ C₂ : List (QuantumGate q)) :
    circuitMatrix (C₁ ++ C₂) = circuitMatrix C₂ * circuitMatrix C₁ := by
  induction C₁ with
  | nil => simp [circuitMatrix]
  | cons g rest ih => simp [circuitMatrix, ih, Matrix.mul_assoc]
/-- Reversing a self-inverse elementary gate list yields its adjoint unitary: `circuitMatrix C.reverse = (circuitMatrix
C)ᴴ`. -/
@[simp] theorem circuitMatrix_reverse {q : ℕ} : ∀ C : List (QuantumGate q), circuitMatrix C.reverse = (circuitMatrix C)ᴴ
  | [] => by simp [circuitMatrix]
  | g :: rest => by
      simp only [List.reverse_cons, circuitMatrix_append, circuitMatrix, Matrix.mul_one,
        Matrix.one_mul, Matrix.conjTranspose_mul, gateMatrix_hermitian, circuitMatrix_reverse rest]
/-- Prepare computational basis string `w : List Bool` onto consecutive wires starting at `offset`. -/
def wordPrepareGatesAux {q : ℕ} (offset : ℕ) : List Bool → List (QuantumGate q)
  | [] => []
  | b :: rest =>
      let tail := wordPrepareGatesAux (offset + 1) rest
      if hcur : offset < q then if b then QuantumGate.gateX ⟨offset, hcur⟩ :: tail else tail
      else tail
/-- Computational-basis single-bit projection mask `z ↦ z.testBit idx`. -/
def singleBitMask (q idx : ℕ) : Fin (2 ^ q) → Bool := fun z => z.val.testBit idx
/-- Constructive `K`-fold tensor power of a density matrix over `e : Fin N ≃ (Fin K → Fin d)`. -/
noncomputable def tensorPowerMatrix {N d K : ℕ} (e : Fin N ≃ (Fin K → Fin d))
    (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => ∏ r : Fin K, ρ (e i r) (e j r)
/-- Majority POVM effect over `K = 2 * k + 1` tensor copies of `E` (`0 ≤ E ≤ I`). -/
noncomputable def majorityTensorEffect {N d k : ℕ} (e : Fin N ≃ (Fin (2 * k + 1) → Fin d))
    (E : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * k + 1) → Bool => k + 1 ≤ (Finset.univ.filter fun i => v i = true).card),
    Matrix.of fun i j => ∏ r : Fin (2 * k + 1), (if v r then E else 1 - E) (e i r) (e j r)
private lemma trace_tensor_prod {N d K : ℕ} (e : Fin N ≃ (Fin K → Fin d))
    (A : Fin K → Matrix (Fin d) (Fin d) ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ((Matrix.of fun i j : Fin N => ∏ r : Fin K, A r (e i r) (e j r)) *
    tensorPowerMatrix e ρ).trace = ∏ r : Fin K, (A r * ρ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, tensorPowerMatrix]
  calc ∑ i : Fin N, ∑ j : Fin N, (∏ r : Fin K, A r (e i r) (e j r)) * (∏ r : Fin K, ρ (e j r) (e i r))
      = ∑ u : Fin K → Fin d, ∑ w : Fin K → Fin d, ∏ r : Fin K, A r (u r) (w r) * ρ (w r) (u r) := by
        rw [← Equiv.sum_comp e.symm]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Equiv.sum_comp e.symm]; refine Finset.sum_congr rfl fun w _ => ?_
        simp only [e.apply_symm_apply, ← Finset.prod_mul_distrib]
    _ = ∑ u : Fin K → Fin d, ∏ r : Fin K, ∑ z : Fin d, A r (u r) z * ρ z (u r) :=
        Finset.sum_congr rfl fun u _ => (Fintype.prod_sum fun r z => A r (u r) z * ρ z (u r)).symm
    _ = ∏ r : Fin K, ∑ x : Fin d, ∑ z : Fin d, A r x z * ρ z x :=
        (Fintype.prod_sum fun r x => ∑ z : Fin d, A r x z * ρ z x).symm
    _ = ∏ r : Fin K, (A r * ρ).trace := Finset.prod_congr rfl fun r _ => by simp [Matrix.trace, Matrix.mul_apply]
private lemma posSemidef_tensor_prod {N d K : ℕ} (e : Fin N ≃ (Fin K → Fin d))
    (A : Fin K → Matrix (Fin d) (Fin d) ℂ) (hA : ∀ r, (A r).PosSemidef) :
    (Matrix.of fun i j : Fin N => ∏ r : Fin K, A r (e i r) (e j r)).PosSemidef := by
  let S : Fin K → Matrix (Fin d) (Fin d) ℂ := fun r => CFC.sqrt (A r)
  have hS_sq : ∀ r, S r * S r = A r := fun r => by simpa [S, sq] using CFC.sq_sqrt (A r) (hA r).nonneg
  let M : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => ∏ r : Fin K, S r (e i r) (e j r)
  have hM_mul : M * 1 * Mᴴ = Matrix.of fun i j : Fin N => ∏ r : Fin K, A r (e i r) (e j r) := by
    rw [Matrix.mul_one]; ext i j; rw [Matrix.mul_apply, Matrix.of_apply]
    simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hct : ∀ r a b, star (S r b a) = S r a b := fun r a b => by
      simpa using congrArg (fun X : Matrix (Fin d) (Fin d) ℂ => X a b) (CFC.sqrt_nonneg (A r)).posSemidef.1.eq
    calc ∑ k : Fin N, (∏ r : Fin K, S r (e i r) (e k r)) * star (∏ r : Fin K, S r (e j r) (e k r))
        = ∑ w : Fin K → Fin d, ∏ r : Fin K, S r (e i r) (w r) * S r (w r) (e j r) := by
          rw [← Equiv.sum_comp e.symm]; refine Finset.sum_congr rfl fun w _ => ?_
          have hst : star (∏ r : Fin K, S r (e j r) (e (e.symm w) r)) = ∏ r : Fin K, S r (w r) (e j r) := by
            rw [star_prod]; exact Finset.prod_congr rfl fun r _ => by simp only [e.apply_symm_apply, hct]
          rw [hst, ← Finset.prod_mul_distrib]; simp only [e.apply_symm_apply]
      _ = ∏ r : Fin K, ∑ z : Fin d, S r (e i r) z * S r z (e j r) :=
          (Fintype.prod_sum fun r z => S r (e i r) z * S r z (e j r)).symm
      _ = ∏ r : Fin K, A r (e i r) (e j r) := Finset.prod_congr rfl fun r _ => by rw [← Matrix.mul_apply, hS_sq r]
  exact hM_mul ▸ Matrix.PosSemidef.one.mul_mul_conjTranspose_same M
private lemma posSemidef_sum {ι d : Type*} [Fintype d] [DecidableEq d]
    (s : Finset ι) (f : ι → Matrix d d ℂ) (hf : ∀ x ∈ s, (f x).PosSemidef) : (∑ x ∈ s, f x).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
private lemma sum_univ_tensor_binary {N d K : ℕ} (e : Fin N ≃ (Fin K → Fin d)) (E : Matrix (Fin d) (Fin d) ℂ) :
    (∑ v : Fin K → Bool, Matrix.of fun i j : Fin N => ∏ r : Fin K, (if v r then E else 1 - E) (e i r) (e j r)) = 1 := by
  ext i j; rw [Matrix.sum_apply, Matrix.one_apply]
  have hterm : (∑ v : Fin K → Bool, ∏ r : Fin K, (if v r then E else 1 - E) (e i r) (e j r)) =
      ∏ r : Fin K, (if e i r = e j r then (1 : ℂ) else 0) := by
    refine (Fintype.prod_sum (fun (r : Fin K) (b : Bool) => (if b then E else 1 - E) (e i r) (e j r))).symm.trans ?_
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Fintype.sum_bool]; simp [Matrix.sub_apply, Matrix.one_apply]
  change (∑ v : Fin K → Bool, ∏ r : Fin K, (if v r then E else 1 - E) (e i r) (e j r)) = if i = j then 1 else 0
  rw [hterm]; by_cases hij : i = j
  · subst hij; simp
  · obtain ⟨r₀, hr₀⟩ : ∃ r : Fin K, e i r ≠ e j r := by by_contra h; push Not at h; exact hij (e.injective (funext h))
    have hp0 : (∏ r : Fin K, (if e i r = e j r then (1 : ℂ) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
    simp [hij, hp0]
/-- `majorityTensorEffect e E` is a valid binary POVM effect `0 ≤ M ≤ I`. -/
theorem majorityTensorEffect_isPOVMEffect {N d k : ℕ} (e : Fin N ≃ (Fin (2 * k + 1) → Fin d))
    {E : Matrix (Fin d) (Fin d) ℂ} (hE : IsPOVMEffect E) : IsPOVMEffect (majorityTensorEffect e E) := by
  let B : Finset (Fin (2 * k + 1) → Bool) :=
    Finset.univ.filter fun v => k + 1 ≤ (Finset.univ.filter fun i => v i = true).card
  have hpos_v : ∀ v : Fin (2 * k + 1) → Bool, (Matrix.of fun i j : Fin N =>
      ∏ r : Fin (2 * k + 1), (if v r then E else 1 - E) (e i r) (e j r)).PosSemidef := fun v =>
    posSemidef_tensor_prod e (fun r => if v r then E else 1 - E) fun r => by cases v r <;> simp [hE.1, hE.2]
  have h1M_eq : 1 - majorityTensorEffect e E = ∑ v ∈ Finset.univ \ B, Matrix.of fun i j : Fin N =>
      ∏ r : Fin (2 * k + 1), (if v r then E else 1 - E) (e i r) (e j r) := by
    have hs := Finset.sum_sdiff (s₁ := B) (s₂ := (Finset.univ : Finset (Fin (2 * k + 1) → Bool))) (Finset.subset_univ B)
      (f := fun v => Matrix.of fun i j : Fin N => ∏ r : Fin (2 * k + 1), (if v r then E else 1 - E) (e i r) (e j r))
    rw [sum_univ_tensor_binary e E] at hs; exact sub_eq_of_eq_add hs.symm
  exact ⟨posSemidef_sum _ _ fun v _ => hpos_v v, h1M_eq ▸ posSemidef_sum _ _ fun v _ => hpos_v v⟩
/-- Helper: trace of a product of two Hermitian matrices equals `(Tr(A * B)).re` in `ℂ`. -/
private lemma trace_mul_hermitian_eq_ofReal_re {d : Type*} [Fintype d] [DecidableEq d]
    {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) : (A * B).trace = (((A * B).trace.re : ℝ) : ℂ) := by
  have hstar : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  exact (Complex.conj_eq_iff_re.mp hstar).symm
/-- `tensorPowerMatrix e ρ` is a valid density matrix whenever `ρ` is. -/
theorem tensorPowerMatrix_isDensityMatrix {N d K : ℕ} (e : Fin N ≃ (Fin K → Fin d))
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) : IsDensityMatrix (tensorPowerMatrix e ρ) := by
  refine ⟨?_, ?_⟩
  · exact posSemidef_tensor_prod e (fun _ => ρ) (fun _ => hρ.1)
  · have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) =
        Matrix.of fun i j => ∏ r : Fin K, (1 : Matrix (Fin d) (Fin d) ℂ) (e i r) (e j r) := by
      ext i j; rw [Matrix.one_apply, Matrix.of_apply]; by_cases hij : i = j
      · subst hij; simp
      · have hdiff : ∃ r : Fin K, e i r ≠ e j r := by
          by_contra hall; push Not at hall; exact hij (e.injective (funext hall))
        rcases hdiff with ⟨r₀, hr₀⟩
        have hz : (∏ r : Fin K, (1 : Matrix (Fin d) (Fin d) ℂ) (e i r) (e j r)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [Matrix.one_apply, hr₀])
        simp [hij, hz]
    rw [← Matrix.one_mul (tensorPowerMatrix e ρ), h1, trace_tensor_prod e]; simp [Matrix.one_mul, hρ.2]
/-- Acceptance probability of `majorityTensorEffect e E` on `tensorPowerMatrix e ρ` equals the exact binomial majority
tail `∑_{v ∈ Maj} bernoulliWeight (effectProb E ρ) v`. -/
theorem effectProb_majorityTensorEffect {N d k : ℕ} (e : Fin N ≃ (Fin (2 * k + 1) → Fin d))
    {E ρ : Matrix (Fin d) (Fin d) ℂ} (hE : IsPOVMEffect E) (hρ : IsDensityMatrix ρ) :
    effectProb (majorityTensorEffect e E) (tensorPowerMatrix e ρ) =
    ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * k + 1) → Bool =>
    k + 1 ≤ (Finset.univ.filter fun i => v i = true).card), bernoulliWeight (effectProb E ρ) v := by
  let p := effectProb E ρ; have hp1 : ((E * ρ).trace) = (p : ℂ) := trace_mul_hermitian_eq_ofReal_re hE.1.1 hρ.1.1
  have hp0 : (((1 - E) * ρ).trace) = ((1 - p : ℝ) : ℂ) := by
    rw [sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.2, hp1]; push_cast; ring
  unfold effectProb majorityTensorEffect; rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [trace_tensor_prod e (fun r => if v r then E else 1 - E) ρ]
  have hprod : (∏ r : Fin (2 * k + 1), ((if v r then E else 1 - E) * ρ).trace) = ((bernoulliWeight p v : ℝ) : ℂ) := by
    unfold bernoulliWeight; rw [Complex.ofReal_prod]; refine Finset.prod_congr rfl fun r _ => ?_
    cases hv : v r <;> simp [hv, hp1, hp0]
  rw [hprod, Complex.ofReal_re]; rfl
/-- Exponential error bound: `(2 / 3) * (8 / 9) ^ (6 * s) ≤ (1 / 2) ^ s` for all `s : ℕ`. -/
theorem two_thirds_eight_ninths_six_pow_le (s : ℕ) : (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ (6 * s) ≤ (1 / 2 : ℝ) ^ s := by
  have hpow6 : (8 / 9 : ℝ) ^ (6 : ℕ) ≤ (1 / 2 : ℝ) := by norm_num
  have hmul : ((8 / 9 : ℝ) ^ 6) ^ s ≤ (1 / 2 : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hpow6 s
  rw [← pow_mul] at hmul; nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) s]
/-! ### Bit Packing, Tensor Equivs, Wire Lifting, & Classical Gate Simulation -/
/-- Pack a bit function `f : Fin q → Bool` into an unsigned integer `< 2 ^ q`. -/
def bitsVal : (q : ℕ) → (Fin q → Bool) → ℕ
  | 0, _ => 0
  | q + 1, f => 2 * bitsVal q (fun i => f i.succ) + (if f 0 then 1 else 0)
/-- `bitsVal q f < 2 ^ q`. -/
theorem bitsVal_lt : ∀ (q : ℕ) (f : Fin q → Bool), bitsVal q f < 2 ^ q
  | 0, _ => by simp [bitsVal]
  | q + 1, f => by
      have ih := bitsVal_lt q (fun i => f i.succ); rw [bitsVal, Nat.pow_succ']; cases f 0 <;> simp <;> omega
/-- Exact `testBit` characterization of `bitsVal q f`. -/
theorem bitsVal_testBit : ∀ (q : ℕ) (f : Fin q → Bool) (k : ℕ),
    (bitsVal q f).testBit k = if hk : k < q then f ⟨k, hk⟩ else false
  | 0, _, k => by simp [bitsVal]
  | q + 1, f, 0 => by
      simp only [bitsVal, Nat.testBit_zero, Nat.zero_lt_succ, ↓reduceDIte]; cases h0 : f 0 <;> simp [h0]
  | q + 1, f, k + 1 => by
      have ih := bitsVal_testBit q (fun i => f i.succ) k
      have hk_eq : (bitsVal (q + 1) f).testBit (k + 1) = (bitsVal q fun i => f i.succ).testBit k := by
        rw [bitsVal, Nat.testBit_succ]
        have hdiv : (2 * bitsVal q (fun i => f i.succ) + (if f 0 then 1 else 0)) / 2 = bitsVal q fun i => f i.succ := by
          cases h0 : f 0
          · simp [h0]
          · simp [h0]; omega
        rw [hdiv]
      rw [hk_eq, ih]; by_cases hk : k < q
      · have hk1 : k + 1 < q + 1 := by omega
        simp [hk, hk1, Fin.succ]
      · have hk1 : ¬ (k + 1 < q + 1) := by omega
        simp [hk, hk1]
/-- Canonical bit-function equivalence `(Fin q → Bool) ≃ Fin (2 ^ q)`. -/
def bitsEquiv (q : ℕ) : (Fin q → Bool) ≃ Fin (2 ^ q) where
  toFun f := ⟨bitsVal q f, bitsVal_lt q f⟩
  invFun x j := x.val.testBit j.val
  left_inv f := funext fun j => by dsimp only; rw [bitsVal_testBit]; simp [j.isLt]
  right_inv x := by
    refine Fin.ext (Nat.eq_of_testBit_eq fun k => ?_)
    dsimp only; rw [bitsVal_testBit]; split_ifs with hk
    · rfl
    · have hlt : x.val < 2 ^ k := lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hk))
      exact (Nat.testBit_lt_two_pow hlt).symm
/-- `flipBit` corresponds via `bitsEquiv` to updating coordinate `t` with negation. -/
@[simp] lemma bitsEquiv_symm_flipBit {q : ℕ} (t : Fin q) (x : Fin (2 ^ q)) : (bitsEquiv q).symm (flipBit q t x) =
    Function.update ((bitsEquiv q).symm x) t (!((bitsEquiv q).symm x t)) := by
  funext j; dsimp [bitsEquiv]; by_cases hj : j = t
  · subst hj; simp
  · have hne : j.val ≠ t.val := Fin.val_ne_of_ne hj; simp [Function.update, hj, testBit_flipBit_of_ne _ _ _ hne]
/-- `setBit` corresponds via `bitsEquiv` to updating coordinate `t` with `b`. -/
@[simp] lemma bitsEquiv_symm_setBit {q : ℕ} (t : Fin q) (b : Bool) (x : Fin (2 ^ q)) :
    (bitsEquiv q).symm (setBit q t b x) = Function.update ((bitsEquiv q).symm x) t b := by
  funext j; dsimp [bitsEquiv]; by_cases hj : j = t
  · subst hj; simp
  · have hne : j.val ≠ t.val := Fin.val_ne_of_ne hj; simp [Function.update, hj, testBit_setBit_of_ne _ _ _ _ hne]
/-- `cnotPerm` corresponds via `bitsEquiv` to XOR-updating `t` by `c`. -/
@[simp] lemma bitsEquiv_symm_cnotPerm {q : ℕ} (c t : Fin q) (x : Fin (2 ^ q)) : (bitsEquiv q).symm (cnotPerm c t x) =
    Function.update ((bitsEquiv q).symm x) t ((bitsEquiv q).symm x t ^^ (bitsEquiv q).symm x c) := by
  funext j; dsimp [bitsEquiv]; by_cases hj : j = t
  · subst hj; cases hx : x.val.testBit c.val <;> simp [cnotPerm, hx]
  · have hne : j.val ≠ t.val := Fin.val_ne_of_ne hj
    cases hx : x.val.testBit c.val <;>
      simp [Function.update, hj, cnotPerm, hx, testBit_flipBit_of_ne _ _ _ hne]
/-- `ccxPerm` corresponds via `bitsEquiv` to Toffoli-updating `t` by `c₁ && c₂`. -/
@[simp] lemma bitsEquiv_symm_ccxPerm {q : ℕ} (c₁ c₂ t : Fin q) (x : Fin (2 ^ q)) :
    (bitsEquiv q).symm (ccxPerm c₁ c₂ t x) = Function.update ((bitsEquiv q).symm x) t
    ((bitsEquiv q).symm x t ^^ ((bitsEquiv q).symm x c₁ && (bitsEquiv q).symm x c₂)) := by
  funext j; dsimp [bitsEquiv]; by_cases hj : j = t
  · subst hj
    cases h1 : x.val.testBit c₁.val <;> cases h2 : x.val.testBit c₂.val <;>
      simp [ccxPerm, h1, h2]
  · have hne : j.val ≠ t.val := Fin.val_ne_of_ne hj
    cases h1 : x.val.testBit c₁.val <;> cases h2 : x.val.testBit c₂.val <;>
      simp [Function.update, hj, ccxPerm, h1, h2, testBit_flipBit_of_ne _ _ _ hne]
/-- Pair bijection `Fin K × Fin m₀ ≃ Fin (m₀ * K)` packing `(r, i)` at `i + m₀ * r`. -/
def wirePairEquiv (m₀ K : ℕ) : Fin K × Fin m₀ ≃ Fin (m₀ * K) :=
  (finProdFinEquiv (m := K) (n := m₀)).trans (Fin.castOrderIso (mul_comm K m₀)).toEquiv
/-- Explicit bit-aligned equivalence `(Fin K → Fin (2 ^ m₀)) ≃ Fin (2 ^ (m₀ * K))`. -/
def bitsTupleEquiv (m₀ K : ℕ) : (Fin K → Fin (2 ^ m₀)) ≃ Fin (2 ^ (m₀ * K)) where
  toFun f := bitsEquiv (m₀ * K) fun idx =>
    let p := (wirePairEquiv m₀ K).symm idx
    (bitsEquiv m₀).symm (f p.1) p.2
  invFun u r := bitsEquiv m₀ fun i => (bitsEquiv (m₀ * K)).symm u (wirePairEquiv m₀ K (r, i))
  left_inv f := funext fun r => by
    apply (bitsEquiv m₀).symm.injective; funext i; simp [Equiv.symm_apply_apply]
  right_inv u := by apply (bitsEquiv (m₀ * K)).symm.injective; funext idx; simp [Equiv.symm_apply_apply]
private lemma testBit_add_mul_two_pow : ∀ (k a v u : ℕ), v < 2 ^ a →
    (v + 2 ^ a * u).testBit k = if k < a then v.testBit k else u.testBit (k - a)
  | 0, 0, v, u, hv => by simp only [Nat.pow_zero] at hv; simp [show v = 0 by omega]
  | 0, a + 1, v, u, _ => by
      simp only [Nat.testBit_zero, Nat.zero_lt_succ, ↓reduceIte, Nat.pow_succ']
      rw [show v + 2 * 2 ^ a * u = v + 2 * (2 ^ a * u) by ring]; rw [Nat.add_mul_mod_self_left]
  | k + 1, 0, v, u, hv => by simp only [Nat.pow_zero] at hv; simp [show v = 0 by omega]
  | k + 1, a + 1, v, u, hv => by
      have hdiv : v / 2 < 2 ^ a := by rw [Nat.pow_succ'] at hv; omega
      have heq : (v + 2 ^ (a + 1) * u) / 2 = v / 2 + 2 ^ a * u := by
        rw [show v + 2 ^ (a + 1) * u = v + 2 * (2 ^ a * u) by rw [Nat.pow_succ']; ring,
          Nat.add_mul_div_left _ _ (by omega)]
      rw [Nat.testBit_succ, heq, testBit_add_mul_two_pow k a (v / 2) u hdiv, Nat.testBit_succ]; by_cases hk : k < a
      · simp [hk, show k + 1 < a + 1 by omega]
      · simp [hk, show ¬ (k + 1 < a + 1) by omega, Nat.succ_sub_succ]
/-- Bit-level characterization of `finPowAddEquiv m a (u, v)`. -/
@[simp] theorem finPowAddEquiv_testBit (m a k : ℕ) (u : Fin (2 ^ m)) (v : Fin (2 ^ a)) :
    (finPowAddEquiv m a (u, v)).val.testBit k = if k < a then v.val.testBit k else u.val.testBit (k - a) := by
  have hval : (finPowAddEquiv m a (u, v)).val = v.val + 2 ^ a * u.val := by simp [finPowAddEquiv, finProdFinEquiv]
  rw [hval]; exact testBit_add_mul_two_pow k a v.val u.val v.isLt
/-- Lift a single `QuantumGate q₁` along an injective wire embedding `ι : Fin q₁ → Fin q₂`. -/
def liftGate {q₁ q₂ : ℕ} (ι : Fin q₁ → Fin q₂) (hι : Function.Injective ι) : QuantumGate q₁ → QuantumGate q₂
  | .gateX t => .gateX (ι t)
  | .gateZ t => .gateZ (ι t)
  | .gateCNOT c t hne => .gateCNOT (ι c) (ι t) fun h => hne (hι h)
  | .gateCCX c₁ c₂ t h₁ h₂ => .gateCCX (ι c₁) (ι c₂) (ι t) (fun h => h₁ (hι h)) (fun h => h₂ (hι h))
  | .gateH t => .gateH (ι t)
/-- Lift an entire gate list along an injective wire embedding. -/
def liftCircuit {q₁ q₂ : ℕ} (ι : Fin q₁ → Fin q₂) (hι : Function.Injective ι)
    (C : List (QuantumGate q₁)) : List (QuantumGate q₂) := C.map (liftGate ι hι)
/-- Product-register computational basis bijection induced by wire decomposition `e : Fin q₁ ⊕ R ≃ Fin q₂`. -/
def basisEquiv {q₁ q₂ : ℕ} {R : Type*} (e : Fin q₁ ⊕ R ≃ Fin q₂) : Fin (2 ^ q₁) × (R → Bool) ≃ Fin (2 ^ q₂) where
  toFun p := bitsEquiv q₂ fun j =>
      match e.symm j with
      | .inl i => (bitsEquiv q₁).symm p.1 i
      | .inr r => p.2 r
  invFun y := (bitsEquiv q₁ fun i => (bitsEquiv q₂).symm y (e (.inl i)), fun r => (bitsEquiv q₂).symm y (e (.inr r)))
  left_inv p := by
    rcases p with ⟨x₁, g⟩; refine Prod.ext ?_ ?_
    · apply (bitsEquiv q₁).symm.injective; funext i; simp [(bitsEquiv q₂).symm_apply_apply]
    · funext r; simp [(bitsEquiv q₂).symm_apply_apply]
  right_inv y := by
    apply (bitsEquiv q₂).symm.injective; funext j; simp only [Equiv.symm_apply_apply]
    cases h : e.symm j with
    | inl i => have hj : e (.inl i) = j := ((Equiv.symm_apply_eq e).mp h).symm; simp [hj]
    | inr r => have hj : e (.inr r) = j := ((Equiv.symm_apply_eq e).mp h).symm; simp [hj]
/-- Single lifted gate acts on `Fin q₁` and leaves untouched wires `R` unchanged. -/
theorem gateMatrix_liftGate {q₁ q₂ : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (e : Fin q₁ ⊕ R ≃ Fin q₂) (g : QuantumGate q₁) (y₁ x₁ : Fin (2 ^ q₁)) (y₂ x₂ : R → Bool) :
    gateMatrix (liftGate (fun i => e (.inl i)) (fun _ _ h => Sum.inl.inj (e.injective h)) g)
    (basisEquiv e (y₁, y₂)) (basisEquiv e (x₁, x₂)) = if y₂ = x₂ then gateMatrix g y₁ x₁ else 0 := by
  let ι := fun i : Fin q₁ => e (.inl i)
  have hbit : ∀ (z₁ : Fin (2 ^ q₁)) (z₂ : R → Bool) (i : Fin q₁),
      (bitsEquiv q₂).symm (basisEquiv e (z₁, z₂)) (ι i) = (bitsEquiv q₁).symm z₁ i := fun _ _ _ => by
    dsimp [basisEquiv, ι]; simp
  have hupd : ∀ (t : Fin q₁) (b : Bool), Function.update ((bitsEquiv q₂).symm (basisEquiv e (x₁, x₂))) (ι t) b =
      (bitsEquiv q₂).symm (basisEquiv e (bitsEquiv q₁ (Function.update ((bitsEquiv q₁).symm x₁) t b), x₂)) :=
    fun t b => funext fun j => by
      dsimp [basisEquiv]; simp only [Equiv.symm_apply_apply]; by_cases hj : j = ι t
      · subst hj; simp [ι, Function.update]
      · have hnt : e.symm j ≠ .inl t := fun h => hj (by simpa [ι] using ((Equiv.symm_apply_eq e).mp h))
        cases h : e.symm j with
        | inl i =>
            rw [Function.update_of_ne hj, h]; simp [Function.update, show i ≠ t from fun hi => hnt (by rw [h, hi])]
        | inr _ => rw [Function.update_of_ne hj, h]
  have hsp : ∀ (z₁ : Fin (2 ^ q₁)) (c : ℂ), (if basisEquiv e (z₁, x₂) = basisEquiv e (y₁, y₂) then c else 0) =
      if y₂ = x₂ then (if z₁ = y₁ then c else 0) else 0 := fun z₁ c => by
    by_cases hy2 : y₂ = x₂
    · subst hy2; by_cases hz1 : z₁ = y₁
      · simp [hz1]
      · simp [hz1, show basisEquiv e (z₁, y₂) ≠ basisEquiv e (y₁, y₂) from
          fun h => hz1 (congrArg Prod.fst ((basisEquiv e).injective h))]
    · simp [hy2, show basisEquiv e (z₁, x₂) ≠ basisEquiv e (y₁, y₂) from
        fun h => hy2 (congrArg Prod.snd ((basisEquiv e).injective h)).symm]
  cases g with
  | gateX t =>
      dsimp only [liftGate, gateMatrix]
      rw [show flipBit q₂ (ι t) (basisEquiv e (x₁, x₂)) = basisEquiv e (flipBit q₁ t x₁, x₂) from
        (bitsEquiv q₂).symm.injective (by
          rw [bitsEquiv_symm_flipBit, hbit, hupd, ← bitsEquiv_symm_flipBit, Equiv.apply_symm_apply])]; exact hsp _ _
  | gateZ t =>
      have ht : (basisEquiv e (x₁, x₂)).val.testBit (ι t).val = x₁.val.testBit t.val := hbit x₁ x₂ t
      dsimp only [liftGate, gateMatrix]; rw [ht]; exact hsp _ _
  | gateCNOT c t _ =>
      dsimp only [liftGate, gateMatrix]
      rw [show cnotPerm (ι c) (ι t) (basisEquiv e (x₁, x₂)) = basisEquiv e (cnotPerm c t x₁, x₂) from
        (bitsEquiv q₂).symm.injective (by rw [bitsEquiv_symm_cnotPerm, hbit x₁ x₂ c, hbit x₁ x₂ t, hupd,
          ← bitsEquiv_symm_cnotPerm, Equiv.apply_symm_apply])]; exact hsp _ _
  | gateCCX c₁ c₂ t _ _ =>
      dsimp only [liftGate, gateMatrix]
      rw [show ccxPerm (ι c₁) (ι c₂) (ι t) (basisEquiv e (x₁, x₂)) = basisEquiv e (ccxPerm c₁ c₂ t x₁, x₂) from
        (bitsEquiv q₂).symm.injective (by rw [bitsEquiv_symm_ccxPerm, hbit x₁ x₂ c₁, hbit x₁ x₂ c₂, hbit x₁ x₂ t, hupd,
          ← bitsEquiv_symm_ccxPerm, Equiv.apply_symm_apply])]; exact hsp _ _
  | gateH t =>
      have ht : ∀ z₁ z₂, (basisEquiv e (z₁, z₂)).val.testBit (ι t).val = z₁.val.testBit t.val := fun z₁ z₂ =>
        hbit z₁ z₂ t
      dsimp only [liftGate, gateMatrix]
      rw [show setBit q₂ (ι t) ((basisEquiv e (y₁, y₂)).val.testBit (ι t).val) (basisEquiv e (x₁, x₂)) =
          basisEquiv e (setBit q₁ t (y₁.val.testBit t.val) x₁, x₂) from
        (bitsEquiv q₂).symm.injective (by
          rw [bitsEquiv_symm_setBit, ht y₁ y₂, hupd, ← bitsEquiv_symm_setBit, Equiv.apply_symm_apply]),
        ht x₁ x₂, ht y₁ y₂]
      by_cases hy2 : y₂ = x₂
      · subst hy2; rw [hsp (setBit q₁ t (y₁.val.testBit t.val) x₁)]; simp only [↓reduceIte, mul_ite, mul_zero]
      · simp [hy2, show basisEquiv e (setBit q₁ t (y₁.val.testBit t.val) x₁, x₂) ≠ basisEquiv e (y₁, y₂) from
          fun h => hy2 (congrArg Prod.snd ((basisEquiv e).injective h)).symm]
/-- Lifted circuit acts as `(circuitMatrix C) ⊗ I_R` under `basisEquiv e`. -/
theorem circuitMatrix_liftCircuit {q₁ q₂ : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (e : Fin q₁ ⊕ R ≃ Fin q₂) (C : List (QuantumGate q₁)) (y₁ x₁ : Fin (2 ^ q₁)) (y₂ x₂ : R → Bool) :
    circuitMatrix (liftCircuit (fun i => e (.inl i)) (fun _ _ h => Sum.inl.inj (e.injective h)) C)
    (basisEquiv e (y₁, y₂)) (basisEquiv e (x₁, x₂)) = if y₂ = x₂ then circuitMatrix C y₁ x₁ else 0 := by
  induction C generalizing y₁ x₁ y₂ x₂ with
  | nil =>
      simp only [liftCircuit, List.map_nil, circuitMatrix, Matrix.one_apply]; by_cases hy2 : y₂ = x₂
      · subst hy2; by_cases hy1 : y₁ = x₁
        · simp [hy1]
        · simp [hy1, show basisEquiv e (y₁, y₂) ≠ basisEquiv e (x₁, y₂) from
            fun h => hy1 (congrArg Prod.fst ((basisEquiv e).injective h))]
      · simp [hy2, show basisEquiv e (y₁, y₂) ≠ basisEquiv e (x₁, x₂) from
          fun h => hy2 (congrArg Prod.snd ((basisEquiv e).injective h))]
  | cons g rest ih =>
      simp only [liftCircuit, List.map_cons]; rw [circuitMatrix, Matrix.mul_apply, circuitMatrix, Matrix.mul_apply]
      rw [← Equiv.sum_comp (basisEquiv e), Fintype.sum_prod_type]
      rw [Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ =>
        show circuitMatrix (List.map (liftGate (fun i => e (.inl i)) (fun _ _ h => Sum.inl.inj (e.injective h))) rest)
            (basisEquiv e (y₁, y₂)) (basisEquiv e (k₁, k₂)) *
          gateMatrix (liftGate (fun i => e (.inl i)) (fun _ _ h => Sum.inl.inj (e.injective h)) g)
            (basisEquiv e (k₁, k₂)) (basisEquiv e (x₁, x₂)) =
          if k₂ = x₂ ∧ y₂ = x₂ then circuitMatrix rest y₁ k₁ * gateMatrix g k₁ x₁ else 0 by
            change circuitMatrix (liftCircuit (fun i => e (.inl i)) (fun _ _ h => Sum.inl.inj (e.injective h)) rest)
              _ _ * _ = _
            rw [ih y₁ k₁ y₂ k₂, gateMatrix_liftGate]; split_ifs <;> simp_all]
      by_cases hy2 : y₂ = x₂ <;> simp [hy2]
/-- Boolean gate predicate selecting purely classical reversible gates (`{X, CNOT, CCX}`). -/
def isClassicalGate {q : ℕ} : QuantumGate q → Bool
  | .gateX _ => true
  | .gateCNOT _ _ _ => true
  | .gateCCX _ _ _ _ _ => true
  | _ => false
/-- Bit-vector state update for a classical reversible gate `{X, CNOT, CCX}`. -/
def evalPermBits {q : ℕ} : QuantumGate q → (Fin q → Bool) → (Fin q → Bool)
  | .gateX t, f => Function.update f t (!(f t))
  | .gateCNOT c t _, f => Function.update f t (f t ^^ f c)
  | .gateCCX c₁ c₂ t _ _, f => Function.update f t (f t ^^ (f c₁ && f c₂))
  | _, f => f
/-- Sequential evaluation of a list of classical gates on bit assignments `Fin q → Bool`. -/
def evalPermCircuit {q : ℕ} (G : List (QuantumGate q)) (f : Fin q → Bool) : Fin q → Bool :=
  G.foldl (fun acc g => evalPermBits g acc) f
/-- For any purely classical gate list `G`, `circuitMatrix G` is the exact `{0, 1}` permutation matrix of
`evalPermCircuit G` under `bitsEquiv q`. -/
theorem circuitMatrix_classical {q : ℕ} (G : List (QuantumGate q))
    (hG : ∀ g ∈ G, isClassicalGate g = true) (y x : Fin (2 ^ q)) : circuitMatrix G y x =
    if bitsEquiv q (evalPermCircuit G ((bitsEquiv q).symm x)) = y then 1 else 0 := by
  induction G generalizing x with
  | nil => simp [circuitMatrix, evalPermCircuit, Matrix.one_apply, eq_comm]
  | cons g rest ih =>
      have hg : isClassicalGate g = true := hG g (by simp)
      have hrest : ∀ g' ∈ rest, isClassicalGate g' = true := fun g' hg' => hG g' (by simp [hg'])
      have hmat_g : ∀ k : Fin (2 ^ q), gateMatrix g k x =
          if bitsEquiv q (evalPermBits g ((bitsEquiv q).symm x)) = k then 1 else 0 := by
        intro k
        cases g with
        | gateX t => simp [gateMatrix, evalPermBits, ← bitsEquiv_symm_flipBit]
        | gateCNOT c t hne => simp [gateMatrix, evalPermBits, ← bitsEquiv_symm_cnotPerm]
        | gateCCX c₁ c₂ t h₁ h₂ => simp [gateMatrix, evalPermBits, ← bitsEquiv_symm_ccxPerm]
        | gateZ t => simp [isClassicalGate] at hg
        | gateH t => simp [isClassicalGate] at hg
      rw [circuitMatrix, Matrix.mul_apply]; let x1 := bitsEquiv q (evalPermBits g ((bitsEquiv q).symm x))
      have hsum : ∑ k : Fin (2 ^ q), circuitMatrix rest y k * gateMatrix g k x = circuitMatrix rest y x1 := by
        rw [Finset.sum_eq_single x1]
        · simp [hmat_g x1, x1]
        · intro k _ hk; simp [hmat_g k, x1, hk.symm]
        · intro hx1; exact absurd (Finset.mem_univ _) hx1
      rw [hsum, ih hrest x1]; dsimp only [evalPermCircuit, x1]; rw [Equiv.symm_apply_apply]; rfl
/-- Every classical gate in `{X, CNOT, CCX}` is self-inverse under `evalPermBits`. -/
theorem evalPermBits_invol {q : ℕ} {g : QuantumGate q} (hg : isClassicalGate g = true)
    (f : Fin q → Bool) : evalPermBits g (evalPermBits g f) = f := by
  cases g with
  | gateX t => funext j; by_cases hj : j = t <;> simp [evalPermBits, hj]
  | gateCNOT c t hne =>
      funext j; have hc : (Function.update f t (f t ^^ f c)) c = f c := by simp [hne]
      by_cases hj : j = t
      · subst hj; simp [evalPermBits, hc]
      · simp [evalPermBits, hj]
  | gateCCX c₁ c₂ t h₁ h₂ =>
      funext j; have h1 : (Function.update f t (f t ^^ (f c₁ && f c₂))) c₁ = f c₁ := by simp [h₁]
      have h2 : (Function.update f t (f t ^^ (f c₁ && f c₂))) c₂ = f c₂ := by simp [h₂]
      by_cases hj : j = t
      · subst hj; simp [evalPermBits, h1, h2]
      · simp [evalPermBits, hj]
  | gateZ _ => simp [isClassicalGate] at hg
  | gateH _ => simp [isClassicalGate] at hg
/-- `evalPermCircuit` splits over list concatenation. -/
@[simp] theorem evalPermCircuit_append {q : ℕ} (G₁ G₂ : List (QuantumGate q)) (f : Fin q → Bool) :
    evalPermCircuit (G₁ ++ G₂) f = evalPermCircuit G₂ (evalPermCircuit G₁ f) := List.foldl_append
/-- Reversing a classical gate list exactly inverts `evalPermCircuit`. -/
theorem evalPermCircuit_reverse {q : ℕ} (G : List (QuantumGate q))
    (hG : ∀ g ∈ G, isClassicalGate g = true) (f : Fin q → Bool) :
    evalPermCircuit G.reverse (evalPermCircuit G f) = f := by
  induction G generalizing f with
  | nil => rfl
  | cons g rest ih =>
      have hg : isClassicalGate g = true := hG g (by simp)
      have hrest : ∀ g' ∈ rest, isClassicalGate g' = true := fun g' hg' => hG g' (by simp [hg'])
      simp only [List.reverse_cons, evalPermCircuit_append]
      change evalPermCircuit [g] (evalPermCircuit rest.reverse (evalPermCircuit rest (evalPermBits g f))) = f
      rw [ih hrest]; simp [evalPermCircuit, evalPermBits_invol hg]
/-- Canonical 2-qubit Bell-pair preparation circuit `[H 0, CNOT 0 1]`. -/
def bellPairGate : List (QuantumGate 2) := [.gateH ⟨0, by omega⟩, .gateCNOT ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide)]
/-- Exact Bell-pair amplitudes from `|00⟩`: `(1 / √2) (|00⟩ + |11⟩)`. -/
theorem circuitMatrix_bellPairGate (y : Fin (2 ^ 2)) : circuitMatrix bellPairGate y 0 =
    if y.val.testBit 0 = y.val.testBit 1 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0 := by
  rw [bellPairGate, circuitMatrix, circuitMatrix, circuitMatrix, Matrix.one_mul, Matrix.mul_apply]
  rw [show (Finset.univ : Finset (Fin (2 ^ 2))) = {0, 1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  fin_cases y <;> (dsimp [gateMatrix, flipBit, setBit, cnotPerm]; simp [one_div, Nat.testBit_zero, Nat.testBit_succ])
/-- Every gate in `wordPrepareGatesAux offset w` is classical (`X` only). -/
theorem wordPrepareGatesAux_classical {q : ℕ} (offset : ℕ) (w : List Bool) :
    ∀ g ∈ wordPrepareGatesAux (q := q) offset w, isClassicalGate g = true := by
  induction w generalizing offset with
  | nil => intro g hg; simp [wordPrepareGatesAux] at hg
  | cons b rest ih =>
      intro g hg; dsimp [wordPrepareGatesAux] at hg; split_ifs at hg
      · rcases List.mem_cons.mp hg with rfl | hg'
        · rfl
        · exact ih (offset + 1) g hg'
      · exact ih (offset + 1) g hg
      · exact ih (offset + 1) g hg
/-- Exact bit-update semantics of `wordPrepareGatesAux offset w` when `offset + w.length ≤ q`. -/
theorem evalPermCircuit_wordPrepareGatesAux {q : ℕ} : ∀ (offset : ℕ) (w : List Bool), offset + w.length ≤ q →
      ∀ (f : Fin q → Bool) (j : Fin q), evalPermCircuit (wordPrepareGatesAux (q := q) offset w) f j =
          if h : offset ≤ j.val ∧ j.val < offset + w.length then f j ^^ w[j.val - offset] else f j
  | offset, [], hw, f, j => by simp [wordPrepareGatesAux, evalPermCircuit]
  | offset, b :: rest, hw, f, j => by
      have hoff : offset < q := by simp at hw; omega
      have hrest : offset + 1 + rest.length ≤ q := by simp at hw; omega
      have ih := evalPermCircuit_wordPrepareGatesAux (offset + 1) rest hrest; dsimp [wordPrepareGatesAux]
      simp only [hoff, ↓reduceDIte]
      have hstep : ∀ (b₀ : Bool) (g : Fin q → Bool), evalPermCircuit (if b₀ then QuantumGate.gateX ⟨offset, hoff⟩ ::
          wordPrepareGatesAux (offset + 1) rest else wordPrepareGatesAux (offset + 1) rest) g =
          evalPermCircuit (wordPrepareGatesAux (offset + 1) rest)
          (Function.update g ⟨offset, hoff⟩ (g ⟨offset, hoff⟩ ^^ b₀)) := by
        intro b₀ g; cases b₀
        · simp [evalPermCircuit]
        · simp [evalPermCircuit, evalPermBits]
      rw [hstep, ih]; by_cases hjo : j.val = offset
      · have hj_eq : j = ⟨offset, hoff⟩ := Fin.ext hjo; subst hj_eq; simp [Function.update_self, hjo]
      · have hj_ne : j ≠ ⟨offset, hoff⟩ := Fin.val_ne_iff.mp hjo; rw [Function.update_of_ne hj_ne]
        split_ifs with h1 h2 h3
        · congr 1; have hk : j.val - offset = (j.val - (offset + 1)) + 1 := by omega
          simp_rw [hk]; rfl
        · omega
        · omega
        · rfl
/-- Predicate asserting a gate is classical and neither reads nor writes wire `w₀`. -/
def avoidsWire {q : ℕ} (w₀ : Fin q) : QuantumGate q → Prop
  | .gateX t => t ≠ w₀
  | .gateCNOT c t _ => c ≠ w₀ ∧ t ≠ w₀
  | .gateCCX c₁ c₂ t _ _ => c₁ ≠ w₀ ∧ c₂ ≠ w₀ ∧ t ≠ w₀
  | _ => False
/-- Any list of gates avoiding wire `w₀` commutes with updating `w₀`. -/
theorem evalPermCircuit_update_of_avoids {q : ℕ} (w₀ : Fin q) (G : List (QuantumGate q))
    (hG : ∀ g ∈ G, avoidsWire w₀ g) (f : Fin q → Bool) (b : Bool) :
    evalPermCircuit G (Function.update f w₀ b) = Function.update (evalPermCircuit G f) w₀ b := by
  have hbit : ∀ (g : QuantumGate q), avoidsWire w₀ g → ∀ h : Fin q → Bool,
      evalPermBits g (Function.update h w₀ b) = Function.update (evalPermBits g h) w₀ b := by
    intro g hg h
    cases g with
    | gateX t => dsimp [avoidsWire] at hg; dsimp [evalPermBits]; rw [Function.update_of_ne hg, Function.update_comm hg]
    | gateCNOT c t _ =>
        rcases hg with ⟨hc, ht⟩; dsimp [evalPermBits]
        rw [Function.update_of_ne ht, Function.update_of_ne hc, Function.update_comm ht]
    | gateCCX c₁ c₂ t _ _ =>
        rcases hg with ⟨hc1, hc2, ht⟩; dsimp [evalPermBits]
        rw [Function.update_of_ne ht, Function.update_of_ne hc1, Function.update_of_ne hc2, Function.update_comm ht]
    | gateZ _ => exact False.elim hg
    | gateH _ => exact False.elim hg
  induction G generalizing f with
  | nil => rfl
  | cons g rest ih =>
      have hg : avoidsWire w₀ g := hG g (by simp)
      have hrest : ∀ g' ∈ rest, avoidsWire w₀ g' := fun g' hg' => hG g' (by simp [hg'])
      change evalPermCircuit rest (evalPermBits g (Function.update f w₀ b)) =
        Function.update (evalPermCircuit rest (evalPermBits g f)) w₀ b
      rw [hbit g hg f]; exact ih hrest (evalPermBits g f)
/-! ### Reversible Majority Gadget -/
/-- Total wire count of the reversible one-hot DP majority gadget on `K` input bits: `K` inputs + `(K + 1)^2` DP grid
bits + `1` target bit. -/
def majTotal (K : ℕ) : ℕ := K + (K + 1) * (K + 1) + 1
/-- Wire index for input bit `r < K`. -/
def majInWire (K : ℕ) (r : Fin K) : Fin (majTotal K) := ⟨r.val, by dsimp [majTotal]; omega⟩
/-- Wire index for one-hot DP grid bit `(r, j)` (`r, j ≤ K`). -/
def majGridWire (K : ℕ) (r j : Fin (K + 1)) : Fin (majTotal K) :=
  ⟨K + (r.val * (K + 1) + j.val), by
    dsimp [majTotal]
    have h1 : r.val * (K + 1) + j.val < (K + 1) * (K + 1) := by
      have : r.val * (K + 1) + j.val + 1 ≤ r.val * (K + 1) + (K + 1) := by omega
      have hmul : (r.val + 1) * (K + 1) ≤ (K + 1) * (K + 1) := Nat.mul_le_mul_right (K + 1) r.isLt; nlinarith
    omega⟩
/-- Wire index for target accumulator bit of `majCircuit`. -/
def majTargetWire (K : ℕ) : Fin (majTotal K) := ⟨K + (K + 1) * (K + 1), by dsimp [majTotal]; omega⟩
private lemma evalPerm_x_ccx_x {q : ℕ} {p u dst : Fin q} (hup : p ≠ u) (hpu : p ≠ dst) (hu : u ≠ dst)
    (f : Fin q → Bool) (hdst : f dst = false) :
    evalPermCircuit [.gateX u, .gateCCX p u dst hpu hu, .gateX u] f = Function.update f dst (f p && !(f u)) := by
  funext w; dsimp [evalPermCircuit, List.foldl, evalPermBits]
  by_cases hw : w = dst
  · subst hw; simp [Function.update_apply, hu, hu.symm, hpu, hup, hdst]
  · by_cases hwu : w = u
    · subst hwu; simp [Function.update_apply, hu.symm, hw]
    · simp [Function.update_apply, hw, hwu]
private lemma majIn_ne_majGrid (K : ℕ) (r : Fin K) (a b : Fin (K + 1)) : majInWire K r ≠ majGridWire K a b := by
  intro h; have := congrArg Fin.val h; dsimp [majInWire, majGridWire] at this; omega
private lemma majGrid_inj (K : ℕ) {a₁ b₁ a₂ b₂ : Fin (K + 1)}
    (h : majGridWire K a₁ b₁ = majGridWire K a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hv := congrArg Fin.val h; dsimp [majGridWire] at hv
  have heq : a₁.val * (K + 1) + b₁.val = a₂.val * (K + 1) + b₂.val := by omega
  have ha : a₁.val = a₂.val := by
    have hd : ∀ (a b : Fin (K + 1)), (a.val * (K + 1) + b.val) / (K + 1) = a.val := fun a b => by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt b.isLt]; omega
    rw [← hd a₁ b₁, heq, hd a₂ b₂]
  exact ⟨Fin.ext ha, Fin.ext (by rw [ha] at heq; omega)⟩
private lemma majGrid_ne_target (K : ℕ) (a b : Fin (K + 1)) : majGridWire K a b ≠ majTargetWire K := fun h => by
  have hv := congrArg Fin.val h; dsimp [majGridWire, majTargetWire] at hv
  have hm := Nat.mul_le_mul_right (K + 1) (Nat.succ_le_of_lt a.isLt); rw [Nat.succ_mul] at hm; have := b.isLt; omega
private lemma majIn_ne_target (K : ℕ) (r : Fin K) : majInWire K r ≠ majTargetWire K := fun h => by
  have := congrArg Fin.val h; dsimp [majInWire, majTargetWire] at this; omega
private def majStepZeroGate (K : ℕ) (r : Fin K) : List (QuantumGate (majTotal K)) :=
  let o := majInWire K r; let r0 : Fin (K + 1) := ⟨r.val, by omega⟩; let r1 : Fin (K + 1) := ⟨r.val + 1, by omega⟩
  [.gateX o, .gateCCX (majGridWire K r0 0) o (majGridWire K r1 0)
    (fun h => by have := congrArg Fin.val (majGrid_inj K h).1; dsimp [r0, r1] at this; omega)
    (majIn_ne_majGrid K r r1 0), .gateX o]
private def majStepSuccGate (K : ℕ) (r : Fin K) (j : ℕ) (hj : j < r.val + 1) : List (QuantumGate (majTotal K)) :=
  let o := majInWire K r; let r0 : Fin (K + 1) := ⟨r.val, by omega⟩; let r1 : Fin (K + 1) := ⟨r.val + 1, by omega⟩
  let j0 : Fin (K + 1) := ⟨j, by omega⟩; let j1 : Fin (K + 1) := ⟨j + 1, by omega⟩
  have h01 : majGridWire K r0 j0 ≠ majGridWire K r1 j1 := fun h => by
    have := congrArg Fin.val (majGrid_inj K h).1; dsimp [r0, r1] at this; omega
  have h11 : majGridWire K r0 j1 ≠ majGridWire K r1 j1 := fun h => by
    have := congrArg Fin.val (majGrid_inj K h).1; dsimp [r0, r1] at this; omega
  [.gateCCX (majGridWire K r0 j0) o (majGridWire K r1 j1) h01 (majIn_ne_majGrid K r r1 j1),
   .gateX o, .gateCCX (majGridWire K r0 j1) o (majGridWire K r1 j1) h11 (majIn_ne_majGrid K r r1 j1), .gateX o]
private def majRowAux (K : ℕ) (r : Fin K) : (m : ℕ) → m ≤ r.val + 1 → List (QuantumGate (majTotal K))
  | 0, _ => majStepZeroGate K r | m + 1, _ => majRowAux K r m (by omega) ++ majStepSuccGate K r m (by omega)
/-- Reversible step `r` computing row `r + 1` of the one-hot popcount DP grid. -/
def majStepGates (K : ℕ) (r : Fin K) : List (QuantumGate (majTotal K)) := majRowAux K r (r.val + 1) (le_refl _)
/-- Forward DP grid computation over steps `0 .. s - 1`. -/
def majGridFwdAux (K : ℕ) : (s : ℕ) → s ≤ K → List (QuantumGate (majTotal K))
  | 0, _ => [.gateX (majGridWire K 0 0)] | s + 1, hs => majGridFwdAux K s (by omega) ++ majStepGates K ⟨s, hs⟩
private def majSelectAux (K k : ℕ) : (m : ℕ) → m ≤ K + 1 → List (QuantumGate (majTotal K))
  | 0, _ => []
  | m + 1, _ => majSelectAux K k m (by omega) ++
      if k + 1 ≤ m then [.gateCNOT (majGridWire K ⟨K, by omega⟩ ⟨m, by omega⟩) (majTargetWire K)
        (majGrid_ne_target K _ _)] else []
/-- Output XOR gates collecting `k + 1 ≤ popcount` from row `K` into `target`. -/
def majSelectGates (K k : ℕ) : List (QuantumGate (majTotal K)) := majSelectAux K k (K + 1) (le_refl _)
/-- Full ancilla-clean reversible majority circuit on `majTotal K` wires (`{X, CNOT, CCX}` only): computes `target :=
target ^^ decide (k + 1 ≤ popcount(input))` while leaving `input` unchanged and uncomputing all `(K + 1)^2` DP grid
ancillas cleanly back to their input values. -/
def majCircuit (K k : ℕ) : List (QuantumGate (majTotal K)) :=
  let fwd := majGridFwdAux K K (le_refl K); fwd ++ majSelectGates K k ++ fwd.reverse
/-- Helper: count of true bits among input wires `0 .. s - 1`. -/
def majPrefixPop (K : ℕ) (inp : Fin K → Bool) (s : ℕ) : ℕ :=
  (Finset.univ.filter fun r : Fin K => r.val < s ∧ inp r = true).card
private lemma majPrefixPop_le (K : ℕ) (inp : Fin K → Bool) (s : ℕ) : majPrefixPop K inp s ≤ s := by
  calc (Finset.univ.filter fun r : Fin K => r.val < s ∧ inp r = true).card
      ≤ ((Finset.univ.filter fun r : Fin K => r.val < s).image Fin.val).card := by
        rw [Finset.card_image_of_injective _ Fin.val_injective]; exact Finset.card_le_card fun _ hr => by simp_all
    _ ≤ (Finset.range s).card := Finset.card_le_card (Finset.image_subset_iff.mpr fun _ ha => by simp_all)
    _ = s := Finset.card_range s
private lemma majPrefixPop_succ (K : ℕ) (inp : Fin K → Bool) (r : Fin K) :
    majPrefixPop K inp (r.val + 1) = majPrefixPop K inp r.val + (if inp r then 1 else 0) := by
  dsimp [majPrefixPop]; by_cases hfo : inp r = true
  · rw [show (Finset.univ.filter fun i : Fin K => i.val < r.val + 1 ∧ inp i = true) =
        insert r (Finset.univ.filter fun i : Fin K => i.val < r.val ∧ inp i = true) by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      exact ⟨fun ⟨hi, hfi⟩ => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi)).elim (fun h => Or.inr ⟨h, hfi⟩) Or.inl,
        fun | Or.inl h => ⟨by omega, Fin.ext h ▸ hfo⟩ | Or.inr ⟨h, hfi⟩ => ⟨by omega, hfi⟩⟩,
      Finset.card_insert_of_notMem (by simp), hfo]; simp
  · rw [show (Finset.univ.filter fun i : Fin K => i.val < r.val + 1 ∧ inp i = true) =
        Finset.univ.filter fun i : Fin K => i.val < r.val ∧ inp i = true by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hi, hfi⟩ => ⟨by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | h; exact h; exact absurd (Fin.ext h ▸ hfi) hfo, hfi⟩,
        fun ⟨hi, hfi⟩ => ⟨by omega, hfi⟩⟩, Bool.eq_false_iff.mpr hfo]; simp
private lemma majCircuit_props_aux (K k : ℕ) :
    (∀ (s : ℕ) (hs : s ≤ K), (∀ g ∈ majGridFwdAux K s hs, isClassicalGate g = true ∧ avoidsWire (majTargetWire K) g) ∧
    (majGridFwdAux K s hs).length ≤ 1 + s * (3 + 4 * K)) ∧
    (∀ (m : ℕ) (hm : m ≤ K + 1), (∀ g ∈ majSelectAux K k m hm, isClassicalGate g = true) ∧
    (majSelectAux K k m hm).length ≤ m) := by
  have hrow : ∀ (r : Fin K) (m : ℕ) (hm : m ≤ r.val + 1),
      (∀ g ∈ majRowAux K r m hm, isClassicalGate g = true ∧ avoidsWire (majTargetWire K) g) ∧
      (majRowAux K r m hm).length = 3 + 4 * m := fun r m => by
    induction m with
    | zero =>
        intro _; refine ⟨fun g hg => ?_, by simp [majRowAux, majStepZeroGate]⟩
        simp only [majRowAux, majStepZeroGate, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;>
          exact ⟨rfl, by first | exact majIn_ne_target K r | exact ⟨majGrid_ne_target K _ _, majIn_ne_target K r,
            majGrid_ne_target K _ _⟩⟩
    | succ m ih =>
        intro hm; rcases ih (by omega) with ⟨ih1, ih2⟩
        refine ⟨fun g hg => ?_, by simp [majRowAux, majStepSuccGate, ih2]; ring⟩
        rcases List.mem_append.mp (by dsimp [majRowAux] at hg; exact hg) with h1 | h2
        · exact ih1 g h1
        · simp only [majStepSuccGate, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl | rfl | rfl <;>
            exact ⟨rfl, by first | exact majIn_ne_target K r | exact ⟨majGrid_ne_target K _ _, majIn_ne_target K r,
              majGrid_ne_target K _ _⟩⟩
  refine ⟨fun s => ?_, fun m => ?_⟩
  · induction s with
    | zero =>
        intro _; refine ⟨fun g hg => ?_, by simp [majGridFwdAux]⟩
        obtain rfl := List.mem_singleton.mp hg; exact ⟨rfl, majGrid_ne_target K 0 0⟩
    | succ s ih =>
        intro hs; rcases ih (by omega) with ⟨ih1, ih2⟩; rcases hrow ⟨s, hs⟩ (s + 1) (le_refl _) with ⟨hr1, hr2⟩
        refine ⟨fun g hg => (List.mem_append.mp hg).elim (ih1 g) (hr1 g), ?_⟩
        simp only [majGridFwdAux, List.length_append, majStepGates, hr2]
        exact (Nat.add_le_add ih2 (by omega : 3 + 4 * (s + 1) ≤ 3 + 4 * K)).trans_eq (by ring)
  · induction m with
    | zero => intro _; exact ⟨by simp [majSelectAux], by simp [majSelectAux]⟩
    | succ m ih =>
        intro _; rcases ih (by omega) with ⟨ih1, ih2⟩
        refine ⟨fun g hg => ?_, by dsimp [majSelectAux]; split_ifs <;> simp <;> omega⟩
        rcases List.mem_append.mp (by dsimp [majSelectAux] at hg; exact hg) with h1 | h2
        · exact ih1 g h1
        · split_ifs at h2 <;> simp_all [isClassicalGate]
/-- Every gate in `majCircuit K k` is classical (`{X, CNOT, CCX}`). -/
theorem majCircuit_classical (K k : ℕ) : ∀ g ∈ majCircuit K k, isClassicalGate g = true := fun g hg => by
  have aux := majCircuit_props_aux K k; simp only [majCircuit, List.mem_append, List.mem_reverse] at hg
  rcases hg with (h1 | h2) | h3
  · exact ((aux.1 K (le_refl K)).1 g h1).1
  · exact (aux.2 (K + 1) (le_refl _)).1 g h2
  · exact ((aux.1 K (le_refl K)).1 g h3).1
/-- Polynomial gate-count bound for `majCircuit K k`. -/
theorem majCircuit_length (K k : ℕ) : (majCircuit K k).length ≤ 10 * (K + 1) ^ 2 + (K + 1) := by
  have aux := majCircuit_props_aux K k
  dsimp [majCircuit, majSelectGates]; rw [List.length_append, List.length_append, List.length_reverse]
  nlinarith [(aux.1 K (le_refl K)).2, (aux.2 (K + 1) (le_refl _)).2]
private lemma majRowAux_spec (K : ℕ) (r : Fin K) (f : Fin (majTotal K) → Bool)
    (hrow : ∀ j : Fin (K + 1), f (majGridWire K ⟨r.val, by omega⟩ j) =
    decide (j.val = majPrefixPop K (fun i => f (majInWire K i)) r.val))
    (hzero : ∀ j : Fin (K + 1), f (majGridWire K ⟨r.val + 1, by omega⟩ j) = false) : ∀ (m : ℕ) (hm : m ≤ r.val + 1),
      let f' := evalPermCircuit (majRowAux K r m hm) f
      (∀ w, (∀ j : Fin (K + 1), j.val ≤ m → w ≠ majGridWire K ⟨r.val + 1, by omega⟩ j) → f' w = f w) ∧
      (∀ j : Fin (K + 1), j.val ≤ m → f' (majGridWire K ⟨r.val + 1, by omega⟩ j) =
        decide (j.val = majPrefixPop K (fun i => f (majInWire K i)) (r.val + 1))) := by
  let o := majInWire K r; let r0 : Fin (K + 1) := ⟨r.val, by omega⟩; let r1 : Fin (K + 1) := ⟨r.val + 1, by omega⟩
  let inp : Fin K → Bool := fun i => f (majInWire K i)
  intro m hm; induction m with
  | zero =>
      have hstep0 : evalPermCircuit (majRowAux K r 0 hm) f =
          Function.update f (majGridWire K r1 0) (f (majGridWire K r0 0) && !(f o)) :=
        evalPerm_x_ccx_x (majIn_ne_majGrid K r r0 0).symm _ _ f (hzero 0)
      refine ⟨fun w hw => by rw [hstep0, Function.update_of_ne (hw 0 (Nat.zero_le 0))], fun j hj => ?_⟩
      obtain rfl : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      rw [hstep0, Function.update_self, hrow 0, majPrefixPop_succ K inp r]; cases h : f o <;> simp [inp, o, r0, h]; rfl
  | succ m ih =>
      rcases ih (by omega) with ⟨ih_pres, ih_vals⟩; let f1 := evalPermCircuit (majRowAux K r m (by omega)) f
      let j0 : Fin (K + 1) := ⟨m, by omega⟩; let j1 : Fin (K + 1) := ⟨m + 1, by omega⟩
      have hj1_zero : f1 (majGridWire K r1 j1) = false :=
        (ih_pres _ fun j _ heq => by have := congrArg Fin.val (majGrid_inj K heq).2; simp [j1] at this; omega).trans
          (hzero j1)
      have hne_01 : majGridWire K r0 j0 ≠ majGridWire K r1 j1 := fun ha => by
        have := congrArg Fin.val (majGrid_inj K ha).1; simp [r0, r1] at this
      have hne_11 : majGridWire K r0 j1 ≠ majGridWire K r1 j1 := fun ha => by
        have := congrArg Fin.val (majGrid_inj K ha).1; simp [r0, r1] at this
      have hne_r : majInWire K r ≠ majGridWire K r1 j1 := majIn_ne_majGrid K r r1 j1
      have hstep1 : evalPermCircuit (majStepSuccGate K r m (by omega)) f1 = Function.update f1 (majGridWire K r1 j1)
          ((f1 (majGridWire K r0 j0) && f1 o) ^^ (f1 (majGridWire K r0 j1) && !(f1 o))) := by
        dsimp [majStepSuccGate, evalPermCircuit, List.foldl, evalPermBits]
        dsimp only [r0, r1, j0, j1, o] at hj1_zero hne_01 hne_11 hne_r ⊢; funext w
        by_cases hw : w = majGridWire K ⟨r.val + 1, by omega⟩ ⟨m + 1, by omega⟩
        · subst hw; simp [Function.update_apply, hne_01, hne_11, hne_r, hne_r.symm,
            (majIn_ne_majGrid K r _ _).symm, majIn_ne_majGrid K r _ _, hj1_zero]
        · by_cases hwo : w = majInWire K r
          · subst hwo; simp [Function.update_apply, hne_r, hw]
          · simp [Function.update_apply, hw, hwo]
      have hf1_o : f1 o = f o := ih_pres o fun j _ => majIn_ne_majGrid K r _ j
      have hf1_r0 : ∀ j', f1 (majGridWire K r0 j') = f (majGridWire K r0 j') := fun j' => ih_pres _ fun j _ heq => by
        have := congrArg Fin.val (majGrid_inj K heq).1; dsimp [r0, r1] at this; omega
      have hf1_eq : evalPermCircuit (majRowAux K r (m + 1) hm) f =
          evalPermCircuit (majStepSuccGate K r m (by omega)) f1 := by dsimp [majRowAux]; rw [evalPermCircuit_append]
      rw [hf1_eq, hstep1]
      refine ⟨fun w hw => (Function.update_of_ne (hw j1 (le_refl _)) _ _).trans (ih_pres w fun j hj => hw j (by omega)),
        fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le hj with hlt | heq
      · rw [Function.update_of_ne (fun he => (show j ≠ j1 from fun h => by subst h; dsimp [j1] at hlt; omega)
          (majGrid_inj K he).2)]; exact ih_vals j (by omega)
      · obtain rfl : j = j1 := Fin.ext heq
        rw [Function.update_self, hf1_o, hf1_r0 j0, hf1_r0 j1, hrow j0, hrow j1, majPrefixPop_succ K inp r]
        cases ho : f o <;> simp [inp, o, r0, j0, j1, ho]
private lemma majGridFwd_spec (K : ℕ) (f : Fin (majTotal K) → Bool)
    (hf_grid : ∀ a b : Fin (K + 1), f (majGridWire K a b) = false) : ∀ (s : ℕ) (hs : s ≤ K),
      let f' := evalPermCircuit (majGridFwdAux K s hs) f
      (∀ i : Fin K, f' (majInWire K i) = f (majInWire K i)) ∧ f' (majTargetWire K) = f (majTargetWire K) ∧
      (∀ a b : Fin (K + 1), s < a.val → f' (majGridWire K a b) = false) ∧
      (∀ j : Fin (K + 1), f' (majGridWire K ⟨s, by omega⟩ j) =
        decide (j.val = majPrefixPop K (fun i => f (majInWire K i)) s)) := by
  intro s hs; induction s with
  | zero =>
      have h0 : evalPermCircuit (majGridFwdAux K 0 hs) f = Function.update f (majGridWire K 0 0) true := by
        dsimp [majGridFwdAux, evalPermCircuit, List.foldl, evalPermBits]; simp [hf_grid 0 0]
      refine ⟨fun i => by rw [h0, Function.update_of_ne (majIn_ne_majGrid K i 0 0)],
        by rw [h0, Function.update_of_ne (majGrid_ne_target K 0 0).symm],
        fun a b ha => by rw [h0, Function.update_of_ne (fun heq => by
          have := congrArg Fin.val (majGrid_inj K heq).1; simp only [Fin.val_zero] at this; omega)]; exact hf_grid a b,
        fun j => ?_⟩
      rw [show majPrefixPop K (fun i => f (majInWire K i)) 0 = 0 by dsimp [majPrefixPop]; simp, h0]
      by_cases hj : j = 0
      · subst hj; simp [Function.update, Fin.ext_iff]
      · rw [Function.update_of_ne (fun heq => hj (majGrid_inj K heq).2), hf_grid]; simp [hj]
  | succ s ih =>
      rcases ih (by omega) with ⟨ih_in, ih_tgt, ih_zero, ih_row⟩
      let f1 := evalPermCircuit (majGridFwdAux K s (by omega)) f
      have hrow1 := majRowAux_spec K ⟨s, hs⟩ f1 (fun j => by dsimp only [f1]; rw [ih_row j]; simp [majPrefixPop, ih_in])
        (fun j => ih_zero ⟨s + 1, by omega⟩ j (Nat.lt_succ_self s)) (s + 1) (le_refl _)
      rw [show evalPermCircuit (majGridFwdAux K (s + 1) hs) f = evalPermCircuit (majStepGates K ⟨s, hs⟩) f1 by
        dsimp [majGridFwdAux]; rw [evalPermCircuit_append]]; dsimp only [majStepGates]
      refine ⟨fun i => (hrow1.1 _ fun j _ => majIn_ne_majGrid K i ⟨s + 1, by omega⟩ j).trans (ih_in i),
        (hrow1.1 _ fun j _ => (majGrid_ne_target K ⟨s + 1, by omega⟩ j).symm).trans ih_tgt,
        fun a b ha => (hrow1.1 _ fun j _ heq => by
          have := congrArg Fin.val (majGrid_inj K heq).1; simp at this; omega).trans (ih_zero a b (by omega)),
        fun j => ?_⟩
      by_cases hj : j.val ≤ s + 1
      · rw [hrow1.2 j hj]; dsimp only [f1]; simp [majPrefixPop, ih_in]
      · have hpop_le := majPrefixPop_le K (fun i => f (majInWire K i)) (s + 1)
        rw [hrow1.1 _ fun _ _ heq => by have := congrArg Fin.val (majGrid_inj K heq).2; omega]
        dsimp only [f1]; rw [ih_zero ⟨s + 1, by omega⟩ j (Nat.lt_succ_self s)]
        simp only [Bool.false_eq, decide_eq_false_iff_not]; omega
private lemma majSelectAux_spec (K k : ℕ) (pop : ℕ) (hpop : pop ≤ K) (f : Fin (majTotal K) → Bool)
    (hrow : ∀ j : Fin (K + 1), f (majGridWire K ⟨K, by omega⟩ j) = decide (j.val = pop)) : ∀ (m : ℕ) (hm : m ≤ K + 1),
      let f' := evalPermCircuit (majSelectAux K k m hm) f
      (∀ w, w ≠ majTargetWire K → f' w = f w) ∧
      f' (majTargetWire K) = (f (majTargetWire K) ^^ decide (k + 1 ≤ pop ∧ pop < m)) := by
  intro m hm; induction m with
  | zero => exact ⟨fun _ _ => rfl, by simp [majSelectAux, evalPermCircuit]⟩
  | succ m ih =>
      rcases ih (by omega) with ⟨ih_pres, ih_tgt⟩; dsimp [majSelectAux]; rw [evalPermCircuit_append]
      let f1 := evalPermCircuit (majSelectAux K k m (by omega)) f; by_cases hkm : k + 1 ≤ m
      · simp only [hkm, ↓reduceIte]
        have hstep : evalPermCircuit [.gateCNOT (majGridWire K ⟨K, by omega⟩ ⟨m, by omega⟩) (majTargetWire K)
              (majGrid_ne_target K _ _)] f1 =
            Function.update f1 (majTargetWire K)
              (f1 (majTargetWire K) ^^ f1 (majGridWire K ⟨K, by omega⟩ ⟨m, by omega⟩)) := rfl
        rw [hstep]
        have hgw : f1 (majGridWire K ⟨K, by omega⟩ ⟨m, by omega⟩) = decide (m = pop) :=
          (ih_pres _ (majGrid_ne_target K _ _)).trans (hrow ⟨m, by omega⟩)
        refine ⟨fun w hw => (Function.update_of_ne hw _ _).trans (ih_pres w hw), ?_⟩
        rw [Function.update_self, hgw]; dsimp only [f1]; rw [ih_tgt]; by_cases hmp : m = pop
        · subst hmp; simp [hkm, Nat.lt_succ_self, Nat.lt_irrefl]
        · rw [decide_eq_false hmp, Bool.xor_false]
          exact congrArg (f (majTargetWire K) ^^ ·) (decide_eq_decide.mpr (by omega))
      · simp only [hkm, ↓reduceIte]
        exact ⟨ih_pres, ih_tgt.trans (congrArg (f (majTargetWire K) ^^ ·) (decide_eq_decide.mpr (by omega)))⟩
/-- **Exact Semantics of `majCircuit K k` (`majCircuit_spec`):** with `grid = 0`, preserves inputs, restores grid wires
to `false`, and XORs `decide (k + 1 ≤ popcount(input))` into `majTargetWire K`. -/
theorem majCircuit_spec (K k : ℕ) (f : Fin (majTotal K) → Bool)
    (hf_grid : ∀ a b : Fin (K + 1), f (majGridWire K a b) = false) :
    let inp : Fin K → Bool := fun r => f (majInWire K r); let f' := evalPermCircuit (majCircuit K k) f
    (∀ r : Fin K, f' (majInWire K r) = inp r) ∧ (∀ a b : Fin (K + 1), f' (majGridWire K a b) = false) ∧
    f' (majTargetWire K) = (f (majTargetWire K) ^^
      decide (k + 1 ≤ (Finset.univ.filter fun r : Fin K => inp r = true).card)) := by
  let fwd := majGridFwdAux K K (le_refl K); let f1 := evalPermCircuit fwd f
  have h1 := majGridFwd_spec K f hf_grid K (le_refl K)
  have hpop_eq : majPrefixPop K (fun r => f (majInWire K r)) K =
      (Finset.univ.filter fun r : Fin K => f (majInWire K r) = true).card := by
    dsimp [majPrefixPop]; congr 1; ext r; simp [r.isLt]
  have h2 := majSelectAux_spec K k _ (majPrefixPop_le K _ K) f1 (fun j => h1.2.2.2 j) (K + 1) (le_refl _)
  let flipTgt := decide (k + 1 ≤ (Finset.univ.filter fun r : Fin K => f (majInWire K r) = true).card)
  have haux := (majCircuit_props_aux K k).1 K (le_refl K)
  have hf2_eq : evalPermCircuit (majSelectGates K k) f1 =
      Function.update f1 (majTargetWire K) (f (majTargetWire K) ^^ flipTgt) := funext fun w => by
    by_cases hw : w = majTargetWire K
    · subst hw; dsimp [majSelectGates]; rw [h2.2, show f1 (majTargetWire K) = f (majTargetWire K) from h1.2.1,
        Function.update_self]
      have hpop_lt := Nat.lt_succ_of_le (majPrefixPop_le K (fun r => f (majInWire K r)) K)
      congr 2; exact propext ⟨fun ⟨ha, _⟩ => by rwa [← hpop_eq], fun ha => ⟨by rwa [hpop_eq], hpop_lt⟩⟩
    · rw [Function.update_of_ne hw]; exact h2.1 w hw
  have hf_eq : evalPermCircuit (majCircuit K k) f =
      Function.update f (majTargetWire K) (f (majTargetWire K) ^^ flipTgt) := by
    dsimp [majCircuit]; rw [evalPermCircuit_append, evalPermCircuit_append]
    change evalPermCircuit fwd.reverse (evalPermCircuit (majSelectGates K k) f1) = _
    rw [hf2_eq, ← evalPermCircuit_update_of_avoids _ fwd (fun g hg => (haux.1 g hg).2) f _]
    exact evalPermCircuit_reverse fwd (fun g hg => (haux.1 g hg).1) _
  rw [hf_eq]; exact ⟨fun r => Function.update_of_ne (majIn_ne_target K r) _ f,
    fun a b => (Function.update_of_ne (majGrid_ne_target K a b) _ f).trans (hf_grid a b), Function.update_self _ _ f⟩
/-- Reversible `N`-bit all-zero check onto wire `N + N`: flips target wire `2 * N` iff all `N` input wires `0 .. N - 1`
equal `false`, restoring all `N` scratch wires `N .. 2 * N - 1`. -/
def allZeroFwdAux (N : ℕ) : (m : ℕ) → m ≤ N → List (QuantumGate (N + N + 1))
  | 0, _ => []
  | 1, _ => [.gateX ⟨0, by omega⟩, .gateCNOT ⟨0, by omega⟩ ⟨N, by omega⟩
      (Fin.ext_iff.not.mpr (by dsimp; omega)), .gateX ⟨0, by omega⟩]
  | m + 2, _ =>
      let um : Fin (N + N + 1) := ⟨m + 1, by omega⟩; let pPrev : Fin (N + N + 1) := ⟨N + m, by omega⟩
      let pCur : Fin (N + N + 1) := ⟨N + m + 1, by omega⟩
      allZeroFwdAux N (m + 1) (by omega) ++ [.gateX um,
        .gateCCX pPrev um pCur (Fin.ext_iff.not.mpr (by dsimp [pPrev, pCur]; omega))
          (Fin.ext_iff.not.mpr (by dsimp [um, pCur]; omega)), .gateX um]
/-- Full ancilla-clean reversible `allZeroCircuit N` on `N + N + 1` wires: XOR-accumulates `decide (∀ i < N, f i =
false)` onto wire `2 * N` while preserving inputs `0 .. N - 1` and zeroed scratch wires. -/
def allZeroCircuit (N : ℕ) : List (QuantumGate (N + N + 1)) := if _ : N = 0 then [.gateX ⟨0, by omega⟩]
  else let fwd := allZeroFwdAux N N (le_refl N); fwd ++ [.gateCNOT ⟨N + (N - 1), by omega⟩ ⟨N + N, by omega⟩
         (Fin.ext_iff.not.mpr (by dsimp; omega))] ++ fwd.reverse
private lemma allZeroFwd_props (N : ℕ) : ∀ (m : ℕ) (hm : m ≤ N),
    (∀ g ∈ allZeroFwdAux N m hm, isClassicalGate g = true ∧ avoidsWire ⟨N + N, by omega⟩ g) ∧
    (allZeroFwdAux N m hm).length ≤ 3 * m := fun m => by
  induction m with
  | zero => intro _; exact ⟨by simp [allZeroFwdAux], by simp [allZeroFwdAux]⟩
  | succ m ih =>
      intro hm; cases m with
      | zero =>
          refine ⟨fun g hg => ?_, by simp [allZeroFwdAux]⟩
          simp only [allZeroFwdAux, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl <;> refine ⟨rfl, ?_⟩ <;> simp [avoidsWire, Fin.ext_iff] <;> omega
      | succ m =>
          rcases ih (by omega) with ⟨ih1, ih2⟩
          refine ⟨fun g hg => ?_, by simp [allZeroFwdAux]; omega⟩
          rcases List.mem_append.mp (by dsimp [allZeroFwdAux] at hg; exact hg) with h1 | h2
          · exact ih1 g h1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl | rfl <;> refine ⟨rfl, ?_⟩ <;> simp [avoidsWire, Fin.ext_iff] <;> omega
private lemma allZeroFwd_spec (N : ℕ) (f : Fin (N + N + 1) → Bool)
    (hf_scr : ∀ (j : ℕ) (hj : j < N), f ⟨N + j, by omega⟩ = false) : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N),
      let f' := evalPermCircuit (allZeroFwdAux N m hmN) f
      (∀ w : Fin (N + N + 1), (w.val < N ∨ N + m ≤ w.val) → f' w = f w) ∧
      f' ⟨N + (m - 1), by omega⟩ = decide (∀ i : Fin N, i.val < m → f ⟨i.val, by omega⟩ = false) := by
  intro m hm1 hmN; induction m with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero =>
          have h0N : (0 : Fin (N + N + 1)) ≠ ⟨N, by omega⟩ := Fin.ext_iff.not.mpr (by dsimp; omega)
          have hz0 : f ⟨N, by omega⟩ = false := by simpa using hf_scr 0 (by omega)
          have hstep : evalPermCircuit (allZeroFwdAux N 1 hmN) f =
              Function.update f ⟨N, by omega⟩ (!(f ⟨0, by omega⟩)) := by
            funext w; dsimp [allZeroFwdAux, evalPermCircuit, List.foldl, evalPermBits]
            by_cases hw : w = ⟨N, by omega⟩
            · subst hw; simp [Function.update_apply, h0N, h0N.symm, hz0]
            · by_cases hw0 : w = 0 <;> simp [Function.update_apply, hw, hw0, h0N, h0N.symm]
          rw [hstep]; refine ⟨fun w hw => Function.update_of_ne
            (fun h => by have := congrArg Fin.val h; simp at this; omega) _ f, ?_⟩
          rw [show (⟨N + (0 + 1 - 1), by omega⟩ : Fin (N + N + 1)) = ⟨N, by omega⟩ from Fin.ext rfl,
            Function.update_self]
          have hall : (∀ i : Fin N, i.val < 1 → f ⟨i.val, by omega⟩ = false) ↔ f ⟨0, by omega⟩ = false :=
            ⟨fun h => h ⟨0, by omega⟩ (by dsimp; omega), fun h i hi => by simpa [show i.val = 0 by omega] using h⟩
          cases h0 : f ⟨0, by omega⟩
          · rw [decide_eq_true (hall.mpr h0)]; rfl
          · rw [decide_eq_false (fun hc => by have := hall.mp hc; rw [h0] at this; cases this)]; rfl
      | succ m =>
          rcases ih (by omega) (by omega) with ⟨ih_pres, ih_val⟩
          let f1 := evalPermCircuit (allZeroFwdAux N (m + 1) (by omega)) f
          have hstep := evalPerm_x_ccx_x (p := (⟨N + m, by omega⟩ : Fin (N + N + 1)))
            (u := ⟨m + 1, by omega⟩) (dst := ⟨N + m + 1, by omega⟩)
            (Fin.ext_iff.not.mpr (by dsimp; omega)) (Fin.ext_iff.not.mpr (by dsimp; omega))
            (Fin.ext_iff.not.mpr (by dsimp; omega)) f1
            ((ih_pres _ (Or.inr (by dsimp; omega))).trans (hf_scr (m + 1) (by omega)))
          have hfeq : evalPermCircuit (allZeroFwdAux N (m + 2) hmN) f =
              Function.update f1 ⟨N + m + 1, by omega⟩ (f1 ⟨N + m, by omega⟩ && !(f1 ⟨m + 1, by omega⟩)) := by
            dsimp [allZeroFwdAux]; rw [evalPermCircuit_append]; exact hstep
          rw [hfeq]; refine ⟨fun w hw => (Function.update_of_ne
              (fun h => by have := congrArg Fin.val h; simp at this; omega) _ _).trans
            (ih_pres w (hw.elim Or.inl (fun h => Or.inr (by omega)))), ?_⟩
          rw [show (⟨N + (m + 1 + 1 - 1), by omega⟩ : Fin (N + N + 1)) = ⟨N + m + 1, by omega⟩
              from Fin.ext (by dsimp; omega), Function.update_self, show f1 ⟨N + m, by omega⟩ = _ from ih_val,
            show f1 ⟨m + 1, by omega⟩ = f ⟨m + 1, by omega⟩ from ih_pres _ (Or.inl (by dsimp; omega))]
          have hall : (∀ i : Fin N, i.val < m + 2 → f ⟨i.val, by omega⟩ = false) ↔
              ((∀ i : Fin N, i.val < m + 1 → f ⟨i.val, by omega⟩ = false) ∧ f ⟨m + 1, by omega⟩ = false) :=
            ⟨fun h => ⟨fun i hi => h i (by omega), h ⟨m + 1, by omega⟩ (by dsimp; omega)⟩,
             fun ⟨h1, h2⟩ i hi => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi)).elim (h1 i)
               (fun h => by simpa [h] using h2)⟩
          cases hfm : f ⟨m + 1, by omega⟩
          · simp only [Bool.not_false, Bool.and_true, decide_eq_decide]; exact (hall.trans (and_iff_left hfm)).symm
          · simp only [Bool.not_true, Bool.and_false]
            rw [decide_eq_false (fun hc => by have := (hall.mp hc).2; rw [hfm] at this; cases this)]
/-- **Exact Semantics of `allZeroCircuit N` (`allZeroCircuit_spec_any`):** for all `N : ℕ` with zeroed scratch bits `N
.. 2N-1`, flips wire `2N` iff all inputs `0 .. N-1` are `false` (length `≤ 6N+1`). -/
theorem allZeroCircuit_spec_any (N : ℕ) : (∀ g ∈ allZeroCircuit N, isClassicalGate g = true) ∧
    (allZeroCircuit N).length ≤ 6 * N + 1 ∧ ∀ (f : Fin (N + N + 1) → Bool),
    (∀ (j : ℕ) (hj : j < N), f ⟨N + j, by omega⟩ = false) →
      let f' := evalPermCircuit (allZeroCircuit N) f
      (∀ (i : ℕ) (hi : i < N), f' ⟨i, by omega⟩ = f ⟨i, by omega⟩) ∧
      (∀ (j : ℕ) (hj : j < N), f' ⟨N + j, by omega⟩ = false) ∧
      f' ⟨N + N, by omega⟩ = (f ⟨N + N, by omega⟩ ^^ decide (∀ i : Fin N, f ⟨i.val, by omega⟩ = false)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨fun g hg => by simp only [allZeroCircuit, ↓reduceDIte, List.mem_singleton] at hg; subst hg; rfl,
      by simp [allZeroCircuit], fun f _ => ⟨fun _ hi => by omega, fun _ hj => by omega, ?_⟩⟩
    simp [allZeroCircuit, evalPermCircuit, evalPermBits]
  · have hne0 : N ≠ 0 := by omega
    have hpr := allZeroFwd_props N N (le_refl N)
    refine ⟨fun g hg => by
        simp only [allZeroCircuit, hne0, ↓reduceDIte, List.mem_append, List.mem_singleton, List.mem_reverse] at hg
        rcases hg with (h1 | rfl) | h3 <;> [exact (hpr.1 g h1).1; rfl; exact (hpr.1 g h3).1],
      by simp only [allZeroCircuit, hne0, ↓reduceDIte, List.length_append, List.length_reverse,
           List.length_singleton]; have := hpr.2; omega, fun f hf_scr => ?_⟩
    simp only [allZeroCircuit, hne0, ↓reduceDIte, evalPermCircuit_append]
    let fwd := allZeroFwdAux N N (le_refl N); let f1 := evalPermCircuit fwd f
    have hfwd := allZeroFwd_spec N f hf_scr N hN (le_refl N)
    have hf2 : evalPermCircuit [.gateCNOT ⟨N + (N - 1), by omega⟩ ⟨N + N, by omega⟩
        (Fin.ext_iff.not.mpr (by dsimp; omega))] f1 = Function.update f1 ⟨N + N, by omega⟩
        (f ⟨N + N, by omega⟩ ^^ decide (∀ i : Fin N, f ⟨i.val, by omega⟩ = false)) := by
      change Function.update f1 ⟨N + N, by omega⟩ (f1 ⟨N + N, by omega⟩ ^^ f1 ⟨N + (N - 1), by omega⟩) = _
      rw [show f1 ⟨N + N, by omega⟩ = f ⟨N + N, by omega⟩ from hfwd.1 _ (Or.inr (by dsimp; omega)),
        show f1 ⟨N + (N - 1), by omega⟩ = _ from hfwd.2]
      congr 3; exact propext ⟨fun h i => h i i.isLt, fun h i _ => h i⟩
    rw [hf2, ← evalPermCircuit_update_of_avoids ⟨N + N, by omega⟩ fwd (fun g hg => (hpr.1 g hg).2) f _,
      evalPermCircuit_reverse fwd (fun g hg => (hpr.1 g hg).1) _]
    exact ⟨fun i hi => Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega) _ f,
      fun j hj => (Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega) _ f).trans
        (hf_scr j hj), Function.update_self _ _ _⟩
/-! ### Parallel Tensor-Slice Compilation, Bell Pairs, Hadamard Layers, & Word Loading -/
/-- Lift slice `r : Fin K` of a `K`-copy block via `e : Fin K × Fin q₁ ⊕ R ≃ Fin q₂`. -/
def sliceWire {K q₁ q₂ : ℕ} {R : Type*} (e : Fin K × Fin q₁ ⊕ R ≃ Fin q₂) (r : Fin K) (i : Fin q₁) : Fin q₂ :=
  e (.inl (r, i))
/-- Wire injection `sliceWire e r` is injective. -/
theorem sliceWire_inj {K q₁ q₂ : ℕ} {R : Type*} (e : Fin K × Fin q₁ ⊕ R ≃ Fin q₂)
    (r : Fin K) : Function.Injective (sliceWire e r) := fun _ _ h =>
  (Prod.ext_iff.mp (Sum.inl.inj (e.injective h))).2
/-- Basis bijection `(Fin K → Fin (2 ^ q₁)) × (R → Bool) ≃ Fin (2 ^ q₂)` induced by wire layout `e : Fin K × Fin q₁ ⊕ R
≃ Fin q₂`. -/
def prodSliceEquiv {K q₁ q₂ : ℕ} {R : Type*} (e : Fin K × Fin q₁ ⊕ R ≃ Fin q₂) :
    (Fin K → Fin (2 ^ q₁)) × (R → Bool) ≃ Fin (2 ^ q₂) where
  toFun p := bitsEquiv q₂ fun j =>
    match e.symm j with
    | .inl (r, i) => (bitsEquiv q₁).symm (p.1 r) i
    | .inr w => p.2 w
  invFun y := (fun r => bitsEquiv q₁ fun i => (bitsEquiv q₂).symm y (e (.inl (r, i))),
     fun w => (bitsEquiv q₂).symm y (e (.inr w)))
  left_inv p := by
    rcases p with ⟨x, g⟩; refine Prod.ext (funext fun r => ?_) (funext fun w => ?_)
    · apply (bitsEquiv q₁).symm.injective; funext i; simp [Equiv.symm_apply_apply]
    · simp [Equiv.symm_apply_apply]
  right_inv y := by
    apply (bitsEquiv q₂).symm.injective; funext j; simp only [Equiv.symm_apply_apply]
    cases h : e.symm j with
    | inl p => have hj := ((Equiv.symm_apply_eq e).mp h).symm; simp [hj]
    | inr w => have hj := ((Equiv.symm_apply_eq e).mp h).symm; simp [hj]
/-- Prefix of `k ≤ K` sequential slice-lifted circuits `C r` over disjoint wire slices. -/
def tensorSliceStep {K q₁ q₂ : ℕ} {R : Type*} (e : Fin K × Fin q₁ ⊕ R ≃ Fin q₂)
    (C : Fin K → List (QuantumGate q₁)) : (k : ℕ) → k ≤ K → List (QuantumGate q₂)
  | 0, _ => []
  | k + 1, hk => tensorSliceStep e C k (by omega) ++
        liftCircuit (sliceWire e ⟨k, hk⟩) (sliceWire_inj e ⟨k, hk⟩) (C ⟨k, hk⟩)
/-- Full parallel tensor-slice circuit across all `r : Fin K`. -/
def tensorSliceCircuit {K q₁ q₂ : ℕ} {R : Type*} (e : Fin K × Fin q₁ ⊕ R ≃ Fin q₂)
    (C : Fin K → List (QuantumGate q₁)) : List (QuantumGate q₂) := tensorSliceStep e C K (le_refl K)
/-- Gate-count bound for `tensorSliceStep`. -/
theorem tensorSliceStep_length {K q₁ q₂ : ℕ} {R : Type*} (e : Fin K × Fin q₁ ⊕ R ≃ Fin q₂)
    (C : Fin K → List (QuantumGate q₁)) {B : ℕ} (hB : ∀ r, (C r).length ≤ B) :
    ∀ (k : ℕ) (hk : k ≤ K), (tensorSliceStep e C k hk).length ≤ k * B
  | 0, _ => by simp [tensorSliceStep]
  | k + 1, hk => by
      have ih := tensorSliceStep_length e C hB k (by omega)
      simp only [tensorSliceStep, List.length_append, liftCircuit, List.length_map]; have hcur := hB ⟨k, hk⟩
      have hmul : (k + 1) * B = k * B + B := by ring
      omega
/-- Gate-count bound for `tensorSliceCircuit`. -/
theorem tensorSliceCircuit_length {K q₁ q₂ : ℕ} {R : Type*} (e : Fin K × Fin q₁ ⊕ R ≃ Fin q₂)
    (C : Fin K → List (QuantumGate q₁)) {B : ℕ} (hB : ∀ r, (C r).length ≤ B) :
    (tensorSliceCircuit e C).length ≤ K * B := tensorSliceStep_length e C hB K (le_refl K)
private def sliceDecomp {K q₁ q₂ : ℕ} {R : Type*} (e : Fin K × Fin q₁ ⊕ R ≃ Fin q₂)
    (r₀ : Fin K) : Fin q₁ ⊕ ({ s : Fin K // s ≠ r₀ } × Fin q₁ ⊕ R) ≃ Fin q₂ where
  toFun | .inl i => e (.inl (r₀, i)) | .inr (.inl p) => e (.inl (p.1.1, p.2)) | .inr (.inr w) => e (.inr w)
  invFun j := match e.symm j with
    | .inl (s, i) => if hs : s = r₀ then .inl i else .inr (.inl (⟨s, hs⟩, i)) | .inr w => .inr (.inr w)
  left_inv | .inl _ => by simp | .inr (.inl p) => by simp [p.1.2] | .inr (.inr _) => by simp
  right_inv j := by
    cases h : e.symm j with
    | inl p =>
        rcases p with ⟨s, i⟩; dsimp only; rw [h]; dsimp only
        split_ifs with hs <;> [subst hs; skip] <;> exact ((Equiv.symm_apply_eq e).mp h).symm
    | inr w => dsimp only; rw [h]; exact ((Equiv.symm_apply_eq e).mp h).symm
private lemma prodSliceEquiv_eq_basisEquiv {K q₁ q₂ : ℕ} {R : Type*}
    (e : Fin K × Fin q₁ ⊕ R ≃ Fin q₂) (r₀ : Fin K) (x : Fin K → Fin (2 ^ q₁)) (g : R → Bool) :
    prodSliceEquiv e (x, g) = basisEquiv (sliceDecomp e r₀)
    (x r₀, Sum.elim (fun p : { s : Fin K // s ≠ r₀ } × Fin q₁ => (bitsEquiv q₁).symm (x p.1.1) p.2) g) := by
  apply (bitsEquiv q₂).symm.injective; funext j
  simp only [prodSliceEquiv, basisEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  cases h : e.symm j with
  | inl p =>
      rw [show (sliceDecomp e r₀).symm j =
        if hs : p.1 = r₀ then .inl p.2 else .inr (.inl (⟨p.1, hs⟩, p.2)) from by simp [sliceDecomp, h]]
      dsimp only; split_ifs with hs <;> [subst hs; skip] <;> rfl
  | inr w => rw [show (sliceDecomp e r₀).symm j = .inr (.inr w) from by simp [sliceDecomp, h]]; rfl
private lemma tensorSliceStep_matrix {K q₁ q₂ : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (e : Fin K × Fin q₁ ⊕ R ≃ Fin q₂) (C : Fin K → List (QuantumGate q₁)) :
    ∀ (k : ℕ) (hk : k ≤ K) (y x : Fin K → Fin (2 ^ q₁)) (gy gx : R → Bool),
    circuitMatrix (tensorSliceStep e C k hk) (prodSliceEquiv e (y, gy)) (prodSliceEquiv e (x, gx)) =
    (if gy = gx then (1 : ℂ) else 0) *
    ∏ r : Fin K, if r.val < k then circuitMatrix (C r) (y r) (x r) else if y r = x r then 1 else 0
  | 0, _, y, x, gy, gx => by
      simp only [tensorSliceStep, circuitMatrix, Matrix.one_apply, Nat.not_lt_zero, ↓reduceIte]
      by_cases hgyx : gy = gx
      · subst hgyx; by_cases hyx : y = x
        · subst hyx; simp
        · obtain ⟨r₀, hr₀⟩ : ∃ r : Fin K, y r ≠ x r := by by_contra h; push Not at h; exact hyx (funext h)
          simp only [show prodSliceEquiv e (y, gy) ≠ prodSliceEquiv e (x, gy) from
            fun h => hyx (congrArg Prod.fst ((prodSliceEquiv e).injective h)), ↓reduceIte, one_mul]
          exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])).symm
      · simp [hgyx, show prodSliceEquiv e (y, gy) ≠ prodSliceEquiv e (x, gx) from
          fun h => hgyx (congrArg Prod.snd ((prodSliceEquiv e).injective h))]
  | k + 1, hk, y, x, gy, gx => by
      classical
      let r₀ : Fin K := ⟨k, hk⟩; have ih := tensorSliceStep_matrix e C k (by omega)
      rw [tensorSliceStep, circuitMatrix_append, Matrix.mul_apply,
        ← Equiv.sum_comp (basisEquiv (sliceDecomp e r₀)), Fintype.sum_prod_type]
      let restY : ({ s : Fin K // s ≠ r₀ } × Fin q₁ ⊕ R) → Bool :=
        Sum.elim (fun p => (bitsEquiv q₁).symm (y p.1.1) p.2) gy
      have hterm : ∀ z₁ z₂, circuitMatrix (liftCircuit (sliceWire e r₀) (sliceWire_inj e r₀) (C r₀))
              (prodSliceEquiv e (y, gy)) (basisEquiv (sliceDecomp e r₀) (z₁, z₂)) *
            circuitMatrix (tensorSliceStep e C k (by omega))
              (basisEquiv (sliceDecomp e r₀) (z₁, z₂)) (prodSliceEquiv e (x, gx)) =
          if z₂ = restY then circuitMatrix (C r₀) (y r₀) z₁ * circuitMatrix (tensorSliceStep e C k (by omega))
            (prodSliceEquiv e (Function.update y r₀ z₁, gy)) (prodSliceEquiv e (x, gx)) else 0 := fun z₁ z₂ => by
        rw [prodSliceEquiv_eq_basisEquiv e r₀ y gy]
        change circuitMatrix (liftCircuit (fun i => sliceDecomp e r₀ (.inl i))
          (fun _ _ h => Sum.inl.inj ((sliceDecomp e r₀).injective h)) (C r₀)) _ _ * _ = _
        rw [circuitMatrix_liftCircuit (sliceDecomp e r₀) (C r₀) (y r₀) z₁ restY z₂]; by_cases hz₂ : z₂ = restY
        · subst hz₂
          rw [show basisEquiv (sliceDecomp e r₀) (z₁, restY) = prodSliceEquiv e (Function.update y r₀ z₁, gy) by
            rw [prodSliceEquiv_eq_basisEquiv e r₀ (Function.update y r₀ z₁) gy]; congr 1
            simp only [Function.update_self, Prod.mk.injEq, true_and]
            funext u; cases u with | inl p => simp [restY, Function.update_of_ne p.1.2] | inr _ => rfl]; simp
        · simp [hz₂, Ne.symm hz₂]
      rw [Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => hterm z₁ z₂]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hcol : ∀ z₁ : Fin (2 ^ q₁), circuitMatrix (C r₀) (y r₀) z₁ * circuitMatrix (tensorSliceStep e C k (by omega))
              (prodSliceEquiv e (Function.update y r₀ z₁, gy)) (prodSliceEquiv e (x, gx)) =
          if z₁ = x r₀ then circuitMatrix (C r₀) (y r₀) (x r₀) * ((if gy = gx then (1 : ℂ) else 0) *
            ∏ r ∈ Finset.univ.erase r₀,
              if r.val < k then circuitMatrix (C r) (y r) (x r) else if y r = x r then 1 else 0)
          else 0 := fun z₁ => by
        rw [ih (Function.update y r₀ z₁) x gy gx, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
        simp only [show ¬ r₀.val < k by dsimp [r₀]; omega, ↓reduceIte, Function.update_self]
        rw [Finset.prod_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]]
        by_cases hz₁ : z₁ = x r₀
        · subst hz₁; simp [mul_comm, mul_left_comm, mul_assoc]
        · simp [hz₁]
      rw [Finset.sum_congr rfl fun z₁ _ => hcol z₁, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun r : Fin K => if r.val < k + 1 then circuitMatrix (C r) (y r) (x r) else if y r = x r then 1 else 0)
        (Finset.mem_univ r₀)]
      simp only [show r₀.val < k + 1 by dsimp [r₀]; omega, ↓reduceIte]
      rw [Finset.prod_congr rfl fun r hr => show
          (if r.val < k + 1 then circuitMatrix (C r) (y r) (x r) else if y r = x r then 1 else 0) =
          (if r.val < k then circuitMatrix (C r) (y r) (x r) else if y r = x r then 1 else 0) by
        have hne : r.val ≠ r₀.val := Fin.val_ne_of_ne (Finset.mem_erase.mp hr).1
        by_cases hlt : r.val < k
        · simp [hlt, show r.val < k + 1 by omega]
        · simp [hlt, show ¬ r.val < k + 1 by dsimp [r₀] at hne; omega]]; ring
/-- **Exact Parallel Matrix Factorization (`tensorSliceCircuit_matrix`):** Running `tensorSliceCircuit e C` applies `∏
r, circuitMatrix (C r)` to the `K` disjoint `q₁`-qubit slices while leaving all spectator wires `R` untouched. -/
theorem tensorSliceCircuit_matrix {K q₁ q₂ : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (e : Fin K × Fin q₁ ⊕ R ≃ Fin q₂) (C : Fin K → List (QuantumGate q₁))
    (y x : Fin K → Fin (2 ^ q₁)) (gy gx : R → Bool) :
    circuitMatrix (tensorSliceCircuit e C) (prodSliceEquiv e (y, gy)) (prodSliceEquiv e (x, gx)) =
    (if gy = gx then (1 : ℂ) else 0) * ∏ r : Fin K, circuitMatrix (C r) (y r) (x r) :=
  (tensorSliceStep_matrix e C K (le_refl K) y x gy gx).trans <| by
    congr 1; exact Finset.prod_congr rfl fun r _ => by simp [r.isLt]
/-! ### Feynman Composition, Lifted Classical Circuits, & Hadamard-Sandwich Gadgets -/
/-- Sequential composition of Feynman path evaluation `evalCircuitPath`. -/
theorem evalCircuitPath_append {q : ℕ} (C₁ C₂ : List (QuantumGate q)) :
    ∀ (s : ℤ) (st : Fin (2 ^ q)) (coins : List Bool), evalCircuitPath (C₁ ++ C₂) s st coins =
        let p₁ := evalCircuitPath C₁ s st coins
        evalCircuitPath C₂ p₁.1 p₁.2 (coins.drop (hadamardCount C₁)) := by
  induction C₁ with
  | nil => intro s st coins; simp [evalCircuitPath, hadamardCount]
  | cons g rest ih =>
      intro s st coins; cases g with
      | gateX _ | gateZ _ | gateCNOT _ _ _ | gateCCX _ _ _ _ _ =>
          simpa [evalCircuitPath, hadamardCount] using ih _ _ coins
      | gateH _ =>
          cases coins with
          | nil => simpa [evalCircuitPath, hadamardCount] using ih _ _ []
          | cons b cs => simp only [List.cons_append, evalCircuitPath, hadamardCount, ih, List.drop_succ_cons]
/-- `wordPrepareGatesAux` has zero Hadamard gates and tracks `evalPermCircuit` identically. -/
theorem evalCircuitPath_wordPrepare {q : ℕ} :
    ∀ (off : ℕ) (w : List Bool) (_ : off + w.length ≤ q) (st : Fin (2 ^ q)) (coins : List Bool),
      hadamardCount (wordPrepareGatesAux (q := q) off w) = 0 ∧
      evalCircuitPath (wordPrepareGatesAux (q := q) off w) 1 st coins =
        (1, bitsEquiv q (evalPermCircuit (wordPrepareGatesAux (q := q) off w) ((bitsEquiv q).symm st)))
  | _, [], _, _, _ => by simp [wordPrepareGatesAux, hadamardCount, evalCircuitPath, evalPermCircuit]
  | off, false :: rest, hle, st, coins => by
      simpa [wordPrepareGatesAux] using
        evalCircuitPath_wordPrepare (off + 1) rest (by simp at hle; omega) st coins
  | off, true :: rest, hle, st, coins => by
      have hlt : off < q := by simp at hle; omega
      have ih := evalCircuitPath_wordPrepare (off + 1) rest (by simp at hle; omega)
        (flipBit q ⟨off, hlt⟩ st) coins
      refine ⟨by simpa [wordPrepareGatesAux, hlt, hadamardCount] using ih.1, ?_⟩
      simp only [wordPrepareGatesAux, hlt, ↓reduceDIte, ↓reduceIte, evalCircuitPath, ih.2,
        evalPermCircuit, List.foldl_cons, evalPermBits, bitsEquiv_symm_flipBit]
/-- Sign invariant of `evalCircuitPath`: starting from `±1` always ends at `±1`. -/
theorem evalCircuitPath_sgn_abs {q : ℕ} : ∀ (C : List (QuantumGate q)) (s : ℤ) (st : Fin (2 ^ q)) (coins : List Bool),
    (s = 1 ∨ s = -1) → (evalCircuitPath C s st coins).1 = 1 ∨ (evalCircuitPath C s st coins).1 = -1 := by
  intro C; induction C with
  | nil => intro _ _ _ hs; exact hs
  | cons g rest ih =>
      intro s st coins hs; cases g with
      | gateX _ | gateCNOT _ _ _ | gateCCX _ _ _ _ _ => exact ih s _ coins hs
      | gateZ _ =>
          dsimp only [evalCircuitPath]; split_ifs
          · exact ih (-s) _ coins (by rcases hs with rfl | rfl <;> [right; left] <;> norm_num)
          · exact ih s _ coins hs
      | gateH _ =>
          cases coins with
          | nil => exact ih s _ [] hs
          | cons b cs =>
              dsimp only [evalCircuitPath]; split_ifs
              · exact ih (-s) _ cs (by rcases hs with rfl | rfl <;> [right; left] <;> norm_num)
              · exact ih s _ cs hs
/-- Lifting a classical circuit along an injective wire map preserves classicality and acts locally on `ι i` while
fixing all wires outside the range of `ι`. -/
theorem evalPermCircuit_liftCircuit {q₁ q₂ : ℕ} (ι : Fin q₁ → Fin q₂) (hι : Function.Injective ι) :
    ∀ (G : List (QuantumGate q₁)), (∀ g ∈ G, isClassicalGate g = true) →
    (∀ g ∈ liftCircuit ι hι G, isClassicalGate g = true) ∧ ∀ (f : Fin q₂ → Bool),
    (∀ i : Fin q₁, evalPermCircuit (liftCircuit ι hι G) f (ι i) = evalPermCircuit G (fun j => f (ι j)) i) ∧
    (∀ w : Fin q₂, (∀ i : Fin q₁, w ≠ ι i) → evalPermCircuit (liftCircuit ι hι G) f w = f w) := by
  intro G; induction G with
  | nil => intro _; exact ⟨(fun _ h => nomatch h), fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩⟩
  | cons g rest ih =>
      intro hG; have hg := hG g (by simp); have hrest := ih (fun u hu => hG u (by simp [hu]))
      have hgate_cl : isClassicalGate (liftGate ι hι g) = true := by
        cases g <;> simp [liftGate, isClassicalGate] at hg ⊢
      have hstep : ∀ f : Fin q₂ → Bool,
          (∀ i : Fin q₁, evalPermBits (liftGate ι hι g) f (ι i) = evalPermBits g (fun j => f (ι j)) i) ∧
          (∀ w : Fin q₂, (∀ i : Fin q₁, w ≠ ι i) → evalPermBits (liftGate ι hι g) f w = f w) := fun f => by
        cases g with
        | gateH _ | gateZ _ => simp [isClassicalGate] at hg
        | gateX t | gateCNOT _ t _ | gateCCX _ _ t _ _ =>
            refine ⟨fun i => ?_, fun w hw => by simp [liftGate, evalPermBits, hw t]⟩
            by_cases hi : i = t
            · subst hi; simp [liftGate, evalPermBits]
            · simp [liftGate, evalPermBits, hi, Function.update_of_ne (fun h => hi (hι h))]
      refine ⟨fun u hu => (List.mem_cons.mp (by simpa [liftCircuit] using hu)).elim
          (fun h => by rw [h]; exact hgate_cl) (hrest.1 u), fun f => ?_⟩
      have h1 := hrest.2 (evalPermBits (liftGate ι hι g) f); have hfun := funext (hstep f).1
      exact ⟨fun i => by
          change evalPermCircuit (liftCircuit ι hι rest) (evalPermBits (liftGate ι hι g) f) (ι i) =
            evalPermCircuit rest (evalPermBits g fun j => f (ι j)) i
          rw [h1.1 i, hfun],
        fun w hw => by
          change evalPermCircuit (liftCircuit ι hι rest) (evalPermBits (liftGate ι hι g) f) w = f w
          rw [h1.2 w hw, (hstep f).2 w hw]⟩
/-- Classical phase-kickback gadget: `G ++ [Z flag] ++ G.reverse` acts diagonally on basis states with phase
`(-1)^(evalPermCircuit G x flag)`. -/
theorem circuitMatrix_phaseKickback {q : ℕ} (G : List (QuantumGate q))
    (hG : ∀ g ∈ G, isClassicalGate g = true) (flag : Fin q) (y x : Fin (2 ^ q)) :
    circuitMatrix (G ++ [.gateZ flag] ++ G.reverse) y x =
    if y = x then (if evalPermCircuit G ((bitsEquiv q).symm x) flag then (-1 : ℂ) else 1) else 0 := by
  rw [circuitMatrix_append, Matrix.mul_apply, circuitMatrix_reverse]
  have hrev : ∀ k : Fin (2 ^ q), (circuitMatrix G)ᴴ y k =
      if bitsEquiv q (evalPermCircuit G ((bitsEquiv q).symm y)) = k then 1 else 0 := fun k => by
    rw [Matrix.conjTranspose_apply, circuitMatrix_classical G hG k y]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun k _ => by rw [hrev k, ite_mul, one_mul, zero_mul], Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, circuitMatrix_append, Matrix.mul_apply]
  have hz : ∀ k : Fin (2 ^ q), circuitMatrix [.gateZ flag] (bitsEquiv q (evalPermCircuit G ((bitsEquiv q).symm y))) k =
      if bitsEquiv q (evalPermCircuit G ((bitsEquiv q).symm y)) = k then
        (if evalPermCircuit G ((bitsEquiv q).symm y) flag then (-1 : ℂ) else 1) else 0 := fun k => by
    rw [circuitMatrix, circuitMatrix, Matrix.one_mul]; dsimp only [gateMatrix]
    have hbit : (bitsEquiv q (evalPermCircuit G ((bitsEquiv q).symm y))).val.testBit flag.val =
        evalPermCircuit G ((bitsEquiv q).symm y) flag := by
      change (bitsEquiv q).symm (bitsEquiv q _) flag = _; rw [Equiv.symm_apply_apply]
    by_cases hk : bitsEquiv q (evalPermCircuit G ((bitsEquiv q).symm y)) = k
    · subst hk; simp [hbit]
    · simp [hk, Ne.symm hk]
  rw [Finset.sum_congr rfl fun k _ => by rw [hz k, ite_mul, zero_mul], Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, circuitMatrix_classical G hG]
  have hinj : (bitsEquiv q (evalPermCircuit G ((bitsEquiv q).symm x)) =
      bitsEquiv q (evalPermCircuit G ((bitsEquiv q).symm y))) ↔ y = x :=
    ⟨fun h => by
      have h1 := congrArg (evalPermCircuit G.reverse) ((bitsEquiv q).injective h)
      rw [evalPermCircuit_reverse G hG, evalPermCircuit_reverse G hG] at h1
      exact ((bitsEquiv q).symm.injective h1).symm,
     fun h => by subst h; rfl⟩
  by_cases hyx : y = x
  · subst hyx; simp
  · simp [hyx, hinj.not.mpr hyx]
private lemma circuitMatrix_gateH0 (y x : Fin (2 ^ 1)) : circuitMatrix [.gateH (0 : Fin 1)] y x =
    if y.val.testBit 0 && x.val.testBit 0 then -((1 / Real.sqrt 2 : ℝ) : ℂ) else ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  rw [circuitMatrix, circuitMatrix, Matrix.one_mul]; dsimp only [gateMatrix]
  have h00 : setBit 1 0 false 0 = 0 := by decide
  have h01 : setBit 1 0 false 1 = 0 := by decide
  have h10 : setBit 1 0 true 0 = 1 := by decide
  have h11 : setBit 1 0 true 1 = 1 := by decide
  fin_cases y <;> fin_cases x <;> simp [h00, h01, h10, h11]
/-- Hadamard sandwich around a diagonal phase operator evaluated at zero input/output on the Hadamard register `Fin h`:
yields `(1 / 2^h)` times the `±1` sum over all `r : Fin h → Bool`. -/
theorem hadamard_diag_hadamard_zero {h q : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (e : Fin h × Fin 1 ⊕ R ≃ Fin q) (P : List (QuantumGate q)) (φ : Fin (2 ^ q) → Bool)
    (hP : ∀ y x, circuitMatrix P y x = if y = x then (if φ x then (-1 : ℂ) else 1) else 0) (gY gX : R → Bool) :
    let hadC := tensorSliceCircuit e (fun _ => [.gateH 0])
    circuitMatrix (hadC ++ P ++ hadC) (prodSliceEquiv e (fun _ => 0, gY)) (prodSliceEquiv e (fun _ => 0, gX)) =
      if gY = gX then
        ((1 / 2 : ℝ) : ℂ) ^ h * ∑ r : Fin h → Bool,
          if φ (prodSliceEquiv e (fun i => if r i then 1 else 0, gX)) then (-1 : ℂ) else 1
      else 0 := by
  intro hadC; rw [circuitMatrix_append, Matrix.mul_apply, ← Equiv.sum_comp (prodSliceEquiv e), Fintype.sum_prod_type]
  have hhad0 : ∀ (k : Fin h → Fin (2 ^ 1)) (gK : R → Bool),
      circuitMatrix hadC (prodSliceEquiv e (fun _ => 0, gY)) (prodSliceEquiv e (k, gK)) =
        (if gY = gK then (1 : ℂ) else 0) * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ h := fun k gK => by
    rw [tensorSliceCircuit_matrix]; simp [circuitMatrix_gateH0]
  have hhad1 : ∀ (k : Fin h → Fin (2 ^ 1)) (gK : R → Bool),
      circuitMatrix (hadC ++ P) (prodSliceEquiv e (k, gK)) (prodSliceEquiv e (fun _ => 0, gX)) =
        (if φ (prodSliceEquiv e (k, gK)) then (-1 : ℂ) else 1) *
          ((if gK = gX then (1 : ℂ) else 0) * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ h) := fun k gK => by
    rw [circuitMatrix_append, Matrix.mul_apply]
    rw [Finset.sum_congr rfl fun j _ => by rw [hP _ j, ite_mul, zero_mul], Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]; rw [tensorSliceCircuit_matrix]; congr 2
    have h1 : ∀ i : Fin h, circuitMatrix [.gateH (0 : Fin 1)] (k i) 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := fun i => by
      rw [circuitMatrix_gateH0]; simp
    simp [h1]
  simp_rw [hhad0, hhad1]
  have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ h * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ h = ((1 / 2 : ℝ) : ℂ) ^ h := by
    rw [← mul_pow, ← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  rw [Finset.sum_comm]; by_cases hgyx : gY = gX
  · subst hgyx; simp only [↓reduceIte]
    rw [Finset.sum_eq_single gY (fun gK _ hne => by simp [hne, Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, one_mul]
    let eB : (Fin h → Bool) ≃ (Fin h → Fin (2 ^ 1)) := Equiv.piCongrRight fun _ =>
      ⟨fun b => if b then 1 else 0, fun x => x.val == 1, fun b => by
        cases b <;> decide, fun x => by fin_cases x <;> decide⟩
    rw [← Equiv.sum_comp eB, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    change _ = ((1 / 2 : ℝ) : ℂ) ^ h * (if φ (prodSliceEquiv e (eB r, gY)) then -1 else 1); rw [← hsq]; ring
  · simp only [hgyx, ↓reduceIte]; refine Finset.sum_eq_zero fun gK _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : gY = gK
    · subst h1; simp [hgyx]
    · simp [h1]
private def singleWireEquiv {q : ℕ} (oW : Fin q) : Fin 1 ⊕ { w : Fin q // w ≠ oW } ≃ Fin q :=
  { toFun := fun | .inl _ => oW | .inr w => w.1
    invFun := fun w => if hw : w = oW then .inl 0 else .inr ⟨w, hw⟩
    left_inv := fun | .inl u => by simp [Subsingleton.elim u 0] | .inr ⟨w, hw⟩ => by simp [hw]
    right_inv := fun w => by by_cases hw : w = oW <;> simp [hw] }
private lemma basisEquiv_singleWire {q : ℕ} (oW : Fin q) (z : Fin (2 ^ q)) (a : Fin (2 ^ 1)) :
    basisEquiv (singleWireEquiv oW) (a, fun w => (bitsEquiv q).symm z w.1) = setBit q oW (a.val == 1) z := by
  apply (bitsEquiv q).symm.injective; funext w; simp only [basisEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  by_cases hw : w = oW
  · rw [hw, show (singleWireEquiv oW).symm oW = .inl 0 by simp [singleWireEquiv]]
    change _ = (setBit q oW (a.val == 1) z).val.testBit oW.val; fin_cases a <;> simp [bitsEquiv]
  · rw [show (singleWireEquiv oW).symm w = .inr ⟨w, hw⟩ by simp [singleWireEquiv, hw]]
    exact (testBit_setBit_of_ne q oW _ z (Fin.val_ne_of_ne hw)).symm
/-- Single-qubit Hadamard sandwich around a circuit `M` diagonal on `{setBit oW false x, setBit oW true x}`: returns
`(1/2) * (M_{00} ± M_{11})`. -/
theorem hadamard_single_sandwich {q : ℕ} (oW : Fin q) (M : List (QuantumGate q)) (x : Fin (2 ^ q)) (b : Bool)
    (hdiag01 : circuitMatrix M (setBit q oW false x) (setBit q oW true x) = 0)
    (hdiag10 : circuitMatrix M (setBit q oW true x) (setBit q oW false x) = 0) :
    circuitMatrix ([.gateH oW] ++ M ++ [.gateH oW]) (setBit q oW b x) (setBit q oW false x) =
    ((1 / 2 : ℝ) : ℂ) * (circuitMatrix M (setBit q oW false x) (setBit q oW false x) +
    (if b then (-1 : ℂ) else 1) * circuitMatrix M (setBit q oW true x) (setBit q oW true x)) := by
  let e := singleWireEquiv oW; let gX : { w : Fin q // w ≠ oW } → Bool := fun w => (bitsEquiv q).symm x w.1
  have hsb : ∀ a : Bool, setBit q oW a x = basisEquiv e (if a then 1 else 0, gX) := fun a => by
    cases a
    · exact (basisEquiv_singleWire oW x 0).symm
    · exact (basisEquiv_singleWire oW x 1).symm
  have hH_lift : [.gateH oW] =
      liftCircuit (fun i : Fin 1 => e (.inl i)) (fun i j _ => Subsingleton.elim i j) [.gateH 0] := rfl
  rw [circuitMatrix_append, Matrix.mul_apply, ← Equiv.sum_comp (basisEquiv e), Fintype.sum_prod_type, hsb b, hH_lift]
  simp_rw [circuitMatrix_liftCircuit e [.gateH 0], circuitMatrix_gateH0, circuitMatrix_append, Matrix.mul_apply,
    ← Equiv.sum_comp (basisEquiv e), Fintype.sum_prod_type, hsb false, circuitMatrix_liftCircuit e [.gateH 0],
    circuitMatrix_gateH0]
  have hdropL : ∀ a : Fin (2 ^ 1), (∑ g : { w : Fin q // w ≠ oW } → Bool,
      (if gX = g then if (if b then (1 : Fin 2) else 0).val.testBit 0 && a.val.testBit 0
      then -((1 / Real.sqrt 2 : ℝ) : ℂ) else ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) *
      ∑ k : Fin (2 ^ 1), ∑ g' : { w : Fin q // w ≠ oW } → Bool,
      circuitMatrix M (basisEquiv e (a, g)) (basisEquiv e (k, g')) *
      (if g' = gX then if k.val.testBit 0 && (if false then (1 : Fin 2) else 0).val.testBit 0
      then -((1 / Real.sqrt 2 : ℝ) : ℂ) else ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0)) =
      (if (if b then (1 : Fin 2) else 0).val.testBit 0 && a.val.testBit 0
      then -((1 / Real.sqrt 2 : ℝ) : ℂ) else ((1 / Real.sqrt 2 : ℝ) : ℂ)) * ∑ k : Fin (2 ^ 1),
      circuitMatrix M (basisEquiv e (a, gX)) (basisEquiv e (k, gX)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) :=
    fun a => by
      rw [Finset.sum_eq_single gX (fun _ _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]; congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single gX (fun _ _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]; simp
  have hsum2 : ∀ f : Fin (2 ^ 1) → ℂ, ∑ a : Fin (2 ^ 1), f a = f 0 + f 1 := Fin.sum_univ_two
  rw [Finset.sum_congr rfl fun a _ => hdropL a, hsum2, hsum2, hsum2]
  have h0_eq : basisEquiv e ((0 : Fin 2), gX) = setBit q oW false x := (hsb false).symm
  have h1_eq : basisEquiv e ((1 : Fin 2), gX) = setBit q oW true x := (hsb true).symm
  have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  rw [h0_eq, h1_eq, hdiag01, hdiag10]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, zero_add, h0_eq]
  · simp only [show (0 : Fin 2).val.testBit 0 = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    linear_combination (circuitMatrix M (setBit q oW false x) (setBit q oW false x) +
      circuitMatrix M (setBit q oW true x) (setBit q oW true x)) * hsq
  · simp only [show (0 : Fin 2).val.testBit 0 = false from rfl, show (1 : Fin 2).val.testBit 0 = true from rfl,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    linear_combination (circuitMatrix M (setBit q oW false x) (setBit q oW false x) -
      circuitMatrix M (setBit q oW true x) (setBit q oW true x)) * hsq
/-- Apply `CNOT (src i) (dst i)` for every `i : Fin k` using disjoint source/target wire maps. -/
def cnotCopy {k Q : ℕ} (src dst : Fin k → Fin Q) (hdisj : ∀ i j, src i ≠ dst j) : List (QuantumGate Q) :=
  (List.finRange k).map fun i => .gateCNOT (src i) (dst i) (hdisj i i)
/-- Classicality, length, and exact bitwise action of `cnotCopy` when `dst` is injective. -/
theorem cnotCopy_spec {k Q : ℕ} (src dst : Fin k → Fin Q) (hdisj : ∀ i j, src i ≠ dst j)
    (hdst : Function.Injective dst) : (∀ g ∈ cnotCopy src dst hdisj, isClassicalGate g = true) ∧
    (cnotCopy src dst hdisj).length = k ∧ ∀ f : Fin Q → Bool,
    (∀ i : Fin k, evalPermCircuit (cnotCopy src dst hdisj) f (dst i) = (f (dst i) ^^ f (src i))) ∧
    (∀ w : Fin Q, (∀ i : Fin k, w ≠ dst i) → evalPermCircuit (cnotCopy src dst hdisj) f w = f w) := by
  have haux : ∀ (l : List (Fin k)), l.Nodup → ∀ f : Fin Q → Bool,
      (∀ i ∈ l, evalPermCircuit (l.map fun i => .gateCNOT (src i) (dst i) (hdisj i i)) f (dst i) =
      (f (dst i) ^^ f (src i))) ∧ (∀ w : Fin Q, (∀ i ∈ l, w ≠ dst i) →
      evalPermCircuit (l.map fun i => .gateCNOT (src i) (dst i) (hdisj i i)) f w = f w) := by
    have hcons : ∀ (g : QuantumGate Q) (l : List (QuantumGate Q)) (f : Fin Q → Bool),
        evalPermCircuit (g :: l) f = evalPermCircuit l (evalPermBits g f) := fun _ _ _ => rfl
    intro l; induction l with
    | nil => intro _ f; exact ⟨(fun _ h => nomatch h), fun _ _ => rfl⟩
    | cons a r ih =>
        intro hnd f; rcases List.nodup_cons.mp hnd with ⟨ha, hr⟩
        have hstep := ih hr (evalPermBits (.gateCNOT (src a) (dst a) (hdisj a a)) f); simp only [List.map_cons, hcons]
        refine ⟨fun i hi => ?_, fun w hw => ?_⟩
        · rcases List.mem_cons.mp hi with rfl | hir
          · rw [hstep.2 (dst i) (fun j hj heq => ha (hdst heq ▸ hj))]
            simp [evalPermBits]
          · rw [hstep.1 i hir]; have hne1 : dst i ≠ dst a := hdst.ne fun h => ha (h ▸ hir)
            have hne2 : src i ≠ dst a := hdisj i a; simp [evalPermBits, hne1, hne2]
        · rw [hstep.2 w (fun j hj => hw j (List.mem_cons_of_mem a hj))]
          simp [evalPermBits, hw a List.mem_cons_self]
  refine ⟨fun g hg => ?_, by simp [cnotCopy], fun f => ?_⟩
  · rcases List.mem_map.mp hg with ⟨i, _, rfl⟩; rfl
  · have h := haux (List.finRange k) (List.nodup_finRange k) f
    exact ⟨fun i => h.1 i (List.mem_finRange i), fun w hw => h.2 w (fun i _ => hw i)⟩
/-- Off-diagonal vanishing of a single-qubit Hadamard sandwich: if `M` vanishes on all `oW`-bit variants of `(y, x)`,
then `[H oW] ++ M ++ [H oW]` vanishes at `(y, x)`. -/
theorem hadamard_single_sandwich_offdiag {q : ℕ} (oW : Fin q) (M : List (QuantumGate q)) (y x : Fin (2 ^ q))
    (hM : ∀ a b : Bool, circuitMatrix M (setBit q oW a y) (setBit q oW b x) = 0) :
    circuitMatrix ([.gateH oW] ++ M ++ [.gateH oW]) y x = 0 := by
  let e := singleWireEquiv oW; let gY : { w : Fin q // w ≠ oW } → Bool := fun w => (bitsEquiv q).symm y w.1
  let gX : { w : Fin q // w ≠ oW } → Bool := fun w => (bitsEquiv q).symm x w.1
  have hH : [.gateH oW] =
      liftCircuit (fun i : Fin 1 => e (.inl i)) (fun i j _ => Subsingleton.elim i j) [.gateH 0] := rfl
  have hz_eq : ∀ z : Fin (2 ^ q),
      z = basisEquiv e (if z.val.testBit oW.val then 1 else 0, fun w => (bitsEquiv q).symm z w.1) := fun z => by
    rw [basisEquiv_singleWire]; apply (bitsEquiv q).symm.injective; funext w; by_cases hw : w = oW
    · rw [hw]; change z.val.testBit oW.val = _; cases z.val.testBit oW.val <;> simp
    · exact (testBit_setBit_of_ne q oW _ z (Fin.val_ne_of_ne hw)).symm
  rw [circuitMatrix_append, Matrix.mul_apply, ← Equiv.sum_comp (basisEquiv e), Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun g _ => ?_
  rw [hz_eq y, hH, circuitMatrix_liftCircuit e [.gateH 0]]; by_cases hg : gY = g
  · subst hg; simp only [circuitMatrix_append, Matrix.mul_apply, ← Equiv.sum_comp (basisEquiv e), Fintype.sum_prod_type]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun g' _ => ?_)
    rw [hz_eq x, circuitMatrix_liftCircuit e [.gateH 0]]; by_cases hg' : g' = gX
    · subst hg'; rw [basisEquiv_singleWire oW y a, basisEquiv_singleWire oW x k, hM _ _, zero_mul]
    · simp [hg', gX]
  · simp [hg, gY]
/-- Key product ratio inequality for `{X, Z, CNOT, CCX, H}` `PP/poly ⊆ PostBQP/poly` amplification: for `2^{-(c+2)} ≤
|β| < 1`, `∏_k (2^{-k} + |β|)^2` is positive and at least `9 * ∏_k (2^{-k} - |β|)^2`. -/
theorem block_prod_ratio_ge_nine (c : ℕ) {β : ℝ} (hlo : (2 : ℝ)⁻¹ ^ (c + 2) ≤ |β|) (hhi : |β| < 1) :
    0 < (∏ k : Fin (c + 3), ((2 : ℝ)⁻¹ ^ k.val + |β|) ^ 2) ∧ 9 * (∏ k : Fin (c + 3), ((2 : ℝ)⁻¹ ^ k.val - |β|) ^ 2) ≤
    ∏ k : Fin (c + 3), ((2 : ℝ)⁻¹ ^ k.val + |β|) ^ 2 := by
  have hβ_pos : 0 < |β| := lt_of_lt_of_le (by positivity) hlo
  have hpos : ∀ k : Fin (c + 3), 0 < ((2 : ℝ)⁻¹ ^ k.val + |β|) ^ 2 := fun _ => by positivity
  have hle : ∀ k : Fin (c + 3), ((2 : ℝ)⁻¹ ^ k.val - |β|) ^ 2 ≤ ((2 : ℝ)⁻¹ ^ k.val + |β|) ^ 2 := fun k => by
    have h2 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k.val := by positivity
    nlinarith
  refine ⟨Finset.prod_pos fun k _ => hpos k, ?_⟩
  have haux : ∀ m : ℕ, (2 : ℝ)⁻¹ ^ m ≤ |β| → |β| < 1 →
      ∃ j ≤ m, (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ j ≤ |β| ∧ |β| ≤ (2 : ℝ)⁻¹ ^ j := fun m => by
    induction m with
    | zero => intro h1 h2; simp at h1; linarith
    | succ m ih =>
        intro h1 h2; by_cases hm : (2 : ℝ)⁻¹ ^ m ≤ |β|
        · obtain ⟨j, hj, hja, hjb⟩ := ih hm h2; exact ⟨j, Nat.le_succ_of_le hj, hja, hjb⟩
        · exact ⟨m, Nat.le_succ m, by simpa [pow_succ'] using h1, le_of_lt (not_le.mp hm)⟩
  obtain ⟨j, hj, hklo, hkhi⟩ := haux (c + 2) hlo hhi; let k₀ : Fin (c + 3) := ⟨j, by omega⟩
  have hnine : 9 * ((2 : ℝ)⁻¹ ^ k₀.val - |β|) ^ 2 ≤ ((2 : ℝ)⁻¹ ^ k₀.val + |β|) ^ 2 := by
    set a := (2 : ℝ)⁻¹ ^ k₀.val; have ha : 0 < a := by positivity
    nlinarith
  have hprod : ∏ k ∈ Finset.univ.erase k₀, ((2 : ℝ)⁻¹ ^ k.val - |β|) ^ 2 ≤
      ∏ k ∈ Finset.univ.erase k₀, ((2 : ℝ)⁻¹ ^ k.val + |β|) ^ 2 := by
    induction (Finset.univ.erase k₀) using Finset.induction with
    | empty => simp
    | @insert k s hks ih =>
        rw [Finset.prod_insert hks, Finset.prod_insert hks]
        exact mul_le_mul (hle k) ih (Finset.prod_nonneg fun _ _ => sq_nonneg _) (le_of_lt (hpos k))
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀), ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀), ← mul_assoc]
  exact mul_le_mul hnine hprod (Finset.prod_nonneg fun _ _ => sq_nonneg _) (le_of_lt (hpos k₀))
/-- Exact `±1` sum for the `out = false` reference phase on `v : Fin (c + 3) → Bool`: equals `2^{c+3-k}`. -/
theorem refPhase_sum_eq (c : ℕ) (k : Fin (c + 3)) : (∑ v : Fin (c + 3) → Bool,
    if (v ⟨0, by omega⟩ && !(decide (∀ j : Fin (c + 3), 1 ≤ j.val → j.val ≤ k.val → v j = false))) then
    (-1 : ℂ) else 1) = ((2 ^ (c + 3 - k.val) : ℕ) : ℂ) := by
  let e : Bool × (Fin k.val → Bool) × (Fin (c + 2 - k.val) → Bool) ≃ (Fin (c + 3) → Bool) :=
    { toFun := fun ⟨b0, u, w⟩ i =>
        if _ : i.val = 0 then b0 else if _ : i.val ≤ k.val then u ⟨i.val - 1, by omega⟩
        else w ⟨i.val - (k.val + 1), by omega⟩
      invFun := fun v => (v ⟨0, by omega⟩, fun j => v ⟨j.val + 1, by omega⟩, fun j => v ⟨k.val + 1 + j.val, by omega⟩)
      left_inv := fun ⟨_, _, _⟩ => Prod.ext (by simp) (Prod.ext
        (funext fun j => by simp [show j.val + 1 ≤ k.val by omega])
        (funext fun j => by simp [show ¬ (k.val + 1 + j.val ≤ k.val) by omega]))
      right_inv := fun v => funext fun i => by
        by_cases h0 : i.val = 0
        · simp [show i = ⟨0, by omega⟩ from Fin.ext h0]
        · by_cases hk : i.val ≤ k.val <;> (simp only [h0, hk, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega) }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Fintype.sum_bool]
  have he_iff : ∀ b0 u w, (∀ j : Fin (c + 3), 1 ≤ j.val → j.val ≤ k.val → e (b0, u, w) j = false) ↔
      (u = fun _ => false) := fun b0 u w =>
    ⟨fun h => funext fun j => by
      have hj := h ⟨j.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      dsimp only [e, Equiv.coe_fn_mk] at hj
      simpa [Nat.add_one_ne_zero, show j.val + 1 ≤ k.val by omega] using hj,
     fun hu j hj1 hj2 => by subst hu; simp only [e, Equiv.coe_fn_mk, show j.val ≠ 0 by omega, hj2, ↓reduceDIte]⟩
  have hfalse : (∑ u : Fin k.val → Bool, ∑ w : Fin (c + 2 - k.val) → Bool, if (e (false, u, w) ⟨0, by omega⟩ &&
      !(decide (∀ j : Fin (c + 3), 1 ≤ j.val → j.val ≤ k.val → e (false, u, w) j = false))) then (-1 : ℂ) else 1) =
      ((2 ^ (c + 2) : ℕ) : ℂ) := by
    simp only [e, Equiv.coe_fn_mk, ↓reduceDIte, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; rw [← pow_add, show k.val + (c + 2 - k.val) = c + 2 by omega]
  have htrue : (∑ u : Fin k.val → Bool, ∑ w : Fin (c + 2 - k.val) → Bool, if (e (true, u, w) ⟨0, by omega⟩ &&
      !(decide (∀ j : Fin (c + 3), 1 ≤ j.val → j.val ≤ k.val → e (true, u, w) j = false))) then (-1 : ℂ) else 1) =
      ((2 ^ (c + 3 - k.val) : ℕ) : ℂ) - ((2 ^ (c + 2) : ℕ) : ℂ) := by
    classical
    have hinner : ∀ u : Fin k.val → Bool, (∑ w : Fin (c + 2 - k.val) → Bool, if (e (true, u, w) ⟨0, by omega⟩ &&
          !(decide (∀ j : Fin (c + 3), 1 ≤ j.val → j.val ≤ k.val → e (true, u, w) j = false))) then (-1 : ℂ) else 1) =
        (2 : ℂ) ^ (c + 2 - k.val) * (if u = (fun _ => false) then (1 : ℂ) else -1) := fun u => by
      have hc : ∀ w, (if (e (true, u, w) ⟨0, by omega⟩ &&
          !(decide (∀ j : Fin (c + 3), 1 ≤ j.val → j.val ≤ k.val → e (true, u, w) j = false))) then (-1 : ℂ) else 1) =
          if u = (fun _ => false) then (1 : ℂ) else -1 := fun w => by
        rw [show e (true, u, w) ⟨0, by omega⟩ = true by simp [e], Bool.true_and]; by_cases hu : u = fun _ => false
        · rw [decide_eq_true ((he_iff true u w).mpr hu)]; simp [hu]
        · rw [decide_eq_false (fun hc => hu ((he_iff true u w).mp hc))]; simp [hu]
      rw [Finset.sum_congr rfl fun w _ => hc w, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
    rw [Finset.sum_congr rfl fun u _ => hinner u, ← Finset.mul_sum,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (fun _ : Fin k.val => false))]
    have her : (∑ u ∈ Finset.univ.erase (fun _ : Fin k.val => false), if u = (fun _ => false) then (1 : ℂ) else -1) =
        -((2 ^ k.val : ℂ) - 1) := by
      have hne : ∀ u ∈ Finset.univ.erase (fun _ : Fin k.val => false),
          (if u = (fun _ => false) then (1 : ℂ) else -1) = -1 := fun u hu => by simp [(Finset.mem_erase.mp hu).1]
      rw [Finset.sum_congr rfl hne, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
    have h1 : (2 : ℂ) ^ (c + 2 - k.val) * (2 : ℂ) ^ k.val = (2 : ℂ) ^ (c + 2) := by
      rw [← pow_add, show c + 2 - k.val + k.val = c + 2 by omega]
    have h2 : (2 : ℂ) ^ (c + 2 - k.val) * 2 = (2 : ℂ) ^ (c + 3 - k.val) := by
      rw [show c + 3 - k.val = (c + 2 - k.val) + 1 by omega, pow_succ]
    rw [her]; simp only [↓reduceIte]; push_cast; linear_combination -h1 + h2
  rw [hfalse, htrue]; ring
/-- Exact `±1` sum for the `out = true` phase on `(d, r)`: gives `4 * (2 * cnt - 2^c) - 2`. -/
theorem derPhase_sum_eq (c : ℕ) (f : Fin (2 ^ c) → Bool) : (∑ d : Fin 3 → Bool, ∑ r : Fin (2 ^ c),
    if (if !d 0 then !(f r) else (!d 2 || (d 1 && decide (r.val = 0)))) then (-1 : ℂ) else 1) =
    ((4 * (2 * ((Finset.univ.filter fun r : Fin (2 ^ c) => f r = true).card : ℤ) - (2 ^ c : ℤ)) - 2 : ℤ) : ℂ) := by
  let e3 : Bool × Bool × Bool ≃ (Fin 3 → Bool) :=
    ⟨fun ⟨b0, b1, b2⟩ i => match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2,
     fun d => (d 0, d 1, d 2), fun ⟨_, _, _⟩ => rfl, fun d => funext fun i => by fin_cases i <;> rfl⟩
  rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e3, Equiv.coe_fn_mk]
  have hf_sum : (∑ r : Fin (2 ^ c), if (!f r) = true then (-1 : ℂ) else 1) =
      ((2 * ((Finset.univ.filter fun r : Fin (2 ^ c) => f r = true).card : ℤ) - (2 ^ c : ℤ) : ℤ) : ℂ) := by
    push_cast
    rw [show (((Finset.univ.filter fun r : Fin (2 ^ c) => f r = true).card : ℕ) : ℂ) =
        ∑ r : Fin (2 ^ c), if f r = true then (1 : ℂ) else 0 by simp [Finset.sum_boole],
      show (2 : ℂ) ^ c = ∑ _r : Fin (2 ^ c), (1 : ℂ) by simp, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by cases f r <;> (simp; try ring)
  have hr0 : (∑ r : Fin (2 ^ c), if decide (r.val = 0) = true then (-1 : ℂ) else 1) = ((2 ^ c : ℕ) : ℂ) - 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin (2 ^ c)))]
    have hne : ∀ r ∈ Finset.univ.erase (0 : Fin (2 ^ c)), (if decide (r.val = 0) = true then (-1 : ℂ) else 1) = 1 :=
      fun r hr => by simp [show r.val ≠ 0 from fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)]
    rw [Finset.sum_congr rfl hne, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub Nat.one_le_two_pow]; simp; ring
  have hcp : (∑ _r : Fin (2 ^ c), (1 : ℂ)) = ((2 ^ c : ℕ) : ℂ) := by simp
  have hcn : (∑ _r : Fin (2 ^ c), (-1 : ℂ)) = -((2 ^ c : ℕ) : ℂ) := by simp
  simp only [Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_or, Bool.false_and, Bool.true_and,
    ↓reduceIte, Bool.false_eq_true, hf_sum, hr0, hcp, hcn]; push_cast; ring
/-! ### Hadamard-Sandwiched Phase-Kickback Block -/
private def ppFlag17Core : List (QuantumGate 13) :=
  [.gateX 7, .gateCCX 6 7 8 (by decide) (by decide), .gateX 7,
   .gateX 1, .gateX 4, .gateCCX 1 4 9 (by decide) (by decide), .gateX 4, .gateX 1,
   .gateCCX 2 5 10 (by decide) (by decide), .gateX 10, .gateCCX 3 10 11 (by decide) (by decide), .gateX 11,
   .gateCCX 1 11 9 (by decide) (by decide), .gateCCX 0 9 12 (by decide) (by decide),
   .gateX 0, .gateCCX 0 8 12 (by decide) (by decide), .gateX 0]
private lemma ppFlag17Core_spec : (∀ g ∈ ppFlag17Core, isClassicalGate g = true) ∧ ppFlag17Core.length = 17 ∧
    ∀ f : Fin 13 → Bool, f 8 = false → f 9 = false → f 10 = false → f 11 = false → f 12 = false →
    evalPermCircuit ppFlag17Core f 12 =
    if f 0 then (if !f 1 then !f 4 else (!f 3 || (f 2 && f 5))) else (f 6 && !f 7) := by
  have haux : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, evalPermCircuit ppFlag17Core (fun i : Fin 13 => match i with
          | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7 | _ => false) 12 =
        if b0 then (if !b1 then !b4 else (!b3 || (b2 && b5))) else (b6 && !b7) := by
    intro b0 b1 b2 b3 b4 b5 b6 b7
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> decide
  refine ⟨fun g hg => by
      simp only [ppFlag17Core, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl, rfl, fun f h8 h9 h10 h11 h12 => ?_⟩
  rw [show f = (fun i : Fin 13 => match i with
      | 0 => f 0 | 1 => f 1 | 2 => f 2 | 3 => f 3 | 4 => f 4 | 5 => f 5 | 6 => f 6 | 7 => f 7 | _ => false)
    from funext fun i => by fin_cases i <;> simp [h8, h9, h10, h11, h12]]
  exact haux (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)
/-- Total wire count of a single Hadamard-sandwiched phase-kickback block. -/
def ppBlkQ (B c W : ℕ) : ℕ := B + (c + 3) + W + (c + 3) + 10
/-- Base wire offset of the 10-wire tail register inside a phase-kickback block. -/
def ppBlkTBase (B c W : ℕ) : ℕ := B + (c + 3) + W + (c + 3)
/-- Output qubit wire inside a single phase-kickback block. -/
def ppBlkOutW (B c W : ℕ) : Fin (ppBlkQ B c W) := ⟨ppBlkTBase B c W + 4, by dsimp [ppBlkQ, ppBlkTBase]; omega⟩
private def ppBlkFlagW (B c W : ℕ) : Fin (ppBlkQ B c W) := ⟨ppBlkTBase B c W + 9, by dsimp [ppBlkQ, ppBlkTBase]; omega⟩
private def rangeAzIdx {Q : ℕ} (lo S tgt m : ℕ) (h1 : lo + m ≤ S) (h2 : S + m ≤ tgt) (h3 : tgt < Q) :
    Fin (m + m + 1) → Fin Q := fun j =>
  if _ : j.val < m then ⟨lo + j.val, by omega⟩
  else if _ : j.val < m + m then ⟨S + (j.val - m), by omega⟩ else ⟨tgt, h3⟩
private lemma rangeAzIdx_inj {Q : ℕ} (lo S tgt m : ℕ) (h1 : lo + m ≤ S) (h2 : S + m ≤ tgt) (h3 : tgt < Q) :
    Function.Injective (rangeAzIdx lo S tgt m h1 h2 h3) := fun i j hij => by
  have hv := congrArg Fin.val hij; dsimp only [rangeAzIdx] at hv
  split_ifs at hv <;> (dsimp at hv; exact Fin.ext (by omega))
private lemma rangeAz_eval {Q : ℕ} (lo S tgt m : ℕ) (h1 : lo + m ≤ S) (h2 : S + m ≤ tgt) (h3 : tgt < Q)
    (f : Fin Q → Bool) (hscr : ∀ j (hj : j < m), f ⟨S + j, by omega⟩ = false) (htgt : f ⟨tgt, h3⟩ = false) :
    let f' := evalPermCircuit (liftCircuit (rangeAzIdx lo S tgt m h1 h2 h3)
      (rangeAzIdx_inj lo S tgt m h1 h2 h3) (allZeroCircuit m)) f
    f' ⟨tgt, h3⟩ = decide (∀ i : Fin m, f ⟨lo + i.val, by omega⟩ = false) ∧
    (∀ w : Fin Q, w.val ≠ tgt → f' w = f w) := by
  intro f'
  have hl := (evalPermCircuit_liftCircuit _ (rangeAzIdx_inj lo S tgt m h1 h2 h3) _ (allZeroCircuit_spec_any m).1).2 f
  have hs := (allZeroCircuit_spec_any m).2.2 (fun j => f (rangeAzIdx lo S tgt m h1 h2 h3 j)) (fun j hj => by
    rw [show rangeAzIdx lo S tgt m h1 h2 h3 ⟨m + j, by omega⟩ = ⟨S + j, by omega⟩ by
      simp [rangeAzIdx, show ¬ (m + j < m) by omega, show m + j < m + m by omega]]; exact hscr j hj)
  refine ⟨?_, fun w hw => ?_⟩
  · have heq : rangeAzIdx lo S tgt m h1 h2 h3 ⟨m + m, by omega⟩ = ⟨tgt, h3⟩ := by simp [rangeAzIdx]
    rw [← heq]; dsimp only [f']; rw [hl.1 ⟨m + m, by omega⟩, hs.2.2, heq, htgt, Bool.false_xor]
    congr 1
    exact propext ⟨fun h i => by simpa [rangeAzIdx, i.isLt] using h i,
      fun h i => by simpa [rangeAzIdx, i.isLt] using h i⟩
  · by_cases hlo : lo ≤ w.val ∧ w.val < lo + m
    · have heq : rangeAzIdx lo S tgt m h1 h2 h3 ⟨w.val - lo, by omega⟩ = w := by
        simp only [rangeAzIdx, show w.val - lo < m by omega, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
      rw [← heq]; dsimp only [f']; rw [hl.1 ⟨w.val - lo, by omega⟩]; exact hs.1 (w.val - lo) (by omega)
    · by_cases hS : S ≤ w.val ∧ w.val < S + m
      · have heq : rangeAzIdx lo S tgt m h1 h2 h3 ⟨m + (w.val - S), by omega⟩ = w := by
          simp only [rangeAzIdx, show ¬ (m + (w.val - S) < m) by omega,
            show m + (w.val - S) < m + m by omega, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        rw [← heq]; dsimp only [f']; rw [hl.1 ⟨m + (w.val - S), by omega⟩, hs.2.1 (w.val - S) (by omega), heq]
        symm; simpa [show S + (w.val - S) = w.val by omega] using hscr (w.val - S) (by omega)
      · exact hl.2 w fun u hu => by
          have := congrArg Fin.val hu; dsimp [rangeAzIdx] at this; split_ifs at this <;> (dsimp at this; omega)
private def ppBlkSEquiv (B c W : ℕ) :
    Fin (c + 3) × Fin 1 ⊕ { w : Fin (ppBlkQ B c W) // ¬ (B ≤ w.val ∧ w.val < B + (c + 3)) } ≃ Fin (ppBlkQ B c W) where
  toFun := fun | .inl (j, _) => ⟨B + j.val, by dsimp [ppBlkQ]; omega⟩ | .inr w => w.1
  invFun w := if h : B ≤ w.val ∧ w.val < B + (c + 3) then .inl (⟨w.val - B, by omega⟩, 0) else .inr ⟨w, h⟩
  left_inv := fun
    | .inl (j, u) => by dsimp only; split_ifs with h
                        · exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) (Subsingleton.elim 0 u))
                        · exact absurd ⟨by omega, by omega⟩ h
    | .inr ⟨w, hw⟩ => by simp [hw]
  right_inv w := by
    dsimp only; split_ifs with h
    · exact Fin.ext (by dsimp; omega)
    · rfl
private def ppBlkVEmbed (B c W : ℕ) : Fin (B + c + W) → Fin (ppBlkQ B c W) := fun i =>
  if _ : i.val < B + c then ⟨i.val, by dsimp [ppBlkQ]; omega⟩ else ⟨i.val + 3, by dsimp [ppBlkQ]; omega⟩
private lemma ppBlkVEmbed_inj (B c W : ℕ) : Function.Injective (ppBlkVEmbed B c W) := fun i j hij => by
  have hv := congrArg Fin.val hij; dsimp only [ppBlkVEmbed] at hv
  split_ifs at hv <;> (dsimp at hv; exact Fin.ext (by omega))
private def ppBlkFlagWires (B c W : ℕ) : Fin 13 → Fin (ppBlkQ B c W) := fun j =>
  let tb := ppBlkTBase B c W
  have hlt : ∀ m < 10, tb + m < ppBlkQ B c W := fun _ _ => by dsimp [ppBlkQ, tb, ppBlkTBase]; omega
  match j with
  | ⟨0, _⟩ => ⟨tb + 4, hlt 4 (by omega)⟩ | ⟨1, _⟩ => ⟨B + c, by dsimp [ppBlkQ]; omega⟩
  | ⟨2, _⟩ => ⟨B + c + 1, by dsimp [ppBlkQ]; omega⟩ | ⟨3, _⟩ => ⟨B + c + 2, by dsimp [ppBlkQ]; omega⟩
  | ⟨4, _⟩ => ⟨tb + 3, hlt 3 (by omega)⟩ | ⟨5, _⟩ => ⟨tb + 1, hlt 1 (by omega)⟩
  | ⟨6, _⟩ => ⟨tb + 0, hlt 0 (by omega)⟩ | ⟨7, _⟩ => ⟨tb + 2, hlt 2 (by omega)⟩
  | ⟨8, _⟩ => ⟨tb + 5, hlt 5 (by omega)⟩ | ⟨9, _⟩ => ⟨tb + 6, hlt 6 (by omega)⟩
  | ⟨10, _⟩ => ⟨tb + 7, hlt 7 (by omega)⟩ | ⟨11, _⟩ => ⟨tb + 8, hlt 8 (by omega)⟩
  | ⟨12, _⟩ => ⟨tb + 9, hlt 9 (by omega)⟩
private lemma ppBlkFlagWires_inj (B c W : ℕ) : Function.Injective (ppBlkFlagWires B c W) := fun i j hij => by
  have hv := congrArg Fin.val hij
  fin_cases i <;> fin_cases j <;> first | rfl | (dsimp [ppBlkFlagWires, ppBlkTBase] at hv; omega)
private def ppBlkG {B c W : ℕ} (C : List (QuantumGate (B + c + W))) (oW : Fin (B + c + W))
    (k : Fin (c + 3)) : List (QuantumGate (ppBlkQ B c W)) :=
  [.gateCNOT ⟨B, by dsimp [ppBlkQ]; omega⟩ ⟨ppBlkTBase B c W, by dsimp [ppBlkQ, ppBlkTBase]; omega⟩
      (Fin.ext_iff.not.mpr (by dsimp [ppBlkTBase]; omega))] ++
  liftCircuit (rangeAzIdx (Q := ppBlkQ B c W) B (B + (c + 3) + W) (ppBlkTBase B c W + 1) c
      (by omega) (by dsimp [ppBlkTBase]; omega) (by dsimp [ppBlkQ, ppBlkTBase]; omega))
    (rangeAzIdx_inj _ _ _ _ _ _ _) (allZeroCircuit c) ++
  liftCircuit (rangeAzIdx (Q := ppBlkQ B c W) (B + 1) (B + (c + 3) + W) (ppBlkTBase B c W + 2) k.val
      (by omega) (by dsimp [ppBlkTBase]; omega) (by dsimp [ppBlkQ, ppBlkTBase]; omega))
    (rangeAzIdx_inj _ _ _ _ _ _ _) (allZeroCircuit k.val) ++
  liftCircuit (ppBlkVEmbed B c W) (ppBlkVEmbed_inj B c W) C ++
  [.gateCNOT (ppBlkVEmbed B c W oW) ⟨ppBlkTBase B c W + 3, by dsimp [ppBlkQ, ppBlkTBase]; omega⟩
      (Fin.ext_iff.not.mpr (by dsimp [ppBlkVEmbed, ppBlkTBase]; split_ifs <;> (dsimp; omega)))] ++
  liftCircuit (ppBlkFlagWires B c W) (ppBlkFlagWires_inj B c W) ppFlag17Core
private lemma ppBlkG_classical_len {B c W : ℕ} (C : List (QuantumGate (B + c + W)))
    (hC : ∀ g ∈ C, isClassicalGate g = true) (oW : Fin (B + c + W)) (k : Fin (c + 3)) :
    (∀ g ∈ ppBlkG C oW k, isClassicalGate g = true) ∧ (ppBlkG C oW k).length ≤ C.length + 12 * c + 34 := by
  have h1 := (evalPermCircuit_liftCircuit _ (rangeAzIdx_inj (Q := ppBlkQ B c W) B (B + (c + 3) + W)
    (ppBlkTBase B c W + 1) c (by omega) (by dsimp [ppBlkTBase]; omega) (by dsimp [ppBlkQ, ppBlkTBase]; omega)) _
    (allZeroCircuit_spec_any c).1).1
  have h2 := (evalPermCircuit_liftCircuit _ (rangeAzIdx_inj (Q := ppBlkQ B c W) (B + 1) (B + (c + 3) + W)
    (ppBlkTBase B c W + 2) k.val (by omega) (by dsimp [ppBlkTBase]; omega) (by dsimp [ppBlkQ, ppBlkTBase]; omega)) _
    (allZeroCircuit_spec_any k.val).1).1
  have h3 := (evalPermCircuit_liftCircuit (ppBlkVEmbed B c W) (ppBlkVEmbed_inj B c W) C hC).1
  have h4 := (evalPermCircuit_liftCircuit (ppBlkFlagWires B c W) (ppBlkFlagWires_inj B c W) _ ppFlag17Core_spec.1).1
  refine ⟨fun g hg => by
    simp only [ppBlkG, List.mem_append, List.mem_singleton] at hg
    rcases hg with (((((rfl | hg) | hg) | hg) | rfl) | hg)
    · rfl
    · exact h1 g hg
    · exact h2 g hg
    · exact h3 g hg
    · rfl
    · exact h4 g hg, ?_⟩
  simp only [ppBlkG, List.length_append, List.length_singleton, liftCircuit, List.length_map, ppFlag17Core_spec.2.1]
  have := (allZeroCircuit_spec_any c).2.1; have := (allZeroCircuit_spec_any k.val).2.1; omega
private lemma ppBlkG_eval {B c W : ℕ} (C : List (QuantumGate (B + c + W)))
    (hC : ∀ g ∈ C, isClassicalGate g = true) (oW : Fin (B + c + W)) (k : Fin (c + 3)) (f : Fin (ppBlkQ B c W) → Bool)
    (hzero : ∀ w : Fin (ppBlkQ B c W), B + (c + 3) + W ≤ w.val → w ≠ ppBlkOutW B c W → f w = false) :
    let v : Fin (c + 3) → Bool := fun j => f ⟨B + j.val, by dsimp [ppBlkQ]; omega⟩
    let d : Fin 3 → Bool := fun j => v ⟨c + j.val, by omega⟩
    let r : Fin (2 ^ c) := bitsEquiv c fun j => v ⟨j.val, by omega⟩
    let ev := evalPermCircuit C (fun i => f (ppBlkVEmbed B c W i)) oW
    evalPermCircuit (ppBlkG C oW k) f (ppBlkFlagW B c W) =
      if f (ppBlkOutW B c W) then (if !d 0 then !ev else (!d 2 || (d 1 && decide (r.val = 0))))
      else (v ⟨0, by omega⟩ && !(decide (∀ j : Fin (c + 3), 1 ≤ j.val → j.val ≤ k.val → v j = false))) := by
  intro v d r ev; let qB := ppBlkQ B c W; let tb := ppBlkTBase B c W
  let tW (m : ℕ) (hm : m < 10) : Fin qB := ⟨tb + m, by dsimp [qB, tb, ppBlkQ, ppBlkTBase]; omega⟩
  have hz_off : ∀ m (hm : m < 10), m ≠ 4 → f (tW m hm) = false := fun m hm hne =>
    hzero _ (by dsimp [tW, tb, ppBlkTBase]; omega) (Fin.ext_iff.not.mpr (by dsimp [tW, tb, ppBlkOutW]; omega))
  have hcnot1 : (⟨B, by dsimp [qB, ppBlkQ]; omega⟩ : Fin qB) ≠ ⟨tb, by dsimp [qB, tb, ppBlkQ, ppBlkTBase]; omega⟩ :=
    Fin.ext_iff.not.mpr (by dsimp [tb, ppBlkTBase]; omega)
  let f1 := evalPermBits
    (.gateCNOT ⟨B, by dsimp [qB, ppBlkQ]; omega⟩ ⟨tb, by dsimp [qB, tb, ppBlkQ, ppBlkTBase]; omega⟩ hcnot1) f
  have hf1_v0 : f1 (tW 0 (by omega)) = v ⟨0, by omega⟩ := by
    change evalPermBits _ f ⟨tb, _⟩ = _; simp only [evalPermBits, Function.update_self]
    rw [show (⟨tb, _⟩ : Fin qB) = tW 0 (by omega) from rfl, hz_off 0 (by omega) (by omega), Bool.false_xor]; rfl
  have hf1_ne : ∀ w : Fin qB, w.val ≠ tb → f1 w = f w := fun w hw => by
    simp [f1, evalPermBits, show w ≠ ⟨tb, _⟩ from Fin.ext_iff.not.mpr hw]
  let f2 := evalPermCircuit (liftCircuit (rangeAzIdx (Q := qB) B (B + (c + 3) + W) (tb + 1) c
      (by omega) (by dsimp [tb, ppBlkTBase]; omega) (by dsimp [qB, tb, ppBlkQ, ppBlkTBase]; omega))
    (rangeAzIdx_inj _ _ _ _ _ _ _) (allZeroCircuit c)) f1
  have hrz : f2 (tW 1 (by omega)) = decide (∀ i : Fin c, f1 ⟨B + i.val, by dsimp [qB, ppBlkQ]; omega⟩ = false) ∧
      (∀ w : Fin qB, w.val ≠ tb + 1 → f2 w = f1 w) :=
    rangeAz_eval (Q := qB) B (B + (c + 3) + W) (tb + 1) c (by omega) (by dsimp [tb, ppBlkTBase]; omega)
      (by dsimp [qB, tb, ppBlkQ, ppBlkTBase]; omega) f1
      (fun j hj => (hf1_ne _ (by dsimp [tb, ppBlkTBase]; omega)).trans
        (hzero _ (by dsimp; omega) (Fin.ext_iff.not.mpr (by dsimp [ppBlkOutW, ppBlkTBase]; omega))))
      ((hf1_ne _ (by dsimp [tb]; omega)).trans (hz_off 1 (by omega) (by omega)))
  have hf2_rz : f2 (tW 1 (by omega)) = decide (r.val = 0) := hrz.1.trans <| by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    refine ⟨fun hall => congrArg Fin.val (show r = (0 : Fin (2 ^ c)) from (bitsEquiv c).symm.injective
      (funext fun j => by
        have hj := hall j; rw [hf1_ne _ (by dsimp [tb, ppBlkTBase]; omega)] at hj
        rw [show (bitsEquiv c).symm r j = v ⟨j.val, by omega⟩ from congrFun (Equiv.symm_apply_apply (bitsEquiv c) _) j,
          show (bitsEquiv c).symm 0 j = false by simp [bitsEquiv]]; exact hj)), fun hr0 j => by
      rw [hf1_ne _ (by dsimp [tb, ppBlkTBase]; omega)]
      have h0 : (bitsEquiv c).symm r j = false := by rw [show r = 0 from Fin.ext hr0]; simp [bitsEquiv]
      simpa [r, Equiv.symm_apply_apply] using h0⟩
  let f3 := evalPermCircuit (liftCircuit (rangeAzIdx (Q := qB) (B + 1) (B + (c + 3) + W) (tb + 2) k.val
      (by omega) (by dsimp [tb, ppBlkTBase]; omega) (by dsimp [qB, tb, ppBlkQ, ppBlkTBase]; omega))
    (rangeAzIdx_inj _ _ _ _ _ _ _) (allZeroCircuit k.val)) f2
  have hvz : f3 (tW 2 (by omega)) = decide (∀ i : Fin k.val, f2 ⟨B + 1 + i.val, by dsimp [qB, ppBlkQ]; omega⟩ = false) ∧
      (∀ w : Fin qB, w.val ≠ tb + 2 → f3 w = f2 w) :=
    rangeAz_eval (Q := qB) (B + 1) (B + (c + 3) + W) (tb + 2) k.val (by omega)
      (by dsimp [tb, ppBlkTBase]; omega) (by dsimp [qB, tb, ppBlkQ, ppBlkTBase]; omega) f2
      (fun j hj => (hrz.2 _ (by dsimp [tb, ppBlkTBase]; omega)).trans <|
        (hf1_ne _ (by dsimp [tb, ppBlkTBase]; omega)).trans
        (hzero _ (by dsimp; omega) (Fin.ext_iff.not.mpr (by dsimp [ppBlkOutW, ppBlkTBase]; omega))))
      ((hrz.2 _ (by dsimp [tb]; omega)).trans
        ((hf1_ne _ (by dsimp [tb]; omega)).trans (hz_off 2 (by omega) (by omega))))
  have hf3_vz : f3 (tW 2 (by omega)) = decide (∀ j : Fin (c + 3), 1 ≤ j.val → j.val ≤ k.val → v j = false) :=
    hvz.1.trans <| by
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; refine ⟨fun hall j hj1 hj2 => ?_, fun hall j => ?_⟩
      · have h' := hall ⟨j.val - 1, by omega⟩
        rw [hrz.2 _ (by dsimp [tb, ppBlkTBase]; omega), hf1_ne _ (by dsimp [tb, ppBlkTBase]; omega)] at h'
        convert h' using 2; exact Fin.ext (by dsimp; omega)
      · rw [hrz.2 _ (by dsimp [tb, ppBlkTBase]; omega), hf1_ne _ (by dsimp [tb, ppBlkTBase]; omega)]
        convert hall ⟨1 + j.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) using 2; exact Fin.ext (by dsimp; omega)
  let f4 := evalPermCircuit (liftCircuit (ppBlkVEmbed B c W) (ppBlkVEmbed_inj B c W) C) f3
  have hl_C := (evalPermCircuit_liftCircuit (ppBlkVEmbed B c W) (ppBlkVEmbed_inj B c W) C hC).2 f3
  have hf4_ev : f4 (ppBlkVEmbed B c W oW) = ev := by
    dsimp only [f4, ev]; rw [hl_C.1 oW]; congr 1; funext i
    have hlt : (ppBlkVEmbed B c W i).val < tb := by dsimp [ppBlkVEmbed, tb, ppBlkTBase]; split_ifs <;> (dsimp; omega)
    rw [hvz.2 _ (by omega), hrz.2 _ (by omega), hf1_ne _ (by omega)]
  have hf4_tail : ∀ w : Fin qB, ((B + c ≤ w.val ∧ w.val < B + (c + 3)) ∨ tb ≤ w.val) → f4 w = f3 w := fun w hw =>
    hl_C.2 w (fun i hi => by have := congrArg Fin.val hi; dsimp [ppBlkVEmbed, tb, ppBlkTBase] at this hw
                             split_ifs at this <;> (dsimp [ppBlkTBase] at this; omega))
  have hcnot2 : ppBlkVEmbed B c W oW ≠ tW 3 (by omega) :=
    Fin.ext_iff.not.mpr (by dsimp [ppBlkVEmbed, tW, tb, ppBlkTBase]; split_ifs <;> (dsimp; omega))
  let f5 := evalPermBits (.gateCNOT (ppBlkVEmbed B c W oW) (tW 3 (by omega)) hcnot2) f4
  have hf5_ne : ∀ w : Fin qB, w.val ≠ tb + 3 → f5 w = f4 w := fun w hw => by
    simp [f5, evalPermBits, show w ≠ tW 3 (by omega) from Fin.ext_iff.not.mpr hw]
  have hf5_unch : ∀ m (hm : m < 10), m ≥ 4 → f5 (tW m hm) = f (tW m hm) := fun m hm hm4 => by
    rw [hf5_ne _ (by dsimp [tW]; omega), hf4_tail _ (Or.inr (by dsimp [tW]; omega)),
      hvz.2 _ (by dsimp [tW]; omega), hrz.2 _ (by dsimp [tW]; omega), hf1_ne _ (by dsimp [tW]; omega)]
  have hf5_zero : ∀ m (hm : 5 ≤ m ∧ m < 10), f5 (tW m hm.2) = false := fun m hm =>
    (hf5_unch m hm.2 (by omega)).trans (hz_off m hm.2 (by omega))
  have hfold : evalPermCircuit (ppBlkG C oW k) f (ppBlkFlagW B c W) =
      evalPermCircuit (liftCircuit (ppBlkFlagWires B c W) (ppBlkFlagWires_inj B c W) ppFlag17Core) f5
        (ppBlkFlagWires B c W 12) := by simp only [ppBlkG, evalPermCircuit_append]; rfl
  have hl_fl := (evalPermCircuit_liftCircuit (ppBlkFlagWires B c W) (ppBlkFlagWires_inj B c W) _
    ppFlag17Core_spec.1).2 f5
  rw [hfold, hl_fl.1 12, ppFlag17Core_spec.2.2 _ (hf5_zero 5 (by omega)) (hf5_zero 6 (by omega))
    (hf5_zero 7 (by omega)) (hf5_zero 8 (by omega)) (hf5_zero 9 (by omega))]
  have hwd : ∀ j : Fin 3, f5 ⟨B + c + j.val, by dsimp [ppBlkQ]; omega⟩ = d j := fun j => by
    rw [hf5_ne _ (by dsimp [tb, ppBlkTBase]; omega), hf4_tail _ (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩),
      hvz.2 _ (by dsimp [tb, ppBlkTBase]; omega), hrz.2 _ (by dsimp [tb, ppBlkTBase]; omega),
      hf1_ne _ (by dsimp [tb, ppBlkTBase]; omega)]; dsimp [d, v]; congr 1; exact Fin.ext (by dsimp; omega)
  have hw4 : f5 (tW 3 (by omega)) = ev := by
    dsimp only [f5, evalPermBits]; rw [Function.update_self, hf4_ev, hf4_tail _ (Or.inr (by dsimp [tW]; omega)),
      hvz.2 _ (by dsimp [tW]; omega), hrz.2 _ (by dsimp [tW]; omega), hf1_ne _ (by dsimp [tW]; omega),
      hz_off 3 (by omega) (by omega), Bool.false_xor]
  have hw5 : f5 (tW 1 (by omega)) = decide (r.val = 0) := by
    rw [hf5_ne _ (by dsimp [tW]; omega), hf4_tail _ (Or.inr (by dsimp [tW]; omega)),
      hvz.2 _ (by dsimp [tW]; omega), hf2_rz]
  have hw6 : f5 (tW 0 (by omega)) = v ⟨0, by omega⟩ := by
    rw [hf5_ne _ (by dsimp [tW]; omega), hf4_tail _ (Or.inr (by dsimp [tW]; omega)),
      hvz.2 _ (by dsimp [tW]; omega), hrz.2 _ (by dsimp [tW]; omega), hf1_v0]
  have hw7 : f5 (tW 2 (by omega)) = decide (∀ j : Fin (c + 3), 1 ≤ j.val → j.val ≤ k.val → v j = false) := by
    rw [hf5_ne _ (by dsimp [tW]; omega), hf4_tail _ (Or.inr (by dsimp [tW]; omega)), hf3_vz]
  change (if f5 (tW 4 (by omega)) then
      if !f5 ⟨B + c + (0 : Fin 3).val, _⟩ then !f5 (tW 3 (by omega))
      else !f5 ⟨B + c + (2 : Fin 3).val, _⟩ || (f5 ⟨B + c + (1 : Fin 3).val, _⟩ && f5 (tW 1 (by omega)))
    else f5 (tW 0 (by omega)) && !f5 (tW 2 (by omega))) = _
  rw [hf5_unch 4 (by omega) (le_refl 4), hw4, hw5, hw6, hw7, hwd 0, hwd 1, hwd 2]; rfl
/-- Hadamard-sandwiched phase-kickback circuit block at scale `2^{-k}` for classical `C`. -/
def ppBlkCircuit {B c W : ℕ} (C : List (QuantumGate (B + c + W))) (oW : Fin (B + c + W))
    (k : Fin (c + 3)) : List (QuantumGate (ppBlkQ B c W)) :=
  let G := ppBlkG C oW k; let P := G ++ [.gateZ (ppBlkFlagW B c W)] ++ G.reverse
  let hadS := tensorSliceCircuit (ppBlkSEquiv B c W) (fun _ => [.gateH 0])
  [.gateH (ppBlkOutW B c W)] ++ (hadS ++ P ++ hadS) ++ [.gateH (ppBlkOutW B c W)]
/-- Gate-count bound and exact matrix entries `(1/2)(2^{-k} ± β)` of `ppBlkCircuit`. -/
theorem ppBlkCircuit_spec {B c W : ℕ} (C : List (QuantumGate (B + c + W)))
    (hC : ∀ g ∈ C, isClassicalGate g = true) (oW : Fin (B + c + W)) (k : Fin (c + 3)) (xBits : Fin B → Bool) :
    let qBlk := ppBlkQ B c W
    let base0 : Fin (2 ^ qBlk) := bitsEquiv qBlk fun w => if hw : w.val < B then xBits ⟨w.val, hw⟩ else false
    let cnt := (Finset.univ.filter fun r : Fin (2 ^ c) => evalPermCircuit C (fun i =>
        if h1 : i.val < B then xBits ⟨i.val, h1⟩
        else if _h2 : i.val < B + c then r.val.testBit (i.val - B) else false) oW = true).card
    let β : ℝ := ((4 * (2 * (cnt : ℤ) - (2 ^ c : ℤ)) - 2 : ℤ) : ℝ) / (2 : ℝ) ^ (c + 3)
    (ppBlkCircuit C oW k).length ≤ 2 * C.length + 26 * c + 77 ∧
    ∀ y : Fin (2 ^ qBlk),
      (∀ j : Fin (c + 3), (bitsEquiv qBlk).symm y ⟨B + j.val, by dsimp [qBlk, ppBlkQ]; omega⟩ = false) →
      circuitMatrix (ppBlkCircuit C oW k) y base0 =
        if y = base0 then ((1 / 2 : ℝ) : ℂ) * (((2 : ℝ)⁻¹ ^ k.val : ℝ) + β)
        else if y = setBit qBlk (ppBlkOutW B c W) true base0 then ((1 / 2 : ℝ) : ℂ) * (((2 : ℝ)⁻¹ ^ k.val : ℝ) - β)
        else 0 := by
  intro qBlk base0 cnt β
  have hlen : (ppBlkCircuit C oW k).length ≤ 2 * C.length + 26 * c + 77 := by
    have hG := (ppBlkG_classical_len C hC oW k).2
    have hhad : (tensorSliceCircuit (ppBlkSEquiv B c W) (fun _ => [.gateH 0])).length ≤ c + 3 := by
      simpa using tensorSliceCircuit_length (ppBlkSEquiv B c W) (fun _ => [.gateH 0]) (B := 1) (fun _ => le_refl 1)
    simp only [ppBlkCircuit, List.length_append, List.length_singleton, List.length_reverse]; omega
  refine ⟨hlen, fun y hyS => ?_⟩
  let eS := ppBlkSEquiv B c W; let outW := ppBlkOutW B c W; let flW := ppBlkFlagW B c W
  let G := ppBlkG C oW k; let P := G ++ [.gateZ flW] ++ G.reverse
  let hadS := tensorSliceCircuit eS (fun _ => [.gateH 0]); let M := hadS ++ P ++ hadS
  have hP := circuitMatrix_phaseKickback G (ppBlkG_classical_len C hC oW k).1 flW
  have hps_inl : ∀ p g (j : Fin (c + 3)) (u : Fin 1),
      (bitsEquiv qBlk).symm (prodSliceEquiv eS (p, g)) (eS (.inl (j, u))) = (bitsEquiv 1).symm (p j) u :=
    fun _ _ _ _ => by
      change (bitsEquiv (ppBlkQ B c W)).symm (bitsEquiv (ppBlkQ B c W) _) _ = _; rw [Equiv.symm_apply_apply]; simp
  have hps_inr : ∀ p g r, (bitsEquiv qBlk).symm (prodSliceEquiv eS (p, g)) (eS (.inr r)) = g r := fun _ _ _ => by
    change (bitsEquiv (ppBlkQ B c W)).symm (bitsEquiv (ppBlkQ B c W) _) _ = _; rw [Equiv.symm_apply_apply]; simp
  have hprod0 : ∀ z : Fin (2 ^ qBlk),
      (∀ j : Fin (c + 3), (bitsEquiv qBlk).symm z ⟨B + j.val, by dsimp [qBlk, ppBlkQ]; omega⟩ = false) →
      z = prodSliceEquiv eS (fun _ => 0, fun w => (bitsEquiv qBlk).symm z w.1) := fun z hz => by
    apply (bitsEquiv qBlk).symm.injective; funext w
    rcases eS.surjective w with ⟨⟨j, u⟩ | r, rfl⟩
    · rw [hps_inl]; have h0 : (bitsEquiv qBlk).symm z (eS (.inl (j, u))) = false := hz j; rw [h0]; simp [bitsEquiv]
    · rw [hps_inr]; rfl
  have hbaseS : ∀ j : Fin (c + 3), (bitsEquiv qBlk).symm base0 ⟨B + j.val, by dsimp [qBlk, ppBlkQ]; omega⟩ = false :=
    fun _ => by simp [base0]
  let zOf (v : Fin (c + 3) → Bool) (z : Fin (2 ^ qBlk)) : Fin (2 ^ qBlk) :=
    prodSliceEquiv eS (fun j => if v j then 1 else 0, fun w => (bitsEquiv qBlk).symm z w.1)
  have hM_eq : ∀ z₁ z₂ : Fin (2 ^ qBlk),
      (∀ j : Fin (c + 3), (bitsEquiv qBlk).symm z₁ ⟨B + j.val, by dsimp [qBlk, ppBlkQ]; omega⟩ = false) →
      (∀ j : Fin (c + 3), (bitsEquiv qBlk).symm z₂ ⟨B + j.val, by dsimp [qBlk, ppBlkQ]; omega⟩ = false) →
      circuitMatrix M z₁ z₂ =
        if (fun w : { w : Fin qBlk // ¬ (B ≤ w.val ∧ w.val < B + (c + 3)) } => (bitsEquiv qBlk).symm z₁ w.1) =
           (fun w => (bitsEquiv qBlk).symm z₂ w.1) then
          ((1 / 2 : ℝ) : ℂ) ^ (c + 3) * ∑ v : Fin (c + 3) → Bool,
            if evalPermCircuit G ((bitsEquiv qBlk).symm (zOf v z₂)) flW then (-1 : ℂ) else 1
        else 0 := fun z₁ z₂ hz1 hz2 => by
    conv_lhs => rw [hprod0 z₁ hz1, hprod0 z₂ hz2]
    exact hadamard_diag_hadamard_zero eS P (fun x => evalPermCircuit G ((bitsEquiv qBlk).symm x) flW) hP _ _
  have hsb_base : ∀ b : Bool, setBit qBlk outW b base0 = bitsEquiv qBlk
      (fun w => if w = outW then b else if hw : w.val < B then xBits ⟨w.val, hw⟩ else false) := fun b => by
    apply (bitsEquiv qBlk).symm.injective; funext w; rw [Equiv.symm_apply_apply]; by_cases hw : w = outW
    · rw [hw]; simp [bitsEquiv]
    · simp only [hw, ↓reduceIte, bitsEquiv, Equiv.coe_fn_symm_mk]
      rw [testBit_setBit_of_ne _ _ _ _ (Fin.val_ne_of_ne hw)]; change (bitsEquiv qBlk).symm base0 w = _; simp [base0]
  have hbase_outF : setBit qBlk outW false base0 = base0 := by
    rw [hsb_base false]; apply (bitsEquiv qBlk).symm.injective; funext w; simp only [base0, Equiv.symm_apply_apply]
    by_cases hw : w = outW
    · rw [hw]; simp [outW, ppBlkOutW, ppBlkTBase, show ¬ (B + (c + 3) + W + (c + 3) + 4 < B) by omega]
    · simp [hw]
  have hsb_S : ∀ z b, (∀ j : Fin (c + 3), (bitsEquiv qBlk).symm z ⟨B + j.val, by dsimp [qBlk, ppBlkQ]; omega⟩ = false) →
      ∀ j : Fin (c + 3), (bitsEquiv qBlk).symm (setBit qBlk outW b z) ⟨B + j.val, by dsimp [qBlk, ppBlkQ]; omega⟩ =
        false := fun z b hz j => by
    simp only [bitsEquiv, Equiv.coe_fn_symm_mk]
    rw [testBit_setBit_of_ne _ _ _ _ (by dsimp [outW, ppBlkOutW, ppBlkTBase]; omega)]; exact hz j
  have hzv_props : ∀ (v : Fin (c + 3) → Bool) (b : Bool),
      (∀ j : Fin (c + 3), (bitsEquiv qBlk).symm (zOf v (setBit qBlk outW b base0))
        ⟨B + j.val, by dsimp [qBlk, ppBlkQ]; omega⟩ = v j) ∧
      (∀ w : Fin qBlk, ¬ (B ≤ w.val ∧ w.val < B + (c + 3)) →
        (bitsEquiv qBlk).symm (zOf v (setBit qBlk outW b base0)) w =
          (bitsEquiv qBlk).symm (setBit qBlk outW b base0) w) := fun v b =>
    ⟨fun j => by
      rw [show (⟨B + j.val, by dsimp [qBlk, ppBlkQ]; omega⟩ : Fin qBlk) = eS (.inl (j, 0)) from rfl, hps_inl]
      cases v j <;> simp [bitsEquiv],
     fun w hw => by conv_lhs => rw [show w = eS (.inr ⟨w, hw⟩) from rfl]; exact hps_inr _ _ _⟩
  by_cases hy01 : y = base0 ∨ y = setBit qBlk outW true base0
  · have hdiag : ∀ a b : Bool, a ≠ b → circuitMatrix M (setBit qBlk outW a base0) (setBit qBlk outW b base0) = 0 :=
      fun a b hab => by
        rw [hM_eq _ _ (hsb_S base0 a hbaseS) (hsb_S base0 b hbaseS)]
        have hne : (fun w : { w : Fin qBlk // ¬ (B ≤ w.val ∧ w.val < B + (c + 3)) } =>
            (bitsEquiv qBlk).symm (setBit qBlk outW a base0) w.1) ≠
            (fun w => (bitsEquiv qBlk).symm (setBit qBlk outW b base0) w.1) := fun h => by
          have h' := congrFun h ⟨outW, by dsimp [outW, ppBlkOutW, ppBlkTBase]; omega⟩
          rw [hsb_base a, hsb_base b] at h'; simp at h'; exact hab h'
        simp only [hne, ↓reduceIte]
    have hM00 : circuitMatrix M (setBit qBlk outW false base0) (setBit qBlk outW false base0) =
        (((2 : ℝ)⁻¹ ^ k.val : ℝ) : ℂ) := by
      rw [hM_eq _ _ (hsb_S base0 false hbaseS) (hsb_S base0 false hbaseS)]; simp only [↓reduceIte]
      have hsum : (∑ v : Fin (c + 3) → Bool,
          if evalPermCircuit G ((bitsEquiv qBlk).symm (zOf v (setBit qBlk outW false base0))) flW
          then (-1 : ℂ) else 1) = ((2 ^ (c + 3 - k.val) : ℕ) : ℂ) := by
        rw [← refPhase_sum_eq c k]; refine Finset.sum_congr rfl fun v _ => ?_
        have ⟨hzs, hzr⟩ := hzv_props v false
        rw [ppBlkG_eval C hC oW k _ (fun w hw hno => by
          rw [hzr w (by omega), hsb_base false]; dsimp only [outW]; simp [hno, show ¬ w.val < B by omega])]
        have hout_f : (bitsEquiv qBlk).symm (zOf v (setBit qBlk outW false base0)) (ppBlkOutW B c W) = false := by
          change (bitsEquiv qBlk).symm (zOf v (setBit qBlk outW false base0)) outW = false
          rw [hzr _ (by dsimp [outW, ppBlkOutW, ppBlkTBase]; omega), hsb_base false]; simp
        have hzs0 : (bitsEquiv qBlk).symm (zOf v (setBit qBlk outW false base0))
            ⟨B + 0, by dsimp [qBlk, ppBlkQ]; omega⟩ = v ⟨0, by omega⟩ := hzs ⟨0, by omega⟩
        simp only [hout_f, Bool.false_eq_true, ↓reduceIte, hzs, hzs0]
      rw [hsum]; push_cast
      rw [one_div, inv_pow, inv_pow, show (2 : ℂ) ^ (c + 3) = (2 : ℂ) ^ (c + 3 - k.val) * (2 : ℂ) ^ k.val by
        rw [← pow_add, show c + 3 - k.val + k.val = c + 3 by omega]]; field_simp
    have hM11 : circuitMatrix M (setBit qBlk outW true base0) (setBit qBlk outW true base0) = (β : ℂ) := by
      rw [hM_eq _ _ (hsb_S base0 true hbaseS) (hsb_S base0 true hbaseS)]; simp only [↓reduceIte]
      let eDR : (Fin 3 → Bool) × Fin (2 ^ c) ≃ (Fin (c + 3) → Bool) :=
        { toFun := fun ⟨d, r⟩ j => if _ : j.val < c then r.val.testBit j.val else d ⟨j.val - c, by omega⟩
          invFun := fun v => (fun j => v ⟨c + j.val, by omega⟩, bitsEquiv c fun j => v ⟨j.val, by omega⟩)
          left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun j => by simp [show ¬ (c + j.val < c) by omega])
            ((bitsEquiv c).symm.injective (funext fun j => by rw [Equiv.symm_apply_apply]; simp [j.isLt]; rfl))
          right_inv := fun v => funext fun j => by
            by_cases hj : j.val < c
            · simp only [hj, ↓reduceDIte]; exact congrFun (Equiv.symm_apply_apply (bitsEquiv c) _) ⟨j.val, hj⟩
            · simp only [hj, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega) }
      rw [← Equiv.sum_comp eDR, Fintype.sum_prod_type]
      have hsum : (∑ d : Fin 3 → Bool, ∑ r : Fin (2 ^ c),
          if evalPermCircuit G ((bitsEquiv qBlk).symm (zOf (eDR (d, r)) (setBit qBlk outW true base0))) flW
          then (-1 : ℂ) else 1) = ((4 * (2 * (cnt : ℤ) - (2 ^ c : ℤ)) - 2 : ℤ) : ℂ) := by
        rw [← derPhase_sum_eq c]; refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun r _ => ?_
        have ⟨hzs, hzr⟩ := hzv_props (eDR (d, r)) true; let z1 := zOf (eDR (d, r)) (setBit qBlk outW true base0)
        rw [ppBlkG_eval C hC oW k _ (fun w hw hno => by
          rw [hzr w (by omega), hsb_base true]; dsimp only [outW]; simp [hno, show ¬ w.val < B by omega])]
        have hout_t : (bitsEquiv qBlk).symm z1 (ppBlkOutW B c W) = true := by
          change (bitsEquiv qBlk).symm z1 outW = true
          rw [hzr _ (by dsimp [outW, ppBlkOutW, ppBlkTBase]; omega), hsb_base true]; simp
        have hd_eq : ∀ u : Fin 3, (bitsEquiv qBlk).symm z1 ⟨B + (c + u.val), by dsimp [qBlk, ppBlkQ]; omega⟩ = d u :=
          fun u => by rw [hzs ⟨c + u.val, by omega⟩]; simp [eDR, show ¬ (c + u.val < c) by omega]
        have hr_eq : bitsEquiv c (fun j : Fin c =>
            (bitsEquiv qBlk).symm z1 ⟨B + j.val, by dsimp [qBlk, ppBlkQ]; omega⟩) = r :=
          (bitsEquiv c).symm.injective (funext fun j => by
            rw [congrFun (Equiv.symm_apply_apply (bitsEquiv c) _) j, hzs ⟨j.val, by omega⟩]
            change (if hj : j.val < c then r.val.testBit j.val else d ⟨j.val - c, by omega⟩) = (bitsEquiv c).symm r j
            simp only [j.isLt, ↓reduceDIte]; rfl)
        have hC_eq : (fun i : Fin (B + c + W) => (bitsEquiv qBlk).symm z1 (ppBlkVEmbed B c W i)) =
            (fun i => if h1 : i.val < B then xBits ⟨i.val, h1⟩ else if _ : i.val < B + c
              then r.val.testBit (i.val - B) else false) := funext fun i => by
          dsimp only [ppBlkVEmbed]; by_cases h1 : i.val < B
          · simp only [show i.val < B + c by omega, h1, ↓reduceDIte]; rw [hzr _ (by dsimp; omega), hsb_base true]
            simp [show (⟨i.val, _⟩ : Fin qBlk) ≠ outW from
              Fin.ext_iff.not.mpr (by dsimp [outW, ppBlkOutW, ppBlkTBase]; omega), h1]
          · by_cases h2 : i.val < B + c
            · simp only [h1, h2, ↓reduceDIte]
              rw [show (⟨i.val, by dsimp [qBlk, ppBlkQ]; omega⟩ : Fin qBlk) =
                ⟨B + (i.val - B), by dsimp [qBlk, ppBlkQ]; omega⟩ from Fin.ext (by dsimp; omega),
                hzs ⟨i.val - B, by omega⟩]; simp [eDR, show i.val - B < c by omega]
            · simp only [h1, h2, ↓reduceDIte]; rw [hzr _ (by dsimp; omega), hsb_base true]
              simp [show (⟨i.val + 3, _⟩ : Fin qBlk) ≠ outW from
                Fin.ext_iff.not.mpr (by dsimp [outW, ppBlkOutW, ppBlkTBase]; omega), show ¬ (i.val + 3 < B) by omega]
        change (if (if (bitsEquiv qBlk).symm z1 (ppBlkOutW B c W) = true then
            if (!(bitsEquiv qBlk).symm z1 ⟨B + (c + (0 : Fin 3).val), _⟩) = true then
              !evalPermCircuit C (fun i => (bitsEquiv qBlk).symm z1 (ppBlkVEmbed B c W i)) oW
            else !(bitsEquiv qBlk).symm z1 ⟨B + (c + (2 : Fin 3).val), _⟩ ||
              (bitsEquiv qBlk).symm z1 ⟨B + (c + (1 : Fin 3).val), _⟩ &&
                decide ((bitsEquiv c fun j => (bitsEquiv qBlk).symm z1 ⟨B + j.val, _⟩).val = 0)
          else _) = true then (-1 : ℂ) else 1) = _
        simp only [hout_t, ↓reduceIte, hd_eq 0, hd_eq 1, hd_eq 2, hr_eq, hC_eq]
      rw [hsum]; dsimp only [β]; push_cast; rw [one_div, inv_pow]; field_simp
    rcases hy01 with rfl | rfl
    · simp only [↓reduceIte]
      have hsw := hadamard_single_sandwich outW M base0 false (hdiag false true (by decide))
        (hdiag true false (by decide))
      rw [hbase_outF] at hsw hM00; rw [hM00, hM11] at hsw
      dsimp only [ppBlkCircuit, outW] at hsw ⊢; rw [hsw]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    · have hne : setBit qBlk outW true base0 ≠ base0 := fun h => by
        have h' := congrArg (fun z => (bitsEquiv qBlk).symm z outW) h
        rw [hsb_base true] at h'; simp [base0, outW, ppBlkOutW, ppBlkTBase] at h'; rcases h' with ⟨h', _⟩; omega
      have hsw := hadamard_single_sandwich outW M base0 true (hdiag false true (by decide))
        (hdiag true false (by decide))
      rw [hbase_outF] at hsw hM00; rw [hM00, hM11] at hsw
      dsimp only [outW] at hne hsw ⊢; simp only [hne, ↓reduceIte, ppBlkCircuit]; rw [hsw]
      simp only [↓reduceIte]; push_cast; ring
  · push Not at hy01; dsimp only [outW] at hy01; simp only [hy01.1, hy01.2, ↓reduceIte]
    have hdiff : ∃ w : Fin qBlk, w ≠ outW ∧ (bitsEquiv qBlk).symm y w ≠ (bitsEquiv qBlk).symm base0 w := by
      by_contra hall; push Not at hall; cases hbit : (bitsEquiv qBlk).symm y outW
      · apply hy01.1; apply (bitsEquiv qBlk).symm.injective; funext w; by_cases hw : w = outW
        · rw [hw, hbit]; simp [base0, outW, ppBlkOutW, ppBlkTBase, show ¬ (B + (c + 3) + W + (c + 3) + 4 < B) by omega]
        · exact hall w hw
      · apply hy01.2; apply (bitsEquiv qBlk).symm.injective; funext w; by_cases hw : w = outW
        · rw [hw, hbit, hsb_base true]; simp
        · rw [hall w hw, hsb_base true]; simp [hw, base0]
    rcases hdiff with ⟨w₀, hw0_ne, hw0_diff⟩
    have hw0_notS : ¬ (B ≤ w₀.val ∧ w₀.val < B + (c + 3)) := fun hS => by
      have h1 := hyS ⟨w₀.val - B, by omega⟩; have h2 := hbaseS ⟨w₀.val - B, by omega⟩
      rw [show (⟨B + (w₀.val - B), by dsimp [qBlk, ppBlkQ]; omega⟩ : Fin qBlk) = w₀ from Fin.ext (by dsimp; omega)]
        at h1 h2
      exact hw0_diff (h1.trans h2.symm)
    exact hadamard_single_sandwich_offdiag (ppBlkOutW B c W) M y base0 fun a b => by
      rw [hM_eq _ _ (hsb_S y a hyS) (hsb_S base0 b hbaseS)]
      have hne : (fun w : { w : Fin qBlk // ¬ (B ≤ w.val ∧ w.val < B + (c + 3)) } =>
          (bitsEquiv qBlk).symm (setBit qBlk outW a y) w.1) ≠
          (fun w => (bitsEquiv qBlk).symm (setBit qBlk outW b base0) w.1) := fun h => by
        have h' := congrFun h ⟨w₀, hw0_notS⟩; dsimp only [outW] at h'
        have h1 : (bitsEquiv qBlk).symm (setBit qBlk (ppBlkOutW B c W) a y) w₀ = (bitsEquiv qBlk).symm y w₀ := by
          rw [bitsEquiv_symm_setBit, Function.update_of_ne hw0_ne]
        have h2 : (bitsEquiv qBlk).symm (setBit qBlk (ppBlkOutW B c W) b base0) w₀ =
            (bitsEquiv qBlk).symm base0 w₀ := by
          rw [bitsEquiv_symm_setBit, Function.update_of_ne hw0_ne]
        rw [h1, h2] at h'; exact hw0_diff h'
      dsimp only [outW] at hne; exact ite_eq_right_iff.mpr fun h => absurd h hne
/-! ### Generic Wire Embeddings, Uncompute-Check, & Reversible Feynman Compiler -/
/-- Partition `Fin Q` into the image of an injection `ι : α → Fin Q` and its complement. -/
noncomputable def equivOfInj {α : Type*} {Q : ℕ} (ι : α → Fin Q) (hι : Function.Injective ι) :
    α ⊕ { w : Fin Q // ∀ a, ι a ≠ w } ≃ Fin Q where
  toFun | .inl a => ι a | .inr w => w.1
  invFun w := by classical exact if h : ∃ a, ι a = w then .inl h.choose else .inr ⟨w, fun a ha => h ⟨a, ha⟩⟩
  left_inv
    | .inl a => by classical
        have h : ∃ b, ι b = ι a := ⟨a, rfl⟩; simp only [h, ↓reduceDIte]; exact congrArg Sum.inl (hι h.choose_spec)
    | .inr w => by classical have h : ¬ ∃ a, ι a = w.1 := fun ⟨a, ha⟩ => w.2 a ha; simp only [h, ↓reduceDIte]
  right_inv w := by classical by_cases h : ∃ a, ι a = w <;> [exact (by simp only [h, ↓reduceDIte]; exact h.choose_spec);
    simp only [h, ↓reduceDIte]]
/-- Reading an active wire `e (.inl i)` from `basisEquiv e (x, r)` recovers bit `i` of `x`. -/
@[simp] theorem basisEquiv_inl {q₁ q₂ : ℕ} {R : Type*} (e : Fin q₁ ⊕ R ≃ Fin q₂)
    (x : Fin (2 ^ q₁)) (r : R → Bool) (i : Fin q₁) :
    (bitsEquiv q₂).symm (basisEquiv e (x, r)) (e (.inl i)) = (bitsEquiv q₁).symm x i := by simp [basisEquiv]
/-- Reading a spectator wire `e (.inr w)` from `basisEquiv e (x, r)` recovers `r w`. -/
@[simp] theorem basisEquiv_inr {q₁ q₂ : ℕ} {R : Type*} (e : Fin q₁ ⊕ R ≃ Fin q₂)
    (x : Fin (2 ^ q₁)) (r : R → Bool) (w : R) :
    (bitsEquiv q₂).symm (basisEquiv e (x, r)) (e (.inr w)) = r w := by simp [basisEquiv]
/-- A lifted circuit preserves every basis bit outside the image of its wire embedding `ι`. -/
theorem circuitMatrix_lift_preserves {q₁ Q : ℕ} (ι : Fin q₁ → Fin Q) (hι : Function.Injective ι)
    (C : List (QuantumGate q₁)) (w : Fin Q) (hw : ∀ i, ι i ≠ w) (y x : Fin (2 ^ Q))
    (h : circuitMatrix (liftCircuit ι hι C) y x ≠ 0) : (bitsEquiv Q).symm y w = (bitsEquiv Q).symm x w := by
  classical let e := equivOfInj ι hι
  rcases (basisEquiv e).surjective y with ⟨⟨_, rY⟩, rfl⟩; rcases (basisEquiv e).surjective x with ⟨⟨_, rX⟩, rfl⟩
  change circuitMatrix (liftCircuit (fun i => e (.inl i)) (fun _ _ h => Sum.inl.inj (e.injective h)) C) _ _ ≠ 0 at h
  rw [circuitMatrix_liftCircuit e C] at h; have hr : rY = rX := by_contra fun hn => h (by simp [hn])
  rw [show w = e (.inr ⟨w, hw⟩) from rfl, basisEquiv_inr, basisEquiv_inr, hr]
/-- A tensor-slice circuit preserves every spectator wire `e (.inr r)`. -/
theorem circuitMatrix_tensor_preserves {K q₁ Q : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (e : Fin K × Fin q₁ ⊕ R ≃ Fin Q) (C : Fin K → List (QuantumGate q₁)) (r : R) (y x : Fin (2 ^ Q))
    (h : circuitMatrix (tensorSliceCircuit e C) y x ≠ 0) :
    (bitsEquiv Q).symm y (e (.inr r)) = (bitsEquiv Q).symm x (e (.inr r)) := by
  rcases (prodSliceEquiv e).surjective y with ⟨⟨_, rY⟩, rfl⟩; rcases (prodSliceEquiv e).surjective x with ⟨⟨_, rX⟩, rfl⟩
  rw [tensorSliceCircuit_matrix] at h; simp [prodSliceEquiv, show rY = rX from by_contra fun hn => h (by simp [hn])]
/-- A single `CNOT` gate preserves every wire other than its target `t`. -/
theorem circuitMatrix_cnot_preserves {Q : ℕ} (c t : Fin Q) (hct : c ≠ t) (w : Fin Q) (hw : w ≠ t)
    (y x : Fin (2 ^ Q)) (h : circuitMatrix [.gateCNOT c t hct] y x ≠ 0) :
    (bitsEquiv Q).symm y w = (bitsEquiv Q).symm x w := by
  rw [circuitMatrix, circuitMatrix, Matrix.one_mul] at h; dsimp [gateMatrix] at h
  rw [← (by_contra fun hn => h (by simp [hn]) : cnotPerm c t x = y), bitsEquiv_symm_cnotPerm, Function.update_of_ne hw]
/-- Sequential composition preserves invariance of any basis wire `w`. -/
theorem circuitMatrix_append_preserves {Q : ℕ} (C₁ C₂ : List (QuantumGate Q)) (w : Fin Q)
    (h1 : ∀ y x, circuitMatrix C₁ y x ≠ 0 → (bitsEquiv Q).symm y w = (bitsEquiv Q).symm x w)
    (h2 : ∀ y x, circuitMatrix C₂ y x ≠ 0 → (bitsEquiv Q).symm y w = (bitsEquiv Q).symm x w)
    (y x : Fin (2 ^ Q)) (h : circuitMatrix (C₁ ++ C₂) y x ≠ 0) : (bitsEquiv Q).symm y w = (bitsEquiv Q).symm x w := by
  rw [circuitMatrix_append, Matrix.mul_apply] at h; obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (h2 y k (mul_ne_zero_iff.mp hk).1).trans (h1 k x (mul_ne_zero_iff.mp hk).2)
/-- Reversible classical Feynman-path compiler mapping any `{X, Z, CNOT, CCX, H}` circuit into `{X, CNOT, CCX}` gates
tracking the basis state and sign bit. -/
def compileFeynmanRev {q Q : ℕ} : List (QuantumGate q) → (Fin q → Fin Q) → Fin Q → (ℕ → Fin Q) → ℕ →
    List (QuantumGate Q) × (Fin q → Fin Q)
  | [], stW, _, _, _ => ([], stW)
  | .gateX t :: rest, stW, negW, coinW, cIdx =>
      let r := compileFeynmanRev rest stW negW coinW cIdx; (.gateX (stW t) :: r.1, r.2)
  | .gateZ t :: rest, stW, negW, coinW, cIdx =>
      let r := compileFeynmanRev rest stW negW coinW cIdx
      ((if h : stW t ≠ negW then [.gateCNOT (stW t) negW h] else []) ++ r.1, r.2)
  | .gateCNOT c t _ :: rest, stW, negW, coinW, cIdx =>
      let r := compileFeynmanRev rest stW negW coinW cIdx
      ((if h : stW c ≠ stW t then [.gateCNOT (stW c) (stW t) h] else []) ++ r.1, r.2)
  | .gateCCX c₁ c₂ t _ _ :: rest, stW, negW, coinW, cIdx =>
      let r := compileFeynmanRev rest stW negW coinW cIdx
      ((if h : stW c₁ ≠ stW t ∧ stW c₂ ≠ stW t then [.gateCCX (stW c₁) (stW c₂) (stW t) h.1 h.2] else []) ++ r.1, r.2)
  | .gateH t :: rest, stW, negW, coinW, cIdx =>
      let c0 := coinW cIdx; let r := compileFeynmanRev rest (Function.update stW t c0) negW coinW (cIdx + 1)
      ((if h : stW t ≠ negW ∧ c0 ≠ negW then [.gateCCX (stW t) c0 negW h.1 h.2] else []) ++ r.1, r.2)
/-- `compileFeynmanRev` emits only classical gates and never increases gate count. -/
theorem compileFeynmanRev_classical_len {q Q : ℕ} (C : List (QuantumGate q)) :
    ∀ (stW : Fin q → Fin Q) (negW : Fin Q) (coinW : ℕ → Fin Q) (cIdx : ℕ),
    (∀ g ∈ (compileFeynmanRev C stW negW coinW cIdx).1, isClassicalGate g = true) ∧
    (compileFeynmanRev C stW negW coinW cIdx).1.length ≤ C.length := by
  induction C with
  | nil => intro _ _ _ _; exact ⟨(fun _ h => nomatch h), by simp [compileFeynmanRev]⟩
  | cons g rest ih =>
      intro stW negW coinW cIdx
      have hite : ∀ {P : Prop} [Decidable P] (f : P → QuantumGate Q) (l : List (QuantumGate Q)),
          (∀ h, isClassicalGate (f h) = true) → (∀ u ∈ l, isClassicalGate u = true) → l.length ≤ rest.length →
          (∀ u ∈ (if h : P then [f h] else []) ++ l, isClassicalGate u = true) ∧
          ((if h : P then [f h] else []) ++ l).length ≤ rest.length + 1 := fun f l hf hl hlen =>
        ⟨fun u hu => (List.mem_append.mp hu).elim (fun h1 => by split_ifs at h1 <;> simp_all) (hl u),
         by simp only [List.length_append]; split_ifs <;> simp <;> omega⟩
      cases g with
      | gateX _ =>
          have h := ih stW negW coinW cIdx
          exact ⟨fun u hu => (List.mem_cons.mp hu).elim (fun h => h ▸ rfl) (h.1 u), by simp [compileFeynmanRev]; omega⟩
      | gateZ _ | gateCNOT _ _ _ | gateCCX _ _ _ _ _ =>
          have h := ih stW negW coinW cIdx; exact hite _ _ (fun _ => rfl) h.1 h.2
      | gateH t =>
          have h := ih (Function.update stW t (coinW cIdx)) negW coinW (cIdx + 1); exact hite _ _ (fun _ => rfl) h.1 h.2
/-- Exact simulation specification of `compileFeynmanRev` against `evalCircuitPath`. -/
theorem compileFeynmanRev_spec {q Q : ℕ} (C : List (QuantumGate q)) :
    ∀ (stW : Fin q → Fin Q) (negW : Fin Q) (coinW : ℕ → Fin Q) (cIdx : ℕ)
    (f : Fin Q → Bool) (st : Fin (2 ^ q)) (neg : Bool) (coins : List Bool),
    Function.Injective stW → (∀ i, stW i ≠ negW) →
    (∀ a b, a < hadamardCount C → b < hadamardCount C → coinW (cIdx + a) = coinW (cIdx + b) → a = b) →
    (∀ k, k < hadamardCount C → coinW (cIdx + k) ≠ negW) → (∀ k, k < hadamardCount C → ∀ i, stW i ≠ coinW (cIdx + k)) →
    coins.length = hadamardCount C → (∀ i : Fin q, f (stW i) = (bitsEquiv q).symm st i) → f negW = neg →
    (∀ k (hk : k < coins.length), f (coinW (cIdx + k)) = coins[k]) →
      let res := compileFeynmanRev C stW negW coinW cIdx; let f' := evalPermCircuit res.1 f
      let p := evalCircuitPath C (if neg then -1 else 1) st coins
      Function.Injective res.2 ∧
      (∀ i, res.2 i = stW i ∨ ∃ k < hadamardCount C, res.2 i = coinW (cIdx + k)) ∧
      (∀ w, (∀ i, w ≠ stW i) → w ≠ negW → (∀ k < hadamardCount C, w ≠ coinW (cIdx + k)) → f' w = f w) ∧
      (∀ i : Fin q, f' (res.2 i) = (bitsEquiv q).symm p.2 i) ∧ f' negW = decide (p.1 = -1) := by
  induction C with
  | nil =>
      intro stW negW _ _ f st neg _ hst_inj _ _ _ _ _ hst hvneg _
      refine ⟨hst_inj, fun _ => Or.inl rfl, fun _ _ _ _ => rfl, hst, ?_⟩
      cases neg <;> simp [compileFeynmanRev, evalPermCircuit, evalCircuitPath, hvneg]
  | cons g rest ih =>
      intro stW negW coinW cIdx f st neg coins hst_inj hneg hc_inj hc_neg hc_st hclen hst hvneg hcoins
      cases g with
      | gateX t =>
          simp only [hadamardCount] at hc_inj hc_neg hc_st hclen
          have h1 := ih stW negW coinW cIdx (evalPermBits (.gateX (stW t)) f) (flipBit q t st) neg coins
            hst_inj hneg hc_inj hc_neg hc_st hclen
            (fun i => by rw [bitsEquiv_symm_flipBit]; by_cases hi : i = t <;> simp [evalPermBits, hi, hst_inj.ne, hst])
            (by simp [evalPermBits, Ne.symm (hneg t), hvneg])
            (fun k hk => by simp [evalPermBits, Ne.symm (hc_st k (by omega) t), hcoins k hk])
          exact ⟨h1.1, h1.2.1, fun w hw1 hw2 hw3 => (h1.2.2.1 w hw1 hw2 hw3).trans (by simp [evalPermBits, hw1 t]),
            h1.2.2.2.1, h1.2.2.2.2⟩
      | gateZ t =>
          simp only [hadamardCount] at hc_inj hc_neg hc_st hclen; have hne := hneg t
          have hsgn : (if (neg ^^ st.val.testBit t.val) then (-1 : ℤ) else 1) =
              if st.val.testBit t.val then -(if neg then (-1 : ℤ) else 1) else (if neg then (-1 : ℤ) else 1) := by
            cases neg <;> cases st.val.testBit t.val <;> decide
          have h1 := ih stW negW coinW cIdx (evalPermBits (.gateCNOT (stW t) negW hne) f) st
            (neg ^^ st.val.testBit t.val) coins hst_inj hneg hc_inj hc_neg hc_st hclen
            (fun i => by simp [evalPermBits, hneg i, hst i]) (by simp [evalPermBits, hvneg, hst t]; rfl)
            (fun k hk => by simp [evalPermBits, hc_neg k (by omega), hcoins k hk])
          dsimp only; rw [show evalPermCircuit (compileFeynmanRev (.gateZ t :: rest) stW negW coinW cIdx).1 f =
            evalPermCircuit (compileFeynmanRev rest stW negW coinW cIdx).1
              (evalPermBits (.gateCNOT (stW t) negW hne) f) by simp [compileFeynmanRev, hne, evalPermCircuit]]
          simp only [compileFeynmanRev, evalCircuitPath, ← hsgn]
          exact ⟨h1.1, h1.2.1, fun w hw1 hw2 hw3 => (h1.2.2.1 w hw1 hw2 hw3).trans (by simp [evalPermBits, hw2]),
            h1.2.2.2.1, h1.2.2.2.2⟩
      | gateCNOT c t hct =>
          simp only [hadamardCount] at hc_inj hc_neg hc_st hclen; have hne := hst_inj.ne hct
          have h1 := ih stW negW coinW cIdx (evalPermBits (.gateCNOT (stW c) (stW t) hne) f)
            (cnotPerm c t st) neg coins hst_inj hneg hc_inj hc_neg hc_st hclen
            (fun i => by rw [bitsEquiv_symm_cnotPerm]; by_cases hi : i = t <;> simp [evalPermBits, hi, hst_inj.ne, hst])
            (by simp [evalPermBits, Ne.symm (hneg t), hvneg])
            (fun k hk => by simp [evalPermBits, Ne.symm (hc_st k (by omega) t), hcoins k hk])
          dsimp only; rw [show evalPermCircuit (compileFeynmanRev (.gateCNOT c t hct :: rest) stW negW coinW cIdx).1 f =
            evalPermCircuit (compileFeynmanRev rest stW negW coinW cIdx).1
              (evalPermBits (.gateCNOT (stW c) (stW t) hne) f) by simp [compileFeynmanRev, hne, evalPermCircuit]]
          simp only [compileFeynmanRev, evalCircuitPath]
          exact ⟨h1.1, h1.2.1, fun w hw1 hw2 hw3 => (h1.2.2.1 w hw1 hw2 hw3).trans (by simp [evalPermBits, hw1 t]),
            h1.2.2.2.1, h1.2.2.2.2⟩
      | gateCCX c₁ c₂ t h₁ h₂ =>
          simp only [hadamardCount] at hc_inj hc_neg hc_st hclen
          have hne : stW c₁ ≠ stW t ∧ stW c₂ ≠ stW t := ⟨hst_inj.ne h₁, hst_inj.ne h₂⟩
          have h1 := ih stW negW coinW cIdx (evalPermBits (.gateCCX (stW c₁) (stW c₂) (stW t) hne.1 hne.2) f)
            (ccxPerm c₁ c₂ t st) neg coins hst_inj hneg hc_inj hc_neg hc_st hclen
            (fun i => by rw [bitsEquiv_symm_ccxPerm]; by_cases hi : i = t <;> simp [evalPermBits, hi, hst_inj.ne, hst])
            (by simp [evalPermBits, Ne.symm (hneg t), hvneg])
            (fun k hk => by simp [evalPermBits, Ne.symm (hc_st k (by omega) t), hcoins k hk])
          dsimp only
          rw [show evalPermCircuit (compileFeynmanRev (.gateCCX c₁ c₂ t h₁ h₂ :: rest) stW negW coinW cIdx).1 f =
            evalPermCircuit (compileFeynmanRev rest stW negW coinW cIdx).1
              (evalPermBits (.gateCCX (stW c₁) (stW c₂) (stW t) hne.1 hne.2) f) by
            simp [compileFeynmanRev, hne.1, hne.2, evalPermCircuit]]
          simp only [compileFeynmanRev, evalCircuitPath]
          exact ⟨h1.1, h1.2.1, fun w hw1 hw2 hw3 => (h1.2.2.1 w hw1 hw2 hw3).trans (by simp [evalPermBits, hw1 t]),
            h1.2.2.2.1, h1.2.2.2.2⟩
      | gateH t =>
          cases coins with
          | nil => simp [hadamardCount] at hclen
          | cons b cs =>
              simp only [hadamardCount, List.length_cons] at hc_inj hc_neg hc_st hclen
              have hne : stW t ≠ negW ∧ coinW cIdx ≠ negW := ⟨hneg t, by simpa using hc_neg 0 (by omega)⟩
              have hvb : f (coinW cIdx) = b := by have h0 := hcoins 0 (by simp); simpa using h0
              have hsgn : (if (neg ^^ (st.val.testBit t.val && b)) then (-1 : ℤ) else 1) =
                  if st.val.testBit t.val && b then -(if neg then (-1 : ℤ) else 1)
                  else (if neg then (-1 : ℤ) else 1) := by cases neg <;> cases (st.val.testBit t.val && b) <;> decide
              have hst'_inj : Function.Injective (Function.update stW t (coinW cIdx)) := fun i j hij => by
                by_cases hi : i = t <;> by_cases hj : j = t
                · exact hi.trans hj.symm
                · subst hi; simp [Function.update_self, Function.update_of_ne hj] at hij
                  exact absurd hij.symm (by simpa using hc_st 0 (by omega) j)
                · subst hj; simp [Function.update_self, Function.update_of_ne hi] at hij
                  exact absurd hij (by simpa using hc_st 0 (by omega) i)
                · simp [Function.update_of_ne hi, Function.update_of_ne hj] at hij; exact hst_inj hij
              have h1 := ih (Function.update stW t (coinW cIdx)) negW coinW (cIdx + 1)
                (evalPermBits (.gateCCX (stW t) (coinW cIdx) negW hne.1 hne.2) f)
                (setBit q t b st) (neg ^^ (st.val.testBit t.val && b)) cs hst'_inj
                (fun i => by by_cases hi : i = t <;> simp [hi, hne.2, hneg i])
                (fun a b' ha hb heq => by
                  have := hc_inj (a + 1) (b' + 1) (by omega) (by omega) (by
                    rw [show cIdx + (a + 1) = cIdx + 1 + a by omega,
                      show cIdx + (b' + 1) = cIdx + 1 + b' by omega]; exact heq); omega)
                (fun k hk => by rw [show cIdx + 1 + k = cIdx + (k + 1) by omega]; exact hc_neg (k + 1) (by omega))
                (fun k hk i => by
                  by_cases hi : i = t
                  · rw [hi, Function.update_self]; intro heq
                    have := hc_inj 0 (k + 1) (by omega) (by omega)
                      (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using heq); omega
                  · rw [Function.update_of_ne hi, show cIdx + 1 + k = cIdx + (k + 1) by omega]
                    exact hc_st (k + 1) (by omega) i)
                (by omega)
                (fun i => by
                  by_cases hi : i = t
                  · rw [hi, Function.update_self]; simp [evalPermBits, hne.2, hvb, bitsEquiv]
                  · rw [Function.update_of_ne hi]
                    simp only [evalPermBits, Function.update_of_ne (hneg i), hst i, bitsEquiv, Equiv.coe_fn_symm_mk]
                    exact (testBit_setBit_of_ne _ _ _ _ (Fin.val_ne_of_ne hi)).symm)
                (by simp [evalPermBits, hvneg, hst t, hvb]; rfl)
                (fun k hk => by
                  have hne_k : coinW (cIdx + 1 + k) ≠ negW := by
                    rw [show cIdx + 1 + k = cIdx + (k + 1) by omega]; exact hc_neg (k + 1) (by omega)
                  simp only [evalPermBits, Function.update_of_ne hne_k]; have hck := hcoins (k + 1) (by simp; omega)
                  rw [List.getElem_cons_succ, show cIdx + (k + 1) = cIdx + 1 + k by omega] at hck; exact hck)
              dsimp only
              rw [show evalPermCircuit (compileFeynmanRev (.gateH t :: rest) stW negW coinW cIdx).1 f =
                evalPermCircuit (compileFeynmanRev rest (Function.update stW t (coinW cIdx)) negW coinW (cIdx + 1)).1
                  (evalPermBits (.gateCCX (stW t) (coinW cIdx) negW hne.1 hne.2) f) by
                simp [compileFeynmanRev, hne.1, hne.2, evalPermCircuit]]
              simp only [compileFeynmanRev, evalCircuitPath, ← hsgn]
              refine ⟨h1.1, fun i => ?_, fun w hw1 hw2 hw3 => ?_, h1.2.2.2.1, h1.2.2.2.2⟩
              · rcases h1.2.1 i with h | ⟨k, hk, heq⟩
                · by_cases hi : i = t
                  · rw [hi] at h ⊢; right; exact ⟨0, by simp [hadamardCount], by simpa using h⟩
                  · left; simpa [hi] using h
                · right; exact ⟨k + 1, by simp [hadamardCount]; omega,
                    by rwa [show cIdx + (k + 1) = cIdx + 1 + k by omega]⟩
              · refine (h1.2.2.1 w (fun i => by
                    by_cases hi : i = t
                    · rw [hi, Function.update_self]; simpa using hw3 0 (by simp [hadamardCount])
                    · rw [Function.update_of_ne hi]; exact hw1 i) hw2 (fun k hk => by
                  rw [show cIdx + 1 + k = cIdx + (k + 1) by omega]
                  exact hw3 (k + 1) (by simp [hadamardCount]; omega))).trans ?_
                simp [evalPermBits, hw2]

end PNP.QuantumAdviceGentlePostselCore
