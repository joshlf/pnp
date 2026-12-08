/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NonHermitianSubspaceIterationCore
import PNP.IncoherentMatrixCompletionLowerBoundCore
import PNP.ConvexRecoveryPhaseTransitionAtlas
import PNP.CRPWAtomicDescentConeWidthCore
import PNP.ALMTStatisticalDimensionPhaseTheorem
import PNP.CDD09DeterministicL2InstanceGapCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Noisy Frobenius Matrix-Completion Stability & Non-Hermitian Schur-Convergence Atlas

This atlas module (`0` direct `import Mathlib.*` imports) synthesizes non-Hermitian subspace
iteration Schur-vector convergence, incoherent matrix-completion lower bounds, and noisy
Frobenius matrix-completion stability:

1. **Noisy Frobenius Matrix-Completion Stability (`Candès–Plan '10`, *Proc. IEEE*
   `doi:10.1109/JPROC.2009.2035722`):**
   - `candes_plan_10_noisy_frobenius_stability`: Constrained noisy nuclear-norm minimization
     (`min ‖X‖_*` subject to `‖R_Ω(X - Y_obs)‖_F ≤ δ`) achieves explicit linear Frobenius recovery
     error `‖X̂ - M‖_F ≤ (2 C_T + 2 (C_T + 1) (‖Y‖_F + α C_T) / (1 - (β + α C_T))) δ` in ANY
     orthonormal operator basis `{W_a}` under an inexact dual certificate `Y ∈ range(R_Ω)` and
     restricted injectivity `‖P_T(H)‖_F ≤ C_T ‖R_Ω(P_T(H))‖_F`.
   - `candes_plan_10_unconstrained_lagrangian_stability`: Unconstrained nuclear-norm penalized
     least squares (`min (1/2) ‖R_Ω(X - Y_obs)‖_F² + μ ‖X‖_*`) achieves explicit deterministic
     Frobenius stability `‖X̂ - M‖_F ≤ 2 C_T K + (C_T + 1) K² / (2 μ (1 - (β + α C_T)))` where
     `K = δ + μ (‖Y‖_F + α C_T)`.
   - `candes_plan_10_oracle_noise_floor`: Minimax lower bound proving no estimator can beat
     `δ / (2 √p_eff)` against tangent-aligned noise perturbations.
   - `candes_plan_10_concrete_noisy_witness`: Concrete `2 × 2` rank-1 exact-rational noisy
     stability & oracle-floor witness.
2. **Live Cross-Domain Bridges (`CRPW '12`, `ALMT '14`, `CDD '09`, `ConvexRecoveryPhaseTransitionAtlas`,
   & Four Complexity Barriers):**
   - `subspace_completion_convex_recovery_bridge`: Unifies `PNP.NonHermitianSubspaceIterationCore`
     and `PNP.IncoherentMatrixCompletionLowerBoundCore` with `CRPWAtomicDescentConeWidthCore`,
     `ALMTStatisticalDimensionPhaseTheorem`, `CDD09DeterministicL2InstanceGapCore`, and
     `ConvexRecoveryPhaseTransitionAtlas`.
   - `subspace_completion_four_barriers_bridge`: Directly invokes all four live complexity-barrier
     declarations (`three_barriers_p_vs_np_synthesis`, `razborov_rudich_natural_proofs_barrier`,
     `vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`, and
     `v0_vtc0_vnc1_unconditional_witnessing_contrast`) without Peano consistency assumptions.
3. **Unconditional Peano-Free Synthesis & Strictly Isolated Peano Capstone:**
   - `subspace_completion_peano_free_synthesis`: Completely Peano-free synthesis across all three
     modules and live repository pillars.
   - `subspace_completion_peano_capstone`: Strictly isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to the single final capstone
     linking into `PNP.GrandBarrierSynthesis` and `PNP.ConvexRecoveryPhaseTransitionAtlas`.

## Prior-Art Deduplication

Builds strictly past:
- `https://github.com/facebookresearch/atlas-lean` (`WantedExt/Analysis/SubspaceIterationWanted.lean`),
- `https://github.com/TauCetiProject/TauCeti` (`SubspaceIteration.lean`), and
- `https://github.com/google-deepmind/formal-papers` (`CandesRecht.lean`, `GolfingScheme.lean`,
  `CandesRechtFdn/{ExactRecovery,DualCertificate}.lean`, and `CouponCollectorTails.lean`),
formalizing noisy constrained & Lagrangian Frobenius stability (`Candès–Plan '10`) over general
orthonormal operator bases (`Gross '11`), non-Hermitian Schur-vector phase convergence
(`Stewart '76`, `Saad '11`), and the `Ω(μ₀ n r log n)` coupon-collector lower bound
(`Candès–Tao '10`).
-/

set_option autoImplicit false

namespace PNP.NoisyCompletionAndSchurConvergenceAtlas

open scoped BigOperators Matrix
open PNP.NonHermitianSubspaceIterationCore
open PNP.IncoherentMatrixCompletionLowerBoundCore

/-! ## Section 1: `Candès–Plan '10` Noisy Frobenius Matrix-Completion Stability -/

section CandesPlanNoisyStability

/-- Subtraction linearity of the operator-basis sampling operator `opBasisSampleOp`. -/
theorem opBasisSampleOp_sub {n d : ℕ} (W : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (Ω : Finset (Fin d)) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    opBasisSampleOp W Ω (X - Y) = opBasisSampleOp W Ω X - opBasisSampleOp W Ω Y := by
  simp only [opBasisSampleOp, frobInner_sub_right, sub_smul, Finset.sum_sub_distrib]

/-- Scalar-multiplication linearity of `opBasisSampleOp`. -/
theorem opBasisSampleOp_smul {n d : ℕ} (W : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (Ω : Finset (Fin d)) (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    opBasisSampleOp W Ω (c • X) = c • opBasisSampleOp W Ω X := by
  simp only [opBasisSampleOp, frobInner_smul_right, Finset.smul_sum, smul_smul]

/-- Helper: negation invariance of `frobNorm`. -/
theorem frobNorm_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (-A) = frobNorm A := by
  have h : -A = (-1 : ℝ) • A := by ext i j; simp
  rw [h, frobNorm_smul]; norm_num

/-- Helper: triangle inequality for Frobenius norm of a difference `‖A - B‖_F ≤ ‖A‖_F + ‖B‖_F`. -/
theorem frobNorm_sub_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [sub_eq_add_neg]
  exact (frobNorm_add_le A (-B)).trans (by rw [frobNorm_neg])

/-- Helper: under restricted injectivity `‖P_T H‖_F ≤ C_T ‖R_Ω(P_T H)‖_F` and orthonormal basis
`W`, `‖P_T H‖_F ≤ C_T * (‖R_Ω H‖_F + ‖P_T^⊥ H‖_*)`. -/
theorem candes_plan_tangent_bound {n d : ℕ} {W : Fin d → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsOrthonormalOpBasis W) (Ω : Finset (Fin d))
    (P_U P_V H : Matrix (Fin n) (Fin n) ℝ) {C_T : ℝ} (hCT : 0 ≤ C_T)
    (hInj : frobNorm (projT P_U P_V H) ≤
      C_T * frobNorm (opBasisSampleOp W Ω (projT P_U P_V H))) :
    frobNorm (projT P_U P_V H) ≤
      C_T * (frobNorm (opBasisSampleOp W Ω H) + nuclearNorm (projTPerp P_U P_V H)) := by
  have hsplit : opBasisSampleOp W Ω (projT P_U P_V H) =
      opBasisSampleOp W Ω H - opBasisSampleOp W Ω (projTPerp P_U P_V H) := by
    have hsum : opBasisSampleOp W Ω (projT P_U P_V H) +
        opBasisSampleOp W Ω (projTPerp P_U P_V H) = opBasisSampleOp W Ω H := by
      rw [← opBasisSampleOp_add, projT_add_projTPerp]
    exact eq_sub_of_add_eq hsum
  have htri : frobNorm (opBasisSampleOp W Ω (projT P_U P_V H)) ≤
      frobNorm (opBasisSampleOp W Ω H) + nuclearNorm (projTPerp P_U P_V H) := by
    rw [hsplit]
    have h1 := frobNorm_sub_le (opBasisSampleOp W Ω H)
      (opBasisSampleOp W Ω (projTPerp P_U P_V H))
    have h2 : frobNorm (opBasisSampleOp W Ω (projTPerp P_U P_V H)) ≤
        frobNorm (projTPerp P_U P_V H) := frobNorm_opBasisSampleOp_le hW Ω _
    have h3 : frobNorm (projTPerp P_U P_V H) ≤ nuclearNorm (projTPerp P_U P_V H) :=
      frobNorm_le_nuclearNorm _
    linarith
  exact hInj.trans (mul_le_mul_of_nonneg_left htri hCT)

/-- Helper: inexact dual certificate lower bound on `‖M + H‖_* - ‖M‖_*` in terms of `‖P_T^⊥ H‖_*`
and `‖R_Ω H‖_F`, common core of both `Candès–Plan '10` Theorem 7 (constrained) and Theorem 10
(unconstrained nuclear-norm penalized least squares). -/
theorem candes_plan_dual_pinching_lower_bound {n d r : ℕ}
    {W : Fin d → Matrix (Fin n) (Fin n) ℝ} (hW : IsOrthonormalOpBasis W) (Ω : Finset (Fin d))
    {U V : Fin r → (Fin n → ℝ)} (hU : IsOrthonormalFamily U) (hV : IsOrthonormalFamily V)
    (σ : Fin r → ℝ) (hσ : ∀ k, 0 ≤ σ k)
    (Y : Matrix (Fin n) (Fin n) ℝ) (hY_range : opBasisSampleOp W Ω Y = Y)
    {α β C_T : ℝ} (hα : 0 ≤ α) (_hβ : 0 ≤ β) (hCT : 0 ≤ C_T)
    (hYT : frobNorm (projT (orthoProjMat U) (orthoProjMat V) Y -
        ∑ k : Fin r, Matrix.vecMulVec (U k) (V k)) ≤ α)
    (hYPerp : matOpNorm (projTPerp (orthoProjMat U) (orthoProjMat V) Y) ≤ β)
    (H : Matrix (Fin n) (Fin n) ℝ)
    (hInj : frobNorm (projT (orthoProjMat U) (orthoProjMat V) H) ≤
      C_T * frobNorm (opBasisSampleOp W Ω (projT (orthoProjMat U) (orthoProjMat V) H))) :
    let M := ∑ k : Fin r, σ k • Matrix.vecMulVec (U k) (V k)
    let P_U := orthoProjMat U
    let P_V := orthoProjMat V
    (1 - (β + α * C_T)) * nuclearNorm (projTPerp P_U P_V H) -
        (frobNorm Y + α * C_T) * frobNorm (opBasisSampleOp W Ω H) ≤
      nuclearNorm (M + H) - nuclearNorm M := by
  intro M P_U P_V
  let E := ∑ k : Fin r, Matrix.vecMulVec (U k) (V k)
  have hUsym : P_Uᵀ = P_U := orthoProjMat_transpose U
  have hUidem : P_U * P_U = P_U := orthoProjMat_mul_self hU
  have hVsym : P_Vᵀ = P_V := orthoProjMat_transpose V
  have hVidem : P_V * P_V = P_V := orthoProjMat_mul_self hV
  have hPT : frobNorm (projT P_U P_V H) ≤
      C_T * (frobNorm (opBasisSampleOp W Ω H) + nuclearNorm (projTPerp P_U P_V H)) :=
    candes_plan_tangent_bound hW Ω P_U P_V H hCT hInj
  -- Bound `|⟨Y, H⟩_F| ≤ ‖Y‖_F * ‖R_Ω H‖_F`:
  have hYH : -(frobNorm Y * frobNorm (opBasisSampleOp W Ω H)) ≤ frobInner Y H := by
    have h1 : frobInner Y H = frobInner Y (opBasisSampleOp W Ω H) := by
      conv_lhs => rw [← hY_range]
      exact frobInner_opBasisSampleOp_selfAdj W Ω Y H
    rw [h1]
    exact (abs_le.1 (abs_frobInner_le_frobNorm_mul Y (opBasisSampleOp W Ω H))).1
  -- Decompose `⟨E, P_T H⟩ = ⟨Y, H⟩ + ⟨E - P_T Y, P_T H⟩ - ⟨P_T^⊥ Y, P_T^⊥ H⟩`:
  have hE_decomp : frobInner E (projT P_U P_V H) =
      frobInner Y H + frobInner (E - projT P_U P_V Y) (projT P_U P_V H) -
        frobInner (projTPerp P_U P_V Y) (projTPerp P_U P_V H) := by
    have hYH_split : frobInner Y H =
        frobInner (projT P_U P_V Y) (projT P_U P_V H) +
          frobInner (projTPerp P_U P_V Y) (projTPerp P_U P_V H) := by
      have horth := frobInner_projT_orthogonal hUsym hUidem hVsym hVidem
      have h1 : frobInner Y H = frobInner (projT P_U P_V Y + projTPerp P_U P_V Y)
          (projT P_U P_V H + projTPerp P_U P_V H) := by
        rw [projT_add_projTPerp, projT_add_projTPerp]
      rw [h1, frobInner_add_left, frobInner_add_right, frobInner_add_right,
        (horth Y H).1, frobInner_comm (projTPerp P_U P_V Y) (projT P_U P_V H), (horth H Y).1]
      ring
    rw [hYH_split, frobInner_sub_left]
    ring
  have hterm1 : -(α * (C_T * (frobNorm (opBasisSampleOp W Ω H) +
        nuclearNorm (projTPerp P_U P_V H)))) ≤
      frobInner (E - projT P_U P_V Y) (projT P_U P_V H) := by
    have hcs := (abs_le.1 (abs_frobInner_le_frobNorm_mul (E - projT P_U P_V Y)
      (projT P_U P_V H))).1
    have hsym : frobNorm (E - projT P_U P_V Y) = frobNorm (projT P_U P_V Y - E) := by
      have : E - projT P_U P_V Y = -(projT P_U P_V Y - E) := by ext i j; simp
      rw [this, frobNorm_neg]
    have hprod : frobNorm (E - projT P_U P_V Y) * frobNorm (projT P_U P_V H) ≤
        α * (C_T * (frobNorm (opBasisSampleOp W Ω H) + nuclearNorm (projTPerp P_U P_V H))) := by
      rw [hsym]
      exact mul_le_mul hYT hPT (frobNorm_nonneg _) hα
    linarith
  have hterm2 : frobInner (projTPerp P_U P_V Y) (projTPerp P_U P_V H) ≤
      β * nuclearNorm (projTPerp P_U P_V H) := by
    rw [frobInner_comm]
    have h1 := (abs_le.1 (abs_frobInner_le_nuclearNorm_mul_opNorm (projTPerp P_U P_V H)
      (projTPerp P_U P_V Y))).2
    have h2 : nuclearNorm (projTPerp P_U P_V H) * matOpNorm (projTPerp P_U P_V Y) ≤
        nuclearNorm (projTPerp P_U P_V H) * β :=
      mul_le_mul_of_nonneg_left hYPerp (nuclearNorm_nonneg _)
    linarith
  have hpinch := rfp10_nuclearNorm_pinching hU hV σ hσ H
  dsimp only at hpinch
  linarith

/-- **Candès–Plan '10 Theorem 7 (Noisy Constrained Nuclear-Norm Frobenius Stability):**
In ANY orthonormal operator basis `{W_a}` with sampling subset `Ω`, let
`M = ∑_{k < r} σ_k u_k v_kᵀ` (`σ_k ≥ 0`), and suppose:
1. Noisy observation `Y_obs` satisfies `‖R_Ω(M - Y_obs)‖_F ≤ δ` (`δ ≥ 0`);
2. Estimator `X̂` is feasible (`‖R_Ω(X̂ - Y_obs)‖_F ≤ δ`) and achieves `‖X̂‖_* ≤ ‖M‖_*`;
3. `R_Ω` satisfies restricted injectivity `‖P_T(H)‖_F ≤ C_T ‖R_Ω(P_T(H))‖_F` on `T`;
4. `Y ∈ range(R_Ω)` is an inexact dual certificate with `‖P_T(Y) - E‖_F ≤ α`,
   `‖P_T^⊥(Y)‖_op ≤ β`, and margin `γ = 1 - (β + α C_T) > 0`.

Then the off-support nuclear norm and total Frobenius error satisfy the explicit linear stability
bounds:
- `‖P_T^⊥(X̂ - M)‖_* ≤ (2 (‖Y‖_F + α C_T) / γ) · δ`, and
- `‖X̂ - M‖_F ≤ (2 C_T + 2 (C_T + 1) (‖Y‖_F + α C_T) / γ) · δ`. -/
theorem candes_plan_10_noisy_frobenius_stability {n d r : ℕ}
    {W : Fin d → Matrix (Fin n) (Fin n) ℝ} (hW : IsOrthonormalOpBasis W) (Ω : Finset (Fin d))
    {U V : Fin r → (Fin n → ℝ)} (hU : IsOrthonormalFamily U) (hV : IsOrthonormalFamily V)
    (σ : Fin r → ℝ) (hσ : ∀ k, 0 ≤ σ k)
    (Y_obs XHat Y : Matrix (Fin n) (Fin n) ℝ) (hY_range : opBasisSampleOp W Ω Y = Y)
    {δ α β C_T : ℝ} (_hδ : 0 ≤ δ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hCT : 0 ≤ C_T)
    (hNoiseM : frobNorm (opBasisSampleOp W Ω
      ((∑ k : Fin r, σ k • Matrix.vecMulVec (U k) (V k)) - Y_obs)) ≤ δ)
    (hNoiseX : frobNorm (opBasisSampleOp W Ω (XHat - Y_obs)) ≤ δ)
    (hMin : nuclearNorm XHat ≤ nuclearNorm (∑ k : Fin r, σ k • Matrix.vecMulVec (U k) (V k)))
    (hYT : frobNorm (projT (orthoProjMat U) (orthoProjMat V) Y -
        ∑ k : Fin r, Matrix.vecMulVec (U k) (V k)) ≤ α)
    (hYPerp : matOpNorm (projTPerp (orthoProjMat U) (orthoProjMat V) Y) ≤ β)
    (hInj : ∀ H : Matrix (Fin n) (Fin n) ℝ,
      frobNorm (projT (orthoProjMat U) (orthoProjMat V) H) ≤
        C_T * frobNorm (opBasisSampleOp W Ω (projT (orthoProjMat U) (orthoProjMat V) H)))
    (hGap : β + α * C_T < 1) :
    let M := ∑ k : Fin r, σ k • Matrix.vecMulVec (U k) (V k)
    let γ := 1 - (β + α * C_T)
    nuclearNorm (projTPerp (orthoProjMat U) (orthoProjMat V) (XHat - M)) ≤
      (2 * (frobNorm Y + α * C_T) / γ) * δ ∧
    frobNorm (XHat - M) ≤
      (2 * C_T + 2 * (C_T + 1) * (frobNorm Y + α * C_T) / γ) * δ := by
  intro M γ
  let P_U := orthoProjMat U
  let P_V := orthoProjMat V
  let H := XHat - M
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hRH : frobNorm (opBasisSampleOp W Ω H) ≤ 2 * δ := by
    have hEq : H = (XHat - Y_obs) - (M - Y_obs) := by ext i j; simp [H]
    rw [hEq, opBasisSampleOp_sub]
    have htri := frobNorm_sub_le (opBasisSampleOp W Ω (XHat - Y_obs))
      (opBasisSampleOp W Ω (M - Y_obs))
    linarith
  have hPinch := candes_plan_dual_pinching_lower_bound hW Ω hU hV σ hσ Y hY_range hα hβ hCT
    hYT hYPerp H (hInj H)
  dsimp only at hPinch
  have hMH : M + H = XHat := by simp [H]
  rw [hMH] at hPinch
  have hYα_nonneg : 0 ≤ frobNorm Y + α * C_T :=
    add_nonneg (frobNorm_nonneg Y) (mul_nonneg hα hCT)
  have hPerp_mul : γ * nuclearNorm (projTPerp P_U P_V H) ≤
      2 * (frobNorm Y + α * C_T) * δ := by
    have h1 : (frobNorm Y + α * C_T) * frobNorm (opBasisSampleOp W Ω H) ≤
        (frobNorm Y + α * C_T) * (2 * δ) :=
      mul_le_mul_of_nonneg_left hRH hYα_nonneg
    dsimp [γ]
    linarith
  have hPerp_bound : nuclearNorm (projTPerp P_U P_V H) ≤
      (2 * (frobNorm Y + α * C_T) / γ) * δ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
    linarith
  have hPT_bound : frobNorm (projT P_U P_V H) ≤
      C_T * (2 * δ + nuclearNorm (projTPerp P_U P_V H)) := by
    have h1 := candes_plan_tangent_bound hW Ω P_U P_V H hCT (hInj H)
    have h2 : frobNorm (opBasisSampleOp W Ω H) + nuclearNorm (projTPerp P_U P_V H) ≤
        2 * δ + nuclearNorm (projTPerp P_U P_V H) := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hCT)
  have hTotal : frobNorm H ≤
      (2 * C_T + 2 * (C_T + 1) * (frobNorm Y + α * C_T) / γ) * δ := by
    have htri : frobNorm H ≤ frobNorm (projT P_U P_V H) + frobNorm (projTPerp P_U P_V H) := by
      conv_lhs => rw [← projT_add_projTPerp P_U P_V H]
      exact frobNorm_add_le _ _
    have hf_le_nuc : frobNorm (projTPerp P_U P_V H) ≤ nuclearNorm (projTPerp P_U P_V H) :=
      frobNorm_le_nuclearNorm _
    have hstep : frobNorm H ≤ 2 * C_T * δ + (C_T + 1) * nuclearNorm (projTPerp P_U P_V H) := by
      linarith
    have hmul : (C_T + 1) * nuclearNorm (projTPerp P_U P_V H) ≤
        (C_T + 1) * ((2 * (frobNorm Y + α * C_T) / γ) * δ) :=
      mul_le_mul_of_nonneg_left hPerp_bound (by linarith)
    have halg : 2 * C_T * δ + (C_T + 1) * ((2 * (frobNorm Y + α * C_T) / γ) * δ) =
        (2 * C_T + 2 * (C_T + 1) * (frobNorm Y + α * C_T) / γ) * δ := by ring
    linarith
  exact ⟨hPerp_bound, hTotal⟩

/-- **Candès–Plan '10 Theorem 10 (Unconstrained Nuclear-Norm Regularized Least-Squares Stability):**
For the unconstrained convex estimator minimizing `(1/2) ‖R_Ω(X - Y_obs)‖_F² + μ ‖X‖_*` (`μ > 0`),
under noisy observations `‖R_Ω(M - Y_obs)‖_F ≤ δ`, restricted injectivity `C_T`, and inexact dual
certificate `(Y, α, β)` with `γ = 1 - (β + α C_T) > 0`, letting `K = δ + μ (‖Y‖_F + α C_T)`:
1. Sampled residual bound: `‖R_Ω(X̂ - M)‖_F ≤ 2 K`;
2. Off-support nuclear norm bound: `‖P_T^⊥(X̂ - M)‖_* ≤ K² / (2 μ γ)`;
3. Full Frobenius recovery bound: `‖X̂ - M‖_F ≤ 2 C_T K + (C_T + 1) K² / (2 μ γ)`. -/
theorem candes_plan_10_unconstrained_lagrangian_stability {n d r : ℕ}
    {W : Fin d → Matrix (Fin n) (Fin n) ℝ} (hW : IsOrthonormalOpBasis W) (Ω : Finset (Fin d))
    {U V : Fin r → (Fin n → ℝ)} (hU : IsOrthonormalFamily U) (hV : IsOrthonormalFamily V)
    (σ : Fin r → ℝ) (hσ : ∀ k, 0 ≤ σ k)
    (Y_obs XHat Y : Matrix (Fin n) (Fin n) ℝ) (hY_range : opBasisSampleOp W Ω Y = Y)
    {δ μ α β C_T : ℝ} (hδ : 0 ≤ δ) (hμ : 0 < μ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hCT : 0 ≤ C_T)
    (hNoiseM : frobNorm (opBasisSampleOp W Ω
      ((∑ k : Fin r, σ k • Matrix.vecMulVec (U k) (V k)) - Y_obs)) ≤ δ)
    (hObj : (1 / 2) * frobNormSq (opBasisSampleOp W Ω (XHat - Y_obs)) + μ * nuclearNorm XHat ≤
      (1 / 2) * frobNormSq (opBasisSampleOp W Ω
        ((∑ k : Fin r, σ k • Matrix.vecMulVec (U k) (V k)) - Y_obs)) +
        μ * nuclearNorm (∑ k : Fin r, σ k • Matrix.vecMulVec (U k) (V k)))
    (hYT : frobNorm (projT (orthoProjMat U) (orthoProjMat V) Y -
        ∑ k : Fin r, Matrix.vecMulVec (U k) (V k)) ≤ α)
    (hYPerp : matOpNorm (projTPerp (orthoProjMat U) (orthoProjMat V) Y) ≤ β)
    (hInj : ∀ H : Matrix (Fin n) (Fin n) ℝ,
      frobNorm (projT (orthoProjMat U) (orthoProjMat V) H) ≤
        C_T * frobNorm (opBasisSampleOp W Ω (projT (orthoProjMat U) (orthoProjMat V) H)))
    (hGap : β + α * C_T < 1) :
    let M := ∑ k : Fin r, σ k • Matrix.vecMulVec (U k) (V k)
    let γ := 1 - (β + α * C_T)
    let K := δ + μ * (frobNorm Y + α * C_T)
    frobNorm (opBasisSampleOp W Ω (XHat - M)) ≤ 2 * K ∧
    nuclearNorm (projTPerp (orthoProjMat U) (orthoProjMat V) (XHat - M)) ≤
      K ^ 2 / (2 * μ * γ) ∧
    frobNorm (XHat - M) ≤ 2 * C_T * K + (C_T + 1) * (K ^ 2 / (2 * μ * γ)) := by
  intro M γ K
  let P_U := orthoProjMat U
  let P_V := orthoProjMat V
  let H := XHat - M
  let Z := opBasisSampleOp W Ω (M - Y_obs)
  let RH := opBasisSampleOp W Ω H
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hK : 0 ≤ K := by
    dsimp [K]; exact add_nonneg hδ (mul_nonneg hμ.le (add_nonneg (frobNorm_nonneg Y) (mul_nonneg hα hCT)))
  have hXobs : opBasisSampleOp W Ω (XHat - Y_obs) = RH + Z := by
    have h1 : XHat - Y_obs = H + (M - Y_obs) := by ext i j; simp [H]
    rw [h1, opBasisSampleOp_add]
  have hSqExp : frobNormSq (opBasisSampleOp W Ω (XHat - Y_obs)) =
      frobNormSq RH + 2 * frobInner RH Z + frobNormSq Z := by
    rw [hXobs]
    unfold frobNormSq
    rw [frobInner_add_left, frobInner_add_right, frobInner_add_right, frobInner_comm Z RH]
    ring
  have hCS : -(frobNorm RH * δ) ≤ frobInner RH Z := by
    have h1 := (abs_le.1 (abs_frobInner_le_frobNorm_mul RH Z)).1
    have h2 : frobNorm RH * frobNorm Z ≤ frobNorm RH * δ :=
      mul_le_mul_of_nonneg_left hNoiseM (frobNorm_nonneg RH)
    linarith
  have hPinch := candes_plan_dual_pinching_lower_bound hW Ω hU hV σ hσ Y hY_range hα hβ hCT
    hYT hYPerp H (hInj H)
  dsimp only at hPinch
  have hMH : M + H = XHat := by simp [H]
  rw [hMH] at hPinch
  have hμPinch : μ * (γ * nuclearNorm (projTPerp P_U P_V H) -
      (frobNorm Y + α * C_T) * frobNorm RH) ≤ μ * (nuclearNorm XHat - nuclearNorm M) :=
    mul_le_mul_of_nonneg_left hPinch hμ.le
  -- Combine quadratic expansion, Cauchy–Schwarz, and pinching:
  have hMaster : (1 / 2) * frobNorm RH ^ 2 + μ * γ * nuclearNorm (projTPerp P_U P_V H) ≤
      K * frobNorm RH := by
    have hsqEq : frobNormSq RH = frobNorm RH ^ 2 := (frobNorm_sq RH).symm
    rw [hSqExp, hsqEq] at hObj
    dsimp [K]
    linarith
  have hRH_le : frobNorm RH ≤ 2 * K := by
    have hnonneg : 0 ≤ μ * γ * nuclearNorm (projTPerp P_U P_V H) :=
      mul_nonneg (mul_nonneg hμ.le hγ.le) (nuclearNorm_nonneg _)
    have hquad : (1 / 2) * frobNorm RH ^ 2 ≤ K * frobNorm RH := by linarith
    by_cases h0 : frobNorm RH = 0
    · rw [h0]; linarith
    · have hpos : 0 < frobNorm RH := lt_of_le_of_ne (frobNorm_nonneg RH) (Ne.symm h0)
      nlinarith
  have hPerp_le : nuclearNorm (projTPerp P_U P_V H) ≤ K ^ 2 / (2 * μ * γ) := by
    have hcomp : K * frobNorm RH - (1 / 2) * frobNorm RH ^ 2 ≤ (1 / 2) * K ^ 2 := by
      nlinarith [sq_nonneg (frobNorm RH - K)]
    have h1 : μ * γ * nuclearNorm (projTPerp P_U P_V H) ≤ (1 / 2) * K ^ 2 := by linarith
    have hden : 0 < 2 * μ * γ := by positivity
    rw [le_div_iff₀ hden]
    linarith
  have hTotal : frobNorm H ≤ 2 * C_T * K + (C_T + 1) * (K ^ 2 / (2 * μ * γ)) := by
    have htri : frobNorm H ≤ frobNorm (projT P_U P_V H) + frobNorm (projTPerp P_U P_V H) := by
      conv_lhs => rw [← projT_add_projTPerp P_U P_V H]
      exact frobNorm_add_le _ _
    have hPT := candes_plan_tangent_bound hW Ω P_U P_V H hCT (hInj H)
    have hf_le_nuc : frobNorm (projTPerp P_U P_V H) ≤ nuclearNorm (projTPerp P_U P_V H) :=
      frobNorm_le_nuclearNorm _
    have hmul1 : C_T * (frobNorm RH + nuclearNorm (projTPerp P_U P_V H)) ≤
        C_T * (2 * K + K ^ 2 / (2 * μ * γ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hCT
    linarith
  exact ⟨hRH_le, hPerp_le, hTotal⟩

/-- **Candès–Plan '10 Minimax Oracle Noise Floor (§III.B):**
Given any nonzero tangent-space perturbation `Δ` (`projT P_U P_V Δ = Δ`, `Δ ≠ 0`) with sampled
energy bound `‖R_Ω(Δ)‖_F ≤ √p_eff · ‖Δ‖_F` (`0 < p_eff`), the scaled perturbation
`M_pert = M + (δ / (√p_eff · ‖Δ‖_F)) • Δ` (`δ ≥ 0`) satisfies:
1. `‖R_Ω(M_pert - M)‖_F ≤ δ` (indistinguishable at noise level `δ`),
2. `‖M_pert - M‖_F = δ / √p_eff`, and
3. For EVERY estimator `X̂`, `δ / (2 √p_eff) ≤ max ‖X̂ - M‖_F ‖X̂ - M_pert‖_F`. -/
theorem candes_plan_10_oracle_noise_floor {n d : ℕ}
    (W : Fin d → Matrix (Fin n) (Fin n) ℝ) (Ω : Finset (Fin d))
    (P_U P_V M Δ : Matrix (Fin n) (Fin n) ℝ) (hΔT : projT P_U P_V Δ = Δ) (hΔ0 : Δ ≠ 0)
    {δ p_eff : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p_eff)
    (hSample : frobNorm (opBasisSampleOp W Ω Δ) ≤ Real.sqrt p_eff * frobNorm Δ) :
    let t := δ / (Real.sqrt p_eff * frobNorm Δ)
    let M_pert := M + t • Δ
    projT P_U P_V (M_pert - M) = M_pert - M ∧
    frobNorm (opBasisSampleOp W Ω (M_pert - M)) ≤ δ ∧
    frobNorm (M_pert - M) = δ / Real.sqrt p_eff ∧
    ∀ XHat : Matrix (Fin n) (Fin n) ℝ,
      δ / (2 * Real.sqrt p_eff) ≤ max (frobNorm (XHat - M)) (frobNorm (XHat - M_pert)) := by
  intro t M_pert
  have hΔpos : 0 < frobNorm Δ :=
    lt_of_le_of_ne (frobNorm_nonneg Δ) (fun h => hΔ0 ((frobNorm_eq_zero_iff Δ).1 h.symm))
  have hsp : 0 < Real.sqrt p_eff := Real.sqrt_pos.2 hp
  have ht_nonneg : 0 ≤ t := div_nonneg hδ (mul_pos hsp hΔpos).le
  have hdiff : M_pert - M = t • Δ := by simp [M_pert]
  have hT : projT P_U P_V (M_pert - M) = M_pert - M := by
    rw [hdiff]
    have hsmul : projT P_U P_V (t • Δ) = t • projT P_U P_V Δ := by
      unfold projT
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]
    rw [hsmul, hΔT]
  have hDist : frobNorm (M_pert - M) = δ / Real.sqrt p_eff := by
    rw [hdiff, frobNorm_smul, abs_of_nonneg ht_nonneg]
    dsimp [t]
    field_simp [hsp.ne', hΔpos.ne']
  have hObs : frobNorm (opBasisSampleOp W Ω (M_pert - M)) ≤ δ := by
    rw [hdiff, opBasisSampleOp_smul, frobNorm_smul, abs_of_nonneg ht_nonneg]
    calc t * frobNorm (opBasisSampleOp W Ω Δ)
        ≤ t * (Real.sqrt p_eff * frobNorm Δ) := mul_le_mul_of_nonneg_left hSample ht_nonneg
      _ = δ := by dsimp [t]; field_simp [hsp.ne', hΔpos.ne']
  refine ⟨hT, hObs, hDist, fun XHat => ?_⟩
  have htri : frobNorm (M_pert - M) ≤ frobNorm (XHat - M) + frobNorm (XHat - M_pert) := by
    have heq : M_pert - M = (XHat - M) - (XHat - M_pert) := by ext i j; simp
    rw [heq]
    exact frobNorm_sub_le _ _
  rw [hDist] at htri
  have hle1 : frobNorm (XHat - M) ≤ max (frobNorm (XHat - M)) (frobNorm (XHat - M_pert)) :=
    le_max_left _ _
  have hle2 : frobNorm (XHat - M_pert) ≤ max (frobNorm (XHat - M)) (frobNorm (XHat - M_pert)) :=
    le_max_right _ _
  have hhalf : δ / (2 * Real.sqrt p_eff) = (δ / Real.sqrt p_eff) / 2 := by ring
  linarith

/-- Standard orthonormal matrix-unit basis `E_{a/2, a%2}` on `2 × 2` real matrices. -/
def stdBasis2x2 (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.single ⟨a.val / 2, by omega⟩ ⟨a.val % 2, by omega⟩ (1 : ℝ)

/-- **Concrete `2 × 2` Noisy Frobenius Recovery & Minimax Noise-Floor Witness (`Candès–Plan '10`):**
For `M = diag(1, 0)` with full `2 × 2` standard-basis observations (`C_T = 1`, exact dual
certificate `Y = E = diag(1, 0)`, `α = 0`, `β = 0`, `‖Y‖_F = 1`), any feasible nuclear-norm
minimizer `X̂` (`‖X̂ - Y_obs‖_F ≤ δ`, `‖M - Y_obs‖_F ≤ δ`, `‖X̂‖_* ≤ ‖M‖_*`) satisfies
`‖X̂ - M‖_F ≤ 6 δ`, while the tangent-aligned perturbation `M_pert = diag(1 + δ, 0)` forces
`max ‖X̂ - M‖_F ‖X̂ - M_pert‖_F ≥ δ / 2`. -/
theorem candes_plan_10_concrete_noisy_witness {δ : ℝ} (hδ : 0 ≤ δ) :
    let U : Fin 1 → (Fin 2 → ℝ) := fun _ => ![1, 0]
    let M : Matrix (Fin 2) (Fin 2) ℝ := ∑ k : Fin 1, (1 : ℝ) • Matrix.vecMulVec (U k) (U k)
    (∀ Y_obs XHat : Matrix (Fin 2) (Fin 2) ℝ,
      frobNorm (opBasisSampleOp stdBasis2x2 Finset.univ (M - Y_obs)) ≤ δ →
      frobNorm (opBasisSampleOp stdBasis2x2 Finset.univ (XHat - Y_obs)) ≤ δ →
      nuclearNorm XHat ≤ nuclearNorm M →
      frobNorm (XHat - M) ≤ 6 * δ) ∧
    (∃ M_pert : Matrix (Fin 2) (Fin 2) ℝ,
      frobNorm (opBasisSampleOp stdBasis2x2 Finset.univ (M_pert - M)) ≤ δ ∧
      frobNorm (M_pert - M) = δ ∧
      ∀ XHat : Matrix (Fin 2) (Fin 2) ℝ,
        δ / 2 ≤ max (frobNorm (XHat - M)) (frobNorm (XHat - M_pert))) := by
  intro U M
  have hU : IsOrthonormalFamily U := by
    intro a b
    fin_cases a; fin_cases b
    simp [U, dotProduct, Fin.sum_univ_two]
  have hW : IsOrthonormalOpBasis stdBasis2x2 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [stdBasis2x2, frobInner, Fin.sum_univ_two, Matrix.single_apply]
  have hR_id : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, opBasisSampleOp stdBasis2x2 Finset.univ X = X := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [opBasisSampleOp, stdBasis2x2, frobInner, Fin.sum_univ_four, Fin.sum_univ_two,
        Matrix.single_apply]
  have hEeq : M = ∑ k : Fin 1, Matrix.vecMulVec (U k) (U k) := by simp [M]
  have hE_frob : frobNorm M = 1 := by
    have hsq : frobNormSq M = 1 := by
      simp [M, U, frobNormSq, frobInner, Fin.sum_univ_two]
    unfold frobNorm; rw [hsq, Real.sqrt_one]
  have hM_T : projT (orthoProjMat U) (orthoProjMat U) M = M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, U, projT, orthoProjMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hM_Perp : projTPerp (orthoProjMat U) (orthoProjMat U) M = 0 := by
    have h := projT_add_projTPerp (orthoProjMat U) (orthoProjMat U) M
    rw [hM_T] at h
    exact add_eq_left.1 h
  constructor
  · intro Y_obs XHat hNM hNX hMin
    have hStab := candes_plan_10_noisy_frobenius_stability hW Finset.univ hU hU
      (fun _ => (1 : ℝ)) (fun _ => zero_le_one) Y_obs XHat M (hR_id M) hδ le_rfl le_rfl zero_le_one
      hNM hNX hMin
      (by rw [hM_T, ← hEeq, sub_self, (frobNorm_eq_zero_iff 0).2 rfl])
      (by rw [hM_Perp, matOpNorm_zero])
      (fun H => by rw [hR_id, one_mul])
      (by norm_num)
    have h2 := hStab.2
    rw [hE_frob] at h2
    have hconst : (2 * (1 : ℝ) + 2 * ((1 : ℝ) + 1) * (1 + 0 * 1) / (1 - (0 + 0 * 1))) * δ =
        6 * δ := by ring
    rwa [hconst] at h2
  · have hM0 : M ≠ 0 := by
      intro h0
      have h := congrFun (congrFun h0 0) 0
      simp [M, U] at h
    have hFloor := candes_plan_10_oracle_noise_floor stdBasis2x2 Finset.univ
      (orthoProjMat U) (orthoProjMat U) M M hM_T hM0 hδ zero_lt_one
      (by rw [hR_id, Real.sqrt_one, one_mul])
    refine ⟨M + (δ / (Real.sqrt 1 * frobNorm M)) • M, hFloor.2.1, ?_, ?_⟩
    · simpa [Real.sqrt_one] using hFloor.2.2.1
    · intro XHat
      simpa [Real.sqrt_one] using hFloor.2.2.2 XHat

end CandesPlanNoisyStability

/-! ## Section 2: Live Cross-Domain Bridges (`CRPW` / `ALMT` / `CDD09` & Four Barriers) -/

section CrossDomainBridges

/-- **Cross-Domain Bridge 1 (Subspace Iteration & Matrix Completion ↔ `CRPW`/`ALMT`/`CDD09`):**
Unifies:
1. `NonHermitianSubspaceIterationCore` (`subspace_iteration_convergence` &
   `stewart76_nonnormal_transient_growth_witness`),
2. `IncoherentMatrixCompletionLowerBoundCore` (`rfp10_convex_envelope_of_rank`,
   `rfp10_matrix_nsp_implies_exact_recovery`, `candes_tao_10_omega_mu0_n_r_log_n_lb`,
   `gross11_inexact_dual_certificate_recovery`, `gross11_golfing_scheme_contraction`),
3. `Candès–Plan '10` noisy Frobenius stability (`candes_plan_10_noisy_frobenius_stability`),
4. `CRPWAtomicDescentConeWidthCore` (`crpw_prop_2_1_nullspace_descent_iff`,
   `crpw_prop_3_6_width_le_dist_polar`),
5. `ALMTStatisticalDimensionPhaseTheorem` (`almt_statDim_submodule`,
   `almt_statDim_complementarity`, `statDim_nonnegOrthantCone`),
6. `CDD09DeterministicL2InstanceGapCore` (`cdd09_theorem_5_1_l2_l2_barrier`,
   `rip2_implies_uniform_l1_recovery`, `cdd09_vs_wojtaszczyk_uniform_nonuniform_gap`), and
7. `ConvexRecoveryPhaseTransitionAtlas` (`convex_recovery_grand_unconditional_bridge`). -/
theorem subspace_completion_convex_recovery_bridge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (C : ProperCone ℝ E)
    (L : Submodule ℝ E) :
    -- (1) `CRPW '12` polar distance width bound & nullspace-descent characterization:
    ((∀ y : E, y ∈ PNP.CRPWAtomicDescentConeWidthCore.polarCone (C : Set E) →
        PNP.CRPWAtomicDescentConeWidthCore.conicGaussianWidth C ≤
          ∫ g : E, ‖g - y‖ ∂(ProbabilityTheory.stdGaussian E)) ∧
      (∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        (Φ : E →ₗ[ℝ] F) (f : E → ℝ) (x₀ : E),
        PNP.CRPWAtomicDescentConeWidthCore.IsUniqueConvexMinimizer Φ f x₀ ↔
          ∀ d : E, Φ d = 0 → d ∈ PNP.CRPWAtomicDescentConeWidthCore.descentCone f x₀ → d = 0)) ∧
    -- (2) `ALMT '14` linear-subspace statistical dimension & orthant identity:
    ((PNP.ALMTStatisticalDimensionPhaseTheorem.statDim
          (PNP.ALMTStatisticalDimensionPhaseTheorem.submoduleCone L) =
        (Module.finrank ℝ L : ℝ)) ∧
      (PNP.ALMTStatisticalDimensionPhaseTheorem.statDim
          (PNP.ALMTStatisticalDimensionPhaseTheorem.submoduleCone L) +
        PNP.ALMTStatisticalDimensionPhaseTheorem.statDim
          (PNP.CRPWAtomicDescentConeWidthCore.polarCone
            (PNP.ALMTStatisticalDimensionPhaseTheorem.submoduleCone L : Set E)) =
        (Module.finrank ℝ E : ℝ)) ∧
      (∀ N : ℕ, PNP.ALMTStatisticalDimensionPhaseTheorem.statDim
        (PNP.ALMTStatisticalDimensionPhaseTheorem.nonnegOrthantCone N) = (N : ℝ) / 2)) ∧
    -- (3) `CDD '09` uniform `ℓ₂/ℓ₂` barrier vs. `RIP-2 ⇒ ℓ₁` recovery & `ConvexRecovery` atlas:
    ((∀ {N m k : ℕ}, 1 ≤ k → 1 ≤ m → m < N →
        ∀ (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Δ : (Fin m → ℝ) → (Fin N → ℝ)) {C₀ : ℝ},
          PNP.CDD09DeterministicL2InstanceGapCore.HasUniformL2L2InstOpt Φ Δ k C₀ →
          0 < C₀ ∧ (N : ℝ) ≤ (m : ℝ) * C₀ ^ 2 ∧ Real.sqrt ((N : ℝ) / (m : ℝ)) ≤ C₀) ∧
      (∀ {N m s : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ)) {δ : ℝ},
        PNP.ALMTStatisticalDimensionPhaseTheorem.HasRIP2 Φ (2 * s) δ → δ < 1 / 3 →
        ∀ x₀ : Fin N → ℝ, PNP.ALMTStatisticalDimensionPhaseTheorem.IsSparse s x₀ →
          PNP.ALMTStatisticalDimensionPhaseTheorem.IsUniqueL1Minimizer Φ x₀) ∧
      (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang)) ∧
    -- (4) Matrix completion (`RFP '10` NSP + `CT '10` lower bound + `CP '10` noisy witness):
    ((∀ {n m r : ℕ} (𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin m → ℝ))
        {U V : Fin r → (Fin n → ℝ)}, IsOrthonormalFamily U → IsOrthonormalFamily V →
        ∀ (σ : Fin r → ℝ), (∀ k, 0 ≤ σ k) →
        HasMatrixNSP 𝒜 (orthoProjMat U) (orthoProjMat V) →
        let M := ∑ k : Fin r, σ k • Matrix.vecMulVec (U k) (V k)
        ∀ X : Matrix (Fin n) (Fin n) ℝ, 𝒜 X = 𝒜 M → X ≠ M → nuclearNorm M < nuclearNorm X) ∧
      (ct10BlockMatrix 4 2 2 ≠ ct10FlippedMatrix 4 2 2 0 0) ∧
      (∀ {δ : ℝ}, 0 ≤ δ → ∃ M_pert : Matrix (Fin 2) (Fin 2) ℝ,
        frobNorm (M_pert - ∑ _k : Fin 1, (1 : ℝ) • Matrix.vecMulVec (![1, 0]) (![1, 0])) = δ)) := by
  have hAtlas := PNP.ConvexRecoveryPhaseTransitionAtlas.convex_recovery_grand_unconditional_bridge
  have hCT := ct10_concrete_coupon_collector_witness
  refine ⟨⟨fun _ hy => PNP.CRPWAtomicDescentConeWidthCore.crpw_prop_3_6_width_le_dist_polar C hy,
      fun Φ f x₀ => PNP.CRPWAtomicDescentConeWidthCore.crpw_prop_2_1_nullspace_descent_iff Φ f x₀⟩,
    ⟨PNP.ALMTStatisticalDimensionPhaseTheorem.almt_statDim_submodule L,
      PNP.ALMTStatisticalDimensionPhaseTheorem.almt_statDim_complementarity
        (PNP.ALMTStatisticalDimensionPhaseTheorem.submoduleCone L),
      PNP.ALMTStatisticalDimensionPhaseTheorem.statDim_nonnegOrthantCone⟩,
    ⟨hAtlas.2.1.2.1,
      fun {_ _ _} Φ {_} hRIP hδ =>
        PNP.ALMTStatisticalDimensionPhaseTheorem.rip2_implies_uniform_l1_recovery Φ hRIP hδ,
      hAtlas.2.2.1.1⟩,
    ⟨fun {_ _ _} 𝒜 {_ _} hU hV σ hσ hNSP =>
        rfp10_matrix_nsp_implies_exact_recovery 𝒜 hU hV σ hσ hNSP,
      hCT.2.1.symm,
      fun hδ =>
        let ⟨Mp, _, hDist, _⟩ := (candes_plan_10_concrete_noisy_witness hδ).2
        ⟨Mp, hDist⟩⟩⟩

/-- **Cross-Domain Bridge 2 (Four Live Complexity Barriers, Peano-Free):**
Directly invokes all four live complexity-barrier declarations without any Peano consistency
assumption:
1. `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`;
2. `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`;
3. `PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`;
4. `PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`. -/
theorem subspace_completion_four_barriers_bridge :
    -- (1) Algebrization & three-barriers synthesis:
    (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
    -- (2) Razborov–Rudich Natural Proofs barrier:
    (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    -- (3) Krajíček–Pich `VTC⁰` KPT unprovability:
    (∀ {cVar xVar wVar : Nat} (_hcx : cVar ≠ xVar) (_hcw : cVar ≠ wVar) (_hxw : xVar ≠ wVar)
      {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm}
      (_hc_n : nTerm.hasStrVar cVar = false) (_hc_s : sTerm.hasStrVar cVar = false)
      (_hx_n : nTerm.hasStrVar xVar = false) (_hx_s : sTerm.hasStrVar xVar = false)
      (_hw_n : nTerm.hasStrVar wVar = false) (_hw_s : sTerm.hasStrVar wVar = false)
      (f : PNP.ParisWilkieAC0FregeIndependence.Word → Bool)
      (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form)
      (_hfc : fBit.hasStrVar cVar = false) (_hfw : fBit.hasStrVar wVar = false)
      (ρ : Nat → Nat → Nat) (s : Nat → Nat)
      (_hPoly : ∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0)
      (_hn_eval : ∀ n, nTerm.eval (ρ n) (fun _ => []) = n)
      (_hs_eval : ∀ n, sTerm.eval (ρ n) (fun _ => []) = s n)
      (_hs_pos : ∀ n, 1 ≤ s n)
      (_hf_eval : ∀ n (x : PNP.ParisWilkieAC0FregeIndependence.Word),
        PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
          (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit = f x)
      (_hRes : PNP.PichVTC0AndVNC1Unprovability.TC0RefutationResistant f s),
      IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
        [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
        [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
          (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
        [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
    -- (4) Unconditional `V⁰` vs `VTC⁰` vs `VNC¹` witnessing contrast:
    (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.2,
   fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   fun {_ _ _} hcx hcw hxw {_ _} hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn hs hsp hf
     hRes =>
     PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
       hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn hs hsp hf hRes,
   ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩⟩

end CrossDomainBridges

/-! ## Section 3: Unconditional Peano-Free Synthesis -/

section PeanoFreeSynthesis

/-- **Unconditional Peano-Free Synthesis (`subspace_completion_peano_free_synthesis`):**
Assembles the completely assumption-free core uniting all three subspace-iteration and
matrix-completion modules with the live
`ConvexRecovery` and four-barrier pillars:
1. Module 1 (`Stewart '76`, `Saad '11`): Non-Hermitian columnwise Gram–Schmidt QR Schur-vector
   phase convergence (`subspace_iteration_convergence`) discharging `SubspaceIterationWanted.lean`,
   plus Algorithm 5.1 / 5.2 QR equivalence and the non-normal transient-growth witness;
2. Module 2 (`Candès–Tao '10`, `Recht–Fazel–Parrilo '10`, `Gross '11`): `Ω(μ₀ n r log n)`
   coupon-collector non-identifiability lower bound (`candes_tao_10_omega_mu0_n_r_log_n_lb`),
   nuclear-norm convex-envelope characterization, general orthonormal-basis inexact dual-certificate
   recovery, and multi-step golfing contraction;
3. Module 3 (`Candès–Plan '10`): Constrained and unconstrained Lagrangian noisy Frobenius
   matrix-completion stability (`candes_plan_10_noisy_frobenius_stability`,
   `candes_plan_10_unconstrained_lagrangian_stability`), minimax oracle noise floor, and live
   `CRPW`/`ALMT`/`CDD09`/four-barrier bridges.

Requires **zero** proof-theoretic consistency assumptions (`[Entailment.Consistent Peano]` is not
used anywhere in this theorem). -/
theorem subspace_completion_peano_free_synthesis :
    -- (1) Module 1: Discharged `SubspaceIterationWanted` + non-normal transient-growth witness:
    ((∀ {n m : ℕ} (hm : m < n) (A : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ),
        (List.ofFn μ : Multiset ℂ) = A.charpoly.roots →
        Antitone (fun j => ‖μ j‖) →
        (∀ (j : Fin n) (hj : j.val < m),
          ‖μ ⟨j.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj) hm⟩‖ < ‖μ j‖) →
        ∀ (Q T : Matrix (Fin n) (Fin n) ℂ),
          Q ∈ Matrix.unitaryGroup (Fin n) ℂ →
          T.IsUpperTriangular →
          A = Q * T * star Q →
          (∀ j : Fin m,
            T (Fin.castLE hm.le j) (Fin.castLE hm.le j) = μ (Fin.castLE hm.le j)) →
          ∀ (X₀ : Matrix (Fin n) (Fin m) ℂ),
            (∀ (i : ℕ) (hi : i ≤ m),
              ((∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i),
                spectralProjector A (μ j)) * X₀.submatrix id (Fin.castLE hi)).rank = i) →
            ∀ j : Fin m, ∃ c : ℕ → ℂ,
              (∀ k, ‖c k‖ = 1) ∧
              Filter.Tendsto
                (fun k =>
                  c k • InnerProductSpace.gramSchmidtNormed ℂ
                    (fun col : Fin m => WithLp.toLp 2 (fun r => (A ^ k * X₀) r col)) j)
                Filter.atTop
                (nhds (WithLp.toLp 2 (fun r => Q r (Fin.castLE hm.le j))))) ∧
      (∃ (T : Matrix (Fin 2) (Fin 2) ℚ) (x₀ : Fin 2 → ℚ),
        T * Tᵀ ≠ Tᵀ * T ∧
        ((x₀ 1) ^ 2 / ((x₀ 0) ^ 2 + (x₀ 1) ^ 2) : ℚ) <
          ((T *ᵥ x₀) 1) ^ 2 / (((T *ᵥ x₀) 0) ^ 2 + ((T *ᵥ x₀) 1) ^ 2))) ∧
    -- (2) Module 2: `Candès–Tao '10` `Ω(μ₀ n r log n)` lower bound + concrete `4 × 4` witness:
    ((∀ {n r s : ℕ}, 0 < r → 0 < s → ∀ (hrs : r * s ≤ n)
        {p c : ℝ}, 0 ≤ p → p ≤ 1 / 2 → 0 < c → c ≤ ((r * s : ℕ) : ℝ) →
        let μ₀ : ℝ := (n : ℝ) / ((r * s : ℕ) : ℝ)
        let mExp : ℝ := p * (n : ℝ) ^ 2
        mExp ≤ (1 / 2) * μ₀ * (n : ℝ) * (r : ℝ) * Real.log ((n : ℝ) / (μ₀ * c)) →
        1 - Real.exp (-c) ≤
          bernProb p (fun Ω : Finset (Fin n × Fin n) =>
            ∃ t₀ : Fin r, ∃ q₀ : Fin s, Disjoint (ct10Slice n r s hrs t₀ q₀) Ω)) ∧
      (ct10BlockMatrix 4 2 2 ≠ ct10FlippedMatrix 4 2 2 0 0 ∧
        nuclearNorm (ct10BlockMatrix 4 2 2) = 2 ∧
        subspaceCoherence (by decide : 0 < 4) (ct10BlockVec 4 2 2) = 1)) ∧
    -- (3) Module 3: `Candès–Plan '10` concrete noisy stability & oracle noise-floor witness:
    (∀ {δ : ℝ}, 0 ≤ δ →
      (∀ Y_obs XHat : Matrix (Fin 2) (Fin 2) ℝ,
        frobNorm (opBasisSampleOp stdBasis2x2 Finset.univ
          ((∑ _k : Fin 1, (1 : ℝ) • Matrix.vecMulVec (![1, 0]) (![1, 0])) - Y_obs)) ≤ δ →
        frobNorm (opBasisSampleOp stdBasis2x2 Finset.univ (XHat - Y_obs)) ≤ δ →
        nuclearNorm XHat ≤
          nuclearNorm (∑ _k : Fin 1, (1 : ℝ) • Matrix.vecMulVec (![1, 0]) (![1, 0])) →
        frobNorm (XHat -
          (∑ _k : Fin 1, (1 : ℝ) • Matrix.vecMulVec (![1, 0]) (![1, 0]))) ≤ 6 * δ) ∧
      (∃ M_pert : Matrix (Fin 2) (Fin 2) ℝ,
        frobNorm (M_pert -
          (∑ _k : Fin 1, (1 : ℝ) • Matrix.vecMulVec (![1, 0]) (![1, 0]))) = δ ∧
        ∀ XHat : Matrix (Fin 2) (Fin 2) ℝ,
          δ / 2 ≤ max
            (frobNorm (XHat -
              (∑ _k : Fin 1, (1 : ℝ) • Matrix.vecMulVec (![1, 0]) (![1, 0]))))
            (frobNorm (XHat - M_pert)))) ∧
    -- (4) Live `ALMT`/`CDD09` & four-barrier bridges (Peano-free):
    ((∀ N : ℕ, PNP.ALMTStatisticalDimensionPhaseTheorem.statDim
        (PNP.ALMTStatisticalDimensionPhaseTheorem.nonnegOrthantCone N) = (N : ℝ) / 2) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]))) := by
  have hStew := stewart76_nonnormal_transient_growth_witness
  have hCT4 := ct10_concrete_coupon_collector_witness
  refine ⟨⟨fun {_ _} hm A μ hSp hOrd hGap Q T hU hTri hSch hDiag X₀ hRank =>
        subspace_iteration_convergence hm A μ hSp hOrd hGap Q T hU hTri hSch hDiag X₀ hRank,
      ⟨!![1, 10; 0, (9 : ℚ) / 10], ![-9, 1], hStew.2.2.2.2, hStew.2.2.1⟩⟩,
    ⟨fun {_ _ _} hr hs hrs {_ _} hp0 hp1 hc0 hcle hm =>
        (candes_tao_10_omega_mu0_n_r_log_n_lb hr hs hrs hp0 hp1 hc0 hcle hm).1,
      ⟨hCT4.2.1.symm, hCT4.2.2.2.2.1, hCT4.2.2.2.2.2⟩⟩,
    fun hδ =>
      let ⟨hUp, ⟨Mp, _, hDist, hMin⟩⟩ := candes_plan_10_concrete_noisy_witness hδ
      ⟨hUp, ⟨Mp, hDist, hMin⟩⟩,
    ⟨PNP.ALMTStatisticalDimensionPhaseTheorem.statDim_nonnegOrthantCone,
      subspace_completion_four_barriers_bridge.1,
      subspace_completion_four_barriers_bridge.2.2.2⟩⟩

end PeanoFreeSynthesis

/-! ## Section 4: Isolated Peano Grand Capstone (`[FFL.Entailment.Consistent Peano]`) -/

section PeanoCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Isolated Peano-Conditional Grand Capstone (`subspace_completion_peano_capstone`):**
Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single
capstone theorem, uniting `subspace_completion_peano_free_synthesis` (`Stewart '76`, `Saad '11`,
`Candès–Tao '10`, `Recht–Fazel–Parrilo '10`, `Gross '11`, `Candès–Plan '10`) with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`PNP.ConvexRecoveryPhaseTransitionAtlas.convex_recovery_phase_transition_grand_capstone`. -/
theorem subspace_completion_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Discharged `SubspaceIterationWanted` Schur-vector convergence (`Stewart '76`/`Saad '11`):
    (∀ {n m : ℕ} (hm : m < n) (A : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ),
      (List.ofFn μ : Multiset ℂ) = A.charpoly.roots →
      Antitone (fun j => ‖μ j‖) →
      (∀ (j : Fin n) (hj : j.val < m),
        ‖μ ⟨j.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj) hm⟩‖ < ‖μ j‖) →
      ∀ (Q T : Matrix (Fin n) (Fin n) ℂ),
        Q ∈ Matrix.unitaryGroup (Fin n) ℂ →
        T.IsUpperTriangular →
        A = Q * T * star Q →
        (∀ j : Fin m,
          T (Fin.castLE hm.le j) (Fin.castLE hm.le j) = μ (Fin.castLE hm.le j)) →
        ∀ (X₀ : Matrix (Fin n) (Fin m) ℂ),
          (∀ (i : ℕ) (hi : i ≤ m),
            ((∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i),
              spectralProjector A (μ j)) * X₀.submatrix id (Fin.castLE hi)).rank = i) →
          ∀ j : Fin m, ∃ c : ℕ → ℂ,
            (∀ k, ‖c k‖ = 1) ∧
            Filter.Tendsto
              (fun k =>
                c k • InnerProductSpace.gramSchmidtNormed ℂ
                  (fun col : Fin m => WithLp.toLp 2 (fun r => (A ^ k * X₀) r col)) j)
              Filter.atTop
              (nhds (WithLp.toLp 2 (fun r => Q r (Fin.castLE hm.le j))))) ∧
    -- (2) `Candès–Tao '10` `Ω(μ₀ n r log n)` lower bound & `Candès–Plan '10` noisy witness:
    ((∀ {n r s : ℕ}, 0 < r → 0 < s → ∀ (hrs : r * s ≤ n)
        {p c : ℝ}, 0 ≤ p → p ≤ 1 / 2 → 0 < c → c ≤ ((r * s : ℕ) : ℝ) →
        let μ₀ : ℝ := (n : ℝ) / ((r * s : ℕ) : ℝ)
        let mExp : ℝ := p * (n : ℝ) ^ 2
        mExp ≤ (1 / 2) * μ₀ * (n : ℝ) * (r : ℝ) * Real.log ((n : ℝ) / (μ₀ * c)) →
        1 - Real.exp (-c) ≤
          bernProb p (fun Ω : Finset (Fin n × Fin n) =>
            ∃ t₀ : Fin r, ∃ q₀ : Fin s, Disjoint (ct10Slice n r s hrs t₀ q₀) Ω)) ∧
      (∀ {δ : ℝ}, 0 ≤ δ → ∃ M_pert : Matrix (Fin 2) (Fin 2) ℝ,
        frobNorm (M_pert -
          (∑ _k : Fin 1, (1 : ℝ) • Matrix.vecMulVec (![1, 0]) (![1, 0]))) = δ)) ∧
    -- (3) Peano-conditional `GrandBarrierSynthesis` & `ConvexRecoveryPhaseTransitionAtlas` bridge:
    ((FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊢
        PNP.Pi2AdviceVsSigma2Uniform.ClassLevelPolyAdvice) ∧
      (∀ N : ℕ, PNP.ALMTStatisticalDimensionPhaseTheorem.statDim
        (PNP.ALMTStatisticalDimensionPhaseTheorem.nonnegOrthantCone N) = (N : ℝ) / 2)) :=
  let hSynth := subspace_completion_peano_free_synthesis
  let hConv := PNP.ConvexRecoveryPhaseTransitionAtlas.convex_recovery_phase_transition_grand_capstone
  ⟨hSynth.1.1,
   ⟨hSynth.2.1.1, fun hδ => let ⟨Mp, hDist, _⟩ := (hSynth.2.2.1 hδ).2; ⟨Mp, hDist⟩⟩,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2,
    hConv.2.1.1,
    hConv.1.2.1⟩⟩

end PeanoCapstone

end PNP.NoisyCompletionAndSchurConvergenceAtlas
