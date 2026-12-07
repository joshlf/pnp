/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CRPWAtomicDescentConeWidthCore
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moreau Decomposition, Statistical Dimension, and Phase Transitions (`ALMT '14`)

This module formalizes the conic-integral-geometric phase-transition framework of Amelunxen, Lotz,
McCoy, and Tropp (*Living on the Edge: Phase Transitions in Convex Programs with Random Data*,
*Inf. Inference* 3(3):224–291, 2014, `doi:10.1093/imaiai/iau005`), together with uniform compressed
sensing comparisons from Foucart and Rauhut (*A Mathematical Introduction to Compressive Sensing*,
Birkhäuser, 2013, `doi:10.1007/978-0-8176-4948-7`):

1. **Metric Conic Projection and Pointwise Moreau Decomposition (`Section 1`):**
   - Constructs `coneProj C g` as the unique minimizer of `‖g - v‖` over a closed pointed convex
     cone `C : ProperCone ℝ E` using `exists_norm_eq_iInf_of_complete_convex`.
   - Proves the conic variational characterization `coneProj_variational_iff`, positive homogeneity
     `coneProj_smul_nonneg`, `1`-Lipschitz nonexpansiveness `coneProj_lipschitz`, and the pointwise
     **Moreau Orthogonal Decomposition** (`moreau_decomposition`):
     `Π_C(g) + Π_{C°}(g) = g`, `⟨Π_C(g), Π_{C°}(g)⟩ = 0`, and
     `‖Π_C(g)‖² + ‖Π_{C°}(g)‖² = ‖g‖²`.
   - Establishes `norm_coneProj_eq_supportFun`: `‖Π_C(g)‖ = sup_{u ∈ C ∩ B₂} ⟨g, u⟩`.
2. **Statistical Dimension `δ(C)` and Complementarity (`Section 2`):**
   - Defines `statDim C = 𝔼_{g ~ 𝒩(0, I)}[‖Π_C(g)‖²]`.
   - Proves **Statistical Dimension Complementarity** (`almt_statDim_complementarity`:
     `δ(C) + δ(C°) = dim E`), exact subspace equality (`almt_statDim_submodule`: `δ(L) = dim L`),
     exact self-polar orthant identity (`statDim_nonnegOrthantCone`: `δ(ℝ₊^N) = N / 2`), and the
     Gaussian-width variance identity `statDim C = (conicGaussianWidth C)² + Var[‖Π_C ·‖]`.
3. **Conic Intrinsic Volumes and Kinematic Phase Transitions (`Section 3`):**
   - Defines discrete conic intrinsic volume distributions `ConicIntrinsicDistribution N`, proves
     moment complementarity (`intrinsicStatDim_polar`), exact binomial intrinsic volumes on `ℝ₊^N`
     with Gauss–Bonnet alternating-sum annihilation (`orthantIntrinsicVol_gauss_bonnet`), product
     convolution additivity (`productIntrinsicVol_statDim`), and the Chebyshev–Bernstein kinematic
     phase-transition theorem around `m ≈ δ(T_A(x))` (`almt_kinematic_phase_transition`).
4. **Foucart–Rauhut (`'13`) Uniform `NSP` / `RIP-2` Optimality Comparisons (`Section 4`):**
   - Formalizes `HasNullSpaceProp`, `HasL2NullSpaceProp`, and `HasRIP2`, proves
     `nsp_implies_uniform_l1_recovery`, `nsp_stable_l1_error`, `rip2_implies_l2_nsp`, and
     `rip2_implies_nsp` (`δ_{2s} < 1/3 ⇒ ρ = δ/(1-2δ) < 1`), contrasts uniform `RIP-2` vs.
     non-uniform `ALMT` statistical-dimension thresholds, and records rational/`decide` witnesses.

## Prior-Art Attribution

Complements (without duplicating) the Lean 4 formalizations in
`https://github.com/TauCetiProject/TauCeti` (`Entropy/Comparison.lean`),
`https://github.com/google-deepmind/formal-papers` (`AtomicGauge.lean`, `GelfandBernstein/*`), and
`https://github.com/cslib-community/cslib-frontier`
(`NullSpaceAndCoherence.lean`, `SparkAndGelfandWidth.lean`).
-/

set_option autoImplicit false

namespace PNP.ALMTStatisticalDimensionPhaseTheorem

open scoped BigOperators InnerProductSpace RealInnerProductSpace
open Set MeasureTheory ProbabilityTheory
open PNP.CRPWAtomicDescentConeWidthCore

/-! ## Section 1: Conic Projection and Pointwise Moreau Decomposition (`ALMT '14` §2.2) -/

section MoreauDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Metric projection `Π_C(g)` of `g : E` onto a closed convex cone `C : ProperCone ℝ E`. -/
noncomputable def coneProj (C : ProperCone ℝ E) (g : E) : E :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex C.nonempty C.isClosed.isComplete C.convex g)

/-- The projection `coneProj C g` always lies in `C`. -/
theorem coneProj_mem (C : ProperCone ℝ E) (g : E) : coneProj C g ∈ C :=
  (Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex C.nonempty C.isClosed.isComplete C.convex g)).1

/-- Metric distance optimality of `coneProj C g`. -/
theorem coneProj_norm_eq_iInf (C : ProperCone ℝ E) (g : E) :
    ‖g - coneProj C g‖ = ⨅ w : (C : Set E), ‖g - w‖ :=
  (Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex C.nonempty C.isClosed.isComplete C.convex g)).2

/-- Uniqueness of the metric projection onto a convex set. -/
theorem coneProj_eq_of_inner_le_zero (C : ProperCone ℝ E) {g v : E} (hv : v ∈ C)
    (hInner : ∀ w ∈ (C : Set E), ⟪g - v, w - v⟫ ≤ 0) : v = coneProj C g := by
  have h1 : ∀ w ∈ (C : Set E), ⟪g - coneProj C g, w - coneProj C g⟫ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero C.convex (coneProj_mem C g)).1 (coneProj_norm_eq_iInf C g)
  have hA := hInner (coneProj C g) (coneProj_mem C g)
  have hB := h1 v hv
  have hDiff : ⟪(g - v) - (g - coneProj C g), coneProj C g - v⟫ ≤ 0 := by
    rw [inner_sub_left]
    have hneg : ⟪g - coneProj C g, coneProj C g - v⟫ = -⟪g - coneProj C g, v - coneProj C g⟫ := by
      have : coneProj C g - v = -(v - coneProj C g) := by abel
      rw [this, inner_neg_right]
    rw [hneg]
    linarith
  have hId : (g - v) - (g - coneProj C g) = coneProj C g - v := by abel
  rw [hId, real_inner_self_eq_norm_sq] at hDiff
  have hSq0 : ‖coneProj C g - v‖ ^ 2 = 0 := le_antisymm hDiff (sq_nonneg _)
  have hNorm0 : ‖coneProj C g - v‖ = 0 := sq_eq_zero_iff.1 hSq0
  exact (sub_eq_zero.1 (norm_eq_zero.1 hNorm0)).symm

/-- **Conic Variational Inequality:** for `v ∈ C`, `v = Π_C(g)` iff `⟪g - v, v⟫ = 0` and
`g - v ∈ C°`. -/
theorem coneProj_variational_iff (C : ProperCone ℝ E) {g v : E} (hv : v ∈ C) :
    v = coneProj C g ↔ ⟪g - v, v⟫ = 0 ∧ g - v ∈ polarCone (C : Set E) := by
  constructor
  · rintro rfl
    have hVar : ∀ w ∈ (C : Set E), ⟪g - coneProj C g, w - coneProj C g⟫ ≤ 0 :=
      (norm_eq_iInf_iff_real_inner_le_zero C.convex (coneProj_mem C g)).1
        (coneProj_norm_eq_iInf C g)
    have h0 : ⟪g - coneProj C g, (0 : E) - coneProj C g⟫ ≤ 0 := hVar 0 C.zero_mem
    have h2 : ⟪g - coneProj C g, (2 : ℝ) • coneProj C g - coneProj C g⟫ ≤ 0 :=
      hVar ((2 : ℝ) • coneProj C g) (C.smul_mem (coneProj_mem C g) (by norm_num))
    have h0' : -⟪g - coneProj C g, coneProj C g⟫ ≤ 0 := by
      simpa [zero_sub, inner_neg_right] using h0
    have h2' : ⟪g - coneProj C g, coneProj C g⟫ ≤ 0 := by
      have : (2 : ℝ) • coneProj C g - coneProj C g = coneProj C g := by
        rw [two_smul]
        abel
      simpa [this] using h2
    have hOrth : ⟪g - coneProj C g, coneProj C g⟫ = 0 := le_antisymm h2' (by linarith)
    refine ⟨hOrth, mem_polarCone.2 fun w hw => ?_⟩
    have hW := hVar w hw
    rw [inner_sub_right, hOrth, sub_zero] at hW
    exact hW
  · rintro ⟨hOrth, hPol⟩
    refine coneProj_eq_of_inner_le_zero C hv fun w hw => ?_
    rw [inner_sub_right, hOrth, sub_zero]
    exact mem_polarCone.1 hPol w hw

/-- Positive homogeneity of conic projection: `Π_C(t • g) = t • Π_C(g)` for `0 ≤ t`. -/
theorem coneProj_smul_nonneg (C : ProperCone ℝ E) {t : ℝ} (ht : 0 ≤ t) (g : E) :
    coneProj C (t • g) = t • coneProj C g := by
  symm
  have hmem : t • coneProj C g ∈ C := C.smul_mem (coneProj_mem C g) ht
  refine (coneProj_variational_iff C hmem).2 ?_
  have hVar := (coneProj_variational_iff C (coneProj_mem C g)).1 rfl
  have hdiff : t • g - t • coneProj C g = t • (g - coneProj C g) := by rw [smul_sub]
  rw [hdiff]
  refine ⟨?_, (polarCone (C : Set E)).smul_mem hVar.2 ht⟩
  rw [real_inner_smul_left, real_inner_smul_right, hVar.1, mul_zero, mul_zero]

/-- Nonexpansiveness (`1`-Lipschitz property) of `coneProj C`. -/
theorem coneProj_lipschitz (C : ProperCone ℝ E) (g₁ g₂ : E) :
    ‖coneProj C g₁ - coneProj C g₂‖ ≤ ‖g₁ - g₂‖ := by
  have h1 := (coneProj_variational_iff C (coneProj_mem C g₁)).1 rfl
  have h2 := (coneProj_variational_iff C (coneProj_mem C g₂)).1 rfl
  have hA : ⟪g₁ - coneProj C g₁, coneProj C g₂⟫ ≤ 0 :=
    mem_polarCone.1 h1.2 (coneProj C g₂) (coneProj_mem C g₂)
  have hB : ⟪g₂ - coneProj C g₂, coneProj C g₁⟫ ≤ 0 :=
    mem_polarCone.1 h2.2 (coneProj C g₁) (coneProj_mem C g₁)
  have hCross1 : ⟪g₁ - coneProj C g₁, coneProj C g₂ - coneProj C g₁⟫ ≤ 0 := by
    rw [inner_sub_right, h1.1, sub_zero]
    exact hA
  have hCross2 : ⟪g₂ - coneProj C g₂, coneProj C g₁ - coneProj C g₂⟫ ≤ 0 := by
    rw [inner_sub_right, h2.1, sub_zero]
    exact hB
  have hSum : ‖coneProj C g₁ - coneProj C g₂‖ ^ 2 ≤
      ⟪g₁ - g₂, coneProj C g₁ - coneProj C g₂⟫ := by
    have hNeg : ⟪g₁ - coneProj C g₁, coneProj C g₂ - coneProj C g₁⟫ +
        ⟪g₂ - coneProj C g₂, coneProj C g₁ - coneProj C g₂⟫ ≤ 0 := add_nonpos hCross1 hCross2
    have hSwap : ⟪g₁ - coneProj C g₁, coneProj C g₂ - coneProj C g₁⟫ =
        -⟪g₁ - coneProj C g₁, coneProj C g₁ - coneProj C g₂⟫ := by
      have : coneProj C g₂ - coneProj C g₁ = -(coneProj C g₁ - coneProj C g₂) := by abel
      rw [this, inner_neg_right]
    rw [hSwap] at hNeg
    have hDiff : ⟪(g₂ - coneProj C g₂) - (g₁ - coneProj C g₁),
        coneProj C g₁ - coneProj C g₂⟫ ≤ 0 := by
      rw [inner_sub_left]
      linarith
    have hSplit : (g₂ - coneProj C g₂) - (g₁ - coneProj C g₁) =
        (coneProj C g₁ - coneProj C g₂) - (g₁ - g₂) := by abel
    rw [hSplit, inner_sub_left, real_inner_self_eq_norm_sq] at hDiff
    linarith
  by_cases hZero : ‖coneProj C g₁ - coneProj C g₂‖ = 0
  · rw [hZero]
    exact norm_nonneg _
  · have hPos : 0 < ‖coneProj C g₁ - coneProj C g₂‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hZero)
    have hCS : ⟪g₁ - g₂, coneProj C g₁ - coneProj C g₂⟫ ≤
        ‖g₁ - g₂‖ * ‖coneProj C g₁ - coneProj C g₂‖ :=
      real_inner_le_norm (g₁ - g₂) (coneProj C g₁ - coneProj C g₂)
    have hMul : ‖coneProj C g₁ - coneProj C g₂‖ * ‖coneProj C g₁ - coneProj C g₂‖ ≤
        ‖g₁ - g₂‖ * ‖coneProj C g₁ - coneProj C g₂‖ := by
      rw [← sq]
      exact hSum.trans hCS
    exact le_of_mul_le_mul_right hMul hPos

/-- `1`-Lipschitz property of `g ↦ ‖Π_C(g)‖`. -/
theorem norm_coneProj_lipschitz (C : ProperCone ℝ E) :
    LipschitzWith 1 (fun g : E => ‖coneProj C g‖) := by
  refine LipschitzWith.of_dist_le_mul fun g₁ g₂ => ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  exact (abs_norm_sub_norm_le (coneProj C g₁) (coneProj C g₂)).trans (coneProj_lipschitz C g₁ g₂)

/-- Continuity of the conic metric projection `coneProj C`. -/
theorem continuous_coneProj (C : ProperCone ℝ E) : Continuous (coneProj C) := by
  refine continuous_iff_continuousAt.2 fun g => Metric.continuousAt_iff.2 fun ε hε => ?_
  refine ⟨ε, hε, fun {g'} hg' => ?_⟩
  rw [dist_eq_norm] at hg' ⊢
  exact (coneProj_lipschitz C g' g).trans_lt hg'

/-- **Moreau's Orthogonal Decomposition Theorem (`ALMT '14` §2.2, Moreau '62):**
For every closed convex cone `C : ProperCone ℝ E` and every `g : E`:
1. `Π_C(g) + Π_{C°}(g) = g`,
2. `⟨Π_C(g), Π_{C°}(g)⟩ = 0`,
3. `‖Π_C(g)‖² + ‖Π_{C°}(g)‖² = ‖g‖²`. -/
theorem moreau_decomposition (C : ProperCone ℝ E) (g : E) :
    coneProj C g + coneProj (polarCone (C : Set E)) g = g ∧
    ⟪coneProj C g, coneProj (polarCone (C : Set E)) g⟫ = 0 ∧
    ‖coneProj C g‖ ^ 2 + ‖coneProj (polarCone (C : Set E)) g‖ ^ 2 = ‖g‖ ^ 2 := by
  let v := coneProj C g
  let u := g - v
  have hvC : v ∈ C := coneProj_mem C g
  have hVar := (coneProj_variational_iff C hvC).1 rfl
  have huPol : u ∈ polarCone (C : Set E) := hVar.2
  have hgu : g - u = v := by
    dsimp [u]
    abel
  have hOrth_u : ⟪g - u, u⟫ = 0 := by
    rw [hgu, real_inner_comm]
    exact hVar.1
  have hPolar_u : g - u ∈ polarCone (polarCone (C : Set E) : Set E) := by
    rw [hgu, polarCone_polarCone]
    exact hvC
  have huProj : u = coneProj (polarCone (C : Set E)) g :=
    (coneProj_variational_iff (polarCone (C : Set E)) huPol).2 ⟨hOrth_u, hPolar_u⟩
  have hAdd : v + coneProj (polarCone (C : Set E)) g = g := by
    rw [← huProj]
    dsimp [u]
    abel
  have hInner : ⟪v, coneProj (polarCone (C : Set E)) g⟫ = 0 := by
    rw [← huProj, ← hgu]
    exact hOrth_u
  have hNormSq : ‖v‖ ^ 2 + ‖coneProj (polarCone (C : Set E)) g‖ ^ 2 = ‖g‖ ^ 2 := by
    calc
      ‖v‖ ^ 2 + ‖coneProj (polarCone (C : Set E)) g‖ ^ 2
          = ‖v + coneProj (polarCone (C : Set E)) g‖ ^ 2 := by
            rw [norm_add_sq_real, hInner]
            ring
      _ = ‖g‖ ^ 2 := by rw [hAdd]
  exact ⟨hAdd, hInner, hNormSq⟩

/-- **Polar-Projection Identity:** `‖Π_C(g)‖ = sup_{u ∈ C ∩ B₂} ⟨g, u⟩`. -/
theorem norm_coneProj_eq_supportFun (C : ProperCone ℝ E) (g : E) :
    ‖coneProj C g‖ = supportFun ((C : Set E) ∩ Metric.closedBall (0 : E) 1) g := by
  have hMor := moreau_decomposition C g
  have hUp : supportFun ((C : Set E) ∩ Metric.closedBall (0 : E) 1) g ≤ ‖coneProj C g‖ := by
    have hDiff : g - coneProj (polarCone (C : Set E)) g = coneProj C g :=
      (eq_sub_of_add_eq hMor.1).symm
    rw [← hDiff]
    exact sSup_inner_cone_ball_le_dist_polar C (coneProj_mem (polarCone (C : Set E)) g) g
  have hLow : ‖coneProj C g‖ ≤ supportFun ((C : Set E) ∩ Metric.closedBall (0 : E) 1) g := by
    by_cases hv0 : coneProj C g = 0
    · rw [hv0, norm_zero]
      have hBd : ∀ u ∈ ((C : Set E) ∩ Metric.closedBall (0 : E) 1), ‖u‖ ≤ 1 := fun u hu => by
        simpa [Metric.mem_closedBall, dist_zero_right] using hu.2
      exact le_csSup (bddAbove_supportFun_of_bounded hBd g)
        ⟨0, ⟨C.zero_mem, Metric.mem_closedBall_self zero_le_one⟩, inner_zero_right g⟩
    · have hNormPos : 0 < ‖coneProj C g‖ := norm_pos_iff.2 hv0
      let u0 : E := (‖coneProj C g‖⁻¹) • coneProj C g
      have hu0Mem : u0 ∈ (C : Set E) ∩ Metric.closedBall (0 : E) 1 := by
        refine ⟨C.smul_mem (coneProj_mem C g) (inv_nonneg.2 hNormPos.le), ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hNormPos.le), inv_mul_cancel₀ hNormPos.ne']
      have hBd : ∀ u ∈ ((C : Set E) ∩ Metric.closedBall (0 : E) 1), ‖u‖ ≤ 1 := fun u hu => by
        simpa [Metric.mem_closedBall, dist_zero_right] using hu.2
      have hVal : ⟪g, u0⟫ = ‖coneProj C g‖ := by
        have hSplit : g = coneProj C g + coneProj (polarCone (C : Set E)) g := hMor.1.symm
        conv_lhs => rw [hSplit]
        rw [inner_add_left]
        have hOrth : ⟪coneProj (polarCone (C : Set E)) g, u0⟫ = 0 := by
          dsimp [u0]
          rw [real_inner_smul_right, real_inner_comm, hMor.2.1, mul_zero]
        rw [hOrth, add_zero]
        dsimp [u0]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hNormPos.ne', one_mul]
      rw [← hVal]
      exact le_csSup (bddAbove_supportFun_of_bounded hBd g) ⟨u0, hu0Mem, rfl⟩
  exact le_antisymm hLow hUp

/-- View a finite-dimensional linear subspace `L : Submodule ℝ E` as a `ProperCone ℝ E`. -/
noncomputable def submoduleCone [FiniteDimensional ℝ E] (L : Submodule ℝ E) : ProperCone ℝ E where
  toSubmodule := L.restrictScalars (Nonneg ℝ)
  isClosed' := L.closed_of_finiteDimensional

/-- Orthogonal projection onto a subspace `L` agrees with conic projection `coneProj (submoduleCone L)`. -/
theorem coneProj_submoduleCone_eq [FiniteDimensional ℝ E] (L : Submodule ℝ E) (g : E) :
    coneProj (submoduleCone L) g = L.starProjection g := by
  symm
  refine (coneProj_variational_iff (submoduleCone L) (L.starProjection_apply_mem g)).2 ?_
  refine ⟨L.starProjection_inner_eq_zero g (L.starProjection g) (L.starProjection_apply_mem g), ?_⟩
  refine mem_polarCone.2 fun w hw => ?_
  exact (L.starProjection_inner_eq_zero g w hw).le

end MoreauDecomposition

/-! ## Section 2: Statistical Dimension `δ(C)` and Complementarity (`ALMT '14` §3.1) -/

section StatisticalDimensionBase

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Statistical dimension `δ(C) = 𝔼_{g ~ 𝒩(0, I)}[‖Π_C(g)‖²]` (`ALMT '14` Def. 2.1 / Prop. 3.1). -/
noncomputable def statDim (C : ProperCone ℝ E) : ℝ :=
  ∫ g : E, ‖coneProj C g‖ ^ 2 ∂(stdGaussian E)

/-- Nonnegativity of `statDim C`. -/
theorem statDim_nonneg (C : ProperCone ℝ E) : 0 ≤ statDim C :=
  integral_nonneg fun _ => sq_nonneg _

/-- Statistical dimension of `{0}` is `0`. -/
@[simp]
theorem statDim_bot : statDim (⊥ : ProperCone ℝ E) = 0 := by
  have h0 : ∀ g : E, coneProj (⊥ : ProperCone ℝ E) g = 0 := fun g =>
    (coneProj_mem (⊥ : ProperCone ℝ E) g)
  simp [statDim, h0]

/-- Bridge to CRPW Gaussian width: `conicGaussianWidth C = 𝔼[‖Π_C(g)‖]`. -/
theorem conicGaussianWidth_eq_integral_norm_coneProj (C : ProperCone ℝ E) :
    conicGaussianWidth C = ∫ g : E, ‖coneProj C g‖ ∂(stdGaussian E) := by
  unfold conicGaussianWidth gaussianWidth
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  exact (norm_coneProj_eq_supportFun C g).symm

end StatisticalDimensionBase

section StatisticalDimension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Integrability of `g ↦ ‖Π_C(g)‖²` under `stdGaussian E`. -/
theorem integrable_norm_coneProj_sq (C : ProperCone ℝ E) :
    Integrable (fun g : E => ‖coneProj C g‖ ^ 2) (stdGaussian E) := by
  have hCont : Continuous (fun g : E => ‖coneProj C g‖ ^ 2) :=
    ((continuous_coneProj C).norm).pow 2
  have hBound : ∀ g : E, ‖‖coneProj C g‖ ^ 2‖ ≤ ‖g‖ ^ 2 := fun g => by
    have hMor := (moreau_decomposition C g).2.2
    have hLe : ‖coneProj C g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
      have : 0 ≤ ‖coneProj (polarCone (C : Set E)) g‖ ^ 2 := sq_nonneg _
      linarith
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hLe
  exact integrable_norm_sq_stdGaussian.mono' hCont.aestronglyMeasurable (ae_of_all _ hBound)

/-- Integrability of `g ↦ ‖Π_C(g)‖` under `stdGaussian E`. -/
theorem integrable_norm_coneProj (C : ProperCone ℝ E) :
    Integrable (fun g : E => ‖coneProj C g‖) (stdGaussian E) := by
  have hCont : Continuous (fun g : E => ‖coneProj C g‖) := (continuous_coneProj C).norm
  have hBound : ∀ g : E, ‖‖coneProj C g‖‖ ≤ ‖g‖ := fun g => by
    have hMor := (moreau_decomposition C g).2.2
    have hLeSq : ‖coneProj C g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
      have : 0 ≤ ‖coneProj (polarCone (C : Set E)) g‖ ^ 2 := sq_nonneg _
      linarith
    have hLe : ‖coneProj C g‖ ≤ ‖g‖ := by
      nlinarith [norm_nonneg (coneProj C g), norm_nonneg g]
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hLe
  exact (IsGaussian.integrable_id (μ := stdGaussian E)).norm.mono'
    hCont.aestronglyMeasurable (ae_of_all _ hBound)

/-- Ambient dimension upper bound `δ(C) ≤ dim E`. -/
theorem statDim_le_finrank (C : ProperCone ℝ E) : statDim C ≤ (Module.finrank ℝ E : ℝ) := by
  rw [← integral_norm_sq_stdGaussian_eq_finrank]
  refine integral_mono (integrable_norm_coneProj_sq C) integrable_norm_sq_stdGaussian fun g => ?_
  have hMor := (moreau_decomposition C g).2.2
  have : 0 ≤ ‖coneProj (polarCone (C : Set E)) g‖ ^ 2 := sq_nonneg _
  linarith

/-- **ALMT Statistical Dimension Complementarity (`ALMT '14` Prop. 3.1):**
For every closed convex cone `C : ProperCone ℝ E`, `δ(C) + δ(C°) = dim E`. -/
theorem almt_statDim_complementarity (C : ProperCone ℝ E) :
    statDim C + statDim (polarCone (C : Set E)) = (Module.finrank ℝ E : ℝ) := by
  unfold statDim
  rw [← integral_add (integrable_norm_coneProj_sq C)
    (integrable_norm_coneProj_sq (polarCone (C : Set E)))]
  have hSum : (fun g : E => ‖coneProj C g‖ ^ 2 + ‖coneProj (polarCone (C : Set E)) g‖ ^ 2) =
      fun g : E => ‖g‖ ^ 2 := by
    ext g
    exact (moreau_decomposition C g).2.2
  rw [hSum, integral_norm_sq_stdGaussian_eq_finrank]

/-- Statistical dimension of the full space `⊤` is `Module.finrank ℝ E`. -/
@[simp]
theorem statDim_top : statDim (⊤ : ProperCone ℝ E) = (Module.finrank ℝ E : ℝ) := by
  have hEq : (fun g : E => coneProj (⊤ : ProperCone ℝ E) g) = id := by
    ext g
    symm
    exact (coneProj_variational_iff (⊤ : ProperCone ℝ E) trivial).2
      ⟨by simp, mem_polarCone.2 fun _ _ => by simp⟩
  simp [statDim, hEq, integral_norm_sq_stdGaussian_eq_finrank]

/-- **Gaussian-Width Variance Identity (`ALMT '14` Prop. 10.2):**
`δ(C) = w(C ∩ B₂)² + Var[‖Π_C ·‖; stdGaussian E]`, yielding `w(C ∩ B₂)² ≤ δ(C)`. -/
theorem almt_statDim_eq_width_sq_plus_variance (C : ProperCone ℝ E) :
    statDim C = (conicGaussianWidth C) ^ 2 +
      Var[fun g : E => ‖coneProj C g‖; stdGaussian E] ∧
    (conicGaussianWidth C) ^ 2 ≤ statDim C := by
  have hMem : MemLp (fun g : E => ‖coneProj C g‖) 2 (stdGaussian E) := by
    refine MemLp.of_le_mul (IsGaussian.memLp_two_id (μ := stdGaussian E)).norm
      ((continuous_coneProj C).norm.aestronglyMeasurable) (c := 1) (ae_of_all _ fun g => ?_)
    have hMor := (moreau_decomposition C g).2.2
    have hLeSq : ‖coneProj C g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
      have : 0 ≤ ‖coneProj (polarCone (C : Set E)) g‖ ^ 2 := sq_nonneg _
      linarith
    have hLe : ‖coneProj C g‖ ≤ ‖g‖ := by
      nlinarith [norm_nonneg (coneProj C g), norm_nonneg g]
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using hLe
  have hVar : Var[fun g : E => ‖coneProj C g‖; stdGaussian E] =
      statDim C - (conicGaussianWidth C) ^ 2 := by
    rw [variance_eq_integral hMem.aemeasurable]
    let w := conicGaussianWidth C
    have hw : (∫ x : E, ‖coneProj C x‖ ∂(stdGaussian E)) = w :=
      (conicGaussianWidth_eq_integral_norm_coneProj C).symm
    rw [hw]
    have hInt1 := integrable_norm_coneProj C
    have hInt2 := integrable_norm_coneProj_sq C
    have hEq : (fun g : E => (‖coneProj C g‖ - w) ^ 2) =
        fun g => (‖coneProj C g‖ ^ 2 - (2 * w) * ‖coneProj C g‖) + w ^ 2 := by
      ext g
      ring
    have hIntSub : Integrable (fun g : E => ‖coneProj C g‖ ^ 2 - (2 * w) * ‖coneProj C g‖)
        (stdGaussian E) := hInt2.sub (hInt1.const_mul (2 * w))
    rw [hEq, integral_add hIntSub (integrable_const (w ^ 2)),
      integral_sub hInt2 (hInt1.const_mul (2 * w)), integral_const_mul, integral_const, hw]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    change statDim C - (2 * w) * w + w ^ 2 = statDim C - w ^ 2
    ring
  refine ⟨by linarith, ?_⟩
  have hvnn : 0 ≤ Var[fun g : E => ‖coneProj C g‖; stdGaussian E] := variance_nonneg _ _
  linarith

/-- **ALMT Subspace Statistical Dimension (`ALMT '14` Prop. 3.1):**
For any linear subspace `L : Submodule ℝ E`, `δ(L) = dim(L)`. -/
theorem almt_statDim_submodule (L : Submodule ℝ E) :
    statDim (submoduleCone L) = (Module.finrank ℝ L : ℝ) := by
  unfold statDim
  simp_rw [coneProj_submoduleCone_eq L]
  let bL := stdOrthonormalBasis ℝ L
  let e : Fin (Module.finrank ℝ L) → E := fun i => (bL i : E)
  have hProjSq : ∀ g : E, ‖L.starProjection g‖ ^ 2 = ∑ i, ⟪e i, g⟫ ^ 2 := by
    intro g
    let pg : L := ⟨L.starProjection g, L.starProjection_apply_mem g⟩
    have hnorm : ‖L.starProjection g‖ ^ 2 = ‖pg‖ ^ 2 := rfl
    rw [hnorm, ← bL.sum_sq_inner_right pg]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hInnerPg : ⟪bL i, pg⟫ = ⟪e i, L.starProjection g⟫ := rfl
    have hOrth : ⟪g - L.starProjection g, e i⟫ = 0 :=
      L.starProjection_inner_eq_zero g (e i) (bL i).2
    have hEq : ⟪e i, L.starProjection g⟫ = ⟪e i, g⟫ := by
      rw [real_inner_comm] at hOrth
      rw [inner_sub_right] at hOrth
      linarith
    rw [hInnerPg, hEq]
  simp_rw [hProjSq]
  rw [integral_finsetSum]
  · have hTerm : ∀ i : Fin (Module.finrank ℝ L),
        ∫ g : E, ⟪e i, g⟫ ^ 2 ∂(stdGaussian E) = 1 := by
      intro i
      let F : StrongDual ℝ E := innerSL ℝ (e i)
      have hVar := variance_dual_stdGaussian F
      have hMean := integral_strongDual_stdGaussian F
      have hMemLp : MemLp F 2 (stdGaussian E) :=
        IsGaussian.memLp_dual (stdGaussian E) F 2 (by norm_num)
      have hVarEq : Var[F; stdGaussian E] = ∫ g : E, (F g) ^ 2 ∂(stdGaussian E) := by
        rw [variance_eq_integral hMemLp.aemeasurable]
        simp [hMean]
      have hNormF : ‖F‖ = 1 := by
        dsimp [F]
        rw [innerSL_apply_norm]
        exact bL.orthonormal.norm_eq_one i
      change ∫ g : E, (F g) ^ 2 ∂(stdGaussian E) = 1
      rw [← hVarEq, hVar, hNormF, one_pow]
    simp_rw [hTerm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · intro i _
    exact (IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ (e i)) 2 (by norm_num)).integrable_sq

/-- Negation invariance of statistical dimension: `δ(-C) = δ(C)`. -/
theorem statDim_neg (C : ProperCone ℝ E) :
    statDim (C.comap (-ContinuousLinearMap.id ℝ E)) = statDim C := by
  let fNeg : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  let Cneg : ProperCone ℝ E := C.comap (-ContinuousLinearMap.id ℝ E)
  have hProjNeg : ∀ g : E, coneProj Cneg g = -(coneProj C (-g)) := by
    intro g
    have hMem : -(coneProj C (-g)) ∈ Cneg := by
      change -(-(coneProj C (-g))) ∈ C
      rw [neg_neg]
      exact coneProj_mem C (-g)
    symm
    refine (coneProj_variational_iff Cneg hMem).2 ?_
    have hVar := (coneProj_variational_iff C (coneProj_mem C (-g))).1 rfl
    have hDiff : g - -(coneProj C (-g)) = -((-g) - coneProj C (-g)) := by abel
    rw [hDiff]
    refine ⟨?_, ?_⟩
    · rw [inner_neg_left, inner_neg_right, neg_neg]
      exact hVar.1
    · refine mem_polarCone.2 fun w hw => ?_
      have hnw : -w ∈ (C : Set E) := hw
      rw [inner_neg_left, ← inner_neg_right]
      exact mem_polarCone.1 hVar.2 (-w) hnw
  have hEq : (fun g : E => ‖coneProj Cneg g‖ ^ 2) = fun g => ‖coneProj C (fNeg g)‖ ^ 2 := by
    ext g
    rw [hProjNeg g, norm_neg]
    rfl
  unfold statDim
  rw [hEq]
  have hMap : (stdGaussian E).map fNeg = stdGaussian E := stdGaussian_map fNeg
  have hInt := MeasureTheory.integral_map (μ := stdGaussian E) (fNeg.continuous.aemeasurable)
    (((continuous_coneProj C).norm.pow 2).aestronglyMeasurable)
  rw [hMap] at hInt
  exact hInt.symm

end StatisticalDimension

section OrthantStatDim

/-- The nonnegative orthant cone `ℝ₊^N` in `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def nonnegOrthantCone (N : ℕ) : ProperCone ℝ (EuclideanSpace ℝ (Fin N)) where
  carrier := { x | ∀ i : Fin N, 0 ≤ x i }
  zero_mem' i := le_rfl
  add_mem' hx hy i := add_nonneg (hx i) (hy i)
  smul_mem' c _ hx i := mul_nonneg c.2 (hx i)
  isClosed' := by
    have hEq : { x : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, 0 ≤ x i } =
        ⋂ i : Fin N, { x : EuclideanSpace ℝ (Fin N) | 0 ≤ x i } := by
      ext x
      simp
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_Ici.preimage (EuclideanSpace.proj i).continuous

/-- Self-polarity of the nonnegative orthant: `(ℝ₊^N)° = -ℝ₊^N`. -/
theorem polarCone_nonnegOrthantCone (N : ℕ) :
    polarCone (nonnegOrthantCone N : Set (EuclideanSpace ℝ (Fin N))) =
      (nonnegOrthantCone N).comap (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) := by
  ext y
  rw [mem_polarCone]
  simp only [SetLike.mem_coe, ProperCone.mem_comap]
  change (∀ x : EuclideanSpace ℝ (Fin N), (∀ i : Fin N, 0 ≤ x i) → ⟪y, x⟫ ≤ 0) ↔
    ∀ i : Fin N, 0 ≤ -y i
  constructor
  · intro h i
    let ei : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i 1
    have hei : ∀ j : Fin N, 0 ≤ ei j := fun j => by
      dsimp [ei]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    have hyi := h ei hei
    have hdot : ⟪y, ei⟫ = y i := by
      simp [ei, PiLp.inner_apply]
    linarith
  · intro hy x hx
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ => ?_
    have hxi : 0 ≤ x i := hx i
    have hyi : y i ≤ 0 := by linarith [hy i]
    change x i * y i ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos hxi hyi

/-- **Exact Statistical Dimension of the Nonnegative Orthant (`ALMT '14` Ex. 2.2):**
`δ(ℝ₊^N) = N / 2`. -/
theorem statDim_nonnegOrthantCone (N : ℕ) :
    statDim (nonnegOrthantCone N) = (N : ℝ) / 2 := by
  have hComp := almt_statDim_complementarity (nonnegOrthantCone N)
  rw [polarCone_nonnegOrthantCone, statDim_neg, finrank_euclideanSpace_fin] at hComp
  linarith

end OrthantStatDim

/-! ## Section 3: Conic Intrinsic Volumes and Kinematic Phase Transitions (`ALMT '14` §§2.3, 4–6) -/

section IntrinsicVolumes

/-- Discrete conic intrinsic volume distribution `v_0, …, v_N` on `Fin (N + 1)`
(`ALMT '14` §2.3): nonnegative weights summing to `1`. -/
@[ext]
structure ConicIntrinsicDistribution (N : ℕ) where
  -- Intrinsic volume `v_k(C)` at index `k ∈ {0, …, N}`.
  vol : Fin (N + 1) → ℝ
  -- Nonnegativity `0 ≤ v_k(C)`.
  nonneg : ∀ k : Fin (N + 1), 0 ≤ vol k
  -- Total probability mass `∑ k, v_k(C) = 1`.
  sum_one : ∑ k : Fin (N + 1), vol k = 1

/-- Mean of a conic intrinsic volume distribution, i.e. statistical dimension `δ(v) = ∑ k · v_k`. -/
noncomputable def intrinsicStatDim {N : ℕ} (v : ConicIntrinsicDistribution N) : ℝ :=
  ∑ k : Fin (N + 1), (k.1 : ℝ) * v.vol k

/-- Variance of a conic intrinsic volume distribution `∑ (k - δ)² v_k`. -/
noncomputable def intrinsicVar {N : ℕ} (v : ConicIntrinsicDistribution N) : ℝ :=
  ∑ k : Fin (N + 1), ((k.1 : ℝ) - intrinsicStatDim v) ^ 2 * v.vol k

/-- Polar conic intrinsic distribution `v°_k = v_{N - k}`. -/
def intrinsicPolar {N : ℕ} (v : ConicIntrinsicDistribution N) : ConicIntrinsicDistribution N where
  vol k := v.vol ⟨N - k.1, by omega⟩
  nonneg k := v.nonneg _
  sum_one := by
    let e : Fin (N + 1) ≃ Fin (N + 1) :=
      { toFun := fun k => ⟨N - k.1, by omega⟩
        invFun := fun k => ⟨N - k.1, by omega⟩
        left_inv := fun k => Fin.ext (by dsimp only; omega)
        right_inv := fun k => Fin.ext (by dsimp only; omega) }
    have hSw := Fintype.sum_equiv e (fun k => v.vol (e k)) v.vol (fun _ => rfl)
    dsimp only [e] at hSw
    exact hSw.trans v.sum_one

/-- **Intrinsic-Volume Polar Complementarity (`ALMT '14` §2.3):** `δ(v) + δ(v°) = N`. -/
theorem intrinsicStatDim_polar {N : ℕ} (v : ConicIntrinsicDistribution N) :
    intrinsicStatDim v + intrinsicStatDim (intrinsicPolar v) = (N : ℝ) := by
  let e : Fin (N + 1) ≃ Fin (N + 1) :=
    { toFun := fun k => ⟨N - k.1, by omega⟩
      invFun := fun k => ⟨N - k.1, by omega⟩
      left_inv := fun k => Fin.ext (by dsimp only; omega)
      right_inv := fun k => Fin.ext (by dsimp only; omega) }
  have hPolar : intrinsicStatDim (intrinsicPolar v) =
      ∑ k : Fin (N + 1), ((N : ℝ) - (k.1 : ℝ)) * v.vol k := by
    unfold intrinsicStatDim intrinsicPolar
    have hSw := Fintype.sum_equiv e
      (fun k => (k.1 : ℝ) * v.vol ⟨N - k.1, by omega⟩)
      (fun k => ((N : ℝ) - (k.1 : ℝ)) * v.vol k)
      (fun k => by
        dsimp [e]
        have hk : k.1 ≤ N := Nat.lt_succ_iff.1 k.2
        have hcast : ((N - k.1 : ℕ) : ℝ) = (N : ℝ) - (k.1 : ℝ) := Nat.cast_sub hk
        have hval : (k.1 : ℝ) = (N : ℝ) - ((N - k.1 : ℕ) : ℝ) := by
          rw [hcast]
          ring
        rw [hval])
    exact hSw
  rw [hPolar]
  unfold intrinsicStatDim
  rw [← Finset.sum_add_distrib]
  have hTerm : ∀ k : Fin (N + 1),
      ((k.1 : ℝ) * v.vol k + ((N : ℝ) - (k.1 : ℝ)) * v.vol k) = (N : ℝ) * v.vol k := fun k => by
    ring
  simp_rw [hTerm, ← Finset.mul_sum, v.sum_one, mul_one]

/-- Gauss–Bonnet alternating-sum annihilation condition `∑ (-1)^k v_k = 0`. -/
def HasGaussBonnetZero {N : ℕ} (v : ConicIntrinsicDistribution N) : Prop :=
  ∑ k : Fin (N + 1), ((-1 : ℝ) ^ k.1) * v.vol k = 0

/-- Exact conic intrinsic volume distribution of the nonnegative orthant `ℝ₊^N`:
`v_k(ℝ₊^N) = C(N, k) / 2^N`. -/
noncomputable def orthantIntrinsicVol (N : ℕ) : ConicIntrinsicDistribution N where
  vol k := (Nat.choose N k.1 : ℝ) / (2 : ℝ) ^ N
  nonneg k := by positivity
  sum_one := by
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k => (Nat.choose N k : ℝ))]
    have hBin := Nat.sum_range_choose N
    have hReal : ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) = (2 : ℝ) ^ N := by
      exact_mod_cast hBin
    rw [hReal, div_self (by positivity)]

/-- Statistical dimension of `orthantIntrinsicVol N` equals `N / 2`. -/
theorem orthantIntrinsicVol_statDim (N : ℕ) :
    intrinsicStatDim (orthantIntrinsicVol N) = (N : ℝ) / 2 := by
  have hSelf : intrinsicPolar (orthantIntrinsicVol N) = orthantIntrinsicVol N := by
    ext k
    dsimp [intrinsicPolar, orthantIntrinsicVol]
    have hk : k.1 ≤ N := Nat.lt_succ_iff.1 k.2
    rw [Nat.choose_symm hk]
  have hComp := intrinsicStatDim_polar (orthantIntrinsicVol N)
  rw [hSelf] at hComp
  linarith

/-- Gauss–Bonnet annihilation for `ℝ₊^N` (`N ≥ 1`): `∑ (-1)^k C(N, k) / 2^N = 0`. -/
theorem orthantIntrinsicVol_gauss_bonnet {N : ℕ} (hN : 1 ≤ N) :
    HasGaussBonnetZero (orthantIntrinsicVol N) := by
  unfold HasGaussBonnetZero orthantIntrinsicVol
  have hTerm : ∀ k : Fin (N + 1),
      ((-1 : ℝ) ^ k.1) * ((Nat.choose N k.1 : ℝ) / (2 : ℝ) ^ N) =
        (((-1 : ℝ) ^ k.1 * (Nat.choose N k.1 : ℝ)) / (2 : ℝ) ^ N) := fun k => by ring
  simp_rw [hTerm, ← Finset.sum_div]
  have hAlt : ∑ k : Fin (N + 1), (-1 : ℝ) ^ k.1 * (Nat.choose N k.1 : ℝ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (-1 : ℝ) ^ k * (Nat.choose N k : ℝ))]
    have hBin := (add_pow (-1 : ℝ) (1 : ℝ) N).symm
    have hZero : (-1 : ℝ) + 1 = 0 := by ring
    rw [hZero, zero_pow (by omega)] at hBin
    have hSum : ∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * 1 ^ (N - m) * (Nat.choose N m : ℝ) =
        ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * (Nat.choose N k : ℝ) := by
      refine Finset.sum_congr rfl fun m _ => by simp
    linarith [hBin, hSum]
  rw [hAlt, zero_div]

/-- Tail mass of a conic intrinsic distribution at and above index `m` (`m ≤ N`). -/
noncomputable def intrinsicUpperTail {N : ℕ} (v : ConicIntrinsicDistribution N) (m : ℝ) : ℝ :=
  ∑ k : Fin (N + 1), if m ≤ (k.1 : ℝ) then v.vol k else 0

/-- Tail mass of a conic intrinsic distribution at and below index `m`. -/
noncomputable def intrinsicLowerTail {N : ℕ} (v : ConicIntrinsicDistribution N) (m : ℝ) : ℝ :=
  ∑ k : Fin (N + 1), if (k.1 : ℝ) ≤ m then v.vol k else 0

/-- **ALMT Kinematic Chebyshev Phase-Transition Theorem (`ALMT '14` Thm. I/II & Prop. 4.3):**
Around the statistical dimension `δ = intrinsicStatDim v`:
1. Above threshold (`δ + t ≤ m`, `0 < t`): upper tail `P(V_C ≥ m) ≤ Var(V_C) / t²`;
2. Below threshold (`m ≤ δ - t`, `0 < t`): lower tail `P(V_C ≤ m) ≤ Var(V_C) / t²`, so
   the complementary failure mass `1 - P(V_C ≤ m) ≥ 1 - Var(V_C) / t²`. -/
theorem almt_kinematic_phase_transition {N : ℕ} (v : ConicIntrinsicDistribution N) :
    (∀ {m t : ℝ}, 0 < t → intrinsicStatDim v + t ≤ m →
      intrinsicUpperTail v m ≤ intrinsicVar v / t ^ 2) ∧
    (∀ {m t : ℝ}, 0 < t → m ≤ intrinsicStatDim v - t →
      intrinsicLowerTail v m ≤ intrinsicVar v / t ^ 2 ∧
        1 - intrinsicVar v / t ^ 2 ≤ 1 - intrinsicLowerTail v m) := by
  have hMarkov : ∀ (p : Fin (N + 1) → Prop) [DecidablePred p] {t : ℝ}, 0 < t →
      (∀ k, p k → t ^ 2 ≤ ((k.1 : ℝ) - intrinsicStatDim v) ^ 2) →
      (∑ k : Fin (N + 1), if p k then v.vol k else 0) ≤ intrinsicVar v / t ^ 2 := by
    intro p _ t ht hSq
    have hMul : t ^ 2 * (∑ k : Fin (N + 1), if p k then v.vol k else 0) ≤ intrinsicVar v := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hpk : p k
      · simp only [hpk, ↓reduceIte]
        exact mul_le_mul_of_nonneg_right (hSq k hpk) (v.nonneg k)
      · simp only [hpk, ↓reduceIte, mul_zero]
        exact mul_nonneg (sq_nonneg _) (v.nonneg k)
    exact (le_div_iff₀ (sq_pos_of_pos ht)).2 (by linarith)
  refine ⟨fun {m t} ht hm => ?_, fun {m t} ht hm => ?_⟩
  · refine hMarkov (fun k => m ≤ (k.1 : ℝ)) ht fun k hk => ?_
    have hDiff : t ≤ (k.1 : ℝ) - intrinsicStatDim v := by linarith
    exact pow_le_pow_left₀ ht.le hDiff 2
  · have hLow : intrinsicLowerTail v m ≤ intrinsicVar v / t ^ 2 := by
      refine hMarkov (fun k => (k.1 : ℝ) ≤ m) ht fun k hk => ?_
      have hDiff : t ≤ intrinsicStatDim v - (k.1 : ℝ) := by linarith
      have hSq : t ^ 2 ≤ (intrinsicStatDim v - (k.1 : ℝ)) ^ 2 := pow_le_pow_left₀ ht.le hDiff 2
      have hEq : (intrinsicStatDim v - (k.1 : ℝ)) ^ 2 = ((k.1 : ℝ) - intrinsicStatDim v) ^ 2 := by
        ring
      rwa [← hEq]
    exact ⟨hLow, by linarith⟩

/-- Product-cone intrinsic volume distribution `(u * v)_k = ∑_{i + j = k} u_i v_j` (`ALMT '14` §2.3). -/
noncomputable def productIntrinsicVol {N₁ N₂ : ℕ}
    (u : ConicIntrinsicDistribution N₁) (v : ConicIntrinsicDistribution N₂) :
    ConicIntrinsicDistribution (N₁ + N₂) where
  vol k := ∑ p : Fin (N₁ + 1) × Fin (N₂ + 1), if p.1.1 + p.2.1 = k.1 then u.vol p.1 * v.vol p.2 else 0
  nonneg k := Finset.sum_nonneg fun p _ => by
    split_ifs
    · exact mul_nonneg (u.nonneg p.1) (v.nonneg p.2)
    · exact le_rfl
  sum_one := by
    rw [Finset.sum_comm]
    have hInner : ∀ p : Fin (N₁ + 1) × Fin (N₂ + 1),
        (∑ k : Fin (N₁ + N₂ + 1),
          if p.1.1 + p.2.1 = k.1 then u.vol p.1 * v.vol p.2 else 0) =
          u.vol p.1 * v.vol p.2 := by
      intro p
      let k0 : Fin (N₁ + N₂ + 1) := ⟨p.1.1 + p.2.1, by omega⟩
      rw [Finset.sum_eq_single k0 (fun k _ hk => by
        have hne : p.1.1 + p.2.1 ≠ k.1 := fun heq => hk (Fin.ext heq.symm)
        simp [hne]) (fun h => absurd (Finset.mem_univ k0) h)]
      simp [k0]
    simp_rw [hInner]
    rw [Fintype.sum_prod_type]
    have hProd : (∑ i : Fin (N₁ + 1), ∑ j : Fin (N₂ + 1), u.vol i * v.vol j) =
        (∑ i : Fin (N₁ + 1), u.vol i) * ∑ j : Fin (N₂ + 1), v.vol j := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hProd, u.sum_one, v.sum_one, mul_one]

/-- Additivity of statistical dimension under cone products: `δ(C₁ × C₂) = δ(C₁) + δ(C₂)`. -/
theorem productIntrinsicVol_statDim {N₁ N₂ : ℕ}
    (u : ConicIntrinsicDistribution N₁) (v : ConicIntrinsicDistribution N₂) :
    intrinsicStatDim (productIntrinsicVol u v) = intrinsicStatDim u + intrinsicStatDim v := by
  unfold intrinsicStatDim productIntrinsicVol
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hInner : ∀ p : Fin (N₁ + 1) × Fin (N₂ + 1),
      (∑ k : Fin (N₁ + N₂ + 1),
        (k.1 : ℝ) * if p.1.1 + p.2.1 = k.1 then u.vol p.1 * v.vol p.2 else 0) =
        ((p.1.1 : ℝ) + (p.2.1 : ℝ)) * (u.vol p.1 * v.vol p.2) := by
    intro p
    let k0 : Fin (N₁ + N₂ + 1) := ⟨p.1.1 + p.2.1, by omega⟩
    rw [Finset.sum_eq_single k0 (fun k _ hk => by
      have hne : p.1.1 + p.2.1 ≠ k.1 := fun heq => hk (Fin.ext heq.symm)
      simp [hne]) (fun h => absurd (Finset.mem_univ k0) h)]
    simp only [k0, ↓reduceIte, Nat.cast_add]
  simp_rw [hInner, Fintype.sum_prod_type]
  have hSplit : ∀ i : Fin (N₁ + 1), ∀ j : Fin (N₂ + 1),
      ((i.1 : ℝ) + (j.1 : ℝ)) * (u.vol i * v.vol j) =
        ((i.1 : ℝ) * u.vol i) * v.vol j + u.vol i * ((j.1 : ℝ) * v.vol j) := fun i j => by
    ring
  simp_rw [hSplit, Finset.sum_add_distrib]
  have hL : (∑ i : Fin (N₁ + 1), ∑ j : Fin (N₂ + 1), ((i.1 : ℝ) * u.vol i) * v.vol j) =
      ∑ i : Fin (N₁ + 1), (i.1 : ℝ) * u.vol i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, v.sum_one, mul_one]
  have hR : (∑ i : Fin (N₁ + 1), ∑ j : Fin (N₂ + 1), u.vol i * ((j.1 : ℝ) * v.vol j)) =
      ∑ j : Fin (N₂ + 1), (j.1 : ℝ) * v.vol j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, u.sum_one, one_mul]
  rw [hL, hR]

end IntrinsicVolumes

/-! ## Section 4: Foucart–Rauhut ('13) Uniform `NSP` / `RIP-2` Optimality Comparisons -/

section FoucartRauhutComparison

/-- Euclidean `ℓ₁` norm on `Fin N → ℝ`. -/
noncomputable def vecL1 {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, |x i|

/-- Squared `ℓ₂` norm on `Fin N → ℝ`. -/
noncomputable def vecL2Sq {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (x i) ^ 2

/-- Euclidean `ℓ₂` norm on `Fin N → ℝ`. -/
noncomputable def vecL2 {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  Real.sqrt (vecL2Sq x)

/-- Restriction of `x : Fin N → ℝ` to a coordinate subset `S : Finset (Fin N)`. -/
def restrictVec {N : ℕ} (S : Finset (Fin N)) (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i => if i ∈ S then x i else 0

/-- Support finset `{ i | x i ≠ 0 }` of `x : Fin N → ℝ`. -/
noncomputable def vecSupport {N : ℕ} (x : Fin N → ℝ) : Finset (Fin N) :=
  by classical exact Finset.univ.filter fun i => x i ≠ 0

/-- `s`-sparsity predicate `|supp(x)| ≤ s`. -/
def IsSparse {N : ℕ} (s : ℕ) (x : Fin N → ℝ) : Prop :=
  (vecSupport x).card ≤ s

/-- Uniform `ℓ₁` Nullspace Property (`NSP`, Foucart–Rauhut '13 Def. 4.1) of order `s` with
constant `ρ ∈ (0, 1)`. -/
def HasNullSpaceProp {N m : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (s : ℕ) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ < 1 ∧
  ∀ v : Fin N → ℝ, Φ v = 0 → ∀ S : Finset (Fin N), S.card ≤ s →
    ∑ i ∈ S, |v i| ≤ ρ * ∑ i ∈ Sᶜ, |v i|

/-- Uniform Restricted Isometry Property (`RIP-2`, Foucart–Rauhut '13 Def. 6.1) of order `k` and
constant `δ ∈ [0, 1)`. -/
def HasRIP2 {N m : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (k : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ < 1 ∧
  ∀ x : Fin N → ℝ, IsSparse k x →
    (1 - δ) * vecL2Sq x ≤ vecL2Sq (Φ x) ∧ vecL2Sq (Φ x) ≤ (1 + δ) * vecL2Sq x

/-- Unique `ℓ₁` minimizer property on `Φ x = Φ x₀`. -/
def IsUniqueL1Minimizer {N m : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (x₀ : Fin N → ℝ) : Prop :=
  ∀ x : Fin N → ℝ, Φ x = Φ x₀ → vecL1 x ≤ vecL1 x₀ → x = x₀

/-- **Foucart–Rauhut Theorem 4.5 (`NSP ⇒ Uniform ℓ₁ Recovery`):**
If `Φ` satisfies `HasNullSpaceProp Φ s ρ` with `ρ < 1`, then **every** `s`-sparse vector `x₀`
is uniquely recovered by `ℓ₁` minimization. -/
theorem nsp_implies_uniform_l1_recovery {N m : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    {s : ℕ} {ρ : ℝ} (hNSP : HasNullSpaceProp Φ s ρ) :
    ∀ x₀ : Fin N → ℝ, IsSparse s x₀ → IsUniqueL1Minimizer Φ x₀ := by
  intro x₀ hx₀ x hPhi hL1
  rcases hNSP with ⟨hρ0, hρ1, hNsp⟩
  by_contra hNe
  let v : Fin N → ℝ := x - x₀
  have hvKer : Φ v = 0 := by
    dsimp [v]
    rw [map_sub, hPhi, sub_self]
  let S := vecSupport x₀
  have hS : S.card ≤ s := hx₀
  have hvSplit : vecL1 x = (∑ i ∈ S, |x₀ i + v i|) + ∑ i ∈ Sᶜ, |v i| := by
    unfold vecL1
    rw [← Finset.sum_add_sum_compl S]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [v]
      ring_nf
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi0 : x₀ i = 0 := by
        dsimp [S, vecSupport] at hi
        rw [Finset.mem_compl, Finset.mem_filter] at hi
        push Not at hi
        exact hi (Finset.mem_univ i)
      dsimp [v]
      rw [hi0, sub_zero]
  have hX0 : vecL1 x₀ = ∑ i ∈ S, |x₀ i| := by
    unfold vecL1
    rw [← Finset.sum_add_sum_compl S]
    have hComp0 : ∑ i ∈ Sᶜ, |x₀ i| = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      dsimp [S, vecSupport] at hi
      rw [Finset.mem_compl, Finset.mem_filter] at hi
      push Not at hi
      rw [hi (Finset.mem_univ i), abs_zero]
    rw [hComp0, add_zero]
  have hTri : ∑ i ∈ S, |x₀ i| ≤ (∑ i ∈ S, |x₀ i + v i|) + ∑ i ∈ S, |v i| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := abs_sub_le (x₀ i + v i) (x₀ i) 0
    have h1 := abs_add_le (x₀ i + v i) (-v i)
    have h2 : x₀ i + v i + -v i = x₀ i := by ring
    rw [h2, abs_neg] at h1
    exact h1
  have hCompPos : 0 < ∑ i ∈ Sᶜ, |v i| := by
    have hvNe : v ≠ 0 := sub_ne_zero.2 hNe
    have hTotalPos : 0 < ∑ i ∈ S, |v i| + ∑ i ∈ Sᶜ, |v i| := by
      rw [Finset.sum_add_sum_compl S]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hvNe
      have hiPos : 0 < |v i| := abs_pos.2 hi
      have hRest : 0 ≤ ∑ j ∈ Finset.univ.erase i, |v j| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hErase := Finset.add_sum_erase Finset.univ (fun j => |v j|) (Finset.mem_univ i)
      linarith
    have hBoundS := hNsp v hvKer S hS
    by_contra hNot
    push Not at hNot
    have hZeroComp : ∑ i ∈ Sᶜ, |v i| ≤ 0 := hNot
    have hZeroS : ∑ i ∈ S, |v i| ≤ 0 := by
      have : ρ * ∑ i ∈ Sᶜ, |v i| ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ0 hZeroComp
      linarith
    linarith
  have hStrict : ∑ i ∈ S, |v i| < ∑ i ∈ Sᶜ, |v i| := by
    have hBoundS := hNsp v hvKer S hS
    have : ρ * ∑ i ∈ Sᶜ, |v i| < 1 * ∑ i ∈ Sᶜ, |v i| := mul_lt_mul_of_pos_right hρ1 hCompPos
    linarith
  linarith

private lemma dot_vecL2_polarization {N m : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    {s : ℕ} {δ : ℝ} (hRIP : HasRIP2 Φ (2 * s) δ)
    {u w : Fin N → ℝ} (hu : IsSparse s u) (hw : IsSparse s w)
    (hDisj : ∀ i : Fin N, u i * w i = 0) :
    |∑ j : Fin m, Φ u j * Φ w j| ≤ δ * (vecL2 u * vecL2 w) := by
  by_cases hu0 : vecL2Sq u = 0
  · have huZero : ∀ i, u i = 0 := fun i => by
      have hle : (u i) ^ 2 ≤ vecL2Sq u :=
        Finset.single_le_sum (f := fun k => (u k) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hsq : (u i) ^ 2 = 0 := le_antisymm (hle.trans hu0.le) (sq_nonneg _)
      exact sq_eq_zero_iff.1 hsq
    have hPhiU : Φ u = 0 := by
      have : u = 0 := funext huZero
      rw [this, map_zero]
    simp [hPhiU, vecL2, hu0]
  · by_cases hw0 : vecL2Sq w = 0
    · have hwZero : ∀ i, w i = 0 := fun i => by
        have hle : (w i) ^ 2 ≤ vecL2Sq w :=
          Finset.single_le_sum (f := fun k => (w k) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have hsq : (w i) ^ 2 = 0 := le_antisymm (hle.trans hw0.le) (sq_nonneg _)
        exact sq_eq_zero_iff.1 hsq
      have hPhiW : Φ w = 0 := by
        have : w = 0 := funext hwZero
        rw [this, map_zero]
      simp [hPhiW, vecL2, hw0]
    · have huPos : 0 < vecL2 u := Real.sqrt_pos.2 (lt_of_le_of_ne
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hu0))
      have hwPos : 0 < vecL2 w := Real.sqrt_pos.2 (lt_of_le_of_ne
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hw0))
      let uHat : Fin N → ℝ := (vecL2 u)⁻¹ • u
      let wHat : Fin N → ℝ := (vecL2 w)⁻¹ • w
      have hSuppUnion : ∀ (a b : Fin N → ℝ),
          vecSupport (a + b) ⊆ vecSupport a ∪ vecSupport b := by
        intro a b i hi
        classical
        simp only [vecSupport, Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
          true_and, Pi.add_apply] at hi ⊢
        by_contra hNeither
        push Not at hNeither
        exact hi (by rw [hNeither.1, hNeither.2, add_zero])
      have hSuppSmul : ∀ (c : ℝ) (a : Fin N → ℝ), vecSupport (c • a) ⊆ vecSupport a := by
        intro c a i hi
        classical
        simp only [vecSupport, Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply,
          smul_eq_mul] at hi ⊢
        exact fun ha => hi (by rw [ha, mul_zero])
      have hSpAdd : IsSparse (2 * s) (uHat + wHat) := by
        have h1 : (vecSupport (uHat + wHat)).card ≤ (vecSupport uHat ∪ vecSupport wHat).card :=
          Finset.card_le_card (hSuppUnion uHat wHat)
        have h2 : (vecSupport uHat ∪ vecSupport wHat).card ≤
            (vecSupport uHat).card + (vecSupport wHat).card := Finset.card_union_le _ _
        have h3 : (vecSupport uHat).card ≤ s := (Finset.card_le_card (hSuppSmul _ u)).trans hu
        have h4 : (vecSupport wHat).card ≤ s := (Finset.card_le_card (hSuppSmul _ w)).trans hw
        unfold IsSparse
        omega
      have hSpSub : IsSparse (2 * s) (uHat - wHat) := by
        rw [sub_eq_add_neg, ← neg_one_smul ℝ wHat]
        have h1 : (vecSupport (uHat + (-1 : ℝ) • wHat)).card ≤
            (vecSupport uHat ∪ vecSupport ((-1 : ℝ) • wHat)).card :=
          Finset.card_le_card (hSuppUnion uHat _)
        have h2 : (vecSupport uHat ∪ vecSupport ((-1 : ℝ) • wHat)).card ≤
            (vecSupport uHat).card + (vecSupport ((-1 : ℝ) • wHat)).card :=
          Finset.card_union_le _ _
        have h3 : (vecSupport uHat).card ≤ s := (Finset.card_le_card (hSuppSmul _ u)).trans hu
        have h4 : (vecSupport ((-1 : ℝ) • wHat)).card ≤ s :=
          (Finset.card_le_card ((hSuppSmul _ wHat).trans (hSuppSmul _ w))).trans hw
        unfold IsSparse
        omega
      have hNormU : vecL2Sq uHat = 1 := by
        dsimp [uHat, vecL2Sq]
        have hEq : ∀ i : Fin N, ((vecL2 u)⁻¹ * u i) ^ 2 = ((vecL2 u)⁻¹) ^ 2 * (u i) ^ 2 :=
          fun i => by ring
        simp_rw [hEq, ← Finset.mul_sum]
        have hSq : vecL2Sq u = (vecL2 u) ^ 2 := (Real.sq_sqrt
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
        change ((vecL2 u)⁻¹) ^ 2 * vecL2Sq u = 1
        rw [hSq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 huPos.ne')]
      have hNormW : vecL2Sq wHat = 1 := by
        dsimp [wHat, vecL2Sq]
        have hEq : ∀ i : Fin N, ((vecL2 w)⁻¹ * w i) ^ 2 = ((vecL2 w)⁻¹) ^ 2 * (w i) ^ 2 :=
          fun i => by ring
        simp_rw [hEq, ← Finset.mul_sum]
        have hSq : vecL2Sq w = (vecL2 w) ^ 2 := (Real.sq_sqrt
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
        change ((vecL2 w)⁻¹) ^ 2 * vecL2Sq w = 1
        rw [hSq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hwPos.ne')]
      have hOrthUW : ∑ i : Fin N, uHat i * wHat i = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        dsimp [uHat, wHat]
        calc
          (vecL2 u)⁻¹ * u i * ((vecL2 w)⁻¹ * w i)
              = (vecL2 u)⁻¹ * (vecL2 w)⁻¹ * (u i * w i) := by ring
          _ = 0 := by rw [hDisj i, mul_zero]
      have hSqAdd : vecL2Sq (uHat + wHat) = 2 := by
        dsimp [vecL2Sq]
        have hEx : ∀ i : Fin N, (uHat i + wHat i) ^ 2 =
            uHat i ^ 2 + wHat i ^ 2 + 2 * (uHat i * wHat i) := fun i => by ring
        simp_rw [hEx, Finset.sum_add_distrib, ← Finset.mul_sum]
        change vecL2Sq uHat + vecL2Sq wHat + 2 * (∑ i, uHat i * wHat i) = 2
        rw [hNormU, hNormW, hOrthUW]
        ring
      have hSqSub : vecL2Sq (uHat - wHat) = 2 := by
        dsimp [vecL2Sq]
        have hEx : ∀ i : Fin N, (uHat i - wHat i) ^ 2 =
            uHat i ^ 2 + wHat i ^ 2 - 2 * (uHat i * wHat i) := fun i => by ring
        simp_rw [hEx, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        change vecL2Sq uHat + vecL2Sq wHat - 2 * (∑ i, uHat i * wHat i) = 2
        rw [hNormU, hNormW, hOrthUW]
        ring
      have hR1 := hRIP.2.2 (uHat + wHat) hSpAdd
      have hR2 := hRIP.2.2 (uHat - wHat) hSpSub
      rw [hSqAdd] at hR1
      rw [hSqSub] at hR2
      have hPol : 4 * (∑ j : Fin m, Φ uHat j * Φ wHat j) =
          vecL2Sq (Φ (uHat + wHat)) - vecL2Sq (Φ (uHat - wHat)) := by
        rw [map_add, map_sub]
        simp only [vecL2Sq, Pi.add_apply, Pi.sub_apply]
        have hTerm : ∀ j : Fin m,
            (Φ uHat j + Φ wHat j) ^ 2 - (Φ uHat j - Φ wHat j) ^ 2 =
              4 * (Φ uHat j * Φ wHat j) := fun j => by ring
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact (Finset.sum_congr rfl fun j _ => hTerm j).symm
      have hAbsHat : |∑ j : Fin m, Φ uHat j * Φ wHat j| ≤ δ := by
        rw [abs_le]
        constructor <;> linarith
      have hScale : ∑ j : Fin m, Φ uHat j * Φ wHat j =
          (vecL2 u)⁻¹ * (vecL2 w)⁻¹ * ∑ j : Fin m, Φ u j * Φ w j := by
        dsimp [uHat, wHat]
        rw [map_smul, map_smul]
        simp_rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hScale, abs_mul, abs_mul, abs_of_pos (inv_pos.2 huPos),
        abs_of_pos (inv_pos.2 hwPos)] at hAbsHat
      have hMul : (vecL2 u * vecL2 w) * ((vecL2 u)⁻¹ * (vecL2 w)⁻¹ *
          |∑ j : Fin m, Φ u j * Φ w j|) ≤ (vecL2 u * vecL2 w) * δ :=
        mul_le_mul_of_nonneg_left hAbsHat (mul_nonneg huPos.le hwPos.le)
      have hCancel : (vecL2 u * vecL2 w) * ((vecL2 u)⁻¹ * (vecL2 w)⁻¹ *
          |∑ j : Fin m, Φ u j * Φ w j|) = |∑ j : Fin m, Φ u j * Φ w j| := by
        field_simp [huPos.ne', hwPos.ne']
      rw [hCancel] at hMul
      linarith

/-- Cauchy–Schwarz `ℓ₁`-to-`ℓ₂` bound on any subset `S : Finset (Fin N)`:
`∑ i ∈ S, |v i| ≤ √|S| · ‖v_S‖₂`. -/
theorem cauchy_schwarz_finset_abs {N : ℕ} (S : Finset (Fin N)) (v : Fin N → ℝ) :
    ∑ i ∈ S, |v i| ≤ Real.sqrt (S.card : ℝ) * vecL2 (restrictVec S v) := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => |v i|)
  have hOne : (∑ _i ∈ S, (1 : ℝ) ^ 2) = (S.card : ℝ) := by simp
  have hAbs : (∑ i ∈ S, (1 : ℝ) * |v i|) = ∑ i ∈ S, |v i| := by simp
  have hSq : (∑ i ∈ S, |v i| ^ 2) = vecL2Sq (restrictVec S v) := by
    unfold vecL2Sq restrictVec
    rw [← Finset.sum_add_sum_compl S]
    have hIn : (∑ i ∈ S, (if i ∈ S then v i else 0) ^ 2) = ∑ i ∈ S, |v i| ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [hi, ↓reduceIte, sq_abs]
    have hOut : (∑ i ∈ Sᶜ, (if i ∈ S then v i else 0) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hNot : i ∉ S := Finset.mem_compl.1 hi
      simp only [hNot, ↓reduceIte]
      ring
    linarith
  rw [hOne, hAbs, hSq] at hCS
  have hSqrt := Real.sqrt_le_sqrt hCS
  have hL : Real.sqrt ((∑ i ∈ S, |v i|) ^ 2) = ∑ i ∈ S, |v i| :=
    Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hR : Real.sqrt ((S.card : ℝ) * vecL2Sq (restrictVec S v)) =
      Real.sqrt (S.card : ℝ) * vecL2 (restrictVec S v) := by
    unfold vecL2
    exact Real.sqrt_mul (Nat.cast_nonneg _) _
  linarith

private lemma vecL2_eq_zero_iff_eq_zero {N : ℕ} (x : Fin N → ℝ) :
    vecL2 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hSq : vecL2Sq x = 0 := by
      have hNonneg : 0 ≤ vecL2Sq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
      unfold vecL2 at h
      rwa [Real.sqrt_eq_zero hNonneg] at h
    ext i
    have hi : (x i) ^ 2 ≤ vecL2Sq x :=
      Finset.single_le_sum (f := fun k => (x k) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact sq_eq_zero_iff.1 (le_antisymm (hi.trans hSq.le) (sq_nonneg _))
  · intro h
    subst h
    unfold vecL2 vecL2Sq
    simp

/-- `ℓ₂`-Nullspace Property (`HasL2NullSpaceProp`, Foucart–Rauhut '13 Def. 4.21):
`∀ v ∈ ker(Φ), ∀ |S| ≤ s, √s · ‖v_S‖₂ ≤ ρ · ‖v_{Sᶜ}‖₁`. -/
def HasL2NullSpaceProp {N m : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (s : ℕ) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ < 1 ∧
  ∀ v : Fin N → ℝ, Φ v = 0 → ∀ S : Finset (Fin N), S.card ≤ s →
    Real.sqrt (s : ℝ) * vecL2 (restrictVec S v) ≤ ρ * ∑ i ∈ Sᶜ, |v i|

/-- **Foucart–Rauhut `RIP-2 ⇒ Block ℓ₂-NSP` Bound (`δ_{2s} < 1/3`):**
For any `v ∈ ker(Φ)` and disjoint block partition `(B k)_{k < K}` of `Fin N`, `RIP-2` of order
`2s` with `δ < 1/3` implies `√s · ‖v_{B₀}‖₂ ≤ (δ / (1 - 2δ)) ‖v_{B₀ᶜ}‖₁`. -/
theorem rip2_block_l2_nsp_of_lt_one_third {N m : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    {s : ℕ} (hs : 0 < s) {δ : ℝ} (hRIP : HasRIP2 Φ (2 * s) δ) (hδ : δ < 1 / 3)
    (v : Fin N → ℝ) (hvKer : Φ v = 0)
    (K : ℕ) (hK : 1 ≤ K) (B : ℕ → Finset (Fin N))
    (hCard : ∀ k < K, (B k).card ≤ s)
    (hDisj : ∀ k₁ < K, ∀ k₂ < K, k₁ ≠ k₂ → Disjoint (B k₁) (B k₂))
    (hCover : ∀ i : Fin N, ∃ k < K, i ∈ B k)
    (hHead : 2 ≤ K → vecL2 (restrictVec (B 1) v) ≤ vecL2 (restrictVec (B 0) v))
    (hTail : ∀ k, 2 ≤ k → k < K →
      Real.sqrt (s : ℝ) * vecL2 (restrictVec (B k) v) ≤ ∑ i ∈ B (k - 1), |v i|) :
    Real.sqrt (s : ℝ) * vecL2 (restrictVec (B 0) v) ≤
      (δ / (1 - 2 * δ)) * ∑ i ∈ (B 0)ᶜ, |v i| := by
  have hδ0 : 0 ≤ δ := hRIP.1
  have hOneSub2 : 0 < 1 - 2 * δ := by linarith
  have hOneSub1 : 0 < 1 - δ := by linarith
  have hSqrtPos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hs)
  let vk : ℕ → (Fin N → ℝ) := fun k => restrictVec (B k) v
  by_cases hV0Zero : vecL2 (vk 0) = 0
  · change Real.sqrt (s : ℝ) * vecL2 (vk 0) ≤ _
    rw [hV0Zero, mul_zero]
    exact mul_nonneg (div_nonneg hδ0 hOneSub2.le) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · have hV0Pos : 0 < vecL2 (vk 0) := by
      have hNonneg : 0 ≤ vecL2 (vk 0) := Real.sqrt_nonneg _
      exact lt_of_le_of_ne hNonneg (Ne.symm hV0Zero)
    have hUniqueK : ∀ i : Fin N, ∃! k, k ∈ Finset.range K ∧ i ∈ B k := by
      intro i
      obtain ⟨k, hkLt, hkMem⟩ := hCover i
      refine ⟨k, ⟨Finset.mem_range.2 hkLt, hkMem⟩, ?_⟩
      intro k' ⟨hk'R, hk'Mem⟩
      by_contra hNe
      exact Finset.disjoint_left.1 (hDisj k' (Finset.mem_range.1 hk'R) k hkLt hNe) hk'Mem hkMem
    have hDecomp : v = ∑ k ∈ Finset.range K, vk k := by
      ext i
      rw [Finset.sum_apply]
      obtain ⟨k0, ⟨hk0R, hk0Mem⟩, hk0Uniq⟩ := hUniqueK i
      rw [Finset.sum_eq_single k0 (fun k hkR hkNe => by
        have hkNotMem : i ∉ B k := fun hm => hkNe (hk0Uniq k ⟨hkR, hm⟩)
        dsimp [vk, restrictVec]
        simp only [hkNotMem, ↓reduceIte]) (fun h => absurd hk0R h)]
      dsimp [vk, restrictVec]
      simp only [hk0Mem, ↓reduceIte]
    have hSparse : ∀ k < K, IsSparse s (vk k) := by
      intro k hk
      refine (Finset.card_le_card (Finset.subset_iff.2 fun i hi => ?_)).trans (hCard k hk)
      classical
      simp only [vecSupport, Finset.mem_filter, Finset.mem_univ, true_and, vk, restrictVec] at hi
      by_contra hNot
      simp only [hNot, ↓reduceIte] at hi
      exact hi rfl
    have hSparse2 : IsSparse (2 * s) (vk 0) := (hSparse 0 hK).trans (by omega)
    have hPhiSum : Φ (vk 0) + ∑ k ∈ Finset.Ico 1 K, Φ (vk k) = 0 := by
      have hRange : Finset.range K = insert 0 (Finset.Ico 1 K) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      have h0Not : (0 : ℕ) ∉ Finset.Ico 1 K := by simp
      have hLin : Φ v = Φ (vk 0) + ∑ k ∈ Finset.Ico 1 K, Φ (vk k) := by
        conv_lhs => rw [hDecomp]
        rw [hRange, Finset.sum_insert h0Not, map_add, map_sum]
      rw [hvKer] at hLin
      exact hLin.symm
    have hPhi0Neg : Φ (vk 0) = -∑ k ∈ Finset.Ico 1 K, Φ (vk k) := eq_neg_of_add_eq_zero_left hPhiSum
    have hRipLow : (1 - δ) * (vecL2 (vk 0)) ^ 2 ≤ vecL2Sq (Φ (vk 0)) := by
      have hSq : vecL2Sq (vk 0) = (vecL2 (vk 0)) ^ 2 :=
        (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
      rw [← hSq]
      exact (hRIP.2.2 (vk 0) hSparse2).1
    have hUpper : vecL2Sq (Φ (vk 0)) ≤
        ∑ k ∈ Finset.Ico 1 K, δ * (vecL2 (vk 0) * vecL2 (vk k)) := by
      have hExpand : vecL2Sq (Φ (vk 0)) =
          -∑ k ∈ Finset.Ico 1 K, ∑ j : Fin m, Φ (vk 0) j * Φ (vk k) j := by
        dsimp [vecL2Sq]
        calc
          ∑ j : Fin m, Φ (vk 0) j ^ 2
              = ∑ j : Fin m, Φ (vk 0) j * (-∑ k ∈ Finset.Ico 1 K, Φ (vk k)) j := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← hPhi0Neg, sq]
          _ = -∑ k ∈ Finset.Ico 1 K, ∑ j : Fin m, Φ (vk 0) j * Φ (vk k) j := by
                simp_rw [Pi.neg_apply, Finset.sum_apply, mul_neg, Finset.mul_sum,
                  Finset.sum_neg_distrib]
                rw [Finset.sum_comm]
      rw [hExpand]
      have hNegAbs : -∑ k ∈ Finset.Ico 1 K, ∑ j : Fin m, Φ (vk 0) j * Φ (vk k) j ≤
          ∑ k ∈ Finset.Ico 1 K, |∑ j : Fin m, Φ (vk 0) j * Φ (vk k) j| := by
        calc
          -∑ k ∈ Finset.Ico 1 K, ∑ j : Fin m, Φ (vk 0) j * Φ (vk k) j
              ≤ |∑ k ∈ Finset.Ico 1 K, ∑ j : Fin m, Φ (vk 0) j * Φ (vk k) j| := neg_le_abs _
          _ ≤ ∑ k ∈ Finset.Ico 1 K, |∑ j : Fin m, Φ (vk 0) j * Φ (vk k) j| :=
              Finset.abs_sum_le_sum_abs _ _
      refine hNegAbs.trans (Finset.sum_le_sum fun k hk => ?_)
      rw [Finset.mem_Ico] at hk
      refine dot_vecL2_polarization Φ hRIP (hSparse 0 hK) (hSparse k hk.2) fun i => ?_
      dsimp [vk, restrictVec]
      by_cases hi0 : i ∈ B 0
      · have hik : i ∉ B k := Finset.disjoint_left.1 (hDisj 0 hK k hk.2 (by omega)) hi0
        simp only [hik, ↓reduceIte, mul_zero]
      · simp only [hi0, ↓reduceIte, zero_mul]
    have hScaled : (1 - δ) * vecL2 (vk 0) ≤ δ * ∑ k ∈ Finset.Ico 1 K, vecL2 (vk k) := by
      have hCombined : (1 - δ) * (vecL2 (vk 0)) ^ 2 ≤
          vecL2 (vk 0) * (δ * ∑ k ∈ Finset.Ico 1 K, vecL2 (vk k)) := by
        calc
          (1 - δ) * (vecL2 (vk 0)) ^ 2 ≤ vecL2Sq (Φ (vk 0)) := hRipLow
          _ ≤ ∑ k ∈ Finset.Ico 1 K, δ * (vecL2 (vk 0) * vecL2 (vk k)) := hUpper
          _ = vecL2 (vk 0) * (δ * ∑ k ∈ Finset.Ico 1 K, vecL2 (vk k)) := by
              have hEq : ∀ k ∈ Finset.Ico 1 K,
                  δ * (vecL2 (vk 0) * vecL2 (vk k)) = vecL2 (vk 0) * (δ * vecL2 (vk k)) :=
                fun _ _ => by ring
              rw [Finset.sum_congr rfl hEq, ← Finset.mul_sum, ← Finset.mul_sum]
      nlinarith
    by_cases hK1 : K = 1
    · subst hK1
      simp only [Finset.Ico_self, Finset.sum_empty, mul_zero] at hScaled
      have hPos : 0 < (1 - δ) * vecL2 (vk 0) := mul_pos hOneSub1 hV0Pos
      linarith
    · have hK2 : 2 ≤ K := by omega
      have hIcoSplit : ∑ k ∈ Finset.Ico 1 K, vecL2 (vk k) =
          vecL2 (vk 1) + ∑ k ∈ Finset.Ico 2 K, vecL2 (vk k) := by
        have hEq : Finset.Ico 1 K = insert 1 (Finset.Ico 2 K) := by
          ext k
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        rw [hEq, Finset.sum_insert (by simp)]
      have hTailSum : Real.sqrt (s : ℝ) * ∑ k ∈ Finset.Ico 2 K, vecL2 (vk k) ≤
          ∑ i ∈ (B 0)ᶜ, |v i| := by
        rw [Finset.mul_sum]
        have hStep1 : (∑ k ∈ Finset.Ico 2 K, Real.sqrt (s : ℝ) * vecL2 (vk k)) ≤
            ∑ k ∈ Finset.Ico 2 K, ∑ i ∈ B (k - 1), |v i| :=
          Finset.sum_le_sum fun k hk => hTail k (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2
        have hShift : (∑ k ∈ Finset.Ico 2 K, ∑ i ∈ B (k - 1), |v i|) =
            ∑ j ∈ Finset.Ico 1 (K - 1), ∑ i ∈ B j, |v i| := by
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk
            rw [Finset.mem_Ico] at hk ⊢
            omega
          · intro k₁ hk₁ k₂ hk₂ heq
            rw [Finset.mem_Ico] at hk₁ hk₂
            omega
          · intro j hj
            rw [Finset.mem_Ico] at hj
            refine ⟨j + 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
          · intro k _
            rfl
        have hSubIco : (∑ j ∈ Finset.Ico 1 (K - 1), ∑ i ∈ B j, |v i|) ≤
            ∑ j ∈ Finset.Ico 1 K, ∑ i ∈ B j, |v i| :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico_right (by omega))
            (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        have hCompl : (∑ j ∈ Finset.Ico 1 K, ∑ i ∈ B j, |v i|) = ∑ i ∈ (B 0)ᶜ, |v i| := by
          have hAll : (∑ j ∈ Finset.range K, ∑ i ∈ B j, |v i|) = ∑ i : Fin N, |v i| := by
            have hSwap : (∑ j ∈ Finset.range K, ∑ i ∈ B j, |v i|) =
                ∑ i : Fin N, ∑ j ∈ Finset.range K, if i ∈ B j then |v i| else 0 := by
              have hF : ∀ j ∈ Finset.range K, (∑ i ∈ B j, |v i|) =
                  ∑ i : Fin N, if i ∈ B j then |v i| else 0 := fun j _ => by
                rw [← Finset.sum_filter]
                refine Finset.sum_congr (by ext i; simp) fun _ _ => rfl
              rw [Finset.sum_congr rfl hF, Finset.sum_comm]
            rw [hSwap]
            refine Finset.sum_congr rfl fun i _ => ?_
            obtain ⟨k0, ⟨hk0R, hk0Mem⟩, hk0Uniq⟩ := hUniqueK i
            rw [Finset.sum_eq_single k0 (fun k hkR hkNe => by
              have hNot : i ∉ B k := fun hm => hkNe (hk0Uniq k ⟨hkR, hm⟩)
              simp only [hNot, ↓reduceIte]) (fun h => absurd hk0R h)]
            simp only [hk0Mem, ↓reduceIte]
          have hRange : Finset.range K = insert 0 (Finset.Ico 1 K) := by
            ext k
            simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
            omega
          rw [hRange, Finset.sum_insert (by simp)] at hAll
          have hSplitUniv : ∑ i : Fin N, |v i| = (∑ i ∈ B 0, |v i|) + ∑ i ∈ (B 0)ᶜ, |v i| := by
            rw [Finset.sum_add_sum_compl]
          linarith
        linarith
      have hHeadB := hHead hK2
      have h1 : (1 - δ) * (Real.sqrt (s : ℝ) * vecL2 (vk 0)) ≤
          δ * (Real.sqrt (s : ℝ) * vecL2 (vk 1)) +
            δ * (Real.sqrt (s : ℝ) * ∑ k ∈ Finset.Ico 2 K, vecL2 (vk k)) := by
        calc
          (1 - δ) * (Real.sqrt (s : ℝ) * vecL2 (vk 0))
              = Real.sqrt (s : ℝ) * ((1 - δ) * vecL2 (vk 0)) := by ring
          _ ≤ Real.sqrt (s : ℝ) * (δ * ∑ k ∈ Finset.Ico 1 K, vecL2 (vk k)) :=
              mul_le_mul_of_nonneg_left hScaled hSqrtPos.le
          _ = δ * (Real.sqrt (s : ℝ) * vecL2 (vk 1)) +
                δ * (Real.sqrt (s : ℝ) * ∑ k ∈ Finset.Ico 2 K, vecL2 (vk k)) := by
              rw [hIcoSplit]
              ring
      have h2 : δ * (Real.sqrt (s : ℝ) * vecL2 (vk 1)) ≤
          δ * (Real.sqrt (s : ℝ) * vecL2 (vk 0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHeadB hSqrtPos.le) hδ0
      have h3 : δ * (Real.sqrt (s : ℝ) * ∑ k ∈ Finset.Ico 2 K, vecL2 (vk k)) ≤
          δ * ∑ i ∈ (B 0)ᶜ, |v i| :=
        mul_le_mul_of_nonneg_left hTailSum hδ0
      have h4 : (1 - 2 * δ) * (Real.sqrt (s : ℝ) * vecL2 (vk 0)) ≤ δ * ∑ i ∈ (B 0)ᶜ, |v i| := by
        linarith
      change Real.sqrt (s : ℝ) * vecL2 (vk 0) ≤ _
      rw [div_mul_eq_mul_div, le_div_iff₀ hOneSub2]
      linarith

/-- **Foucart–Rauhut `RIP-2 ⇒ Block ℓ₁-NSP` Bound (`δ_{2s} < 1/3`):**
For any `v ∈ ker(Φ)` and disjoint block partition `(B k)_{k < K}` of `Fin N` where each block has
size `≤ s`, `‖v_{B₁}‖₂ ≤ ‖v_{B₀}‖₂`, and subsequent blocks satisfy `√s · ‖v_{B_k}‖₂ ≤ ‖v_{B_{k-1}}‖₁`,
`RIP-2` of order `2s` with `δ < 1/3` implies `‖v_{B₀}‖₁ ≤ (δ / (1 - 2δ)) ‖v_{B₀ᶜ}‖₁`. -/
theorem rip2_block_nsp_of_lt_one_third {N m : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    {s : ℕ} (hs : 0 < s) {δ : ℝ} (hRIP : HasRIP2 Φ (2 * s) δ) (hδ : δ < 1 / 3)
    (v : Fin N → ℝ) (hvKer : Φ v = 0)
    (K : ℕ) (hK : 1 ≤ K) (B : ℕ → Finset (Fin N))
    (hCard : ∀ k < K, (B k).card ≤ s)
    (hDisj : ∀ k₁ < K, ∀ k₂ < K, k₁ ≠ k₂ → Disjoint (B k₁) (B k₂))
    (hCover : ∀ i : Fin N, ∃ k < K, i ∈ B k)
    (hHead : 2 ≤ K → vecL2 (restrictVec (B 1) v) ≤ vecL2 (restrictVec (B 0) v))
    (hTail : ∀ k, 2 ≤ k → k < K →
      Real.sqrt (s : ℝ) * vecL2 (restrictVec (B k) v) ≤ ∑ i ∈ B (k - 1), |v i|) :
    ∑ i ∈ B 0, |v i| ≤ (δ / (1 - 2 * δ)) * ∑ i ∈ (B 0)ᶜ, |v i| := by
  have hL2 := rip2_block_l2_nsp_of_lt_one_third Φ hs hRIP hδ v hvKer K hK B hCard hDisj hCover
    hHead hTail
  have hCS0 : ∑ i ∈ B 0, |v i| ≤ Real.sqrt (s : ℝ) * vecL2 (restrictVec (B 0) v) := by
    have hCard0 : Real.sqrt ((B 0).card : ℝ) ≤ Real.sqrt (s : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.2 (hCard 0 hK))
    have h1 := cauchy_schwarz_finset_abs (B 0) v
    have h2 : Real.sqrt ((B 0).card : ℝ) * vecL2 (restrictVec (B 0) v) ≤
        Real.sqrt (s : ℝ) * vecL2 (restrictVec (B 0) v) :=
      mul_le_mul_of_nonneg_right hCard0 (Real.sqrt_nonneg _)
    exact h1.trans h2
  exact hCS0.trans hL2

private lemma finset_card_filter_ico {N a b : ℕ} (hb : b ≤ N) :
    (Finset.univ.filter fun j : Fin N => a ≤ j.1 ∧ j.1 < b).card = b - a := by
  rw [← Nat.card_Ico a b]
  refine Finset.card_bij (fun (j : Fin N) _ => (j.1 : ℕ)) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj
    exact Finset.mem_Ico.2 hj.2
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro m hm
    rw [Finset.mem_Ico] at hm
    refine ⟨⟨m, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩, rfl⟩

/-- **Foucart–Rauhut `RIP-2 ⇒ ℓ₂-NSP` (`δ_{2s} < 1/3`):**
Every `Φ` with `RIP-2` of order `2s` and `δ < 1/3` satisfies `HasL2NullSpaceProp Φ s (δ / (1 - 2δ))`. -/
theorem rip2_implies_l2_nsp {N m : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    {s : ℕ} {δ : ℝ} (hRIP : HasRIP2 Φ (2 * s) δ) (hδ : δ < 1 / 3) :
    HasL2NullSpaceProp Φ s (δ / (1 - 2 * δ)) := by
  have hδ0 : 0 ≤ δ := hRIP.1
  have hOneSub2 : 0 < 1 - 2 * δ := by linarith
  refine ⟨div_nonneg hδ0 hOneSub2.le, (div_lt_one hOneSub2).2 (by linarith), ?_⟩
  intro v hvKer S hSCard
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [Real.sqrt_zero, zero_mul]
    exact mul_nonneg (div_nonneg hδ0 hOneSub2.le) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · let π : Equiv.Perm (Fin N) := Tuple.sort (fun i => |v i|)
    let τ : Equiv.Perm (Fin N) := Fin.revPerm.trans π
    have hTauAnti : ∀ j₁ j₂ : Fin N, j₁ ≤ j₂ → |v (τ j₂)| ≤ |v (τ j₁)| := by
      intro j₁ j₂ hj
      exact Tuple.monotone_sort (fun i => |v i|) (Fin.rev_le_rev.2 hj)
    let B : ℕ → Finset (Fin N) := fun k =>
      (Finset.univ.filter fun j : Fin N => k * s ≤ j.1 ∧ j.1 < (k + 1) * s).map τ.toEmbedding
    have hBlockStrict : ∀ {k₁ k₂ : ℕ} {i₁ i₂ : Fin N}, i₁ ∈ B k₁ → i₂ ∈ B k₂ → k₁ < k₂ →
        |v i₂| ≤ |v i₁| := by
      intro k₁ k₂ i₁ i₂ hi₁ hi₂ hlt
      rcases Finset.mem_map.1 hi₁ with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_map.1 hi₂ with ⟨j₂, hj₂, rfl⟩
      rw [Finset.mem_filter] at hj₁ hj₂
      have hkMul : (k₁ + 1) * s ≤ k₂ * s := Nat.mul_le_mul_right s (by omega)
      have hLe : j₁ ≤ j₂ :=
        Nat.le_trans (Nat.le_of_lt hj₁.2.2) (Nat.le_trans hkMul hj₂.2.1)
      exact hTauAnti j₁ j₂ hLe
    have hCardAll : ∀ k : ℕ, (B k).card ≤ s := by
      intro k
      rw [Finset.card_map]
      have hInj : Set.InjOn Fin.val
          (Finset.univ.filter fun j : Fin N => k * s ≤ j.1 ∧ j.1 < (k + 1) * s : Set (Fin N)) :=
        fun a _ b _ h => Fin.ext h
      have hMapCard : (Finset.univ.filter fun j : Fin N => k * s ≤ j.1 ∧ j.1 < (k + 1) * s).card ≤
          (Finset.Ico (k * s) ((k + 1) * s)).card := by
        refine Finset.card_le_card_of_injOn Fin.val (fun j hj => ?_) hInj
        rw [Finset.mem_coe, Finset.mem_filter] at hj
        exact Finset.mem_Ico.2 hj.2
      rw [Nat.card_Ico] at hMapCard
      have hDiff : (k + 1) * s - k * s = s := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
      omega
    have hDisj : ∀ k₁ < N + 1, ∀ k₂ < N + 1, k₁ ≠ k₂ → Disjoint (B k₁) (B k₂) := by
      intro k₁ _ k₂ _ hNe
      rw [Finset.disjoint_map, Finset.disjoint_filter]
      intro j _ h1 h2
      rcases lt_or_gt_of_ne hNe with hlt | hgt
      · have hMul : (k₁ + 1) * s ≤ k₂ * s := Nat.mul_le_mul_right s (by omega)
        omega
      · have hMul : (k₂ + 1) * s ≤ k₁ * s := Nat.mul_le_mul_right s (by omega)
        omega
    have hCover : ∀ i : Fin N, ∃ k < N + 1, i ∈ B k := by
      intro i
      let j := τ.symm i
      let k := j.1 / s
      refine ⟨k, ?_, ?_⟩
      · have hk1 : k ≤ j.1 := Nat.div_le_self j.1 s
        exact Nat.lt_of_le_of_lt hk1 (Nat.lt_succ_of_lt j.2)
      · refine Finset.mem_map.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · exact Nat.div_mul_le_self j.1 s
        · rw [Nat.mul_comm]
          exact Nat.lt_mul_div_succ j.1 hs
        · simp [j]
    have hPrevFull : ∀ k, 1 ≤ k → (B k).Nonempty → (B (k - 1)).card = s := by
      intro k hk hne
      rcases hne with ⟨i0, hi0⟩
      rcases Finset.mem_map.1 hi0 with ⟨j0, hj0, _⟩
      rw [Finset.mem_filter] at hj0
      have hkMul : k * s ≤ j0.1 := hj0.2.1
      have hBounds : k * s ≤ N := hkMul.trans (Nat.le_of_lt j0.2)
      rw [Finset.card_map]
      have hEq : (k - 1 + 1) * s = k * s := by rw [Nat.sub_add_cancel hk]
      rw [hEq, finset_card_filter_ico hBounds]
      have hSub : k * s - (k - 1) * s = s := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, Nat.add_mul, Nat.one_mul]
        exact Nat.add_sub_cancel_left _ _
      exact hSub
    have hTailStep : ∀ k, 1 ≤ k →
        Real.sqrt (s : ℝ) * vecL2 (restrictVec (B k) v) ≤ ∑ i ∈ B (k - 1), |v i| := by
      intro k hk
      by_cases hEmpty : B k = ∅
      · have hZero : restrictVec (B k) v = 0 := by
          ext i
          simp [restrictVec, hEmpty]
        rw [hZero, (vecL2_eq_zero_iff_eq_zero _).2 rfl, mul_zero]
        exact Finset.sum_nonneg fun _ _ => abs_nonneg _
      · have hNe : (B k).Nonempty := Finset.nonempty_iff_ne_empty.2 hEmpty
        have hCardPrev : (B (k - 1)).card = s := hPrevFull k hk hNe
        have hPointwise : ∀ i ∈ B k, (s : ℝ) * |v i| ≤ ∑ i' ∈ B (k - 1), |v i'| := by
          intro i hi
          have hLe : ∀ i' ∈ B (k - 1), |v i| ≤ |v i'| := fun i' hi' =>
            hBlockStrict hi' hi (by omega)
          have hSum := Finset.sum_le_sum (s := B (k - 1)) fun i' hi' => hLe i' hi'
          rw [Finset.sum_const, hCardPrev, nsmul_eq_mul] at hSum
          exact hSum
        have hPointSq : ∀ i ∈ B k,
            (s : ℝ) ^ 2 * (v i) ^ 2 ≤ (∑ i' ∈ B (k - 1), |v i'|) ^ 2 := by
          intro i hi
          have hBase := hPointwise i hi
          have hSq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hBase 2
          rwa [mul_pow, sq_abs] at hSq
        have hSumSq : (s : ℝ) ^ 2 * vecL2Sq (restrictVec (B k) v) ≤
            (s : ℝ) * (∑ i' ∈ B (k - 1), |v i'|) ^ 2 := by
          have hSub : vecL2Sq (restrictVec (B k) v) = ∑ i ∈ B k, (v i) ^ 2 := by
            unfold vecL2Sq restrictVec
            rw [← Finset.sum_add_sum_compl (B k)]
            have hIn : (∑ i ∈ B k, (if i ∈ B k then v i else 0) ^ 2) = ∑ i ∈ B k, (v i) ^ 2 :=
              Finset.sum_congr rfl fun i hi => by simp only [hi, ↓reduceIte]
            have hOut : (∑ i ∈ (B k)ᶜ, (if i ∈ B k then v i else 0) ^ 2) = 0 :=
              Finset.sum_eq_zero fun i hi => by
                have hNot : i ∉ B k := Finset.mem_compl.1 hi
                simp only [hNot, ↓reduceIte]
                ring
            linarith
          rw [hSub, Finset.mul_sum]
          calc
            ∑ i ∈ B k, (s : ℝ) ^ 2 * (v i) ^ 2
                ≤ ∑ _i ∈ B k, (∑ i' ∈ B (k - 1), |v i'|) ^ 2 :=
                  Finset.sum_le_sum fun i hi => hPointSq i hi
            _ = ((B k).card : ℝ) * (∑ i' ∈ B (k - 1), |v i'|) ^ 2 := by
                  simp [nsmul_eq_mul]
            _ ≤ (s : ℝ) * (∑ i' ∈ B (k - 1), |v i'|) ^ 2 :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hCardAll k)) (sq_nonneg _)
        have hsPos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs
        have hDivS : (s : ℝ) * vecL2Sq (restrictVec (B k) v) ≤
            (∑ i' ∈ B (k - 1), |v i'|) ^ 2 := by nlinarith
        have hSqrt := Real.sqrt_le_sqrt hDivS
        have hL : Real.sqrt ((s : ℝ) * vecL2Sq (restrictVec (B k) v)) =
            Real.sqrt (s : ℝ) * vecL2 (restrictVec (B k) v) := by
          unfold vecL2
          exact Real.sqrt_mul hsPos.le _
        have hR : Real.sqrt ((∑ i' ∈ B (k - 1), |v i'|) ^ 2) = ∑ i' ∈ B (k - 1), |v i'| :=
          Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        linarith
    have hHead1 : 2 ≤ N + 1 → vecL2 (restrictVec (B 1) v) ≤ vecL2 (restrictVec (B 0) v) := by
      intro _
      have hsSqrtPos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hs)
      have h1 := hTailStep 1 (by omega)
      have h2 := cauchy_schwarz_finset_abs (B 0) v
      have h3 : Real.sqrt ((B 0).card : ℝ) ≤ Real.sqrt (s : ℝ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.2 (hCardAll 0))
      have h4 : Real.sqrt ((B 0).card : ℝ) * vecL2 (restrictVec (B 0) v) ≤
          Real.sqrt (s : ℝ) * vecL2 (restrictVec (B 0) v) :=
        mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
      have hMul : Real.sqrt (s : ℝ) * vecL2 (restrictVec (B 1) v) ≤
          Real.sqrt (s : ℝ) * vecL2 (restrictVec (B 0) v) := by
        simpa using h1.trans (h2.trans h4)
      exact le_of_mul_le_mul_left hMul hsSqrtPos
    have hBlockL2NSP : Real.sqrt (s : ℝ) * vecL2 (restrictVec (B 0) v) ≤
        (δ / (1 - 2 * δ)) * ∑ i ∈ (B 0)ᶜ, |v i| :=
      rip2_block_l2_nsp_of_lt_one_third Φ hs hRIP hδ v hvKer (N + 1) (by omega) B
        (fun k _ => hCardAll k) hDisj hCover hHead1 (fun k hk _ => hTailStep k (by omega))
    have hSumRestrictSq : ∀ T : Finset (Fin N),
        vecL2Sq (restrictVec T v) = ∑ i ∈ T, (v i) ^ 2 := fun T => by
      unfold vecL2Sq restrictVec
      rw [← Finset.sum_add_sum_compl T]
      have hIn : (∑ i ∈ T, (if i ∈ T then v i else 0) ^ 2) = ∑ i ∈ T, (v i) ^ 2 :=
        Finset.sum_congr rfl fun i hi => by simp only [hi, ↓reduceIte]
      have hOut : (∑ i ∈ Tᶜ, (if i ∈ T then v i else 0) ^ 2) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hNot : i ∉ T := Finset.mem_compl.1 hi
          simp only [hNot, ↓reduceIte]
          ring
      linarith
    have hTopCompare : ∀ (f : Fin N → ℝ), (∀ i, 0 ≤ f i) →
        (∀ {i j : Fin N}, j ∈ B 0 → i ∉ B 0 → f i ≤ f j) →
        ∑ i ∈ S, f i ≤ ∑ i ∈ B 0, f i := by
      intro f hfNN hfOrder
      by_cases hFull : (B 0).card < s
      · have hAllB0 : B 0 = Finset.univ := by
          by_contra hNe
          have hEx : ∃ i : Fin N, i ∉ B 0 := by
            by_contra hForall
            push Not at hForall
            exact hNe (Finset.eq_univ_iff_forall.2 hForall)
          rcases hEx with ⟨i0, hi0⟩
          have hsN : s ≤ N := by
            by_contra hLt
            have hNs : N < s := by omega
            have hiIn : i0 ∈ B 0 := by
              let j := τ.symm i0
              refine Finset.mem_map.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
              · omega
              · simp only [zero_add, one_mul]
                exact Nat.lt_trans j.2 hNs
              · simp [j]
            exact hi0 hiIn
          have hFilt : (Finset.univ.filter fun j : Fin N => 0 * s ≤ j.1 ∧ j.1 < (0 + 1) * s) =
              Finset.univ.filter fun j : Fin N => 0 ≤ j.1 ∧ j.1 < s := by
            ext j
            simp
          have hEq : (B 0).card = s := by
            rw [Finset.card_map, hFilt, finset_card_filter_ico hsN]
            omega
          omega
        rw [hAllB0]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun _ _ _ => hfNN _)
      · have hB0Card : (B 0).card = s := le_antisymm (hCardAll 0) (by omega)
        by_cases hSub : (S \ B 0) = ∅
        · have hSsub : S ⊆ B 0 := Finset.sdiff_eq_empty_iff_subset.1 hSub
          exact Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun _ _ _ => hfNN _)
        · have hDiffNe : (S \ B 0).Nonempty := Finset.nonempty_iff_ne_empty.2 hSub
          obtain ⟨i0, hi0Mem, hi0Max⟩ := Finset.exists_max_image (S \ B 0) f hDiffNe
          have hCardLe : (S \ B 0).card ≤ (B 0 \ S).card := by
            have h1 := Finset.card_sdiff_add_card_inter S (B 0)
            have h2 := Finset.card_sdiff_add_card_inter (B 0) S
            rw [Finset.inter_comm] at h2
            omega
          have hDiffSum : ∑ i ∈ S \ B 0, f i ≤ ∑ j ∈ B 0 \ S, f j := by
            have hi0Out : i0 ∉ B 0 := (Finset.mem_sdiff.1 hi0Mem).2
            calc
              ∑ i ∈ S \ B 0, f i
                  ≤ ∑ _i ∈ S \ B 0, f i0 := Finset.sum_le_sum fun i hi => hi0Max i hi
              _ = ((S \ B 0).card : ℝ) * f i0 := by simp [nsmul_eq_mul]
              _ ≤ ((B 0 \ S).card : ℝ) * f i0 :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.2 hCardLe) (hfNN i0)
              _ = ∑ _j ∈ B 0 \ S, f i0 := by simp [nsmul_eq_mul]
              _ ≤ ∑ j ∈ B 0 \ S, f j :=
                  Finset.sum_le_sum fun j hj => hfOrder (Finset.mem_sdiff.1 hj).1 hi0Out
          have hDisjInterSdiff : ∀ A B : Finset (Fin N), Disjoint (A ∩ B) (A \ B) := fun A B =>
            Finset.disjoint_left.2 fun _ hx1 hx2 =>
              (Finset.mem_sdiff.1 hx2).2 (Finset.mem_inter.1 hx1).2
          have hSsplit : ∑ i ∈ S, f i = (∑ i ∈ S ∩ B 0, f i) + ∑ i ∈ S \ B 0, f i := by
            have h1 := Finset.sum_union (hDisjInterSdiff S (B 0)) (f := f)
            have hU : (S ∩ B 0) ∪ (S \ B 0) = S := by
              ext j; by_cases hj : j ∈ B 0 <;> simp [hj]
            rw [hU] at h1
            exact h1
          have hBsplit : ∑ i ∈ B 0, f i = (∑ i ∈ S ∩ B 0, f i) + ∑ j ∈ B 0 \ S, f j := by
            have h1 := Finset.sum_union (hDisjInterSdiff (B 0) S) (f := f)
            have hU : (B 0 ∩ S) ∪ (B 0 \ S) = B 0 := by
              ext j; by_cases hj : j ∈ S <;> simp [hj]
            rw [hU, Finset.inter_comm (B 0) S] at h1
            exact h1
          linarith
    have hOrderAbs : ∀ {i j : Fin N}, j ∈ B 0 → i ∉ B 0 → |v i| ≤ |v j| := by
      intro i j hj hiOut
      obtain ⟨k, _, hik⟩ := hCover i
      have hkPos : 0 < k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this
        exact hiOut hik
      exact hBlockStrict hj hik hkPos
    have hTopAbs : ∑ i ∈ S, |v i| ≤ ∑ i ∈ B 0, |v i| :=
      hTopCompare (fun i => |v i|) (fun _ => abs_nonneg _) (fun hj hi => hOrderAbs hj hi)
    have hTopSq : vecL2 (restrictVec S v) ≤ vecL2 (restrictVec (B 0) v) := by
      refine Real.sqrt_le_sqrt ?_
      rw [hSumRestrictSq S, hSumRestrictSq (B 0)]
      refine hTopCompare (fun i => (v i) ^ 2) (fun _ => sq_nonneg _) ?_
      intro i j hj hi
      have hAbs := hOrderAbs hj hi
      have hSq := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
      simpa [sq_abs] using hSq
    have hCompSum : ∑ i ∈ (B 0)ᶜ, |v i| ≤ ∑ i ∈ Sᶜ, |v i| := by
      have hTot1 : ∑ i : Fin N, |v i| = (∑ i ∈ B 0, |v i|) + ∑ i ∈ (B 0)ᶜ, |v i| := by
        rw [Finset.sum_add_sum_compl]
      have hTot2 : ∑ i : Fin N, |v i| = (∑ i ∈ S, |v i|) + ∑ i ∈ Sᶜ, |v i| := by
        rw [Finset.sum_add_sum_compl]
      linarith
    have hRhoNonneg : 0 ≤ δ / (1 - 2 * δ) := div_nonneg hδ0 hOneSub2.le
    calc
      Real.sqrt (s : ℝ) * vecL2 (restrictVec S v)
          ≤ Real.sqrt (s : ℝ) * vecL2 (restrictVec (B 0) v) :=
            mul_le_mul_of_nonneg_left hTopSq (Real.sqrt_nonneg _)
      _ ≤ (δ / (1 - 2 * δ)) * ∑ i ∈ (B 0)ᶜ, |v i| := hBlockL2NSP
      _ ≤ (δ / (1 - 2 * δ)) * ∑ i ∈ Sᶜ, |v i| :=
            mul_le_mul_of_nonneg_left hCompSum hRhoNonneg

/-- **Foucart–Rauhut Theorem 6.13 (`RIP-2 ⇒ NSP` for `δ_{2s} < 1/3`):**
Every `Φ` with `RIP-2` of order `2s` and `δ < 1/3` satisfies the uniform `ℓ₁` nullspace
property `HasNullSpaceProp Φ s (δ / (1 - 2δ))`. -/
theorem rip2_implies_nsp {N m : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    {s : ℕ} {δ : ℝ} (hRIP : HasRIP2 Φ (2 * s) δ) (hδ : δ < 1 / 3) :
    HasNullSpaceProp Φ s (δ / (1 - 2 * δ)) := by
  have hL2 := rip2_implies_l2_nsp Φ hRIP hδ
  refine ⟨hL2.1, hL2.2.1, fun v hvKer S hSCard => ?_⟩
  have hCS := cauchy_schwarz_finset_abs S v
  have hCardS : Real.sqrt (S.card : ℝ) ≤ Real.sqrt (s : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.2 hSCard)
  have h2 : Real.sqrt (S.card : ℝ) * vecL2 (restrictVec S v) ≤
      Real.sqrt (s : ℝ) * vecL2 (restrictVec S v) :=
    mul_le_mul_of_nonneg_right hCardS (Real.sqrt_nonneg _)
  exact hCS.trans (h2.trans (hL2.2.2 v hvKer S hSCard))

/-- **Foucart–Rauhut Stability (`NSP ⇒ ℓ₁` Approximation Error):**
Under `HasNullSpaceProp Φ s ρ` (`ρ < 1`), any `ℓ₁`-minimizing solution `xHat` to `Φ xHat = Φ x`
satisfies `‖xHat - x‖₁ ≤ (2 (1 + ρ) / (1 - ρ)) ∑_{i ∉ S} |x_i|` for every `|S| ≤ s`. -/
theorem nsp_stable_l1_error {N m : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    {s : ℕ} {ρ : ℝ} (hNSP : HasNullSpaceProp Φ s ρ)
    {x xHat : Fin N → ℝ} (hPhi : Φ xHat = Φ x) (hMin : vecL1 xHat ≤ vecL1 x)
    (S : Finset (Fin N)) (hS : S.card ≤ s) :
    vecL1 (xHat - x) ≤ (2 * (1 + ρ) / (1 - ρ)) * ∑ i ∈ Sᶜ, |x i| := by
  rcases hNSP with ⟨_, hρ1, hNsp⟩
  let v : Fin N → ℝ := xHat - x
  have hvKer : Φ v = 0 := by
    dsimp [v]
    rw [map_sub, hPhi, sub_self]
  have hSBound : ∑ i ∈ S, |v i| ≤ ρ * ∑ i ∈ Sᶜ, |v i| := hNsp v hvKer S hS
  have hTriS : (∑ i ∈ S, |x i|) - ∑ i ∈ S, |v i| ≤ ∑ i ∈ S, |xHat i| := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := abs_add_le (xHat i) (-v i)
    have h2 : xHat i + -v i = x i := by dsimp [v]; ring
    rw [h2, abs_neg] at h1
    linarith
  have hTriC : (∑ i ∈ Sᶜ, |v i|) - ∑ i ∈ Sᶜ, |x i| ≤ ∑ i ∈ Sᶜ, |xHat i| := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := abs_add_le (xHat i) (-x i)
    have h2 : xHat i + -x i = v i := by dsimp [v]; ring
    rw [h2, abs_neg] at h1
    linarith
  have hSplitX : vecL1 x = (∑ i ∈ S, |x i|) + ∑ i ∈ Sᶜ, |x i| := by
    unfold vecL1; rw [Finset.sum_add_sum_compl]
  have hSplitHat : vecL1 xHat = (∑ i ∈ S, |xHat i|) + ∑ i ∈ Sᶜ, |xHat i| := by
    unfold vecL1; rw [Finset.sum_add_sum_compl]
  have hCompLe : (1 - ρ) * ∑ i ∈ Sᶜ, |v i| ≤ 2 * ∑ i ∈ Sᶜ, |x i| := by
    linarith
  have hOneSubPos : 0 < 1 - ρ := by linarith
  have hCompDiv : ∑ i ∈ Sᶜ, |v i| ≤ (2 / (1 - ρ)) * ∑ i ∈ Sᶜ, |x i| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hOneSubPos]
    linarith
  have hSplitV : vecL1 v = (∑ i ∈ S, |v i|) + ∑ i ∈ Sᶜ, |v i| := by
    unfold vecL1; rw [Finset.sum_add_sum_compl]
  have hVBound : vecL1 v ≤ (1 + ρ) * ∑ i ∈ Sᶜ, |v i| := by linarith
  have hOneAddNonneg : 0 ≤ 1 + ρ := by linarith
  calc
    vecL1 (xHat - x) = vecL1 v := rfl
    _ ≤ (1 + ρ) * ∑ i ∈ Sᶜ, |v i| := hVBound
    _ ≤ (1 + ρ) * ((2 / (1 - ρ)) * ∑ i ∈ Sᶜ, |x i|) :=
        mul_le_mul_of_nonneg_left hCompDiv hOneAddNonneg
    _ = (2 * (1 + ρ) / (1 - ρ)) * ∑ i ∈ Sᶜ, |x i| := by ring

/-- **Foucart–Rauhut Uniform `RIP-2 ⇒ Uniform ℓ₁ Recovery`:**
Every sensing map with `HasRIP2 Φ (2 * s) δ` and `δ < 1/3` uniquely recovers **all** `s`-sparse
signals simultaneously via `ℓ₁` minimization. -/
theorem rip2_implies_uniform_l1_recovery {N m : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    {s : ℕ} {δ : ℝ} (hRIP : HasRIP2 Φ (2 * s) δ) (hδ : δ < 1 / 3) :
    ∀ x₀ : Fin N → ℝ, IsSparse s x₀ → IsUniqueL1Minimizer Φ x₀ :=
  nsp_implies_uniform_l1_recovery Φ (rip2_implies_nsp Φ hRIP hδ)

/-- **ALMT vs. Foucart–Rauhut Optimality Synthesis:**
Compares uniform `RIP-2` / `NSP` recovery guarantees (`δ_{2s} < 1/3`) against non-uniform `ALMT`
conic phase transitions:
1. Uniform `RIP-2` certifies every `s`-sparse signal (`IsUniqueL1Minimizer`) at once with `NSP`
   constant `δ / (1 - 2δ) < 1`;
2. `ALMT` sharpens the non-uniform threshold directly to `m ≈ δ(C)` with variance tail
   `Var(V_C) / (m - δ(C))²` above `δ(C)` and failure tail `≥ 1 - Var(V_C) / (δ(C) - m)²` below;
3. For any closed convex cone `C`, `(conicGaussianSphereWidth C)² ≤ statDim C` and
   `statDim C + statDim C° = dim E`, with `statDim (ℝ₊^N) = N / 2` cutting ambient dimension in
   half when sign constraints hold. -/
theorem almt_vs_foucart_rauhut_optimality_comparison
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (C : ProperCone ℝ E)
    {N m s : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    {δ : ℝ} (hRIP : HasRIP2 Φ (2 * s) δ) (hδ : δ < 1 / 3)
    (v : ConicIntrinsicDistribution N) :
    (HasNullSpaceProp Φ s (δ / (1 - 2 * δ)) ∧
      ∀ x₀ : Fin N → ℝ, IsSparse s x₀ → IsUniqueL1Minimizer Φ x₀) ∧
    (conicGaussianWidth C ^ 2 ≤ statDim C ∧
      statDim C + statDim (polarCone (C : Set E)) = (Module.finrank ℝ E : ℝ) ∧
      statDim (nonnegOrthantCone N) = (N : ℝ) / 2) ∧
    ((∀ {m' t : ℝ}, 0 < t → intrinsicStatDim v + t ≤ m' →
        intrinsicUpperTail v m' ≤ intrinsicVar v / t ^ 2) ∧
     (∀ {m' t : ℝ}, 0 < t → m' ≤ intrinsicStatDim v - t →
        1 - intrinsicVar v / t ^ 2 ≤ 1 - intrinsicLowerTail v m')) := by
  refine ⟨⟨rip2_implies_nsp Φ hRIP hδ, rip2_implies_uniform_l1_recovery Φ hRIP hδ⟩,
    ⟨?_, almt_statDim_complementarity C, statDim_nonnegOrthantCone N⟩, ?_⟩
  · have hEq := almt_statDim_eq_width_sq_plus_variance C
    have hVar : 0 ≤ ProbabilityTheory.variance (fun g : E => ‖coneProj C g‖) (stdGaussian E) :=
      ProbabilityTheory.variance_nonneg _ _
    linarith
  · have hPT := almt_kinematic_phase_transition v
    exact ⟨hPT.1, fun ht hm => (hPT.2 ht hm).2⟩

end FoucartRauhutComparison

/-! ## Section 5: Concrete `CRPW`-Bridged and `decide`/`norm_num` Witnesses -/

section ConcreteWitnesses

/-- Real lift of `CRPW`'s successful sensing matrix `crpwSuccessPhi`: rows `[2, 1, 1]` and
`[0, 1, -1]`. -/
noncomputable def almtSuccessPhi : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![2 * x 0 + x 1 + x 2, x 1 - x 2]
  map_add' x y := by
    ext i
    fin_cases i <;> (dsimp; ring)
  map_smul' c x := by
    ext i
    fin_cases i <;> (dsimp; ring)

/-- Real lift of `CRPW`'s failed sensing matrix `crpwFailurePhi`: rows `[1, 2, 0]` and `[0, 0, 1]`. -/
noncomputable def almtFailurePhi : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![x 0 + 2 * x 1, x 2]
  map_add' x y := by
    ext i
    fin_cases i <;> (dsimp; try ring)
  map_smul' c x := by
    ext i
    fin_cases i <;> (dsimp; try ring)

/-- **Uniform vs. Non-Uniform Witness on `ℝ³` (`crpwSuccessPhi` vs. `crpwFailurePhi`):**
1. `almtSuccessPhi` satisfies uniform `HasNullSpaceProp almtSuccessPhi 1 (1 / 2)` (`ρ = 1/2 < 1`),
   so every 1-sparse signal is uniquely recovered;
2. `almtFailurePhi` **fails** uniform `HasNullSpaceProp` (`v = (2, -1, 0) ∈ ker`, `|v 0| = 2 > 1`)
   and fails on `e₀ = (1, 0, 0)`, yet **succeeds** non-uniformly on `e₁ = (0, 1, 0)`! -/
theorem almt_crpw_uniform_vs_nonuniform_witness :
    HasNullSpaceProp almtSuccessPhi 1 (1 / 2) ∧
    (∀ ρ : ℝ, ρ < 1 → ¬ HasNullSpaceProp almtFailurePhi 1 ρ) ∧
    IsUniqueL1Minimizer almtFailurePhi ![0, 1, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, fun v hv S hS => ?_⟩
    have h0 : 2 * v 0 + v 1 + v 2 = 0 := by
      simpa [almtSuccessPhi] using congrFun hv 0
    have h1 : v 1 - v 2 = 0 := by
      simpa [almtSuccessPhi] using congrFun hv 1
    have hv12 : v 1 = v 2 := sub_eq_zero.1 h1
    have hv0 : v 0 = -v 1 := by linarith
    have hAbs0 : |v 0| = |v 1| := by rw [hv0, abs_neg]
    have hAbs2 : |v 2| = |v 1| := by rw [hv12]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hS with hCard0 | hCard1
    · rw [Finset.card_eq_zero.1 hCard0, Finset.sum_empty]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · obtain ⟨i0, rfl⟩ := Finset.card_eq_one.1 hCard1
      have hTot : ∑ j : Fin 3, |v j| = 3 * |v 1| := by
        rw [Fin.sum_univ_three, hAbs0, hAbs2]
        ring
      have hSplit : (∑ j ∈ ({i0} : Finset (Fin 3)), |v j|) +
          ∑ j ∈ ({i0} : Finset (Fin 3))ᶜ, |v j| = ∑ j : Fin 3, |v j| :=
        Finset.sum_add_sum_compl {i0} (fun j => |v j|)
      have hSingle : |v i0| = |v 1| := by
        fin_cases i0
        · exact hAbs0
        · rfl
        · exact hAbs2
      rw [Finset.sum_singleton] at hSplit ⊢
      linarith
  · intro ρ hρ1 hNSP
    let v : Fin 3 → ℝ := ![2, -1, 0]
    have hvKer : almtFailurePhi v = 0 := by
      ext i
      fin_cases i <;> norm_num [almtFailurePhi, v]
    have hBound := hNSP.2.2 v hvKer {0} (by decide)
    have hC : ({(0 : Fin 3)} : Finset (Fin 3))ᶜ = {1, 2} := by decide
    rw [Finset.sum_singleton, hC, Finset.sum_pair (by decide)] at hBound
    norm_num [v] at hBound
    linarith
  · intro x hPhi hL1
    have h0 : x 0 + 2 * x 1 = 2 := by
      have := congrFun hPhi 0
      simpa [almtFailurePhi] using this
    have h1 : x 2 = 0 := by
      have := congrFun hPhi 1
      simpa [almtFailurePhi] using this
    have hL1' : |x 0| + |x 1| + |x 2| ≤ 1 := by
      have hx : vecL1 x = |x 0| + |x 1| + |x 2| := by
        unfold vecL1
        rw [Fin.sum_univ_three]
      have he1 : vecL1 (![0, 1, 0] : Fin 3 → ℝ) = 1 := by
        unfold vecL1
        rw [Fin.sum_univ_three]
        norm_num
      linarith
    have hx0 : x 0 = 2 - 2 * x 1 := by linarith
    have hx1 : x 1 = 1 := by
      rw [h1, abs_zero, add_zero, hx0] at hL1'
      rcases le_or_gt (x 1) 0 with hle0 | hgt0
      · have hA1 : |x 1| = -x 1 := abs_of_nonpos hle0
        have hA0 : |2 - 2 * x 1| = 2 - 2 * x 1 := abs_of_nonneg (by linarith)
        rw [hA1, hA0] at hL1'
        linarith
      · rcases le_or_gt (x 1) 1 with hle1 | hgt1
        · have hA1 : |x 1| = x 1 := abs_of_nonneg hgt0.le
          have hA0 : |2 - 2 * x 1| = 2 - 2 * x 1 := abs_of_nonneg (by linarith)
          rw [hA1, hA0] at hL1'
          linarith
        · have hA1 : |x 1| = x 1 := abs_of_nonneg (by linarith)
          have hA0 : |2 - 2 * x 1| = -(2 - 2 * x 1) := abs_of_nonpos (by linarith)
          rw [hA1, hA0] at hL1'
          linarith
    ext i
    fin_cases i <;> simp [hx0, hx1, h1]

/-- Exact Foucart–Rauhut threshold arithmetic: `δ = 1/4 < 1/3` gives `ρ = 1/2 < 1`, whereas the
critical boundary `δ = 1/3` reaches `δ / (1 - 2δ) = 1`. -/
theorem foucart_rauhut_threshold_witness :
    ((1 / 4 : ℝ) < 1 / 3 ∧ (1 / 4 : ℝ) / (1 - 2 * (1 / 4 : ℝ)) = 1 / 2) ∧
    ((1 / 3 : ℝ) / (1 - 2 * (1 / 3 : ℝ)) = 1) :=
  ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- Exact rational verification of `orthantIntrinsicVol 4`, Gauss–Bonnet annihilation, product
dimension `δ(ℝ₊⁴ × ℝ₊⁶) = 5`, and `ALMT` Chebyshev kinematic tail at `m = 4, t = 2`. -/
theorem almt_orthant_vol4_exact_norm :
    (orthantIntrinsicVol 4).vol 0 = 1 / 16 ∧
    (orthantIntrinsicVol 4).vol 2 = 3 / 8 ∧
    intrinsicStatDim (orthantIntrinsicVol 4) = 2 ∧
    HasGaussBonnetZero (orthantIntrinsicVol 4) ∧
    intrinsicStatDim (productIntrinsicVol (orthantIntrinsicVol 4) (orthantIntrinsicVol 6)) = 5 ∧
    intrinsicUpperTail (orthantIntrinsicVol 4) 4 ≤
      intrinsicVar (orthantIntrinsicVol 4) / (2 : ℝ) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [orthantIntrinsicVol]
  · simp only [orthantIntrinsicVol]
    have hCh : Nat.choose 4 ((2 : Fin 5) : ℕ) = 6 := by decide
    rw [hCh]
    norm_num
  · rw [orthantIntrinsicVol_statDim]; norm_num
  · exact orthantIntrinsicVol_gauss_bonnet (by omega)
  · rw [productIntrinsicVol_statDim, orthantIntrinsicVol_statDim, orthantIntrinsicVol_statDim]
    norm_num
  · have hPT := (almt_kinematic_phase_transition (orthantIntrinsicVol 4)).1 (m := 4) (t := 2)
      (by norm_num) (by rw [orthantIntrinsicVol_statDim]; norm_num)
    exact hPT

/-- Choice-free integer `decide` verification of the `×16` scaled binomial intrinsic volumes
`[1, 4, 6, 4, 1]` on `ℝ₊⁴`: unit mass, alternating-sum `0`, mean `2`, variance `1`, and strict
Chebyshev concentration tail `1/16 ≤ 1/4`. -/
theorem almt_orthant_vol4_decide :
    let w : Fin 5 → Int := ![1, 4, 6, 4, 1]
    (∑ k : Fin 5, w k = 16) ∧
    (∑ k : Fin 5, (-1 : Int) ^ k.1 * w k = 0) ∧
    (∑ k : Fin 5, (k.1 : Int) * w k = 2 * 16) ∧
    (∑ k : Fin 5, ((k.1 : Int) - 2) ^ 2 * w k = 16) ∧
    (w 4 ≤ 4) := by
  decide

end ConcreteWitnesses

end PNP.ALMTStatisticalDimensionPhaseTheorem
