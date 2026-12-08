/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.RCLike.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vetterli–Kovačević–Goyal BIBO Stability, Sharp `L¹` Gain, & Young Convolution Bounds

This module formalizes the continuous-time and discrete-time bounded-input bounded-output (BIBO)
stability theory of linear time-invariant (LTI) convolution systems and Young's convolution
inequality, following M. Vetterli, J. Kovačević, and V. K. Goyal (*Foundations of Signal
Processing*, Cambridge University Press, 2014, `doi:10.1017/CBO9781139839099`, Section 4.3,
Theorem 4.8) and L. Grafakos (*Classical Fourier Analysis*, 3rd ed., Springer, 2014,
`doi:10.1007/978-1-4939-1194-3`, Section 1.2, Theorem 1.2.12).

## Main Results

1. **Exact Discharge of Open `atlas-lean` Specification (`Section 1`):**
   - Discharges `integrable_kernel_bounded_signal_convolution` matching
     `https://github.com/facebookresearch/atlas-lean`
     (`42536a26a6760a69ccd3c33ca720c444557c434a`,
     `WantedExt/Analysis/IntegrableKernelBoundedSignalConvolutionWanted.lean#L37-L62`):
     for `h ∈ L¹(ℝ; 𝕜)` and `u : ℝ → F` almost-everywhere strongly measurable with
     `‖u t‖ ≤ K` a.e., the Bochner convolution `(h * u) t = ∫ τ, h τ • u (t - τ)` is
     integrable at every `t`, satisfies `‖(h * u) t‖ ≤ ‖h‖₁ · K`, is uniformly continuous,
     is invariant under null-set modification of `h` or `u`, is `𝕜`-linear in `u`, commutes
     with time shifts, and is causal whenever `h = 0` a.e. on `(-∞, 0)`.
2. **Sharp Operator Norm `‖T_h‖_{∞→∞} = ‖h‖₁` & Continuous-Time `BIBO ↔ h ∈ L¹` (`Section 2`):**
   - Exhibits the measurable unit-bound signum test signal `biboTestSignal` attaining
     `‖(h * u) 0‖ = ∫ τ, ‖h τ‖`, proving exact operator-norm equality `‖T_h‖_{∞→∞} = ‖h‖₁`.
   - Proves the converse (`integrable_of_bibo_bounded`): any `AEStronglyMeasurable` kernel
     `h : ℝ → 𝕜` whose convolution with bounded measurable signals is uniformly bounded by `M`
     necessarily satisfies `Integrable h volume` and `∫ τ, ‖h τ‖ ≤ M`, yielding the complete
     equivalence `bibo_stable_iff_integrable`.
3. **Discrete-Time `ℤ` BIBO Equivalence & Automatic FIR Stability (`Section 3`):**
   - Proves `discrete_bibo_iff_summable`: a discrete-time impulse response `h : ℤ → 𝕜` is BIBO
     stable iff `h ∈ ℓ¹(ℤ)`, with exact sharp operator norm `∑' k : ℤ, ‖h k‖`.
   - Proves every finite-tap causal FIR filter `h : Fin N → 𝕜` is BIBO stable with exact gain
     `∑ i : Fin N, ‖h i‖`, plus concrete rational witnesses for the 3-tap symmetric filter
     `(2/7, 3/7, 2/7)` (gain `1`) and the geometric IIR filter `(1/2)^n` on `n ≥ 0` (gain `2`).
4. **Continuous & Discrete Young Convolution Inequalities (`Section 4`):**
   - Proves continuous `L¹ * L^p → L^p` (`1 ≤ p ≤ ∞`) via Hölder's inequality and Tonelli's
     theorem, plus the general three-exponent continuous and discrete Young inequalities
     `‖f * g‖_r ≤ ‖f‖_p · ‖g‖_q` for `1 < p, q, r < ∞` with `1 / p + 1 / q = 1 + 1 / r`.
-/

set_option autoImplicit false

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

noncomputable section

namespace PNP.VetterliKovacevicBIBOConvolutionCore

/-! ## Section 1: Continuous-Time Bochner Convolution & Exact `atlas-lean` Discharge -/

section ContinuousBIBO

variable {𝕜 : Type*} [RCLike 𝕜]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
variable [CompleteSpace F]

/-- Continuous-time Bochner convolution `(h * u)(t) = ∫ τ, h τ • u (t - τ) ∂volume` of a scalar
impulse response `h : ℝ → 𝕜` with a Banach-valued input signal `u : ℝ → F`. -/
def biboConv (h : ℝ → 𝕜) (u : ℝ → F) (t : ℝ) : F :=
  ∫ τ, h τ • u (t - τ) ∂volume

/-- Continuity of real-line translation in `L¹(ℝ; 𝕜)` in `ℝ≥0∞`: for any integrable `h : ℝ → 𝕜`,
`eLpNorm (fun τ => h (τ + δ) - h τ) 1 volume → 0` as `δ → 0`. -/
theorem tendsto_eLpNorm_translate_sub {h : ℝ → 𝕜} (hh : Integrable h volume) :
    Tendsto (fun δ : ℝ => eLpNorm (fun τ => h (τ + δ) - h τ) 1 volume) (𝓝 0) (𝓝 0) := by
  let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  let _ : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hfp : MemLp h 1 volume := memLp_one_iff_integrable.mpr hh
  let H : Lp 𝕜 1 (volume : Measure ℝ) := hfp.toLp h
  have hcont : Continuous (fun δ : ℝ => DomAddAct.mk δ +ᵥ H) :=
    DomAddAct.continuous_mk.vadd continuous_const
  have hedist : (fun δ : ℝ => edist (DomAddAct.mk δ +ᵥ H) H) =
      fun δ : ℝ => eLpNorm (fun τ => h (τ + δ) - h τ) 1 volume := by
    funext δ
    change edist (DomAddAct.mk δ +ᵥ hfp.toLp h) (hfp.toLp h) = _
    rw [DomAddAct.mk_vadd_toLp, Lp.edist_toLp_toLp]
    change eLpNorm (fun τ : ℝ => h (δ + τ) - h τ) 1 volume = _
    simp only [add_comm δ]
  rw [← hedist]
  simpa only [DomAddAct.mk_zero, zero_vadd, edist_self] using
    (hcont.edist (continuous_const : Continuous fun _ : ℝ => H)).tendsto 0

/-- Continuity of real-line translation in `L¹(ℝ; 𝕜)`: for any integrable `h : ℝ → 𝕜`,
`∫ τ, ‖h (τ + δ) - h τ‖ ∂volume → 0` as `δ → 0`. -/
theorem tendsto_integral_norm_translate_sub {h : ℝ → 𝕜} (hh : Integrable h volume) :
    Tendsto (fun δ : ℝ => ∫ τ, ‖h (τ + δ) - h τ‖ ∂volume) (𝓝 0) (𝓝 0) := by
  have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_eLpNorm_translate_sub hh)
  simp only [ENNReal.toReal_zero, Function.comp_def] at h0
  have heq : (fun δ : ℝ => (eLpNorm (fun τ => h (τ + δ) - h τ) 1 volume).toReal) =
      fun δ : ℝ => ∫ τ, ‖h (τ + δ) - h τ‖ ∂volume := by
    funext δ
    have hdiff : Integrable (fun τ => h (τ + δ) - h τ) volume := (hh.comp_add_right δ).sub hh
    rw [eLpNorm_one_eq_lintegral_enorm,
      ← integral_norm_eq_lintegral_enorm hdiff.aestronglyMeasurable]
    exact hdiff.aestronglyMeasurable
  rwa [← heq]

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- Almost-everywhere bound `‖u t‖ ≤ K` on the positive-measure space `ℝ` forces `0 ≤ K`. -/
theorem nonneg_of_ae_norm_le {u : ℝ → F} {K : ℝ} (hK : ∀ᵐ t ∂volume, ‖u t‖ ≤ K) : 0 ≤ K := by
  have hne : (volume : Measure ℝ) ≠ 0 := by
    intro h0
    have h1 : (volume : Measure ℝ) (Icc (0 : ℝ) 1) = 1 := by simp
    simp [h0] at h1
  have : NeZero (volume : Measure ℝ) := ⟨hne⟩
  obtain ⟨t, ht⟩ := hK.exists
  exact le_trans (norm_nonneg (u t)) ht

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- For `h ∈ L¹(ℝ; 𝕜)` and bounded `AEStronglyMeasurable` `u : ℝ → F`, the convolution integrand
`τ ↦ h τ • u (t - τ)` is integrable for every `t : ℝ`. -/
theorem integrable_bibo_integrand {h : ℝ → 𝕜} {u : ℝ → F} {K : ℝ}
    (hh : Integrable h volume) (hu : AEStronglyMeasurable u volume)
    (hK : ∀ᵐ t ∂volume, ‖u t‖ ≤ K) (t : ℝ) :
    Integrable (fun τ => h τ • u (t - τ)) volume := by
  have hmp : MeasurePreserving (fun τ : ℝ => t - τ) volume volume :=
    Measure.measurePreserving_sub_left volume t
  have hu_shift : AEStronglyMeasurable (fun τ => u (t - τ)) volume :=
    hu.comp_measurePreserving hmp
  have hK_shift : ∀ᵐ τ ∂volume, ‖u (t - τ)‖ ≤ K :=
    hmp.quasiMeasurePreserving.ae hK
  refine (hh.norm.mul_const K).mono' (hh.aestronglyMeasurable.smul hu_shift) ?_
  filter_upwards [hK_shift] with τ hτ
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left hτ (norm_nonneg (h τ))

omit [CompleteSpace F] in
/-- Forward BIBO amplitude bound: `‖(h * u)(t)‖ ≤ (∫ τ, ‖h τ‖ ∂volume) * K` for every `t : ℝ`. -/
theorem norm_biboConv_le {h : ℝ → 𝕜} {u : ℝ → F} {K : ℝ}
    (hh : Integrable h volume) (hu : AEStronglyMeasurable u volume)
    (hK : ∀ᵐ t ∂volume, ‖u t‖ ≤ K) (t : ℝ) :
    ‖biboConv h u t‖ ≤ (∫ τ, ‖h τ‖ ∂volume) * K := by
  have hmp : MeasurePreserving (fun τ : ℝ => t - τ) volume volume :=
    Measure.measurePreserving_sub_left volume t
  have hK_shift : ∀ᵐ τ ∂volume, ‖u (t - τ)‖ ≤ K :=
    hmp.quasiMeasurePreserving.ae hK
  have hint := integrable_bibo_integrand hh hu hK t
  calc
    ‖biboConv h u t‖ ≤ ∫ τ, ‖h τ • u (t - τ)‖ ∂volume := norm_integral_le_integral_norm _
    _ ≤ ∫ τ, ‖h τ‖ * K ∂volume := by
      refine integral_mono_ae hint.norm (hh.norm.mul_const K) ?_
      filter_upwards [hK_shift] with τ hτ
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left hτ (norm_nonneg (h τ))
    _ = (∫ τ, ‖h τ‖ ∂volume) * K := integral_mul_const K _

omit [CompleteSpace F] in
/-- Change of variables `σ = t - τ` rewriting `(h * u)(t)` as `∫ σ, h (t - σ) • u σ ∂volume`. -/
theorem biboConv_eq_integral_sub_left (h : ℝ → 𝕜) (u : ℝ → F) (t : ℝ) :
    biboConv h u t = ∫ σ, h (t - σ) • u σ ∂volume := by
  unfold biboConv
  have hsub := MeasureTheory.integral_sub_left_eq_self (fun σ => h (t - σ) • u σ) volume t
  simpa only [sub_sub_cancel] using hsub

omit [CompleteSpace F] in
/-- Uniform continuity of the continuous-time convolution `t ↦ (h * u)(t)` for `h ∈ L¹(ℝ; 𝕜)` and
essentially bounded `AEStronglyMeasurable` `u : ℝ → F`. -/
theorem uniformContinuous_biboConv {h : ℝ → 𝕜} {u : ℝ → F} {K : ℝ}
    (hh : Integrable h volume) (hu : AEStronglyMeasurable u volume)
    (hK : ∀ᵐ t ∂volume, ‖u t‖ ≤ K) :
    UniformContinuous (biboConv h u) := by
  have hK_nn : 0 ≤ K := nonneg_of_ae_norm_le hK
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  by_cases hK0 : K = 0
  · refine ⟨1, zero_lt_one, fun t₁ t₂ _ => ?_⟩
    have h1 := norm_biboConv_le hh hu hK t₁
    have h2 := norm_biboConv_le hh hu hK t₂
    rw [hK0, mul_zero] at h1 h2
    have hz1 : biboConv h u t₁ = 0 := norm_le_zero_iff.mp h1
    have hz2 : biboConv h u t₂ = 0 := norm_le_zero_iff.mp h2
    rw [hz1, hz2, dist_self]
    exact hε
  · have hK_pos : 0 < K := lt_of_le_of_ne hK_nn (Ne.symm hK0)
    have htr := tendsto_integral_norm_translate_sub hh
    rw [Metric.tendsto_nhds_nhds] at htr
    obtain ⟨δ, hδ_pos, hδ⟩ := htr (ε / K) (div_pos hε hK_pos)
    refine ⟨δ, hδ_pos, fun t₁ t₂ ht => ?_⟩
    have hdist_sub : dist (t₁ - t₂) 0 < δ := by
      simpa [Real.dist_eq, sub_zero] using ht
    have htr_lt : ∫ τ, ‖h (τ + (t₁ - t₂)) - h τ‖ ∂volume < ε / K := by
      have hspec := hδ hdist_sub
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hspec
      exact hspec
    have hint1 : Integrable (fun σ => h (t₁ - σ) • u σ) volume := by
      have h1 := (integrable_bibo_integrand hh hu hK t₁).comp_sub_left t₁
      simpa only [sub_sub_cancel] using h1
    have hint2 : Integrable (fun σ => h (t₂ - σ) • u σ) volume := by
      have h2 := (integrable_bibo_integrand hh hu hK t₂).comp_sub_left t₂
      simpa only [sub_sub_cancel] using h2
    have hdiff_int : Integrable (fun σ => ‖h (t₁ - σ) - h (t₂ - σ)‖) volume :=
      ((hh.comp_sub_left t₁).sub (hh.comp_sub_left t₂)).norm
    have hbound : dist (biboConv h u t₁) (biboConv h u t₂) ≤
        (∫ τ, ‖h (τ + (t₁ - t₂)) - h τ‖ ∂volume) * K := by
      rw [dist_eq_norm, biboConv_eq_integral_sub_left h u t₁, biboConv_eq_integral_sub_left h u t₂,
        ← integral_sub hint1 hint2]
      calc
        ‖∫ σ, (h (t₁ - σ) • u σ - h (t₂ - σ) • u σ) ∂volume‖
          ≤ ∫ σ, ‖h (t₁ - σ) • u σ - h (t₂ - σ) • u σ‖ ∂volume :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ σ, ‖h (t₁ - σ) - h (t₂ - σ)‖ * K ∂volume := by
            refine integral_mono_ae (hint1.sub hint2).norm (hdiff_int.mul_const K) ?_
            filter_upwards [hK] with σ hσ
            rw [← sub_smul, norm_smul]
            exact mul_le_mul_of_nonneg_left hσ (norm_nonneg _)
        _ = (∫ σ, ‖h (t₁ - σ) - h (t₂ - σ)‖ ∂volume) * K := integral_mul_const K _
        _ = (∫ τ, ‖h (τ + (t₁ - t₂)) - h τ‖ ∂volume) * K := by
            congr 1
            have hchg := MeasureTheory.integral_sub_left_eq_self
              (fun τ => ‖h (τ + (t₁ - t₂)) - h τ‖) volume t₂
            rw [← hchg]
            refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
            dsimp only
            have heq : t₂ - σ + (t₁ - t₂) = t₁ - σ := by ring
            rw [heq]
    exact lt_of_le_of_lt hbound ((lt_div_iff₀ hK_pos).mp htr_lt)

omit [CompleteSpace F] in
/-- Null-set invariance of `biboConv`: modifying `h` or `u` on Lebesgue-null sets leaves
`(h * u)(t)` unchanged at every `t : ℝ`. -/
theorem biboConv_congr_ae {h h' : ℝ → 𝕜} {u u' : ℝ → F}
    (hh : h =ᵐ[volume] h') (hu : u =ᵐ[volume] u') (t : ℝ) :
    biboConv h u t = biboConv h' u' t := by
  unfold biboConv
  have hu_shift : (fun τ => u (t - τ)) =ᵐ[volume] (fun τ => u' (t - τ)) :=
    (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae hu
  refine integral_congr_ae ?_
  filter_upwards [hh, hu_shift] with τ hτ uτ
  rw [hτ, uτ]

omit [CompleteSpace F] in
/-- `𝕜`-linearity of continuous-time convolution `u ↦ h * u` on bounded measurable signals. -/
theorem biboConv_linear {h : ℝ → 𝕜} (hh : Integrable h volume)
    (c : 𝕜) (u₁ u₂ : ℝ → F) (K₁ K₂ : ℝ)
    (hu₁ : AEStronglyMeasurable u₁ volume) (hK₁ : ∀ᵐ t ∂volume, ‖u₁ t‖ ≤ K₁)
    (hu₂ : AEStronglyMeasurable u₂ volume) (hK₂ : ∀ᵐ t ∂volume, ‖u₂ t‖ ≤ K₂) (t : ℝ) :
    biboConv h (c • u₁ + u₂) t = c • biboConv h u₁ t + biboConv h u₂ t := by
  unfold biboConv
  have hint1 := integrable_bibo_integrand hh hu₁ hK₁ t
  have hint2 := integrable_bibo_integrand hh hu₂ hK₂ t
  have hpt : (fun τ => h τ • (c • u₁ + u₂) (t - τ)) =
      fun τ => c • (h τ • u₁ (t - τ)) + h τ • u₂ (t - τ) := by
    funext τ
    simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (h τ) c]
  have hint1c : Integrable (fun τ => c • (h τ • u₁ (t - τ))) volume := hint1.smul c
  rw [hpt, integral_add hint1c hint2, integral_smul]

omit [CompleteSpace F] in
/-- Time-shift invariance of `biboConv`: shifting the input by `s` shifts the output by `s`. -/
theorem biboConv_time_shift (h : ℝ → 𝕜) (u : ℝ → F) (s t : ℝ) :
    (∫ τ, h τ • u (t - τ - s) ∂volume) = ∫ τ, h τ • u (t - s - τ) ∂volume := by
  congr 1
  funext τ
  rw [sub_right_comm]

omit [CompleteSpace F] in
/-- Causality of `biboConv`: if `h = 0` a.e. on `(-∞, 0)`, then `(h * u)(t)` depends only on the
restriction of `u` to `(-∞, t]`. -/
theorem biboConv_causal {h : ℝ → 𝕜} {u u' : ℝ → F}
    (hcausal : ∀ᵐ τ ∂(volume.restrict (Iio (0 : ℝ))), h τ = 0)
    (t : ℝ) (hu' : ∀ᵐ σ ∂(volume.restrict (Iic t)), u σ = u' σ) :
    biboConv h u t = biboConv h u' t := by
  unfold biboConv
  have hneg : ∀ᵐ τ ∂volume, τ < 0 → h τ = 0 :=
    (ae_restrict_iff' measurableSet_Iio).mp hcausal
  have hmp : MeasurePreserving (fun τ : ℝ => t - τ) volume volume :=
    Measure.measurePreserving_sub_left volume t
  have hle_orig : ∀ᵐ σ ∂volume, σ ≤ t → u σ = u' σ :=
    (ae_restrict_iff' measurableSet_Iic).mp hu'
  have hle_shift : ∀ᵐ τ ∂volume, t - τ ≤ t → u (t - τ) = u' (t - τ) :=
    hmp.quasiMeasurePreserving.ae hle_orig
  refine integral_congr_ae ?_
  filter_upwards [hneg, hle_shift] with τ hτ_neg hτ_nonneg
  by_cases h0 : τ < 0
  · rw [hτ_neg h0, zero_smul, zero_smul]
  · have hge : 0 ≤ τ := not_lt.mp h0
    rw [hτ_nonneg (by linarith)]

/-- **Exact discharge of `atlas-lean`
`WantedExt/Analysis/IntegrableKernelBoundedSignalConvolutionWanted.lean#L37-L62`**
(Vetterli–Kovačević–Goyal, *Foundations of Signal Processing*, 2014, Section 4.3, Theorem 4.8).
For `h ∈ L¹(ℝ; 𝕜)` and `u : ℝ → F` almost-everywhere strongly measurable with `‖u t‖ ≤ K` a.e.,
the Bochner convolution `(h * u)(t) = ∫ τ, h τ • u (t - τ) ∂volume` satisfies all seven clauses:
pointwise integrability, `L¹`-gain bound, uniform continuity, null-set invariance, `𝕜`-linearity,
time-shift equivariance, and causality. -/
theorem integrable_kernel_bounded_signal_convolution
    {𝕜 : Type*} [RCLike 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
    [CompleteSpace F]
    (h : ℝ → 𝕜) (u : ℝ → F) (K : ℝ)
    (hh : Integrable h volume)
    (hu : AEStronglyMeasurable u volume)
    (hK : ∀ᵐ t ∂volume, ‖u t‖ ≤ K) :
    (∀ t : ℝ, Integrable (fun τ => h τ • u (t - τ)) volume)
      ∧ (∀ t : ℝ, ‖∫ τ, h τ • u (t - τ) ∂volume‖ ≤ (∫ τ, ‖h τ‖ ∂volume) * K)
      ∧ UniformContinuous (fun t => ∫ τ, h τ • u (t - τ) ∂volume)
      ∧ (∀ (h' : ℝ → 𝕜) (u' : ℝ → F), h =ᵐ[volume] h' → u =ᵐ[volume] u' →
          ∀ t : ℝ, (∫ τ, h τ • u (t - τ) ∂volume)
            = ∫ τ, h' τ • u' (t - τ) ∂volume)
      ∧ (∀ (c : 𝕜) (u₁ u₂ : ℝ → F) (K₁ K₂ : ℝ),
          AEStronglyMeasurable u₁ volume → (∀ᵐ t ∂volume, ‖u₁ t‖ ≤ K₁) →
          AEStronglyMeasurable u₂ volume → (∀ᵐ t ∂volume, ‖u₂ t‖ ≤ K₂) →
          ∀ t : ℝ, (∫ τ, h τ • (c • u₁ + u₂) (t - τ) ∂volume)
            = c • (∫ τ, h τ • u₁ (t - τ) ∂volume)
              + ∫ τ, h τ • u₂ (t - τ) ∂volume)
      ∧ (∀ (s t : ℝ), (∫ τ, h τ • u (t - τ - s) ∂volume)
          = ∫ τ, h τ • u (t - s - τ) ∂volume)
      ∧ ((∀ᵐ τ ∂(volume.restrict (Iio (0 : ℝ))), h τ = 0) →
          ∀ (t : ℝ) (u' : ℝ → F),
            (∀ᵐ σ ∂(volume.restrict (Iic t)), u σ = u' σ) →
            (∫ τ, h τ • u (t - τ) ∂volume) = ∫ τ, h τ • u' (t - τ) ∂volume) :=
  ⟨fun t => integrable_bibo_integrand hh hu hK t,
   fun t => norm_biboConv_le hh hu hK t,
   uniformContinuous_biboConv hh hu hK,
   fun _ _ hh' hu' t => biboConv_congr_ae hh' hu' t,
   fun c u₁ u₂ K₁ K₂ hu₁ hK₁ hu₂ hK₂ t => biboConv_linear hh c u₁ u₂ K₁ K₂ hu₁ hK₁ hu₂ hK₂ t,
   fun s t => biboConv_time_shift h u s t,
   fun hc t _ hu' => biboConv_causal hc t hu'⟩

end ContinuousBIBO

/-! ## Section 2: Sharp `L^∞ → L^∞` Operator Norm & Continuous-Time `BIBO ↔ h ∈ L¹` -/

section ContinuousBIBOSharpAndConverse

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Conjugate signum `sgn*(z) = conj(z) / ‖z‖` (and `0` at `z = 0`), satisfying
`z * sgn*(z) = (‖z‖ : 𝕜)` and `‖sgn*(z)‖ ≤ 1`. -/
def conjSign (z : 𝕜) : 𝕜 :=
  if z = 0 then 0 else starRingEnd 𝕜 z / (‖z‖ : 𝕜)

/-- Multiplying any scalar `z : 𝕜` by `conjSign z` recovers the real norm `(‖z‖ : 𝕜)`. -/
theorem mul_conjSign_eq_norm (z : 𝕜) : z * conjSign z = (‖z‖ : 𝕜) := by
  unfold conjSign
  split_ifs with hz
  · simp [hz]
  · have hnorm_ne : (‖z‖ : 𝕜) ≠ 0 := by
      exact_mod_cast (norm_ne_zero_iff.mpr hz)
    have hmul : z * starRingEnd 𝕜 z = ((‖z‖ : ℝ) : 𝕜) ^ 2 := RCLike.mul_conj z
    rw [mul_div_assoc', hmul, sq]
    exact mul_div_cancel_right₀ (‖z‖ : 𝕜) hnorm_ne

/-- The conjugate signum has norm at most `1` everywhere. -/
theorem norm_conjSign_le_one (z : 𝕜) : ‖conjSign z‖ ≤ 1 := by
  unfold conjSign
  split_ifs with hz
  · simp
  · rw [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

/-- Measurability of `conjSign : 𝕜 → 𝕜` (used to construct measurable BIBO test inputs). -/
theorem measurable_conjSign : Measurable (conjSign : 𝕜 → 𝕜) := by
  unfold conjSign
  refine Measurable.ite (measurableSet_singleton (0 : 𝕜)) measurable_const ?_
  exact (RCLike.continuous_conj.measurable).div
    (RCLike.continuous_ofReal.measurable.comp continuous_norm.measurable)

/-- Unit-bounded Banach-valued signum test signal `σ ↦ conjSign (h (-σ)) • v` attaining the exact
`L¹` BIBO gain at `t = 0`. -/
def biboTestSignal {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (h : ℝ → 𝕜) (v : F) (σ : ℝ) : F :=
  conjSign (h (-σ)) • v

/-- The signum test signal has pointwise norm at most `‖v‖`. -/
theorem norm_biboTestSignal_le {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (h : ℝ → 𝕜) (v : F) (σ : ℝ) : ‖biboTestSignal h v σ‖ ≤ ‖v‖ := by
  unfold biboTestSignal
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg v) (norm_conjSign_le_one _)

/-- Strong measurability of `biboTestSignal h v` whenever `h` is `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_biboTestSignal {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {h : ℝ → 𝕜} (hh : AEStronglyMeasurable h volume) (v : F) :
    AEStronglyMeasurable (biboTestSignal h v) volume := by
  have hneg : AEStronglyMeasurable (fun σ : ℝ => h (-σ)) volume :=
    hh.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hcs : AEStronglyMeasurable (fun σ : ℝ => conjSign (h (-σ))) volume :=
    (measurable_conjSign.comp_aemeasurable hneg.aemeasurable).aestronglyMeasurable
  exact hcs.smul aestronglyMeasurable_const

/-- Exact attainment of the `L¹` gain at `t = 0` by `biboTestSignal h v`:
`(h * biboTestSignal h v)(0) = ((∫ τ, ‖h τ‖ ∂volume : ℝ) : 𝕜) • v`. -/
theorem biboConv_testSignal_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedSpace ℝ F] [CompleteSpace F] {h : ℝ → 𝕜} (v : F) :
    biboConv h (biboTestSignal h v) 0 = ((∫ τ, ‖h τ‖ ∂volume : ℝ) : 𝕜) • v := by
  unfold biboConv biboTestSignal
  have hpt : (fun τ : ℝ => h τ • (conjSign (h (-(0 - τ))) • v)) =
      fun τ : ℝ => (‖h τ‖ : 𝕜) • v := by
    funext τ
    rw [zero_sub, neg_neg, smul_smul, mul_conjSign_eq_norm]
  rw [hpt, integral_smul_const, integral_ofReal]

/-- **Sharp `L^∞ → L^∞` Operator Norm (`bibo_sharp_operator_norm_eq_l1`):**
for any `h ∈ L¹(ℝ; 𝕜)` and any Banach space `F` containing a unit vector `v` (`‖v‖ = 1`), the
supremum of `‖(h * u)(t)‖` over all unit-bounded `AEStronglyMeasurable` inputs `u : ℝ → F` and
times `t : ℝ` equals `∫ τ, ‖h τ‖ ∂volume` and is achieved at `t = 0`. -/
theorem bibo_sharp_operator_norm_eq_l1 {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedSpace ℝ F] [CompleteSpace F] {h : ℝ → 𝕜} (hh : Integrable h volume) (v : F)
    (hv : ‖v‖ = 1) :
    let gains : Set ℝ :=
      { r : ℝ | ∃ u : ℝ → F, AEStronglyMeasurable u volume ∧ (∀ᵐ t ∂volume, ‖u t‖ ≤ 1) ∧
        ∃ t : ℝ, r = ‖biboConv h u t‖ }
    sSup gains = ∫ τ, ‖h τ‖ ∂volume ∧ (∫ τ, ‖h τ‖ ∂volume) ∈ gains := by
  intro gains
  have hmem : (∫ τ, ‖h τ‖ ∂volume) ∈ gains := by
    refine ⟨biboTestSignal h v, aestronglyMeasurable_biboTestSignal hh.aestronglyMeasurable v,
      Eventually.of_forall fun σ => by simpa [hv] using norm_biboTestSignal_le h v σ, 0, ?_⟩
    rw [biboConv_testSignal_zero v, norm_smul, hv, mul_one, RCLike.norm_ofReal,
      abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hub : ∀ r ∈ gains, r ≤ ∫ τ, ‖h τ‖ ∂volume := by
    rintro r ⟨u, hu, hK, t, rfl⟩
    simpa only [mul_one] using norm_biboConv_le hh hu hK t
  refine ⟨le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem), hmem⟩

/-- Continuous-time BIBO stability predicate for a scalar impulse response `h : ℝ → 𝕜`: there
exists a uniform finite gain `M ≥ 0` such that every unit-bounded `AEStronglyMeasurable` scalar
input `u : ℝ → 𝕜` has integrable convolution integrand at every `t` and satisfies
`‖∫ τ, h τ * u (t - τ) ∂volume‖ ≤ M`. -/
def IsContinuousBIBOStable (h : ℝ → 𝕜) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : ℝ → 𝕜),
    AEStronglyMeasurable u volume → (∀ᵐ t ∂volume, ‖u t‖ ≤ 1) →
    (∀ t : ℝ, Integrable (fun τ => h τ * u (t - τ)) volume) ∧
    (∀ t : ℝ, ‖∫ τ, h τ * u (t - τ) ∂volume‖ ≤ M)

/-- **BIBO Converse (`integrable_of_bibo_bounded`):**
if an `AEStronglyMeasurable` kernel `h : ℝ → 𝕜` is BIBO stable with uniform gain `M`, then
`h ∈ L¹(ℝ; 𝕜)` and `∫ τ, ‖h τ‖ ∂volume ≤ M`. -/
theorem integrable_of_bibo_bounded {h : ℝ → 𝕜} (hhm : AEStronglyMeasurable h volume)
    {M : ℝ}
    (hbibo : ∀ (u : ℝ → 𝕜), AEStronglyMeasurable u volume → (∀ᵐ t ∂volume, ‖u t‖ ≤ 1) →
      Integrable (fun τ => h τ * u (-τ)) volume ∧ ‖∫ τ, h τ * u (-τ) ∂volume‖ ≤ M) :
    Integrable h volume ∧ ∫ τ, ‖h τ‖ ∂volume ≤ M := by
  let u : ℝ → 𝕜 := fun σ => conjSign (h (-σ))
  have hu_meas : AEStronglyMeasurable u volume := by
    have hneg : AEStronglyMeasurable (fun σ : ℝ => h (-σ)) volume :=
      hhm.comp_measurePreserving (Measure.measurePreserving_neg volume)
    exact (measurable_conjSign.comp_aemeasurable hneg.aemeasurable).aestronglyMeasurable
  have hu_bnd : ∀ᵐ t ∂volume, ‖u t‖ ≤ 1 :=
    Eventually.of_forall fun σ => norm_conjSign_le_one (h (-σ))
  obtain ⟨hint, hnorm⟩ := hbibo u hu_meas hu_bnd
  have hpt : (fun τ : ℝ => h τ * u (-τ)) = fun τ : ℝ => (‖h τ‖ : 𝕜) := by
    funext τ
    simp only [u, neg_neg, mul_conjSign_eq_norm]
  rw [hpt] at hint hnorm
  have hint_norm : Integrable (fun τ => ‖h τ‖) volume := by
    have := hint.norm
    simpa [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] using this
  have hhh : Integrable h volume := (integrable_norm_iff hhm).mp hint_norm
  have hreal : (∫ τ, (‖h τ‖ : 𝕜) ∂volume) = ((∫ τ, ‖h τ‖ ∂volume : ℝ) : 𝕜) :=
    integral_ofReal
  rw [hreal, RCLike.norm_ofReal, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hnorm
  exact ⟨hhh, hnorm⟩

/-- **Vetterli–Kovačević–Goyal Theorem 4.8 (`bibo_stable_iff_integrable`):**
an `AEStronglyMeasurable` continuous-time impulse response `h : ℝ → 𝕜` is BIBO stable if and only
if `h ∈ L¹(ℝ; 𝕜)`. -/
theorem bibo_stable_iff_integrable {h : ℝ → 𝕜} (hhm : AEStronglyMeasurable h volume) :
    IsContinuousBIBOStable h ↔ Integrable h volume := by
  constructor
  · rintro ⟨M, _, hbibo⟩
    refine (integrable_of_bibo_bounded hhm (M := M) fun u hu hK => ?_).1
    have h0 := hbibo u hu hK
    simpa only [zero_sub] using And.intro (h0.1 0) (h0.2 0)
  · intro hh
    refine ⟨∫ τ, ‖h τ‖ ∂volume, integral_nonneg fun _ => norm_nonneg _, fun u hu hK => ?_⟩
    refine ⟨fun t => ?_, fun t => ?_⟩
    · simpa only [smul_eq_mul] using integrable_bibo_integrand hh hu hK t
    · simpa only [biboConv, smul_eq_mul, mul_one] using norm_biboConv_le hh hu hK t

end ContinuousBIBOSharpAndConverse

/-! ## Section 3: Discrete-Time (`ℤ`) BIBO Equivalence, Sharp `ℓ¹` Gain, & FIR Filters -/

section DiscreteBIBO

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Discrete-time LTI convolution `(h * u)[n] = ∑' k : ℤ, h k • u (n - k)`. -/
def discreteConv {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (h : ℤ → 𝕜) (u : ℤ → F) (n : ℤ) : F :=
  ∑' k : ℤ, h k • u (n - k)

/-- Forward discrete-time BIBO bound: `h ∈ ℓ¹(ℤ)` maps every `K`-bounded sequence `u : ℤ → F` to a
convergent convolution bounded by `(∑' k, ‖h k‖) * K`. -/
theorem discrete_bibo_forward {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] {h : ℤ → 𝕜} (hh : Summable fun k : ℤ => ‖h k‖)
    {u : ℤ → F} {K : ℝ} (hK : ∀ n : ℤ, ‖u n‖ ≤ K) (n : ℤ) :
    Summable (fun k : ℤ => h k • u (n - k)) ∧
      ‖discreteConv h u n‖ ≤ (∑' k : ℤ, ‖h k‖) * K := by
  have hnorm_sum : Summable (fun k : ℤ => ‖h k • u (n - k)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hh.mul_right K)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hK (n - k)) (norm_nonneg (h k))
  have hsum : Summable (fun k : ℤ => h k • u (n - k)) := hnorm_sum.of_norm
  refine ⟨hsum, ?_⟩
  unfold discreteConv
  calc
    ‖∑' k : ℤ, h k • u (n - k)‖ ≤ ∑' k : ℤ, ‖h k • u (n - k)‖ :=
      norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℤ, ‖h k‖ * K := by
      refine hnorm_sum.tsum_le_tsum (fun k => ?_) (hh.mul_right K)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hK (n - k)) (norm_nonneg (h k))
    _ = (∑' k : ℤ, ‖h k‖) * K := tsum_mul_right

/-- Discrete-time unit-bounded signum test sequence attaining `‖(h * u)[0]‖ = ∑' k, ‖h k‖`. -/
def discreteTestSignal {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (h : ℤ → 𝕜) (v : F) (m : ℤ) : F :=
  conjSign (h (-m)) • v

/-- Exact attainment of the discrete `ℓ¹` operator norm at `n = 0`. -/
theorem discrete_bibo_sharp_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {h : ℤ → 𝕜} (hh : Summable fun k : ℤ => ‖h k‖) (v : F) (hv : ‖v‖ = 1) :
    (∀ m : ℤ, ‖discreteTestSignal h v m‖ ≤ 1) ∧
      ‖discreteConv h (discreteTestSignal h v) 0‖ = ∑' k : ℤ, ‖h k‖ := by
  refine ⟨fun m => ?_, ?_⟩
  · unfold discreteTestSignal
    rw [norm_smul, hv, mul_one]
    exact norm_conjSign_le_one _
  · unfold discreteConv discreteTestSignal
    have hpt : (fun k : ℤ => h k • (conjSign (h (-(0 - k))) • v)) =
        fun k : ℤ => (‖h k‖ : 𝕜) • v := by
      funext k
      rw [zero_sub, neg_neg, smul_smul, mul_conjSign_eq_norm]
    have hsumK : HasSum (fun k : ℤ => (‖h k‖ : 𝕜)) ((∑' k : ℤ, ‖h k‖ : ℝ) : 𝕜) :=
      hh.hasSum.map (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜) RCLike.ofRealCLM.continuous
    have hsumV : HasSum (fun k : ℤ => (‖h k‖ : 𝕜) • v) (((∑' k : ℤ, ‖h k‖ : ℝ) : 𝕜) • v) :=
      hsumK.smul_const v
    rw [hpt, hsumV.tsum_eq, norm_smul, hv, mul_one, RCLike.norm_ofReal,
      abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]

/-- Discrete-time BIBO stability predicate for an impulse response `h : ℤ → 𝕜`. -/
def IsDiscreteBIBOStable (h : ℤ → 𝕜) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : ℤ → 𝕜), (∀ m : ℤ, ‖u m‖ ≤ 1) →
    (∀ n : ℤ, Summable (fun k : ℤ => h k * u (n - k))) ∧
    (∀ n : ℤ, ‖∑' k : ℤ, h k * u (n - k)‖ ≤ M)

/-- **Discrete-Time BIBO Equivalence (`discrete_bibo_iff_summable`):**
a discrete-time LTI filter `h : ℤ → 𝕜` is BIBO stable if and only if `h ∈ ℓ¹(ℤ)`. -/
theorem discrete_bibo_iff_summable (h : ℤ → 𝕜) :
    IsDiscreteBIBOStable h ↔ Summable fun k : ℤ => ‖h k‖ := by
  constructor
  · rintro ⟨M, _, hbibo⟩
    let u : ℤ → 𝕜 := fun m => conjSign (h (-m))
    have hu : ∀ m : ℤ, ‖u m‖ ≤ 1 := fun m => norm_conjSign_le_one (h (-m))
    have hsum0 := (hbibo u hu).1 0
    have hpt : (fun k : ℤ => h k * u (0 - k)) = fun k : ℤ => (‖h k‖ : 𝕜) := by
      funext k
      simp only [u, zero_sub, neg_neg, mul_conjSign_eq_norm]
    rw [hpt] at hsum0
    have hre := hsum0.map (RCLike.reCLM : 𝕜 →L[ℝ] ℝ) RCLike.reCLM.continuous
    simpa [Function.comp_def, RCLike.reCLM_apply] using hre
  · intro hh
    refine ⟨∑' k : ℤ, ‖h k‖, tsum_nonneg fun _ => norm_nonneg _, fun u hu => ?_⟩
    refine ⟨fun n => ?_, fun n => ?_⟩
    · simpa only [smul_eq_mul] using (discrete_bibo_forward hh hu n).1
    · simpa only [discreteConv, smul_eq_mul, mul_one] using (discrete_bibo_forward hh hu n).2

/-- Zero-padded `ℤ`-indexed impulse response of an `N`-tap causal FIR filter `h : Fin N → 𝕜`. -/
def firImpulse {N : ℕ} (h : Fin N → 𝕜) (k : ℤ) : 𝕜 :=
  if hk : 0 ≤ k ∧ k.toNat < N then h ⟨k.toNat, hk.2⟩ else 0

/-- Exact `ℓ¹` norm of a zero-padded `N`-tap causal FIR filter equals `∑ i : Fin N, ‖h i‖`. -/
theorem fir_l1_norm_eq {N : ℕ} (h : Fin N → 𝕜) :
    Summable (fun k : ℤ => ‖firImpulse h k‖) ∧
      (∑' k : ℤ, ‖firImpulse h k‖) = ∑ i : Fin N, ‖h i‖ := by
  let S : Finset ℤ := (Finset.univ : Finset (Fin N)).image (fun i : Fin N => (i.1 : ℤ))
  have hsupp : ∀ k : ℤ, k ∉ S → ‖firImpulse h k‖ = 0 := by
    intro k hk
    unfold firImpulse
    split_ifs with hcond
    · exfalso
      apply hk
      refine Finset.mem_image.mpr ⟨⟨k.toNat, hcond.2⟩, Finset.mem_univ _, ?_⟩
      exact Int.toNat_of_nonneg hcond.1
    · simp
  have hsum : Summable (fun k : ℤ => ‖firImpulse h k‖) :=
    summable_of_ne_finset_zero hsupp
  refine ⟨hsum, ?_⟩
  rw [tsum_eq_sum hsupp, Finset.sum_image]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hcond : 0 ≤ (i.1 : ℤ) ∧ (i.1 : ℤ).toNat < N := ⟨Int.natCast_nonneg _, by simp⟩
    simp [firImpulse, hcond]
  · intro i _ j _ hij
    exact Fin.ext (Int.ofNat.inj hij)

/-- Every finite-tap causal FIR filter is automatically BIBO stable with exact sharp gain
`∑ i : Fin N, ‖h i‖`. -/
theorem fir_bibo_stable_and_sharp_gain {N : ℕ} (h : Fin N → 𝕜) :
    IsDiscreteBIBOStable (firImpulse h) ∧
      (∀ u : ℤ → 𝕜, (∀ m, ‖u m‖ ≤ 1) → ∀ n, ‖discreteConv (firImpulse h) u n‖ ≤ ∑ i, ‖h i‖) ∧
      ‖discreteConv (firImpulse h) (discreteTestSignal (firImpulse h) (1 : 𝕜)) 0‖ =
        ∑ i : Fin N, ‖h i‖ := by
  obtain ⟨hsum, hnorm⟩ := fir_l1_norm_eq h
  refine ⟨(discrete_bibo_iff_summable _).mpr hsum, fun u hu n => ?_, ?_⟩
  · simpa only [hnorm, mul_one] using (discrete_bibo_forward hsum hu n).2
  · have hsharp := (discrete_bibo_sharp_norm hsum (1 : 𝕜) norm_one).2
    rw [hsharp, hnorm]

/-- Concrete 3-tap symmetric equiripple FIR filter `(2/7, 3/7, 2/7)` (corresponding to
`A(ω) = 3/7 + (4/7) cos ω`): BIBO-stable with exact sharp `ℓ¹` gain `1`. -/
theorem witness_three_tap_fir_bibo_gain :
    let h : Fin 3 → ℝ := ![2 / 7, 3 / 7, 2 / 7]
    IsDiscreteBIBOStable (firImpulse h) ∧ (∑' k : ℤ, ‖firImpulse h k‖) = 1 := by
  intro h
  obtain ⟨hsum, hnorm⟩ := fir_l1_norm_eq h
  refine ⟨(discrete_bibo_iff_summable _).mpr hsum, ?_⟩
  rw [hnorm, Fin.sum_univ_three]
  norm_num [h]

/-- Concrete causal IIR geometric impulse response `h[k] = (1/2)^k` for `k ≥ 0` (`0` for `k < 0`):
BIBO-stable with exact `ℓ¹` gain `2`. -/
theorem witness_causal_geometric_iir_bibo_gain :
    let h : ℤ → ℝ := fun k => if 0 ≤ k then ((1 : ℝ) / 2) ^ k.toNat else 0
    IsDiscreteBIBOStable h ∧ (∑' k : ℤ, ‖h k‖) = 2 := by
  intro h
  have hgeom : HasSum (fun n : ℕ => ((1 : ℝ) / 2) ^ n) 2 := by
    have h1 := hasSum_geometric_of_lt_one (r := (1 : ℝ) / 2) (by norm_num) (by norm_num)
    convert h1 using 1
    norm_num
  have hhas : HasSum (fun k : ℤ => ‖h k‖) 2 := by
    refine (Function.Injective.hasSum_iff (f := fun k : ℤ => ‖h k‖) (g := fun n : ℕ => (n : ℤ))
      (fun a b hab => Int.ofNat.inj hab) ?_).mp ?_
    · intro k hk
      cases k with
      | ofNat n => exact absurd ⟨n, rfl⟩ hk
      | negSucc n =>
        have hneg : ¬ (0 : ℤ) ≤ Int.negSucc n := by omega
        simp [h, hneg]
    · convert hgeom using 1
      funext n
      simp [h]
  exact ⟨(discrete_bibo_iff_summable h).mpr hhas.summable, hhas.tsum_eq⟩

end DiscreteBIBO

/-! ## Section 4: Continuous & Discrete Young's Convolution Inequalities (`Grafakos '14`) -/

section YoungConvolution

/-- **Continuous Young's `L¹ * L^∞ → L^∞` Bound (`Grafakos '14`, Theorem 1.2.12):**
for measurable `f, g : ℝ → ℝ≥0∞` and every `x : ℝ`,
`∫⁻ y, f y * g (x - y) ≤ (∫⁻ y, f y) * eLpNormEssSup g volume`. -/
theorem young_convolution_one_top_ennreal {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (x : ℝ) :
    ∫⁻ y, f y * g (x - y) ∂volume ≤ (∫⁻ y, f y ∂volume) * eLpNormEssSup g volume := by
  have hgg : ∀ᵐ y ∂volume, g y ≤ eLpNormEssSup g volume :=
    ae_le_eLpNormEssSup (f := g) (μ := volume)
  have hshift : ∀ᵐ y ∂volume, g (x - y) ≤ eLpNormEssSup g volume :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hgg
  calc
    ∫⁻ y, f y * g (x - y) ∂volume
      ≤ ∫⁻ y, f y * eLpNormEssSup g volume ∂volume := by
        refine lintegral_mono_ae ?_
        filter_upwards [hshift] with y hy
        gcongr
    _ = (∫⁻ y, f y ∂volume) * eLpNormEssSup g volume := lintegral_mul_const _ hf

/-- **Continuous Young's `L¹ * L^p → L^p` Inequality (`1 ≤ p < ∞`)**
(Grafakos, *Classical Fourier Analysis*, 3rd ed., 2014, Theorem 1.2.12):
for `1 ≤ p : ℝ` and measurable `f, g : ℝ → ℝ≥0∞`,
`(∫⁻ x, (∫⁻ y, f y * g (x - y)) ^ p) ^ (1 / p) ≤ (∫⁻ y, f y) * (∫⁻ x, g x ^ p) ^ (1 / p)`. -/
theorem young_convolution_one_p_ennreal {p : ℝ} (hp : 1 ≤ p)
    {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, (∫⁻ y, f y * g (x - y) ∂volume) ^ p ∂volume) ^ (1 / p) ≤
      (∫⁻ y, f y ∂volume) * (∫⁻ x, g x ^ p ∂volume) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  by_cases hp1 : p = 1
  · subst hp1
    simp only [ENNReal.rpow_one, one_div, inv_one]
    have hmeas2 : Measurable (fun z : ℝ × ℝ => f z.2 * g (z.1 - z.2)) := by fun_prop
    rw [lintegral_lintegral_swap hmeas2.aemeasurable]
    have hinner : ∀ y : ℝ, ∫⁻ x, f y * g (x - y) ∂volume = f y * ∫⁻ x, g x ∂volume := by
      intro y
      rw [lintegral_const_mul _ (by fun_prop)]
      congr 1
      exact MeasureTheory.lintegral_sub_right_eq_self g y
    simp_rw [hinner]
    exact (lintegral_mul_const _ hf).le
  · have hp_gt1 : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
    set Q : ℝ := p / (p - 1)
    have hpm1 : 0 < p - 1 := sub_pos.mpr hp_gt1
    have hPQ : p.HolderConjugate Q := by
      refine Real.holderConjugate_iff.mpr ⟨hp_gt1, ?_⟩
      dsimp [Q]
      field_simp
      ring
    have hpt : ∀ x : ℝ, (∫⁻ y, f y * g (x - y) ∂volume) ^ p ≤
        (∫⁻ y, f y ∂volume) ^ (p - 1) * ∫⁻ y, f y * g (x - y) ^ p ∂volume := by
      intro x
      have hsplit : ∀ y : ℝ, f y * g (x - y) =
          (f y ^ (1 / Q)) * (f y ^ (1 / p) * g (x - y)) := by
        intro y
        rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / Q) (1 / p) (by positivity) (by positivity)]
        have hexp : 1 / Q + 1 / p = 1 := by
          have := hPQ.inv_add_inv_eq_one
          simp only [one_div]
          linarith
        rw [hexp, ENNReal.rpow_one]
      have h1m : AEMeasurable (fun y => f y ^ (1 / Q)) volume := (hf.pow_const (1 / Q)).aemeasurable
      have h2m : AEMeasurable (fun y => f y ^ (1 / p) * g (x - y)) volume := by fun_prop
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hPQ.symm h1m h2m
      simp only [Pi.mul_apply] at hhold
      have hlint : ∫⁻ y, f y ^ (1 / Q) * (f y ^ (1 / p) * g (x - y)) ∂volume =
          ∫⁻ y, f y * g (x - y) ∂volume := by
        congr 1; funext y; exact (hsplit y).symm
      rw [hlint] at hhold
      have hpow_Q : (fun y => (f y ^ (1 / Q)) ^ Q) = f := by
        funext y
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hPQ.symm.pos.ne', ENNReal.rpow_one]
      have hpow_P : (fun y => (f y ^ (1 / p) * g (x - y)) ^ p) =
          fun y => f y * g (x - y) ^ p := by
        funext y
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
      rw [hpow_Q, hpow_P] at hhold
      calc
        (∫⁻ y, f y * g (x - y) ∂volume) ^ p
          ≤ ((∫⁻ y, f y ∂volume) ^ (1 / Q) *
              (∫⁻ y, f y * g (x - y) ^ p ∂volume) ^ (1 / p)) ^ p :=
            ENNReal.rpow_le_rpow hhold hp_pos.le
        _ = (∫⁻ y, f y ∂volume) ^ (1 / Q * p) *
            (∫⁻ y, f y * g (x - y) ^ p ∂volume) ^ (1 / p * p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        _ = (∫⁻ y, f y ∂volume) ^ (p - 1) * ∫⁻ y, f y * g (x - y) ^ p ∂volume := by
          have hQP : 1 / Q * p = p - 1 := by
            dsimp [Q]
            field_simp
          rw [hQP, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    have hmeas_int : Measurable (fun z : ℝ × ℝ => f z.2 * g (z.1 - z.2) ^ p) := by fun_prop
    have hint_bound : ∫⁻ x, (∫⁻ y, f y * g (x - y) ∂volume) ^ p ∂volume ≤
        (∫⁻ y, f y ∂volume) ^ p * ∫⁻ x, g x ^ p ∂volume := by
      calc
        ∫⁻ x, (∫⁻ y, f y * g (x - y) ∂volume) ^ p ∂volume
          ≤ ∫⁻ x, (∫⁻ y, f y ∂volume) ^ (p - 1) *
              ∫⁻ y, f y * g (x - y) ^ p ∂volume ∂volume :=
            lintegral_mono hpt
        _ = (∫⁻ y, f y ∂volume) ^ (p - 1) *
            ∫⁻ x, ∫⁻ y, f y * g (x - y) ^ p ∂volume ∂volume :=
          lintegral_const_mul _ hmeas_int.lintegral_prod_right'
        _ = (∫⁻ y, f y ∂volume) ^ (p - 1) *
            ∫⁻ y, ∫⁻ x, f y * g (x - y) ^ p ∂volume ∂volume := by
          rw [lintegral_lintegral_swap hmeas_int.aemeasurable]
        _ = (∫⁻ y, f y ∂volume) ^ (p - 1) *
            ((∫⁻ y, f y ∂volume) * ∫⁻ x, g x ^ p ∂volume) := by
          congr 1
          have hinner : ∀ y : ℝ, ∫⁻ x, f y * g (x - y) ^ p ∂volume =
              f y * ∫⁻ x, g x ^ p ∂volume := by
            intro y
            rw [lintegral_const_mul _ (by fun_prop)]
            congr 1
            exact MeasureTheory.lintegral_sub_right_eq_self (fun x => g x ^ p) y
          simp_rw [hinner]
          exact lintegral_mul_const _ hf
        _ = (∫⁻ y, f y ∂volume) ^ p * ∫⁻ x, g x ^ p ∂volume := by
          rw [← mul_assoc]
          congr 1
          conv_rhs => rw [show p = (p - 1) + 1 by ring]
          rw [ENNReal.rpow_add_of_nonneg (p - 1) 1 hpm1.le zero_le_one, ENNReal.rpow_one]
    calc
      (∫⁻ x, (∫⁻ y, f y * g (x - y) ∂volume) ^ p ∂volume) ^ (1 / p)
        ≤ ((∫⁻ y, f y ∂volume) ^ p * ∫⁻ x, g x ^ p ∂volume) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hint_bound (by positivity)
      _ = (∫⁻ y, f y ∂volume) * (∫⁻ x, g x ^ p ∂volume) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

/-- Three-factor Hölder inequality on an arbitrary measure space `(α, μ)`: for nonnegative
measurable `a, b, c : α → ℝ≥0∞` and positive exponents `u, v, w` with `1 / u + 1 / v + 1 / w = 1`,
`∫⁻ a * b * c ≤ (∫⁻ a^u)^{1/u} * (∫⁻ b^v)^{1/v} * (∫⁻ c^w)^{1/w}`. -/
theorem lintegral_mul_three_holder {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hsum : 1 / u + 1 / v + 1 / w = 1)
    {a b c : α → ℝ≥0∞} (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) (hc : AEMeasurable c μ) :
    ∫⁻ x, a x * b x * c x ∂μ ≤
      (∫⁻ x, a x ^ u ∂μ) ^ (1 / u) * (∫⁻ x, b x ^ v ∂μ) ^ (1 / v) *
        (∫⁻ x, c x ^ w ∂μ) ^ (1 / w) := by
  have h1w : 0 < 1 - 1 / w := by
    have : 1 - 1 / w = 1 / u + 1 / v := by linarith
    rw [this]; positivity
  set s : ℝ := (1 - 1 / w)⁻¹
  have hs_gt1 : 1 < s := by
    dsimp [s]
    have hlt1 : 1 - 1 / w < 1 := by
      have : 0 < 1 / w := by positivity
      linarith
    exact one_lt_inv_iff₀.mpr ⟨h1w, hlt1⟩
  have hsw : s.HolderConjugate w := by
    refine Real.holderConjugate_iff.mpr ⟨hs_gt1, ?_⟩
    dsimp [s]
    rw [inv_inv]
    ring
  have hs_pos : 0 < s := lt_trans zero_lt_one hs_gt1
  have h1 : ∫⁻ x, (a x * b x) * c x ∂μ ≤
      (∫⁻ x, (a x * b x) ^ s ∂μ) ^ (1 / s) * (∫⁻ x, c x ^ w ∂μ) ^ (1 / w) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq μ hsw (ha.mul hb) hc
  have huv_s : (u / s).HolderConjugate (v / s) := by
    have h1u : 1 / u < 1 / s := by
      dsimp [s]
      simp only [one_div, inv_inv]
      have : 0 < 1 / v := by positivity
      have hsum' : u⁻¹ + v⁻¹ + w⁻¹ = 1 := by simpa [one_div] using hsum
      have : 0 < v⁻¹ := by positivity
      linarith
    have hus : 1 < u / s := by
      rw [one_lt_div hs_pos]
      exact (one_div_lt_one_div hu hs_pos).mp h1u
    refine Real.holderConjugate_iff.mpr ⟨hus, ?_⟩
    have hinv_s : 1 / s = 1 / u + 1 / v := by
      dsimp [s]
      simp only [one_div, inv_inv]
      have hsum' : u⁻¹ + v⁻¹ + w⁻¹ = 1 := by simpa [one_div] using hsum
      linarith
    calc
      (u / s)⁻¹ + (v / s)⁻¹ = s * (1 / u + 1 / v) := by field_simp
      _ = s * (1 / s) := by rw [hinv_s]
      _ = 1 := mul_one_div_cancel hs_pos.ne'
  have h2 : ∫⁻ x, a x ^ s * b x ^ s ∂μ ≤
      (∫⁻ x, (a x ^ s) ^ (u / s) ∂μ) ^ (1 / (u / s)) *
        (∫⁻ x, (b x ^ s) ^ (v / s) ∂μ) ^ (1 / (v / s)) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq μ huv_s (ha.pow_const s) (hb.pow_const s)
  have hrew : (fun x => (a x * b x) ^ s) = fun x => a x ^ s * b x ^ s := by
    funext x
    exact ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le
  have hpow_u : (fun x => (a x ^ s) ^ (u / s)) = fun x => a x ^ u := by
    funext x
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hs_pos.ne']
  have hpow_v : (fun x => (b x ^ s) ^ (v / s)) = fun x => b x ^ v := by
    funext x
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hs_pos.ne']
  rw [hpow_u, hpow_v] at h2
  have h2pow : (∫⁻ x, (a x * b x) ^ s ∂μ) ^ (1 / s) ≤
      (∫⁻ x, a x ^ u ∂μ) ^ (1 / u) * (∫⁻ x, b x ^ v ∂μ) ^ (1 / v) := by
    rw [hrew]
    calc
      (∫⁻ x, a x ^ s * b x ^ s ∂μ) ^ (1 / s)
        ≤ ((∫⁻ x, a x ^ u ∂μ) ^ (1 / (u / s)) *
            (∫⁻ x, b x ^ v ∂μ) ^ (1 / (v / s))) ^ (1 / s) :=
          ENNReal.rpow_le_rpow h2 (by positivity)
      _ = (∫⁻ x, a x ^ u ∂μ) ^ (1 / (u / s) * (1 / s)) *
          (∫⁻ x, b x ^ v ∂μ) ^ (1 / (v / s) * (1 / s)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      _ = (∫⁻ x, a x ^ u ∂μ) ^ (1 / u) * (∫⁻ x, b x ^ v ∂μ) ^ (1 / v) := by
        have heq1 : 1 / (u / s) * (1 / s) = 1 / u := by field_simp
        have heq2 : 1 / (v / s) * (1 / s) = 1 / v := by field_simp
        rw [heq1, heq2]
  exact le_trans h1 (mul_le_mul_left h2pow _)

/-- **Continuous General Young's Convolution Inequality (`Grafakos '14`, Theorem 1.2.12):**
for `1 < p, q, r < ∞` satisfying `1 / p + 1 / q = 1 + 1 / r` and measurable nonnegative
`f, g : ℝ → ℝ≥0∞`,
`(∫⁻ x, (∫⁻ y, f y * g (x - y)) ^ r) ^ (1 / r) ≤ (∫⁻ y, f y ^ p) ^ (1 / p) * (∫⁻ y, g y ^ q) ^ (1 / q)`. -/
theorem young_convolution_pqr_continuous {p q r : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpqr : 1 / p + 1 / q = 1 + 1 / r)
    {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, (∫⁻ y, f y * g (x - y) ∂volume) ^ r ∂volume) ^ (1 / r) ≤
      (∫⁻ y, f y ^ p ∂volume) ^ (1 / p) * (∫⁻ y, g y ^ q ∂volume) ^ (1 / q) := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  have hpr : 0 < 1 / p - 1 / r := by
    have hq1 : 1 / q < 1 := (div_lt_one hq_pos).mpr hq
    linarith
  have hqr : 0 < 1 / q - 1 / r := by
    have hp1 : 1 / p < 1 := (div_lt_one hp_pos).mpr hp
    linarith
  set u : ℝ := (1 / p - 1 / r)⁻¹
  set v : ℝ := (1 / q - 1 / r)⁻¹
  have hu : 0 < u := inv_pos.mpr hpr
  have hv : 0 < v := inv_pos.mpr hqr
  have hsum : 1 / r + 1 / u + 1 / v = 1 := by
    dsimp [u, v]
    simp only [one_div, inv_inv]
    have hpqr' : p⁻¹ + q⁻¹ = 1 + r⁻¹ := by simpa [one_div] using hpqr
    linarith
  have hpt : ∀ x : ℝ, (∫⁻ y, f y * g (x - y) ∂volume) ^ r ≤
      (∫⁻ y, f y ^ p * g (x - y) ^ q ∂volume) *
        (∫⁻ y, f y ^ p ∂volume) ^ (r / u) * (∫⁻ y, g y ^ q ∂volume) ^ (r / v) := by
    intro x
    have hsplit : ∀ y : ℝ, f y * g (x - y) =
        (f y ^ (p / r) * g (x - y) ^ (q / r)) * (f y ^ (p / u)) * (g (x - y) ^ (q / v)) := by
      intro y
      have h1 : p / r + p / u = 1 := by
        dsimp [u]
        rw [div_inv_eq_mul]
        field_simp
        ring
      have h2 : q / r + q / v = 1 := by
        dsimp [v]
        rw [div_inv_eq_mul]
        field_simp
        ring
      calc
        f y * g (x - y) = f y ^ (p / r + p / u) * g (x - y) ^ (q / r + q / v) := by
          rw [h1, h2, ENNReal.rpow_one, ENNReal.rpow_one]
        _ = (f y ^ (p / r) * f y ^ (p / u)) * (g (x - y) ^ (q / r) * g (x - y) ^ (q / v)) := by
          rw [ENNReal.rpow_add_of_nonneg (p / r) (p / u) (by positivity) (by positivity),
            ENNReal.rpow_add_of_nonneg (q / r) (q / v) (by positivity) (by positivity)]
        _ = (f y ^ (p / r) * g (x - y) ^ (q / r)) * f y ^ (p / u) * g (x - y) ^ (q / v) := by
          ring
    have hm1 : AEMeasurable (fun y => f y ^ (p / r) * g (x - y) ^ (q / r)) volume := by fun_prop
    have hm2 : AEMeasurable (fun y => f y ^ (p / u)) volume := (hf.pow_const _).aemeasurable
    have hm3 : AEMeasurable (fun y => g (x - y) ^ (q / v)) volume := by fun_prop
    have hhold := lintegral_mul_three_holder volume hr_pos hu hv hsum hm1 hm2 hm3
    simp_rw [← hsplit] at hhold
    have ha : (fun y => (f y ^ (p / r) * g (x - y) ^ (q / r)) ^ r) =
        fun y => f y ^ p * g (x - y) ^ q := by
      funext y
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        div_mul_cancel₀ _ hr_pos.ne', div_mul_cancel₀ _ hr_pos.ne']
    have hb : (fun y => (f y ^ (p / u)) ^ u) = fun y => f y ^ p := by
      funext y
      rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hu.ne']
    have hc : (fun y => (g (x - y) ^ (q / v)) ^ v) = fun y => g (x - y) ^ q := by
      funext y
      rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hv.ne']
    rw [ha, hb, hc] at hhold
    have hgc : ∫⁻ y, g (x - y) ^ q ∂volume = ∫⁻ y, g y ^ q ∂volume :=
      MeasureTheory.lintegral_sub_left_eq_self (fun y => g y ^ q) x
    rw [hgc] at hhold
    calc
      (∫⁻ y, f y * g (x - y) ∂volume) ^ r
        ≤ ((∫⁻ y, f y ^ p * g (x - y) ^ q ∂volume) ^ (1 / r) *
            (∫⁻ y, f y ^ p ∂volume) ^ (1 / u) * (∫⁻ y, g y ^ q ∂volume) ^ (1 / v)) ^ r :=
          ENNReal.rpow_le_rpow hhold hr_pos.le
      _ = (∫⁻ y, f y ^ p * g (x - y) ^ q ∂volume) *
          (∫⁻ y, f y ^ p ∂volume) ^ (r / u) * (∫⁻ y, g y ^ q ∂volume) ^ (r / v) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one, one_div_mul_eq_div, one_div_mul_eq_div]
  have hmeas_int : Measurable (fun z : ℝ × ℝ => f z.2 ^ p * g (z.1 - z.2) ^ q) := by fun_prop
  have htotal : ∫⁻ x, (∫⁻ y, f y * g (x - y) ∂volume) ^ r ∂volume ≤
      (∫⁻ y, f y ^ p ∂volume) ^ (r / p) * (∫⁻ y, g y ^ q ∂volume) ^ (r / q) := by
    have hp_exp : (1 : ℝ) + r / u = r / p := by
      dsimp [u]; rw [div_inv_eq_mul]; field_simp; ring
    have hq_exp : (1 : ℝ) + r / v = r / q := by
      dsimp [v]; rw [div_inv_eq_mul]; field_simp; ring
    calc
      ∫⁻ x, (∫⁻ y, f y * g (x - y) ∂volume) ^ r ∂volume
        ≤ ∫⁻ x, (∫⁻ y, f y ^ p * g (x - y) ^ q ∂volume) *
            ((∫⁻ y, f y ^ p ∂volume) ^ (r / u) * (∫⁻ y, g y ^ q ∂volume) ^ (r / v)) ∂volume := by
          refine lintegral_mono fun x => ?_
          rw [← mul_assoc]
          exact hpt x
      _ = (∫⁻ x, ∫⁻ y, f y ^ p * g (x - y) ^ q ∂volume ∂volume) *
          ((∫⁻ y, f y ^ p ∂volume) ^ (r / u) * (∫⁻ y, g y ^ q ∂volume) ^ (r / v)) :=
        lintegral_mul_const _ hmeas_int.lintegral_prod_right'
      _ = ((∫⁻ y, f y ^ p ∂volume) * (∫⁻ y, g y ^ q ∂volume)) *
          ((∫⁻ y, f y ^ p ∂volume) ^ (r / u) * (∫⁻ y, g y ^ q ∂volume) ^ (r / v)) := by
        congr 1
        rw [lintegral_lintegral_swap hmeas_int.aemeasurable]
        have hinner : ∀ y : ℝ, ∫⁻ x, f y ^ p * g (x - y) ^ q ∂volume =
            f y ^ p * ∫⁻ x, g x ^ q ∂volume := by
          intro y
          rw [lintegral_const_mul _ (by fun_prop)]
          congr 1
          exact MeasureTheory.lintegral_sub_right_eq_self (fun x => g x ^ q) y
        simp_rw [hinner]
        exact lintegral_mul_const _ (hf.pow_const p)
      _ = ((∫⁻ y, f y ^ p ∂volume) * (∫⁻ y, f y ^ p ∂volume) ^ (r / u)) *
          ((∫⁻ y, g y ^ q ∂volume) * (∫⁻ y, g y ^ q ∂volume) ^ (r / v)) := by ring
      _ = (∫⁻ y, f y ^ p ∂volume) ^ (r / p) * (∫⁻ y, g y ^ q ∂volume) ^ (r / q) := by
        congr 1
        · conv_rhs => rw [← hp_exp]
          rw [ENNReal.rpow_add_of_nonneg 1 (r / u) zero_le_one (by positivity), ENNReal.rpow_one]
        · conv_rhs => rw [← hq_exp]
          rw [ENNReal.rpow_add_of_nonneg 1 (r / v) zero_le_one (by positivity), ENNReal.rpow_one]
  calc
    (∫⁻ x, (∫⁻ y, f y * g (x - y) ∂volume) ^ r ∂volume) ^ (1 / r)
      ≤ ((∫⁻ y, f y ^ p ∂volume) ^ (r / p) * (∫⁻ y, g y ^ q ∂volume) ^ (r / q)) ^ (1 / r) :=
        ENNReal.rpow_le_rpow htotal (by positivity)
    _ = (∫⁻ y, f y ^ p ∂volume) ^ (1 / p) * (∫⁻ y, g y ^ q ∂volume) ^ (1 / q) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      have h1 : r / p * (1 / r) = 1 / p := by field_simp
      have h2 : r / q * (1 / r) = 1 / q := by field_simp
      rw [h1, h2]

/-- **Discrete General Young's Convolution Inequality (`ℓ^p * ℓ^q → ℓ^r` on `ℤ`):**
for `1 < p, q, r < ∞` with `1 / p + 1 / q = 1 + 1 / r` and nonnegative sequences `f, g : ℤ → ℝ≥0∞`,
`(∑' n, (∑' k, f k * g (n - k)) ^ r) ^ (1 / r) ≤ (∑' k, f k ^ p) ^ (1 / p) * (∑' k, g k ^ q) ^ (1 / q)`. -/
theorem young_convolution_pqr_discrete {p q r : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpqr : 1 / p + 1 / q = 1 + 1 / r)
    (f g : ℤ → ℝ≥0∞) :
    (∑' n : ℤ, (∑' k : ℤ, f k * g (n - k)) ^ r) ^ (1 / r) ≤
      (∑' k : ℤ, f k ^ p) ^ (1 / p) * (∑' k : ℤ, g k ^ q) ^ (1 / q) := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  have hpr : 0 < 1 / p - 1 / r := by
    have hq1 : 1 / q < 1 := (div_lt_one hq_pos).mpr hq
    linarith
  have hqr : 0 < 1 / q - 1 / r := by
    have hp1 : 1 / p < 1 := (div_lt_one hp_pos).mpr hp
    linarith
  set u : ℝ := (1 / p - 1 / r)⁻¹
  set v : ℝ := (1 / q - 1 / r)⁻¹
  have hu : 0 < u := inv_pos.mpr hpr
  have hv : 0 < v := inv_pos.mpr hqr
  have hsum : 1 / r + 1 / u + 1 / v = 1 := by
    dsimp [u, v]
    simp only [one_div, inv_inv]
    have hpqr' : p⁻¹ + q⁻¹ = 1 + r⁻¹ := by simpa [one_div] using hpqr
    linarith
  have hpt : ∀ n : ℤ, (∑' k : ℤ, f k * g (n - k)) ^ r ≤
      (∑' k : ℤ, f k ^ p * g (n - k) ^ q) *
        (∑' k : ℤ, f k ^ p) ^ (r / u) * (∑' k : ℤ, g k ^ q) ^ (r / v) := by
    intro n
    have hsplit : ∀ k : ℤ, f k * g (n - k) =
        (f k ^ (p / r) * g (n - k) ^ (q / r)) * (f k ^ (p / u)) * (g (n - k) ^ (q / v)) := by
      intro k
      have h1 : p / r + p / u = 1 := by
        dsimp [u]; rw [div_inv_eq_mul]; field_simp; ring
      have h2 : q / r + q / v = 1 := by
        dsimp [v]; rw [div_inv_eq_mul]; field_simp; ring
      calc
        f k * g (n - k) = f k ^ (p / r + p / u) * g (n - k) ^ (q / r + q / v) := by
          rw [h1, h2, ENNReal.rpow_one, ENNReal.rpow_one]
        _ = (f k ^ (p / r) * f k ^ (p / u)) * (g (n - k) ^ (q / r) * g (n - k) ^ (q / v)) := by
          rw [ENNReal.rpow_add_of_nonneg (p / r) (p / u) (by positivity) (by positivity),
            ENNReal.rpow_add_of_nonneg (q / r) (q / v) (by positivity) (by positivity)]
        _ = (f k ^ (p / r) * g (n - k) ^ (q / r)) * f k ^ (p / u) * g (n - k) ^ (q / v) := by
          ring
    have hhold := lintegral_mul_three_holder (Measure.count : Measure ℤ) hr_pos hu hv hsum
      (Measurable.of_discrete.aemeasurable) (Measurable.of_discrete.aemeasurable)
      (Measurable.of_discrete.aemeasurable)
      (a := fun k => f k ^ (p / r) * g (n - k) ^ (q / r))
      (b := fun k => f k ^ (p / u))
      (c := fun k => g (n - k) ^ (q / v))
    simp only [lintegral_count] at hhold
    simp_rw [← hsplit] at hhold
    have ha : (fun k : ℤ => (f k ^ (p / r) * g (n - k) ^ (q / r)) ^ r) =
        fun k => f k ^ p * g (n - k) ^ q := by
      funext k
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        div_mul_cancel₀ _ hr_pos.ne', div_mul_cancel₀ _ hr_pos.ne']
    have hb : (fun k : ℤ => (f k ^ (p / u)) ^ u) = fun k => f k ^ p := by
      funext k
      rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hu.ne']
    have hc : (fun k : ℤ => (g (n - k) ^ (q / v)) ^ v) = fun k => g (n - k) ^ q := by
      funext k
      rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hv.ne']
    rw [ha, hb, hc] at hhold
    have hgc : (∑' k : ℤ, g (n - k) ^ q) = ∑' k : ℤ, g k ^ q :=
      (Equiv.subLeft n).tsum_eq (fun k => g k ^ q)
    rw [hgc] at hhold
    calc
      (∑' k : ℤ, f k * g (n - k)) ^ r
        ≤ ((∑' k : ℤ, f k ^ p * g (n - k) ^ q) ^ (1 / r) *
            (∑' k : ℤ, f k ^ p) ^ (1 / u) * (∑' k : ℤ, g k ^ q) ^ (1 / v)) ^ r :=
          ENNReal.rpow_le_rpow hhold hr_pos.le
      _ = (∑' k : ℤ, f k ^ p * g (n - k) ^ q) *
          (∑' k : ℤ, f k ^ p) ^ (r / u) * (∑' k : ℤ, g k ^ q) ^ (r / v) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one, one_div_mul_eq_div, one_div_mul_eq_div]
  have htotal : (∑' n : ℤ, (∑' k : ℤ, f k * g (n - k)) ^ r) ≤
      (∑' k : ℤ, f k ^ p) ^ (r / p) * (∑' k : ℤ, g k ^ q) ^ (r / q) := by
    have hp_exp : (1 : ℝ) + r / u = r / p := by
      dsimp [u]; rw [div_inv_eq_mul]; field_simp; ring
    have hq_exp : (1 : ℝ) + r / v = r / q := by
      dsimp [v]; rw [div_inv_eq_mul]; field_simp; ring
    calc
      ∑' n : ℤ, (∑' k : ℤ, f k * g (n - k)) ^ r
        ≤ ∑' n : ℤ, (∑' k : ℤ, f k ^ p * g (n - k) ^ q) *
            ((∑' k : ℤ, f k ^ p) ^ (r / u) * (∑' k : ℤ, g k ^ q) ^ (r / v)) := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          rw [← mul_assoc]
          exact hpt n
      _ = (∑' n : ℤ, ∑' k : ℤ, f k ^ p * g (n - k) ^ q) *
          ((∑' k : ℤ, f k ^ p) ^ (r / u) * (∑' k : ℤ, g k ^ q) ^ (r / v)) :=
        ENNReal.tsum_mul_right
      _ = ((∑' k : ℤ, f k ^ p) * (∑' k : ℤ, g k ^ q)) *
          ((∑' k : ℤ, f k ^ p) ^ (r / u) * (∑' k : ℤ, g k ^ q) ^ (r / v)) := by
        congr 1
        rw [ENNReal.tsum_comm]
        have hinner : ∀ k : ℤ, (∑' n : ℤ, f k ^ p * g (n - k) ^ q) =
            f k ^ p * ∑' m : ℤ, g m ^ q := by
          intro k
          rw [ENNReal.tsum_mul_left]
          congr 1
          exact (Equiv.subRight k).tsum_eq (fun m => g m ^ q)
        simp_rw [hinner]
        exact ENNReal.tsum_mul_right
      _ = ((∑' k : ℤ, f k ^ p) * (∑' k : ℤ, f k ^ p) ^ (r / u)) *
          ((∑' k : ℤ, g k ^ q) * (∑' k : ℤ, g k ^ q) ^ (r / v)) := by ring
      _ = (∑' k : ℤ, f k ^ p) ^ (r / p) * (∑' k : ℤ, g k ^ q) ^ (r / q) := by
        congr 1
        · conv_rhs => rw [← hp_exp]
          rw [ENNReal.rpow_add_of_nonneg 1 (r / u) zero_le_one (by positivity), ENNReal.rpow_one]
        · conv_rhs => rw [← hq_exp]
          rw [ENNReal.rpow_add_of_nonneg 1 (r / v) zero_le_one (by positivity), ENNReal.rpow_one]
  calc
    (∑' n : ℤ, (∑' k : ℤ, f k * g (n - k)) ^ r) ^ (1 / r)
      ≤ ((∑' k : ℤ, f k ^ p) ^ (r / p) * (∑' k : ℤ, g k ^ q) ^ (r / q)) ^ (1 / r) :=
        ENNReal.rpow_le_rpow htotal (by positivity)
    _ = (∑' k : ℤ, f k ^ p) ^ (1 / p) * (∑' k : ℤ, g k ^ q) ^ (1 / q) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      have h1 : r / p * (1 / r) = 1 / p := by field_simp
      have h2 : r / q * (1 / r) = 1 / q := by field_simp
      rw [h1, h2]

end YoungConvolution

end PNP.VetterliKovacevicBIBOConvolutionCore
