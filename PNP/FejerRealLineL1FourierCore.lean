/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.VetterliKovacevicBIBOConvolutionCore

/-!
# Real-Line Fejér Approximate Identity, Katznelson `L¹` Fourier Inversion, & Wiener '32 Tauberian Theorem

This module formalizes real-line `L¹(ℝ)` Fourier summability, inversion, and Wiener's Tauberian
translate-span characterization, following Y. Katznelson (*An Introduction to Harmonic Analysis*,
3rd ed., Cambridge University Press, 2004, `doi:10.1017/CBO9781139165372`, Chapter VI §§1–2) and
N. Wiener (*Tauberian Theorems*, *Ann. of Math.* **33**(1):1–100, 1932, `doi:10.2307/1968102`).

## Main Results

1. **Real-Line Fejér Kernel & Unit-Mass Normalization (`Section 1`):**
   - Defines `fejerKernel t = (1 - cos t) / (π t²)` (`1 / (2π)` at `t = 0`), proves continuity,
     nonnegativity, `L¹(ℝ)` integrability, the exact Fourier interval integral representation
     `N · fejerKernel (N u) = (1 / 2π) ∫_{-N}^{N} (1 - |ξ / N|)⁺ e^{i u ξ} dξ`, and exact
     normalization `∫ t, fejerKernel t ∂volume = 1` via Fourier inversion on the triangle function.
2. **Exact Discharge of Open `atlas-lean` Theorem 3 (`Section 2`):**
   - Discharges `tendsto_eLpNorm_sub_fejerMean` matching
     `https://github.com/facebookresearch/atlas-lean`
     (`42536a26a6760a69ccd3c33ca720c444557c434a`,
     `WantedExt/Analysis/Fourier/ApproximateIdentityRealWanted.lean#L42-L46`), strictly past the
     already-proved general approximate-identity Theorem 4
     (`MathlibExt/Analysis/Fourier/ApproximateIdentityReal.lean#L225-L230`).
3. **Katznelson '04 `L¹(ℝ)` Fourier Corollaries (`Section 3`):**
   - Proves Fourier uniqueness (`realFourier_injective_ae`), the Riemann–Lebesgue lemma
     (`riemann_lebesgue_real`), the convolution theorem (`realFourier_convolution`), translation
     and modulation laws, and pointwise Fourier inversion for continuous `f, f̂ ∈ L¹(ℝ)`.
4. **Wiener '32 `L¹(ℝ)` Translate-Span & Bounded-Signal Tauberian Theorem (`Section 4`):**
   - Proves both directions of Wiener's 1932 translate-span theorem
     (`wiener32_l1_translate_span_iff`): for `f ∈ L¹(ℝ; ℂ)`, the `ℂ`-linear span of its translates
     `{x ↦ f (x - a) : a ∈ ℝ}` is dense in `L¹(ℝ; ℂ)` if and only if `f̂(ξ) ≠ 0` for all `ξ ∈ ℝ`,
     via the de la Vallée Poussin local kernel, `L¹` local contraction, Banach-space telescoping
     Neumann series, uniform B-spline hat partition of unity, and Fejér `L¹` density.
   - Deduces Wiener's classical bounded-signal Tauberian theorem (`wiener32_tauberian_bounded`)
     directly via the BIBO convolution bound from `PNP.VetterliKovacevicBIBOConvolutionCore`.
-/

set_option autoImplicit false

open Filter MeasureTheory Set Topology
open scoped Convolution ENNReal FourierTransform NNReal

noncomputable section

namespace PNP.FejerRealLineL1FourierCore

private lemma norm_exp_neg_mul_I (r : ℝ) : ‖Complex.exp (-((r : ℂ) * Complex.I))‖ = 1 := by
  have heq : -((r : ℂ) * Complex.I) = ((-r : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private lemma integrable_exp_mul {f : ℝ → ℂ} (hf : Integrable f volume) (ξ : ℝ) :
    Integrable (fun y : ℝ => Complex.exp (-(y * ξ * Complex.I)) * f y) volume := by
  refine hf.norm.mono' ((by fun_prop : Measurable _).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  have heq : -(y * ξ * Complex.I) = -(((y * ξ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [norm_mul, heq, norm_exp_neg_mul_I, one_mul]

private lemma lp_integrable (G : Lp ℂ 1 (volume : Measure ℝ)) : Integrable G volume :=
  memLp_one_iff_integrable.mp (Lp.memLp G)

/-! ## Section 1: Real-Line Fejér Kernel, Fourier Integral Identity, & Unit Mass -/

section FejerKernel

/-- The real-line Fejér kernel `K(t) = (1 - cos t) / (π t²)` for `t ≠ 0`, and `1 / (2π)` at `0`. -/
def fejerKernel (t : ℝ) : ℝ :=
  if t = 0 then 1 / (2 * Real.pi) else (1 - Real.cos t) / (Real.pi * t ^ 2)

/-- Evenness of the real-line Fejér kernel: `fejerKernel (-t) = fejerKernel t`. -/
theorem fejerKernel_neg (t : ℝ) : fejerKernel (-t) = fejerKernel t := by
  unfold fejerKernel
  by_cases ht : t = 0
  · simp [ht]
  · simp [ht, Real.cos_neg]

/-- Sinc-squared representation of the Fejér kernel for `t ≠ 0`:
`fejerKernel t = (1 / (2π)) * (sin (t / 2) / (t / 2)) ^ 2`. -/
theorem fejerKernel_eq_sinc_sq {t : ℝ} (ht : t ≠ 0) :
    fejerKernel t = (1 / (2 * Real.pi)) * (Real.sin (t / 2) / (t / 2)) ^ 2 := by
  unfold fejerKernel
  simp only [ht, ↓reduceIte]
  have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have h := Real.cos_two_mul (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (t / 2)
    linarith
  rw [hcos]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp

/-- Nonnegativity of the Fejér kernel everywhere on `ℝ`. -/
theorem fejerKernel_nonneg (t : ℝ) : 0 ≤ fejerKernel t := by
  by_cases ht : t = 0
  · rw [ht]; unfold fejerKernel; simp; positivity
  · rw [fejerKernel_eq_sinc_sq ht]; positivity

/-- Uniform upper bound `fejerKernel t ≤ 1 / (2π)` for all `t : ℝ`. -/
theorem fejerKernel_le_const (t : ℝ) : fejerKernel t ≤ 1 / (2 * Real.pi) := by
  by_cases ht : t = 0
  · rw [ht]; unfold fejerKernel; simp
  · rw [fejerKernel_eq_sinc_sq ht]
    have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
    have ht2 : 0 < |t / 2| := abs_pos.mpr (by positivity)
    have hdiv : |Real.sin (t / 2) / (t / 2)| ≤ 1 := by
      rw [abs_div]
      exact (div_le_one ht2).mpr hsin
    have hsq : (Real.sin (t / 2) / (t / 2)) ^ 2 ≤ 1 := by
      have := sq_le_one_iff_abs_le_one (Real.sin (t / 2) / (t / 2))
      exact this.mpr hdiv
    nlinarith [Real.pi_pos, show (0 : ℝ) < 1 / (2 * Real.pi) by positivity]

/-- Quadratic tail bound `fejerKernel t ≤ 2 / (π t²)` for `t ≠ 0`. -/
theorem fejerKernel_le_inv_sq {t : ℝ} (ht : t ≠ 0) :
    fejerKernel t ≤ 2 / (Real.pi * t ^ 2) := by
  unfold fejerKernel
  simp only [ht, ↓reduceIte]
  have hcos : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  have hden : 0 < Real.pi * t ^ 2 := by positivity
  exact (div_le_div_iff_of_pos_right hden).mpr (by linarith)

/-- Continuity of `fejerKernel` everywhere on `ℝ`. -/
theorem continuous_fejerKernel : Continuous fejerKernel := by
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases ht₀ : t₀ = 0
  · subst ht₀
    have hderiv : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv
    have hhalf : Tendsto (fun t : ℝ => t / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun t : ℝ => t / 2) := continuous_id.div_const 2
        simpa using (hc.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact div_ne_zero ht two_ne_zero
    have hsinc : Tendsto (fun t : ℝ => Real.sin (t / 2) / (t / 2)) (𝓝[≠] 0) (𝓝 1) := by
      have hcomp := hderiv.comp hhalf
      simpa [Function.comp_def, smul_eq_mul, div_eq_inv_mul] using hcomp
    have hsq : Tendsto (fun t : ℝ => (1 / (2 * Real.pi)) * (Real.sin (t / 2) / (t / 2)) ^ 2)
        (𝓝[≠] 0) (𝓝 (1 / (2 * Real.pi))) := by
      simpa using (hsinc.pow 2).const_mul (1 / (2 * Real.pi))
    have hlim : Tendsto fejerKernel (𝓝[≠] 0) (𝓝 (fejerKernel 0)) := by
      have h0 : fejerKernel 0 = 1 / (2 * Real.pi) := by simp [fejerKernel]
      rw [h0]
      refine hsq.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (fejerKernel_eq_sinc_sq ht).symm
    exact continuousAt_iff_punctured_nhds.mpr hlim
  · have hcont_expr : ContinuousAt (fun t : ℝ => (1 - Real.cos t) / (Real.pi * t ^ 2)) t₀ := by
      refine ContinuousAt.div (continuousAt_const.sub Real.continuous_cos.continuousAt)
        (continuousAt_const.mul (continuousAt_id.pow 2)) ?_
      exact mul_ne_zero Real.pi_pos.ne' (pow_ne_zero 2 ht₀)
    refine hcont_expr.congr ?_
    filter_upwards [eventually_ne_nhds ht₀] with t ht
    unfold fejerKernel
    simp [ht]

/-- Integrability of the real-line Fejér kernel on `ℝ`. -/
theorem integrable_fejerKernel : Integrable fejerKernel volume := by
  let g : ℝ → ℝ := fun t => if |t| ≤ 1 then 1 / (2 * Real.pi) else 2 / (Real.pi * t ^ 2)
  have hg_int : Integrable g volume := by
    have h1 : IntegrableOn (fun _ : ℝ => 1 / (2 * Real.pi)) (Icc (-1 : ℝ) 1) volume :=
      integrableOn_const (by simp)
    have hIoi : IntegrableOn (fun t : ℝ => 2 / (Real.pi * t ^ 2)) (Ioi (1 : ℝ)) volume := by
      have hrp : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi (1 : ℝ)) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
      have hmul : IntegrableOn (fun t : ℝ => (2 / Real.pi) * t ^ (-2 : ℝ)) (Ioi (1 : ℝ)) volume :=
        hrp.const_mul (2 / Real.pi)
      refine hmul.congr_fun (fun t ht => ?_) measurableSet_Ioi
      dsimp only
      have ht_pos : 0 < t := lt_trans zero_lt_one ht
      rw [Real.rpow_neg ht_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    have hIoi_ind : Integrable (Set.indicator (Ioi (1 : ℝ)) (fun t : ℝ => 2 / (Real.pi * t ^ 2)))
        volume := (integrable_indicator_iff measurableSet_Ioi).mpr hIoi
    have hIio_ind : Integrable (Set.indicator (Iio (-1 : ℝ)) (fun t : ℝ => 2 / (Real.pi * t ^ 2)))
        volume := by
      have hneg := hIoi_ind.comp_neg
      refine hneg.congr (Eventually.of_forall fun t => ?_)
      dsimp only [Function.comp_def]
      by_cases h : t < -1
      · have h1 : -t ∈ Ioi (1 : ℝ) := by simp; linarith
        have h2 : t ∈ Iio (-1 : ℝ) := h
        simp [h1, h2]
      · have h1 : -t ∉ Ioi (1 : ℝ) := by simp; linarith
        have h2 : t ∉ Iio (-1 : ℝ) := h
        simp [h1, h2]
    have hIcc_ind : Integrable (Set.indicator (Icc (-1 : ℝ) 1) (fun _ : ℝ => 1 / (2 * Real.pi)))
        volume := (integrable_indicator_iff measurableSet_Icc).mpr h1
    have hsum := (hIcc_ind.add hIoi_ind).add hIio_ind
    refine hsum.congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply, g]
    by_cases hlt : t < -1
    · have h1 : ¬ |t| ≤ 1 := by linarith [neg_le_abs t]
      have h2 : t ∉ Icc (-1 : ℝ) 1 := by intro hm; linarith [hm.1]
      have h3 : t ∉ Ioi (1 : ℝ) := by intro hm; linarith [mem_Ioi.mp hm]
      have h4 : t ∈ Iio (-1 : ℝ) := hlt
      simp [h1, h2, h3, h4]
    · by_cases hgt : 1 < t
      · have h1 : ¬ |t| ≤ 1 := by linarith [le_abs_self t]
        have h2 : t ∉ Icc (-1 : ℝ) 1 := by intro hm; linarith [hm.2]
        have h3 : t ∈ Ioi (1 : ℝ) := hgt
        have h4 : t ∉ Iio (-1 : ℝ) := by intro hm; linarith [mem_Iio.mp hm]
        simp [h1, h2, h3, h4]
      · have h1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h2 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have h3 : t ∉ Ioi (1 : ℝ) := hgt
        have h4 : t ∉ Iio (-1 : ℝ) := hlt
        simp [h1, h2, h3, h4]
  refine hg_int.mono' continuous_fejerKernel.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (fejerKernel_nonneg t)]
  dsimp only [g]
  split_ifs with ht
  · exact fejerKernel_le_const t
  · have ht0 : t ≠ 0 := by intro h0; subst h0; simp at ht
    exact fejerKernel_le_inv_sq ht0

/-- Real cosine integral evaluation: for `t ≠ 0`,
`∫ s in (0 : ℝ)..1, (1 - s) * cos (t * s) = (1 - cos t) / t ^ 2`. -/
theorem intervalIntegral_one_sub_mul_cos {t : ℝ} (ht : t ≠ 0) :
    ∫ s in (0 : ℝ)..1, (1 - s) * Real.cos (t * s) = (1 - Real.cos t) / t ^ 2 := by
  let F : ℝ → ℝ := fun s => (1 - s) * Real.sin (t * s) / t - Real.cos (t * s) / t ^ 2
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((1 - s) * Real.cos (t * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
      have h : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) s :=
        (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
      simpa using h
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (t * x)) (Real.cos (t * s) * t) s := by
      have hm : HasDerivAt (fun x : ℝ => t * x) t s := by
        simpa using (hasDerivAt_id s).const_mul t
      exact (Real.hasDerivAt_sin (t * s)).comp s hm
    have h3 : HasDerivAt (fun x : ℝ => Real.cos (t * x)) (-Real.sin (t * s) * t) s := by
      have hm : HasDerivAt (fun x : ℝ => t * x) t s := by
        simpa using (hasDerivAt_id s).const_mul t
      exact (Real.hasDerivAt_cos (t * s)).comp s hm
    have hprod := (h1.mul h2).div_const t
    have hsub := hprod.sub (h3.div_const (t ^ 2))
    convert hsub using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun s => (1 - s) * Real.cos (t * s)) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  simp only [sub_self, zero_mul, zero_div, zero_sub, mul_one, mul_zero, Real.sin_zero, Real.cos_zero]
  ring

/-- Exact Fourier integral identity for the real-line Fejér kernel:
`(fejerKernel t : ℂ) = (1 / (2π)) ∫_{-1}^{1} (1 - |s|) e^{i t s} ds`. -/
theorem fejerKernel_eq_intervalIntegral (t : ℝ) :
    (fejerKernel t : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ s in (-1 : ℝ)..1, ((1 - |s| : ℝ) : ℂ) * Complex.exp ((t * s : ℝ) * Complex.I) := by
  have hc_cont : Continuous (fun s : ℝ => ((1 - |s| : ℝ) : ℂ) * Complex.exp ((t * s : ℝ) * Complex.I)) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_abs)).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc_cont.intervalIntegrable (μ := volume) (-1) 0)
    (hc_cont.intervalIntegrable (μ := volume) 0 1)
  rw [← hsplit]
  have hneg_part : ∫ s in (-1 : ℝ)..0, ((1 - |s| : ℝ) : ℂ) * Complex.exp ((t * s : ℝ) * Complex.I) =
      ∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) * Complex.exp (-((t * s : ℝ) * Complex.I)) := by
    have hsub := intervalIntegral.integral_comp_neg
      (fun s : ℝ => ((1 - |s| : ℝ) : ℂ) * Complex.exp ((t * s : ℝ) * Complex.I))
      (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    rw [abs_neg, abs_of_nonneg hs.1]
    congr 2
    push_cast
    ring
  have hpos_part : ∫ s in (0 : ℝ)..1, ((1 - |s| : ℝ) : ℂ) * Complex.exp ((t * s : ℝ) * Complex.I) =
      ∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) * Complex.exp ((t * s : ℝ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    rw [abs_of_nonneg hs.1]
  rw [hneg_part, hpos_part]
  have hi1 : IntervalIntegrable (fun s : ℝ =>
      ((1 - s : ℝ) : ℂ) * Complex.exp (-((t * s : ℝ) * Complex.I))) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const).neg))
  have hi2 : IntervalIntegrable (fun s : ℝ =>
      ((1 - s : ℝ) : ℂ) * Complex.exp ((t * s : ℝ) * Complex.I)) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const))
  rw [← intervalIntegral.integral_add hi1 hi2]
  have hcos_id : (fun s : ℝ => ((1 - s : ℝ) : ℂ) * Complex.exp (-((t * s : ℝ) * Complex.I)) +
      ((1 - s : ℝ) : ℂ) * Complex.exp ((t * s : ℝ) * Complex.I)) =
      fun s : ℝ => ((2 * ((1 - s) * Real.cos (t * s)) : ℝ) : ℂ) := by
    funext s
    have h2cos : Complex.exp (-((t * s : ℝ) * Complex.I)) + Complex.exp ((t * s : ℝ) * Complex.I) =
        ((2 * Real.cos (t * s) : ℝ) : ℂ) := by
      conv_rhs => rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
      push_cast
      ring_nf
    calc
      ((1 - s : ℝ) : ℂ) * Complex.exp (-((t * s : ℝ) * Complex.I)) +
          ((1 - s : ℝ) : ℂ) * Complex.exp ((t * s : ℝ) * Complex.I)
        = ((1 - s : ℝ) : ℂ) *
            (Complex.exp (-((t * s : ℝ) * Complex.I)) + Complex.exp ((t * s : ℝ) * Complex.I)) := by
          ring
      _ = ((1 - s : ℝ) : ℂ) * ((2 * Real.cos (t * s) : ℝ) : ℂ) := by rw [h2cos]
      _ = ((2 * ((1 - s) * Real.cos (t * s)) : ℝ) : ℂ) := by push_cast; ring
  rw [hcos_id, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  by_cases ht : t = 0
  · subst ht
    simp only [zero_mul, Real.cos_zero, mul_one, fejerKernel, ↓reduceIte]
    have hlin : ∫ s in (0 : ℝ)..1, (1 - s) = 1 / 2 := by
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - s) s := by
        intro s _
        have h : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - ((2 : ℕ) : ℝ) * s ^ (2 - 1) / 2) s :=
          (hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)
        convert h using 1
        norm_num
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
      norm_num
    rw [hlin]
    push_cast
    ring
  · rw [intervalIntegral_one_sub_mul_cos ht]
    unfold fejerKernel
    simp only [ht, ↓reduceIte]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    field_simp

/-- Scaled Fejér kernel identity for `N > 0`:
`N * fejerKernel (N * u) = (1 / 2π) ∫_{-N}^{N} (1 - |ξ / N|)⁺ e^{i u ξ} dξ`. -/
theorem scaled_fejerKernel_eq_intervalIntegral {N : ℝ} (hN : 0 < N) (u : ℝ) :
    ((N * fejerKernel (N * u) : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) * Complex.exp ((u * ξ : ℝ) * Complex.I) := by
  have h1 := fejerKernel_eq_intervalIntegral (N * u)
  have hchg : ∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
        Complex.exp ((u * ξ : ℝ) * Complex.I) =
      (N : ℂ) * ∫ s in (-1 : ℝ)..1, ((1 - |s| : ℝ) : ℂ) *
        Complex.exp (((N * u) * s : ℝ) * Complex.I) := by
    have hcongr : ∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
          Complex.exp ((u * ξ : ℝ) * Complex.I) =
        ∫ ξ in -N..N, ((1 - |ξ / N| : ℝ) : ℂ) * Complex.exp ((u * ξ : ℝ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun ξ hξ => ?_
      rw [uIcc_of_le (by linarith)] at hξ
      have habs : |ξ / N| ≤ 1 := by
        rw [abs_div, abs_of_pos hN, div_le_one hN, abs_le]
        exact hξ
      rw [max_eq_left (by linarith)]
    rw [hcongr]
    have hmul := intervalIntegral.integral_comp_mul_left
      (fun ξ : ℝ => ((1 - |ξ / N| : ℝ) : ℂ) * Complex.exp ((u * ξ : ℝ) * Complex.I))
      (a := (-1 : ℝ)) (b := 1) (c := N)
    simp only [mul_neg, mul_one] at hmul
    have hinv : (N : ℂ) * ((N⁻¹ : ℝ) • ∫ ξ in -N..N, ((1 - |ξ / N| : ℝ) : ℂ) *
        Complex.exp ((u * ξ : ℝ) * Complex.I)) =
        ∫ ξ in -N..N, ((1 - |ξ / N| : ℝ) : ℂ) * Complex.exp ((u * ξ : ℝ) * Complex.I) := by
      rw [Complex.real_smul, ← mul_assoc]
      have hne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      rw [Complex.ofReal_inv, mul_inv_cancel₀ hne, one_mul]
    rw [← hinv, ← hmul hN.ne']
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hdiv : N * s / N = s := mul_div_cancel_left₀ s hN.ne'
    have hexp : u * (N * s) = N * u * s := by ring
    rw [hdiv, hexp]
  rw [hchg]
  calc
    ((N * fejerKernel (N * u) : ℝ) : ℂ) = (N : ℂ) * (fejerKernel (N * u) : ℂ) := by push_cast; rfl
    _ = (N : ℂ) * ((1 / (2 * Real.pi) : ℂ) * ∫ s in (-1 : ℝ)..1, ((1 - |s| : ℝ) : ℂ) *
          Complex.exp (((N * u) * s : ℝ) * Complex.I)) := by rw [h1]
    _ = (1 / (2 * Real.pi) : ℂ) * ((N : ℂ) * ∫ s in (-1 : ℝ)..1, ((1 - |s| : ℝ) : ℂ) *
          Complex.exp (((N * u) * s : ℝ) * Complex.I)) := by ring

/-- **Unit-mass normalization of the real-line Fejér kernel (`integral_fejerKernel`):**
`∫ t, fejerKernel t ∂volume = 1`, proved via Mathlib's Fourier inversion theorem applied to the
compactly supported triangle function `ξ ↦ max (1 - |ξ|) 0`. -/
theorem integral_fejerKernel : ∫ t : ℝ, fejerKernel t ∂volume = 1 := by
  let tri : ℝ → ℂ := fun ξ => ((max (1 - |ξ|) 0 : ℝ) : ℂ)
  have htri_cont : Continuous tri :=
    Complex.continuous_ofReal.comp ((continuous_const.sub continuous_abs).max continuous_const)
  have htri_int : Integrable tri volume := by
    refine Continuous.integrable_of_hasCompactSupport htri_cont ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro ξ hξ
    by_contra hnot
    apply hξ
    have habs : 1 < |ξ| := by
      rw [mem_Icc, not_and_or] at hnot
      rcases hnot with h | h
      · rw [lt_abs]; right; linarith
      · rw [lt_abs]; left; linarith
    simp [tri, max_eq_right (by linarith : 1 - |ξ| ≤ 0)]
  have hfourier_tri : ∀ u : ℝ, 𝓕 tri u = ((2 * Real.pi * fejerKernel (2 * Real.pi * u) : ℝ) : ℂ) := by
    intro u
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hsupp : ∀ ξ : ℝ, ξ ∉ Ioc (-1 : ℝ) 1 →
        Complex.exp (↑(-2 * Real.pi * ξ * u) * Complex.I) • tri ξ = 0 := by
      intro ξ hξ
      have hle : 1 - |ξ| ≤ 0 := by
        rw [mem_Ioc, not_and_or] at hξ
        rcases hξ with h | h
        · have : 1 ≤ -ξ := by linarith
          have : 1 ≤ |ξ| := le_trans this (neg_le_abs ξ)
          linarith
        · have : 1 < ξ := by linarith
          have : 1 ≤ |ξ| := le_trans this.le (le_abs_self ξ)
          linarith
      simp [tri, max_eq_right hle]
    have hset : (∫ ξ : ℝ, Complex.exp (↑(-2 * Real.pi * ξ * u) * Complex.I) • tri ξ) =
        ∫ ξ in (-1 : ℝ)..1, Complex.exp (↑(-2 * Real.pi * ξ * u) * Complex.I) • tri ξ := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
    rw [hset]
    have hfe := fejerKernel_eq_intervalIntegral (-(2 * Real.pi * u))
    rw [fejerKernel_neg] at hfe
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
      have : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    have hmul : ((2 * Real.pi * fejerKernel (2 * Real.pi * u) : ℝ) : ℂ) =
        ∫ s in (-1 : ℝ)..1, ((1 - |s| : ℝ) : ℂ) *
          Complex.exp ((-(2 * Real.pi * u) * s : ℝ) * Complex.I) := by
      rw [Complex.ofReal_mul, hfe, ← mul_assoc]
      have h1 : ((2 * Real.pi : ℝ) : ℂ) * (1 / (2 * Real.pi) : ℂ) = 1 := by
        push_cast
        exact mul_one_div_cancel h2pi
      rw [h1, one_mul]
    rw [hmul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    have habs : |s| ≤ 1 := abs_le.mpr hs
    simp only [smul_eq_mul, tri, max_eq_left (by linarith : 0 ≤ 1 - |s|)]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hft_int : Integrable (𝓕 tri) volume := by
    have heq : 𝓕 tri = fun u : ℝ => ((2 * Real.pi * fejerKernel (2 * Real.pi * u) : ℝ) : ℂ) :=
      funext hfourier_tri
    rw [heq]
    have hcomp : Integrable (fun u : ℝ => 2 * Real.pi * fejerKernel (2 * Real.pi * u)) volume := by
      have h := integrable_fejerKernel.comp_mul_left' (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
      exact h.const_mul (2 * Real.pi)
    exact hcomp.ofReal
  have hinv := congrFun (htri_cont.fourierInv_fourier_eq htri_int hft_int) 0
  rw [Real.fourierInv_eq'] at hinv
  simp_rw [hfourier_tri] at hinv
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul, tri, abs_zero, sub_zero, max_eq_left zero_le_one, Complex.ofReal_one] at hinv
  have hcomp_int : Integrable (fun u : ℝ => 2 * Real.pi * fejerKernel (2 * Real.pi * u)) volume :=
    (integrable_fejerKernel.comp_mul_left' (show (2 * Real.pi : ℝ) ≠ 0 by positivity)).const_mul _
  have hreal : ∫ u : ℝ, 2 * Real.pi * fejerKernel (2 * Real.pi * u) ∂volume = 1 := by
    have hc := Complex.ofRealCLM.integral_comp_comm hcomp_int
    change (∫ u : ℝ, ((2 * Real.pi * fejerKernel (2 * Real.pi * u) : ℝ) : ℂ) ∂volume) =
      ((∫ u : ℝ, 2 * Real.pi * fejerKernel (2 * Real.pi * u) ∂volume : ℝ) : ℂ) at hc
    rw [hc] at hinv
    exact_mod_cast hinv
  have hchg : ∫ u : ℝ, 2 * Real.pi * fejerKernel (2 * Real.pi * u) ∂volume =
      ∫ t : ℝ, fejerKernel t ∂volume := by
    rw [integral_const_mul, Measure.integral_comp_mul_left (g := fejerKernel) (2 * Real.pi),
      abs_inv, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity), smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity), one_mul]
  rwa [← hchg]

end FejerKernel

/-! ## Section 2: Real-Line Approximate Identity & Discharge of `atlas-lean` Theorem 3 -/

section ApproximateIdentityAndFejerMean

/-- Classical `L¹(ℝ)` Fourier transform `f̂(ξ) = ∫ y, exp (-i y ξ) * f y ∂volume`. -/
def realFourier (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y ∂volume

/-- Real-line Fejér mean `σ_N(f)(x)` of order `N > 0`:
`σ_N(f)(x) = (1 / 2π) ∫_{-N}^{N} (1 - |ξ / N|)⁺ f̂(ξ) e^{i x ξ} dξ`. -/
def fejerMean (N : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) *
    ∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
      (∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y) * Complex.exp (x * ξ * Complex.I)

/-- **Fubini representation of real-line Fejér means:**
for `N > 0`, `f ∈ L¹(ℝ; ℂ)`, and every `x : ℝ`,
`fejerMean N f x = ∫ y, (N * fejerKernel (N * (x - y))) • f y ∂volume`. -/
theorem fejerMean_eq_convolution {f : ℝ → ℂ} (hf : Integrable f volume) {N : ℝ} (hN : 0 < N)
    (x : ℝ) :
    fejerMean N f x = ∫ y : ℝ, (N * fejerKernel (N * (x - y))) • f y ∂volume := by
  unfold fejerMean
  rw [intervalIntegral.integral_of_le (by linarith)]
  let μN : Measure ℝ := volume.restrict (Ioc (-N) N)
  have : SFinite μN := inferInstance
  let G : ℝ × ℝ → ℂ := fun p =>
    ((max (1 - |p.1 / N|) 0 : ℝ) : ℂ) *
      (Complex.exp (-(p.2 * p.1 * Complex.I)) * f p.2) * Complex.exp (x * p.1 * Complex.I)
  have hG_meas : AEStronglyMeasurable G (μN.prod volume) := by
    have h1 : Measurable (fun p : ℝ × ℝ => ((max (1 - |p.1 / N|) 0 : ℝ) : ℂ)) := by fun_prop
    have h2 : Measurable (fun p : ℝ × ℝ => Complex.exp (-(p.2 * p.1 * Complex.I))) := by fun_prop
    have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2) (μN.prod volume) :=
      hf.aestronglyMeasurable.comp_snd
    have h4 : Measurable (fun p : ℝ × ℝ => Complex.exp (x * p.1 * Complex.I)) := by fun_prop
    exact (h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable.mul h3)).mul h4.aestronglyMeasurable
  have hG_int : Integrable G (μN.prod volume) := by
    have hbound_int : Integrable (fun p : ℝ × ℝ => ‖f p.2‖) (μN.prod volume) := by
      have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) μN :=
        integrableOn_const (by simp)
      simpa using h1.mul_prod hf.norm
    refine hbound_int.mono' hG_meas (Eventually.of_forall fun p => ?_)
    dsimp only [G]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have htri_le : |max (1 - |p.1 / N|) 0| ≤ 1 := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [abs_nonneg (p.1 / N)]) zero_le_one
    have hexp1 : ‖Complex.exp (-(p.2 * p.1 * Complex.I))‖ = 1 := by
      have : -(p.2 * p.1 * Complex.I) = -(((p.2 * p.1 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [this, norm_exp_neg_mul_I]
    have hexp2 : ‖Complex.exp (x * p.1 * Complex.I)‖ = 1 := by
      have : x * p.1 * Complex.I = ((x * p.1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, hexp2, one_mul, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg (f p.2)) htri_le
  have hinner_lhs : ∀ ξ : ℝ,
      ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) * (∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y) *
          Complex.exp (x * ξ * Complex.I) =
        ∫ y : ℝ, G (ξ, y) ∂volume := by
    intro ξ
    rw [mul_assoc, mul_comm (∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y), ← mul_assoc,
      ← integral_const_mul]
    congr 1; funext y; dsimp only [G]; ring
  simp_rw [hinner_lhs]
  rw [integral_integral_swap hG_int, ← integral_const_mul]
  congr 1
  funext y
  have hinner_rhs : (1 / (2 * Real.pi) : ℂ) * ∫ ξ : ℝ, G (ξ, y) ∂μN =
      ((1 / (2 * Real.pi) : ℂ) * ∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
        Complex.exp (((x - y) * ξ : ℝ) * Complex.I)) * f y := by
    rw [intervalIntegral.integral_of_le (by linarith), mul_assoc, ← integral_mul_const]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only [G]
    have hexp : Complex.exp (-(y * ξ * Complex.I)) * Complex.exp (x * ξ * Complex.I) =
        Complex.exp (((x - y) * ξ : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    calc
      ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) * (Complex.exp (-(y * ξ * Complex.I)) * f y) *
          Complex.exp (x * ξ * Complex.I)
        = ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
            (Complex.exp (-(y * ξ * Complex.I)) * Complex.exp (x * ξ * Complex.I)) * f y := by
          ring
      _ = ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) * Complex.exp (((x - y) * ξ : ℝ) * Complex.I) * f y := by
          rw [hexp]
  rw [hinner_rhs, ← scaled_fejerKernel_eq_intervalIntegral hN (x - y), Complex.real_smul]

/-- **General real-line approximate identity in `L¹(ℝ; ℂ)`:**
if `K : ℝ → ℝ` is continuous and integrable with `∫ K = 1`, then the rescaled convolution
`x ↦ ∫ y, (ε⁻¹ * K ((x - y) / ε)) • f y` converges to `f` in `L¹` (`eLpNorm · 1 volume → 0`)
as `ε → 0⁺` for every `f ∈ L¹(ℝ; ℂ)`. -/
theorem tendsto_eLpNorm_approxIdentity_sub {K : ℝ → ℝ} (hKc : Continuous K)
    (hK : Integrable K volume) (hK_int : ∫ t, K t ∂volume = 1)
    {f : ℝ → ℂ} (hf : Integrable f volume) :
    Tendsto (fun ε : ℝ => eLpNorm
        (fun x : ℝ => f x - ∫ y : ℝ, (ε⁻¹ * K ((x - y) / ε)) • f y ∂volume) 1 volume)
      (𝓝[>] 0) (𝓝 0) := by
  let f' : ℝ → ℂ := hf.aestronglyMeasurable.mk f
  have hfa : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hfm : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfi : Integrable f' volume := hf.congr hfa
  have hKm : Measurable K := hKc.measurable
  have hbound_ε : ∀ ε : ℝ, 0 < ε →
      eLpNorm (fun x : ℝ => f x - ∫ y : ℝ, (ε⁻¹ * K ((x - y) / ε)) • f y ∂volume) 1 volume ≤
        ∫⁻ u, ‖K u‖ₑ * eLpNorm (fun x => f' (x - ε * u) - f' x) 1 volume ∂volume := by
    intro ε hε
    have hcongr_conv : ∀ x : ℝ,
        (∫ y : ℝ, (ε⁻¹ * K ((x - y) / ε)) • f y ∂volume) =
          ∫ u : ℝ, K u • f' (x - ε * u) ∂volume := by
      intro x
      have h1 : (∫ y : ℝ, (ε⁻¹ * K ((x - y) / ε)) • f y ∂volume) =
          ∫ y : ℝ, (ε⁻¹ * K ((x - y) / ε)) • f' y ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [hfa] with y hy
        rw [hy]
      rw [h1]
      have h2 := MeasureTheory.integral_sub_left_eq_self
        (fun z => (ε⁻¹ * K (z / ε)) • f' (x - z)) volume x
      simp only [sub_sub_cancel] at h2
      rw [h2]
      have h3 : (fun z : ℝ => (ε⁻¹ * K (z / ε)) • f' (x - z)) =
          fun z : ℝ => ε⁻¹ • (K (z * ε⁻¹) • f' (x - ε * (z * ε⁻¹))) := by
        funext z
        rw [div_eq_mul_inv, smul_smul, mul_comm z ε⁻¹, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
      rw [h3, integral_smul, Measure.integral_comp_mul_right
        (g := fun u => K u • f' (x - ε * u)) ε⁻¹, inv_inv, abs_of_pos hε, smul_smul,
        inv_mul_cancel₀ hε.ne', one_smul]
    have hprod_int : Integrable (fun p : ℝ × ℝ => K p.1 • f' (p.2 - ε * p.1))
        (volume.prod volume) := by
      have hm : Measurable (fun p : ℝ × ℝ => K p.1 • f' (p.2 - ε * p.1)) := by fun_prop
      refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun u => ?_, ?_⟩
      · simpa only [sub_eq_add_neg] using (hfi.comp_add_right (-(ε * u))).fun_smul (K u)
      · have hi : ∀ u : ℝ, ∫ x : ℝ, ‖K u • f' (x - ε * u)‖ ∂volume = ‖K u‖ * ∫ x, ‖f' x‖ ∂volume := by
          intro u
          simp only [norm_smul, integral_const_mul, sub_eq_add_neg]
          rw [integral_add_right_eq_self (fun x => ‖f' x‖)]
        simp_rw [hi]
        exact hK.norm.mul_const _
    have hae_int : ∀ᵐ x ∂volume, Integrable (fun u : ℝ => K u • f' (x - ε * u)) volume :=
      hprod_int.prod_left_ae
    have hconv_meas : AEStronglyMeasurable (fun x : ℝ => ∫ u : ℝ, K u • f' (x - ε * u) ∂volume)
        volume := by
      have hm : Measurable (fun p : ℝ × ℝ => K p.2 • f' (p.1 - ε * p.2)) := by fun_prop
      exact hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    have hcongr_norm :
        eLpNorm (fun x : ℝ => f x - ∫ y : ℝ, (ε⁻¹ * K ((x - y) / ε)) • f y ∂volume) 1 volume =
          eLpNorm (f' - fun x : ℝ => ∫ u : ℝ, K u • f' (x - ε * u) ∂volume) 1 volume := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [hfa] with x hx
      simp only [Pi.sub_apply]
      rw [hx, hcongr_conv x]
    rw [hcongr_norm, eLpNorm_one_eq_lintegral_enorm (hfm.aestronglyMeasurable.sub hconv_meas)]
    have hgm : Measurable (fun p : ℝ × ℝ => ‖K p.2 • (f' (p.1 - ε * p.2) - f' p.1)‖ₑ) := by
      fun_prop
    calc
      ∫⁻ x, ‖(f' - fun x => ∫ u, K u • f' (x - ε * u) ∂volume) x‖ₑ ∂volume
        ≤ ∫⁻ x, ∫⁻ u, ‖K u • (f' (x - ε * u) - f' x)‖ₑ ∂volume ∂volume := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae_int] with x hx
          simp only [Pi.sub_apply]
          have hsub : f' x - ∫ u, K u • f' (x - ε * u) ∂volume =
              -(∫ u, K u • (f' (x - ε * u) - f' x) ∂volume) := by
            simp_rw [smul_sub]
            rw [integral_sub hx (hK.smul_const (f' x)), integral_smul_const, hK_int, one_smul,
              neg_sub]
          rw [hsub, enorm_neg]
          exact enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ u, ∫⁻ x, ‖K u • (f' (x - ε * u) - f' x)‖ₑ ∂volume ∂volume :=
        lintegral_lintegral_swap hgm.aemeasurable
      _ = ∫⁻ u, ‖K u‖ₑ * eLpNorm (fun x => f' (x - ε * u) - f' x) 1 volume ∂volume := by
        refine lintegral_congr fun u => ?_
        have hmu : Measurable (fun x : ℝ => f' (x - ε * u) - f' x) := by fun_prop
        simp only [enorm_smul, eLpNorm_one_eq_lintegral_enorm hmu.aestronglyMeasurable]
        exact lintegral_const_mul _ hmu.enorm
  have htr : Tendsto (fun t : ℝ => eLpNorm (fun x => f' (x - t) - f' x) 1 volume) (𝓝 0) (𝓝 0) := by
    have h1 := PNP.VetterliKovacevicBIBOConvolutionCore.tendsto_eLpNorm_translate_sub hfi
    have hneg0 : Tendsto (fun t : ℝ => -t) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [neg_zero] using continuous_neg.tendsto (0 : ℝ)
    have hcomp := h1.comp hneg0
    simpa only [Function.comp_def, ← sub_eq_add_neg] using hcomp
  have hbound_tr : ∀ t : ℝ,
      eLpNorm (fun x => f' (x - t) - f' x) 1 volume ≤ eLpNorm f' 1 volume + eLpNorm f' 1 volume := by
    intro t
    have hmp : MeasurePreserving (fun x : ℝ => x - t) volume volume := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-t)
    have hft : eLpNorm (f' ∘ fun x => x - t) 1 volume = eLpNorm f' 1 volume :=
      eLpNorm_comp_measurePreserving hfi.aestronglyMeasurable hmp
    calc
      eLpNorm (fun x => f' (x - t) - f' x) 1 volume
        ≤ eLpNorm (f' ∘ fun x => x - t) 1 volume + eLpNorm f' 1 volume := eLpNorm_sub_le le_rfl
      _ = eLpNorm f' 1 volume + eLpNorm f' 1 volume := by rw [hft]
  let dom : ℝ → ℝ≥0∞ := fun u => ‖K u‖ₑ * (eLpNorm f' 1 volume + eLpNorm f' 1 volume)
  have hdom_fin : ∫⁻ u, dom u ∂volume ≠ ∞ := by
    apply ne_of_lt
    rw [lintegral_mul_const _ hKm.enorm]
    exact ENNReal.mul_lt_top hK.hasFiniteIntegral
      (ENNReal.add_lt_top.mpr ⟨(memLp_one_iff_integrable.mpr hfi).eLpNorm_lt_top,
        (memLp_one_iff_integrable.mpr hfi).eLpNorm_lt_top⟩)
  have hmeas_ε : ∀ ε : ℝ,
      Measurable (fun u : ℝ => ‖K u‖ₑ * eLpNorm (fun x => f' (x - ε * u) - f' x) 1 volume) := by
    intro ε
    have h1 : Measurable (fun p : ℝ × ℝ => f' (p.2 - ε * p.1) - f' p.2) := by fun_prop
    have h2 : ∀ u : ℝ, Measurable (fun x : ℝ => f' (x - ε * u) - f' x) := fun u => by fun_prop
    simp_rw [eLpNorm_one_eq_lintegral_enorm (h2 _).aestronglyMeasurable]
    exact hKm.enorm.mul h1.enorm.lintegral_prod_right'
  have hlim_u : ∀ u : ℝ,
      Tendsto (fun ε : ℝ => ‖K u‖ₑ * eLpNorm (fun x => f' (x - ε * u) - f' x) 1 volume)
        (𝓝[>] 0) (𝓝 0) := by
    intro u
    have h0 : Tendsto (fun ε : ℝ => ε * u) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ => ε * u) := continuous_id.mul continuous_const
      simpa only [zero_mul] using (hc.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
    simpa only [mul_zero, Function.comp_def] using
      ENNReal.Tendsto.const_mul (htr.comp h0) (Or.inr (by finiteness))
  have hdct : Tendsto (fun ε : ℝ => ∫⁻ u, ‖K u‖ₑ * eLpNorm (fun x => f' (x - ε * u) - f' x) 1 volume)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [lintegral_zero] using
      tendsto_lintegral_filter_of_dominated_convergence (μ := volume) (f := fun _ => 0) dom
        (Eventually.of_forall hmeas_ε)
        (Eventually.of_forall fun ε => Eventually.of_forall fun u =>
          mul_le_mul_right (hbound_tr (ε * u)) ‖K u‖ₑ)
        hdom_fin (Eventually.of_forall hlim_u)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdct
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hbound_ε ε hε

/-- **Exact discharge of open `atlas-lean` Theorem 3 (`tendsto_eLpNorm_sub_fejerMean`)**
(`https://github.com/facebookresearch/atlas-lean`, commit
`42536a26a6760a69ccd3c33ca720c444557c434a`,
`WantedExt/Analysis/Fourier/ApproximateIdentityRealWanted.lean#L42-L46`):
for every `f ∈ L¹(ℝ; ℂ)`, the real-line Fejér means
`σ_N(x) = (1 / 2π) ∫_{-N}^{N} (1 - |ξ / N|)⁺ f̂(ξ) e^{i x ξ} dξ` converge to `f` in `L¹(ℝ)` as
`N → ∞`. -/
theorem tendsto_eLpNorm_sub_fejerMean {f : ℝ → ℂ} (hf : Integrable f) :
    Tendsto (fun N : ℝ => eLpNorm (fun x : ℝ => f x - (1 / (2 * Real.pi) : ℂ) *
        ∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
          (∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y) * Complex.exp (x * ξ * Complex.I))
        1 volume) atTop (𝓝 0) := by
  have happrox := tendsto_eLpNorm_approxIdentity_sub continuous_fejerKernel integrable_fejerKernel
    integral_fejerKernel hf
  have hinv : Tendsto (fun N : ℝ => N⁻¹) atTop (𝓝[>] (0 : ℝ)) := tendsto_inv_atTop_nhdsGT_zero
  have hcomp := happrox.comp hinv
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  dsimp only [Function.comp_def]
  congr 1
  funext x
  congr 1
  rw [show (1 / (2 * Real.pi) : ℂ) * ∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
      (∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y) * Complex.exp (x * ξ * Complex.I) =
      fejerMean N f x from rfl]
  rw [fejerMean_eq_convolution hf hN x]
  congr 1
  funext y
  rw [inv_inv, div_inv_eq_mul, mul_comm (x - y) N]

end ApproximateIdentityAndFejerMean

/-! ## Section 3: Katznelson '04 `L¹(ℝ)` Uniqueness, Riemann–Lebesgue, & Inversion -/

section KatznelsonFourierTheory

/-- Basic bound `‖realFourier f ξ‖ ≤ ∫ y, ‖f y‖ ∂volume` for every `ξ : ℝ`. -/
theorem norm_realFourier_le {f : ℝ → ℂ} (ξ : ℝ) :
    ‖realFourier f ξ‖ ≤ ∫ y : ℝ, ‖f y‖ ∂volume := by
  unfold realFourier
  calc
    ‖∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y ∂volume‖
      ≤ ∫ y : ℝ, ‖Complex.exp (-(y * ξ * Complex.I)) * f y‖ ∂volume :=
        norm_integral_le_integral_norm _
    _ = ∫ y : ℝ, ‖f y‖ ∂volume := by
      congr 1
      funext y
      have heq : -(y * ξ * Complex.I) = -(((y * ξ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [norm_mul, heq, norm_exp_neg_mul_I, one_mul]

/-- Continuity of `realFourier f` on `ℝ` for every `f ∈ L¹(ℝ; ℂ)`. -/
theorem continuous_realFourier {f : ℝ → ℂ} (hf : Integrable f volume) :
    Continuous (realFourier f) := by
  refine continuous_of_dominated (bound := fun y => ‖f y‖) ?_ ?_ hf.norm ?_
  · intro ξ
    have hm : Measurable (fun y : ℝ => Complex.exp (-(y * ξ * Complex.I))) := by fun_prop
    exact hm.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · intro ξ
    refine Eventually.of_forall fun y => ?_
    have heq : -(y * ξ * Complex.I) = -(((y * ξ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [norm_mul, heq, norm_exp_neg_mul_I, one_mul]
  · refine Eventually.of_forall fun y => ?_
    fun_prop

/-- **Katznelson '04 Theorem VI.1.12 (Uniqueness of the `L¹(ℝ)` Fourier transform):**
if `f ∈ L¹(ℝ; ℂ)` satisfies `realFourier f ξ = 0` for all `ξ : ℝ`, then `f =ᵐ[volume] 0`. -/
theorem realFourier_injective_ae {f : ℝ → ℂ} (hf : Integrable f volume)
    (hzero : ∀ ξ : ℝ, realFourier f ξ = 0) : f =ᵐ[volume] 0 := by
  have hlim := tendsto_eLpNorm_sub_fejerMean hf
  have hconst : (fun N : ℝ => eLpNorm (fun x : ℝ => f x - (1 / (2 * Real.pi) : ℂ) *
      ∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
        (∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y) * Complex.exp (x * ξ * Complex.I))
      1 volume) = fun _ => eLpNorm f 1 volume := by
    funext N
    have h0 : ∀ ξ : ℝ, (∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y) = 0 := hzero
    simp only [h0, mul_zero, zero_mul, intervalIntegral.integral_zero, sub_zero]
  rw [hconst] at hlim
  have heq0 : eLpNorm f 1 volume = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable,
    lintegral_eq_zero_iff' hf.aestronglyMeasurable.enorm] at heq0
  filter_upwards [heq0] with x hx
  exact enorm_eq_zero.mp hx

/-- **Translation law for `realFourier`:**
`realFourier (fun x => f (x - a)) ξ = exp (-i a ξ) * realFourier f ξ`. -/
theorem realFourier_translate (f : ℝ → ℂ) (a ξ : ℝ) :
    realFourier (fun x => f (x - a)) ξ = Complex.exp (-(a * ξ * Complex.I)) * realFourier f ξ := by
  unfold realFourier
  rw [← integral_const_mul]
  have hchg := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun y : ℝ => Complex.exp (-(y * ξ * Complex.I)) * f (y - a)) a
  rw [← hchg]
  congr 1
  funext y
  rw [add_sub_cancel_right, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **Modulation law for `realFourier`:**
`realFourier (fun x => exp (i x ξ₀) * f x) ξ = realFourier f (ξ - ξ₀)`. -/
theorem realFourier_modulate (f : ℝ → ℂ) (ξ₀ ξ : ℝ) :
    realFourier (fun x => Complex.exp (x * ξ₀ * Complex.I) * f x) ξ = realFourier f (ξ - ξ₀) := by
  unfold realFourier
  congr 1
  funext y
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **Riemann–Lebesgue Lemma on `ℝ` (`Katznelson '04`, Theorem VI.1.7):**
for every `f ∈ L¹(ℝ; ℂ)`, `realFourier f ξ → 0` as `|ξ| → ∞` (along `cocompact ℝ`). -/
theorem riemann_lebesgue_real {f : ℝ → ℂ} (hf : Integrable f volume) :
    Tendsto (realFourier f) (cocompact ℝ) (𝓝 0) := by
  have hbound : ∀ ξ : ℝ, ξ ≠ 0 →
      ‖realFourier f ξ‖ ≤ (1 / 2) * ∫ y : ℝ, ‖f (y + Real.pi / ξ) - f y‖ ∂volume := by
    intro ξ hξ
    have htr := realFourier_translate f (-(Real.pi / ξ)) ξ
    have hexp_neg : Complex.exp (-(((-(Real.pi / ξ) : ℝ) : ℂ) * ξ * Complex.I)) = -1 := by
      have harg : -(((-(Real.pi / ξ) : ℝ) : ℂ) * ξ * Complex.I) = Real.pi * Complex.I := by
        have hξc : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
        push_cast
        field_simp
      rw [harg, Complex.exp_pi_mul_I]
    rw [hexp_neg, neg_one_mul] at htr
    have h2 : (2 : ℂ) * realFourier f ξ =
        ∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * (f y - f (y + Real.pi / ξ)) ∂volume := by
      have hsub_eq : realFourier f ξ - realFourier (fun x => f (x + Real.pi / ξ)) ξ =
          (2 : ℂ) * realFourier f ξ := by
        have htr' : realFourier (fun x => f (x + Real.pi / ξ)) ξ = -realFourier f ξ := by
          simpa only [sub_neg_eq_add] using htr
        rw [htr']
        ring
      rw [← hsub_eq]
      unfold realFourier
      rw [← integral_sub (integrable_exp_mul hf ξ) (integrable_exp_mul (hf.comp_add_right _) ξ)]
      congr 1; funext y; ring
    have hn : 2 * ‖realFourier f ξ‖ ≤ ∫ y : ℝ, ‖f (y + Real.pi / ξ) - f y‖ ∂volume := by
      have hlhs : 2 * ‖realFourier f ξ‖ = ‖(2 : ℂ) * realFourier f ξ‖ := by
        rw [norm_mul, Complex.norm_ofNat]
      rw [hlhs, h2]
      calc
        ‖∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * (f y - f (y + Real.pi / ξ)) ∂volume‖
          ≤ ∫ y : ℝ, ‖Complex.exp (-(y * ξ * Complex.I)) * (f y - f (y + Real.pi / ξ))‖ ∂volume :=
            norm_integral_le_integral_norm _
        _ = ∫ y : ℝ, ‖f (y + Real.pi / ξ) - f y‖ ∂volume := by
          congr 1; funext y
          have heq : -(y * ξ * Complex.I) = -(((y * ξ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
          rw [norm_mul, heq, norm_exp_neg_mul_I, one_mul, norm_sub_rev]
    linarith
  have hpi_lim : Tendsto (fun ξ : ℝ => Real.pi / ξ) (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    constructor
    · simpa only [mul_zero, div_eq_mul_inv] using (tendsto_inv_atBot_zero.const_mul Real.pi)
    · simpa only [mul_zero, div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul Real.pi)
  have htr_lim :=
    (PNP.VetterliKovacevicBIBOConvolutionCore.tendsto_integral_norm_translate_sub hf).comp hpi_lim
  have hhalf_lim : Tendsto (fun ξ : ℝ => (1 / 2) * ∫ y : ℝ, ‖f (y + Real.pi / ξ) - f y‖ ∂volume)
      (cocompact ℝ) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using htr_lim.const_mul (1 / 2 : ℝ)
  refine squeeze_zero_norm' ?_ hhalf_lim
  have hne0 : ∀ᶠ ξ : ℝ in cocompact ℝ, ξ ≠ 0 := by
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
    exact ⟨by filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx; exact hx.ne,
      by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact hx.ne'⟩
  filter_upwards [hne0] with ξ hξ
  exact hbound ξ hξ

/-- **`L¹(ℝ)` Convolution Theorem (`realFourier_convolution`):**
for `f, g ∈ L¹(ℝ; ℂ)`, `f * g ∈ L¹(ℝ; ℂ)` with `∫ ‖f * g‖ ≤ (∫ ‖f‖) * (∫ ‖g‖)` and
`realFourier (fun x => ∫ y, f y * g (x - y)) ξ = realFourier f ξ * realFourier g ξ`. -/
theorem realFourier_convolution {f g : ℝ → ℂ} (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun x : ℝ => ∫ y : ℝ, f y * g (x - y) ∂volume) volume ∧
      (∫ x : ℝ, ‖∫ y : ℝ, f y * g (x - y) ∂volume‖ ∂volume ≤
        (∫ y : ℝ, ‖f y‖ ∂volume) * (∫ y : ℝ, ‖g y‖ ∂volume)) ∧
      (∀ ξ : ℝ, realFourier (fun x => ∫ y, f y * g (x - y) ∂volume) ξ =
        realFourier f ξ * realFourier g ξ) := by
  have hprod : Integrable (fun p : ℝ × ℝ => f p.1 * g (p.2 - p.1)) (volume.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1 * g (p.2 - p.1)) (volume.prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1) (volume.prod volume) :=
        hf.aestronglyMeasurable.comp_fst
      have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 - p.1))
          (volume.prod volume) (volume.prod volume) := by
        refine ⟨by fun_prop, ?_⟩
        ext s hs
        rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply hs,
          Measure.prod_apply (hs.preimage (by fun_prop))]
        refine lintegral_congr fun a => ?_
        have hpre : Prod.mk a ⁻¹' ((fun p : ℝ × ℝ => (p.1, p.2 - p.1)) ⁻¹' s) =
            (fun b => b - a) ⁻¹' (Prod.mk a ⁻¹' s) := rfl
        rw [hpre]
        have hshear : MeasurePreserving (fun b : ℝ => b - a) volume volume := by
          simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-a)
        exact hshear.measure_preimage (hs.preimage (measurable_prodMk_left)).nullMeasurableSet
      have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => g (p.2 - p.1)) (volume.prod volume) :=
        (hg.aestronglyMeasurable.comp_snd).comp_measurePreserving hmp
      exact h1.mul h2
    refine (integrable_prod_iff hm).mpr ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · exact (hg.comp_sub_right y).const_mul (f y)
    · have hi : ∀ y : ℝ, ∫ x : ℝ, ‖f y * g (x - y)‖ ∂volume = ‖f y‖ * ∫ x, ‖g x‖ ∂volume := by
        intro y
        simp only [norm_mul, integral_const_mul]
        rw [integral_sub_right_eq_self (fun x => ‖g x‖) y]
      simp_rw [hi]
      exact hf.norm.mul_const _
  have hconv_int : Integrable (fun x : ℝ => ∫ y : ℝ, f y * g (x - y) ∂volume) volume :=
    hprod.integral_prod_right
  have hnorm_bnd : ∫ x : ℝ, ‖∫ y : ℝ, f y * g (x - y) ∂volume‖ ∂volume ≤
      (∫ y : ℝ, ‖f y‖ ∂volume) * (∫ y : ℝ, ‖g y‖ ∂volume) := by
    have hswap : ∫ x : ℝ, ∫ y : ℝ, ‖f y * g (x - y)‖ ∂volume ∂volume =
        (∫ y : ℝ, ‖f y‖ ∂volume) * (∫ y : ℝ, ‖g y‖ ∂volume) := by
      rw [integral_integral_swap hprod.swap.norm]
      have hi : ∀ y : ℝ, ∫ x : ℝ, ‖f y * g (x - y)‖ ∂volume = ‖f y‖ * ∫ x, ‖g x‖ ∂volume := by
        intro y
        simp only [norm_mul, integral_const_mul]
        rw [integral_sub_right_eq_self (fun x => ‖g x‖) y]
      simp_rw [hi, integral_mul_const]
    rw [← hswap]
    refine integral_mono hconv_int.norm hprod.swap.norm.integral_prod_left fun x => ?_
    exact norm_integral_le_integral_norm _
  refine ⟨hconv_int, hnorm_bnd, fun ξ => ?_⟩
  unfold realFourier
  have hprod_exp : Integrable (fun p : ℝ × ℝ =>
      Complex.exp (-(p.1 * ξ * Complex.I)) * (f p.2 * g (p.1 - p.2))) (volume.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        Complex.exp (-(p.1 * ξ * Complex.I)) * (f p.2 * g (p.1 - p.2))) (volume.prod volume) :=
      (by fun_prop : Measurable _).aestronglyMeasurable.mul hprod.swap.aestronglyMeasurable
    refine hprod.swap.norm.mono' hm (Eventually.of_forall fun p => ?_)
    have heq : -(p.1 * ξ * Complex.I) = -(((p.1 * ξ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [norm_mul, heq, norm_exp_neg_mul_I, one_mul]
    exact le_rfl
  have hlhs : (∫ x : ℝ, Complex.exp (-(x * ξ * Complex.I)) * ∫ y : ℝ, f y * g (x - y) ∂volume) =
      ∫ x : ℝ, ∫ y : ℝ, Complex.exp (-(x * ξ * Complex.I)) * (f y * g (x - y)) ∂volume := by
    congr 1; funext x; rw [← integral_const_mul]
  rw [hlhs, integral_integral_swap hprod_exp]
  have hinner : ∀ y : ℝ,
      (∫ x : ℝ, Complex.exp (-(x * ξ * Complex.I)) * (f y * g (x - y)) ∂volume) =
        (Complex.exp (-(y * ξ * Complex.I)) * f y) *
          (∫ z : ℝ, Complex.exp (-(z * ξ * Complex.I)) * g z ∂volume) := by
    intro y
    rw [← integral_const_mul]
    have hchg := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun z : ℝ => Complex.exp (-((z + y) * ξ * Complex.I)) * (f y * g z)) (-y)
    have hsimp : (fun x : ℝ => Complex.exp (-(x * ξ * Complex.I)) * (f y * g (x - y))) =
        fun z : ℝ => Complex.exp (-(((z + -y : ℝ) + y) * ξ * Complex.I)) * (f y * g (z + -y)) := by
      funext x; simp [sub_eq_add_neg]
    rw [hsimp, hchg]
    congr 1; funext z
    rw [show (Complex.exp (-(y * ξ * Complex.I)) * f y) *
        (Complex.exp (-(z * ξ * Complex.I)) * g z) =
        (Complex.exp (-(y * ξ * Complex.I)) * Complex.exp (-(z * ξ * Complex.I))) *
          (f y * g z) by ring, ← Complex.exp_add]
    congr 2; ring
  simp_rw [hinner, integral_mul_const]

/-- **Katznelson '04 Pointwise Fourier Inversion (`realFourier_inversion_of_continuous`):**
if `f : ℝ → ℂ` is continuous and integrable and its Fourier transform `realFourier f` is also
integrable, then `f x = (1 / 2π) ∫ ξ, realFourier f ξ * exp (i x ξ) ∂volume` for every `x : ℝ`. -/
theorem realFourier_inversion_of_continuous {f : ℝ → ℂ} (hfc : Continuous f)
    (hf : Integrable f volume) (hfh : Integrable (realFourier f) volume) (x : ℝ) :
    f x = (1 / (2 * Real.pi) : ℂ) *
      ∫ ξ : ℝ, realFourier f ξ * Complex.exp (x * ξ * Complex.I) ∂volume := by
  have hrel : ∀ w : ℝ, 𝓕 f w = realFourier f (2 * Real.pi * w) := by
    intro w
    rw [Real.fourier_real_eq_integral_exp_smul]
    unfold realFourier
    congr 1; funext y
    simp only [smul_eq_mul]
    congr 2; push_cast; ring
  have hF_int : Integrable (𝓕 f) volume := by
    have heq : 𝓕 f = fun w => realFourier f (2 * Real.pi * w) := funext hrel
    rw [heq]
    exact hfh.comp_mul_left' (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  have hinv := congrFun (hfc.fourierInv_fourier_eq hf hF_int) x
  rw [Real.fourierInv_eq'] at hinv
  have hrew : (fun w : ℝ => Complex.exp (↑(2 * Real.pi * inner ℝ w x) * Complex.I) • 𝓕 f w) =
      fun w : ℝ => realFourier f (2 * Real.pi * w) *
        Complex.exp (↑x * ↑(2 * Real.pi * w) * Complex.I) := by
    funext w
    rw [hrel w, smul_eq_mul, mul_comm]
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  rw [hrew] at hinv
  have hchg := Measure.integral_comp_mul_left
    (g := fun ξ : ℝ => realFourier f ξ * Complex.exp (↑x * ↑ξ * Complex.I)) (2 * Real.pi)
  rw [hchg] at hinv
  rw [← hinv, abs_inv, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity), Complex.real_smul]
  push_cast
  ring

/-- Exact Fourier transform of the scaled Fejér kernel `N * fejerKernel (N * t)`:
`realFourier (fun t => ((N * fejerKernel (N * t) : ℝ) : ℂ)) ξ = ((max (1 - |ξ / N|) 0 : ℝ) : ℂ)`. -/
theorem realFourier_scaled_fejerKernel {N : ℝ} (hN : 0 < N) (ξ : ℝ) :
    realFourier (fun t : ℝ => ((N * fejerKernel (N * t) : ℝ) : ℂ)) ξ =
      ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) := by
  let triN : ℝ → ℂ := fun ω => ((max (1 - |ω / N|) 0 : ℝ) : ℂ)
  have htriN_cont : Continuous triN :=
    Complex.continuous_ofReal.comp ((continuous_const.sub
      (continuous_abs.comp (continuous_id.div_const N))).max continuous_const)
  have htriN_int : Integrable triN volume := by
    refine Continuous.integrable_of_hasCompactSupport htriN_cont ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -N) (b := N)) ?_
    intro ω hω
    by_contra hnot
    apply hω
    have habs : 1 < |ω / N| := by
      rw [abs_div, abs_of_pos hN, one_lt_div hN]
      rw [mem_Icc, not_and_or] at hnot
      rcases hnot with h | h
      · rw [lt_abs]; right; linarith
      · rw [lt_abs]; left; linarith
    simp [triN, max_eq_right (by linarith : 1 - |ω / N| ≤ 0)]
  have hhat_triN : ∀ t : ℝ, realFourier triN t =
      ((2 * Real.pi * N * fejerKernel (N * t) : ℝ) : ℂ) := by
    intro t
    unfold realFourier
    have hsupp : ∀ ω : ℝ, ω ∉ Ioc (-N) N →
        Complex.exp (-(ω * t * Complex.I)) * triN ω = 0 := by
      intro ω hω
      have hle : 1 - |ω / N| ≤ 0 := by
        rw [abs_div, abs_of_pos hN, sub_nonpos, one_le_div hN]
        rw [mem_Ioc, not_and_or] at hω
        rcases hω with h | h
        · exact le_trans (by linarith : N ≤ -ω) (neg_le_abs ω)
        · exact le_trans (by linarith : N ≤ ω) (le_abs_self ω)
      simp [triN, max_eq_right hle]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      ← intervalIntegral.integral_of_le (by linarith : -N ≤ N)]
    have hs := scaled_fejerKernel_eq_intervalIntegral hN (-t)
    rw [mul_neg, fejerKernel_neg] at hs
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
    have hmul : ((2 * Real.pi * N * fejerKernel (N * t) : ℝ) : ℂ) =
        ∫ ω in -N..N, ((max (1 - |ω / N|) 0 : ℝ) : ℂ) *
          Complex.exp (((-t) * ω : ℝ) * Complex.I) := by
      have h1 : ((2 * Real.pi * N * fejerKernel (N * t) : ℝ) : ℂ) =
          (2 * Real.pi : ℂ) * ((N * fejerKernel (N * t) : ℝ) : ℂ) := by push_cast; ring
      rw [h1, hs, ← mul_assoc, mul_one_div_cancel h2pi, one_mul]
    rw [hmul]
    refine intervalIntegral.integral_congr fun ω _ => ?_
    dsimp only [triN]
    rw [mul_comm]
    congr 2; push_cast; ring
  have hhat_int : Integrable (realFourier triN) volume := by
    have heq : realFourier triN = fun t => ((2 * Real.pi * N * fejerKernel (N * t) : ℝ) : ℂ) :=
      funext hhat_triN
    rw [heq]
    exact ((integrable_fejerKernel.comp_mul_left' hN.ne').const_mul (2 * Real.pi * N)).ofReal
  have hinv := realFourier_inversion_of_continuous htriN_cont htriN_int hhat_int (-ξ)
  have htriN_neg : triN (-ξ) = triN ξ := by simp [triN, neg_div, abs_neg]
  rw [htriN_neg] at hinv
  simp_rw [hhat_triN] at hinv
  change realFourier (fun t : ℝ => ((N * fejerKernel (N * t) : ℝ) : ℂ)) ξ = triN ξ
  rw [hinv]
  unfold realFourier
  rw [← integral_const_mul]
  congr 1; funext t
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  have hexp : Complex.exp (-(t * ξ * Complex.I)) = Complex.exp (↑(-ξ) * ↑t * Complex.I) := by
    congr 1; push_cast; ring
  rw [hexp]
  push_cast
  field_simp

end KatznelsonFourierTheory

/-! ## Section 4: Wiener '32 `L¹(ℝ)` Translate-Span & Bounded-Signal Tauberian Theorem -/

section WienerTauberian

/-- Canonical embedding `toL1 hf` of an integrable `f : ℝ → ℂ` into `Lp ℂ 1 (volume : Measure ℝ)`. -/
def toL1 {f : ℝ → ℂ} (hf : Integrable f volume) : Lp ℂ 1 (volume : Measure ℝ) :=
  (memLp_one_iff_integrable.mpr hf).toLp f

private lemma toL1_congr_ae {f g : ℝ → ℂ} (hf : Integrable f volume) (hg : Integrable g volume)
    (h : f =ᵐ[volume] g) : toL1 hf = toL1 hg := by
  unfold toL1
  apply Lp.ext
  filter_upwards [(memLp_one_iff_integrable.mpr hf).coeFn_toLp,
    (memLp_one_iff_integrable.mpr hg).coeFn_toLp, h] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]

private lemma toL1_finsetSum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i : ι, Integrable (F i) volume) :
    toL1 (integrable_finsetSum s fun i _ => hF i) = ∑ i ∈ s, toL1 (hF i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Lp.ext
    filter_upwards [(memLp_one_iff_integrable.mpr (integrable_finsetSum ∅ fun i _ => hF i)).coeFn_toLp,
      Lp.coeFn_zero ℂ 1 (volume : Measure ℝ)] with x hx1 hx2
    change (memLp_one_iff_integrable.mpr (integrable_finsetSum ∅ fun i _ => hF i)).toLp
      (fun a => ∑ i ∈ (∅ : Finset ι), F i a) x = _
    rw [hx1, hx2]; simp
  | insert a s ha ih =>
    have hsum_int : Integrable (fun x => ∑ i ∈ s, F i x) volume :=
      integrable_finsetSum s fun i _ => hF i
    have h1 := toL1_congr_ae (integrable_finsetSum (insert a s) fun i _ => hF i)
      ((hF a).add hsum_int) (Eventually.of_forall fun x => by simp [Finset.sum_insert ha])
    rw [h1, Finset.sum_insert ha, ← ih]
    unfold toL1
    exact MemLp.toLp_add _ _

/-- Norm of `toL1 hf` equals `∫ x, ‖f x‖ ∂volume`. -/
theorem norm_toL1 {f : ℝ → ℂ} (hf : Integrable f volume) :
    ‖toL1 hf‖ = ∫ x : ℝ, ‖f x‖ ∂volume := by
  unfold toL1
  rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable]
  exact hf.aestronglyMeasurable

/-- The `ℂ`-linear span of all translates `{x ↦ f (x - a) : a ∈ ℝ}` of `f ∈ L¹(ℝ; ℂ)` inside
`Lp ℂ 1 (volume : Measure ℝ)`. -/
def translateSpan {f : ℝ → ℂ} (hf : Integrable f volume) :
    Submodule ℂ (Lp ℂ 1 (volume : Measure ℝ)) :=
  Submodule.span ℂ { G : Lp ℂ 1 (volume : Measure ℝ) |
    ∃ a : ℝ, G = DomAddAct.mk (-a) +ᵥ toL1 hf }

/-- Continuous `ℂ`-linear evaluation of the Fourier transform at frequency `ξ` on `Lp ℂ 1 volume`. -/
def fourierEvalCLM (ξ : ℝ) : Lp ℂ 1 (volume : Measure ℝ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun G => realFourier G ξ
      map_add' := fun G₁ G₂ => by
        unfold realFourier
        rw [← integral_add (integrable_exp_mul (lp_integrable G₁) ξ)
          (integrable_exp_mul (lp_integrable G₂) ξ)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add G₁ G₂] with y hy
        simp only [Pi.add_apply] at hy
        rw [hy, mul_add]
      map_smul' := fun c G => by
        simp only [RingHom.id_apply]
        unfold realFourier
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c G] with y hy
        simp only [Pi.smul_apply, smul_eq_mul] at hy
        rw [hy]; ring }
    1 (fun G => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      have h1 := norm_realFourier_le (f := (G : ℝ → ℂ)) ξ
      have hnorm : ∫ y : ℝ, ‖G y‖ ∂volume = ‖G‖ := by
        rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm,
          ← integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable G)]
        exact Lp.aestronglyMeasurable G
      rwa [← hnorm])

/-- `fourierEvalCLM ξ (toL1 hf) = realFourier f ξ`. -/
theorem fourierEvalCLM_toL1 {f : ℝ → ℂ} (hf : Integrable f volume) (ξ : ℝ) :
    fourierEvalCLM ξ (toL1 hf) = realFourier f ξ := by
  change realFourier (toL1 hf) ξ = realFourier f ξ
  unfold realFourier toL1
  refine integral_congr_ae ?_
  filter_upwards [(memLp_one_iff_integrable.mpr hf).coeFn_toLp] with y hy
  rw [hy]

private lemma translate_toL1 {f : ℝ → ℂ} (hf : Integrable f volume) (a : ℝ) :
    DomAddAct.mk (-a) +ᵥ toL1 hf = toL1 (hf.comp_sub_right a) := by
  unfold toL1
  rw [DomAddAct.mk_vadd_toLp]
  apply Lp.ext
  filter_upwards [((memLp_one_iff_integrable.mpr hf).comp_measurePreserving
      (measurePreserving_add_left volume (-a))).coeFn_toLp,
    (memLp_one_iff_integrable.mpr (hf.comp_sub_right a)).coeFn_toLp] with x hx1 hx2
  change ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving
      (measurePreserving_add_left volume (-a))).toLp (f ∘ fun x => -a + x) x = _
  rw [hx1, hx2]
  simp [sub_eq_add_neg, add_comm]

/-- **Wiener '32 Necessity (`wiener32_translate_span_dense_imp_fourier_ne_zero`):**
if the translates of `f ∈ L¹(ℝ; ℂ)` span a dense subspace of `L¹(ℝ; ℂ)`, then `f̂(ξ) ≠ 0` for
every `ξ ∈ ℝ`. -/
theorem wiener32_translate_span_dense_imp_fourier_ne_zero {f : ℝ → ℂ} (hf : Integrable f volume)
    (hdense : (translateSpan hf).topologicalClosure = ⊤) (ξ : ℝ) :
    realFourier f ξ ≠ 0 := by
  intro hzero
  have hvan_gen : ∀ G ∈ ({ G : Lp ℂ 1 (volume : Measure ℝ) |
      ∃ a : ℝ, G = DomAddAct.mk (-a) +ᵥ toL1 hf }), fourierEvalCLM ξ G = 0 := by
    rintro G ⟨a, rfl⟩
    rw [translate_toL1 hf a, fourierEvalCLM_toL1, realFourier_translate, hzero, mul_zero]
  have hvan_span : ∀ G ∈ translateSpan hf, fourierEvalCLM ξ G = 0 := by
    intro G hG
    have hle : translateSpan hf ≤ LinearMap.ker (fourierEvalCLM ξ).toLinearMap :=
      Submodule.span_le.mpr fun x hx => hvan_gen x hx
    exact hle hG
  have hvan_clos : ∀ G ∈ (translateSpan hf).topologicalClosure, fourierEvalCLM ξ G = 0 := by
    intro G hG
    have hclosed : IsClosed { H : Lp ℂ 1 (volume : Measure ℝ) | fourierEvalCLM ξ H = 0 } :=
      isClosed_eq (fourierEvalCLM ξ).continuous continuous_const
    exact closure_minimal (fun x hx => hvan_span x hx) hclosed hG
  let g : ℝ → ℂ := fun x => Complex.exp (x * ξ * Complex.I) * (fejerKernel x : ℂ)
  have hg_cont : Continuous g :=
    (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp continuous_id).mul
      continuous_const).mul continuous_const)).mul
      (Complex.continuous_ofReal.comp continuous_fejerKernel)
  have hg_int : Integrable g volume := by
    refine integrable_fejerKernel.norm.mono' hg_cont.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    dsimp only [g]
    have heq : x * ξ * Complex.I = ((x * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, heq, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hmem : toL1 hg_int ∈ (translateSpan hf).topologicalClosure := by
    rw [hdense]; trivial
  have hg0 : realFourier g ξ = 0 := by
    rw [← fourierEvalCLM_toL1 hg_int ξ]
    exact hvan_clos _ hmem
  have hg1 : realFourier g ξ = 1 := by
    dsimp only [g]
    rw [realFourier_modulate, sub_self]
    unfold realFourier
    have hpt : (fun y : ℝ => Complex.exp (-(↑y * ↑(0 : ℝ) * Complex.I)) * (fejerKernel y : ℂ)) =
        fun y : ℝ => Complex.ofRealCLM (fejerKernel y) := by
      funext y; simp
    rw [hpt, Complex.ofRealCLM.integral_comp_comm integrable_fejerKernel, integral_fejerKernel]
    rfl
  rw [hg1] at hg0
  exact one_ne_zero hg0

/-- **Closed Ideal Property (`conv_mem_translateSpan_closure`):**
for any `f, g ∈ L¹(ℝ; ℂ)`, the `L¹` convolution `g * f` lies in `(translateSpan hf).topologicalClosure`. -/
theorem conv_mem_translateSpan_closure {f g : ℝ → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) :
    toL1 (realFourier_convolution hg hf).1 ∈ (translateSpan hf).topologicalClosure := by
  let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  let _ : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  let S : Submodule ℂ (Lp ℂ 1 (volume : Measure ℝ)) := (translateSpan hf).topologicalClosure
  let Φ : ℝ → Lp ℂ 1 (volume : Measure ℝ) := fun a => g a • (DomAddAct.mk (-a) +ᵥ toL1 hf)
  have hcont_tr : Continuous (fun a : ℝ => DomAddAct.mk (-a) +ᵥ toL1 hf) :=
    (DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const
  have hΦ_meas : AEStronglyMeasurable Φ volume :=
    hg.aestronglyMeasurable.smul hcont_tr.aestronglyMeasurable
  have hΦ_int : Integrable Φ volume := by
    refine (hg.norm.mul_const ‖toL1 hf‖).mono' hΦ_meas (Eventually.of_forall fun a => ?_)
    dsimp only [Φ]
    rw [norm_smul, translate_toL1 hf a, norm_toL1, norm_toL1,
      integral_sub_right_eq_self (fun x => ‖f x‖) a]
  have hint_eq : (∫ a : ℝ, Φ a ∂volume) = toL1 (realFourier_convolution hg hf).1 := by
    apply Lp.ext
    refine Lp.ae_eq_of_forall_setIntegral_eq _ _ one_ne_zero ENNReal.one_ne_top
      (fun _ _ _ => (lp_integrable _).integrableOn)
      (fun _ _ _ => (lp_integrable _).integrableOn)
      (fun A hAm _ => ?_)
    let Ψ : Lp ℂ 1 (volume : Measure ℝ) →L[ℂ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun G => ∫ x in A, G x ∂volume
          map_add' := fun G₁ G₂ => by
            rw [← integral_add (lp_integrable G₁).integrableOn (lp_integrable G₂).integrableOn]
            refine setIntegral_congr_ae hAm ?_
            filter_upwards [Lp.coeFn_add G₁ G₂] with x hx _
            exact hx
          map_smul' := fun c G => by
            simp only [RingHom.id_apply]
            rw [smul_eq_mul, ← integral_const_mul]
            refine setIntegral_congr_ae hAm ?_
            filter_upwards [Lp.coeFn_smul c G] with x hx _
            exact hx }
        1 (fun G => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
          have hnorm : ∫ x : ℝ, ‖G x‖ ∂volume = ‖G‖ := by
            rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm,
              ← integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable G)]
            exact Lp.aestronglyMeasurable G
          rw [← hnorm]
          calc
            ‖∫ x in A, G x ∂volume‖ ≤ ∫ x in A, ‖G x‖ ∂volume := norm_integral_le_integral_norm _
            _ ≤ ∫ x : ℝ, ‖G x‖ ∂volume :=
              setIntegral_le_integral (lp_integrable G).norm
                (Eventually.of_forall fun _ => norm_nonneg _))
    have hcomm : Ψ (∫ a : ℝ, Φ a ∂volume) = ∫ a : ℝ, Ψ (Φ a) ∂volume :=
      (Ψ.integral_comp_comm hΦ_int).symm
    change Ψ (∫ a : ℝ, Φ a ∂volume) = Ψ (toL1 (realFourier_convolution hg hf).1)
    rw [hcomm]
    have hlhs : ∀ a : ℝ, Ψ (Φ a) = ∫ x in A, g a * f (x - a) ∂volume := by
      intro a
      change ∫ x in A, (g a • (DomAddAct.mk (-a) +ᵥ toL1 hf)) x ∂volume = _
      rw [translate_toL1 hf a]
      refine setIntegral_congr_ae hAm ?_
      filter_upwards [Lp.coeFn_smul (g a) (toL1 (hf.comp_sub_right a)),
        (memLp_one_iff_integrable.mpr (hf.comp_sub_right a)).coeFn_toLp] with x hx1 hx2 _
      simp only [Pi.smul_apply, smul_eq_mul] at hx1
      rw [hx1]
      unfold toL1
      rw [hx2]
    simp_rw [hlhs]
    have hrhs : Ψ (toL1 (realFourier_convolution hg hf).1) =
        ∫ x in A, (∫ a : ℝ, g a * f (x - a) ∂volume) ∂volume := by
      change ∫ x in A, (toL1 (realFourier_convolution hg hf).1) x ∂volume = _
      refine setIntegral_congr_ae hAm ?_
      filter_upwards [(memLp_one_iff_integrable.mpr (realFourier_convolution hg hf).1).coeFn_toLp]
        with x hx _
      exact hx
    rw [hrhs]
    have hprod_A : Integrable (fun p : ℝ × ℝ => g p.1 * f (p.2 - p.1))
        (volume.prod (volume.restrict A)) := by
      have hprod_all : Integrable (fun p : ℝ × ℝ => g p.1 * f (p.2 - p.1)) (volume.prod volume) := by
        have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 * f (p.2 - p.1)) (volume.prod volume) := by
          have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1) (volume.prod volume) :=
            hg.aestronglyMeasurable.comp_fst
          have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 - p.1))
              (volume.prod volume) (volume.prod volume) := by
            refine ⟨by fun_prop, ?_⟩
            ext s hs
            rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply hs,
              Measure.prod_apply (hs.preimage (by fun_prop))]
            refine lintegral_congr fun a => ?_
            have hshear : MeasurePreserving (fun b : ℝ => b - a) volume volume := by
              simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-a)
            exact hshear.measure_preimage (hs.preimage (measurable_prodMk_left)).nullMeasurableSet
          exact h1.mul ((hf.aestronglyMeasurable.comp_snd).comp_measurePreserving hmp)
        refine (integrable_prod_iff hm).mpr ⟨Eventually.of_forall fun a => ?_, ?_⟩
        · exact (hf.comp_sub_right a).const_mul (g a)
        · have hi : ∀ a : ℝ, ∫ x : ℝ, ‖g a * f (x - a)‖ ∂volume = ‖g a‖ * ∫ x, ‖f x‖ ∂volume := by
            intro a
            simp only [norm_mul, integral_const_mul]
            rw [integral_sub_right_eq_self (fun x => ‖f x‖) a]
          simp_rw [hi]
          exact hg.norm.mul_const _
      exact hprod_all.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    exact integral_integral_swap hprod_A
  rw [← hint_eq]
  by_contra hnot
  have hS_conv : Convex ℝ (S : Set (Lp ℂ 1 (volume : Measure ℝ))) :=
    (S.restrictScalars ℝ).convex
  have hS_closed : IsClosed (S : Set (Lp ℂ 1 (volume : Measure ℝ))) :=
    Submodule.isClosed_topologicalClosure _
  obtain ⟨Λ, u, hΛ_lt, hΛ_gt⟩ := geometric_hahn_banach_closed_point hS_conv hS_closed hnot
  have hΛ_zero : ∀ x ∈ S, Λ x = 0 := by
    intro x hx
    by_contra hne
    have hsmul : ((u + 1) / Λ x) • x ∈ S := (S.restrictScalars ℝ).smul_mem _ hx
    have hlt := hΛ_lt _ hsmul
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
    linarith
  have hΦ_in_S : ∀ a : ℝ, Φ a ∈ S := fun a => by
    apply S.smul_mem (g a)
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, rfl⟩)
  have h0 : Λ (∫ a : ℝ, Φ a ∂volume) = 0 := by
    rw [← Λ.integral_comp_comm hΦ_int]
    have hpt : (fun a : ℝ => Λ (Φ a)) = fun _ => 0 := funext fun a => hΛ_zero _ (hΦ_in_S a)
    rw [hpt, integral_zero]
  have h0_lt : 0 < u := by simpa [map_zero] using hΛ_lt 0 S.zero_mem
  linarith

/-- Scaled de la Vallée Poussin kernel on `ℝ`:
`vpKernel δ t = 2 * (2 δ) * fejerKernel (2 δ t) - δ * fejerKernel (δ t)`.
Its Fourier transform equals `1` on `[-δ, δ]` and vanishes outside `[-2δ, 2δ]`, with `L¹` norm
uniformly bounded by `3` for all `δ > 0`. -/
def vpKernel (δ t : ℝ) : ℂ :=
  ((2 * (2 * δ) * fejerKernel (2 * δ * t) - δ * fejerKernel (δ * t) : ℝ) : ℂ)

/-- Integrability of `vpKernel δ` for every `δ > 0`. -/
theorem integrable_vpKernel {δ : ℝ} (hδ : 0 < δ) : Integrable (vpKernel δ) volume := by
  have h1 : Integrable (fun t : ℝ => 2 * (2 * δ) * fejerKernel (2 * δ * t)) volume :=
    (integrable_fejerKernel.comp_mul_left' (by positivity : (2 * δ : ℝ) ≠ 0)).const_mul _
  have h2 : Integrable (fun t : ℝ => δ * fejerKernel (δ * t)) volume :=
    (integrable_fejerKernel.comp_mul_left' hδ.ne').const_mul _
  exact (h1.sub h2).ofReal

/-- Fourier transform of `vpKernel δ` is `1` on `[-δ, δ]` and `0` outside `(-2δ, 2δ)`. -/
theorem realFourier_vpKernel {δ : ℝ} (hδ : 0 < δ) (ξ : ℝ) :
    realFourier (vpKernel δ) ξ =
      ((2 * max (1 - |ξ / (2 * δ)|) 0 - max (1 - |ξ / δ|) 0 : ℝ) : ℂ) := by
  unfold vpKernel realFourier
  have h1 : Integrable (fun t : ℝ => Complex.exp (-(t * ξ * Complex.I)) *
      ((2 * (2 * δ) * fejerKernel (2 * δ * t) : ℝ) : ℂ)) volume :=
    integrable_exp_mul (((integrable_fejerKernel.comp_mul_left'
      (by positivity : (2 * δ : ℝ) ≠ 0)).const_mul _).ofReal) ξ
  have h2 : Integrable (fun t : ℝ => Complex.exp (-(t * ξ * Complex.I)) *
      ((δ * fejerKernel (δ * t) : ℝ) : ℂ)) volume :=
    integrable_exp_mul (((integrable_fejerKernel.comp_mul_left' hδ.ne').const_mul _).ofReal) ξ
  have hsplit : (fun t : ℝ => Complex.exp (-(t * ξ * Complex.I)) *
      ((2 * (2 * δ) * fejerKernel (2 * δ * t) - δ * fejerKernel (δ * t) : ℝ) : ℂ)) =
      fun t : ℝ => Complex.exp (-(t * ξ * Complex.I)) *
        ((2 * (2 * δ) * fejerKernel (2 * δ * t) : ℝ) : ℂ) -
        Complex.exp (-(t * ξ * Complex.I)) * ((δ * fejerKernel (δ * t) : ℝ) : ℂ) := by
    funext t; push_cast; ring
  rw [hsplit, integral_sub h1 h2]
  have h2mul : (∫ t : ℝ, Complex.exp (-(t * ξ * Complex.I)) *
      ((2 * (2 * δ) * fejerKernel (2 * δ * t) : ℝ) : ℂ)) =
      2 * realFourier (fun t => (((2 * δ) * fejerKernel ((2 * δ) * t) : ℝ) : ℂ)) ξ := by
    unfold realFourier
    rw [← integral_const_mul]
    congr 1; funext t; push_cast; ring
  rw [h2mul, realFourier_scaled_fejerKernel (by positivity : 0 < 2 * δ) ξ]
  have h2eq : (∫ t : ℝ, Complex.exp (-(t * ξ * Complex.I)) * ((δ * fejerKernel (δ * t) : ℝ) : ℂ)) =
      realFourier (fun t => ((δ * fejerKernel (δ * t) : ℝ) : ℂ)) ξ := rfl
  rw [h2eq, realFourier_scaled_fejerKernel hδ ξ]
  push_cast
  ring

/-- `realFourier (vpKernel δ) ξ = 1` for all `|ξ| ≤ δ`. -/
theorem realFourier_vpKernel_eq_one {δ : ℝ} (hδ : 0 < δ) {ξ : ℝ} (hξ : |ξ| ≤ δ) :
    realFourier (vpKernel δ) ξ = 1 := by
  rw [realFourier_vpKernel hδ ξ]
  have h1 : |ξ / δ| ≤ 1 := by rw [abs_div, abs_of_pos hδ]; exact (div_le_one hδ).mpr hξ
  have h2 : |ξ / (2 * δ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * δ), div_le_iff₀ (by positivity)]
    linarith
  rw [max_eq_left (by linarith : 0 ≤ 1 - |ξ / (2 * δ)|), max_eq_left (by linarith : 0 ≤ 1 - |ξ / δ|)]
  have hdiv : |ξ / (2 * δ)| = |ξ / δ| / 2 := by
    rw [abs_div, abs_div, abs_of_pos hδ, abs_of_pos (by positivity : 0 < 2 * δ)]
    field_simp
  rw [hdiv]
  push_cast
  ring

/-- **Wiener's Local Contraction Lemma (`wiener32_local_contraction_zero`):**
for `f ∈ L¹(ℝ; ℂ)`, the `L¹` norm of `vpKernel δ * f - realFourier f 0 • vpKernel δ` tends to
`0` as `δ → 0⁺`. -/
theorem wiener32_local_contraction_zero {f : ℝ → ℂ} (hf : Integrable f volume) :
    Tendsto (fun δ : ℝ => ∫ x : ℝ,
        ‖(∫ y : ℝ, vpKernel δ (x - y) * f y ∂volume) - realFourier f 0 * vpKernel δ x‖ ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
  have hvp1_int : Integrable (vpKernel 1) volume := integrable_vpKernel zero_lt_one
  have hbound : ∀ δ : ℝ, 0 < δ →
      ∫ x : ℝ, ‖(∫ y : ℝ, vpKernel δ (x - y) * f y ∂volume) -
          realFourier f 0 * vpKernel δ x‖ ∂volume ≤
        ∫ y : ℝ, ‖f y‖ * (∫ u : ℝ, ‖vpKernel 1 (u - δ * y) - vpKernel 1 u‖ ∂volume) ∂volume := by
    intro δ hδ
    have hvpδ_int : Integrable (vpKernel δ) volume := integrable_vpKernel hδ
    have hconv_int : Integrable (fun x : ℝ => ∫ y : ℝ, vpKernel δ (x - y) * f y ∂volume) volume := by
      have h := (realFourier_convolution hf hvpδ_int).1
      refine h.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      congr 1; funext y; ring
    have hdiff_int : Integrable (fun x : ℝ =>
        (∫ y : ℝ, vpKernel δ (x - y) * f y ∂volume) - realFourier f 0 * vpKernel δ x) volume :=
      hconv_int.sub (hvpδ_int.const_mul _)
    have hprod : Integrable (fun p : ℝ × ℝ => (vpKernel δ (p.1 - p.2) - vpKernel δ p.1) * f p.2)
        (volume.prod volume) := by
      have hm1 : Measurable (fun p : ℝ × ℝ => vpKernel δ (p.1 - p.2)) := by
        unfold vpKernel
        have hc : Continuous (fun p : ℝ × ℝ => 2 * (2 * δ) * fejerKernel (2 * δ * (p.1 - p.2)) -
            δ * fejerKernel (δ * (p.1 - p.2))) :=
          ((continuous_const.mul (continuous_fejerKernel.comp
            (continuous_const.mul (continuous_fst.sub continuous_snd)))).sub
            (continuous_const.mul (continuous_fejerKernel.comp
              (continuous_const.mul (continuous_fst.sub continuous_snd)))))
        exact (Complex.continuous_ofReal.comp hc).measurable
      have hm2 : Measurable (fun p : ℝ × ℝ => vpKernel δ p.1) := by
        unfold vpKernel
        have hc : Continuous (fun p : ℝ × ℝ => 2 * (2 * δ) * fejerKernel (2 * δ * p.1) -
            δ * fejerKernel (δ * p.1)) :=
          ((continuous_const.mul (continuous_fejerKernel.comp
            (continuous_const.mul continuous_fst))).sub
            (continuous_const.mul (continuous_fejerKernel.comp
              (continuous_const.mul continuous_fst))))
        exact (Complex.continuous_ofReal.comp hc).measurable
      have hm : AEStronglyMeasurable
          (fun p : ℝ × ℝ => (vpKernel δ (p.1 - p.2) - vpKernel δ p.1) * f p.2)
          (volume.prod volume) :=
        (hm1.sub hm2).aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
      refine (integrable_prod_iff' hm).mpr ⟨Eventually.of_forall fun y => ?_, ?_⟩
      · exact ((hvpδ_int.comp_sub_right y).sub hvpδ_int).mul_const (f y)
      · have hle : ∀ y : ℝ, ∫ x : ℝ, ‖(vpKernel δ (x - y) - vpKernel δ x) * f y‖ ∂volume ≤
            (2 * ∫ x : ℝ, ‖vpKernel δ x‖ ∂volume) * ‖f y‖ := by
          intro y
          have hsub_int : Integrable (fun x : ℝ => vpKernel δ (x - y) - vpKernel δ x) volume :=
            (hvpδ_int.comp_sub_right y).sub hvpδ_int
          have h1 : Integrable (fun x : ℝ => ‖vpKernel δ (x - y)‖ + ‖vpKernel δ x‖) volume :=
            (hvpδ_int.comp_sub_right y).norm.add hvpδ_int.norm
          calc
            ∫ x : ℝ, ‖(vpKernel δ (x - y) - vpKernel δ x) * f y‖ ∂volume
              = (∫ x : ℝ, ‖vpKernel δ (x - y) - vpKernel δ x‖ ∂volume) * ‖f y‖ := by
                simp_rw [norm_mul, integral_mul_const]
            _ ≤ (∫ x : ℝ, (‖vpKernel δ (x - y)‖ + ‖vpKernel δ x‖) ∂volume) * ‖f y‖ :=
                mul_le_mul_of_nonneg_right
                  (integral_mono hsub_int.norm h1 fun x => norm_sub_le _ _) (norm_nonneg (f y))
            _ = (2 * ∫ x : ℝ, ‖vpKernel δ x‖ ∂volume) * ‖f y‖ := by
                rw [integral_add (hvpδ_int.comp_sub_right y).norm hvpδ_int.norm,
                  integral_sub_right_eq_self (fun x => ‖vpKernel δ x‖) y]
                ring
        refine (hf.norm.const_mul (2 * ∫ x : ℝ, ‖vpKernel δ x‖ ∂volume)).mono' ?_
          (Eventually.of_forall fun y => ?_)
        · exact (hm.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right'
        · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          exact hle y
    have hpt : ∀ x : ℝ,
        (∫ y : ℝ, vpKernel δ (x - y) * f y ∂volume) - realFourier f 0 * vpKernel δ x =
          ∫ y : ℝ, (vpKernel δ (x - y) - vpKernel δ x) * f y ∂volume := by
      intro x
      have hf0 : realFourier f 0 = ∫ y : ℝ, f y ∂volume := by
        unfold realFourier; simp
      rw [hf0, ← integral_mul_const]
      have h1 : Integrable (fun y : ℝ => vpKernel δ (x - y) * f y) volume := by
        have hbd : ∀ t : ℝ, ‖vpKernel δ t‖ ≤ 5 * δ * (1 / (2 * Real.pi)) := by
          intro t
          unfold vpKernel
          rw [Complex.norm_real, Real.norm_eq_abs]
          have ha : 0 ≤ 2 * (2 * δ) * fejerKernel (2 * δ * t) := by
            have := fejerKernel_nonneg (2 * δ * t); positivity
          have hb : 0 ≤ δ * fejerKernel (δ * t) := by
            have := fejerKernel_nonneg (δ * t); positivity
          have ha' : 2 * (2 * δ) * fejerKernel (2 * δ * t) ≤ 4 * δ * (1 / (2 * Real.pi)) := by
            have h := mul_le_mul_of_nonneg_left (fejerKernel_le_const (2 * δ * t))
              (by positivity : 0 ≤ 2 * (2 * δ))
            linarith
          have hb' : δ * fejerKernel (δ * t) ≤ δ * (1 / (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left (fejerKernel_le_const (δ * t)) hδ.le
          rw [abs_le]
          constructor <;> linarith
        refine (hf.norm.const_mul (5 * δ * (1 / (2 * Real.pi)))).mono' ?_ (Eventually.of_forall fun y => ?_)
        · have hc : Continuous (fun y : ℝ => vpKernel δ (x - y)) := by
            unfold vpKernel
            exact Complex.continuous_ofReal.comp
              ((continuous_const.mul (continuous_fejerKernel.comp
                (continuous_const.mul (continuous_const.sub continuous_id)))).sub
                (continuous_const.mul (continuous_fejerKernel.comp
                  (continuous_const.mul (continuous_const.sub continuous_id)))))
          exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hbd (x - y)) (norm_nonneg (f y))
      rw [← integral_sub h1 (hf.mul_const (vpKernel δ x))]
      congr 1; funext y; ring
    have hscale : ∀ y : ℝ, ∫ x : ℝ, ‖vpKernel δ (x - y) - vpKernel δ x‖ ∂volume =
        ∫ u : ℝ, ‖vpKernel 1 (u - δ * y) - vpKernel 1 u‖ ∂volume := by
      intro y
      have hrew : ∀ x : ℝ, vpKernel δ (x - y) - vpKernel δ x =
          (δ : ℂ) * (vpKernel 1 (δ * x - δ * y) - vpKernel 1 (δ * x)) := by
        intro x
        unfold vpKernel
        have h1 : 2 * δ * (x - y) = 2 * 1 * (δ * x - δ * y) := by ring
        have h2 : δ * (x - y) = 1 * (δ * x - δ * y) := by ring
        have h3 : 2 * δ * x = 2 * 1 * (δ * x) := by ring
        have h4 : δ * x = 1 * (δ * x) := by ring
        rw [h1, h2, h3, h4]
        push_cast; ring_nf
      simp_rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ,
        integral_const_mul]
      rw [Measure.integral_comp_mul_left
        (g := fun u : ℝ => ‖vpKernel 1 (u - δ * y) - vpKernel 1 u‖) δ,
        abs_inv, abs_of_pos hδ, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
    calc
      ∫ x : ℝ, ‖(∫ y : ℝ, vpKernel δ (x - y) * f y ∂volume) -
          realFourier f 0 * vpKernel δ x‖ ∂volume
        = ∫ x : ℝ, ‖∫ y : ℝ, (vpKernel δ (x - y) - vpKernel δ x) * f y ∂volume‖ ∂volume := by
          congr 1; funext x; rw [hpt x]
      _ ≤ ∫ x : ℝ, ∫ y : ℝ, ‖(vpKernel δ (x - y) - vpKernel δ x) * f y‖ ∂volume ∂volume := by
          refine integral_mono ?_ hprod.norm.integral_prod_left fun x =>
            norm_integral_le_integral_norm _
          refine hdiff_int.norm.congr (Eventually.of_forall fun x => ?_)
          dsimp only; rw [hpt x]
      _ = ∫ y : ℝ, ∫ x : ℝ, ‖(vpKernel δ (x - y) - vpKernel δ x) * f y‖ ∂volume ∂volume :=
          integral_integral_swap hprod.norm
      _ = ∫ y : ℝ, ‖f y‖ * (∫ u : ℝ, ‖vpKernel 1 (u - δ * y) - vpKernel 1 u‖ ∂volume) ∂volume := by
          congr 1; funext y
          simp_rw [norm_mul, integral_mul_const, hscale y, mul_comm]
  have htr : Tendsto (fun t : ℝ => ∫ u : ℝ, ‖vpKernel 1 (u - t) - vpKernel 1 u‖ ∂volume)
      (𝓝 0) (𝓝 0) := by
    have h := PNP.VetterliKovacevicBIBOConvolutionCore.tendsto_integral_norm_translate_sub hvp1_int
    have hneg0 : Tendsto (fun t : ℝ => -t) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [neg_zero] using continuous_neg.tendsto (0 : ℝ)
    have hc := h.comp hneg0
    simpa only [Function.comp_def, ← sub_eq_add_neg] using hc
  let M : ℝ := 2 * ∫ u : ℝ, ‖vpKernel 1 u‖ ∂volume
  have hdom : ∀ δ : ℝ, ∀ y : ℝ,
      ‖‖f y‖ * ∫ u : ℝ, ‖vpKernel 1 (u - δ * y) - vpKernel 1 u‖ ∂volume‖ ≤ M * ‖f y‖ := by
    intro δ y
    have hnn : 0 ≤ ‖f y‖ * ∫ u : ℝ, ‖vpKernel 1 (u - δ * y) - vpKernel 1 u‖ ∂volume :=
      mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, mul_comm M]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (f y))
    have hsub1 : Integrable (fun u : ℝ => vpKernel 1 (u - δ * y) - vpKernel 1 u) volume :=
      (hvp1_int.comp_sub_right (δ * y)).sub hvp1_int
    calc
      ∫ u : ℝ, ‖vpKernel 1 (u - δ * y) - vpKernel 1 u‖ ∂volume
        ≤ ∫ u : ℝ, (‖vpKernel 1 (u - δ * y)‖ + ‖vpKernel 1 u‖) ∂volume :=
          integral_mono hsub1.norm ((hvp1_int.comp_sub_right (δ * y)).norm.add hvp1_int.norm)
            (fun u => norm_sub_le _ _)
      _ = M := by
          rw [integral_add (hvp1_int.comp_sub_right (δ * y)).norm hvp1_int.norm,
            integral_sub_right_eq_self (fun u => ‖vpKernel 1 u‖) (δ * y)]
          dsimp [M]; ring
  have hmeas_y : ∀ δ : ℝ, AEStronglyMeasurable
      (fun y : ℝ => ‖f y‖ * ∫ u : ℝ, ‖vpKernel 1 (u - δ * y) - vpKernel 1 u‖ ∂volume) volume := by
    intro δ
    have hm : Measurable (fun p : ℝ × ℝ => ‖vpKernel 1 (p.2 - δ * p.1) - vpKernel 1 p.2‖) := by
      unfold vpKernel
      have hc : Continuous (fun p : ℝ × ℝ =>
          ((2 * (2 * 1) * fejerKernel (2 * 1 * (p.2 - δ * p.1)) -
            1 * fejerKernel (1 * (p.2 - δ * p.1)) : ℝ) : ℂ) -
          ((2 * (2 * 1) * fejerKernel (2 * 1 * p.2) - 1 * fejerKernel (1 * p.2) : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.comp
          ((continuous_const.mul (continuous_fejerKernel.comp
            (continuous_const.mul (continuous_snd.sub (continuous_const.mul continuous_fst))))).sub
            (continuous_const.mul (continuous_fejerKernel.comp
              (continuous_const.mul (continuous_snd.sub (continuous_const.mul continuous_fst))))))).sub
        (Complex.continuous_ofReal.comp
          ((continuous_const.mul (continuous_fejerKernel.comp (continuous_const.mul continuous_snd))).sub
            (continuous_const.mul (continuous_fejerKernel.comp (continuous_const.mul continuous_snd)))))
      exact hc.norm.measurable
    exact hf.norm.aestronglyMeasurable.mul hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  have hrhs_lim : Tendsto (fun δ : ℝ => ∫ y : ℝ, ‖f y‖ *
      (∫ u : ℝ, ‖vpKernel 1 (u - δ * y) - vpKernel 1 u‖ ∂volume) ∂volume) (𝓝[>] 0) (𝓝 0) := by
    have hd := tendsto_integral_filter_of_dominated_convergence (μ := volume) (f := fun _ => (0 : ℝ))
        (fun y => M * ‖f y‖)
        (Eventually.of_forall hmeas_y)
        (Eventually.of_forall fun δ => Eventually.of_forall fun y => hdom δ y)
        (hf.norm.const_mul M)
        (Eventually.of_forall fun y => by
          have h0 : Tendsto (fun δ : ℝ => δ * y) (𝓝[>] 0) (𝓝 0) := by
            have hc : Continuous (fun δ : ℝ => δ * y) := continuous_id.mul continuous_const
            simpa only [zero_mul] using (hc.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
          simpa only [mul_zero, Function.comp_def] using (htr.comp h0).const_mul ‖f y‖)
    rwa [integral_zero] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim
    (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact hbound δ hδ

/-- **Wiener's Local Division Lemma (`wiener32_local_division`):**
for `f ∈ L¹(ℝ; ℂ)` and any frequency `ξ₀ : ℝ` with `realFourier f ξ₀ ≠ 0`, there exists `δ > 0`
such that EVERY `ψ ∈ L¹(ℝ; ℂ)` whose Fourier transform vanishes outside `[ξ₀ - δ, ξ₀ + δ]` lies in
`(translateSpan hf).topologicalClosure`. -/
theorem wiener32_local_division {f : ℝ → ℂ} (hf : Integrable f volume) {ξ₀ : ℝ}
    (hξ₀ : realFourier f ξ₀ ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ψ : ℝ → ℂ} (hψ : Integrable ψ volume),
      (∀ ξ : ℝ, δ < |ξ - ξ₀| → realFourier ψ ξ = 0) →
      toL1 hψ ∈ (translateSpan hf).topologicalClosure := by
  let f₀ : ℝ → ℂ := fun x => Complex.exp (x * ((-ξ₀ : ℝ) : ℂ) * Complex.I) * f x
  have hf₀ : Integrable f₀ volume := by
    refine hf.norm.mono' ((by fun_prop : Measurable _).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    dsimp only [f₀]
    have heq : x * ((-ξ₀ : ℝ) : ℂ) * Complex.I = ((x * (-ξ₀) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, heq, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hf₀_zero : realFourier f₀ 0 = realFourier f ξ₀ := by
    dsimp only [f₀]; rw [realFourier_modulate f (-ξ₀) 0]; ring_nf
  have hc_pos : 0 < ‖realFourier f ξ₀‖ := norm_pos_iff.mpr hξ₀
  have hlim := wiener32_local_contraction_zero hf₀
  rw [Metric.tendsto_nhds] at hlim
  have hev := hlim (‖realFourier f ξ₀‖ / 2) (by positivity)
  have hev' : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ ∧
      ∫ x : ℝ, ‖(∫ y : ℝ, vpKernel δ (x - y) * f₀ y ∂volume) -
        realFourier f₀ 0 * vpKernel δ x‖ ∂volume < ‖realFourier f ξ₀‖ / 2 := by
    filter_upwards [self_mem_nhdsWithin, hev] with δ hδ hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hlt
    exact ⟨hδ, hlt⟩
  obtain ⟨δ, hδ, hcontr⟩ := hev'.exists
  refine ⟨δ, hδ, fun {ψ} hψ hsupp => ?_⟩
  let v_mod : ℝ → ℂ := fun x => Complex.exp (x * ξ₀ * Complex.I) * vpKernel δ x
  have hv_int : Integrable v_mod volume := by
    have hvδ := integrable_vpKernel hδ
    refine hvδ.norm.mono' ((by fun_prop : Measurable _).aestronglyMeasurable.mul
      hvδ.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    dsimp only [v_mod]
    have heq : x * ξ₀ * Complex.I = ((x * ξ₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, heq, Complex.norm_exp_ofReal_mul_I, one_mul]
  let vf : ℝ → ℂ := fun x => ∫ y : ℝ, v_mod y * f (x - y) ∂volume
  have hvf_int : Integrable vf volume := (realFourier_convolution hv_int hf).1
  let w : ℝ → ℂ := fun x => (realFourier f ξ₀)⁻¹ * (vf x - realFourier f ξ₀ * v_mod x)
  have hw_int : Integrable w volume := (hvf_int.sub (hv_int.const_mul _)).const_mul _
  have hw_norm : ∫ x : ℝ, ‖w x‖ ∂volume ≤ 1 / 2 := by
    have hpt_eq : ∀ x : ℝ,
        vf x - realFourier f ξ₀ * v_mod x =
          Complex.exp (x * ξ₀ * Complex.I) *
            ((∫ y : ℝ, vpKernel δ (x - y) * f₀ y ∂volume) - realFourier f₀ 0 * vpKernel δ x) := by
      intro x
      rw [hf₀_zero]
      have hconv_eq : vf x = Complex.exp (x * ξ₀ * Complex.I) *
          ∫ y : ℝ, vpKernel δ (x - y) * f₀ y ∂volume := by
        dsimp only [vf, v_mod, f₀]
        rw [← integral_const_mul]
        have hsub := MeasureTheory.integral_sub_left_eq_self
          (fun y : ℝ => Complex.exp (y * ξ₀ * Complex.I) * vpKernel δ y * f (x - y)) volume x
        rw [← hsub]
        congr 1; funext y
        have h1 : Complex.exp (↑(x - y) * ↑ξ₀ * Complex.I) =
            Complex.exp (↑x * ↑ξ₀ * Complex.I) * Complex.exp (↑y * ↑(-ξ₀) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [sub_sub_cancel, h1]
        ring
      rw [hconv_eq]
      dsimp only [v_mod]; ring
    have hnorm_w : ∫ x : ℝ, ‖w x‖ ∂volume =
        ‖realFourier f ξ₀‖⁻¹ *
          ∫ x : ℝ, ‖(∫ y : ℝ, vpKernel δ (x - y) * f₀ y ∂volume) -
            realFourier f₀ 0 * vpKernel δ x‖ ∂volume := by
      have hpt : ∀ x : ℝ, ‖w x‖ = ‖realFourier f ξ₀‖⁻¹ *
          ‖(∫ y : ℝ, vpKernel δ (x - y) * f₀ y ∂volume) - realFourier f₀ 0 * vpKernel δ x‖ := by
        intro x
        dsimp only [w]
        rw [hpt_eq x, norm_mul, norm_mul, norm_inv]
        have heq : x * ξ₀ * Complex.I = ((x * ξ₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I, one_mul]
      simp_rw [hpt, integral_const_mul]
    rw [hnorm_w, inv_mul_le_iff₀ hc_pos]
    linarith
  let step : (ℝ → ℂ) → (ℝ → ℂ) := fun h x => -(∫ y : ℝ, w y * h (x - y) ∂volume)
  let seq : ℕ → (ℝ → ℂ) := fun n => step^[n] ψ
  have hseq_int : ∀ n : ℕ, Integrable (seq n) volume ∧
      ∫ x : ℝ, ‖seq n x‖ ∂volume ≤ ((1 / 2 : ℝ) ^ n) * ∫ x : ℝ, ‖ψ x‖ ∂volume := by
    intro n
    induction n with
    | zero =>
      simp only [seq, Function.iterate_zero, id_eq, pow_zero, one_mul]
      exact ⟨hψ, le_rfl⟩
    | succ n ih =>
      have heq : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n ψ
      rw [heq]
      have hc := realFourier_convolution hw_int ih.1
      refine ⟨hc.1.neg, ?_⟩
      have hneg : ∀ x, ‖step (seq n) x‖ = ‖∫ y : ℝ, w y * seq n (x - y) ∂volume‖ := fun x =>
        norm_neg _
      simp_rw [hneg]
      calc
        ∫ x : ℝ, ‖∫ y : ℝ, w y * seq n (x - y) ∂volume‖ ∂volume
          ≤ (∫ y : ℝ, ‖w y‖ ∂volume) * (∫ y : ℝ, ‖seq n y‖ ∂volume) := hc.2.1
        _ ≤ (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ n) * ∫ x : ℝ, ‖ψ x‖ ∂volume) :=
          mul_le_mul hw_norm ih.2 (integral_nonneg fun _ => norm_nonneg _) (by norm_num)
        _ = ((1 / 2 : ℝ) ^ (n + 1)) * ∫ x : ℝ, ‖ψ x‖ ∂volume := by rw [pow_succ']; ring
  let hker : ℝ → ℂ := fun x => (realFourier f ξ₀)⁻¹ * vf x
  have hhker_int : Integrable hker volume := hvf_int.const_mul _
  have hseq_supp : ∀ n : ℕ, ∀ ξ : ℝ, δ < |ξ - ξ₀| → realFourier (seq n) ξ = 0 := by
    intro n
    induction n with
    | zero => exact hsupp
    | succ n ih =>
      intro ξ hξ
      have heq : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n ψ
      rw [heq]
      have hneg : realFourier (step (seq n)) ξ =
          -realFourier (fun x => ∫ y : ℝ, w y * seq n (x - y) ∂volume) ξ := by
        unfold step realFourier
        simp_rw [mul_neg, integral_neg]
      rw [hneg, (realFourier_convolution hw_int (hseq_int n).1).2.2 ξ, ih ξ hξ, mul_zero, neg_zero]
  have hmem_step : ∀ n : ℕ,
      toL1 (realFourier_convolution hhker_int (hseq_int n).1).1 ∈
        (translateSpan hf).topologicalClosure := by
    intro n
    let a_n : ℝ → ℂ := fun x => (realFourier f ξ₀)⁻¹ * ∫ y : ℝ, v_mod y * seq n (x - y) ∂volume
    have ha_int : Integrable a_n volume := (realFourier_convolution hv_int (hseq_int n).1).1.const_mul _
    have hconv_af := realFourier_convolution ha_int hf
    have hconv_hk := realFourier_convolution hhker_int (hseq_int n).1
    have hae_eq : (fun x => ∫ y : ℝ, hker y * seq n (x - y) ∂volume) =ᵐ[volume]
        (fun x => ∫ y : ℝ, a_n y * f (x - y) ∂volume) := by
      have hdiff := hconv_hk.1.sub hconv_af.1
      have hzero : ∀ ξ : ℝ, realFourier (fun x =>
          (∫ y : ℝ, hker y * seq n (x - y) ∂volume) - ∫ y : ℝ, a_n y * f (x - y) ∂volume) ξ = 0 := by
        intro ξ
        have hsub : realFourier (fun x =>
            (∫ y : ℝ, hker y * seq n (x - y) ∂volume) - ∫ y : ℝ, a_n y * f (x - y) ∂volume) ξ =
            realFourier (fun x => ∫ y : ℝ, hker y * seq n (x - y) ∂volume) ξ -
              realFourier (fun x => ∫ y : ℝ, a_n y * f (x - y) ∂volume) ξ := by
          unfold realFourier
          simp_rw [mul_sub]
          exact integral_sub (integrable_exp_mul hconv_hk.1 ξ) (integrable_exp_mul hconv_af.1 ξ)
        rw [hsub, hconv_hk.2.2 ξ, hconv_af.2.2 ξ]
        have hhk : realFourier hker ξ = (realFourier f ξ₀)⁻¹ * (realFourier v_mod ξ * realFourier f ξ) := by
          unfold realFourier
          dsimp only [hker]
          have h1 : (fun y : ℝ => Complex.exp (-(y * ξ * Complex.I)) * ((realFourier f ξ₀)⁻¹ * vf y)) =
              fun y : ℝ => (realFourier f ξ₀)⁻¹ * (Complex.exp (-(y * ξ * Complex.I)) * vf y) := by
            funext y; ring
          change ∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * ((realFourier f ξ₀)⁻¹ * vf y) ∂volume = _
          rw [h1, integral_const_mul]
          exact congrArg ((realFourier f ξ₀)⁻¹ * ·) ((realFourier_convolution hv_int hf).2.2 ξ)
        have han : realFourier a_n ξ = (realFourier f ξ₀)⁻¹ * (realFourier v_mod ξ * realFourier (seq n) ξ) := by
          unfold realFourier
          dsimp only [a_n]
          have h1 : (fun y : ℝ => Complex.exp (-(y * ξ * Complex.I)) *
              ((realFourier f ξ₀)⁻¹ * ∫ z : ℝ, v_mod z * seq n (y - z) ∂volume)) =
              fun y : ℝ => (realFourier f ξ₀)⁻¹ * (Complex.exp (-(y * ξ * Complex.I)) *
                ∫ z : ℝ, v_mod z * seq n (y - z) ∂volume) := by
            funext y; ring
          change ∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) *
              ((realFourier f ξ₀)⁻¹ * ∫ z : ℝ, v_mod z * seq n (y - z) ∂volume) ∂volume = _
          rw [h1, integral_const_mul]
          exact congrArg ((realFourier f ξ₀)⁻¹ * ·)
            ((realFourier_convolution hv_int (hseq_int n).1).2.2 ξ)
        rw [hhk, han]; ring
      have hae := realFourier_injective_ae hdiff hzero
      filter_upwards [hae] with x hx
      exact sub_eq_zero.mp hx
    rw [toL1_congr_ae hconv_hk.1 hconv_af.1 hae_eq]
    exact conv_mem_translateSpan_closure hf ha_int
  have htel : ∀ n : ℕ,
      toL1 (realFourier_convolution hhker_int (hseq_int n).1).1 =
        toL1 (hseq_int n).1 - toL1 (hseq_int (n + 1)).1 := by
    intro n
    have hconv_hk := realFourier_convolution hhker_int (hseq_int n).1
    have hconv_w := realFourier_convolution hw_int (hseq_int n).1
    have hae_add : (fun x : ℝ => ∫ y : ℝ, hker y * seq n (x - y) ∂volume) =ᵐ[volume]
        fun x : ℝ => seq n x - seq (n + 1) x := by
      have hdiff := hconv_hk.1.sub ((hseq_int n).1.sub (hseq_int (n + 1)).1)
      have hzero : ∀ ξ : ℝ, realFourier (fun x =>
          (∫ y : ℝ, hker y * seq n (x - y) ∂volume) - (seq n x - seq (n + 1) x)) ξ = 0 := by
        intro ξ
        have hpt_hker : ∀ y : ℝ, hker y = v_mod y + w y := by
          intro y
          dsimp only [hker, w]
          have hne : realFourier f ξ₀ ≠ 0 := hξ₀
          field_simp
          ring
        have hhk_hat : realFourier hker ξ = realFourier v_mod ξ + realFourier w ξ := by
          unfold realFourier
          rw [← integral_add (integrable_exp_mul hv_int ξ) (integrable_exp_mul hw_int ξ)]
          congr 1; funext y; rw [hpt_hker y, mul_add]
        have hstep_hat : realFourier (seq (n + 1)) ξ = -(realFourier w ξ * realFourier (seq n) ξ) := by
          have heq : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n ψ
          rw [heq]
          unfold step realFourier
          simp_rw [mul_neg, integral_neg]
          exact congrArg Neg.neg (hconv_w.2.2 ξ)
        have hsub : realFourier (fun x =>
            (∫ y : ℝ, hker y * seq n (x - y) ∂volume) - (seq n x - seq (n + 1) x)) ξ =
            realFourier (fun x => ∫ y : ℝ, hker y * seq n (x - y) ∂volume) ξ -
              (realFourier (seq n) ξ - realFourier (seq (n + 1)) ξ) := by
          unfold realFourier
          have h23 : Integrable (fun y : ℝ => Complex.exp (-(y * ξ * Complex.I)) * seq n y -
              Complex.exp (-(y * ξ * Complex.I)) * seq (n + 1) y) volume :=
            (integrable_exp_mul (hseq_int n).1 ξ).sub (integrable_exp_mul (hseq_int (n + 1)).1 ξ)
          simp_rw [mul_sub]
          rw [integral_sub (integrable_exp_mul hconv_hk.1 ξ) h23,
            integral_sub (integrable_exp_mul (hseq_int n).1 ξ)
              (integrable_exp_mul (hseq_int (n + 1)).1 ξ)]
        rw [hsub, hconv_hk.2.2 ξ, hhk_hat, hstep_hat]
        by_cases hband : |ξ - ξ₀| ≤ δ
        · have hv1 : realFourier v_mod ξ = 1 := by
            dsimp only [v_mod]; rw [realFourier_modulate, realFourier_vpKernel_eq_one hδ hband]
          rw [hv1]; ring
        · push Not at hband
          rw [hseq_supp n ξ hband]; ring
      have hae := realFourier_injective_ae hdiff hzero
      filter_upwards [hae] with x hx
      exact sub_eq_zero.mp hx
    rw [toL1_congr_ae hconv_hk.1 ((hseq_int n).1.sub (hseq_int (n + 1)).1) hae_add]
    unfold toL1
    exact MemLp.toLp_sub _ _
  have hmem_diff : ∀ N : ℕ,
      toL1 hψ - toL1 (hseq_int N).1 ∈ (translateSpan hf).topologicalClosure := by
    intro N
    induction N with
    | zero =>
      have h0 : toL1 (hseq_int 0).1 = toL1 hψ := rfl
      rw [h0, sub_self]
      exact (translateSpan hf).topologicalClosure.zero_mem
    | succ N ih =>
      have heq : toL1 hψ - toL1 (hseq_int (N + 1)).1 =
          (toL1 hψ - toL1 (hseq_int N).1) +
            toL1 (realFourier_convolution hhker_int (hseq_int N).1).1 := by
        rw [htel N]; abel
      rw [heq]
      exact (translateSpan hf).topologicalClosure.add_mem ih (hmem_step N)
  have hlim_seq : Tendsto (fun N : ℕ => toL1 hψ - toL1 (hseq_int N).1) atTop (𝓝 (toL1 hψ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Tendsto (fun N : ℕ => ((1 / 2 : ℝ) ^ N) * ∫ x : ℝ, ‖ψ x‖ ∂volume) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (∫ x : ℝ, ‖ψ x‖ ∂volume)
    rw [Metric.tendsto_atTop] at hpow
    obtain ⟨N₀, hN₀⟩ := hpow ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_toL1]
    have h1 := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (integral_nonneg fun _ => norm_nonneg _))] at h1
    exact lt_of_le_of_lt (hseq_int N).2 h1
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hlim_seq
    (Eventually.of_forall hmem_diff)

/-- Uniform-grid B-spline hat identity: for `h > 0`, `M : ℕ`, and `ξ ∈ [-M * h, M * h]`,
the shifted hat functions `Λ_k(ξ) = max (1 - |ξ - k * h| / h) 0` for `k ∈ [-M, M]` sum to `1`. -/
theorem sum_hat_partition_of_unity {h : ℝ} (hh : 0 < h) (M : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Icc (-(M : ℝ) * h) ((M : ℝ) * h)) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), max (1 - |ξ - (k : ℝ) * h| / h) 0 = 1 := by
  let u : ℝ := ξ / h
  have hu_lo : -(M : ℝ) ≤ u := by
    dsimp [u]; rw [le_div_iff₀ hh]; exact hξ.1
  have hu_hi : u ≤ (M : ℝ) := by
    dsimp [u]; rw [div_le_iff₀ hh]; exact hξ.2
  have hrew : ∀ k : ℤ, max (1 - |ξ - (k : ℝ) * h| / h) 0 = max (1 - |u - (k : ℝ)|) 0 := by
    intro k
    congr 2
    have heq : ξ - (k : ℝ) * h = (u - (k : ℝ)) * h := by dsimp [u]; field_simp
    rw [heq, abs_mul, abs_of_pos hh, mul_div_cancel_right₀ _ hh.ne']
  simp_rw [hrew]
  by_cases htop : u = (M : ℝ)
  · rw [htop]
    have hM_mem : (M : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      rw [Finset.mem_Icc]; omega
    rw [Finset.sum_eq_single (M : ℤ)]
    · simp
    · intro k hk hne
      rw [Finset.mem_Icc] at hk
      have hlt : k ≤ (M : ℤ) - 1 := by omega
      have hlt_r : (k : ℝ) ≤ (M : ℝ) - 1 := by exact_mod_cast hlt
      have habs : 1 ≤ |(M : ℝ) - (k : ℝ)| := le_trans (by linarith) (le_abs_self _)
      exact max_eq_right (by linarith)
    · intro hnot; exact absurd hM_mem hnot
  · have hu_lt : u < (M : ℝ) := lt_of_le_of_ne hu_hi htop
    set n : ℤ := ⌊u⌋
    have hn_lo : -(M : ℤ) ≤ n := Int.le_floor.mpr (by exact_mod_cast hu_lo)
    have hn_hi : n + 1 ≤ (M : ℤ) := by
      have : n < (M : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hu_lt)
      omega
    have hn_le : (n : ℝ) ≤ u := Int.floor_le u
    have hu_lt_n1 : u < (n : ℝ) + 1 := Int.lt_floor_add_one u
    have hpair_sub : ({n, n + 1} : Finset ℤ) ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_Icc]
      rcases hk with rfl | rfl <;> omega
    rw [← Finset.sum_subset hpair_sub]
    · have hne : n ≠ n + 1 := by omega
      rw [Finset.sum_pair hne]
      have h1 : |u - (n : ℝ)| = u - (n : ℝ) := abs_of_nonneg (by linarith)
      have h2 : |u - ((n + 1 : ℤ) : ℝ)| = (n : ℝ) + 1 - u := by
        push_cast
        rw [abs_of_nonpos (by linarith)]
        ring
      rw [h1, h2, max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hge1 : 1 ≤ |u - (k : ℝ)| := by
        rcases lt_or_gt_of_ne hk.1 with hlt | hgt
        · have hle : k ≤ n - 1 := by omega
          have hle_r : (k : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hle
          exact le_trans (by linarith) (le_abs_self _)
        · have hge : n + 2 ≤ k := by omega
          have hge_r : (n : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hge
          exact le_trans (by linarith) (neg_le_abs _)
      exact max_eq_right (by linarith)

/-- **Wiener '32 Full `L¹(ℝ)` Translate-Span Characterization (`wiener32_l1_translate_span_iff`):**
for every `f ∈ L¹(ℝ; ℂ)`, the `ℂ`-linear span of its translates `{x ↦ f (x - a) : a ∈ ℝ}` is
dense in `L¹(ℝ; ℂ)` if and only if `realFourier f ξ ≠ 0` for every `ξ ∈ ℝ`. -/
theorem wiener32_l1_translate_span_iff {f : ℝ → ℂ} (hf : Integrable f volume) :
    (translateSpan hf).topologicalClosure = ⊤ ↔ ∀ ξ : ℝ, realFourier f ξ ≠ 0 := by
  constructor
  · exact wiener32_translate_span_dense_imp_fourier_ne_zero hf
  · intro hne
    have hcompact_mem : ∀ {g : ℝ → ℂ} (hg : Integrable g volume) (R : ℝ), 0 < R →
        (∀ ξ : ℝ, R < |ξ| → realFourier g ξ = 0) →
        toL1 hg ∈ (translateSpan hf).topologicalClosure := by
      intro g hg R hR hsupp
      choose δ hδ_pos hδ_div using fun ξ₀ : ℝ => wiener32_local_division hf (hne ξ₀)
      have hcov : Icc (-R) R ⊆ ⋃ ξ₀ : ℝ, Metric.ball ξ₀ (δ ξ₀) := fun ξ _ =>
        Set.mem_iUnion.mpr ⟨ξ, Metric.mem_ball_self (hδ_pos ξ)⟩
      obtain ⟨r, hr_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
        (fun ξ₀ => Metric.isOpen_ball) hcov
      obtain ⟨M, hM⟩ := exists_nat_gt (2 * R / r)
      have hM_pos : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hM
      let h : ℝ := R / (M : ℝ)
      have hh_pos : 0 < h := div_pos hR hM_pos
      have hh_lt : 2 * h < r := by
        dsimp only [h]
        rw [show 2 * (R / (M : ℝ)) = 2 * R / (M : ℝ) by ring, div_lt_iff₀ hM_pos]
        have := (div_lt_iff₀ hr_pos).mp hM
        linarith
      let φ : ℤ → ℝ → ℂ := fun k x =>
        Complex.exp (x * (((k : ℝ) * h : ℝ) : ℂ) * Complex.I) * ((h * fejerKernel (h * x) : ℝ) : ℂ)
      have hφ_int : ∀ k : ℤ, Integrable (φ k) volume := by
        intro k
        have hi : Integrable (fun x : ℝ => ((h * fejerKernel (h * x) : ℝ) : ℂ)) volume :=
          ((integrable_fejerKernel.comp_mul_left' hh_pos.ne').const_mul h).ofReal
        refine hi.norm.mono' ((by fun_prop : Measurable _).aestronglyMeasurable.mul
          hi.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
        dsimp only [φ]
        have heq : x * (((k : ℝ) * h : ℝ) : ℂ) * Complex.I =
            ((x * ((k : ℝ) * h) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [norm_mul, heq, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hφ_hat : ∀ (k : ℤ) (ξ : ℝ),
          realFourier (φ k) ξ = ((max (1 - |ξ - (k : ℝ) * h| / h) 0 : ℝ) : ℂ) := by
        intro k ξ
        dsimp only [φ]
        rw [realFourier_modulate _ ((k : ℝ) * h) ξ, realFourier_scaled_fejerKernel hh_pos,
          abs_div, abs_of_pos hh_pos]
      have hpiece_mem : ∀ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          toL1 (realFourier_convolution (hφ_int k) hg).1 ∈ (translateSpan hf).topologicalClosure := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hkh_mem : (k : ℝ) * h ∈ Icc (-R) R := by
          have hklo : -(M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
          have hkhi : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk.2
          have hMh : (M : ℝ) * h = R := by dsimp [h]; exact mul_div_cancel₀ R hM_pos.ne'
          exact ⟨by nlinarith, by nlinarith⟩
        obtain ⟨ξ₀, hball⟩ := hleb ((k : ℝ) * h) hkh_mem
        refine hδ_div ξ₀ (realFourier_convolution (hφ_int k) hg).1 fun ξ hξ => ?_
        rw [(realFourier_convolution (hφ_int k) hg).2.2 ξ, hφ_hat k ξ]
        have hout : h ≤ |ξ - (k : ℝ) * h| := by
          by_contra hlt
          push Not at hlt
          have hdist : dist ξ ((k : ℝ) * h) < r := by
            rw [Real.dist_eq]; linarith
          have hmem_ball : ξ ∈ Metric.ball ξ₀ (δ ξ₀) := hball hdist
          rw [Metric.mem_ball, Real.dist_eq] at hmem_ball
          linarith
        have h1 : 1 ≤ |ξ - (k : ℝ) * h| / h := (one_le_div hh_pos).mpr hout
        simp [max_eq_right (by linarith : 1 - |ξ - (k : ℝ) * h| / h ≤ 0)]
      let Sfin : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
      let gsum : ℝ → ℂ := fun x => ∑ k ∈ Sfin, ∫ y : ℝ, φ k y * g (x - y) ∂volume
      have hgsum_int : Integrable gsum volume :=
        integrable_finsetSum Sfin fun k _ => (realFourier_convolution (hφ_int k) hg).1
      have hae_sum : g =ᵐ[volume] gsum := by
        have hdiff := hg.sub hgsum_int
        have hzero : ∀ ξ : ℝ, realFourier (fun x => g x - gsum x) ξ = 0 := by
          intro ξ
          have hsub : realFourier (fun x => g x - gsum x) ξ =
              realFourier g ξ - realFourier gsum ξ := by
            unfold realFourier
            simp_rw [mul_sub]
            exact integral_sub (integrable_exp_mul hg ξ) (integrable_exp_mul hgsum_int ξ)
          have hsum_hat : realFourier gsum ξ =
              (∑ k ∈ Sfin, realFourier (φ k) ξ) * realFourier g ξ := by
            dsimp only [gsum]
            unfold realFourier
            simp_rw [Finset.mul_sum]
            rw [integral_finsetSum Sfin fun k _ =>
              integrable_exp_mul (realFourier_convolution (hφ_int k) hg).1 ξ]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            exact (realFourier_convolution (hφ_int k) hg).2.2 ξ
          rw [hsub, hsum_hat]
          by_cases hband : |ξ| ≤ R
          · have hMh : (M : ℝ) * h = R := by dsimp [h]; exact mul_div_cancel₀ R hM_pos.ne'
            have hξ_mem : ξ ∈ Icc (-(M : ℝ) * h) ((M : ℝ) * h) := by
              rw [abs_le] at hband; exact ⟨by linarith, by linarith⟩
            have h1 : ∑ k ∈ Sfin, realFourier (φ k) ξ = 1 := by
              simp_rw [hφ_hat]
              rw [← Complex.ofReal_sum, sum_hat_partition_of_unity hh_pos M hξ_mem,
                Complex.ofReal_one]
            rw [h1, one_mul, sub_self]
          · push Not at hband
            rw [hsupp ξ hband, mul_zero, sub_zero]
        have hae := realFourier_injective_ae hdiff hzero
        filter_upwards [hae] with x hx
        exact sub_eq_zero.mp hx
      have hto_eq : toL1 hg = ∑ k ∈ Sfin, toL1 (realFourier_convolution (hφ_int k) hg).1 := by
        rw [toL1_congr_ae hg hgsum_int hae_sum]
        exact toL1_finsetSum Sfin (fun k x => ∫ y : ℝ, φ k y * g (x - y) ∂volume)
          (fun k => (realFourier_convolution (hφ_int k) hg).1)
      rw [hto_eq]
      exact (translateSpan hf).topologicalClosure.sum_mem hpiece_mem
    rw [eq_top_iff]
    intro G _
    have hG_int : Integrable (G : ℝ → ℂ) volume := lp_integrable G
    have hG_eq : G = toL1 hG_int := by
      unfold toL1
      exact (Lp.toLp_coeFn G (memLp_one_iff_integrable.mpr hG_int)).symm
    rw [hG_eq]
    have hfm_int : ∀ n : ℕ, Integrable (fejerMean ((n : ℝ) + 1) (G : ℝ → ℂ)) volume := by
      intro n
      have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hk : Integrable (fun t : ℝ => ((((n : ℝ) + 1) * fejerKernel (((n : ℝ) + 1) * t) : ℝ) : ℂ))
          volume := ((integrable_fejerKernel.comp_mul_left' hN.ne').const_mul _).ofReal
      have hconv := (realFourier_convolution hk hG_int).1
      refine hconv.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [fejerMean_eq_convolution hG_int hN x]
      have hsub := MeasureTheory.integral_sub_left_eq_self
        (fun y : ℝ => ((((n : ℝ) + 1) * fejerKernel (((n : ℝ) + 1) * y) : ℝ) : ℂ) * G (x - y))
        volume x
      rw [← hsub]
      congr 1; funext y
      rw [sub_sub_cancel, Complex.real_smul]
    have hfm_mem : ∀ n : ℕ,
        toL1 (hfm_int n) ∈ (translateSpan hf).topologicalClosure := by
      intro n
      have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      refine hcompact_mem (hfm_int n) ((n : ℝ) + 1) hN fun ξ hξ => ?_
      have hk : Integrable (fun t : ℝ => ((((n : ℝ) + 1) * fejerKernel (((n : ℝ) + 1) * t) : ℝ) : ℂ))
          volume := ((integrable_fejerKernel.comp_mul_left' hN.ne').const_mul _).ofReal
      have hconv_eq : fejerMean ((n : ℝ) + 1) (G : ℝ → ℂ) =
          fun x => ∫ y : ℝ, ((((n : ℝ) + 1) * fejerKernel (((n : ℝ) + 1) * y) : ℝ) : ℂ) *
            G (x - y) ∂volume := by
        funext x
        rw [fejerMean_eq_convolution hG_int hN x]
        have hsub := MeasureTheory.integral_sub_left_eq_self
          (fun y : ℝ => ((((n : ℝ) + 1) * fejerKernel (((n : ℝ) + 1) * y) : ℝ) : ℂ) * G (x - y))
          volume x
        rw [← hsub]
        congr 1; funext y; rw [sub_sub_cancel, Complex.real_smul]
      rw [hconv_eq, (realFourier_convolution hk hG_int).2.2 ξ,
        realFourier_scaled_fejerKernel hN ξ]
      have h1 : 1 < |ξ / ((n : ℝ) + 1)| := by
        rw [abs_div, abs_of_pos hN, one_lt_div hN]; exact hξ
      simp [max_eq_right (by linarith : 1 - |ξ / ((n : ℝ) + 1)| ≤ 0)]
    have hlim_fm : Tendsto (fun n : ℕ => toL1 (hfm_int n)) atTop (𝓝 (toL1 hG_int)) := by
      have hfe := (tendsto_eLpNorm_sub_fejerMean hG_int).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds :
          Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop)
      have hdist_lim : Tendsto (fun n : ℕ => dist (toL1 (hfm_int n)) (toL1 hG_int)) atTop (𝓝 0) := by
        have htr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hfe
        simp only [ENNReal.toReal_zero, Function.comp_def] at htr
        have hed : (fun n : ℕ => dist (toL1 (hfm_int n)) (toL1 hG_int)) =
            fun n : ℕ => (eLpNorm (fun x : ℝ => (G : ℝ → ℂ) x -
              fejerMean ((n : ℝ) + 1) (G : ℝ → ℂ) x) 1 volume).toReal := by
          funext n
          rw [dist_edist, edist_comm]
          congr 1
          unfold toL1
          exact Lp.edist_toLp_toLp (G : ℝ → ℂ) (fejerMean ((n : ℝ) + 1) (G : ℝ → ℂ)) _ _
        rwa [hed]
      exact tendsto_iff_dist_tendsto_zero.mpr hdist_lim
    exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hlim_fm
      (Eventually.of_forall hfm_mem)

/-- **Wiener '32 Classical Bounded-Signal Tauberian Theorem (`wiener32_tauberian_bounded`):**
if `f ∈ L¹(ℝ; ℂ)` has nonvanishing Fourier transform (`∀ ξ, realFourier f ξ ≠ 0`), `φ : ℝ → ℂ` is
bounded `AEStronglyMeasurable` (`∀ᵐ t, ‖φ t‖ ≤ K`), and `(f * φ)(t) → L * ∫ f` as `t → ∞`, then
`(g * φ)(t) → L * ∫ g` as `t → ∞` for EVERY `g ∈ L¹(ℝ; ℂ)`. -/
theorem wiener32_tauberian_bounded {f : ℝ → ℂ} (hf : Integrable f volume)
    (hne : ∀ ξ : ℝ, realFourier f ξ ≠ 0)
    {φ : ℝ → ℂ} (hφm : AEStronglyMeasurable φ volume) {K : ℝ} (hK : ∀ᵐ t ∂volume, ‖φ t‖ ≤ K)
    {L : ℂ}
    (hlim : Tendsto (PNP.VetterliKovacevicBIBOConvolutionCore.biboConv f φ) atTop
      (𝓝 (L * ∫ τ : ℝ, f τ ∂volume)))
    {g : ℝ → ℂ} (hg : Integrable g volume) :
    Tendsto (PNP.VetterliKovacevicBIBOConvolutionCore.biboConv g φ) atTop
      (𝓝 (L * ∫ τ : ℝ, g τ ∂volume)) := by
  have hK_nn : 0 ≤ K := PNP.VetterliKovacevicBIBOConvolutionCore.nonneg_of_ae_norm_le hK
  have hspan_ok : ∀ G ∈ translateSpan hf,
      Tendsto (PNP.VetterliKovacevicBIBOConvolutionCore.biboConv (G : ℝ → ℂ) φ) atTop
        (𝓝 (L * ∫ τ : ℝ, (G : ℝ → ℂ) τ ∂volume)) := by
    intro G hG
    unfold translateSpan at hG
    refine Submodule.span_induction
      (p := fun (G : Lp ℂ 1 (volume : Measure ℝ)) _ =>
        Tendsto (PNP.VetterliKovacevicBIBOConvolutionCore.biboConv (G : ℝ → ℂ) φ) atTop
          (𝓝 (L * ∫ τ : ℝ, (G : ℝ → ℂ) τ ∂volume))) ?_ ?_ ?_ ?_ hG
    · rintro G ⟨a, rfl⟩
      have hae : ((DomAddAct.mk (-a) +ᵥ toL1 hf : Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
          fun x => f (x - a) := by
        rw [translate_toL1 hf a]
        exact (memLp_one_iff_integrable.mpr (hf.comp_sub_right a)).coeFn_toLp
      have hint_eq : ∫ τ : ℝ, ((DomAddAct.mk (-a) +ᵥ toL1 hf : Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) τ
          ∂volume = ∫ τ : ℝ, f τ ∂volume := by
        rw [integral_congr_ae hae, integral_sub_right_eq_self f a]
      rw [hint_eq]
      have hconv_eq : PNP.VetterliKovacevicBIBOConvolutionCore.biboConv
          ((DomAddAct.mk (-a) +ᵥ toL1 hf : Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) φ =
          fun t => PNP.VetterliKovacevicBIBOConvolutionCore.biboConv f φ (t - a) := by
        funext t
        rw [PNP.VetterliKovacevicBIBOConvolutionCore.biboConv_congr_ae hae EventuallyEq.rfl t]
        unfold PNP.VetterliKovacevicBIBOConvolutionCore.biboConv
        have hchg := MeasureTheory.integral_sub_right_eq_self (μ := volume)
          (fun τ : ℝ => f τ • φ (t - a - τ)) a
        rw [← hchg]
        congr 1; funext τ; congr 2; ring
      rw [hconv_eq]
      exact hlim.comp (tendsto_atTop_add_const_right atTop (-a) tendsto_id)
    · have hae0 : ((0 : Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 0 := Lp.coeFn_zero _ _ _
      have hint0 : ∫ τ : ℝ, ((0 : Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) τ ∂volume = 0 := by
        rw [integral_congr_ae hae0]
        simp
      have hconv0 : PNP.VetterliKovacevicBIBOConvolutionCore.biboConv
          ((0 : Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) φ = fun _ => 0 := by
        funext t
        rw [PNP.VetterliKovacevicBIBOConvolutionCore.biboConv_congr_ae hae0 EventuallyEq.rfl t]
        simp [PNP.VetterliKovacevicBIBOConvolutionCore.biboConv]
      rw [hint0, mul_zero, hconv0]
      exact tendsto_const_nhds
    · intro x y _ _ hx hy
      have hae : ((x + y : Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
          fun τ => (x : ℝ → ℂ) τ + (y : ℝ → ℂ) τ := Lp.coeFn_add x y
      have hint_add : ∫ τ : ℝ, ((x + y : Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) τ ∂volume =
          (∫ τ : ℝ, (x : ℝ → ℂ) τ ∂volume) + ∫ τ : ℝ, (y : ℝ → ℂ) τ ∂volume := by
        rw [integral_congr_ae hae, integral_add (lp_integrable x) (lp_integrable y)]
      have hconv_add : PNP.VetterliKovacevicBIBOConvolutionCore.biboConv
          ((x + y : Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) φ =
          fun t => PNP.VetterliKovacevicBIBOConvolutionCore.biboConv (x : ℝ → ℂ) φ t +
            PNP.VetterliKovacevicBIBOConvolutionCore.biboConv (y : ℝ → ℂ) φ t := by
        funext t
        rw [PNP.VetterliKovacevicBIBOConvolutionCore.biboConv_congr_ae hae EventuallyEq.rfl t]
        unfold PNP.VetterliKovacevicBIBOConvolutionCore.biboConv
        simp_rw [add_smul]
        exact integral_add
          (PNP.VetterliKovacevicBIBOConvolutionCore.integrable_bibo_integrand (lp_integrable x) hφm hK t)
          (PNP.VetterliKovacevicBIBOConvolutionCore.integrable_bibo_integrand (lp_integrable y) hφm hK t)
      rw [hint_add, mul_add, hconv_add]
      exact hx.add hy
    · intro c x _ hx
      have hae : ((c • x : Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
          fun τ => c * (x : ℝ → ℂ) τ := Lp.coeFn_smul c x
      have hint_smul : ∫ τ : ℝ, ((c • x : Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) τ ∂volume =
          c * ∫ τ : ℝ, (x : ℝ → ℂ) τ ∂volume := by
        rw [integral_congr_ae hae, integral_const_mul]
      have hconv_smul : PNP.VetterliKovacevicBIBOConvolutionCore.biboConv
          ((c • x : Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) φ =
          fun t => c * PNP.VetterliKovacevicBIBOConvolutionCore.biboConv (x : ℝ → ℂ) φ t := by
        funext t
        rw [PNP.VetterliKovacevicBIBOConvolutionCore.biboConv_congr_ae hae EventuallyEq.rfl t]
        unfold PNP.VetterliKovacevicBIBOConvolutionCore.biboConv
        simp_rw [smul_eq_mul, mul_assoc, integral_const_mul]
      rw [hint_smul, show L * (c * ∫ τ : ℝ, (x : ℝ → ℂ) τ ∂volume) =
          c * (L * ∫ τ : ℝ, (x : ℝ → ℂ) τ ∂volume) by ring, hconv_smul]
      exact hx.const_mul c
  have hdense := (wiener32_l1_translate_span_iff hf).mpr hne
  have hmem : toL1 hg ∈ (translateSpan hf).topologicalClosure := by rw [hdense]; trivial
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := K + ‖L‖ + 1
  have hC_pos : 0 < C := by positivity
  have hmem' : toL1 hg ∈ closure (translateSpan hf : Set (Lp ℂ 1 (volume : Measure ℝ))) := hmem
  rw [Metric.mem_closure_iff] at hmem'
  obtain ⟨H, hH_mem, hH_dist⟩ := hmem' (ε / (3 * C)) (by positivity)
  have hH_int : Integrable (H : ℝ → ℂ) volume := lp_integrable H
  have hdiff_l1 : ∫ τ : ℝ, ‖g τ - (H : ℝ → ℂ) τ‖ ∂volume < ε / (3 * C) := by
    have hnorm : ∫ τ : ℝ, ‖g τ - (H : ℝ → ℂ) τ‖ ∂volume = ‖toL1 hg - H‖ := by
      have heq : toL1 hg - H = toL1 (hg.sub hH_int) := by
        have hH : H = toL1 hH_int := (Lp.toLp_coeFn H (memLp_one_iff_integrable.mpr hH_int)).symm
        conv_lhs => rw [hH]
        unfold toL1
        exact (MemLp.toLp_sub _ _).symm
      rw [heq, norm_toL1]
      rfl
    rw [hnorm, ← dist_eq_norm]
    exact hH_dist
  have hH_lim := hspan_ok H hH_mem
  rw [Metric.tendsto_atTop] at hH_lim
  obtain ⟨T, hT⟩ := hH_lim (ε / 3) (by positivity)
  refine ⟨T, fun t ht => ?_⟩
  have h1 : ‖PNP.VetterliKovacevicBIBOConvolutionCore.biboConv g φ t -
      PNP.VetterliKovacevicBIBOConvolutionCore.biboConv (H : ℝ → ℂ) φ t‖ ≤
      (∫ τ : ℝ, ‖g τ - (H : ℝ → ℂ) τ‖ ∂volume) * K := by
    have hsub : PNP.VetterliKovacevicBIBOConvolutionCore.biboConv g φ t -
        PNP.VetterliKovacevicBIBOConvolutionCore.biboConv (H : ℝ → ℂ) φ t =
        PNP.VetterliKovacevicBIBOConvolutionCore.biboConv (fun τ => g τ - (H : ℝ → ℂ) τ) φ t := by
      unfold PNP.VetterliKovacevicBIBOConvolutionCore.biboConv
      rw [← integral_sub
        (PNP.VetterliKovacevicBIBOConvolutionCore.integrable_bibo_integrand hg hφm hK t)
        (PNP.VetterliKovacevicBIBOConvolutionCore.integrable_bibo_integrand hH_int hφm hK t)]
      congr 1; funext τ; rw [sub_smul]
    rw [hsub]
    exact PNP.VetterliKovacevicBIBOConvolutionCore.norm_biboConv_le (hg.sub hH_int) hφm hK t
  have h2 : ‖L * ∫ τ : ℝ, (H : ℝ → ℂ) τ ∂volume - L * ∫ τ : ℝ, g τ ∂volume‖ ≤
      ‖L‖ * ∫ τ : ℝ, ‖g τ - (H : ℝ → ℂ) τ‖ ∂volume := by
    rw [← mul_sub, ← integral_sub hH_int hg, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg L)
    calc
      ‖∫ τ : ℝ, ((H : ℝ → ℂ) τ - g τ) ∂volume‖
        ≤ ∫ τ : ℝ, ‖(H : ℝ → ℂ) τ - g τ‖ ∂volume := norm_integral_le_integral_norm _
      _ = ∫ τ : ℝ, ‖g τ - (H : ℝ → ℂ) τ‖ ∂volume := by
        congr 1; funext τ; exact norm_sub_rev _ _
  have h3 := hT t ht
  rw [dist_eq_norm] at h3 ⊢
  have htri : ‖PNP.VetterliKovacevicBIBOConvolutionCore.biboConv g φ t -
      L * ∫ τ : ℝ, g τ ∂volume‖ ≤
      ‖PNP.VetterliKovacevicBIBOConvolutionCore.biboConv g φ t -
        PNP.VetterliKovacevicBIBOConvolutionCore.biboConv (H : ℝ → ℂ) φ t‖ +
      ‖PNP.VetterliKovacevicBIBOConvolutionCore.biboConv (H : ℝ → ℂ) φ t -
        L * ∫ τ : ℝ, (H : ℝ → ℂ) τ ∂volume‖ +
      ‖L * ∫ τ : ℝ, (H : ℝ → ℂ) τ ∂volume - L * ∫ τ : ℝ, g τ ∂volume‖ := by
    calc
      ‖PNP.VetterliKovacevicBIBOConvolutionCore.biboConv g φ t - L * ∫ τ : ℝ, g τ ∂volume‖
        = ‖(PNP.VetterliKovacevicBIBOConvolutionCore.biboConv g φ t -
              PNP.VetterliKovacevicBIBOConvolutionCore.biboConv (H : ℝ → ℂ) φ t) +
            ((PNP.VetterliKovacevicBIBOConvolutionCore.biboConv (H : ℝ → ℂ) φ t -
              L * ∫ τ : ℝ, (H : ℝ → ℂ) τ ∂volume) +
            (L * ∫ τ : ℝ, (H : ℝ → ℂ) τ ∂volume - L * ∫ τ : ℝ, g τ ∂volume))‖ := by ring_nf
      _ ≤ _ := by
        refine (norm_add_le _ _).trans ?_
        linarith [norm_add_le
          (PNP.VetterliKovacevicBIBOConvolutionCore.biboConv (H : ℝ → ℂ) φ t -
            L * ∫ τ : ℝ, (H : ℝ → ℂ) τ ∂volume)
          (L * ∫ τ : ℝ, (H : ℝ → ℂ) τ ∂volume - L * ∫ τ : ℝ, g τ ∂volume)]
  have hsum12 : (∫ τ : ℝ, ‖g τ - (H : ℝ → ℂ) τ‖ ∂volume) * K +
      ‖L‖ * ∫ τ : ℝ, ‖g τ - (H : ℝ → ℂ) τ‖ ∂volume < ε / 3 := by
    have hfac : (∫ τ : ℝ, ‖g τ - (H : ℝ → ℂ) τ‖ ∂volume) * K +
        ‖L‖ * ∫ τ : ℝ, ‖g τ - (H : ℝ → ℂ) τ‖ ∂volume =
        (K + ‖L‖) * ∫ τ : ℝ, ‖g τ - (H : ℝ → ℂ) τ‖ ∂volume := by ring
    rw [hfac]
    have hKL_lt : K + ‖L‖ < C := by dsimp [C]; linarith
    have hnn : 0 ≤ ∫ τ : ℝ, ‖g τ - (H : ℝ → ℂ) τ‖ ∂volume := integral_nonneg fun _ => norm_nonneg _
    calc
      (K + ‖L‖) * ∫ τ : ℝ, ‖g τ - (H : ℝ → ℂ) τ‖ ∂volume
        ≤ C * ∫ τ : ℝ, ‖g τ - (H : ℝ → ℂ) τ‖ ∂volume :=
          mul_le_mul_of_nonneg_right hKL_lt.le hnn
      _ < C * (ε / (3 * C)) := mul_lt_mul_of_pos_left hdiff_l1 hC_pos
      _ = ε / 3 := by field_simp
  linarith

end WienerTauberian

end PNP.FejerRealLineL1FourierCore
