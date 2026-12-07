/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bobkov's Discrete Cube Isoperimetric Inequality and Gaussian Tensorization Core

This module formalizes the discrete two-point inequality and Boolean cube tensorization theorem of
Sergey G. Bobkov, *"An isoperimetric inequality on the discrete cube, and an elementary proof of the
isoperimetric inequality in Gauss space"*, *The Annals of Probability* **25**(1):206–214 (1997),
`doi:10.1214/aop/1024404285`.

This formalization acknowledges open-source Lean 4 prior art in:
- `https://github.com/google-deepmind/formal-papers` (`Bobkov.lean`, `BorellTsirelson.lean`,
  `HarperIsoperimetry.lean`)
- `https://github.com/cslib-community/cslib-frontier` (`EdgeIsoperimetry.lean`, `KahnKalaiLinial.lean`)
- `https://github.com/TauCetiProject/TauCeti` (`IsoperimetricProfile.lean`, `EdgeIsoperimetric.lean`)
- `https://github.com/facebookresearch/atlas-lean` (`Poincare.lean`)

## Main Definitions & Results

1. **Standard Gaussian Density, CDF, Quantile, and Isoperimetric Profile (`Section 1`):**
   - `stdGaussianPDF`, `stdGaussianCDF`, `stdGaussianQuantile`, and `gaussianIsoProfile`
     (`I(p) = φ(Φ⁻¹(p))` on `(0, 1)`, `0` outside).
   - Analytic identities: `gaussianIsoProfile_one_sub`, `hasDerivAt_gaussianIsoProfile`
     (`I'(p) = -Φ⁻¹(p)`), `gaussianIsoProfile_mul_secondDeriv` (`I(p) * I''(p) = -1`), and boundary
     continuity `continuousOn_gaussianIsoProfile`.
2. **Bobkov's Two-Point Inequality (`Section 2`):**
   - `bobkov_two_point`: for all `a, b ∈ [0, 1]`,
     `I((a + b) / 2) ≤ (√(I(a)^2 + ((b - a) / 2)^2) + √(I(b)^2 + ((b - a) / 2)^2)) / 2`,
     proved elementarily via convexity of `1 / φ` and Cauchy–Schwarz on `[Φ⁻¹(x-t), Φ⁻¹(x+t)]`.
3. **Boolean Cube `{0, 1}^n` Tensorization & Poincaré Comparison (`Section 3`):**
   - `bobkov_cube_tensorization`: inductive tensorization on `Fin n → Bool` with `L²` gradient
     `cubeGradNorm`.
   - `bobkov_cube_set_isoperimetry`: specialization to indicator functions of `A : Finset (Fin n → Bool)`.
   - `gaussianIsoProfile_ge_mills`, `bobkov_rate_log_lower_bound`, and
     `bobkov_beats_l1_poincare_asymptotic`: Mill's ratio separation proving that Bobkov's
     isoperimetric bound beats `L¹` Poincaré `2 μ (1 - μ)` by `Ω(√(log(1/μ)))`, plus concrete
     sparse Hamming-ball witnesses (`sparse_hammingBall_zero_beats_poincare`,
     `sparse_hammingBall_one_beats_poincare`).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace PNP.Bobkov97

section GaussianProfile

/-- Standard normal probability density `φ(x) = (√(2π))⁻¹ exp(-x² / 2)`. -/
noncomputable def stdGaussianPDF (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x

/-- Explicit closed form of `stdGaussianPDF`. -/
lemma stdGaussianPDF_eq (x : ℝ) :
    stdGaussianPDF x = (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [stdGaussianPDF, gaussianPDFReal]

/-- `stdGaussianPDF` is strictly positive everywhere. -/
lemma stdGaussianPDF_pos (x : ℝ) : 0 < stdGaussianPDF x := by
  simpa [stdGaussianPDF] using gaussianPDFReal_pos 0 1 x one_ne_zero

/-- `stdGaussianPDF` is nonnegative everywhere. -/
lemma stdGaussianPDF_nonneg (x : ℝ) : 0 ≤ stdGaussianPDF x :=
  (stdGaussianPDF_pos x).le

/-- `stdGaussianPDF` is nonzero everywhere. -/
lemma stdGaussianPDF_ne_zero (x : ℝ) : stdGaussianPDF x ≠ 0 :=
  (stdGaussianPDF_pos x).ne'

/-- `stdGaussianPDF` is an even function. -/
lemma stdGaussianPDF_neg (x : ℝ) : stdGaussianPDF (-x) = stdGaussianPDF x := by
  simp [stdGaussianPDF_eq]

/-- Derivative of `stdGaussianPDF` at `x`: `φ'(x) = -x * φ(x)`. -/
lemma hasDerivAt_stdGaussianPDF (x : ℝ) :
    HasDerivAt stdGaussianPDF (-x * stdGaussianPDF x) x := by
  have hsq : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    convert (hpow.neg.div_const 2) using 1
    ring
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2))
      (Real.exp (-x ^ 2 / 2) * (-x)) x := hsq.exp
  have hmul := hexp.const_mul (√(2 * Real.pi))⁻¹
  convert hmul using 1
  · ext t
    exact stdGaussianPDF_eq t
  · rw [stdGaussianPDF_eq x]
    ring

/-- `stdGaussianPDF` is continuous everywhere. -/
lemma continuous_stdGaussianPDF : Continuous stdGaussianPDF :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_stdGaussianPDF x).continuousAt

/-- `stdGaussianPDF` is integrable on `ℝ`. -/
lemma integrable_stdGaussianPDF : Integrable stdGaussianPDF :=
  integrable_gaussianPDFReal 0 1

/-- The total integral of `stdGaussianPDF` on `ℝ` is `1`. -/
lemma integral_stdGaussianPDF_eq_one : ∫ x, stdGaussianPDF x = 1 :=
  integral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- `stdGaussianPDF` tends to `0` at `+∞` and `-∞`. -/
lemma tendsto_stdGaussianPDF_atTop : Tendsto stdGaussianPDF atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ => -x ^ 2 / 2) atTop atBot := by
    have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hhalf : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
      Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hsq
    have hneg : Tendsto (fun x : ℝ => -(x ^ 2 / 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hhalf
    simpa [neg_div] using hneg
  have hexp : Tendsto (fun x : ℝ => Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hpow
  have hmul := hexp.const_mul (√(2 * Real.pi))⁻¹
  have hfun : (fun x : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) = stdGaussianPDF := by
    ext x
    exact (stdGaussianPDF_eq x).symm
  rw [hfun] at hmul
  simpa using hmul

/-- `stdGaussianPDF` tends to `0` at `-∞`. -/
lemma tendsto_stdGaussianPDF_atBot : Tendsto stdGaussianPDF atBot (𝓝 0) := by
  have hcomp : stdGaussianPDF = fun x => stdGaussianPDF (-x) := by
    ext x
    exact (stdGaussianPDF_neg x).symm
  rw [hcomp]
  exact tendsto_stdGaussianPDF_atTop.comp tendsto_neg_atBot_atTop

/-- Standard normal cumulative distribution function `Φ(x)`. -/
noncomputable def stdGaussianCDF (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

/-- Express `stdGaussianCDF x` as the improper integral `∫ t in Iic x, stdGaussianPDF t`. -/
lemma stdGaussianCDF_eq_integral_Iic (x : ℝ) :
    stdGaussianCDF x = ∫ t in Iic x, stdGaussianPDF t := by
  have hcdf : stdGaussianCDF x = (gaussianReal 0 1).real (Iic x) :=
    cdf_eq_real (gaussianReal 0 1) x
  have happly := gaussianReal_apply_eq_integral 0 one_ne_zero (Iic x)
  have hreal : (gaussianReal 0 1).real (Iic x) =
      (ENNReal.ofReal (∫ t in Iic x, stdGaussianPDF t)).toReal := by
    rw [measureReal_def, happly]
    rfl
  rw [hcdf, hreal, ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Iic fun _ _ => stdGaussianPDF_nonneg _

/-- Difference of `stdGaussianCDF` values expressed as an interval integral. -/
lemma stdGaussianCDF_sub_eq_intervalIntegral (a b : ℝ) :
    stdGaussianCDF b - stdGaussianCDF a = ∫ t in a..b, stdGaussianPDF t := by
  rw [stdGaussianCDF_eq_integral_Iic b, stdGaussianCDF_eq_integral_Iic a]
  exact intervalIntegral.integral_Iic_sub_Iic
    integrable_stdGaussianPDF.integrableOn integrable_stdGaussianPDF.integrableOn

/-- Fundamental Theorem of Calculus for `stdGaussianCDF`: `Φ'(x) = φ(x)`. -/
lemma hasDerivAt_stdGaussianCDF (x : ℝ) :
    HasDerivAt stdGaussianCDF (stdGaussianPDF x) x := by
  have hfun : stdGaussianCDF = fun y => stdGaussianCDF 0 + ∫ t in (0 : ℝ)..y, stdGaussianPDF t := by
    ext y
    rw [← stdGaussianCDF_sub_eq_intervalIntegral 0 y]
    ring
  rw [hfun]
  have hint := intervalIntegral.integral_hasDerivAt_right
    (continuous_stdGaussianPDF.intervalIntegrable 0 x)
    (continuous_stdGaussianPDF.stronglyMeasurableAtFilter _ _)
    continuous_stdGaussianPDF.continuousAt
  simpa using hint.const_add (stdGaussianCDF 0)

/-- `stdGaussianCDF` is continuous everywhere. -/
lemma continuous_stdGaussianCDF : Continuous stdGaussianCDF :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_stdGaussianCDF x).continuousAt

/-- `stdGaussianCDF` is strictly increasing on `ℝ`. -/
lemma strictMono_stdGaussianCDF : StrictMono stdGaussianCDF := by
  intro a b hab
  rw [← sub_pos, stdGaussianCDF_sub_eq_intervalIntegral a b]
  exact intervalIntegral.integral_pos hab continuous_stdGaussianPDF.continuousOn
    (fun _ _ => stdGaussianPDF_nonneg _) ⟨a, left_mem_Icc.2 hab.le, stdGaussianPDF_pos a⟩

/-- `stdGaussianCDF` is nonnegative everywhere. -/
lemma stdGaussianCDF_nonneg (x : ℝ) : 0 ≤ stdGaussianCDF x :=
  cdf_nonneg (gaussianReal 0 1) x

/-- `stdGaussianCDF` is at most `1` everywhere. -/
lemma stdGaussianCDF_le_one (x : ℝ) : stdGaussianCDF x ≤ 1 :=
  cdf_le_one (gaussianReal 0 1) x

/-- `stdGaussianCDF` tends to `0` at `-∞`. -/
lemma tendsto_stdGaussianCDF_atBot : Tendsto stdGaussianCDF atBot (𝓝 0) :=
  tendsto_cdf_atBot (gaussianReal 0 1)

/-- `stdGaussianCDF` tends to `1` at `+∞`. -/
lemma tendsto_stdGaussianCDF_atTop : Tendsto stdGaussianCDF atTop (𝓝 1) :=
  tendsto_cdf_atTop (gaussianReal 0 1)

/-- `stdGaussianCDF` is strictly positive everywhere. -/
lemma stdGaussianCDF_pos (x : ℝ) : 0 < stdGaussianCDF x :=
  lt_of_le_of_lt (stdGaussianCDF_nonneg (x - 1)) (strictMono_stdGaussianCDF (sub_one_lt x))

/-- `stdGaussianCDF` is strictly less than `1` everywhere. -/
lemma stdGaussianCDF_lt_one (x : ℝ) : stdGaussianCDF x < 1 :=
  lt_of_lt_of_le (strictMono_stdGaussianCDF (lt_add_one x)) (stdGaussianCDF_le_one (x + 1))

/-- Symmetry identity `Φ(x) + Φ(-x) = 1`. -/
lemma stdGaussianCDF_add_neg (x : ℝ) : stdGaussianCDF x + stdGaussianCDF (-x) = 1 := by
  let S : ℝ → ℝ := fun t => stdGaussianCDF t + stdGaussianCDF (-t)
  have hderiv : ∀ t : ℝ, HasDerivAt S 0 t := by
    intro t
    have h1 := hasDerivAt_stdGaussianCDF t
    have h2 : HasDerivAt (fun y : ℝ => stdGaussianCDF (-y)) (-stdGaussianPDF t) t := by
      have hc := (hasDerivAt_stdGaussianCDF (-t)).comp t (hasDerivAt_neg t)
      have hval : stdGaussianPDF (-t) * (-1) = -stdGaussianPDF t := by
        rw [stdGaussianPDF_neg]
        ring
      simpa [Function.comp_def, hval] using hc
    convert h1.add h2 using 1
    ring
  have hS_eq : ∀ t : ℝ, S t = S 0 := fun t => is_const_of_deriv_eq_zero
    (fun u => (hderiv u).differentiableAt) (fun u => (hderiv u).deriv) t 0
  have hlim : Tendsto S atTop (𝓝 (1 + 0)) :=
    tendsto_stdGaussianCDF_atTop.add (tendsto_stdGaussianCDF_atBot.comp tendsto_neg_atTop_atBot)
  have hconst_lim : Tendsto (fun _ : ℝ => S 0) atTop (𝓝 (S 0)) := tendsto_const_nhds
  have hlim' : Tendsto (fun _ : ℝ => S 0) atTop (𝓝 1) := by
    have htmp : (fun _ : ℝ => S 0) = S := by
      ext t
      exact (hS_eq t).symm
    rw [htmp]
    simpa using hlim
  have hS0 : S 0 = 1 := tendsto_nhds_unique hconst_lim hlim'
  change S x = 1
  rw [hS_eq x, hS0]

/-- `Φ(-x) = 1 - Φ(x)`. -/
lemma stdGaussianCDF_neg (x : ℝ) : stdGaussianCDF (-x) = 1 - stdGaussianCDF x := by
  linarith [stdGaussianCDF_add_neg x]

/-- `Φ(0) = 1 / 2`. -/
lemma stdGaussianCDF_zero : stdGaussianCDF 0 = 1 / 2 := by
  have h := stdGaussianCDF_add_neg 0
  simp only [neg_zero] at h
  linarith

/-- Every probability `p ∈ (0, 1)` is attained by `stdGaussianCDF`. -/
lemma stdGaussianCDF_surjective_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ x : ℝ, stdGaussianCDF x = p := by
  have hbot : ∀ᶠ x in atBot, stdGaussianCDF x < p :=
    (tendsto_stdGaussianCDF_atBot.eventually (gt_mem_nhds hp0))
  have htop : ∀ᶠ x in atTop, p < stdGaussianCDF x :=
    (tendsto_stdGaussianCDF_atTop.eventually (lt_mem_nhds hp1))
  obtain ⟨a, ha⟩ := hbot.exists
  obtain ⟨b, hb⟩ := htop.exists
  have hab : a ≤ b := by
    by_contra hba
    have hle : b ≤ a := le_of_not_ge hba
    linarith [strictMono_stdGaussianCDF.monotone hle]
  obtain ⟨x, _, hx⟩ :=
    intermediate_value_Icc hab continuous_stdGaussianCDF.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨x, hx⟩

/-- Inverse standard normal CDF `Φ⁻¹(p)` on `(0, 1)` (extended by `0` outside `(0, 1)`). -/
noncomputable def stdGaussianQuantile (p : ℝ) : ℝ :=
  if h : 0 < p ∧ p < 1 then Classical.choose (stdGaussianCDF_surjective_Ioo h.1 h.2) else 0

/-- `Φ(Φ⁻¹(p)) = p` for `p ∈ (0, 1)`. -/
lemma stdGaussianCDF_stdGaussianQuantile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    stdGaussianCDF (stdGaussianQuantile p) = p := by
  have h : 0 < p ∧ p < 1 := ⟨hp0, hp1⟩
  simp only [stdGaussianQuantile, h]
  exact Classical.choose_spec (stdGaussianCDF_surjective_Ioo hp0 hp1)

/-- `Φ⁻¹(Φ(x)) = x` for all `x : ℝ`. -/
lemma stdGaussianQuantile_stdGaussianCDF (x : ℝ) :
    stdGaussianQuantile (stdGaussianCDF x) = x := by
  have hx0 : 0 < stdGaussianCDF x := stdGaussianCDF_pos x
  have hx1 : stdGaussianCDF x < 1 := stdGaussianCDF_lt_one x
  exact strictMono_stdGaussianCDF.injective (stdGaussianCDF_stdGaussianQuantile hx0 hx1)

/-- Reflection symmetry `Φ⁻¹(1 - p) = -Φ⁻¹(p)` on `(0, 1)`. -/
lemma stdGaussianQuantile_one_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    stdGaussianQuantile (1 - p) = -stdGaussianQuantile p := by
  apply strictMono_stdGaussianCDF.injective
  rw [stdGaussianCDF_stdGaussianQuantile (sub_pos.2 hp1) (sub_lt_self 1 hp0),
    stdGaussianCDF_neg, stdGaussianCDF_stdGaussianQuantile hp0 hp1]

/-- `Φ⁻¹(1 / 2) = 0`. -/
lemma stdGaussianQuantile_half : stdGaussianQuantile (1 / 2) = 0 := by
  apply strictMono_stdGaussianCDF.injective
  rw [stdGaussianCDF_stdGaussianQuantile (by norm_num) (by norm_num), stdGaussianCDF_zero]

/-- `stdGaussianQuantile` is strictly increasing on `(0, 1)`. -/
lemma strictMonoOn_stdGaussianQuantile : StrictMonoOn stdGaussianQuantile (Ioo 0 1) := by
  intro p hp q hq hpq
  by_contra hle
  have hqp : stdGaussianQuantile q ≤ stdGaussianQuantile p := le_of_not_gt hle
  have hc := strictMono_stdGaussianCDF.monotone hqp
  rw [stdGaussianCDF_stdGaussianQuantile hq.1 hq.2,
    stdGaussianCDF_stdGaussianQuantile hp.1 hp.2] at hc
  linarith

/-- Sign of `stdGaussianQuantile p` relative to `1 / 2`. -/
lemma stdGaussianQuantile_le_zero_of_le_half {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    stdGaussianQuantile p ≤ 0 := by
  rw [← stdGaussianQuantile_stdGaussianCDF 0, stdGaussianCDF_zero]
  rcases eq_or_lt_of_le hp1 with rfl | hlt
  · exact le_rfl
  · exact (strictMonoOn_stdGaussianQuantile ⟨hp0, by linarith⟩
      ⟨by norm_num, by norm_num⟩ hlt).le

/-- Derivative of `Φ⁻¹` on `(0, 1)`: `(Φ⁻¹)'(p) = (φ(Φ⁻¹(p)))⁻¹`. -/
lemma hasDerivAt_stdGaussianQuantile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt stdGaussianQuantile (stdGaussianPDF (stdGaussianQuantile p))⁻¹ p := by
  let u := stdGaussianQuantile p
  have hΦ : HasDerivAt stdGaussianCDF (stdGaussianPDF u) u := hasDerivAt_stdGaussianCDF u
  have hΦ_ne : stdGaussianPDF u ≠ 0 := stdGaussianPDF_ne_zero u
  have hcont : ContinuousAt stdGaussianQuantile p := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let δ := min (p - stdGaussianCDF (u - ε)) (stdGaussianCDF (u + ε) - p)
    have hp_eq : p = stdGaussianCDF u := (stdGaussianCDF_stdGaussianQuantile hp0 hp1).symm
    have hδ1 : 0 < p - stdGaussianCDF (u - ε) := by
      rw [hp_eq]
      exact sub_pos.2 (strictMono_stdGaussianCDF (sub_lt_self u hε))
    have hδ2 : 0 < stdGaussianCDF (u + ε) - p := by
      rw [hp_eq]
      exact sub_pos.2 (strictMono_stdGaussianCDF (lt_add_of_pos_right u hε))
    have hδpos : 0 < δ := lt_min hδ1 hδ2
    refine ⟨δ, hδpos, fun {q} hq => ?_⟩
    rw [Real.dist_eq, abs_lt] at hq
    have hql_lt : stdGaussianCDF (u - ε) < q := by
      have : δ ≤ p - stdGaussianCDF (u - ε) := min_le_left _ _
      linarith
    have hqu_lt : q < stdGaussianCDF (u + ε) := by
      have : δ ≤ stdGaussianCDF (u + ε) - p := min_le_right _ _
      linarith
    have hq0 : 0 < q := lt_trans (stdGaussianCDF_pos (u - ε)) hql_lt
    have hq1 : q < 1 := lt_trans hqu_lt (stdGaussianCDF_lt_one (u + ε))
    have hql : u - ε < stdGaussianQuantile q := by
      rw [← stdGaussianQuantile_stdGaussianCDF (u - ε)]
      exact strictMonoOn_stdGaussianQuantile ⟨stdGaussianCDF_pos _, stdGaussianCDF_lt_one _⟩
        ⟨hq0, hq1⟩ hql_lt
    have hqu : stdGaussianQuantile q < u + ε := by
      rw [← stdGaussianQuantile_stdGaussianCDF (u + ε)]
      exact strictMonoOn_stdGaussianQuantile ⟨hq0, hq1⟩
        ⟨stdGaussianCDF_pos _, stdGaussianCDF_lt_one _⟩ hqu_lt
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hlinv : ∀ᶠ q in 𝓝 p, stdGaussianCDF (stdGaussianQuantile q) = q := by
    have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝 p := Ioo_mem_nhds hp0 hp1
    filter_upwards [hIoo] with q hq
    exact stdGaussianCDF_stdGaussianQuantile hq.1 hq.2
  have hinv := hΦ.of_local_left_inverse hcont hΦ_ne hlinv
  simpa [u] using hinv

/-- Gaussian isoperimetric profile `I(p) = φ(Φ⁻¹(p))` on `(0, 1)`, extended by `0` outside. -/
noncomputable def gaussianIsoProfile (p : ℝ) : ℝ :=
  if 0 < p ∧ p < 1 then stdGaussianPDF (stdGaussianQuantile p) else 0

/-- `gaussianIsoProfile` is nonnegative everywhere. -/
lemma gaussianIsoProfile_nonneg (p : ℝ) : 0 ≤ gaussianIsoProfile p := by
  by_cases h : 0 < p ∧ p < 1
  · simp [gaussianIsoProfile, h, stdGaussianPDF_nonneg]
  · simp [gaussianIsoProfile, h]

/-- `gaussianIsoProfile` is strictly positive on `(0, 1)`. -/
lemma gaussianIsoProfile_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < gaussianIsoProfile p := by
  simp [gaussianIsoProfile, hp0, hp1, stdGaussianPDF_pos]

/-- `gaussianIsoProfile 0 = 0`. -/
@[simp] lemma gaussianIsoProfile_zero : gaussianIsoProfile 0 = 0 := by
  simp [gaussianIsoProfile]

/-- `gaussianIsoProfile 1 = 0`. -/
@[simp] lemma gaussianIsoProfile_one : gaussianIsoProfile 1 = 0 := by
  simp [gaussianIsoProfile]

/-- `I(Φ(x)) = φ(x)` for all `x : ℝ`. -/
lemma gaussianIsoProfile_stdGaussianCDF (x : ℝ) :
    gaussianIsoProfile (stdGaussianCDF x) = stdGaussianPDF x := by
  simp [gaussianIsoProfile, stdGaussianCDF_pos x, stdGaussianCDF_lt_one x,
    stdGaussianQuantile_stdGaussianCDF x]

/-- Reflection symmetry `I(1 - p) = I(p)`. -/
lemma gaussianIsoProfile_one_sub (p : ℝ) :
    gaussianIsoProfile (1 - p) = gaussianIsoProfile p := by
  by_cases h : 0 < p ∧ p < 1
  · have h1 : 0 < 1 - p ∧ 1 - p < 1 := ⟨sub_pos.2 h.2, sub_lt_self 1 h.1⟩
    simp only [gaussianIsoProfile, h, h1, stdGaussianQuantile_one_sub h.1 h.2, stdGaussianPDF_neg]
  · have h1 : ¬(0 < 1 - p ∧ 1 - p < 1) := by
      rintro ⟨ha, hb⟩
      exact h ⟨by linarith, by linarith⟩
    simp only [gaussianIsoProfile, h, h1, ite_false]

/-- Exact balanced value `I(1 / 2) = (√(2π))⁻¹`. -/
lemma gaussianIsoProfile_half : gaussianIsoProfile (1 / 2) = (√(2 * Real.pi))⁻¹ := by
  have h : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by constructor <;> norm_num
  simp only [gaussianIsoProfile, h, stdGaussianQuantile_half, stdGaussianPDF_eq]
  norm_num

/-- Strictly positive squared profile term when `p ∈ (0, 1)` or `t ≠ 0`. -/
lemma gaussianIsoProfile_sq_add_pos {p t : ℝ} (hp : p ∈ Ioo 0 1 ∨ t ≠ 0) :
    0 < gaussianIsoProfile p ^ 2 + t ^ 2 := by
  rcases hp with h | ht
  · exact add_pos_of_pos_of_nonneg (pow_pos (gaussianIsoProfile_pos h.1 h.2) 2) (sq_nonneg t)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ht)

/-- First derivative of `I` on `(0, 1)`: `I'(p) = -Φ⁻¹(p)`. -/
lemma hasDerivAt_gaussianIsoProfile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt gaussianIsoProfile (-stdGaussianQuantile p) p := by
  have hq := hasDerivAt_stdGaussianQuantile hp0 hp1
  have hcomp := (hasDerivAt_stdGaussianPDF (stdGaussianQuantile p)).comp p hq
  have hval : (-stdGaussianQuantile p * stdGaussianPDF (stdGaussianQuantile p)) *
      (stdGaussianPDF (stdGaussianQuantile p))⁻¹ = -stdGaussianQuantile p := by
    field_simp [stdGaussianPDF_ne_zero]
  rw [hval] at hcomp
  have heq : gaussianIsoProfile =ᶠ[𝓝 p] fun q => stdGaussianPDF (stdGaussianQuantile q) := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with q hq_mem
    simp [gaussianIsoProfile, hq_mem.1, hq_mem.2]
  exact hcomp.congr_of_eventuallyEq heq

/-- Differential identity `I(p) * (I')'(p) = -1` on `(0, 1)` via `I' = -Φ⁻¹`. -/
lemma gaussianIsoProfile_mul_secondDeriv {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun q => -stdGaussianQuantile q) (- (gaussianIsoProfile p)⁻¹) p ∧
      gaussianIsoProfile p * (- (gaussianIsoProfile p)⁻¹) = -1 := by
  have hderiv : HasDerivAt (fun q => -stdGaussianQuantile q)
      (-(stdGaussianPDF (stdGaussianQuantile p))⁻¹) p :=
    (hasDerivAt_stdGaussianQuantile hp0 hp1).neg
  have hI : gaussianIsoProfile p = stdGaussianPDF (stdGaussianQuantile p) := by
    simp [gaussianIsoProfile, hp0, hp1]
  refine ⟨by simpa [hI] using hderiv, ?_⟩
  have hpos := (gaussianIsoProfile_pos hp0 hp1).ne'
  field_simp [hpos]

/-- `gaussianIsoProfile` tends to `0` from the right at `0`. -/
lemma tendsto_gaussianIsoProfile_zero_right :
    Tendsto gaussianIsoProfile (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hev : ∀ᶠ x in atBot, stdGaussianPDF x < ε :=
    tendsto_stdGaussianPDF_atBot.eventually (gt_mem_nhds hε)
  rw [Filter.eventually_atBot] at hev
  obtain ⟨M, hM⟩ := hev
  refine ⟨stdGaussianCDF M, stdGaussianCDF_pos M, fun {p} hp hdist => ?_⟩
  have hp0 : 0 < p := hp
  rw [Real.dist_eq, sub_zero, abs_of_pos hp0] at hdist
  by_cases hp1 : p < 1
  · have hq : stdGaussianQuantile p < M := by
      rw [← stdGaussianQuantile_stdGaussianCDF M]
      exact strictMonoOn_stdGaussianQuantile ⟨hp0, hp1⟩
        ⟨stdGaussianCDF_pos M, stdGaussianCDF_lt_one M⟩ hdist
    have hpdf := hM (stdGaussianQuantile p) hq.le
    have hprof : gaussianIsoProfile p = stdGaussianPDF (stdGaussianQuantile p) := by
      simp only [gaussianIsoProfile, hp0, hp1, and_self, ite_true]
    rw [hprof, Real.dist_eq, sub_zero, abs_of_nonneg (stdGaussianPDF_nonneg _)]
    exact hpdf
  · have hprof : gaussianIsoProfile p = 0 := by
      simp only [gaussianIsoProfile, hp1, and_false, ite_false]
    simpa [Real.dist_eq, hprof] using hε

/-- `gaussianIsoProfile` is continuous on `[0, 1]`. -/
lemma continuousOn_gaussianIsoProfile : ContinuousOn gaussianIsoProfile (Icc 0 1) := by
  intro p hp
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · rw [ContinuousWithinAt, gaussianIsoProfile_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hlim⟩ := Metric.tendsto_nhdsWithin_nhds.1 tendsto_gaussianIsoProfile_zero_right ε hε
    refine ⟨δ, hδ, fun {q} hq hdist => ?_⟩
    rcases eq_or_lt_of_le hq.1 with rfl | hq0
    · simpa [Real.dist_eq] using hε
    · exact hlim hq0 hdist
  · rcases eq_or_lt_of_le hp.2 with rfl | hp1
    · rw [ContinuousWithinAt, gaussianIsoProfile_one, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hlim⟩ :=
        Metric.tendsto_nhdsWithin_nhds.1 tendsto_gaussianIsoProfile_zero_right ε hε
      refine ⟨δ, hδ, fun {q} hq hdist => ?_⟩
      rcases eq_or_lt_of_le hq.2 with rfl | hq1
      · simpa [Real.dist_eq] using hε
      · have hdist' : dist (1 - q) 0 < δ := by
          simpa [Real.dist_eq, abs_sub_comm] using hdist
        rw [← gaussianIsoProfile_one_sub q]
        exact hlim (sub_pos.2 hq1) hdist'
    · exact (hasDerivAt_gaussianIsoProfile hp0 hp1).continuousAt.continuousWithinAt

end GaussianProfile

section TwoPointInequality

/-- Reciprocal Gaussian PDF `g(x) = (φ(x))⁻¹ = √(2π) exp(x² / 2)`. -/
noncomputable def invStdGaussianPDF (x : ℝ) : ℝ :=
  (stdGaussianPDF x)⁻¹

/-- Explicit formula `g(x) = √(2π) exp(x² / 2)`. -/
lemma invStdGaussianPDF_eq (x : ℝ) :
    invStdGaussianPDF x = √(2 * Real.pi) * Real.exp (x ^ 2 / 2) := by
  rw [invStdGaussianPDF, stdGaussianPDF_eq, mul_inv, inv_inv, ← Real.exp_neg]
  congr 2
  ring

/-- `invStdGaussianPDF` is strictly positive everywhere. -/
lemma invStdGaussianPDF_pos (x : ℝ) : 0 < invStdGaussianPDF x :=
  inv_pos.2 (stdGaussianPDF_pos x)

/-- First derivative of `invStdGaussianPDF`: `g'(x) = x * g(x)`. -/
lemma hasDerivAt_invStdGaussianPDF (x : ℝ) :
    HasDerivAt invStdGaussianPDF (x * invStdGaussianPDF x) x := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    convert hpow.div_const 2 using 1
    ring
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 / 2)) (Real.exp (x ^ 2 / 2) * x) x :=
    hsq.exp
  convert hexp.const_mul √(2 * Real.pi) using 1
  · ext t
    exact invStdGaussianPDF_eq t
  · rw [invStdGaussianPDF_eq x]
    ring

/-- Second derivative of `invStdGaussianPDF`: `g''(x) = (1 + x²) * g(x) ≥ 0`. -/
lemma hasDerivAt_invStdGaussianPDF_deriv (x : ℝ) :
    HasDerivAt (fun t => t * invStdGaussianPDF t) ((1 + x ^ 2) * invStdGaussianPDF x) x := by
  have h := (hasDerivAt_id x).mul (hasDerivAt_invStdGaussianPDF x)
  have hfn : (id * invStdGaussianPDF) = fun t => t * invStdGaussianPDF t := rfl
  rw [hfn] at h
  convert h using 1
  simp only [id_eq]
  ring

/-- `invStdGaussianPDF` is continuous everywhere. -/
lemma continuous_invStdGaussianPDF : Continuous invStdGaussianPDF :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_invStdGaussianPDF x).continuousAt

/-- `invStdGaussianPDF` is convex on `ℝ` since `g''(x) = (1 + x²) g(x) ≥ 0`. -/
lemma convexOn_invStdGaussianPDF : ConvexOn ℝ univ invStdGaussianPDF := by
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (f' := fun t => t * invStdGaussianPDF t)
    (f'' := fun t => (1 + t ^ 2) * invStdGaussianPDF t)
    continuous_invStdGaussianPDF.continuousOn ?_ ?_ ?_
  · intro x _
    exact (hasDerivAt_invStdGaussianPDF x).hasDerivWithinAt
  · intro x _
    exact (hasDerivAt_invStdGaussianPDF_deriv x).hasDerivWithinAt
  · intro x _
    have hpos := (invStdGaussianPDF_pos x).le
    positivity

/-- Hermite–Hadamard trapezoid upper bound for convex `g(t) = (φ(t))⁻¹` on `[v, u]`. -/
lemma invStdGaussianPDF_hermite_hadamard {v u : ℝ} (hvu : v ≤ u) :
    ∫ t in v..u, invStdGaussianPDF t ≤
      ((u - v) / 2) * (invStdGaussianPDF v + invStdGaussianPDF u) := by
  rcases eq_or_lt_of_le hvu with rfl | hlt
  · simp
  · have hsub : 0 < u - v := sub_pos.2 hlt
    let rhsFun : ℝ → ℝ := fun t =>
      ((u - t) / (u - v)) * invStdGaussianPDF v + ((t - v) / (u - v)) * invStdGaussianPDF u
    have hpt : ∀ t ∈ Icc v u, invStdGaussianPDF t ≤ rhsFun t := by
      intro t ht
      have hw1 : 0 ≤ (u - t) / (u - v) := div_nonneg (sub_nonneg.2 ht.2) hsub.le
      have hw2 : 0 ≤ (t - v) / (u - v) := div_nonneg (sub_nonneg.2 ht.1) hsub.le
      have hsum : (u - t) / (u - v) + (t - v) / (u - v) = 1 := by
        field_simp [hsub.ne']
        ring
      have hconv := convexOn_invStdGaussianPDF.2 (mem_univ v) (mem_univ u) hw1 hw2 hsum
      have hlin : ((u - t) / (u - v)) • v + ((t - v) / (u - v)) • u = t := by
        simp only [smul_eq_mul]
        field_simp [hsub.ne']
        ring
      rw [hlin] at hconv
      simpa [rhsFun, smul_eq_mul] using hconv
    have hcontR : Continuous rhsFun := by fun_prop
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hlt.le
      (continuous_invStdGaussianPDF.intervalIntegrable v u)
      (hcontR.intervalIntegrable v u) hpt
    have hint1 : ∫ t in v..u, (u - t) = (u - v) ^ 2 / 2 := by
      have hderiv : ∀ t ∈ uIcc v u, HasDerivAt (fun s : ℝ => -(u - s) ^ 2 / 2) (u - t) t := by
        intro t _
        have hs : HasDerivAt (fun s : ℝ => u - s) (-1) t :=
          (hasDerivAt_id t).const_sub u
        have hsq := hs.pow 2
        convert (hsq.neg.div_const 2) using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.sub continuous_id).intervalIntegrable v u)]
      ring
    have hint2 : ∫ t in v..u, (t - v) = (u - v) ^ 2 / 2 := by
      have hderiv : ∀ t ∈ uIcc v u, HasDerivAt (fun s : ℝ => (s - v) ^ 2 / 2) (t - v) t := by
        intro t _
        have hs : HasDerivAt (fun s : ℝ => s - v) 1 t :=
          (hasDerivAt_id t).sub_const v
        have hsq := hs.pow 2
        convert hsq.div_const 2 using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_id.sub continuous_const).intervalIntegrable v u)]
      ring
    have hrhs : ∫ t in v..u, rhsFun t =
        ((u - v) / 2) * (invStdGaussianPDF v + invStdGaussianPDF u) := by
      have hsplit : rhsFun = fun t =>
          (invStdGaussianPDF v / (u - v)) * (u - t) +
            (invStdGaussianPDF u / (u - v)) * (t - v) := by
        ext t
        simp only [rhsFun]
        ring
      rw [hsplit, intervalIntegral.integral_add
        ((Continuous.intervalIntegrable (by fun_prop)) v u)
        ((Continuous.intervalIntegrable (by fun_prop)) v u),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hint1, hint2]
      field_simp [hsub.ne']
    linarith

/-- Interval Cauchy–Schwarz inequality for `φ` and `1 / φ` on `[v, u]`. -/
lemma cauchy_schwarz_stdGaussianPDF {v u : ℝ} (hvu : v ≤ u) :
    (u - v) ^ 2 ≤ (∫ t in v..u, stdGaussianPDF t) * (∫ t in v..u, invStdGaussianPDF t) := by
  rcases eq_or_lt_of_le hvu with rfl | hlt
  · simp
  · let P := ∫ t in v..u, stdGaussianPDF t
    let Q := ∫ t in v..u, invStdGaussianPDF t
    have hQpos : 0 < Q := intervalIntegral.integral_pos hlt continuous_invStdGaussianPDF.continuousOn
      (fun _ _ => (invStdGaussianPDF_pos _).le)
      ⟨v, left_mem_Icc.2 hlt.le, invStdGaussianPDF_pos v⟩
    let d := u - v
    let integrand : ℝ → ℝ := fun t =>
      (Q ^ 2 * stdGaussianPDF t - 2 * Q * d * 1) + d ^ 2 * invStdGaussianPDF t
    have hint_nonneg : 0 ≤ ∫ t in v..u, integrand t := by
      refine intervalIntegral.integral_nonneg hlt.le fun t _ => ?_
      have hprod : stdGaussianPDF t * invStdGaussianPDF t = 1 := by
        rw [invStdGaussianPDF, mul_inv_cancel₀ (stdGaussianPDF_ne_zero t)]
      have hsq : 0 ≤ (Q * √(stdGaussianPDF t) - d * √(invStdGaussianPDF t)) ^ 2 := sq_nonneg _
      have hexp : (Q * √(stdGaussianPDF t) - d * √(invStdGaussianPDF t)) ^ 2 = integrand t := by
        have h1 : (√(stdGaussianPDF t)) ^ 2 = stdGaussianPDF t :=
          Real.sq_sqrt (stdGaussianPDF_nonneg t)
        have h2 : (√(invStdGaussianPDF t)) ^ 2 = invStdGaussianPDF t :=
          Real.sq_sqrt (invStdGaussianPDF_pos t).le
        have h3 : √(stdGaussianPDF t) * √(invStdGaussianPDF t) = 1 := by
          rw [← Real.sqrt_mul (stdGaussianPDF_nonneg t), hprod, Real.sqrt_one]
        calc
          (Q * √(stdGaussianPDF t) - d * √(invStdGaussianPDF t)) ^ 2
              = Q ^ 2 * (√(stdGaussianPDF t)) ^ 2 -
                  2 * Q * d * (√(stdGaussianPDF t) * √(invStdGaussianPDF t)) +
                  d ^ 2 * (√(invStdGaussianPDF t)) ^ 2 := by ring
          _ = integrand t := by rw [h1, h2, h3]
      linarith
    have h1 : IntervalIntegrable (fun t => Q ^ 2 * stdGaussianPDF t - 2 * Q * d * 1) volume v u :=
      (continuous_const.mul continuous_stdGaussianPDF |>.sub continuous_const).intervalIntegrable v u
    have h2 : IntervalIntegrable (fun t => d ^ 2 * invStdGaussianPDF t) volume v u :=
      (continuous_const.mul continuous_invStdGaussianPDF).intervalIntegrable v u
    have hsub1 : ∫ t in v..u, (Q ^ 2 * stdGaussianPDF t - 2 * Q * d * 1) =
        (∫ t in v..u, Q ^ 2 * stdGaussianPDF t) - ∫ _ in v..u, (2 * Q * d * 1 : ℝ) :=
      intervalIntegral.integral_sub
        ((continuous_const.mul continuous_stdGaussianPDF).intervalIntegrable v u)
        (continuous_const.intervalIntegrable v u)
    have h2_int : ∫ t in v..u, d ^ 2 * invStdGaussianPDF t = d ^ 2 * Q :=
      intervalIntegral.integral_const_mul (d ^ 2) invStdGaussianPDF
    have heval : ∫ t in v..u, integrand t = Q * (P * Q - d ^ 2) := by
      change ∫ t in v..u, ((Q ^ 2 * stdGaussianPDF t - 2 * Q * d * 1) +
          d ^ 2 * invStdGaussianPDF t) = Q * (P * Q - d ^ 2)
      rw [intervalIntegral.integral_add h1 h2, hsub1, h2_int,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp only [smul_eq_mul, mul_one, P]
      ring
    rw [heval] at hint_nonneg
    have hPQ : 0 ≤ P * Q - d ^ 2 := nonneg_of_mul_nonneg_right hint_nonneg hQpos
    linarith

/-- Core integral-calculus slope bound: `((Φ(u) - Φ(v)) / 2) * (1/φ(u) + 1/φ(v)) ≥ u - v`. -/
lemma bobkov_slope_sum_nonneg {v u : ℝ} (hvu : v ≤ u) :
    u - v ≤ ((stdGaussianCDF u - stdGaussianCDF v) / 2) *
      (invStdGaussianPDF u + invStdGaussianPDF v) := by
  rcases eq_or_lt_of_le hvu with rfl | hlt
  · simp
  · have hsub : 0 < u - v := sub_pos.2 hlt
    have hcs := cauchy_schwarz_stdGaussianPDF hlt.le
    have hhh := invStdGaussianPDF_hermite_hadamard hlt.le
    have hcdf : stdGaussianCDF u - stdGaussianCDF v = ∫ t in v..u, stdGaussianPDF t :=
      stdGaussianCDF_sub_eq_intervalIntegral v u
    have hcdf_nonneg : 0 ≤ stdGaussianCDF u - stdGaussianCDF v :=
      sub_nonneg.2 (strictMono_stdGaussianCDF.monotone hlt.le)
    have hmul : (u - v) ^ 2 ≤ (stdGaussianCDF u - stdGaussianCDF v) *
        (((u - v) / 2) * (invStdGaussianPDF v + invStdGaussianPDF u)) := by
      rw [hcdf]
      exact hcs.trans (mul_le_mul_of_nonneg_left hhh (hcdf ▸ hcdf_nonneg))
    have hdiv : (u - v) ≤ ((stdGaussianCDF u - stdGaussianCDF v) / 2) *
        (invStdGaussianPDF u + invStdGaussianPDF v) := by
      have : (u - v) * (u - v) ≤ (u - v) * (((stdGaussianCDF u - stdGaussianCDF v) / 2) *
          (invStdGaussianPDF u + invStdGaussianPDF v)) := by
        linarith
      exact le_of_mul_le_mul_left this hsub
    exact hdiv

/-- Two-point flow function `G_x(t) = √(I(x + t)² + t²) + √(I(x - t)² + t²)`. -/
noncomputable def bobkovFlow (x t : ℝ) : ℝ :=
  √(gaussianIsoProfile (x + t) ^ 2 + t ^ 2) + √(gaussianIsoProfile (x - t) ^ 2 + t ^ 2)

/-- `bobkovFlow x 0 = 2 * gaussianIsoProfile x`. -/
lemma bobkovFlow_zero (x : ℝ) : bobkovFlow x 0 = 2 * gaussianIsoProfile x := by
  simp only [bobkovFlow, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  rw [Real.sqrt_sq (gaussianIsoProfile_nonneg x)]
  ring

/-- Continuity of `bobkovFlow x` on `[0, min x (1 - x)]` for `x ∈ [0, 1]`. -/
lemma continuousOn_bobkovFlow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ContinuousOn (bobkovFlow x) (Icc 0 (min x (1 - x))) := by
  have h1 : ContinuousOn (fun t : ℝ => gaussianIsoProfile (x + t)) (Icc 0 (min x (1 - x))) := by
    refine continuousOn_gaussianIsoProfile.comp (continuous_const.add continuous_id).continuousOn ?_
    intro t ht
    have hle : t ≤ 1 - x := ht.2.trans (min_le_right _ _)
    exact ⟨by linarith [ht.1], by linarith⟩
  have h2 : ContinuousOn (fun t : ℝ => gaussianIsoProfile (x - t)) (Icc 0 (min x (1 - x))) := by
    refine continuousOn_gaussianIsoProfile.comp (continuous_const.sub continuous_id).continuousOn ?_
    intro t ht
    have hle : t ≤ x := ht.2.trans (min_le_left _ _)
    exact ⟨by linarith, by linarith [ht.1]⟩
  have hs1 : ContinuousOn (fun t : ℝ => √(gaussianIsoProfile (x + t) ^ 2 + t ^ 2))
      (Icc 0 (min x (1 - x))) :=
    ((h1.pow 2).add (continuous_id.continuousOn.pow 2)).sqrt
  have hs2 : ContinuousOn (fun t : ℝ => √(gaussianIsoProfile (x - t) ^ 2 + t ^ 2))
      (Icc 0 (min x (1 - x))) :=
    ((h2.pow 2).add (continuous_id.continuousOn.pow 2)).sqrt
  exact hs1.add hs2

/-- Derivative of `bobkovFlow x` is nonnegative on `(0, x)` when `0 < x ≤ 1/2`. -/
lemma bobkovFlow_deriv_nonneg {x t : ℝ} (_hx0 : 0 < x) (hx1 : x ≤ 1 / 2)
    (ht0 : 0 < t) (ht1 : t < x) :
    ∃ d : ℝ, HasDerivAt (bobkovFlow x) d t ∧ 0 ≤ d := by
  have hxp0 : 0 < x + t := by linarith
  have hxp1 : x + t < 1 := by linarith
  have hxm0 : 0 < x - t := by linarith
  have hxm1 : x - t < 1 := by linarith
  let u := stdGaussianQuantile (x + t)
  let v := stdGaussianQuantile (x - t)
  let A := stdGaussianPDF u
  let B := stdGaussianPDF v
  have hIA : gaussianIsoProfile (x + t) = A := by
    simp only [gaussianIsoProfile, hxp0, hxp1, and_self, ite_true, u, A]
  have hIB : gaussianIsoProfile (x - t) = B := by
    simp only [gaussianIsoProfile, hxm0, hxm1, and_self, ite_true, v, B]
  have hApos : 0 < A := stdGaussianPDF_pos u
  have hBpos : 0 < B := stdGaussianPDF_pos v
  have hsq1_ne : gaussianIsoProfile (x + t) ^ 2 + t ^ 2 ≠ 0 :=
    (gaussianIsoProfile_sq_add_pos (Or.inl ⟨hxp0, hxp1⟩)).ne'
  have hsq2_ne : gaussianIsoProfile (x - t) ^ 2 + t ^ 2 ≠ 0 :=
    (gaussianIsoProfile_sq_add_pos (Or.inl ⟨hxm0, hxm1⟩)).ne'
  have hd1 : HasDerivAt (fun s : ℝ => gaussianIsoProfile (x + s)) (-u) t := by
    have hc := (hasDerivAt_gaussianIsoProfile hxp0 hxp1).comp t
      ((hasDerivAt_id t).const_add x)
    simpa [Function.comp_def, u] using hc
  have hd2 : HasDerivAt (fun s : ℝ => gaussianIsoProfile (x - s)) v t := by
    have hc := (hasDerivAt_gaussianIsoProfile hxm0 hxm1).comp t
      ((hasDerivAt_const t x).sub (hasDerivAt_id t))
    simpa [Function.comp_def, v] using hc
  have hpow1 : HasDerivAt (fun s : ℝ => gaussianIsoProfile (x + s) ^ 2 + s ^ 2)
      (2 * (t - u * A)) t := by
    have h := (hd1.pow 2).add (hasDerivAt_pow 2 t)
    convert h using 1
    rw [hIA]
    ring
  have hpow2 : HasDerivAt (fun s : ℝ => gaussianIsoProfile (x - s) ^ 2 + s ^ 2)
      (2 * (t + v * B)) t := by
    have h := (hd2.pow 2).add (hasDerivAt_pow 2 t)
    convert h using 1
    rw [hIB]
    ring
  have hrt1 : HasDerivAt (fun s : ℝ => √(gaussianIsoProfile (x + s) ^ 2 + s ^ 2))
      ((t - u * A) / √(A ^ 2 + t ^ 2)) t := by
    convert hpow1.sqrt hsq1_ne using 1
    rw [hIA]
    have hD : √(A ^ 2 + t ^ 2) ≠ 0 := (Real.sqrt_pos.2 (add_pos (sq_pos_of_pos hApos) (sq_pos_of_pos ht0))).ne'
    field_simp [hD]
  have hrt2 : HasDerivAt (fun s : ℝ => √(gaussianIsoProfile (x - s) ^ 2 + s ^ 2))
      ((t + v * B) / √(B ^ 2 + t ^ 2)) t := by
    convert hpow2.sqrt hsq2_ne using 1
    rw [hIB]
    have hD : √(B ^ 2 + t ^ 2) ≠ 0 := (Real.sqrt_pos.2 (add_pos (sq_pos_of_pos hBpos) (sq_pos_of_pos ht0))).ne'
    field_simp [hD]
  refine ⟨(t - u * A) / √(A ^ 2 + t ^ 2) + (t + v * B) / √(B ^ 2 + t ^ 2), hrt1.add hrt2, ?_⟩
  let α := t / A
  let β := t / B
  let X := α - u
  let Y := β + v
  have hvu : v < u := strictMonoOn_stdGaussianQuantile ⟨hxm0, hxm1⟩ ⟨hxp0, hxp1⟩ (by linarith)
  have hB_le_A : B ≤ A := by
    have hle1 : x + t ≤ 1 - (x - t) := by linarith
    have huv_neg : u ≤ -v := by
      have h1 : stdGaussianQuantile (1 - (x - t)) = -v := stdGaussianQuantile_one_sub hxm0 hxm1
      rw [← h1]
      rcases eq_or_lt_of_le hle1 with heq | hlt1
      · change stdGaussianQuantile (x + t) ≤ stdGaussianQuantile (1 - (x - t))
        rw [heq]
      · exact (strictMonoOn_stdGaussianQuantile ⟨hxp0, hxp1⟩
          ⟨sub_pos.2 hxm1, sub_lt_self 1 hxm0⟩ hlt1).le
    have hv_neg : v < 0 := by
      have hxm_half : x - t < 1 / 2 := by linarith
      rw [← stdGaussianQuantile_half]
      exact strictMonoOn_stdGaussianQuantile ⟨hxm0, hxm1⟩ ⟨by norm_num, by norm_num⟩ hxm_half
    have hsq : u ^ 2 ≤ v ^ 2 := by nlinarith
    simp only [A, B, stdGaussianPDF_eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  have hα_pos : 0 < α := div_pos ht0 hApos
  have hα_le_β : α ≤ β := div_le_div_of_nonneg_left ht0.le hBpos hB_le_A
  have hX_nonneg : 0 ≤ X := by
    have hN1 : 0 ≤ t - u * A := by
      rcases le_or_gt u 0 with hu | hu
      · nlinarith
      · have hxphalf : 1 / 2 < x + t := by
          rw [← stdGaussianCDF_zero, ← stdGaussianCDF_stdGaussianQuantile hxp0 hxp1]
          exact strictMono_stdGaussianCDF hu
        have ht_ge : stdGaussianCDF u - stdGaussianCDF 0 ≤ t := by
          rw [stdGaussianCDF_stdGaussianQuantile hxp0 hxp1, stdGaussianCDF_zero]
          linarith
        have hint : u * A ≤ ∫ s in (0 : ℝ)..u, stdGaussianPDF s := by
          have hconst : ∫ _ in (0 : ℝ)..u, A = u * A := by simp
          rw [← hconst]
          refine intervalIntegral.integral_mono_on hu.le
            (continuous_const.intervalIntegrable 0 u)
            (continuous_stdGaussianPDF.intervalIntegrable 0 u) ?_
          intro s hs
          simp only [A, stdGaussianPDF_eq]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          have : s ^ 2 ≤ u ^ 2 := by nlinarith [hs.1, hs.2]
          linarith
        rw [← stdGaussianCDF_sub_eq_intervalIntegral 0 u] at hint
        linarith
    have : X = (t - u * A) / A := by simp only [X, α]; field_simp [hApos.ne']
    rw [this]
    exact div_nonneg hN1 hApos.le
  have hXY : 0 ≤ X + Y := by
    have hslope := bobkov_slope_sum_nonneg hvu.le
    rw [stdGaussianCDF_stdGaussianQuantile hxp0 hxp1,
      stdGaussianCDF_stdGaussianQuantile hxm0 hxm1] at hslope
    have hcdf_eq : (x + t - (x - t)) / 2 = t := by ring
    have hinv_eq : invStdGaussianPDF u + invStdGaussianPDF v = A⁻¹ + B⁻¹ := rfl
    rw [hcdf_eq, hinv_eq] at hslope
    have hsum_eq : X + Y = t * (A⁻¹ + B⁻¹) - (u - v) := by
      simp only [X, Y, α, β]
      ring
    linarith
  have hw1 : (t - u * A) / √(A ^ 2 + t ^ 2) = X / √(1 + α ^ 2) := by
    have hD : √(A ^ 2 + t ^ 2) = A * √(1 + α ^ 2) := by
      have hsq : A ^ 2 + t ^ 2 = A ^ 2 * (1 + α ^ 2) := by
        simp only [α]
        field_simp [hApos.ne']
      rw [hsq, Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hApos.le]
    rw [hD]
    simp only [X, α]
    field_simp [hApos.ne', (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg α))).ne']
  have hw2 : (t + v * B) / √(B ^ 2 + t ^ 2) = Y / √(1 + β ^ 2) := by
    have hD : √(B ^ 2 + t ^ 2) = B * √(1 + β ^ 2) := by
      have hsq : B ^ 2 + t ^ 2 = B ^ 2 * (1 + β ^ 2) := by
        simp only [β]
        field_simp [hBpos.ne']
      rw [hsq, Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hBpos.le]
    rw [hD]
    simp only [Y, β]
    field_simp [hBpos.ne', (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg β))).ne']
  rw [hw1, hw2]
  rcases le_or_gt 0 Y with hY | hY
  · exact add_nonneg (div_nonneg hX_nonneg (Real.sqrt_nonneg _)) (div_nonneg hY (Real.sqrt_nonneg _))
  · have hrt_pos1 : 0 < √(1 + α ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hrt_pos2 : 0 < √(1 + β ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hrt_le : √(1 + α ^ 2) ≤ √(1 + β ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [hα_pos, hα_le_β])
    have hinv_le : (√(1 + β ^ 2))⁻¹ ≤ (√(1 + α ^ 2))⁻¹ :=
      (inv_le_inv₀ hrt_pos2 hrt_pos1).2 hrt_le
    have hnegY : -Y ≤ X := by linarith
    have h1 : -(Y / √(1 + β ^ 2)) ≤ X / √(1 + β ^ 2) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hnegY hrt_pos2.le
    have h2 : X / √(1 + β ^ 2) ≤ X / √(1 + α ^ 2) := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_le hX_nonneg
    linarith

/-- Left-hand side of Bobkov's two-point inequality: `I((a + b) / 2)`. -/
noncomputable def bobkovTwoPointLHS (a b : ℝ) : ℝ :=
  gaussianIsoProfile ((a + b) / 2)

/-- Right-hand side of Bobkov's two-point inequality. -/
noncomputable def bobkovTwoPointRHS (a b : ℝ) : ℝ :=
  (√(gaussianIsoProfile a ^ 2 + ((b - a) / 2) ^ 2) +
    √(gaussianIsoProfile b ^ 2 + ((b - a) / 2) ^ 2)) / 2

/-- Specialization of Bobkov's two-point inequality for `x ≤ 1 / 2` and `0 ≤ t ≤ x`. -/
lemma bobkov_flow_ge_double {x t : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ x) :
    2 * gaussianIsoProfile x ≤ bobkovFlow x t := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · have ht_zero : t = 0 := le_antisymm ht1 ht0
    subst ht_zero
    rw [bobkovFlow_zero]
  · have hmin : min x (1 - x) = x := min_eq_left (by linarith)
    have hx_le1 : x ≤ 1 := by linarith
    have hcont : ContinuousOn (bobkovFlow x) (Icc 0 x) := by
      simpa [hmin] using continuousOn_bobkovFlow hx_pos.le hx_le1
    have hderiv_nonneg : ∀ s ∈ interior (Icc (0 : ℝ) x), 0 ≤ deriv (bobkovFlow x) s := by
      intro s hs
      rw [interior_Icc] at hs
      obtain ⟨d, hd, hd0⟩ := bobkovFlow_deriv_nonneg hx_pos hx1 hs.1 hs.2
      rwa [hd.deriv]
    have hdiff : DifferentiableOn ℝ (bobkovFlow x) (interior (Icc (0 : ℝ) x)) := by
      intro s hs
      rw [interior_Icc] at hs
      obtain ⟨d, hd, _⟩ := bobkovFlow_deriv_nonneg hx_pos hx1 hs.1 hs.2
      exact hd.differentiableAt.differentiableWithinAt
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont hdiff hderiv_nonneg
    have h0mem : (0 : ℝ) ∈ Icc 0 x := ⟨le_rfl, hx_pos.le⟩
    have htmem : t ∈ Icc 0 x := ⟨ht0, ht1⟩
    rw [← bobkovFlow_zero x]
    exact hmono h0mem htmem ht0

/-- **Bobkov's Two-Point Inequality** (*Ann. Probab.*, 1997, Lemma 2.1): for all
`a, b ∈ [0, 1]`, `I((a+b)/2) ≤ (√(I(a)² + ((b-a)/2)²) + √(I(b)² + ((b-a)/2)²)) / 2`. -/
theorem bobkov_two_point {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    bobkovTwoPointLHS a b ≤ bobkovTwoPointRHS a b := by
  suffices hordered : ∀ u v : ℝ, u ∈ Icc 0 1 → v ∈ Icc 0 1 → u ≤ v →
      (u + v) / 2 ≤ 1 / 2 → bobkovTwoPointLHS u v ≤ bobkovTwoPointRHS u v by
    have hsymm : ∀ p q : ℝ, bobkovTwoPointLHS q p = bobkovTwoPointLHS p q ∧
        bobkovTwoPointRHS q p = bobkovTwoPointRHS p q := by
      intro p q
      constructor
      · simp [bobkovTwoPointLHS, add_comm]
      · simp only [bobkovTwoPointRHS]
        have hsq : ((p - q) / 2) ^ 2 = ((q - p) / 2) ^ 2 := by ring
        rw [hsq, add_comm (√(gaussianIsoProfile p ^ 2 + ((q - p) / 2) ^ 2))]
    have hreflect : ∀ p q : ℝ, bobkovTwoPointLHS (1 - q) (1 - p) = bobkovTwoPointLHS p q ∧
        bobkovTwoPointRHS (1 - q) (1 - p) = bobkovTwoPointRHS p q := by
      intro p q
      constructor
      · have harg : (1 - q + (1 - p)) / 2 = 1 - (p + q) / 2 := by ring
        simp only [bobkovTwoPointLHS, harg, gaussianIsoProfile_one_sub]
      · simp only [bobkovTwoPointRHS, gaussianIsoProfile_one_sub]
        have hsq : ((1 - p - (1 - q)) / 2) ^ 2 = ((q - p) / 2) ^ 2 := by ring
        rw [hsq, add_comm (√(gaussianIsoProfile q ^ 2 + ((q - p) / 2) ^ 2))]
    rcases le_total a b with hab | hba
    · rcases le_or_gt ((a + b) / 2) (1 / 2) with hx | hx
      · exact hordered a b ha hb hab hx
      · rw [← (hreflect a b).1, ← (hreflect a b).2]
        exact hordered (1 - b) (1 - a) ⟨sub_nonneg.2 hb.2, sub_le_self 1 hb.1⟩
          ⟨sub_nonneg.2 ha.2, sub_le_self 1 ha.1⟩ (by linarith) (by linarith)
    · rw [← (hsymm a b).1, ← (hsymm a b).2]
      rcases le_or_gt ((b + a) / 2) (1 / 2) with hx | hx
      · exact hordered b a hb ha hba hx
      · rw [← (hreflect b a).1, ← (hreflect b a).2]
        exact hordered (1 - a) (1 - b) ⟨sub_nonneg.2 ha.2, sub_le_self 1 ha.1⟩
          ⟨sub_nonneg.2 hb.2, sub_le_self 1 hb.1⟩ (by linarith) (by linarith)
  intro u v hu hv huv hmid
  let x := (u + v) / 2
  let t := (v - u) / 2
  have hx0 : 0 ≤ x := by dsimp only [x]; linarith [hu.1, hv.1]
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t ≤ x := by dsimp only [x, t]; linarith [hu.1]
  have hflow := bobkov_flow_ge_double hx0 hmid ht0 ht1
  have hv_eq : x + t = v := by simp only [x, t]; ring
  have hu_eq : x - t = u := by simp only [x, t]; ring
  rw [bobkovFlow, hv_eq, hu_eq] at hflow
  simp only [bobkovTwoPointLHS, bobkovTwoPointRHS]
  have hx_eq : (u + v) / 2 = x := rfl
  have ht_eq : (v - u) / 2 = t := rfl
  rw [hx_eq, ht_eq]
  linarith

end TwoPointInequality

section CubeTensorization

/-- Discrete uniform expectation over the Boolean cube `{0, 1}^n` (`Fin n → Bool`). -/
noncomputable def cubeExpect {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ x : Fin n → Bool, f x) / (2 ^ n : ℝ)

/-- Uniform expectation of a constant function is that constant. -/
lemma cubeExpect_const {n : ℕ} (c : ℝ) :
    cubeExpect (fun _ : Fin n → Bool => c) = c := by
  simp only [cubeExpect, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have hpos : (2 ^ n : ℝ) ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [hpos]

/-- Monotonicity of `cubeExpect`. -/
lemma cubeExpect_mono {n : ℕ} {f g : (Fin n → Bool) → ℝ} (h : ∀ x, f x ≤ g x) :
    cubeExpect f ≤ cubeExpect g := by
  unfold cubeExpect
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

/-- Splitting `cubeExpect` along the head coordinate `0` of `Fin (n + 1) → Bool`. -/
lemma cubeExpect_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    cubeExpect f =
      (cubeExpect (fun y : Fin n → Bool => f (Fin.cons false y)) +
        cubeExpect (fun y : Fin n → Bool => f (Fin.cons true y))) / 2 := by
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun x => (x 0, Fin.tail x)
      left_inv := fun p => by
        ext1
        · simp [Fin.cons_zero]
        · ext i
          simp [Fin.tail, Fin.cons_succ]
      right_inv := fun x => by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [Fin.cons_zero]
        · intro j
          simp [Fin.cons_succ, Fin.tail] }
  have hsum : (∑ x : Fin (n + 1) → Bool, f x) =
      (∑ y : Fin n → Bool, f (Fin.cons false y)) +
        (∑ y : Fin n → Bool, f (Fin.cons true y)) := by
    rw [← Fintype.sum_equiv e (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp only [cubeExpect, hsum, pow_succ]
  have hpos : (2 ^ n : ℝ) ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [hpos]

/-- Flipping coordinate `i` of a Boolean cube vector `x : Fin n → Bool`. -/
def flipCoord {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!(x i))

/-- Flipping coordinate `i` twice is the identity. -/
@[simp] lemma flipCoord_flipCoord {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipCoord (flipCoord x i) i = x := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [flipCoord]
  · simp [flipCoord, hj]

/-- `flipCoord` on `Fin.cons` at index `0` toggles the Boolean head. -/
lemma flipCoord_cons_zero {n : ℕ} (b : Bool) (y : Fin n → Bool) :
    flipCoord (Fin.cons b y) 0 = Fin.cons (!b) y := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [flipCoord]
  · intro j
    simp [flipCoord, Fin.cons_succ]

/-- `flipCoord` on `Fin.cons` at index `Fin.succ j` acts on the tail `y`. -/
lemma flipCoord_cons_succ {n : ℕ} (b : Bool) (y : Fin n → Bool) (j : Fin n) :
    flipCoord (Fin.cons b y) j.succ = Fin.cons b (flipCoord y j) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [flipCoord, Fin.cons_zero, (Fin.succ_ne_zero j).symm]
  · intro k
    by_cases hk : k = j
    · subst hk
      simp [flipCoord, Fin.cons_succ]
    · have hk' : k.succ ≠ j.succ := fun h => hk (Fin.succ_inj.1 h)
      simp [flipCoord, hk, hk']

/-- Discrete difference derivative `D_i f(x) = (f(x^{\oplus i}) - f(x)) / 2`. -/
noncomputable def cubeGradCoord {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n)
    (x : Fin n → Bool) : ℝ :=
  (f (flipCoord x i) - f x) / 2

/-- Euclidean discrete gradient norm `|∇f(x)| = √(∑ i, (D_i f(x))²)`. -/
noncomputable def cubeGradNorm {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  √(∑ i : Fin n, cubeGradCoord f i x ^ 2)

/-- Discrete Minkowski midpoint inequality for `m`-dimensional Euclidean vectors. -/
lemma euclidean_norm_midpoint_le {m : ℕ} (u v : Fin m → ℝ) :
    √(∑ i : Fin m, ((u i + v i) / 2) ^ 2) ≤
      (√(∑ i : Fin m, u i ^ 2) + √(∑ i : Fin m, v i ^ 2)) / 2 := by
  let U := √(∑ i : Fin m, u i ^ 2)
  let V := √(∑ i : Fin m, v i ^ 2)
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hcs : ∑ i : Fin m, u i * v i ≤ U * V := by
    have hcs_sq : (∑ i : Fin m, u i * v i) ^ 2 ≤
        (∑ i : Fin m, u i ^ 2) * (∑ i : Fin m, v i ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    have hUV_sq : (U * V) ^ 2 = (∑ i : Fin m, u i ^ 2) * (∑ i : Fin m, v i ^ 2) := by
      have hU2 : U ^ 2 = ∑ i : Fin m, u i ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hV2 : V ^ 2 = ∑ i : Fin m, v i ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc
        (U * V) ^ 2 = U ^ 2 * V ^ 2 := by ring
        _ = (∑ i : Fin m, u i ^ 2) * (∑ i : Fin m, v i ^ 2) := by rw [hU2, hV2]
    rcases le_or_gt (∑ i : Fin m, u i * v i) 0 with hneg | hpos
    · exact hneg.trans (mul_nonneg hU hV)
    · rw [← hUV_sq] at hcs_sq
      exact le_of_sq_le_sq hcs_sq (mul_nonneg hU hV)
  have hU2 : ∑ i : Fin m, u i ^ 2 = U ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
  have hV2 : ∑ i : Fin m, v i ^ 2 = V ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
  have hexpand : ∑ i : Fin m, ((u i + v i) / 2) ^ 2 =
      ((∑ i : Fin m, u i ^ 2) + 2 * (∑ i : Fin m, u i * v i) + (∑ i : Fin m, v i ^ 2)) / 4 := by
    have hfun : (fun i : Fin m => ((u i + v i) / 2) ^ 2) =
        (fun i : Fin m => (u i ^ 2 + 2 * (u i * v i) + v i ^ 2) / 4) := by
      ext i
      ring
    rw [hfun, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  change ∑ i : Fin m, ((u i + v i) / 2) ^ 2 ≤ ((U + V) / 2) ^ 2
  rw [hexpand, hU2, hV2]
  nlinarith

/-- **Bobkov's Cube Tensorization Theorem** (*Ann. Probab.*, 1997, Proposition 2.2):
for any `n : ℕ` and `f : (Fin n → Bool) → [0, 1]`,
`I(𝔼[f]) ≤ 𝔼[√(I(f)² + |∇f|²)]`. -/
theorem bobkov_cube_tensorization :
    ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ), (∀ x, f x ∈ Icc 0 1) →
      gaussianIsoProfile (cubeExpect f) ≤
        cubeExpect (fun x => √(gaussianIsoProfile (f x) ^ 2 + cubeGradNorm f x ^ 2))
  | 0, f, _ => by
      let x0 : Fin 0 → Bool := fun i => Fin.elim0 i
      have huniq : ∀ x : Fin 0 → Bool, x = x0 := fun x => funext fun i => Fin.elim0 i
      have hexp : cubeExpect f = f x0 := by
        simp only [cubeExpect, pow_zero, div_one]
        rw [Fintype.sum_eq_single x0 fun x hx => False.elim (hx (huniq x))]
      have hrhs : cubeExpect (fun x => √(gaussianIsoProfile (f x) ^ 2 + cubeGradNorm f x ^ 2)) =
          gaussianIsoProfile (f x0) := by
        simp only [cubeExpect, pow_zero, div_one]
        rw [Fintype.sum_eq_single x0 fun x hx => False.elim (hx (huniq x))]
        have hgrad : cubeGradNorm f x0 = 0 := by simp [cubeGradNorm]
        rw [hgrad, zero_pow (by norm_num), add_zero, Real.sqrt_sq (gaussianIsoProfile_nonneg _)]
      rw [hexp, hrhs]
  | n + 1, f, hf => by
      let f0 : (Fin n → Bool) → ℝ := fun y => f (Fin.cons false y)
      let f1 : (Fin n → Bool) → ℝ := fun y => f (Fin.cons true y)
      let g : (Fin n → Bool) → ℝ := fun y => (f0 y + f1 y) / 2
      have hg_mem : ∀ y, g y ∈ Icc 0 1 := by
        intro y
        have h0 := hf (Fin.cons false y)
        have h1 := hf (Fin.cons true y)
        dsimp only [g, f0, f1]
        exact ⟨by linarith [h0.1, h1.1], by linarith [h0.2, h1.2]⟩
      have hih := bobkov_cube_tensorization n g hg_mem
      have hexp_eq : cubeExpect f = cubeExpect g := by
        rw [cubeExpect_succ f]
        simp only [cubeExpect, g, f0, f1]
        have hsum : (∑ y : Fin n → Bool, (f (Fin.cons false y) + f (Fin.cons true y)) / 2) =
            ((∑ y : Fin n → Bool, f (Fin.cons false y)) +
              (∑ y : Fin n → Bool, f (Fin.cons true y))) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
        rw [hsum]
        ring
      have hpt : ∀ y : Fin n → Bool,
          √(gaussianIsoProfile (g y) ^ 2 + cubeGradNorm g y ^ 2) ≤
            (√(gaussianIsoProfile (f0 y) ^ 2 + cubeGradNorm f (Fin.cons false y) ^ 2) +
              √(gaussianIsoProfile (f1 y) ^ 2 + cubeGradNorm f (Fin.cons true y) ^ 2)) / 2 := by
        intro y
        have h2pt := bobkov_two_point (hf (Fin.cons false y)) (hf (Fin.cons true y))
        let u : Fin (n + 1) → ℝ := Fin.cons
          (√(gaussianIsoProfile (f0 y) ^ 2 + ((f1 y - f0 y) / 2) ^ 2))
          (fun j => cubeGradCoord f (Fin.succ j) (Fin.cons false y))
        let v : Fin (n + 1) → ℝ := Fin.cons
          (√(gaussianIsoProfile (f1 y) ^ 2 + ((f1 y - f0 y) / 2) ^ 2))
          (fun j => cubeGradCoord f (Fin.succ j) (Fin.cons true y))
        have hmid_zero : gaussianIsoProfile (g y) ≤ (u 0 + v 0) / 2 := by
          simpa [bobkovTwoPointLHS, bobkovTwoPointRHS, u, v, g, f0, f1] using h2pt
        have hgrad_tail : ∀ j : Fin n, cubeGradCoord g j y = (u j.succ + v j.succ) / 2 := by
          intro j
          simp only [u, v, cubeGradCoord, g, f0, f1, flipCoord_cons_succ, Fin.cons_succ]
          ring
        have hlhs_sq : gaussianIsoProfile (g y) ^ 2 + cubeGradNorm g y ^ 2 ≤
            ∑ i : Fin (n + 1), ((u i + v i) / 2) ^ 2 := by
          have hgn : cubeGradNorm g y ^ 2 = ∑ j : Fin n, cubeGradCoord g j y ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          rw [hgn, Fin.sum_univ_succ]
          have htail : (∑ j : Fin n, cubeGradCoord g j y ^ 2) =
              ∑ j : Fin n, ((u j.succ + v j.succ) / 2) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hgrad_tail j]
          rw [htail]
          have h0_le : gaussianIsoProfile (g y) ^ 2 ≤ ((u 0 + v 0) / 2) ^ 2 := by
            have hn0 : 0 ≤ gaussianIsoProfile (g y) := gaussianIsoProfile_nonneg _
            nlinarith
          linarith
        have hstep1 : √(gaussianIsoProfile (g y) ^ 2 + cubeGradNorm g y ^ 2) ≤
            √(∑ i : Fin (n + 1), ((u i + v i) / 2) ^ 2) :=
          Real.sqrt_le_sqrt hlhs_sq
        have hstep2 := euclidean_norm_midpoint_le u v
        have hu_sq : ∑ i : Fin (n + 1), u i ^ 2 =
            gaussianIsoProfile (f0 y) ^ 2 + cubeGradNorm f (Fin.cons false y) ^ 2 := by
          rw [Fin.sum_univ_succ]
          have hgn : cubeGradNorm f (Fin.cons false y) ^ 2 =
              ∑ i : Fin (n + 1), cubeGradCoord f i (Fin.cons false y) ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          rw [hgn, Fin.sum_univ_succ]
          have hu0 : u 0 ^ 2 = gaussianIsoProfile (f0 y) ^ 2 + ((f1 y - f0 y) / 2) ^ 2 :=
            Real.sq_sqrt (by positivity)
          have hdiff0 : cubeGradCoord f 0 (Fin.cons false y) ^ 2 = ((f1 y - f0 y) / 2) ^ 2 := by
            simp [cubeGradCoord, flipCoord_cons_zero, f0, f1]
          have htail : (∑ j : Fin n, u j.succ ^ 2) =
              ∑ j : Fin n, cubeGradCoord f j.succ (Fin.cons false y) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [u, Fin.cons_succ]
          rw [hu0, hdiff0, htail]
          ring
        have hv_sq : ∑ i : Fin (n + 1), v i ^ 2 =
            gaussianIsoProfile (f1 y) ^ 2 + cubeGradNorm f (Fin.cons true y) ^ 2 := by
          rw [Fin.sum_univ_succ]
          have hgn : cubeGradNorm f (Fin.cons true y) ^ 2 =
              ∑ i : Fin (n + 1), cubeGradCoord f i (Fin.cons true y) ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          rw [hgn, Fin.sum_univ_succ]
          have hv0 : v 0 ^ 2 = gaussianIsoProfile (f1 y) ^ 2 + ((f1 y - f0 y) / 2) ^ 2 :=
            Real.sq_sqrt (by positivity)
          have hdiff0 : cubeGradCoord f 0 (Fin.cons true y) ^ 2 = ((f1 y - f0 y) / 2) ^ 2 := by
            simp only [cubeGradCoord, flipCoord_cons_zero, Bool.not_true, f0, f1]
            ring
          have htail : (∑ j : Fin n, v j.succ ^ 2) =
              ∑ j : Fin n, cubeGradCoord f j.succ (Fin.cons true y) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [v, Fin.cons_succ]
          rw [hv0, hdiff0, htail]
          ring
        rw [hu_sq, hv_sq] at hstep2
        exact hstep1.trans hstep2
      have hcomb : cubeExpect (fun y => √(gaussianIsoProfile (g y) ^ 2 + cubeGradNorm g y ^ 2)) ≤
          cubeExpect (fun x => √(gaussianIsoProfile (f x) ^ 2 + cubeGradNorm f x ^ 2)) := by
        rw [cubeExpect_succ]
        have hm := cubeExpect_mono hpt
        have hsplit : cubeExpect (fun y : Fin n → Bool =>
              (√(gaussianIsoProfile (f0 y) ^ 2 + cubeGradNorm f (Fin.cons false y) ^ 2) +
                √(gaussianIsoProfile (f1 y) ^ 2 + cubeGradNorm f (Fin.cons true y) ^ 2)) / 2) =
            (cubeExpect (fun y =>
                √(gaussianIsoProfile (f0 y) ^ 2 + cubeGradNorm f (Fin.cons false y) ^ 2)) +
              cubeExpect (fun y =>
                √(gaussianIsoProfile (f1 y) ^ 2 + cubeGradNorm f (Fin.cons true y) ^ 2))) / 2 := by
          simp only [cubeExpect, ← Finset.sum_div, Finset.sum_add_distrib]
          ring
        rw [hsplit] at hm
        exact hm
      rw [hexp_eq]
      exact hih.trans hcomb

/-- Indicator function `1_A : (Fin n → Bool) → ℝ` of a finite subset of `{0, 1}^n`. -/
def cubeIndicator {n : ℕ} (A : Finset (Fin n → Bool)) (x : Fin n → Bool) : ℝ :=
  if x ∈ A then 1 else 0

/-- Uniform Boolean probability `μ(A) = |A| / 2^n`. -/
noncomputable def cubeProb {n : ℕ} (A : Finset (Fin n → Bool)) : ℝ :=
  cubeExpect (cubeIndicator A)

/-- Formula `cubeProb A = A.card / 2^n`. -/
lemma cubeProb_eq {n : ℕ} (A : Finset (Fin n → Bool)) :
    cubeProb A = (A.card : ℝ) / (2 ^ n : ℝ) := by
  simp [cubeProb, cubeExpect, cubeIndicator]

/-- Vertex boundary sensitivity `s_A(x)` = number of neighbors of `x` across the cut `A`. -/
def cubeBoundaryDeg {n : ℕ} (A : Finset (Fin n → Bool)) (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if (flipCoord x i ∈ A) ≠ (x ∈ A) then 1 else 0

/-- Gradient norm of `1_A` equals `√(s_A(x)) / 2`. -/
lemma cubeGradNorm_indicator {n : ℕ} (A : Finset (Fin n → Bool)) (x : Fin n → Bool) :
    cubeGradNorm (cubeIndicator A) x = √(cubeBoundaryDeg A x : ℝ) / 2 := by
  have hcoord : ∀ i : Fin n, cubeGradCoord (cubeIndicator A) i x ^ 2 =
      (if (flipCoord x i ∈ A) ≠ (x ∈ A) then (1 : ℝ) else 0) / 4 := by
    intro i
    by_cases hxi : x ∈ A <;> by_cases hfi : flipCoord x i ∈ A <;>
      simp [cubeGradCoord, cubeIndicator, hxi, hfi] <;> norm_num
  have hsum : (∑ i : Fin n, cubeGradCoord (cubeIndicator A) i x ^ 2) =
      (cubeBoundaryDeg A x : ℝ) / 4 := by
    have hcast : (cubeBoundaryDeg A x : ℝ) =
        ∑ i : Fin n, if (flipCoord x i ∈ A) ≠ (x ∈ A) then (1 : ℝ) else 0 := by
      simp only [cubeBoundaryDeg, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [hcast, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => hcoord i
  rw [cubeGradNorm, hsum, Real.sqrt_div (Nat.cast_nonneg _), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- **Bobkov's Cube Set Isoperimetry**: `I(μ(A)) ≤ 𝔼[√(s_A(x)) / 2]`. -/
theorem bobkov_cube_set_isoperimetry {n : ℕ} (A : Finset (Fin n → Bool)) :
    gaussianIsoProfile (cubeProb A) ≤
      cubeExpect (fun x => √(cubeBoundaryDeg A x : ℝ) / 2) := by
  have hmem : ∀ x, cubeIndicator A x ∈ Icc 0 1 := by
    intro x
    by_cases hx : x ∈ A <;> simp [cubeIndicator, hx]
  have hten := bobkov_cube_tensorization n (cubeIndicator A) hmem
  have hzero : ∀ x, gaussianIsoProfile (cubeIndicator A x) = 0 := by
    intro x
    by_cases hx : x ∈ A <;> simp [cubeIndicator, hx]
  have hrhs : (fun x => √(gaussianIsoProfile (cubeIndicator A x) ^ 2 +
        cubeGradNorm (cubeIndicator A) x ^ 2)) =
      (fun x => √(cubeBoundaryDeg A x : ℝ) / 2) := by
    ext x
    rw [hzero x, zero_pow (by norm_num), zero_add,
      Real.sqrt_sq (show 0 ≤ cubeGradNorm (cubeIndicator A) x from Real.sqrt_nonneg _),
      cubeGradNorm_indicator]
  rw [hrhs] at hten
  exact hten

/-- Discrete `L¹` boundary `𝔼[|∇ 1_A|_1]` = `(1/2) * 𝔼[s_A(x)]`. -/
noncomputable def cubeL1Boundary {n : ℕ} (A : Finset (Fin n → Bool)) : ℝ :=
  cubeExpect (fun x => ∑ i : Fin n, |cubeGradCoord (cubeIndicator A) i x|)

/-- Discrete variance `Var[f] = 𝔼[f²] - 𝔼[f]²` on `{0, 1}^n`. -/
noncomputable def cubeVariance {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  cubeExpect (fun x => f x ^ 2) - cubeExpect f ^ 2

/-- Efron–Stein / Poincaré inequality on `{0, 1}^n`: `Var[f] ≤ 𝔼[∑_i (D_i f)²]`. -/
theorem l1_poincare_cube_variance :
    ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
      cubeVariance f ≤ cubeExpect (fun x => ∑ i : Fin n, cubeGradCoord f i x ^ 2)
  | 0, f => by
      let x0 : Fin 0 → Bool := fun i => Fin.elim0 i
      have huniq : ∀ x : Fin 0 → Bool, x = x0 := fun x => funext fun i => Fin.elim0 i
      have hexp : cubeExpect f = f x0 := by
        simp only [cubeExpect, pow_zero, div_one]
        rw [Fintype.sum_eq_single x0 fun x hx => False.elim (hx (huniq x))]
      have hexp2 : cubeExpect (fun x => f x ^ 2) = f x0 ^ 2 := by
        simp only [cubeExpect, pow_zero, div_one]
        rw [Fintype.sum_eq_single x0 fun x hx => False.elim (hx (huniq x))]
      have hgrad : cubeExpect (fun x => ∑ i : Fin 0, cubeGradCoord f i x ^ 2) = 0 := by
        simp [cubeExpect]
      rw [cubeVariance, hexp, hexp2, hgrad, sub_self]
  | n + 1, f => by
      let f0 : (Fin n → Bool) → ℝ := fun y => f (Fin.cons false y)
      let f1 : (Fin n → Bool) → ℝ := fun y => f (Fin.cons true y)
      let g : (Fin n → Bool) → ℝ := fun y => (f0 y + f1 y) / 2
      have hih := l1_poincare_cube_variance n g
      have hvar_split : cubeVariance f =
          cubeVariance g + cubeExpect (fun y => ((f1 y - f0 y) / 2) ^ 2) := by
        have hf2 : cubeExpect (fun x => f x ^ 2) =
            (cubeExpect (fun y => f0 y ^ 2) + cubeExpect (fun y => f1 y ^ 2)) / 2 :=
          cubeExpect_succ (fun x => f x ^ 2)
        have hfg : cubeExpect f = cubeExpect g := by
          rw [cubeExpect_succ f]
          simp only [cubeExpect, g, f0, f1, ← Finset.sum_div, Finset.sum_add_distrib]
          ring
        have hsum_eq : (cubeExpect (fun y => f0 y ^ 2) + cubeExpect (fun y => f1 y ^ 2)) / 2 =
            cubeExpect (fun y => g y ^ 2) + cubeExpect (fun y => ((f1 y - f0 y) / 2) ^ 2) := by
          simp only [cubeExpect]
          rw [← add_div, ← Finset.sum_add_distrib, ← add_div, ← Finset.sum_add_distrib]
          have hnum : (∑ y : Fin n → Bool, (f0 y ^ 2 + f1 y ^ 2)) / 2 =
              ∑ y : Fin n → Bool, (g y ^ 2 + ((f1 y - f0 y) / 2) ^ 2) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun y _ => ?_
            simp only [g]
            ring
          rw [div_div, mul_comm (2 ^ n : ℝ) 2, ← div_div, hnum]
        simp only [cubeVariance, hf2, hfg, hsum_eq]
        ring
      have hrhs_eq : cubeExpect (fun x => ∑ i : Fin (n + 1), cubeGradCoord f i x ^ 2) =
          cubeExpect (fun y => ((f1 y - f0 y) / 2) ^ 2) +
            (cubeExpect (fun y => ∑ j : Fin n, cubeGradCoord f j.succ (Fin.cons false y) ^ 2) +
              cubeExpect (fun y => ∑ j : Fin n, cubeGradCoord f j.succ (Fin.cons true y) ^ 2)) / 2 := by
        rw [cubeExpect_succ (fun x => ∑ i : Fin (n + 1), cubeGradCoord f i x ^ 2)]
        have hfalse : ∀ y, (∑ i : Fin (n + 1), cubeGradCoord f i (Fin.cons false y) ^ 2) =
            ((f1 y - f0 y) / 2) ^ 2 +
              ∑ j : Fin n, cubeGradCoord f j.succ (Fin.cons false y) ^ 2 := by
          intro y
          rw [Fin.sum_univ_succ]
          simp [cubeGradCoord, flipCoord_cons_zero, f0, f1]
        have htrue : ∀ y, (∑ i : Fin (n + 1), cubeGradCoord f i (Fin.cons true y) ^ 2) =
            ((f1 y - f0 y) / 2) ^ 2 +
              ∑ j : Fin n, cubeGradCoord f j.succ (Fin.cons true y) ^ 2 := by
          intro y
          rw [Fin.sum_univ_succ]
          have h0 : cubeGradCoord f 0 (Fin.cons true y) ^ 2 = ((f1 y - f0 y) / 2) ^ 2 := by
            simp only [cubeGradCoord, flipCoord_cons_zero, Bool.not_true, f0, f1]
            ring
          rw [h0]
        simp only [cubeExpect] at hfalse htrue ⊢
        have h1 : ∑ y, (∑ i : Fin (n + 1), cubeGradCoord f i (Fin.cons false y) ^ 2) =
            ∑ y, ((f1 y - f0 y) / 2) ^ 2 +
              ∑ y, ∑ j : Fin n, cubeGradCoord f j.succ (Fin.cons false y) ^ 2 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ => hfalse y
        have h2 : ∑ y, (∑ i : Fin (n + 1), cubeGradCoord f i (Fin.cons true y) ^ 2) =
            ∑ y, ((f1 y - f0 y) / 2) ^ 2 +
              ∑ y, ∑ j : Fin n, cubeGradCoord f j.succ (Fin.cons true y) ^ 2 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ => htrue y
        rw [h1, h2]
        ring
      have htail_le : cubeExpect (fun y => ∑ j : Fin n, cubeGradCoord g j y ^ 2) ≤
          (cubeExpect (fun y => ∑ j : Fin n, cubeGradCoord f j.succ (Fin.cons false y) ^ 2) +
            cubeExpect (fun y => ∑ j : Fin n, cubeGradCoord f j.succ (Fin.cons true y) ^ 2)) / 2 := by
        have hpt : ∀ y : Fin n → Bool,
            (∑ j : Fin n, cubeGradCoord g j y ^ 2) ≤
              ((∑ j : Fin n, cubeGradCoord f j.succ (Fin.cons false y) ^ 2) +
                (∑ j : Fin n, cubeGradCoord f j.succ (Fin.cons true y) ^ 2)) / 2 := by
          intro y
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_le_sum fun j _ => ?_
          have hg_eq : cubeGradCoord g j y =
              (cubeGradCoord f j.succ (Fin.cons false y) +
                cubeGradCoord f j.succ (Fin.cons true y)) / 2 := by
            simp only [cubeGradCoord, g, f0, f1, flipCoord_cons_succ]
            ring
          rw [hg_eq]
          nlinarith [sq_nonneg (cubeGradCoord f j.succ (Fin.cons false y) -
            cubeGradCoord f j.succ (Fin.cons true y))]
        have hm := cubeExpect_mono hpt
        have hsplit : cubeExpect (fun y : Fin n → Bool =>
              ((∑ j : Fin n, cubeGradCoord f j.succ (Fin.cons false y) ^ 2) +
                (∑ j : Fin n, cubeGradCoord f j.succ (Fin.cons true y) ^ 2)) / 2) =
            (cubeExpect (fun y => ∑ j : Fin n, cubeGradCoord f j.succ (Fin.cons false y) ^ 2) +
              cubeExpect (fun y => ∑ j : Fin n, cubeGradCoord f j.succ (Fin.cons true y) ^ 2)) / 2 := by
          simp only [cubeExpect, ← Finset.sum_div, Finset.sum_add_distrib]
          ring
        linarith [hm, hsplit]
      linarith [hvar_split, hih, hrhs_eq, htail_le]

/-- **Discrete `L¹` Poincaré Inequality** on `{0, 1}^n`: `2 μ(A)(1 - μ(A)) ≤ 𝔼[|∇ 1_A|₁]`. -/
theorem l1_poincare_cube_set {n : ℕ} (A : Finset (Fin n → Bool)) :
    2 * cubeProb A * (1 - cubeProb A) ≤ cubeL1Boundary A := by
  have hvar : cubeVariance (cubeIndicator A) = cubeProb A * (1 - cubeProb A) := by
    have hsq : (fun x => cubeIndicator A x ^ 2) = cubeIndicator A := by
      ext x
      by_cases hx : x ∈ A <;> simp [cubeIndicator, hx]
    simp only [cubeVariance, hsq, cubeProb]
    ring
  have hgrad_id : ∀ x (i : Fin n),
      cubeGradCoord (cubeIndicator A) i x ^ 2 =
        |cubeGradCoord (cubeIndicator A) i x| / 2 := by
    intro x i
    by_cases hx : x ∈ A <;> by_cases hfi : flipCoord x i ∈ A <;>
      simp [cubeGradCoord, cubeIndicator, hx, hfi] <;> norm_num
  have hp := l1_poincare_cube_variance n (cubeIndicator A)
  have hrhs : cubeExpect (fun x => ∑ i : Fin n, cubeGradCoord (cubeIndicator A) i x ^ 2) =
      cubeL1Boundary A / 2 := by
    simp only [cubeL1Boundary, cubeExpect]
    have hsum : (∑ x : Fin n → Bool, ∑ i : Fin n, cubeGradCoord (cubeIndicator A) i x ^ 2) =
        (∑ x : Fin n → Bool, ∑ i : Fin n, |cubeGradCoord (cubeIndicator A) i x|) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => hgrad_id x i
    rw [hsum]
    ring
  rw [hvar, hrhs] at hp
  linarith

/-- Mill's ratio tail upper bound: `Φ(-c) ≤ φ(-c) / c` for `c > 0`. -/
lemma stdGaussianCDF_neg_le_div {c : ℝ} (hc : 0 < c) :
    stdGaussianCDF (-c) ≤ stdGaussianPDF (-c) / c := by
  have hlim : Tendsto (fun M : ℝ => ∫ t in M..(-c), stdGaussianPDF t) atBot
      (𝓝 (∫ t in Iic (-c), stdGaussianPDF t)) :=
    intervalIntegral_tendsto_integral_Iic (-c) integrable_stdGaussianPDF.integrableOn tendsto_id
  have hbound : ∀ M : ℝ, M ≤ -c →
      ∫ t in M..(-c), stdGaussianPDF t ≤ stdGaussianPDF (-c) / c := by
    intro M hM
    have hmono : ∫ t in M..(-c), stdGaussianPDF t ≤
        ∫ t in M..(-c), (-t / c) * stdGaussianPDF t := by
      have hcont : Continuous (fun t : ℝ => (-t / c) * stdGaussianPDF t) :=
        (continuous_id.neg.div_const c).mul continuous_stdGaussianPDF
      refine intervalIntegral.integral_mono_on (μ := volume) hM
        (continuous_stdGaussianPDF.intervalIntegrable M (-c))
        (hcont.intervalIntegrable M (-c))
        ?_
      intro t ht
      have h1 : 1 ≤ -t / c := (one_le_div hc).2 (by linarith [ht.2])
      simpa using mul_le_mul_of_nonneg_right h1 (stdGaussianPDF_nonneg t)
    have hprim : ∀ t ∈ uIcc M (-c), HasDerivAt (fun s => stdGaussianPDF s / c)
        ((-t / c) * stdGaussianPDF t) t := by
      intro t _
      convert (hasDerivAt_stdGaussianPDF t).div_const c using 1
      ring
    have heval : ∫ t in M..(-c), (-t / c) * stdGaussianPDF t =
        stdGaussianPDF (-c) / c - stdGaussianPDF M / c := by
      have hcont : Continuous (fun t : ℝ => (-t / c) * stdGaussianPDF t) :=
        (continuous_id.neg.div_const c).mul continuous_stdGaussianPDF
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hcont.intervalIntegrable M (-c))
    rw [heval] at hmono
    have hm_nonneg : 0 ≤ stdGaussianPDF M / c := div_nonneg (stdGaussianPDF_nonneg M) hc.le
    linarith
  rw [stdGaussianCDF_eq_integral_Iic (-c)]
  refine le_of_tendsto hlim ?_
  rw [Filter.eventually_atBot]
  exact ⟨-c, hbound⟩

/-- **Mill's Ratio Lower Bound on `gaussianIsoProfile`**:
for `p ∈ (0, 1 / 2]`, `p * |Φ⁻¹(p)| ≤ I(p)`. -/
theorem gaussianIsoProfile_ge_mills {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    p * |stdGaussianQuantile p| ≤ gaussianIsoProfile p := by
  let u := stdGaussianQuantile p
  have hp_lt1 : p < 1 := by linarith
  have hu_le : u ≤ 0 := stdGaussianQuantile_le_zero_of_le_half hp0 hp1
  rcases eq_or_lt_of_le hu_le with hu0 | hu_neg
  · simp [u, hu0, gaussianIsoProfile_nonneg]
  · have hc : 0 < -u := neg_pos.2 hu_neg
    have hmills := stdGaussianCDF_neg_le_div hc
    have hcdf : stdGaussianCDF u = p := stdGaussianCDF_stdGaussianQuantile hp0 hp_lt1
    have hu_neg_eq : -(-u) = u := neg_neg u
    rw [hu_neg_eq, hcdf] at hmills
    have hI : gaussianIsoProfile p = stdGaussianPDF u := by
      simp only [gaussianIsoProfile, hp0, hp_lt1, and_self, ite_true, u]
    have habs : |u| = -u := abs_of_neg hu_neg
    rw [hI, habs]
    exact (le_div_iff₀ hc).1 hmills

/-- Quantile logarithmic lower bound: for `p ∈ (0, 1 / 2]`,
`2 * (log(1/p) - log √(2π)) ≤ (|Φ⁻¹(p)| + 1)²`. -/
theorem bobkov_rate_log_lower_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    2 * (Real.log (1 / p) - Real.log (√(2 * Real.pi))) ≤
      (|stdGaussianQuantile p| + 1) ^ 2 := by
  let u := stdGaussianQuantile p
  have hp_lt1 : p < 1 := by linarith
  have hu_le : u ≤ 0 := stdGaussianQuantile_le_zero_of_le_half hp0 hp1
  have hint : stdGaussianPDF (u - 1) ≤ ∫ t in (u - 1)..u, stdGaussianPDF t := by
    have hconst : ∫ _ in (u - 1)..u, stdGaussianPDF (u - 1) = stdGaussianPDF (u - 1) := by simp
    nth_rw 1 [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _)
      (continuous_stdGaussianPDF.intervalIntegrable _ _) ?_
    intro t ht
    simp only [stdGaussianPDF_eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have hsq : t ^ 2 ≤ (u - 1) ^ 2 := by nlinarith [ht.1, ht.2]
    linarith
  have hp_ge : stdGaussianPDF (u - 1) ≤ p := by
    have hsub : ∫ t in (u - 1)..u, stdGaussianPDF t ≤ stdGaussianCDF u := by
      rw [← stdGaussianCDF_sub_eq_intervalIntegral]
      linarith [stdGaussianCDF_nonneg (u - 1)]
    rw [stdGaussianCDF_stdGaussianQuantile hp0 hp_lt1] at hsub
    exact hint.trans hsub
  have hlog := Real.log_le_log (stdGaussianPDF_pos (u - 1)) hp_ge
  rw [stdGaussianPDF_eq, Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne')
    (Real.exp_pos _).ne', Real.log_inv, Real.log_exp] at hlog
  have hlogp : Real.log (1 / p) = -Real.log p := by
    rw [one_div, Real.log_inv]
  have habs : (u - 1) ^ 2 = (|u| + 1) ^ 2 := by
    rw [abs_of_nonpos hu_le]
    ring
  rw [hlogp, ← habs]
  linarith

/-- **Bobkov Beats `L¹` Poincaré by `Ω(√(log(1/μ)))`**: for every multiplier `C > 0`,
there exists `p₀ ∈ (0, 1/2)` such that `I(p) > C * (2 p (1 - p))` for all `p ∈ (0, p₀)`. -/
theorem bobkov_beats_l1_poincare_asymptotic (C : ℝ) (hC : 0 < C) :
    ∃ p₀ ∈ Ioo 0 (1 / 2), ∀ p ∈ Ioo 0 p₀,
      C * (2 * p * (1 - p)) < gaussianIsoProfile p := by
  let c := 2 * C + 1
  let p₀ := stdGaussianCDF (-c)
  have hc : 0 < c := by linarith
  have hp₀_pos : 0 < p₀ := stdGaussianCDF_pos (-c)
  have hp₀_half : p₀ < 1 / 2 := by
    rw [← stdGaussianCDF_zero]
    exact strictMono_stdGaussianCDF (by linarith)
  refine ⟨p₀, ⟨hp₀_pos, hp₀_half⟩, fun p hp => ?_⟩
  have hp_half : p < 1 / 2 := hp.2.trans hp₀_half
  have hq : stdGaussianQuantile p < -c := by
    rw [← stdGaussianQuantile_stdGaussianCDF (-c)]
    exact strictMonoOn_stdGaussianQuantile ⟨hp.1, by linarith⟩
      ⟨stdGaussianCDF_pos _, stdGaussianCDF_lt_one _⟩ hp.2
  have habs : c < |stdGaussianQuantile p| := by
    have hneg : stdGaussianQuantile p < 0 := by linarith
    rw [abs_of_neg hneg]
    linarith
  have hmills := gaussianIsoProfile_ge_mills hp.1 hp_half.le
  have h1 : 2 * C * p < p * |stdGaussianQuantile p| := by
    have : 2 * C < |stdGaussianQuantile p| := by linarith
    have hmul := mul_lt_mul_of_pos_right this hp.1
    linarith
  have h2 : C * (2 * p * (1 - p)) ≤ 2 * C * p := by
    have h1p : 1 - p ≤ 1 := by linarith [hp.1]
    have hpos : 0 ≤ 2 * C * p := mul_nonneg (mul_nonneg (by norm_num) hC.le) hp.1.le
    calc
      C * (2 * p * (1 - p)) = (2 * C * p) * (1 - p) := by ring
      _ ≤ (2 * C * p) * 1 := mul_le_mul_of_nonneg_left h1p hpos
      _ = 2 * C * p := mul_one _
  linarith

/-- Hamming weight `|{i : x i = true}|` on `{0, 1}^n`. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

/-- Hamming ball `{x ∈ {0, 1}^n : wt(x) ≤ r}`. -/
def hammingBall (n r : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => hammingWeight x ≤ r

/-- Cardinality of `hammingBall n 0` is `1`. -/
lemma card_hammingBall_zero (n : ℕ) : (hammingBall n 0).card = 1 := by
  have huniq : hammingBall n 0 = {fun _ => false} := by
    ext x
    rw [hammingBall, Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, Nat.le_zero, hammingWeight, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    constructor
    · intro hx
      ext i
      have hfi := hx (x := i)
      cases hxi : x i <;> simp_all
    · intro hx i _
      simp [hx]
  rw [huniq, Finset.card_singleton]

/-- Cardinality of `hammingBall n 1` is `n + 1`. -/
lemma card_hammingBall_one (n : ℕ) : (hammingBall n 1).card = n + 1 := by
  let singleTrue : Fin n → (Fin n → Bool) := fun i j => decide (j = i)
  have hball : hammingBall n 1 =
      insert (fun _ => false) (Finset.univ.image singleTrue) := by
    ext x
    rw [hammingBall, Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro hx
      unfold hammingWeight at hx
      rcases Nat.eq_zero_or_pos (Finset.univ.filter fun i => x i = true).card with h0 | hpos
      · left
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
        ext i
        cases hxi : x i <;> simp_all
      · right
        have h1 : (Finset.univ.filter fun i => x i = true).card = 1 := le_antisymm hx hpos
        obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
        refine ⟨i, ?_⟩
        ext j
        have hmem : j ∈ Finset.univ.filter (fun k => x k = true) ↔ j = i := by rw [hi]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        by_cases hj : j = i
        · subst hj
          simp [singleTrue, hmem.2 rfl]
        · cases hxj : x j
          · simp [singleTrue, hj]
          · exact False.elim (hj (hmem.1 hxj))
    · rintro (rfl | ⟨i, rfl⟩)
      · simp [hammingWeight]
      · unfold hammingWeight
        have hfilt : (Finset.univ.filter fun j : Fin n => singleTrue i j = true) = {i} := by
          ext j
          simp [singleTrue]
        rw [hfilt, Finset.card_singleton]
  rw [hball, Finset.card_insert_of_notMem, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have := congrFun hij i
    simp only [singleTrue, decide_true, Bool.true_eq, decide_eq_true_eq] at this
    exact this
  · intro hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    have := congrFun hi i
    simp [singleTrue] at this

/-- Lower bound `1 / (2 * 3^12) ≤ Φ(-4)` proved from `π < 4` and `e < 3`. -/
lemma stdGaussianCDF_neg_four_ge : (1 : ℝ) / (2 ^ 21) < stdGaussianCDF (-4) := by
  have hint : stdGaussianPDF (-4.5) / 2 ≤ ∫ t in (-4.5 : ℝ)..(-4 : ℝ), stdGaussianPDF t := by
    have hconst : ∫ _ in (-4.5 : ℝ)..(-4 : ℝ), stdGaussianPDF (-4.5) =
        stdGaussianPDF (-4.5) / 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    nth_rw 1 [← hconst]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (continuous_const.intervalIntegrable _ _)
      (continuous_stdGaussianPDF.intervalIntegrable _ _) ?_
    intro t ht
    simp only [stdGaussianPDF_eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have hsq : t ^ 2 ≤ (-4.5 : ℝ) ^ 2 := by nlinarith [ht.1, ht.2]
    linarith
  have hcdf : ∫ t in (-4.5 : ℝ)..(-4 : ℝ), stdGaussianPDF t ≤ stdGaussianCDF (-4) := by
    rw [← stdGaussianCDF_sub_eq_intervalIntegral]
    linarith [stdGaussianCDF_nonneg (-4.5)]
  have hpi : √(2 * Real.pi) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_four]
  have hexp : Real.exp ((4.5 : ℝ) ^ 2 / 2) < 3 ^ 11 := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h11 : Real.exp ((4.5 : ℝ) ^ 2 / 2) ≤ Real.exp (((11 : ℕ) : ℝ) * 1) :=
      Real.exp_le_exp.2 (by norm_num)
    have hpow : Real.exp (((11 : ℕ) : ℝ) * 1) = Real.exp 1 ^ 11 := Real.exp_nat_mul 1 11
    have h3 : Real.exp 1 ^ 11 < 3 ^ 11 := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num)
    exact lt_of_le_of_lt (h11.trans_eq hpow) h3
  have hpdf : (1 : ℝ) / (3 ^ 12) < stdGaussianPDF (-4.5) := by
    rw [stdGaussianPDF_eq]
    rw [show -(-4.5 : ℝ) ^ 2 / 2 = -((4.5 : ℝ) ^ 2 / 2) by norm_num, Real.exp_neg]
    have hden : √(2 * Real.pi) * Real.exp ((4.5 : ℝ) ^ 2 / 2) < 3 ^ 12 := by
      have hmul := mul_lt_mul' hpi.le hexp (Real.exp_pos _).le (by norm_num)
      linarith [show (3 : ℝ) * 3 ^ 11 = 3 ^ 12 by ring]
    rw [← mul_inv, one_div]
    exact (inv_lt_inv₀ (by positivity) (mul_pos (Real.sqrt_pos.2 (by positivity))
      (Real.exp_pos _))).2 hden
  have hnum : (1 : ℝ) / (2 ^ 21) < (1 : ℝ) / (2 * 3 ^ 12) := by norm_num
  have hdiv : (1 : ℝ) / (2 * 3 ^ 12) < stdGaussianPDF (-4.5) / 2 := by linarith
  linarith [hint, hcdf]

/-- Concrete sparse Hamming-ball witness (`n = 21, r = 0`): Bobkov's `I(μ)` beats
`2 * (2 μ (1 - μ))` (twice the `L¹` Poincaré lower bound). -/
theorem sparse_hammingBall_zero_beats_poincare :
    2 * (2 * cubeProb (hammingBall 21 0) * (1 - cubeProb (hammingBall 21 0))) <
      gaussianIsoProfile (cubeProb (hammingBall 21 0)) := by
  have hprob : cubeProb (hammingBall 21 0) = (1 : ℝ) / 2 ^ 21 := by
    rw [cubeProb_eq, card_hammingBall_zero]
    norm_num
  have hp0 : 0 < cubeProb (hammingBall 21 0) := by rw [hprob]; positivity
  have hp_half : cubeProb (hammingBall 21 0) ≤ 1 / 2 := by rw [hprob]; norm_num
  have hlt : cubeProb (hammingBall 21 0) < stdGaussianCDF (-4) := by
    rw [hprob]
    exact stdGaussianCDF_neg_four_ge
  have hq : stdGaussianQuantile (cubeProb (hammingBall 21 0)) < -4 := by
    rw [← stdGaussianQuantile_stdGaussianCDF (-4)]
    exact strictMonoOn_stdGaussianQuantile ⟨hp0, by linarith⟩
      ⟨stdGaussianCDF_pos _, stdGaussianCDF_lt_one _⟩ hlt
  have habs : 4 < |stdGaussianQuantile (cubeProb (hammingBall 21 0))| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hmills := gaussianIsoProfile_ge_mills hp0 hp_half
  have h4p : 4 * cubeProb (hammingBall 21 0) <
      cubeProb (hammingBall 21 0) * |stdGaussianQuantile (cubeProb (hammingBall 21 0))| := by
    linarith [mul_lt_mul_of_pos_right habs hp0]
  nlinarith [hp0]

/-- Concrete sparse `r = 1` Hamming-ball witness (`n = 26, r = 1`, `μ = 27 / 2^26`):
Bobkov's `I(μ)` strictly exceeds `2 * (2 μ (1 - μ))`. -/
theorem sparse_hammingBall_one_beats_poincare :
    2 * (2 * cubeProb (hammingBall 26 1) * (1 - cubeProb (hammingBall 26 1))) <
      gaussianIsoProfile (cubeProb (hammingBall 26 1)) := by
  have hprob : cubeProb (hammingBall 26 1) = (27 : ℝ) / 2 ^ 26 := by
    rw [cubeProb_eq, card_hammingBall_one]
    norm_num
  have hp0 : 0 < cubeProb (hammingBall 26 1) := by rw [hprob]; positivity
  have hp_half : cubeProb (hammingBall 26 1) ≤ 1 / 2 := by rw [hprob]; norm_num
  have hlt : cubeProb (hammingBall 26 1) < stdGaussianCDF (-4) := by
    have hnum : (27 : ℝ) / 2 ^ 26 < 1 / 2 ^ 21 := by norm_num
    linarith [hprob, hnum, stdGaussianCDF_neg_four_ge]
  have hq : stdGaussianQuantile (cubeProb (hammingBall 26 1)) < -4 := by
    rw [← stdGaussianQuantile_stdGaussianCDF (-4)]
    exact strictMonoOn_stdGaussianQuantile ⟨hp0, by linarith⟩
      ⟨stdGaussianCDF_pos _, stdGaussianCDF_lt_one _⟩ hlt
  have habs : 4 < |stdGaussianQuantile (cubeProb (hammingBall 26 1))| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hmills := gaussianIsoProfile_ge_mills hp0 hp_half
  have h4p : 4 * cubeProb (hammingBall 26 1) <
      cubeProb (hammingBall 26 1) * |stdGaussianQuantile (cubeProb (hammingBall 26 1))| := by
    linarith [mul_lt_mul_of_pos_right habs hp0]
  nlinarith [hp0]

end CubeTensorization

end PNP.Bobkov97
