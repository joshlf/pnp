/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Bobkov97DiscreteCubeIsoperimetryCore
import PNP.MOO10NoiseStabilityInvarianceTheorem

/-!
# 1D Heat-Flow Borell Inequality, Gaussian Stability Bridge, and KKO Fourier Tails

Proves Borell's `1D` two-function Gaussian noise-stability inequality via Ornstein–Uhlenbeck heat flow,
tensorizes to `ℝ^n`, resolves `MOO10` Majority-Is-Stablest unconditionally via continuous CLT invariance,
and establishes `KKO '12/'18` rotational sensitivity subadditivity and `Ω(Var[f]/k)` Fourier tails.

## References & Prior Art
- Borell (`1975`), *Invent. Math.* **30**:207–216 (`doi:10.1007/bf01425510`).
- Borell (`1985`), *Z. Wahrsch. Verw. Gebiete* **70**(1):1–13 (`doi:10.1007/BF00532234`).
- Mossel–O'Donnell–Oleszkiewicz (`2010`), *Ann. Math.* **171**(1):295–341 (`doi:10.4007/annals.2010.171.295`).
- Kindler–O'Donnell (`2012`), *CCC '12*, pp. 137–147 (`doi:10.1109/CCC.2012.35`).
- Kane–Kindler–O'Donnell (`2018`), *Israel J. Math.* **228**(1):215–238 (`doi:10.1007/s11856-018-1646-8`).
- Prior art (`Fin 1` base case proved here from first principles): `https://github.com/cslib-community/cslib-frontier`.

## Contents
1. `CorrelatedGaussian`: `stdGaussian`, `correlatedGaussianPi`, `stdGaussian_stein_identity`, moments `≤ 4`.
2. `GaussianQuadrant`: `gaussianQuadrant`, `qDeriv1`/`qDeriv2`/`bivQ`, Sheppard `gaussianQuadrant_half_eq`.
3. `OUHeatFlow`: `ouFlow`, heat PDE, `borell_kernel_contraction_oneD`, `twoFunctionBorell_fin`.
4. `MOO10Resolution`: `not_borellGaussianIsoperimetry_of_balanced_half`, `moo10_majority_is_stablest_unconditional`.
5. `KKO18FourierTails`: `rotL1Sens`, `kko_rotL1Sens_subadditive`, `kko18_fourier_tail_lower_bound`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal MeasureTheory

namespace PNP.Borell1D

open PNP.Bobkov97 PNP.MOO10HypercontractivityInvarianceCore PNP.MOO10LowInfluenceGaussianInvarianceCore
open PNP.MOO10NoiseStabilityInvarianceTheorem

section CorrelatedGaussian
/-- Standard normal probability measure `N(0, 1)` on `ℝ`. -/
noncomputable def stdGaussian : Measure ℝ := gaussianReal 0 1
/-- Standard normal product measure on `ℝ^n` (`Fin n → ℝ`). -/
noncomputable def stdGaussianPi (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => stdGaussian
/-- `stdGaussian` is a probability measure. -/
instance instIsProbabilityMeasureStdGaussian : IsProbabilityMeasure stdGaussian :=
  instIsProbabilityMeasureGaussianReal 0 1
/-- `stdGaussianPi n` is a probability measure. -/
instance instIsProbabilityMeasureStdGaussianPi (n : ℕ) : IsProbabilityMeasure (stdGaussianPi n) := by
  unfold stdGaussianPi; infer_instance
/-- `stdGaussianPDF` coincides with `gaussianPDFReal 0 1`. -/
lemma stdGaussianPDF_eq_gaussianPDFReal (x : ℝ) : stdGaussianPDF x = gaussianPDFReal 0 1 x := by
  rw [stdGaussianPDF_eq, gaussianPDFReal]; simp
/-- Integral against `stdGaussian` rewritten against Lebesgue density `stdGaussianPDF`. -/
lemma integral_stdGaussian_eq {f : ℝ → ℝ} : ∫ x, f x ∂stdGaussian = ∫ x, f x * stdGaussianPDF x := by
  rw [stdGaussian, integral_gaussianReal_eq_integral_smul one_ne_zero]
  congr 1; ext x; rw [smul_eq_mul, mul_comm, stdGaussianPDF_eq_gaussianPDFReal]
private lemma iI01 {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hm : Measurable f) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Integrable f μ :=
  Integrable.of_mem_Icc 0 1 hm.aemeasurable (ae_of_all _ hf)
private lemma int_sq01 {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hm : Measurable f) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Integrable (fun x => f x ^ 2) μ :=
  Integrable.of_mem_Icc 0 1 (hm.pow_const 2).aemeasurable
    (ae_of_all _ fun x => ⟨sq_nonneg _, by nlinarith [(hf x).1, (hf x).2]⟩)
private lemma int_I01_m {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hm : Measurable f) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : (∫ x, f x ∂μ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨integral_nonneg fun x => (hf x).1,
    (integral_mono (iI01 hm hf) (integrable_const 1) fun x => (hf x).2).trans_eq (by simp)⟩
private lemma gauAff_map (m : ℝ) {v : ℝ} (hv : 0 < v) :
    stdGaussian.map (fun z => m + √v * z) = gaussianReal m (⟨v, hv.le⟩ : ℝ≥0) := by
  let v0 : ℝ≥0 := ⟨v, hv.le⟩; have hm_mul : stdGaussian.map (fun z => √v * z) = gaussianReal 0 v0 := by
    rw [stdGaussian, gaussianReal_map_const_mul]; congr 1; · ring
    · exact NNReal.eq (by simp [Real.sq_sqrt hv.le]; rfl)
  change stdGaussian.map ((fun w => m + w) ∘ (fun z => √v * z)) = gaussianReal m v0
  rw [← Measure.map_map (by fun_prop) (by fun_prop), hm_mul, gaussianReal_map_const_add, zero_add]
private lemma stdGauPDF_le1 (z : ℝ) : stdGaussianPDF z ≤ 1 := by
  rw [stdGaussianPDF_eq]
  have h1 : 1 ≤ √(2 * Real.pi) := (show (1 : ℝ) = √1 by simp).symm ▸ Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  have hexp : Real.exp (-z ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by norm_num))
  nlinarith [inv_le_one_of_one_le₀ h1, Real.exp_pos (-z ^ 2 / 2)]
/-- Every polynomial power `|x|^k` is integrable against `stdGaussian`. -/
lemma integrable_abs_pow_stdGaussian (k : ℕ) : Integrable (fun x : ℝ => |x| ^ k) stdGaussian := by
  have h1 : Integrable (fun x : ℝ => Real.exp x) stdGaussian :=
    (by simpa [stdGaussian] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1)
  have h2 : Integrable (fun x : ℝ => Real.exp (-x)) stdGaussian :=
    (by simpa [stdGaussian] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1))
  refine ((h1.add h2).const_mul (k.factorial : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  have hkpos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
  have hterm : |x| ^ k / (k.factorial : ℝ) ≤ Real.exp |x| :=
    (Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg (abs_nonneg x) i) (Nat.cast_nonneg _))
      (Finset.mem_range.2 (Nat.lt_succ_self k))).trans (Real.sum_le_exp_of_nonneg (abs_nonneg x) (k + 1))
  have hexp_abs : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with hx | hx <;> [rw [abs_of_nonneg hx]; rw [abs_of_nonpos hx]] <;>
      linarith [Real.exp_pos x, Real.exp_pos (-x)]
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg x) k)]
  exact (((div_le_iff₀ hkpos).1 hterm).trans_eq (mul_comm _ _)).trans (mul_le_mul_of_nonneg_left hexp_abs hkpos.le)
private lemma int_id_gau : Integrable (fun x : ℝ => x) stdGaussian :=
  (integrable_abs_pow_stdGaussian 1).mono' measurable_id.aestronglyMeasurable (ae_of_all _ fun x => by
    simp [Real.norm_eq_abs])
private lemma int_sq_gau : Integrable (fun x : ℝ => x ^ 2) stdGaussian :=
  (integrable_abs_pow_stdGaussian 2).mono' (by fun_prop) (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_sq, sq_abs])
/-- Every polynomial power `|x|^k * φ(x)` is Lebesgue-integrable on `ℝ`. -/
lemma i_ap_pdf (k : ℕ) : Integrable (fun x : ℝ => |x| ^ k * stdGaussianPDF x) := by
  have hi := integrable_abs_pow_stdGaussian k; rw [stdGaussian, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hi
  convert hi using 1; ext x; rw [toReal_gaussianPDF, stdGaussianPDF_eq_gaussianPDFReal, mul_comm]
/-- Integrability of any continuous/measurable function with polynomial growth against `φ`. -/
lemma integrable_mul_stdGaussianPDF_of_poly_bound {g : ℝ → ℝ} (hg : Measurable g) (C : ℝ) (k : ℕ)
    (hbd : ∀ x : ℝ, |g x| ≤ C * (1 + |x| ^ k)) : Integrable (fun x : ℝ => g x * stdGaussianPDF x) := by
  refine (((i_ap_pdf 0).add (i_ap_pdf k)).const_mul |C|).mono'
    (hg.mul continuous_stdGaussianPDF.measurable).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdGaussianPDF_nonneg x)]
  have hc : C * (1 + |x| ^ k) ≤ |C| * (|x| ^ 0 + |x| ^ k) := by
    rw [pow_zero]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  exact (mul_le_mul_of_nonneg_right ((hbd x).trans hc) (stdGaussianPDF_nonneg x)).trans_eq
    (by simp only [Pi.add_apply]; ring)
private lemma one_add_le2 (a b : ℕ) (hab : a ≤ b) (x : ℝ) : 1 + |x| ^ a ≤ 2 * (1 + |x| ^ b) := by
  have hb0 : 0 ≤ |x| ^ b := pow_nonneg (abs_nonneg x) b; rcases le_total |x| 1 with hx | hx
  { have : |x| ^ a ≤ 1 := pow_le_one₀ (abs_nonneg x) hx; linarith }
  { have : |x| ^ a ≤ |x| ^ b := pow_le_pow_right₀ hx hab; linarith }
private lemma prod_one_add (a b : ℕ) (x : ℝ) : (1 + |x| ^ a) * (1 + |x| ^ b) ≤ 4 * (1 + |x| ^ (a + b)) := by
  have ha0 : 0 ≤ |x| ^ a := pow_nonneg (abs_nonneg x) a; have hb0 : 0 ≤ |x| ^ b := pow_nonneg (abs_nonneg x) b
  have hab0 : 0 ≤ |x| ^ (a + b) := pow_nonneg (abs_nonneg x) (a + b); rcases le_total |x| 1 with hx | hx
  · have := pow_le_one₀ (n := a) (abs_nonneg x) hx; have := pow_le_one₀ (n := b) (abs_nonneg x) hx; nlinarith
  · have := pow_le_pow_right₀ hx (Nat.le_add_right a b); have := pow_le_pow_right₀ hx (Nat.le_add_left b a)
    have : |x| ^ a * |x| ^ b = |x| ^ (a + b) := (pow_add _ _ _).symm; nlinarith
private lemma abs_mul_1add (d : ℕ) (x : ℝ) : |x| * (1 + |x| ^ d) ≤ 2 * (1 + |x| ^ (d + 1)) := by
  have hp : |x| * |x| ^ d = |x| ^ (d + 1) := (pow_succ' _ _).symm; have h1 : 0 ≤ |x| ^ d := pow_nonneg (abs_nonneg x) d
  rcases le_total |x| 1 with h | h
  { have : |x| ^ d ≤ 1 := pow_le_one₀ (abs_nonneg x) h; nlinarith [pow_nonneg (abs_nonneg x) (d + 1)] }
  { have h2 : |x| ≤ |x| ^ (d + 1) := le_self_pow₀ h (Nat.succ_ne_zero d); linarith }
private lemma meas_deriv {h h' : ℝ → ℝ} (hd : ∀ x : ℝ, HasDerivAt h (h' x) x) : Measurable h' := by
  have hm_h : Measurable h := (continuous_iff_continuousAt.2 fun x => (hd x).continuousAt).measurable
  refine measurable_of_tendsto_metrizable (f := fun n : ℕ => fun x => (n : ℝ) * (h (x + ((n : ℝ))⁻¹) - h x))
    (fun n => ((hm_h.comp (measurable_id.add_const _)).sub hm_h).const_mul _) ?_
  rw [tendsto_pi_nhds]; intro x; have hseq : Tendsto (fun n : ℕ => x + ((n : ℝ))⁻¹) atTop (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := x)).add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    · exact (eventually_ge_atTop (1 : ℕ)).mono fun n hn => by simp [(Nat.cast_ne_zero (R := ℝ)).2 (Nat.ne_of_gt hn)]
  refine ((hasDerivAt_iff_tendsto_slope.1 (hd x)).comp hseq).congr' ((eventually_ge_atTop 1).mono fun n hn => ?_)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [Function.comp_def, slope_def_field, add_sub_cancel_left, div_eq_mul_inv, inv_inv]; ring
/-- **1D Gaussian Stein Identity:** `∫ x, x * h x * φ(x) = ∫ x, h'(x) * φ(x)` for polynomially bounded `h, h'`. -/
theorem stdGaussian_stein_identity {h h' : ℝ → ℝ} (hd : ∀ x : ℝ, HasDerivAt h (h' x) x) (C : ℝ) (k : ℕ)
    (hbd : ∀ x : ℝ, |h x| ≤ C * (1 + |x| ^ k) ∧ |h' x| ≤ C * (1 + |x| ^ k)) :
    ∫ x, x * h x * stdGaussianPDF x = ∫ x, h' x * stdGaussianPDF x := by
  have hm_h : Measurable h := (continuous_iff_continuousAt.2 fun x => (hd x).continuousAt).measurable
  let ϕ := stdGaussianPDF; have huv' : Integrable (fun x : ℝ => h x * (-x * ϕ x)) := by
    rw [show (fun x : ℝ => h x * (-x * ϕ x)) = fun x => (-x * h x) * ϕ x by ext x; ring]
    refine integrable_mul_stdGaussianPDF_of_poly_bound (measurable_id.neg.mul hm_h) (2 * |C|) (k + 1) fun x => ?_
    have hle := mul_le_mul_of_nonneg_left ((hbd x).1.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (by positivity))) (abs_nonneg x)
    rw [abs_mul, abs_neg]; exact hle.trans (by nlinarith [abs_nonneg C, abs_mul_1add k x])
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hd x) (fun x _ => hasDerivAt_stdGaussianPDF x)
    huv' (integrable_mul_stdGaussianPDF_of_poly_bound (meas_deriv hd) C k fun x => (hbd x).2)
    (integrable_mul_stdGaussianPDF_of_poly_bound hm_h C k fun x => (hbd x).1)
  have hlhs : ∫ x, x * h x * ϕ x = -∫ x, h x * (-x * ϕ x) := (by rw [← integral_neg]; congr 1; ext x; ring)
  rw [hlhs, hibp, neg_neg]
/-- Zero-th moment `∫ x, 1 ∂stdGaussian = 1`. -/
lemma integral_stdGaussian_one : ∫ _ : ℝ, (1 : ℝ) ∂stdGaussian = 1 := by simp
/-- First moment `∫ x, x ∂stdGaussian = 0`. -/
lemma integral_stdGaussian_id : ∫ x : ℝ, x ∂stdGaussian = 0 := by
  rw [integral_stdGaussian_eq]; simpa using stdGaussian_stein_identity
    (h := fun _ => (1 : ℝ)) (h' := fun _ => 0) (fun x => hasDerivAt_const x 1) 1 0 (fun _ => by norm_num)
/-- Second moment `∫ x, x^2 ∂stdGaussian = 1`. -/
lemma integral_stdGaussian_sq : ∫ x : ℝ, x ^ 2 ∂stdGaussian = 1 := by
  rw [integral_stdGaussian_eq]
  have hst := stdGaussian_stein_identity (h := fun x : ℝ => x) (h' := fun _ => 1) hasDerivAt_id 1 1
    (fun x => ⟨by linarith, by norm_num⟩)
  rw [show (fun x : ℝ => x ^ 2 * stdGaussianPDF x) = fun x => x * x * stdGaussianPDF x by ext x; ring, hst,
    show (fun x : ℝ => (1 : ℝ) * stdGaussianPDF x) = stdGaussianPDF by ext x; ring, integral_stdGaussianPDF_eq_one]
/-- Third moment `∫ x, x^3 ∂stdGaussian = 0`. -/
lemma integral_stdGaussian_cube : ∫ x : ℝ, x ^ 3 ∂stdGaussian = 0 := by
  rw [integral_stdGaussian_eq]; have hst := stdGaussian_stein_identity (h := fun x : ℝ => x ^ 2) (h' := fun x => 2 * x)
    (fun x => by simpa using hasDerivAt_pow 2 x) 2 2 fun x => ⟨by rw [abs_pow]; nlinarith [abs_nonneg x],
      by rcases le_total |x| 1 with hx | hx <;> rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] <;>
        nlinarith [abs_nonneg x]⟩
  rw [show (fun x : ℝ => x ^ 3 * stdGaussianPDF x) = fun x => x * x ^ 2 * stdGaussianPDF x from
      funext fun x => by ring, hst, show ∫ x, 2 * x * stdGaussianPDF x = 2 * ∫ x, x ∂stdGaussian from by
      rw [integral_stdGaussian_eq, ← integral_const_mul]; congr 1; ext x; ring, integral_stdGaussian_id, mul_zero]
/-- Fourth moment `∫ x, x^4 ∂stdGaussian = 3`. -/
lemma integral_stdGaussian_pow4 : ∫ x : ℝ, x ^ 4 ∂stdGaussian = 3 := by
  rw [integral_stdGaussian_eq]
  have hst := stdGaussian_stein_identity (h := fun x : ℝ => x ^ 3) (h' := fun x => 3 * x ^ 2)
    (fun x => by simpa using hasDerivAt_pow 3 x) 3 3 fun x => ⟨by rw [abs_pow]; nlinarith [pow_nonneg (abs_nonneg x) 3],
      by rcases le_total |x| 1 with hx | hx <;> rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_pow] <;>
        nlinarith [abs_nonneg x]⟩
  rw [show (fun x : ℝ => x ^ 4 * stdGaussianPDF x) = fun x => x * x ^ 3 * stdGaussianPDF x from
      funext fun x => by ring, hst, show ∫ x, 3 * x ^ 2 * stdGaussianPDF x = 3 * ∫ x, x ^ 2 ∂stdGaussian from by
      rw [integral_stdGaussian_eq, ← integral_const_mul]; congr 1; ext x; ring, integral_stdGaussian_sq, mul_one]
/-- `ρ`-correlated bivariate standard Gaussian `(X, ρ X + √(1 - ρ²) Z)` on `ℝ × ℝ`. -/
noncomputable def correlatedGaussian (ρ : ℝ) : Measure (ℝ × ℝ) :=
  (stdGaussian.prod stdGaussian).map fun p => (p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2)
/-- `correlatedGaussian ρ` is a probability measure. -/
instance instIsProbabilityMeasureCorrelatedGaussian (ρ : ℝ) : IsProbabilityMeasure (correlatedGaussian ρ) := by
  unfold correlatedGaussian; exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
/-- Explicit `2D` Gaussian density `(2π √(1-ρ²))⁻¹ exp(-(u² - 2 ρ u v + v²) / (2(1-ρ²)))`. -/
noncomputable def bivariateGaussianPDF (ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (2 * Real.pi * √(1 - ρ ^ 2))⁻¹ * Real.exp (-(p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2) / (2 * (1 - ρ ^ 2)))
/-- Symmetry of `bivariateGaussianPDF ρ` in its two arguments. -/
lemma bivariateGaussianPDF_swap (ρ u v : ℝ) : bivariateGaussianPDF ρ (v, u) = bivariateGaussianPDF ρ (u, v) := by
  simp only [bivariateGaussianPDF]; congr 3; ring
/-- Nonnegativity of `bivariateGaussianPDF ρ`. -/
lemma bivariateGaussianPDF_nonneg (ρ : ℝ) (p : ℝ × ℝ) : 0 ≤ bivariateGaussianPDF ρ p := by
  unfold bivariateGaussianPDF; positivity
/-- Positivity of `1 - ρ²` when `|ρ| < 1`. -/
lemma one_sub_sq_pos_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by have := abs_lt.1 hρ; nlinarith
/-- Factorization `φ(x) * N(ρ x, 1 - ρ²)(v) = bivariateGaussianPDF ρ (x, v)` for `|ρ| < 1`. -/
lemma stdGaussianPDF_mul_condPDF_eq {ρ : ℝ} (hρ : |ρ| < 1) (x v : ℝ) :
    stdGaussianPDF x * gaussianPDFReal (ρ * x) ⟨1 - ρ ^ 2, (one_sub_sq_pos_of_abs_lt_one hρ).le⟩ v =
      bivariateGaussianPDF ρ (x, v) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  rw [stdGaussianPDF_eq, bivariateGaussianPDF]; unfold gaussianPDFReal
  have hsqrt : √(2 * Real.pi) * √(2 * Real.pi * (1 - ρ ^ 2)) = 2 * Real.pi * √(1 - ρ ^ 2) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), ← mul_assoc,
      Real.mul_self_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
  have hexp : Real.exp (-x ^ 2 / 2) * Real.exp (-(v - ρ * x) ^ 2 / (2 * (1 - ρ ^ 2))) =
      Real.exp (-(x ^ 2 - 2 * ρ * x * v + v ^ 2) / (2 * (1 - ρ ^ 2))) := by
    rw [← Real.exp_add]; congr 1; field_simp [h1ρ.ne']; ring
  calc
    (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
        ((√(2 * Real.pi * (1 - ρ ^ 2)))⁻¹ * Real.exp (-(v - ρ * x) ^ 2 / (2 * (1 - ρ ^ 2))))
        = (√(2 * Real.pi) * √(2 * Real.pi * (1 - ρ ^ 2)))⁻¹ *
            (Real.exp (-x ^ 2 / 2) * Real.exp (-(v - ρ * x) ^ 2 / (2 * (1 - ρ ^ 2)))) := by rw [mul_inv]; ring
    _ = _ := by rw [hsqrt, hexp]
/-- Express integral under `correlatedGaussian ρ` as iterated integral against `stdGaussian`. -/
lemma integral_correlatedGaussian_eq {ρ : ℝ} {h : ℝ × ℝ → ℝ} (hm : AEStronglyMeasurable h (correlatedGaussian ρ))
    (hint : Integrable h (correlatedGaussian ρ)) : ∫ p, h p ∂(correlatedGaussian ρ) =
      ∫ x, ∫ z, h (x, ρ * x + √(1 - ρ ^ 2) * z) ∂stdGaussian ∂stdGaussian := by
  let T : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2); have hTm : Measurable T := (by fun_prop)
  rw [correlatedGaussian, integral_map hTm.aemeasurable hm]
  have hint_prod : Integrable (fun p : ℝ × ℝ => h (T p)) (stdGaussian.prod stdGaussian) :=
    (integrable_map_measure hm hTm.aemeasurable).1 hint
  exact integral_prod _ hint_prod
/-- Explicit `bivariateGaussianPDF` integral representation for bounded measurable functions. -/
lemma integral_correlatedGaussian_bivariatePDF {ρ : ℝ} (hρ : |ρ| < 1)
    {h : ℝ × ℝ → ℝ} (hm : Measurable h) (M : ℝ) (hbd : ∀ p, |h p| ≤ M) :
    ∫ p, h p ∂(correlatedGaussian ρ) = ∫ u, ∫ v, bivariateGaussianPDF ρ (u, v) * h (u, v) := by
  have hint : Integrable h (correlatedGaussian ρ) :=
    Integrable.of_mem_Icc (-M) M hm.aemeasurable (ae_of_all _ fun p => abs_le.1 (hbd p))
  rw [integral_correlatedGaussian_eq hm.aestronglyMeasurable hint]; have h1ρ := one_sub_sq_pos_of_abs_lt_one hρ
  have hvar_ne : (⟨1 - ρ ^ 2, h1ρ.le⟩ : ℝ≥0) ≠ 0 := (by simp [Subtype.ext_iff, h1ρ.ne']); have hinner : ∀ x : ℝ,
      (∫ z, h (x, ρ * x + √(1 - ρ ^ 2) * z) ∂stdGaussian) * stdGaussianPDF x =
        ∫ v, bivariateGaussianPDF ρ (x, v) * h (x, v) := fun x => by
    let aff : ℝ → ℝ := fun z => ρ * x + √(1 - ρ ^ 2) * z
    rw [show (∫ z, h (x, aff z) ∂stdGaussian) = ∫ v, h (x, v) ∂(stdGaussian.map aff) from
        (integral_map (by fun_prop) (hm.comp measurable_prodMk_left).aestronglyMeasurable).symm,
      gauAff_map (ρ * x) h1ρ, integral_gaussianReal_eq_integral_smul hvar_ne, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only; rw [smul_eq_mul, mul_comm _ (stdGaussianPDF x), ← mul_assoc, stdGaussianPDF_mul_condPDF_eq hρ]
  rw [integral_stdGaussian_eq]; exact congrArg _ (funext hinner)
/-- Integrability of `(u, v) ↦ bivariateGaussianPDF ρ (u, v) * h (u, v)` on `ℝ × ℝ` for bounded measurable `h`. -/
lemma integrable_bivariateGaussianPDF_mul {ρ : ℝ} (hρ : |ρ| < 1)
    {h : ℝ × ℝ → ℝ} (hm : Measurable h) (M : ℝ) (hbd : ∀ p, |h p| ≤ M) :
    Integrable (fun p : ℝ × ℝ => bivariateGaussianPDF ρ p * h p) (volume.prod volume) := by
  have h1ρ := one_sub_sq_pos_of_abs_lt_one hρ; let vvar : ℝ≥0 := ⟨1 - ρ ^ 2, h1ρ.le⟩
  have hm_cond : AEStronglyMeasurable (fun p : ℝ × ℝ =>
      stdGaussianPDF p.1 * gaussianPDFReal (ρ * p.1) vvar p.2) (volume.prod volume) :=
    ((continuous_stdGaussianPDF.measurable.comp measurable_fst).mul (measurable_uncurry_gaussianPDFReal.comp
        ((measurable_fst.const_mul ρ).prodMk (measurable_const.prodMk measurable_snd)))).aestronglyMeasurable
  have hprod : Integrable (fun p : ℝ × ℝ =>
      stdGaussianPDF p.1 * gaussianPDFReal (ρ * p.1) vvar p.2) (volume.prod volume) := by
    refine (integrable_prod_iff hm_cond).2 ⟨ae_of_all _ fun x =>
        (integrable_gaussianPDFReal (ρ * x) vvar).const_mul (stdGaussianPDF x), ?_⟩
    have hvar_ne : vvar ≠ 0 := ne_of_apply_ne (fun v : ℝ≥0 => (v : ℝ)) h1ρ.ne'
    have heq : (fun x : ℝ => ∫ y, ‖stdGaussianPDF x * gaussianPDFReal (ρ * x) vvar y‖) = stdGaussianPDF :=
      funext fun x => by
      simp_rw [Real.norm_of_nonneg (mul_nonneg (stdGaussianPDF_nonneg x) (gaussianPDFReal_nonneg _ _ _)),
        integral_const_mul, integral_gaussianPDFReal_eq_one (ρ * x) hvar_ne, mul_one]
    dsimp only; rw [heq]; exact integrable_stdGaussianPDF
  have heq_biv : (fun p : ℝ × ℝ => bivariateGaussianPDF ρ p) =
      fun p => stdGaussianPDF p.1 * gaussianPDFReal (ρ * p.1) vvar p.2 :=
    funext fun p => (stdGaussianPDF_mul_condPDF_eq hρ p.1 p.2).symm
  have hdom : Integrable (fun p : ℝ × ℝ => |M| * bivariateGaussianPDF ρ p) (volume.prod volume) := by
    simp_rw [heq_biv]; exact hprod.const_mul |M|
  refine hdom.mono' (((by unfold bivariateGaussianPDF; fun_prop : Measurable (bivariateGaussianPDF ρ)).mul
    hm).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bivariateGaussianPDF_nonneg ρ p)]
  exact mul_le_mul_of_nonneg_left ((hbd p).trans (le_abs_self M)) (bivariateGaussianPDF_nonneg ρ p)
    |>.trans_eq (mul_comm _ _)
/-- Symmetry `(correlatedGaussian ρ).map Prod.swap = correlatedGaussian ρ` for `|ρ| < 1`. -/
lemma correlatedGaussian_map_swap {ρ : ℝ} (hρ : |ρ| < 1) :
    (correlatedGaussian ρ).map Prod.swap = correlatedGaussian ρ := by
  ext s hs; rw [Measure.map_apply measurable_swap hs]
  have hm1 : Measurable (s.indicator fun _ : ℝ × ℝ => (1 : ℝ)) := measurable_one.indicator hs
  have hm2 : Measurable ((Prod.swap ⁻¹' s).indicator fun _ : ℝ × ℝ => (1 : ℝ)) :=
    measurable_one.indicator (measurable_swap hs)
  have h1 := integral_correlatedGaussian_bivariatePDF hρ hm1 1 fun p => by by_cases hp : p ∈ s <;> simp [hp]
  have h2 := integral_correlatedGaussian_bivariatePDF hρ hm2 1 fun p => by
    by_cases hp : p ∈ Prod.swap ⁻¹' s <;> simp [hp]
  rw [show ∫ p, s.indicator (fun _ => (1 : ℝ)) p ∂(correlatedGaussian ρ) = (correlatedGaussian ρ).real s by
    simp [integral_indicator hs]] at h1
  rw [show ∫ p, (Prod.swap ⁻¹' s).indicator (fun _ => (1 : ℝ)) p ∂(correlatedGaussian ρ) =
    (correlatedGaussian ρ).real (Prod.swap ⁻¹' s) by simp [integral_indicator (measurable_swap hs)]] at h2
  have hswap_int : (∫ u, ∫ v, bivariateGaussianPDF ρ (u, v) * (Prod.swap ⁻¹' s).indicator (fun _ => (1 : ℝ)) (u, v)) =
      ∫ u, ∫ v, bivariateGaussianPDF ρ (u, v) * s.indicator (fun _ => (1 : ℝ)) (u, v) := by
    rw [integral_integral_swap (integrable_bivariateGaussianPDF_mul hρ hm2 1 fun p => by
      by_cases hp : p ∈ Prod.swap ⁻¹' s <;> simp [hp])]
    exact integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun u => by
      dsimp only; rw [bivariateGaussianPDF_swap ρ u v]; rfl))
  rw [Measure.real_def] at h1 h2
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 (by linarith)
/-- Left marginal of `correlatedGaussian ρ` is `stdGaussian`. -/
lemma correlatedGaussian_fst (ρ : ℝ) : (correlatedGaussian ρ).fst = stdGaussian := by
  rw [Measure.fst, correlatedGaussian, Measure.map_map measurable_fst (by fun_prop)]; exact Measure.fst_prod
/-- Right marginal of `correlatedGaussian ρ` is `stdGaussian` for `|ρ| < 1`. -/
lemma correlatedGaussian_snd {ρ : ℝ} (hρ : |ρ| < 1) : (correlatedGaussian ρ).snd = stdGaussian := by
  have hswap : (correlatedGaussian ρ).snd = ((correlatedGaussian ρ).map Prod.swap).fst := by
    rw [Measure.snd, Measure.fst, Measure.map_map measurable_fst measurable_swap]; rfl
  rw [hswap, correlatedGaussian_map_swap hρ, correlatedGaussian_fst]
/-- Right marginal of `correlatedGaussian ρ` is `stdGaussian` for `ρ = 0` or `ρ = 1`. -/
lemma correlatedGaussian_snd_of_nonneg_le_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (correlatedGaussian ρ).snd = stdGaussian := by
  rcases eq_or_lt_of_le hρ1 with rfl | hlt
  · rw [Measure.snd, correlatedGaussian, Measure.map_map measurable_snd (by fun_prop)]
    rw [show Prod.snd ∘ (fun p : ℝ × ℝ => (p.1, 1 * p.1 + √(1 - 1 ^ 2) * p.2)) = Prod.fst by ext p; simp]
    exact Measure.fst_prod
  · exact correlatedGaussian_snd (abs_lt.2 ⟨by linarith, hlt⟩)
/-- `n`-dimensional `ρ`-correlated Gaussian pair measure on `(Fin n → ℝ) × (Fin n → ℝ)`. -/
noncomputable def correlatedGaussianPi (n : ℕ) (ρ : ℝ) : Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (Measure.pi fun _ : Fin n => correlatedGaussian ρ).map fun f => (fun i => (f i).1, fun i => (f i).2)
/-- `correlatedGaussianPi n ρ` is a probability measure. -/
instance instIsProbabilityMeasureCorrelatedGaussianPi (n : ℕ) (ρ : ℝ) :
    IsProbabilityMeasure (correlatedGaussianPi n ρ) := by
  unfold correlatedGaussianPi; exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
/-- Left marginal of `correlatedGaussianPi n ρ` equals `stdGaussianPi n`. -/
lemma correlatedGaussianPi_fst (n : ℕ) (ρ : ℝ) : (correlatedGaussianPi n ρ).fst = stdGaussianPi n := by
  rw [Measure.fst, correlatedGaussianPi, Measure.map_map measurable_fst (by fun_prop),
    show (Prod.fst ∘ fun f : Fin n → ℝ × ℝ => (fun i => (f i).1, fun i => (f i).2)) = fun f i => (f i).1 from rfl,
    Measure.pi_map_pi fun _ => measurable_fst.aemeasurable,
    show (fun _ : Fin n => (correlatedGaussian ρ).map Prod.fst) = fun _ => stdGaussian from
      funext fun _ => correlatedGaussian_fst ρ]; rfl
/-- Right marginal of `correlatedGaussianPi n ρ` equals `stdGaussianPi n` for `0 ≤ ρ ≤ 1`. -/
lemma correlatedGaussianPi_snd (n : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (correlatedGaussianPi n ρ).snd = stdGaussianPi n := by
  rw [Measure.snd, correlatedGaussianPi, Measure.map_map measurable_snd (by fun_prop),
    show (Prod.snd ∘ fun f : Fin n → ℝ × ℝ => (fun i => (f i).1, fun i => (f i).2)) = fun f i => (f i).2 from rfl,
    Measure.pi_map_pi fun _ => measurable_snd.aemeasurable,
    show (fun _ : Fin n => (correlatedGaussian ρ).map Prod.snd) = fun _ => stdGaussian from
      funext fun _ => correlatedGaussian_snd_of_nonneg_le_one hρ0 hρ1]; rfl
/-- Splitting `correlatedGaussianPi (n + 1) ρ` into coordinate `0` and tail `Fin n`. -/
lemma correlatedGaussianPi_succ (n : ℕ) (ρ : ℝ) : correlatedGaussianPi (n + 1) ρ =
      ((correlatedGaussian ρ).prod (correlatedGaussianPi n ρ)).map
        fun q => (Fin.cons q.1.1 q.2.1, Fin.cons q.1.2 q.2.2) := by
  let μ0 : Fin (n + 1) → Measure (ℝ × ℝ) := fun _ => correlatedGaussian ρ
  let φ : (Fin n → ℝ × ℝ) → (Fin n → ℝ) × (Fin n → ℝ) := fun g => (fun i => (g i).1, fun i => (g i).2)
  let ψ : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
    fun q => (Fin.cons q.1.1 q.2.1, Fin.cons q.1.2 q.2.2)
  have hφm : Measurable φ := (by fun_prop); have hψm : Measurable ψ := Measurable.prodMk
    (measurable_pi_iff.2 fun i => Fin.cases (measurable_fst.comp measurable_fst)
      (fun j => (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)) i)
    (measurable_pi_iff.2 fun i => Fin.cases (measurable_snd.comp measurable_fst)
      (fun j => (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)) i)
  have hprod : (correlatedGaussian ρ).prod (correlatedGaussianPi n ρ) =
      ((correlatedGaussian ρ).prod (Measure.pi fun _ : Fin n => correlatedGaussian ρ)).map (Prod.map id φ) := by
    rw [correlatedGaussianPi, ← Measure.map_prod_map _ _ measurable_id hφm, Measure.map_id]
  change correlatedGaussianPi (n + 1) ρ = ((correlatedGaussian ρ).prod (correlatedGaussianPi n ρ)).map ψ
  rw [hprod, Measure.map_map hψm (measurable_id.prodMap hφm), (measurePreserving_piFinSuccAbove μ0 0).map_eq.symm,
    Measure.map_map (hψm.comp (measurable_id.prodMap hφm)) (MeasurableEquiv.piFinSuccAbove _ 0).measurable]
  unfold correlatedGaussianPi; rw [show (fun f : Fin (n + 1) → ℝ × ℝ => (fun i => (f i).1, fun i => (f i).2)) =
      (ψ ∘ Prod.map id φ) ∘ ⇑(MeasurableEquiv.piFinSuccAbove (fun _ => ℝ × ℝ) 0) from funext fun f =>
    Prod.ext (funext fun i => Fin.cases (by simp [ψ, φ]) (fun _ => rfl) i)
      (funext fun i => Fin.cases (by simp [ψ, φ]) (fun _ => rfl) i)]
private lemma int_mul_sq {α : Type*} [MeasurableSpace α] {ν : Measure α} {u v : α → ℝ}
    (hum : Measurable u) (hvm : Measurable v) (hu2 : Integrable (fun x => u x ^ 2) ν) (hv2 : Integrable (fun x =>
      v x ^ 2) ν) :
    Integrable (fun x => u x * v x) ν :=
  (hu2.add hv2).mono' (hum.mul hvm).aestronglyMeasurable (ae_of_all _ fun x => by
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul];
    nlinarith [sq_abs (u x), sq_abs (v x), sq_nonneg (|u x| - |v x|)])
private lemma int_ssq {α : Type*} [MeasurableSpace α] {ν : Measure α} {u v : α → ℝ}
    (hum : Measurable u) (hvm : Measurable v) (hu2 : Integrable (fun x => u x ^ 2) ν) (hv2 : Integrable (fun x =>
      v x ^ 2) ν) :
    Integrable (fun x => (u x - v x) ^ 2) ν :=
  ((hu2.const_mul 2).add (hv2.const_mul 2)).mono' ((hum.sub hvm).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => by
      dsimp only [Pi.add_apply]; change |(u x - v x) ^ 2| ≤ _; rw [abs_of_nonneg (sq_nonneg _)];
      nlinarith [sq_nonneg (u x + v x)])
private lemma im_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure α} {μ : Measure β}
    {φ : α → β} (hφ : Measurable φ) (hmap : ν.map φ = μ) {u : β → ℝ} (hum : Measurable u) (hui : Integrable u μ) :
    Integrable (fun x => u (φ x)) ν ∧ ∫ x, u (φ x) ∂ν = ∫ y, u y ∂μ :=
  ⟨(integrable_map_measure hum.aestronglyMeasurable hφ.aemeasurable).1 (by rwa [hmap]), by
    rw [← hmap]; exact (integral_map hφ.aemeasurable hum.aestronglyMeasurable).symm⟩
private lemma int_sq_sub {α : Type*} [MeasurableSpace α] {ν : Measure α} {u v : α → ℝ}
    (hu2 : Integrable (fun x => u x ^ 2) ν) (hv2 : Integrable (fun x => v x ^ 2) ν) (huv : Integrable (fun x => u x *
      v x) ν) :
    ∫ x, (u x - v x) ^ 2 ∂ν = (∫ x, u x ^ 2 ∂ν) - 2 * (∫ x, u x * v x ∂ν) + ∫ x, v x ^ 2 ∂ν := by
  have h2 : Integrable (fun x => (-2 : ℝ) * (u x * v x) + v x ^ 2) ν := (huv.const_mul (-2)).add hv2
  rw [show (fun x => (u x - v x) ^ 2) = fun x => u x ^ 2 + ((-2 : ℝ) * (u x * v x) + v x ^ 2) from funext fun x => by
    ring,
    integral_add (f := fun x => u x ^ 2) (g := fun x => (-2 : ℝ) * (u x * v x) + v x ^ 2) hu2 h2,
    integral_add (f := fun x => (-2 : ℝ) * (u x * v x)) (g := fun x => v x ^ 2) (huv.const_mul (-2)) hv2,
      integral_const_mul]; ring

end CorrelatedGaussian

section GaussianQuadrant
/-- Inner integrand `Φ((β - ρ x) / √(1 - ρ²)) * φ(x)` for the bivariate Gaussian quadrant. -/
noncomputable def qIntegrand (ρ β x : ℝ) : ℝ := stdGaussianCDF ((β - ρ * x) / √(1 - ρ ^ 2)) * stdGaussianPDF x
/-- `qIntegrand ρ β` is nonnegative everywhere. -/
lemma qIntegrand_nonneg (ρ β x : ℝ) : 0 ≤ qIntegrand ρ β x :=
  mul_nonneg (stdGaussianCDF_nonneg _) (stdGaussianPDF_nonneg _)
/-- `qIntegrand ρ β x` is bounded above by `stdGaussianPDF x`. -/
lemma qIntegrand_le_stdGaussianPDF (ρ β x : ℝ) : qIntegrand ρ β x ≤ stdGaussianPDF x :=
  (mul_le_mul_of_nonneg_right (stdGaussianCDF_le_one _) (stdGaussianPDF_nonneg x)).trans_eq (one_mul _)
/-- `qIntegrand ρ β` is continuous on `ℝ`. -/
lemma continuous_qIntegrand (ρ β : ℝ) : Continuous (qIntegrand ρ β) := by
  unfold qIntegrand; exact (continuous_stdGaussianCDF.comp (by fun_prop)).mul continuous_stdGaussianPDF
/-- `qIntegrand ρ β` is Lebesgue-integrable on `ℝ`. -/
lemma integrable_qIntegrand (ρ β : ℝ) : Integrable (qIntegrand ρ β) := integrable_stdGaussianPDF.mono'
  (continuous_qIntegrand ρ β).aestronglyMeasurable
  (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (qIntegrand_nonneg ρ β x)]; exact qIntegrand_le_stdGaussianPDF ρ β x)
/-- Correlated Gaussian lower-orthant probability `ℙ_{(X,Y) ∼ G_ρ}[X ≤ α, Y ≤ β]`. -/
noncomputable def corrOrthant (ρ α β : ℝ) : ℝ := ∫ x in Set.Iic α, qIntegrand ρ β x
/-- `corrOrthant ρ α β` equals `(correlatedGaussian ρ).real (Iic α ×ˢ Iic β)` for `|ρ| < 1`. -/
lemma corrOrthant_eq_correlatedGaussian {ρ : ℝ} (hρ : |ρ| < 1) (α β : ℝ) :
    corrOrthant ρ α β = (correlatedGaussian ρ).real (Set.Iic α ×ˢ Set.Iic β) := by
  have hspos : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (one_sub_sq_pos_of_abs_lt_one hρ)
  let S : Set (ℝ × ℝ) := Set.Iic α ×ˢ Set.Iic β; have hSm : MeasurableSet S := measurableSet_Iic.prod measurableSet_Iic
  let h : ℝ × ℝ → ℝ := S.indicator fun _ => (1 : ℝ); have hm : Measurable h := measurable_one.indicator hSm
  have hint : Integrable h (correlatedGaussian ρ) := Integrable.of_mem_Icc (-1) 1 hm.aemeasurable
    (ae_of_all _ fun p => by by_cases hp : p ∈ S <;> simp [h, hp])
  rw [show (correlatedGaussian ρ).real S = ∫ p, h p ∂(correlatedGaussian ρ) by simp [h, integral_indicator hSm],
    integral_correlatedGaussian_eq hm.aestronglyMeasurable hint]
  have hinner : ∀ x : ℝ, (∫ z, h (x, ρ * x + √(1 - ρ ^ 2) * z) ∂stdGaussian) =
      if x ≤ α then stdGaussianCDF ((β - ρ * x) / √(1 - ρ ^ 2)) else 0 := fun x => by
    by_cases hx : x ≤ α
    · rw [show (fun z => h (x, ρ * x + √(1 - ρ ^ 2) * z)) = (Set.Iic ((β - ρ * x) / √(1 - ρ ^ 2))).indicator fun _
      => (1 : ℝ) by
          ext z; simp only [h, Set.indicator_apply, Set.mem_prod, Set.mem_Iic, S, hx, true_and,
            show ρ * x + √(1 - ρ ^ 2) * z ≤ β ↔ z ≤ (β - ρ * x) / √(1 - ρ ^ 2) by
              rw [le_div_iff₀ hspos]; constructor <;> intro hz <;> linarith],
        integral_indicator measurableSet_Iic]
      simp only [integral_const, smul_eq_mul, mul_one, hx, ↓reduceIte, Measure.real_def, Measure.restrict_apply_univ]
      exact (cdf_eq_real (gaussianReal 0 1) _).symm
    · simp [show (fun z => h (x, ρ * x + √(1 - ρ ^ 2) * z)) = fun _ => 0 from funext fun z => by simp [h, S, hx], hx]
  simp_rw [hinner, integral_stdGaussian_eq]
  rw [show (fun x : ℝ => (if x ≤ α then stdGaussianCDF ((β - ρ * x) / √(1 - ρ ^ 2)) else 0) * stdGaussianPDF x) =
      (Set.Iic α).indicator (qIntegrand ρ β) from funext fun x => by by_cases hx : x ≤ α <;> simp [hx, qIntegrand],
    integral_indicator measurableSet_Iic]; rfl
/-- Symmetry `corrOrthant ρ α β = corrOrthant ρ β α` for `|ρ| < 1`. -/
lemma corrOrthant_swap {ρ : ℝ} (hρ : |ρ| < 1) (α β : ℝ) : corrOrthant ρ α β = corrOrthant ρ β α := by
  rw [corrOrthant_eq_correlatedGaussian hρ, corrOrthant_eq_correlatedGaussian hρ]
  have hs : MeasurableSet (Set.Iic β ×ˢ Set.Iic α) := measurableSet_Iic.prod measurableSet_Iic
  have hpre : Prod.swap ⁻¹' (Set.Iic β ×ˢ Set.Iic α) = Set.Iic α ×ˢ Set.Iic β := by
    ext p; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iic, Prod.fst_swap, Prod.snd_swap]; exact and_comm
  rw [← hpre]; simpa only [Measure.real_def, Measure.map_apply measurable_swap hs] using
    congrArg (·.real (Set.Iic β ×ˢ Set.Iic α)) (correlatedGaussian_map_swap hρ)
/-- Nonnegativity of `corrOrthant`. -/
lemma corrOrthant_nonneg (ρ α β : ℝ) : 0 ≤ corrOrthant ρ α β :=
  setIntegral_nonneg measurableSet_Iic fun x _ => qIntegrand_nonneg ρ β x
/-- Upper bound `corrOrthant ρ α β ≤ Φ(α)`. -/
lemma corrOrthant_le_left (ρ α β : ℝ) : corrOrthant ρ α β ≤ stdGaussianCDF α := by
  rw [corrOrthant, stdGaussianCDF_eq_integral_Iic]
  exact setIntegral_mono_on (integrable_qIntegrand ρ β).integrableOn integrable_stdGaussianPDF.integrableOn
    measurableSet_Iic fun x _ => qIntegrand_le_stdGaussianPDF ρ β x
/-- Upper bound `corrOrthant ρ α β ≤ Φ(β)` for `|ρ| < 1`. -/
lemma corrOrthant_le_right {ρ : ℝ} (hρ : |ρ| < 1) (α β : ℝ) : corrOrthant ρ α β ≤ stdGaussianCDF β :=
  (corrOrthant_swap hρ α β).trans_le (corrOrthant_le_left ρ β α)
/-- At `ρ = 0`, `corrOrthant 0 α β = Φ(α) * Φ(β)`. -/
lemma corrOrthant_zero_corr (α β : ℝ) : corrOrthant 0 α β = stdGaussianCDF α * stdGaussianCDF β := by
  unfold corrOrthant qIntegrand
  rw [show (fun x : ℝ => stdGaussianCDF ((β - 0 * x) / √(1 - 0 ^ 2)) * stdGaussianPDF x) =
      fun x => stdGaussianCDF β * stdGaussianPDF x by ext x; simp,
    integral_const_mul, ← stdGaussianCDF_eq_integral_Iic, mul_comm]
/-- First partial derivative of `α ↦ corrOrthant ρ α β` equals `qIntegrand ρ β α`. -/
lemma hasDerivAt_corrOrthant_fst (ρ α β : ℝ) : HasDerivAt (fun u => corrOrthant ρ u β) (qIntegrand ρ β α) α := by
  have hint := integrable_qIntegrand ρ β; have hcont := continuous_qIntegrand ρ β
  refine ((intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable (α - 1) α)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_add (corrOrthant ρ (α -
      1) β) |>.congr_of_eventuallyEq
    (by filter_upwards [Ioo_mem_nhds (sub_one_lt α) (lt_add_one α)] with u _
        have hsub := intervalIntegral.integral_Iic_sub_Iic (a := α - 1) (b := u) hint.integrableOn hint.integrableOn
        change corrOrthant ρ u β - corrOrthant ρ (α - 1) β = ∫ x in (α - 1)..u, qIntegrand ρ β x at hsub;
        linarith)).congr_deriv (by simp)
/-- Second partial derivative of `β ↦ corrOrthant ρ α β` equals `qIntegrand ρ α β` for `|ρ| < 1`. -/
lemma hasDerivAt_corrOrthant_snd {ρ : ℝ} (hρ : |ρ| < 1) (α β : ℝ) :
    HasDerivAt (fun v => corrOrthant ρ α v) (qIntegrand ρ α β) β := by
  rw [show (fun v => corrOrthant ρ α v) = fun v => corrOrthant ρ v α from funext fun v => corrOrthant_swap hρ α v]
  exact hasDerivAt_corrOrthant_fst ρ β α
/-- Gaussian quadrant stability functional `Λ_ρ(a, b) = ℙ[X ≤ Φ⁻¹(a), Y ≤ Φ⁻¹(b)]` on `[0, 1]^2`. -/
noncomputable def gaussianQuadrant (ρ a b : ℝ) : ℝ :=
  if a ≤ 0 ∨ b ≤ 0 then 0 else if 1 ≤ a then min 1 b else if 1 ≤ b then min 1 a
  else corrOrthant ρ (stdGaussianQuantile a) (stdGaussianQuantile b)
/-- Interior evaluation `gaussianQuadrant ρ a b = corrOrthant ρ (Φ⁻¹(a)) (Φ⁻¹(b))` for `a, b ∈ (0, 1)`. -/
lemma gaussianQuadrant_eq_corrOrthant {ρ a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    gaussianQuadrant ρ a b = corrOrthant ρ (stdGaussianQuantile a) (stdGaussianQuantile b) := by
  simp [gaussianQuadrant, not_le_of_gt ha0, not_le_of_gt hb0, not_le_of_gt ha1, not_le_of_gt hb1]
/-- Symmetry `gaussianQuadrant ρ a b = gaussianQuadrant ρ b a` for `|ρ| < 1`. -/
lemma gaussianQuadrant_symm {ρ : ℝ} (hρ : |ρ| < 1) (a b : ℝ) : gaussianQuadrant ρ a b = gaussianQuadrant ρ b a := by
  by_cases h0 : a ≤ 0 ∨ b ≤ 0; { have h0' : b ≤ 0 ∨ a ≤ 0 := h0.symm; simp [gaussianQuadrant, h0, h0'] }
  push Not at h0; by_cases ha1 : 1 ≤ a <;> by_cases hb1 : 1 ≤ b
  · simp only [gaussianQuadrant, not_le.mpr h0.1, not_le.mpr h0.2, or_self, ↓reduceIte, ha1, hb1, min_eq_left hb1,
    min_eq_left ha1]
  { simp [gaussianQuadrant, not_le.mpr h0.1, not_le.mpr h0.2, ha1, hb1] }
  { simp [gaussianQuadrant, not_le.mpr h0.1, not_le.mpr h0.2, ha1, hb1] }
  rw [gaussianQuadrant_eq_corrOrthant h0.1 (not_le.mp ha1) h0.2 (not_le.mp hb1),
    gaussianQuadrant_eq_corrOrthant h0.2 (not_le.mp hb1) h0.1 (not_le.mp ha1), corrOrthant_swap hρ]
/-- Nonnegativity of `gaussianQuadrant ρ a b` for `0 ≤ a, b`. -/
lemma gaussianQuadrant_nonneg (ρ : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ gaussianQuadrant ρ a b := by
  by_cases h0 : a ≤ 0 ∨ b ≤ 0; { simp [gaussianQuadrant, h0] }
  push Not at h0; by_cases ha1 : 1 ≤ a; { simp [gaussianQuadrant, not_le.mpr h0.1, not_le.mpr h0.2, ha1, hb] }
  by_cases hb1 : 1 ≤ b; { simp [gaussianQuadrant, not_le.mpr h0.1, not_le.mpr h0.2, ha1, hb1, ha] }
  rw [gaussianQuadrant_eq_corrOrthant h0.1 (not_le.mp ha1) h0.2 (not_le.mp hb1)]; exact corrOrthant_nonneg _ _ _
/-- Upper bound `gaussianQuadrant ρ a b ≤ a` for `0 ≤ a, b ≤ 1`. -/
lemma gaussianQuadrant_le_left {ρ : ℝ} {a b : ℝ} (ha0 : 0 ≤ a) (_ha1 : a ≤ 1) (_hb0 : 0 ≤
  b) : gaussianQuadrant ρ a b ≤ a := by
  by_cases h0 : a ≤ 0 ∨ b ≤ 0; { simp [gaussianQuadrant, h0, ha0] }; push Not at h0; by_cases ha : 1 ≤ a
  · simp only [gaussianQuadrant, not_le.mpr h0.1, not_le.mpr h0.2, or_self, ↓reduceIte, ha]; exact (min_le_left _
    _).trans ha
  by_cases hb : 1 ≤ b
  · simp only [gaussianQuadrant, not_le.mpr h0.1, not_le.mpr h0.2, or_self, ↓reduceIte, ha, hb]; exact min_le_right _ _
  rw [gaussianQuadrant_eq_corrOrthant h0.1 (not_le.mp ha) h0.2 (not_le.mp hb)]
  exact (corrOrthant_le_left _ _ _).trans_eq (stdGaussianCDF_stdGaussianQuantile h0.1 (not_le.mp ha))
/-- Upper bound `gaussianQuadrant ρ a b ≤ b` for `|ρ| < 1` and `0 ≤ a ≤ 1`, `0 ≤ b ≤ 1`. -/
lemma gaussianQuadrant_le_right {ρ : ℝ} (hρ : |ρ| < 1) {a b : ℝ} (ha0 : 0 ≤ a) (_hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    gaussianQuadrant ρ a b ≤ b := by rw [gaussianQuadrant_symm hρ]; exact gaussianQuadrant_le_left _hb0 hb1 ha0
/-- Boundary values of `gaussianQuadrant`. -/
lemma gaussianQuadrant_zero_left (ρ b : ℝ) : gaussianQuadrant ρ 0 b = 0 := by simp [gaussianQuadrant]
/-- Boundary value at right endpoint `0`. -/
lemma gaussianQuadrant_zero_right (ρ a : ℝ) : gaussianQuadrant ρ a 0 = 0 := by simp [gaussianQuadrant]
/-- Boundary value at left endpoint `1`. -/
lemma gaussianQuadrant_one_left (ρ : ℝ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : gaussianQuadrant ρ 1 b = b := by
  by_cases hb : b = 0; { subst hb; simp [gaussianQuadrant] }
  simp [gaussianQuadrant, not_le.mpr (lt_of_le_of_ne hb0 (Ne.symm hb)), hb1]
/-- Boundary value at right endpoint `1`. -/
lemma gaussianQuadrant_one_right (ρ : ℝ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : gaussianQuadrant ρ a 1 = a := by
  by_cases ha : a = 0; { subst ha; simp [gaussianQuadrant] }
  by_cases ha_eq : a = 1; { subst ha_eq; simp [gaussianQuadrant] }
  simp [gaussianQuadrant, not_le.mpr (lt_of_le_of_ne ha0 (Ne.symm ha)), not_le.mpr (lt_of_le_of_ne ha1 ha_eq), ha1]
/-- At `ρ = 0`, `gaussianQuadrant 0 a b = a * b` on `[0, 1]^2`. -/
lemma gaussianQuadrant_zero_corr {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    gaussianQuadrant 0 a b = a * b := by
  by_cases ha : a = 0; · subst ha; simp [gaussianQuadrant_zero_left]
  by_cases hb : b = 0; · subst hb; simp [gaussianQuadrant_zero_right]
  by_cases ha1' : a = 1; · subst ha1'; simp [gaussianQuadrant_one_left 0 hb0 hb1]
  by_cases hb1' : b = 1; · subst hb1'; simp [gaussianQuadrant_one_right 0 ha0 ha1]
  have hap := lt_of_le_of_ne ha0 (Ne.symm ha); have hbp := lt_of_le_of_ne hb0 (Ne.symm hb)
  have halt := lt_of_le_of_ne ha1 ha1'; have hblt := lt_of_le_of_ne hb1 hb1'
  rw [gaussianQuadrant_eq_corrOrthant hap halt hbp hblt, corrOrthant_zero_corr,
    stdGaussianCDF_stdGaussianQuantile hap halt, stdGaussianCDF_stdGaussianQuantile hbp hblt]
/-- First partial derivative kernel `∂_a Λ_ρ(a, b) = Φ((Φ⁻¹(b) - ρ Φ⁻¹(a)) / √(1 - ρ²))`. -/
noncomputable def qDeriv1 (ρ a b : ℝ) : ℝ :=
  stdGaussianCDF ((stdGaussianQuantile b - ρ * stdGaussianQuantile a) / √(1 - ρ ^ 2))
/-- Second partial derivative kernel `∂_b Λ_ρ(a, b) = qDeriv1 ρ b a`. -/
noncomputable def qDeriv2 (ρ a b : ℝ) : ℝ := qDeriv1 ρ b a
/-- `qDeriv1 ρ a b` lies strictly in `(0, 1)`. -/
lemma qDeriv1_mem_Ioo (ρ a b : ℝ) : 0 < qDeriv1 ρ a b ∧ qDeriv1 ρ a b < 1 :=
  ⟨stdGaussianCDF_pos _, stdGaussianCDF_lt_one _⟩
/-- `qDeriv2 ρ a b` lies strictly in `(0, 1)`. -/
lemma qDeriv2_mem_Ioo (ρ a b : ℝ) : 0 < qDeriv2 ρ a b ∧ qDeriv2 ρ a b < 1 := qDeriv1_mem_Ioo ρ b a
/-- Symmetry `qDeriv2 ρ a b = qDeriv1 ρ b a`. -/
lemma qDeriv2_eq_qDeriv1_swap (ρ a b : ℝ) : qDeriv2 ρ a b = qDeriv1 ρ b a := rfl
/-- First partial derivative `∂_a Λ_ρ(a, b) = qDeriv1 ρ a b` on `(0, 1) × (0, 1)`. -/
lemma hasDerivAt_gaussianQuadrant_fst {ρ a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    HasDerivAt (fun x => gaussianQuadrant ρ x b) (qDeriv1 ρ a b) a := by
  have hev : ∀ᶠ x in 𝓝 a, gaussianQuadrant ρ x b = corrOrthant ρ (stdGaussianQuantile x) (stdGaussianQuantile b) := by
    filter_upwards [Ioo_mem_nhds ha0 ha1] with x hx; exact gaussianQuadrant_eq_corrOrthant hx.1 hx.2 hb0 hb1
  have hc := (hasDerivAt_corrOrthant_fst ρ (stdGaussianQuantile a) (stdGaussianQuantile b)).comp a
    (hasDerivAt_stdGaussianQuantile ha0 ha1)
  have hval : qIntegrand ρ (stdGaussianQuantile b) (stdGaussianQuantile a) *
      (stdGaussianPDF (stdGaussianQuantile a))⁻¹ = qDeriv1 ρ a b := by
    unfold qIntegrand qDeriv1; exact mul_inv_cancel_right₀ (stdGaussianPDF_ne_zero _) _
  rw [hval] at hc; exact hc.congr_of_eventuallyEq hev
/-- Second partial derivative `∂_b Λ_ρ(a, b) = qDeriv2 ρ a b` on `(0, 1) × (0, 1)` for `|ρ| < 1`. -/
lemma hasDerivAt_gaussianQuadrant_snd {ρ a b : ℝ} (hρ : |ρ| < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) : HasDerivAt (fun y => gaussianQuadrant ρ a y) (qDeriv2 ρ a b) b := by
  rw [show (fun y => gaussianQuadrant ρ a y) = fun y => gaussianQuadrant ρ y a from
    funext fun y => gaussianQuadrant_symm hρ a y]
  exact hasDerivAt_gaussianQuadrant_fst hb0 hb1 ha0 ha1
/-- Endpoint tail bound `b - Λ_ρ(a, b) ≤ 1 - a` for `|ρ| < 1` and `a, b ∈ (0, 1)`. -/
lemma sub_gaussianQuadrant_le_one_sub {ρ a b : ℝ} (hρ : |ρ| < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) : b - gaussianQuadrant ρ a b ≤ 1 - a := by
  rw [gaussianQuadrant_eq_corrOrthant ha0 ha1 hb0 hb1, corrOrthant_eq_correlatedGaussian hρ]
  let α := stdGaussianQuantile a; let β := stdGaussianQuantile b; let ν := correlatedGaussian ρ
  have hb_eq : b = ν.real ((Set.univ : Set ℝ) ×ˢ Set.Iic β) := by
    have hpre : (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Set.Iic β = (Set.univ : Set ℝ) ×ˢ Set.Iic β := (by ext p; simp)
    rw [← stdGaussianCDF_stdGaussianQuantile hb0 hb1, stdGaussianCDF, cdf_eq_real]
    change (stdGaussian : Measure ℝ).real (Set.Iic β) = _; dsimp [ν]; rw [← correlatedGaussian_snd hρ]
    simp only [Measure.snd, Measure.real_def, Measure.map_apply measurable_snd measurableSet_Iic, hpre]
  have ha_eq : 1 - a = ν.real (Set.Ioi α ×ˢ (Set.univ : Set ℝ)) := by
    have hpre1 : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Set.Iic α = Set.Iic α ×ˢ (Set.univ : Set ℝ) := (by ext p; simp)
    have huniv : ν.real (Set.Iic α ×ˢ (Set.univ : Set ℝ)) + ν.real (Set.Ioi α ×ˢ (Set.univ : Set ℝ)) = 1 := by
      rw [← measureReal_union (Set.disjoint_left.2 fun _ hp1 hp2 => not_lt_of_ge (Set.mem_Iic.1 hp1.1)
        (Set.mem_Ioi.1 hp2.1)) (measurableSet_Ioi.prod MeasurableSet.univ),
        show (Set.Iic α ×ˢ Set.univ) ∪ (Set.Ioi α ×ˢ Set.univ) = Set.univ by ext; simp [le_or_gt]]; simp
    have hleft : ν.real (Set.Iic α ×ˢ (Set.univ : Set ℝ)) = a := by
      rw [show ν.real (Set.Iic α ×ˢ Set.univ) = ν.fst.real (Set.Iic α) by
          simp only [Measure.fst, Measure.real_def, Measure.map_apply measurable_fst measurableSet_Iic, hpre1],
        correlatedGaussian_fst, ← cdf_eq_real]; exact stdGaussianCDF_stdGaussianQuantile ha0 ha1
    linarith
  have hdiff : ((Set.univ : Set ℝ) ×ˢ Set.Iic β) \ (Set.Iic α ×ˢ Set.Iic β) = Set.Ioi α ×ˢ Set.Iic β := by
    ext p; simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Iic, Set.mem_Ioi]
    exact ⟨fun ⟨hp2, h⟩ => ⟨lt_of_not_ge fun hp1 => h ⟨hp1, hp2⟩, hp2⟩,
      fun ⟨hp1, hp2⟩ => ⟨hp2, fun ⟨h1, _⟩ => not_lt_of_ge h1 hp1⟩⟩
  have hsub_le : ν.real ((Set.univ : Set ℝ) ×ˢ Set.Iic β) - ν.real (Set.Iic α ×ˢ Set.Iic β) ≤
      ν.real (Set.Ioi α ×ˢ (Set.univ : Set ℝ)) := by
    rw [← measureReal_sdiff (Set.prod_mono (Set.subset_univ _) le_rfl) (measurableSet_Iic.prod measurableSet_Iic),
      hdiff]
    exact measureReal_mono (Set.prod_mono le_rfl (Set.subset_univ _))
  linarith
/-- Monotonicity and `1`-Lipschitz increment bound in the first argument on `[0, 1]`. -/
lemma gaussianQuadrant_sub_nonneg_le_fst {ρ : ℝ} (hρ : |ρ| < 1) {x₁ x₂ b : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ gaussianQuadrant ρ x₂ b - gaussianQuadrant ρ x₁ b ∧
      gaussianQuadrant ρ x₂ b - gaussianQuadrant ρ x₁ b ≤ x₂ - x₁ := by
  rcases eq_or_lt_of_le hx₁₂ with rfl | hlt
  · simp
  · by_cases hb0_eq : b = 0
    · subst hb0_eq; simp [gaussianQuadrant_zero_right]; linarith
    · by_cases hb1_eq : b = 1
      · subst hb1_eq; rw [gaussianQuadrant_one_right ρ (hx₁.trans hx₁₂) hx₂, gaussianQuadrant_one_right ρ
        hx₁ (hx₁₂.trans hx₂)]; exact ⟨by linarith, le_rfl⟩
      · have hbp : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb0_eq); have hblt : b < 1 := lt_of_le_of_ne hb1 hb1_eq
        rcases eq_or_lt_of_le hx₁ with rfl | hx₁p <;> rcases eq_or_lt_of_le hx₂ with rfl | hx₂lt
        · rw [gaussianQuadrant_zero_left, gaussianQuadrant_one_left ρ hb0 hb1]; exact ⟨by linarith, by linarith⟩
        · rw [gaussianQuadrant_zero_left]; exact ⟨by linarith [gaussianQuadrant_nonneg ρ hx₁₂ hb0], by
            linarith [gaussianQuadrant_le_left (ρ := ρ) hx₁₂ hx₂ hb0]⟩
        · rw [gaussianQuadrant_one_left ρ hb0 hb1]; exact ⟨by linarith [gaussianQuadrant_le_right hρ hx₁ hb0 hb1],
          sub_gaussianQuadrant_le_one_sub hρ hx₁p (by linarith) hbp hblt⟩
        · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => gaussianQuadrant ρ x b) (qDeriv1 ρ · b) hlt
            (fun x hx => (hasDerivAt_gaussianQuadrant_fst (lt_of_lt_of_le hx₁p hx.1) (lt_of_le_of_lt hx.2 hx₂lt) hbp
              hblt).continuousAt.continuousWithinAt)
            (fun x hx => hasDerivAt_gaussianQuadrant_fst (hx₁p.trans hx.1) (hx.2.trans hx₂lt) hbp hblt)
          have hq := qDeriv1_mem_Ioo ρ c b; have hne : x₂ - x₁ ≠ 0 := sub_ne_zero.2 hlt.ne'; field_simp [hne] at hslope
          rw [show gaussianQuadrant ρ x₂ b - gaussianQuadrant ρ x₁ b = qDeriv1 ρ c b * (x₂ - x₁) by linarith]
          exact ⟨mul_nonneg hq.1.le (by linarith), by nlinarith [hq.2, sub_pos.2 hlt]⟩
/-- `gaussianQuadrant ρ` is `1`-Lipschitz in its first coordinate on `[0, 1]`. -/
lemma gaussianQuadrant_lipschitz_fst {ρ : ℝ} (hρ : |ρ| < 1) {a₁ a₂ b : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁1 : a₁ ≤ 1) (ha₂0 : 0 ≤ a₂) (ha₂1 : a₂ ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |gaussianQuadrant ρ a₁ b - gaussianQuadrant ρ a₂ b| ≤ |a₁ - a₂| := by
  rcases le_total a₁ a₂ with hle | hle
  · have h := gaussianQuadrant_sub_nonneg_le_fst hρ ha₁0 hle ha₂1 hb0 hb1
    rw [abs_sub_comm, abs_sub_comm a₁ a₂, abs_of_nonneg h.1, abs_of_nonneg (by linarith)]; exact h.2
  · have h := gaussianQuadrant_sub_nonneg_le_fst hρ ha₂0 hle ha₁1 hb0 hb1
    rw [abs_of_nonneg h.1, abs_of_nonneg (by linarith)]; exact h.2
/-- `gaussianQuadrant ρ` is `1`-Lipschitz in its second coordinate on `[0, 1]`. -/
lemma gaussianQuadrant_lipschitz_snd {ρ : ℝ} (hρ : |ρ| < 1) {a b₁ b₂ : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb₁0 : 0 ≤ b₁) (hb₁1 : b₁ ≤ 1) (hb₂0 : 0 ≤ b₂) (hb₂1 : b₂ ≤ 1) :
    |gaussianQuadrant ρ a b₁ - gaussianQuadrant ρ a b₂| ≤ |b₁ - b₂| := by
  rw [gaussianQuadrant_symm hρ a b₁, gaussianQuadrant_symm hρ a b₂];
  exact gaussianQuadrant_lipschitz_fst hρ hb₁0 hb₁1 hb₂0 hb₂1 ha0 ha1
/-- Joint `1`-Lipschitz bound `|Λ_ρ(a₁, b₁) - Λ_ρ(a₂, b₂)| ≤ |a₁ - a₂| + |b₁ - b₂|` on `[0, 1]^2`. -/
lemma gaussianQuadrant_lipschitz_joint {ρ : ℝ} (hρ : |ρ| < 1) {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁1 : a₁ ≤ 1) (ha₂0 : 0 ≤ a₂) (ha₂1 : a₂ ≤ 1)
    (hb₁0 : 0 ≤ b₁) (hb₁1 : b₁ ≤ 1) (hb₂0 : 0 ≤ b₂) (hb₂1 : b₂ ≤ 1) :
    |gaussianQuadrant ρ a₁ b₁ - gaussianQuadrant ρ a₂ b₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  have h1 := gaussianQuadrant_lipschitz_fst hρ ha₁0 ha₁1 ha₂0 ha₂1 hb₁0 hb₁1
  have h2 := gaussianQuadrant_lipschitz_snd hρ ha₂0 ha₂1 hb₁0 hb₁1 hb₂0 hb₂1
  exact (abs_sub_le _ (gaussianQuadrant ρ a₂ b₁) _).trans (add_le_add h1 h2)
/-- Joint continuity of `(a, b) ↦ gaussianQuadrant ρ a b` on `[0, 1] ×ˢ [0, 1]`. -/
lemma continuousOn_gaussianQuadrant {ρ : ℝ} (hρ : |ρ| < 1) :
    ContinuousOn (fun p : ℝ × ℝ => gaussianQuadrant ρ p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]; intro p hp ε hε; refine ⟨ε / 2, by linarith, fun q hq hdist => ?_⟩
  have h1 : |q.1 - p.1| ≤ dist q p := (Real.dist_eq q.1 p.1).symm.trans_le (le_max_left _ _)
  have h2 : |q.2 - p.2| ≤ dist q p := (Real.dist_eq q.2 p.2).symm.trans_le (le_max_right _ _)
  have hj := gaussianQuadrant_lipschitz_joint hρ hq.1.1 hq.1.2 hp.1.1 hp.1.2 hq.2.1 hq.2.2 hp.2.1 hp.2.2
  rw [Real.dist_eq]; linarith
/-- Bivariate normal density evaluated at Gaussian quantiles `(Φ⁻¹(a), Φ⁻¹(b))`. -/
noncomputable def bivQ (ρ a b : ℝ) : ℝ := bivariateGaussianPDF ρ (stdGaussianQuantile a, stdGaussianQuantile b)
/-- `bivQ ρ a b` is strictly positive for `|ρ| < 1`. -/
lemma bivQ_pos {ρ : ℝ} (hρ : |ρ| < 1) (a b : ℝ) : 0 < bivQ ρ a b := by
  have h1ρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ; unfold bivQ bivariateGaussianPDF; positivity
/-- Symmetry `bivQ ρ a b = bivQ ρ b a`. -/
lemma bivQ_symm (ρ a b : ℝ) : bivQ ρ a b = bivQ ρ b a := by unfold bivQ; rw [bivariateGaussianPDF_swap]
/-- Scaling identity relating `stdGaussianPDF ((v - ρ u) / √(1 - ρ²))` to `bivariateGaussianPDF ρ (u, v)`. -/
lemma stdGaussianPDF_cond_div_sqrt_eq {ρ : ℝ} (hρ : |ρ| < 1) (u v : ℝ) :
    stdGaussianPDF ((v - ρ * u) / √(1 - ρ ^ 2)) / √(1 - ρ ^ 2) * stdGaussianPDF u = bivariateGaussianPDF ρ (u, v) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ; let vvar : ℝ≥0 := ⟨1 - ρ ^ 2, h1ρ.le⟩
  have hcond : stdGaussianPDF ((v - ρ * u) / √(1 - ρ ^ 2)) / √(1 - ρ ^ 2) = gaussianPDFReal (ρ * u) vvar v := by
    rw [stdGaussianPDF_eq]; unfold gaussianPDFReal
    rw [show √(2 * Real.pi * (vvar : ℝ)) = √(2 * Real.pi) * √(1 - ρ ^ 2) by rw [Real.sqrt_mul (by positivity)]; rfl,
      show -((v - ρ * u) / √(1 - ρ ^ 2)) ^ 2 / 2 = -(v - ρ * u) ^ 2 / (2 * (vvar : ℝ)) by
        change _ = -(v - ρ * u) ^ 2 / (2 * (1 - ρ ^ 2)); rw [div_pow, Real.sq_sqrt h1ρ.le]; field_simp [h1ρ.ne'],
      mul_inv]; ring
  rw [hcond, mul_comm, stdGaussianPDF_mul_condPDF_eq hρ u v]
/-- Second partial derivative `∂_a qDeriv1 ρ a b = -ρ * bivQ ρ a b / gaussianIsoProfile a ^ 2`. -/
lemma hasDerivAt_qDeriv1_fst {ρ a b : ℝ} (hρ : |ρ| < 1) (ha0 : 0 < a) (ha1 : a < 1) :
    HasDerivAt (fun x => qDeriv1 ρ x b) (-ρ * bivQ ρ a b / (gaussianIsoProfile a ^ 2)) a := by
  have h1ρ := one_sub_sq_pos_of_abs_lt_one hρ; have hspos := Real.sqrt_pos.2 h1ρ
  let α := stdGaussianQuantile a; let β := stdGaussianQuantile b; have hcdf := (hasDerivAt_stdGaussianCDF ((β - ρ * α) /
    √(1 - ρ ^ 2))).comp a ((((hasDerivAt_stdGaussianQuantile ha0 ha1).const_mul ρ).const_sub β).div_const √(1 - ρ ^ 2))
  have hval : stdGaussianPDF ((β - ρ * α) / √(1 - ρ ^ 2)) * (-(ρ * (stdGaussianPDF α)⁻¹) / √(1 - ρ ^ 2)) = -ρ *
    bivQ ρ a b / (gaussianIsoProfile a ^ 2) := by
    rw [show gaussianIsoProfile a = stdGaussianPDF α by simp [gaussianIsoProfile, ha0, ha1, α]]
    change _ = -ρ * bivariateGaussianPDF ρ (α, β) / (stdGaussianPDF α ^ 2);
    rw [← stdGaussianPDF_cond_div_sqrt_eq hρ α β]; field_simp [stdGaussianPDF_ne_zero α, hspos.ne']
  exact hval ▸ hcdf
/-- Mixed second partial derivative `∂_b qDeriv1 ρ a b = bivQ ρ a b / (gaussianIsoProfile a * gaussianIsoProfile b)`. -/
lemma hasDerivAt_qDeriv1_snd {ρ a b : ℝ} (hρ : |ρ| < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    HasDerivAt (fun y => qDeriv1 ρ a y) (bivQ ρ a b / (gaussianIsoProfile a * gaussianIsoProfile b)) b := by
  have h1ρ := one_sub_sq_pos_of_abs_lt_one hρ; have hspos := Real.sqrt_pos.2 h1ρ
  let α := stdGaussianQuantile a; let β := stdGaussianQuantile b; have hcdf := (hasDerivAt_stdGaussianCDF ((β - ρ * α) /
    √(1 - ρ ^ 2))).comp b (((hasDerivAt_stdGaussianQuantile hb0 hb1).sub_const (ρ * α)).div_const √(1 - ρ ^ 2))
  have hval : stdGaussianPDF ((β - ρ * α) / √(1 - ρ ^ 2)) * ((stdGaussianPDF β)⁻¹ / √(1 - ρ ^ 2)) = bivQ ρ a b /
    (gaussianIsoProfile a * gaussianIsoProfile b) := by
    rw [show gaussianIsoProfile a = stdGaussianPDF α by simp [gaussianIsoProfile, ha0, ha1, α],
      show gaussianIsoProfile b = stdGaussianPDF β by simp [gaussianIsoProfile, hb0, hb1, β]]
    change _ = bivariateGaussianPDF ρ (α, β) / (stdGaussianPDF α * stdGaussianPDF β);
    rw [← stdGaussianPDF_cond_div_sqrt_eq hρ α β]
    field_simp [stdGaussianPDF_ne_zero α, stdGaussianPDF_ne_zero β, hspos.ne']
  exact hval ▸ hcdf
/-- Mixed second partial derivative `∂_a qDeriv2 ρ a b`. -/
lemma hasDerivAt_qDeriv2_fst {ρ a b : ℝ} (hρ : |ρ| < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    HasDerivAt (fun x => qDeriv2 ρ x b) (bivQ ρ a b / (gaussianIsoProfile a * gaussianIsoProfile b)) a := by
  rw [show (fun x => qDeriv2 ρ x b) = fun x => qDeriv1 ρ b x from rfl, bivQ_symm ρ a b,
    mul_comm (gaussianIsoProfile a) (gaussianIsoProfile b)]
  exact hasDerivAt_qDeriv1_snd hρ hb0 hb1 ha0 ha1
/-- Second partial derivative `∂_b qDeriv2 ρ a b`. -/
lemma hasDerivAt_qDeriv2_snd {ρ a b : ℝ} (hρ : |ρ| < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    HasDerivAt (fun y => qDeriv2 ρ a y) (-ρ * bivQ ρ a b / (gaussianIsoProfile b ^ 2)) b := by
  rw [show (fun y => qDeriv2 ρ a y) = fun y => qDeriv1 ρ y a from rfl, bivQ_symm ρ a b];
  exact hasDerivAt_qDeriv1_fst hρ hb0 hb1
/-- General Plackett identity: `∂_r corrOrthant r α β = bivariateGaussianPDF r (α, β)` for `|r| < 1`. -/
theorem hasDerivAt_corrOrthant_rho {r : ℝ} (hr : |r| < 1) (α β : ℝ) :
    HasDerivAt (fun t => corrOrthant t α β) (bivariateGaussianPDF r (α, β)) r := by
  have h1r := one_sub_sq_pos_of_abs_lt_one hr; have hsr := Real.sqrt_pos.2 h1r
  let R := (1 + |r|) / 2; let δ := (R - |r|) / 2; let ν := (volume : Measure ℝ).restrict (Set.Iic α)
  let ϕ := stdGaussianPDF; let Φ := stdGaussianCDF; let biv := bivariateGaussianPDF r
  have hR1 : R < 1 := (by dsimp [R]; linarith [hr])
  have hRpos : 0 < 1 - R ^ 2 := (by dsimp [R]; nlinarith [abs_nonneg r])
  have hδ : 0 < δ := (by dsimp [R, δ]; linarith [hr]); let F (t x : ℝ) := Φ ((β - t * x) / √(1 - t ^ 2)) * ϕ x
  let F' (t x : ℝ) := ϕ ((β - t * x) / √(1 - t ^ 2)) * ((t * β - x) / ((1 - t ^ 2) * √(1 - t ^ 2))) * ϕ x
  let M₀ := ((1 - R ^ 2) * √(1 - R ^ 2))⁻¹; let bound (x : ℝ) := M₀ * ((|β| + |x|) * ϕ x)
  have hF'_meas : AEStronglyMeasurable (F' r) ν :=
    (((continuous_stdGaussianPDF.comp (by fun_prop)).mul (by fun_prop)).mul
      continuous_stdGaussianPDF).aestronglyMeasurable
  have hbound_int : Integrable bound ν :=
    ((((integrable_stdGaussianPDF.const_mul |β|).add (by simpa only [pow_one] using i_ap_pdf 1)).const_mul
      M₀).integrableOn).congr_fun (fun x _ => by simp [bound, ϕ, add_mul]) measurableSet_Iic
  have hball_tabs : ∀ {t : ℝ}, t ∈ Metric.ball r δ → |t| < R := fun {t} ht => by
    have ht' : |t - r| < δ := (by simpa [Real.dist_eq] using ht)
    have := abs_add_le (t - r) r; simp only [sub_add_cancel] at this; dsimp [δ, R] at ht' ⊢; linarith [abs_lt.1 hr]
  have hbound : ∀ᵐ x ∂ν, ∀ t ∈ Metric.ball r δ, ‖F' t x‖ ≤ bound x := ae_of_all _ fun x t ht => by
    have htabs := hball_tabs ht; have h1t := one_sub_sq_pos_of_abs_lt_one (htabs.trans hR1)
    have hle_R : 1 - R ^ 2 ≤ 1 - t ^ 2 := by
      linarith [sq_le_sq' (by linarith [(abs_lt.1 htabs).1]) (abs_lt.1 htabs).2.le]
    have hinv_le : ((1 - t ^ 2) * √(1 - t ^ 2))⁻¹ ≤ M₀ :=
      inv_anti₀ (mul_pos hRpos (Real.sqrt_pos.2 hRpos)) (mul_le_mul hle_R (Real.sqrt_le_sqrt hle_R) (Real.sqrt_nonneg
        _) h1t.le)
    have hnum_le : |t * β - x| ≤ |β| + |x| := (abs_sub _ _).trans (by
      rw [abs_mul]; nlinarith [abs_nonneg β, (htabs.trans hR1).le])
    dsimp only [F', bound]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_nonneg (stdGaussianPDF_nonneg _),
      abs_of_nonneg (stdGaussianPDF_nonneg x), abs_of_nonneg (mul_nonneg h1t.le (Real.sqrt_nonneg _)), div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (stdGauPDF_le1 _) (mul_le_mul hnum_le hinv_le (inv_nonneg.2 (by
      positivity)) (by positivity)) (mul_nonneg (abs_nonneg _) (inv_nonneg.2 (by positivity))) zero_le_one)
      (stdGaussianPDF_nonneg x)).trans_eq (by ring)
  have hdiff : ∀ᵐ x ∂ν, ∀ t ∈ Metric.ball r δ, HasDerivAt (fun u => F u x) (F' t x) t := ae_of_all _ fun x t ht => by
    have h1t := one_sub_sq_pos_of_abs_lt_one ((hball_tabs ht).trans hR1); have hst := Real.sqrt_pos.2 h1t
    have hnum : HasDerivAt (fun u : ℝ => β - u * x) (-x) t := by
      convert (((hasDerivAt_id' t).mul_const x).const_sub β) using 1; ring
    have hsub : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * t) t := by
      convert (((hasDerivAt_id' t).pow 2).neg.const_add 1) using 1; ring
    have hsqrt : HasDerivAt (fun u : ℝ => √(1 - u ^ 2)) (-t / √(1 - t ^ 2)) t := by
      convert hsub.sqrt h1t.ne' using 1; field_simp [hst.ne']
    have harg : HasDerivAt (fun u : ℝ => (β - u * x) / √(1 - u ^ 2)) ((t * β - x) / ((1 - t ^ 2) * √(1 - t ^ 2))) t :=
      by
      convert hnum.div hsqrt hst.ne' using 1; field_simp [hst.ne', h1t.ne']; rw [Real.sq_sqrt h1t.le]; ring
    exact ((hasDerivAt_stdGaussianCDF _).comp t harg).mul_const _
  have hint_diff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds r hδ)
    (Eventually.of_forall fun _ =>
      ((continuous_stdGaussianCDF.comp (by fun_prop)).mul continuous_stdGaussianPDF).aestronglyMeasurable)
    ((integrable_qIntegrand r β).integrableOn.congr_fun (fun _ _ =>
      rfl) measurableSet_Iic) hF'_meas hbound hbound_int hdiff).2
  have hpt : (fun x : ℝ => F' r x) = fun x => ((r * β - x) / (1 - r ^ 2)) * biv (x, β) := funext fun x => by
    dsimp [F', ϕ, biv]; have hval := stdGaussianPDF_cond_div_sqrt_eq hr x β;
    rw [div_mul_eq_mul_div, div_eq_iff hsr.ne'] at hval
    rw [mul_assoc, mul_comm _ (stdGaussianPDF x), ← mul_assoc, hval]; field_simp [h1r.ne', hsr.ne']
  have hderiv_x : ∀ x ∈ Set.Iic α, HasDerivAt (fun u => biv (u, β)) (((r * β - x) / (1 - r ^ 2)) * biv (x, β)) x :=
    fun x _ => by
    unfold biv bivariateGaussianPDF
    have hpoly : HasDerivAt (fun u : ℝ => -(u ^ 2 - 2 * r * u * β + β ^ 2) / (2 * (1 - r ^ 2))) ((r * β - x) / (1 -
      r ^ 2)) x := by
      convert (((hasDerivAt_pow 2 x).sub (((hasDerivAt_id' x).const_mul (2 * r)).mul_const β)).add_const (β ^
        2)).neg.div_const (2 * (1 - r ^ 2)) using 1
      field_simp [h1r.ne']; ring
    convert hpoly.exp.const_mul (2 * Real.pi * √(1 - r ^ 2))⁻¹ using 1; ring
  have hint_biv : IntegrableOn (fun x => ((r * β - x) / (1 - r ^ 2)) * biv (x, β)) (Set.Iic α) :=
    hpt ▸ hbound_int.mono' hF'_meas (hbound.mono fun x hx => hx r (Metric.mem_ball_self hδ))
  have hbot : Tendsto (fun u => biv (u, β)) atBot (𝓝 0) := by
    unfold biv bivariateGaussianPDF; have hsq : Tendsto (fun u : ℝ => (u - r * β) ^ 2) atBot atTop := by
      rw [show (fun u : ℝ => (u - r * β) ^ 2) = fun u => (-u + r * β) ^ 2 by ext u; ring]
      exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_neg_atBot_atTop.atTop_add tendsto_const_nhds)
    have hquad : Tendsto (fun u : ℝ => -(u ^ 2 - 2 * r * u * β + β ^ 2) / (2 * (1 - r ^ 2))) atBot atBot :=
      (tendsto_neg_atTop_atBot.comp ((hsq.atTop_add (tendsto_const_nhds (x := (1 - r ^ 2) * β ^ 2))).atTop_div_const
        (by positivity : 0 < 2 * (1 - r ^ 2)))).congr fun u => by
          dsimp only [Function.comp_def]; field_simp [h1r.ne']; ring
    simpa using (Real.tendsto_exp_atBot.comp hquad).const_mul (2 * Real.pi * √(1 - r ^ 2))⁻¹
  rwa [show ∫ x in Set.Iic α, F' r x = biv (α, β) from by
    rw [hpt]; simpa only [sub_zero] using integral_Iic_of_hasDerivAt_of_tendsto' hderiv_x hint_biv hbot] at hint_diff
/-- **Sheppard's Formula:** `gaussianQuadrant ρ (1 / 2) (1 / 2) = borellBalancedStab01 ρ` for `|ρ| < 1`. -/
theorem gaussianQuadrant_half_eq {ρ : ℝ} (hρ : |ρ| < 1) :
    gaussianQuadrant ρ (1 / 2) (1 / 2) = borellBalancedStab01 ρ := by
  let S : ℝ → ℝ := fun r => corrOrthant r 0 0; let G := fun t => S t - borellBalancedStab01 t
  have hGd : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt G 0 t := fun r hr => by
    have hS : HasDerivAt S ((1 / (2 * Real.pi)) * (√(1 - r ^ 2))⁻¹) r := by
      convert hasDerivAt_corrOrthant_rho (abs_lt.2 hr) 0 0 using 1; simp [bivariateGaussianPDF]; ring
    have hR : HasDerivAt borellBalancedStab01 ((1 / (2 * Real.pi)) * (√(1 - r ^ 2))⁻¹) r := by
      unfold borellBalancedStab01;
      simpa [one_div] using ((Real.hasDerivAt_arcsin hr.1.ne' hr.2.ne).const_mul (1 / (2 * Real.pi))).const_add (1 / 4)
    convert hS.sub hR using 1; ring
  have heq0 : S 0 = borellBalancedStab01 0 := by
    dsimp [S]; rw [corrOrthant_zero_corr, stdGaussianCDF_zero]; simp [borellBalancedStab01]; norm_num
  have hconst : G ρ = G 0 := by
    rcases lt_trichotomy ρ 0 with h | rfl | h
    · obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope G (fun _ => 0) h (fun t ht => (hGd t ⟨by linarith [(abs_lt.1
      hρ).1, ht.1], by
        linarith [ht.2]⟩).continuousAt.continuousWithinAt) (fun t ht => hGd t ⟨by linarith [(abs_lt.1 hρ).1, ht.1], by
          linarith [ht.2]⟩)
      exact (sub_eq_zero.1 ((div_eq_zero_iff.1 hc.symm).resolve_right (by linarith))).symm
    · rfl
    · obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope G (fun _ => 0) h (fun t ht => (hGd t ⟨by linarith [ht.1], by
        linarith [(abs_lt.1 hρ).2, ht.2]⟩).continuousAt.continuousWithinAt) (fun t ht => hGd t ⟨by linarith [ht.1], by
          linarith [(abs_lt.1 hρ).2, ht.2]⟩)
      exact sub_eq_zero.1 ((div_eq_zero_iff.1 hc.symm).resolve_right (by linarith))
  have hq : gaussianQuadrant ρ (1 / 2) (1 / 2) = S ρ := by
    rw [gaussianQuadrant_eq_corrOrthant (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    stdGaussianQuantile_half]
  dsimp [G] at hconst; linarith
/-- Plackett monotonicity: for `0 ≤ ρ < 1` and `α, β : ℝ`, `Φ(α) * Φ(β) ≤ corrOrthant ρ α β`. -/
lemma corrOrthant_ge_mul_of_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (α β : ℝ) :
    stdGaussianCDF α * stdGaussianCDF β ≤ corrOrthant ρ α β := by
  rw [← corrOrthant_zero_corr α β]; rcases eq_or_lt_of_le hρ0 with rfl | hpos
  · exact le_rfl
  · have hcont : ContinuousOn (fun r => corrOrthant r α β) (Set.Icc 0 ρ) := fun r hr =>
      (hasDerivAt_corrOrthant_rho (abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
        α β).continuousAt.continuousWithinAt
    have hd : ∀ r ∈ Set.Ioo 0 ρ, HasDerivAt (fun t => corrOrthant t α β) (bivariateGaussianPDF r (α, β)) r :=
      fun r hr => hasDerivAt_corrOrthant_rho (abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩) α β
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun r => corrOrthant r α β)
      (fun r => bivariateGaussianPDF r (α, β)) hpos hcont hd
    have hnn : 0 ≤ bivariateGaussianPDF c (α, β) := bivariateGaussianPDF_nonneg _ _
    have hc_le : 0 ≤ (corrOrthant ρ α β - corrOrthant 0 α β) / (ρ - 0) := hc.symm ▸ hnn
    have hnum : 0 ≤ corrOrthant ρ α β - corrOrthant 0 α β := by
      rw [← div_mul_cancel₀ (corrOrthant ρ α β - corrOrthant 0 α β) (sub_pos.2 hpos).ne']
      exact mul_nonneg hc_le (sub_pos.2 hpos).le
    linarith
/-- Lower bound `a * b ≤ gaussianQuadrant ρ a b` for `0 ≤ ρ < 1` and `a, b ∈ [0, 1]`. -/
lemma gaussianQuadrant_ge_mul_of_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ gaussianQuadrant ρ a b := by
  by_cases ha : a = 0; · subst ha; simp [gaussianQuadrant_zero_left]
  by_cases hb : b = 0; · subst hb; simp [gaussianQuadrant_zero_right]
  by_cases ha1' : a = 1; · subst ha1'; rw [gaussianQuadrant_one_left ρ hb0 hb1]; linarith
  by_cases hb1' : b = 1; · subst hb1'; rw [gaussianQuadrant_one_right ρ ha0 ha1]; linarith
  have hap := lt_of_le_of_ne ha0 (Ne.symm ha); have hbp := lt_of_le_of_ne hb0 (Ne.symm hb)
  have halt := lt_of_le_of_ne ha1 ha1'; have hblt := lt_of_le_of_ne hb1 hb1'
  rw [gaussianQuadrant_eq_corrOrthant hap halt hbp hblt]
  calc a * b = stdGaussianCDF (stdGaussianQuantile a) * stdGaussianCDF (stdGaussianQuantile b) := by
        rw [stdGaussianCDF_stdGaussianQuantile hap halt, stdGaussianCDF_stdGaussianQuantile hbp hblt]
    _ ≤ corrOrthant ρ (stdGaussianQuantile a) (stdGaussianQuantile b) := corrOrthant_ge_mul_of_nonneg hρ0 hρ1 _ _

end GaussianQuadrant

section OUHeatFlow
/-- Joint `HasDerivAt` for `s ↦ corrOrthant ρ (α s) (β s)` from 1D derivatives `α', β'`. -/
lemma hasDerivAt_corrOrthant_comp {ρ α' β' t : ℝ} (hρ : |ρ| < 1) {α β : ℝ → ℝ}
    (hα : HasDerivAt α α' t) (hβ : HasDerivAt β β' t) : HasDerivAt (fun s => corrOrthant ρ (α s) (β s))
      (qIntegrand ρ (β t) (α t) * α' + qIntegrand ρ (α t) (β t) * β') t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hterm2 : Tendsto (fun h : ℝ => h⁻¹ * (corrOrthant ρ (α t) (β (t + h)) - corrOrthant ρ (α t) (β t))) (𝓝[≠] 0)
      (𝓝 (qIntegrand ρ (α t) (β t) * β')) := by
    have hd := ((hasDerivAt_corrOrthant_snd hρ (α t) (β t)).comp t hβ); rw [hasDerivAt_iff_tendsto_slope_zero] at hd
    simpa [slope_def_field, mul_comm, div_eq_inv_mul] using hd
  have hc_ex : ∀ h : ℝ, ∃ c : ℝ, |c - α t| ≤ |α (t + h) - α t| ∧
      corrOrthant ρ (α (t + h)) (β (t + h)) - corrOrthant ρ (α t) (β (t + h)) = qIntegrand ρ (β (t + h)) c * (α (t +
        h) - α t) := fun h => by
    let F := fun u => corrOrthant ρ u (β (t + h)); let F' := fun u => qIntegrand ρ (β (t + h)) u
    have hF_d : ∀ u, HasDerivAt F (F' u) u := fun u => hasDerivAt_corrOrthant_fst ρ u (β (t + h))
    have hF_c : Continuous F := continuous_iff_continuousAt.2 fun u => (hF_d u).continuousAt
    rcases lt_trichotomy (α t) (α (t + h)) with hlt | heq | hgt
    · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope F F' hlt hF_c.continuousOn fun u _ => hF_d u
      have hne : α (t + h) - α t ≠ 0 := sub_ne_zero.2 hlt.ne'; field_simp [hne] at hs
      exact ⟨c, by rw [abs_of_nonneg (by linarith [hc.1]), abs_of_pos (sub_pos.2 hlt)]; linarith [hc.2], by linarith⟩
    · exact ⟨α t, by simp [heq], by simp [heq]⟩
    · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope F F' hgt hF_c.continuousOn fun u _ => hF_d u
      have hne : α t - α (t + h) ≠ 0 := sub_ne_zero.2 hgt.ne'; field_simp [hne] at hs
      exact ⟨c, by rw [abs_of_nonpos (by linarith [hc.2]), abs_of_neg (sub_neg.2 hgt)]; linarith [hc.1], by linarith⟩
  choose c hc_dist hc_eq using hc_ex; have hadd : Tendsto (fun h : ℝ => t + h) (𝓝 0) (𝓝 t) := by
    simpa using tendsto_const_nhds.add (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
  have hα_lim : Tendsto (fun h : ℝ => α (t + h)) (𝓝[≠] 0) (𝓝 (α t)) :=
    (hα.continuousAt.tendsto.comp hadd).mono_left nhdsWithin_le_nhds
  have hβ_lim : Tendsto (fun h : ℝ => β (t + h)) (𝓝[≠] 0) (𝓝 (β t)) :=
    (hβ.continuousAt.tendsto.comp hadd).mono_left nhdsWithin_le_nhds
  have hc_lim : Tendsto c (𝓝[≠] 0) (𝓝 (α t)) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun h => by
      simpa [Real.norm_eq_abs] using hc_dist h) (tendsto_iff_norm_sub_tendsto_zero.1 hα_lim))
  have hjoint : Continuous (fun p : ℝ × ℝ => qIntegrand ρ p.2 p.1) := by
    unfold qIntegrand;
    exact (continuous_stdGaussianCDF.comp (by fun_prop)).mul (continuous_stdGaussianPDF.comp continuous_fst)
  have hterm1 : Tendsto (fun h : ℝ => qIntegrand ρ (β (t + h)) (c h) * (h⁻¹ *
    (α (t + h) - α t))) (𝓝[≠] 0) (𝓝 (qIntegrand ρ (β t) (α t) * α')) :=
    (hjoint.continuousAt.tendsto.comp (hc_lim.prodMk_nhds hβ_lim)).mul (by
      simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.1 hα)
  refine (hterm1.add hterm2).congr' (eventually_of_mem self_mem_nhdsWithin fun h _ => ?_)
  rw [show qIntegrand ρ (β (t + h)) (c h) * (h⁻¹ * (α (t + h) - α t)) + h⁻¹ * (corrOrthant ρ (α t) (β (t + h)) -
    corrOrthant ρ (α t) (β t)) =
      h⁻¹ * (qIntegrand ρ (β (t + h)) (c h) * (α (t + h) - α t) + (corrOrthant ρ (α t) (β (t + h)) -
        corrOrthant ρ (α t) (β t))) by ring, ← hc_eq h]
  simp only [smul_eq_mul]; ring
/-- Ornstein–Uhlenbeck transition kernel density `K_t(x, u)` on `ℝ` for `t > 0`. -/
noncomputable def ouKernel (t x u : ℝ) : ℝ :=
  (√(2 * Real.pi * (1 - Real.exp (-2 * t))))⁻¹ * Real.exp (-(u - Real.exp (-t) * x) ^ 2 / (2 * (1 - Real.exp (-2 * t))))
/-- `x`-derivative of `ouKernel t x u`. -/
noncomputable def ouKernelDx (t x u : ℝ) : ℝ :=
  (Real.exp (-t) * (u - Real.exp (-t) * x) / (1 - Real.exp (-2 * t))) * ouKernel t x u
/-- Second `x`-derivative of `ouKernel t x u`. -/
noncomputable def ouKernelDxx (t x u : ℝ) : ℝ :=
  ((Real.exp (-t) * (u - Real.exp (-t) * x) / (1 - Real.exp (-2 * t))) ^ 2 -
    Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) * ouKernel t x u
/-- Ornstein–Uhlenbeck heat flow `(P_t f)(x) = 𝔼[f(e^{-t} x + √(1 - e^{-2 t}) Z)]`. -/
noncomputable def ouFlow (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, f (Real.exp (-t) * x + √(1 - Real.exp (-2 * t)) * z) ∂stdGaussian
/-- `1 - exp (-2 t)` is strictly positive when `0 < t`. -/
lemma one_sub_exp_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-2 * t) := by
  have hlt : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.2 (by linarith); linarith
/-- `1 - exp (-2 t)` is at most `1` when `0 ≤ t`. -/
lemma one_sub_exp_le_one {t : ℝ} (_ht : 0 ≤ t) : 1 - Real.exp (-2 * t) ≤ 1 := by linarith [Real.exp_pos (-2 * t)]
/-- `ouKernel` matches `gaussianPDFReal (exp (-t) * x) (1 - exp (-2 * t)) u`. -/
lemma ouKernel_eq_gaussianPDFReal {t : ℝ} (ht : 0 < t) (x u : ℝ) : ouKernel t x u =
      gaussianPDFReal (Real.exp (-t) * x) ⟨1 - Real.exp (-2 * t), (one_sub_exp_pos ht).le⟩ u := by
  unfold ouKernel gaussianPDFReal; rfl
/-- Kernel representation `ouFlow t f x = ∫ u, f u * ouKernel t x u` for `t > 0` and poly-bounded `f`. -/
lemma ouFlow_eq_kernel {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hm : Measurable f)
    (C : ℝ) (k : ℕ) (_hbd : ∀ u : ℝ, |f u| ≤ C * (1 + |u| ^ k)) (x : ℝ) :
    ouFlow t f x = ∫ u, f u * ouKernel t x u := by
  have h1e := one_sub_exp_pos ht
  have hv_ne : (⟨1 - Real.exp (-2 * t), h1e.le⟩ : ℝ≥0) ≠ 0 := ne_of_apply_ne (fun v : ℝ≥0 => (v : ℝ)) h1e.ne'
  unfold ouFlow; rw [(integral_map (by fun_prop) hm.aestronglyMeasurable).symm, gauAff_map (Real.exp (-t) * x) h1e,
    integral_gaussianReal_eq_integral_smul hv_ne]
  congr 1; ext u; rw [smul_eq_mul, mul_comm, ouKernel_eq_gaussianPDFReal ht]
/-- `ouFlow t f x` preserves constant bounds `[a, b]` for all `t ≥ 0`. -/
lemma ouFlow_mem_Icc {t a b : ℝ} {f : ℝ → ℝ} (hm : Measurable f) (hbd : ∀ u, a ≤ f u ∧ f u ≤ b) (x : ℝ) :
    a ≤ ouFlow t f x ∧ ouFlow t f x ≤ b := by
  let g : ℝ → ℝ := fun z => f (Real.exp (-t) * x + √(1 - Real.exp (-2 * t)) * z)
  have hint : Integrable g stdGaussian :=
    Integrable.of_mem_Icc a b (hm.comp (by fun_prop)).aemeasurable (ae_of_all _ fun z => hbd _)
  exact ⟨by simpa [ouFlow, g] using integral_mono (integrable_const a) hint fun z => (hbd _).1,
    by simpa [ouFlow, g] using integral_mono hint (integrable_const b) fun z => (hbd _).2⟩
/-- Continuity at `0⁺` of `ouFlow t f x` when `f` is continuous and bounded. -/
lemma tendsto_ouFlow_right_atZero {f : ℝ → ℝ} (hc : Continuous f) (M : ℝ) (hbd : ∀ u, |f u| ≤ M)
    (x : ℝ) : Tendsto (fun t => ouFlow t f x) (𝓝[>] 0) (𝓝 (f x)) := by
  have heq : (∫ _ : ℝ, f x ∂stdGaussian) = f x := (by simp); rw [← heq]
  refine tendsto_integral_filter_of_norm_le_const (Eventually.of_forall fun t =>
      (hc.comp (by fun_prop)).aestronglyMeasurable)
    ⟨M, Eventually.of_forall fun t => ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hbd _⟩
    (ae_of_all _ fun z => hc.continuousAt.tendsto.comp ?_)
  have hcont : Continuous (fun t : ℝ => Real.exp (-t) * x + √(1 - Real.exp (-2 * t)) * z) := (by fun_prop)
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
/-- Ergodicity as `t → +∞`: `ouFlow t f x → ∫ z, f z ∂stdGaussian` for continuous bounded `f`. -/
lemma tendsto_ouFlow_atTop_continuous {f : ℝ → ℝ} (hc : Continuous f) (M : ℝ) (hbd : ∀ u, |f u| ≤ M) (x : ℝ) :
    Tendsto (fun t => ouFlow t f x) atTop (𝓝 (∫ z, f z ∂stdGaussian)) := by
  refine tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun t => (hc.measurable.comp (by fun_prop)).aestronglyMeasurable)
    ⟨M, Eventually.of_forall fun t => ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hbd _⟩
    (ae_of_all _ fun z => hc.continuousAt.tendsto.comp ?_)
  have h1 : Tendsto (fun t : ℝ => Real.exp (-t) * x) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const x
  have h2t : Tendsto (fun t : ℝ => 2 * t) atTop atTop := Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id
  have he : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2t).congr fun t => congrArg Real.exp (by ring)
  have h2 : Tendsto (fun t : ℝ => √(1 - Real.exp (-2 * t)) * z) atTop (𝓝 z) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub he).sqrt.mul_const z
  simpa using h1.add h2
private lemma ouK_ed {t₀ t x R u : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (hx : |x| ≤ R) :
    -(u - Real.exp (-t) * x) ^ 2 / (2 * (1 - Real.exp (-2 * t))) ≤ R ^ 2 / 2 - u ^ 2 / 4 := by
  have htpos : 0 < t := lt_of_lt_of_le ht₀ ht; have hvpos : 0 < 1 - Real.exp (-2 * t) := one_sub_exp_pos htpos
  have hvle : 1 - Real.exp (-2 * t) ≤ 1 := one_sub_exp_le_one htpos.le
  have hdiv : -(u - Real.exp (-t) * x) ^ 2 / (2 * (1 - Real.exp (-2 * t))) ≤ -(u - Real.exp (-t) * x) ^ 2 / 2 := by
    rw [neg_div, neg_div, neg_le_neg_iff]; exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have ha1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have ha0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le; have hax : (Real.exp (-t) * x) ^ 2 ≤ R ^ 2 := by
    have h1 : |Real.exp (-t) * x| ≤ R := (by rw [abs_mul, abs_of_nonneg ha0]; nlinarith [abs_nonneg x])
    have habs := abs_le.1 h1; rw [← sq_abs R, abs_of_nonneg ((abs_nonneg x).trans hx)]; exact sq_le_sq' habs.1 habs.2
  have hquad : u ^ 2 / 2 - (Real.exp (-t) * x) ^ 2 ≤ (u - Real.exp (-t) * x) ^ 2 := by
    nlinarith [sq_nonneg (u - 2 * Real.exp (-t) * x)]
  linarith
/-- Spatial derivative of `x ↦ ouKernel t x u` equals `ouKernelDx t x u` for `t > 0`. -/
lemma hasDerivAt_ouKernel_x {t : ℝ} (ht : 0 < t) (x u : ℝ) :
    HasDerivAt (fun x' => ouKernel t x' u) (ouKernelDx t x u) x := by
  have h1e : 0 < 1 - Real.exp (-2 * t) := one_sub_exp_pos ht; let a := Real.exp (-t); let v := 1 - Real.exp (-2 * t)
  have harg : HasDerivAt (fun x' : ℝ => -(u - a * x') ^ 2 / (2 * v)) (a * (u - a * x) / v) x := by
    have hin : HasDerivAt (fun x' : ℝ => u - a * x') (-a) x := by
      convert (((hasDerivAt_id' x).const_mul a).const_sub u) using 1; ring
    convert ((hin.pow 2).neg.div_const (2 * v)) using 1; field_simp [h1e.ne']; ring
  unfold ouKernelDx ouKernel; convert (harg.exp.const_mul (√(2 * Real.pi * v))⁻¹) using 1; dsimp [a, v]; ring
/-- Second spatial derivative of `x ↦ ouKernelDx t x u` equals `ouKernelDxx t x u` for `t > 0`. -/
lemma hasDerivAt_ouKernelDx_x {t : ℝ} (ht : 0 < t) (x u : ℝ) :
    HasDerivAt (fun x' => ouKernelDx t x' u) (ouKernelDxx t x u) x := by
  have h1e : 0 < 1 - Real.exp (-2 * t) := one_sub_exp_pos ht; let a := Real.exp (-t); let v := 1 - Real.exp (-2 * t)
  have hfac : HasDerivAt (fun x' : ℝ => a * (u - a * x') / v) (-a ^ 2 / v) x := by
    have hin : HasDerivAt (fun x' : ℝ => u - a * x') (-a) x := by
      convert (((hasDerivAt_id' x).const_mul a).const_sub u) using 1; ring
    convert ((hin.const_mul a).div_const v) using 1; ring
  have hker' : HasDerivAt (fun x' => ouKernel t x' u) ((a * (u - a * x) / v) * ouKernel t x u) x :=
    hasDerivAt_ouKernel_x ht x u
  unfold ouKernelDxx ouKernelDx; convert hfac.mul hker' using 1
  have ha2 : Real.exp (-2 * t) = a ^ 2 := (by dsimp [a]; rw [← Real.exp_nat_mul]; congr 1; ring)
  dsimp [a, v]; rw [ha2]; field_simp [h1e.ne']; ring
/-- Kernel OU heat equation: `∂_t K_t(x, u) = ∂_{xx} K_t(x, u) - x ∂_x K_t(x, u)` for `t > 0`. -/
lemma hasDerivAt_ouKernel_t {t : ℝ} (ht : 0 < t) (x u : ℝ) :
    HasDerivAt (fun s => ouKernel s x u) (ouKernelDxx t x u - x * ouKernelDx t x u) t := by
  have h1e : 0 < 1 - Real.exp (-2 * t) := one_sub_exp_pos ht
  let a := Real.exp (-t); let v := 1 - Real.exp (-2 * t); let d := u - a * x
  have ha2 : a ^ 2 = Real.exp (-2 * t) := (by dsimp [a]; rw [← Real.exp_nat_mul]; congr 1; ring)
  have ha_d : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-a) t := by
    convert (hasDerivAt_neg t).exp using 1; dsimp [a]; ring
  have hv_d : HasDerivAt (fun s : ℝ => 1 - Real.exp (-2 * s)) (2 * a ^ 2) t := by
    have h2 : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by convert (hasDerivAt_id' t).const_mul (-2 : ℝ) using 1; ring
    convert (h2.exp.const_sub 1) using 1; rw [ha2]; ring
  have hden_pos : 0 < 2 * Real.pi * v := (by positivity)
  have hsq_d : HasDerivAt (fun s : ℝ => √(2 * Real.pi * (1 - Real.exp (-2 * s))))
      (2 * Real.pi * a ^ 2 / √(2 * Real.pi * v)) t := by
    convert (hv_d.const_mul (2 * Real.pi)).sqrt hden_pos.ne' using 1; dsimp [v]; ring
  have hpref_d : HasDerivAt (fun s : ℝ => (√(2 * Real.pi * (1 - Real.exp (-2 * s))))⁻¹)
      (-(a ^ 2 / v) * (√(2 * Real.pi * v))⁻¹) t := by
    convert hsq_d.inv (Real.sqrt_ne_zero'.2 hden_pos) using 1
    rw [Real.sq_sqrt hden_pos.le]; field_simp [hden_pos.ne', h1e.ne']
  have hd_d : HasDerivAt (fun s : ℝ => u - Real.exp (-s) * x) (a * x) t := by
    convert ((ha_d.mul_const x).const_sub u) using 1; ring
  have hnum_d : HasDerivAt (fun s : ℝ => -(u - Real.exp (-s) * x) ^ 2) (-2 * d * (a * x)) t := by
    convert (hd_d.pow 2).neg using 1; dsimp [d]; ring
  have hexp_arg_d : HasDerivAt (fun s : ℝ => -(u - Real.exp (-s) * x) ^ 2 / (2 * (1 - Real.exp (-2 * s))))
      ((-a * x * d * v + a ^ 2 * d ^ 2) / v ^ 2) t := by
    convert hnum_d.div (hv_d.const_mul 2) (by positivity) using 1; dsimp [v, d]; field_simp [h1e.ne']; ring
  unfold ouKernelDxx ouKernelDx ouKernel; convert hpref_d.mul hexp_arg_d.exp using 1
  dsimp only [a, v, d]; rw [← ha2]; field_simp [h1e.ne']; ring
private noncomputable def ouDC (t₀ R : ℝ) : ℝ := let v₀ := 1 - Real.exp (-2 * t₀)
  (1 + v₀⁻¹ + v₀⁻¹ ^ 2) * (1 + R) * (√(2 * Real.pi * v₀))⁻¹ * Real.exp (R ^ 2 / 2) * (1 + 2 * R + 2 * R ^ 2 + 2)
private noncomputable def ouEnv (u : ℝ) : ℝ := (1 + |u| + u ^ 2) * Real.exp (-u ^ 2 / 4)
private lemma int_poly_expq : Integrable ouEnv := by
  have h0 : Integrable (fun u : ℝ => Real.exp (-u ^ 2 / 4)) := by
    simpa [div_eq_inv_mul, neg_mul] using integrable_exp_neg_mul_sq (b := (4 : ℝ)⁻¹) (by norm_num)
  have h2 : Integrable (fun u : ℝ => u ^ 2 * Real.exp (-u ^ 2 / 4)) := by
    refine (integrable_rpow_mul_exp_neg_mul_sq (b := (4 : ℝ)⁻¹) (by norm_num) (s := 2) (by norm_num)).congr
      (ae_of_all _ fun u => ?_)
    dsimp only; rw [Real.rpow_two, div_eq_inv_mul, mul_comm (4 : ℝ)⁻¹]; ring_nf
  refine ((h0.add h2).const_mul 2).mono' (by unfold ouEnv; fun_prop) (ae_of_all _ fun u => ?_)
  have hsq : |u| ≤ 1 + u ^ 2 := (by nlinarith [sq_nonneg (|u| - 1), sq_abs u])
  have hexp : 0 ≤ Real.exp (-u ^ 2 / 4) := (Real.exp_pos _).le
  unfold ouEnv; rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hexp)]
  change (1 + |u| + u ^ 2) * Real.exp (-u ^ 2 / 4) ≤ 2 * (Real.exp (-u ^ 2 / 4) + u ^ 2 * Real.exp (-u ^ 2 / 4))
  nlinarith
private lemma ouD_p (v R A : ℝ) (hv : 0 ≤ v) (hR : 0 ≤ R) (hA : 0 ≤ A) :
    (v ^ 2 * A ^ 2 + v) + R * (v * A) ≤ (1 + v + v ^ 2) * (1 + R) * (1 + R + A + A ^ 2) := by
  have hdiff : (1 + v + v ^ 2) * (1 + R) * (1 + R + A + A ^ 2) - ((v ^ 2 * A ^ 2 + v) + R * (v * A)) =
      1 + 2 * R + R ^ 2 + A + A ^ 2 + R * A + R * A ^ 2 + 2 * v * R + v * R ^ 2 +
        v * R * A ^ 2 + v * A + v * A ^ 2 + v ^ 2 + 2 * v ^ 2 * R + v ^ 2 * R ^ 2 +
        v ^ 2 * A + v ^ 2 * R * A + v ^ 2 * R * A ^ 2 := by ring
  rw [← sub_nonneg, hdiff]; positivity
private lemma ouK_dom {t₀ t x R u : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (hx : |x| ≤ R) :
    |ouKernel t x u| ≤ ouDC t₀ R * ouEnv u ∧ |ouKernelDx t x u| ≤ ouDC t₀ R * ouEnv u ∧
    |ouKernelDxx t x u| ≤ ouDC t₀ R * ouEnv u ∧
    |ouKernelDxx t x u - x * ouKernelDx t x u| ≤ ouDC t₀ R * ouEnv u := by
  let v₀ := 1 - Real.exp (-2 * t₀); let e := Real.exp (-t); let e2 := Real.exp (-2 * t); let v := 1 - e2
  let K := ouKernel t x u; have hv₀pos := one_sub_exp_pos ht₀
  have hv₀le : v₀ ≤ v := (by dsimp [v₀, v, e2]; linarith [Real.exp_le_exp.2 (show -2 * t ≤ -2 * t₀ by linarith)])
  have hvpos : 0 < v := lt_of_lt_of_le hv₀pos hv₀le; have hR0 : 0 ≤ R := (abs_nonneg x).trans hx
  have ha0 : 0 ≤ e := (Real.exp_pos _).le; have ha1 : e ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht₀, ht])
  have ha2_1 : e2 ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht₀, ht])
  have hinv_s := inv_anti₀ (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv₀le (by positivity : 0 ≤ 2 * Real.pi)))
  have hinv_v := inv_anti₀ hv₀pos hv₀le; have hinv_v0 : 0 ≤ v₀⁻¹ := inv_nonneg.2 hv₀pos.le
  have hK0 : 0 ≤ K := (by unfold K ouKernel; positivity)
  have hker_le : K ≤ (√(2 * Real.pi * v₀))⁻¹ * Real.exp (R ^ 2 / 2) * Real.exp (-u ^ 2 / 4) := by
    unfold K ouKernel; have hexp := Real.exp_le_exp.2 (ouK_ed ht₀ ht hx (u := u))
    rw [show R ^ 2 / 2 - u ^ 2 / 4 = R ^ 2 / 2 + -u ^ 2 / 4 by ring, Real.exp_add] at hexp
    exact (mul_le_mul hinv_s hexp (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have hd_le : |u - e * x| ≤ |u| + R := (abs_sub _ _).trans (by
    rw [abs_mul, abs_of_nonneg ha0]; nlinarith [abs_nonneg x])
  have hrat_le : |e * (u - e * x) / v| ≤ v₀⁻¹ * (|u| + R) := by
    rw [abs_div, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hvpos.le, div_eq_mul_inv]
    exact (mul_le_mul (mul_le_mul ha1 hd_le (abs_nonneg _) zero_le_one) hinv_v (inv_nonneg.2 hvpos.le)
      (by positivity)).trans_eq (by ring)
  have hdx_le : |ouKernelDx t x u| ≤ v₀⁻¹ * (|u| + R) * K := by
    unfold ouKernelDx; rw [abs_mul, abs_of_nonneg hK0]; exact mul_le_mul_of_nonneg_right hrat_le hK0
  have hdxx_le : |ouKernelDxx t x u| ≤ (v₀⁻¹ ^ 2 * (|u| + R) ^ 2 + v₀⁻¹) * K := by
    unfold ouKernelDxx; rw [abs_mul, abs_of_nonneg hK0]; refine mul_le_mul_of_nonneg_right ?_ hK0
    have h1 := abs_sub ((e * (u - e * x) / v) ^ 2) (e2 / v)
    rw [abs_sq, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hvpos.le)] at h1
    have hsq : (e * (u - e * x) / v) ^ 2 ≤ v₀⁻¹ ^ 2 * (|u| + R) ^ 2 := by
      rw [← sq_abs (e * (u - e * x) / v)]
      exact (sq_le_sq' ((neg_nonpos.2 (mul_nonneg hinv_v0 (by positivity))).trans (abs_nonneg _)) hrat_le).trans_eq
        (mul_pow _ _ 2)
    have h2 : e2 / v ≤ v₀⁻¹ := by
      rw [div_eq_mul_inv]; exact (mul_le_mul ha2_1 hinv_v (inv_nonneg.2 hvpos.le) zero_le_one).trans_eq (one_mul _)
    exact (h1.trans (add_le_add hsq h2)).trans_eq (by ring)
  let V := 1 + v₀⁻¹ + v₀⁻¹ ^ 2; let P := 1 + R + (|u| + R) + (|u| + R) ^ 2
  have hVR0 : 0 ≤ V * (1 + R) := (by positivity)
  have hv_VR : v₀⁻¹ ≤ V * (1 + R) := (show v₀⁻¹ ≤ V by dsimp [V]; linarith [sq_nonneg v₀⁻¹]).trans
    (le_mul_of_one_le_right (by positivity) (by linarith))
  have hv2_VR : v₀⁻¹ ^ 2 + v₀⁻¹ ≤ V * (1 + R) := (le_mul_of_one_le_right (by positivity) (by linarith)).trans'
    (by dsimp [V]; linarith)
  have hlin_poly : P ≤ (1 + 2 * R + 2 * R ^ 2 + 2) * (1 + |u| + u ^ 2) := by
    have : (|u| + R) ^ 2 ≤ 2 * u ^ 2 + 2 * R ^ 2 := (by rw [← sq_abs u]; nlinarith [sq_nonneg (|u| - R)])
    dsimp [P]; nlinarith [abs_nonneg u, sq_nonneg u, sq_nonneg R]
  have master_bd : ∀ A : ℝ, 0 ≤ A → A ≤ V * (1 + R) * P → A * K ≤ ouDC t₀ R * ouEnv u := fun A _ hAle =>
    (mul_le_mul hAle hker_le hK0 (mul_nonneg hVR0 (by positivity))).trans (by
      rw [show V * (1 + R) * P * ((√(2 * Real.pi * v₀))⁻¹ * Real.exp (R ^ 2 / 2) * Real.exp (-u ^ 2 / 4)) =
        V * (1 + R) * (√(2 * Real.pi * v₀))⁻¹ * Real.exp (R ^ 2 / 2) * P * Real.exp (-u ^ 2 / 4) by ring]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin_poly (by positivity))
        (Real.exp_pos _).le).trans_eq (by unfold ouDC ouEnv; dsimp [v₀, V]; ring))
  refine ⟨by rw [abs_of_nonneg hK0, ← one_mul K]; exact master_bd 1 zero_le_one ((one_mul (1 : ℝ)).symm.le.trans
      (mul_le_mul ((one_mul (1 : ℝ)).symm.le.trans (mul_le_mul (by dsimp [V]; linarith [sq_nonneg v₀⁻¹])
        (by linarith) zero_le_one (by positivity))) (by dsimp [P]; linarith [abs_nonneg u, sq_nonneg (|u| + R)])
        zero_le_one hVR0)),
    hdx_le.trans (master_bd _ (by positivity) (mul_le_mul hv_VR (by dsimp [P]; linarith [sq_nonneg (|u| + R)])
      (by positivity) hVR0)),
    hdxx_le.trans (master_bd _ (by positivity) ((show v₀⁻¹ ^ 2 * (|u| + R) ^ 2 + v₀⁻¹ ≤
      (v₀⁻¹ ^ 2 + v₀⁻¹) * (1 + (|u| + R) ^ 2) by nlinarith [sq_nonneg v₀⁻¹, sq_nonneg (|u| + R)]).trans
        (mul_le_mul hv2_VR (by dsimp [P]; linarith [abs_nonneg u]) (by positivity) hVR0))),
    ((abs_sub _ _).trans (by rw [abs_mul]; exact (add_le_add hdxx_le
      (mul_le_mul hx hdx_le (abs_nonneg _) hR0)).trans_eq (by ring))).trans
      (master_bd _ (by positivity) (ouD_p v₀⁻¹ R (|u| + R) hinv_v0 hR0 (by positivity)))⟩
@[fun_prop]
private lemma m_ouK (t x : ℝ) : Measurable (ouKernel t x) := by unfold ouKernel; fun_prop
@[fun_prop]
private lemma m_ouKDx (t x : ℝ) : Measurable (ouKernelDx t x) := by unfold ouKernelDx ouKernel; fun_prop
@[fun_prop]
private lemma m_ouKDxx (t x : ℝ) : Measurable (ouKernelDxx t x) := by unfold ouKernelDxx ouKernel; fun_prop
private lemma i_ouK {M C₀ : ℝ} (hM0 : 0 ≤ M) {f k : ℝ → ℝ}
    (hm : Measurable f) (hk : Measurable k) (hbd : ∀ u, |f u| ≤ M) (hkbd : ∀ u, |k u| ≤ C₀ * ouEnv u) :
    Integrable (fun u => f u * k u) volume := by
  refine (int_poly_expq.const_mul (M * C₀)).mono' (hm.mul hk).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul]; exact (mul_le_mul (hbd u) (hkbd u) (abs_nonneg _) hM0).trans_eq (by ring)
/-- First spatial derivative of `ouFlow t f`. -/
noncomputable def ouFlowDeriv1 (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u, f u * ouKernelDx t x u
/-- Second spatial derivative of `ouFlow t f`. -/
noncomputable def ouFlowDeriv2 (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u, f u * ouKernelDxx t x u
private lemma ouF_hd {f : ℝ → ℝ} (hm : Measurable f) {M : ℝ} (hbd : ∀ u, |f u| ≤ M)
    {x : ℝ} {k k' : ℝ → ℝ → ℝ} (hkm : ∀ x', Measurable (k x')) (hk'm : Measurable (k' x)) (C₀ : ℝ)
    (hk'bd : ∀ x' u, |x'| ≤ |x| + 1 → |k' x' u| ≤ C₀ * ouEnv u)
    (hdiff : ∀ u x', HasDerivAt (fun x'' => k x'' u) (k' x' u) x') (hk_base : ∀ u, |k x u| ≤ C₀ * ouEnv u) :
    HasDerivAt (fun x' => ∫ u, f u * k x' u) (∫ u, f u * k' x u) x := by
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hbd 0)
  have hdom : ∀ᵐ u ∂volume, ∀ x' ∈ Metric.ball x 1, ‖f u * k' x' u‖ ≤ M * C₀ * ouEnv u :=
    ae_of_all _ fun u x' hx' => by
      have hx'R : |x'| ≤ |x| + 1 := by
        have h1 : |x' - x| < 1 := (by simpa [Real.dist_eq] using hx')
        linarith [abs_add_le (x' - x) x, show |x' - x + x| = |x'| by simp]
      rw [Real.norm_eq_abs, abs_mul]; exact (mul_le_mul (hbd u) (hk'bd x' u hx'R) (abs_nonneg _) hM0).trans_eq (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun x' => (hm.mul (hkm x')).aestronglyMeasurable) (i_ouK hM0 hm (hkm x) hbd hk_base)
    (hm.mul hk'm).aestronglyMeasurable hdom (int_poly_expq.const_mul (M * C₀))
    (ae_of_all _ fun u x' _ => (hdiff u x').const_mul (f u))).2
/-- Differentiability of `ouFlow t f` with respect to `x` for `t > 0`. -/
lemma hasDerivAt_ouFlow_x {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hm : Measurable f) (M : ℝ) (hbd : ∀ u, |f u| ≤ M) (x : ℝ) :
    HasDerivAt (ouFlow t f) (ouFlowDeriv1 t f x) x := by
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hbd 0)
  have hd := ouF_hd hm hbd (m_ouK t) (m_ouKDx t x) (ouDC t (|x| + 1)) (fun _ _ h => (ouK_dom ht le_rfl h).2.1)
    (fun u x' => hasDerivAt_ouKernel_x ht x' u)
    (fun u => (ouK_dom ht le_rfl (by linarith : |x| ≤ |x| + 1)).1)
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun x' =>
    ouFlow_eq_kernel ht hm M 0 (fun u => (hbd u).trans (by rw [pow_zero]; nlinarith [hM0])) x')
/-- Second spatial differentiability `HasDerivAt (ouFlowDeriv1 t f) (ouFlowDeriv2 t f x) x`. -/
lemma hasDerivAt_ouFlowDeriv1_x {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hm : Measurable f)
    (M : ℝ) (hbd : ∀ u, |f u| ≤ M) (x : ℝ) : HasDerivAt (ouFlowDeriv1 t f) (ouFlowDeriv2 t f x) x :=
  ouF_hd hm hbd (m_ouKDx t) (m_ouKDxx t x) (ouDC t (|x| + 1)) (fun _ _ h => (ouK_dom ht le_rfl h).2.2.1)
    (fun u x' => hasDerivAt_ouKernelDx_x ht x' u) (fun u => (ouK_dom ht le_rfl (by linarith : |x| ≤ |x| + 1)).2.1)
/-- **1D OU Heat Equation:** `∂_t (ouFlow t f x) = ∂_{xx} (ouFlow t f x) - x ∂_x (ouFlow t f x)` (`t > 0`). -/
theorem ouFlow_heat_pde {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hm : Measurable f) (M : ℝ) (hbd : ∀ u, |f u| ≤ M) (x : ℝ) :
    HasDerivAt (fun s => ouFlow s f x) (ouFlowDeriv2 t f x - x * ouFlowDeriv1 t f x) t := by
  let t₀ := t / 2; have ht₀ : 0 < t₀ := by dsimp [t₀]; linarith
  let R := |x| + 1; have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hbd 0);
  have hball := Metric.ball_mem_nhds t (show 0 < t / 4 by linarith)
  have hs_pos : ∀ {s}, s ∈ Metric.ball t (t / 4) → t₀ ≤ s := fun {s} hs => by
    dsimp [t₀]; linarith [(abs_lt.1 (by simpa [Real.dist_eq] using hs : |s - t| < t / 4)).1]
  have hxR : |x| ≤ R := (by dsimp [R]; linarith); have htle : t₀ ≤ t := (by dsimp [t₀]; linarith)
  have hint_dx := i_ouK hM0 hm (m_ouKDx t x) hbd fun u => (ouK_dom ht₀ htle hxR).2.1
  have hint_dxx := i_ouK hM0 hm (m_ouKDxx t x) hbd fun u => (ouK_dom ht₀ htle hxR).2.2.1
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s u => f u * ouKernel s x u) (F' :=
    fun s u => f u * (ouKernelDxx s x u - x * ouKernelDx s x u)) hball
    (Eventually.of_forall fun s => (hm.mul (m_ouK s x)).aestronglyMeasurable) (i_ouK hM0 hm (m_ouK t x) hbd fun u =>
      (ouK_dom ht₀ htle hxR).1)
    (hm.mul ((m_ouKDxx t x).sub (measurable_const.mul (m_ouKDx t x)))).aestronglyMeasurable
    (ae_of_all _ fun u s hs => by
      rw [Real.norm_eq_abs, abs_mul];
      exact (mul_le_mul (hbd u) (ouK_dom ht₀ (hs_pos hs) hxR).2.2.2 (abs_nonneg _) hM0).trans_eq (by ring))
    (int_poly_expq.const_mul (M * ouDC t₀ R)) (ae_of_all _ fun u s hs =>
      (hasDerivAt_ouKernel_t (lt_of_lt_of_le ht₀ (hs_pos hs)) x u).const_mul (f u))).2
  rw [show ∫ u, f u * (ouKernelDxx t x u - x * ouKernelDx t x u) = ouFlowDeriv2 t f x - x * ouFlowDeriv1 t f x from by
    rw [show (fun u => f u * (ouKernelDxx t x u - x * ouKernelDx t x u)) = fun u => f u * ouKernelDxx t x u - x *
      (f u * ouKernelDx t x u) from funext fun u => by
        ring, integral_sub hint_dxx (hint_dx.const_mul x), integral_const_mul]; rfl] at hd
  exact hd.congr_of_eventuallyEq (eventually_of_mem hball fun s hs =>
    ouFlow_eq_kernel (lt_of_lt_of_le ht₀ (hs_pos hs)) hm M 0 (fun u => (hbd u).trans (by
      rw [pow_zero]; nlinarith [hM0])) x)
/-- Uniform-in-`x` bound on `|ouFlowDeriv1 t f x|` for `t > 0` and `|f u| ≤ M`. -/
lemma abs_ouFlowDeriv1_le {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hm : Measurable f) (M : ℝ) (hbd : ∀ u, |f u| ≤ M) (x : ℝ) :
    |ouFlowDeriv1 t f x| ≤ M * (Real.exp (-t) / √(1 - Real.exp (-2 * t))) * ∫ z, |z| ∂stdGaussian := by
  let e := Real.exp (-t); let v := 1 - Real.exp (-2 * t); let s := √v
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hbd 0); have hvpos : 0 < v := one_sub_exp_pos ht;
  have hspos : 0 < s := Real.sqrt_pos.2 hvpos
  have hint_dx := i_ouK hM0 hm (by unfold ouKernelDx ouKernel; fun_prop) hbd fun u => (ouK_dom ht le_rfl (by
    linarith : |x| ≤ |x| + 1)).2.1
  have hker_abs : ∫ u, |u - e * x| * ouKernel t x u = s * ∫ z, |z| ∂stdGaussian := by
    have hlin : ∀ u, |(|u - e * x|)| ≤ (1 + |x|) * (1 + |u| ^ 1) := fun u => by
      have ha1 := Real.exp_le_one_iff.2 (show -t ≤ 0 by linarith); rw [abs_abs, pow_one];
      exact (abs_sub u _).trans (by
        rw [abs_mul, abs_of_nonneg (Real.exp_pos (-t)).le]; nlinarith [abs_nonneg x, abs_nonneg u])
    refine (ouFlow_eq_kernel ht (by fun_prop : Measurable fun u => |u - e * x|) (1 + |x|) 1 hlin x).symm.trans ?_
    unfold ouFlow; dsimp [e, v, s];
    rw [show (fun z : ℝ => |(Real.exp (-t) * x + √(1 - Real.exp (-2 * t)) * z) - Real.exp (-t) * x|) = fun z => √(1 -
      Real.exp (-2 * t)) * |z| from funext fun z => by
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hspos.le], integral_const_mul]
  have hdx_abs : ∀ u, |ouKernelDx t x u| = (e / v) * (|u - e * x| * ouKernel t x u) := fun u => by
    have hker0 : 0 ≤ ouKernel t x u := (by unfold ouKernel; positivity); unfold ouKernelDx; dsimp [e, v];
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg hvpos.le, abs_of_nonneg hker0]; ring
  have hint_sub : Integrable (fun u => |u - e * x| * ouKernel t x u) volume := by
    have hint1 := (i_ouK zero_le_one measurable_const (by unfold ouKernelDx ouKernel; fun_prop) (fun _ => by
      rw [abs_one]) fun u => (ouK_dom ht le_rfl (by linarith : |x| ≤ |x| + 1)).2.1).congr (ae_of_all _ fun u =>
      one_mul _)
    refine (hint1.abs.const_mul (v * e⁻¹)).congr (ae_of_all _ fun u => ?_); dsimp only; rw [hdx_abs u]; dsimp [e, v]
    have hv' : 1 - Real.exp (-(2 * t)) ≠ 0 := (by rw [← neg_mul]; exact (one_sub_exp_pos ht).ne')
    field_simp [hv', (Real.exp_pos (-t)).ne']
  have hle_int : |ouFlowDeriv1 t f x| ≤ M * (e / v) * (s * ∫ z, |z| ∂stdGaussian) := by
    rw [← hker_abs, ← integral_const_mul]
    exact (Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans (integral_mono
      hint_dx.norm (hint_sub.const_mul _) fun u => by
        rw [Real.norm_eq_abs, abs_mul, hdx_abs u];
        exact (mul_le_mul_of_nonneg_right (hbd u) (by unfold ouKernel; positivity)).trans_eq (by ring)))
  refine hle_int.trans_eq ?_; have hs2 : v = s * s := (Real.mul_self_sqrt hvpos.le).symm
  rw [show M * (e / v) * (s * ∫ z, |z| ∂stdGaussian) = M * (e * (s / v)) * ∫ z, |z| ∂stdGaussian by
    ring, hs2, show s / (s * s) = 1 / s by field_simp [hspos.ne']]; dsimp [e, s]; ring
/-- Uniform-in-`x` bound on `|ouFlowDeriv2 t f x|` for `t > 0` and `|f u| ≤ M`. -/
lemma abs_ouFlowDeriv2_le {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hm : Measurable f) (M : ℝ) (hbd : ∀ u, |f u| ≤ M)
    (x : ℝ) : |ouFlowDeriv2 t f x| ≤ M * (2 * Real.exp (-2 * t) / (1 - Real.exp (-2 * t))) := by
  let e := Real.exp (-t); let e2 := Real.exp (-2 * t); let v := 1 - e2; let K := ouKernel t x; let K2 := ouKernelDxx t x
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hbd 0); have hvpos : 0 < v := one_sub_exp_pos ht
  have hxR : |x| ≤ |x| + 1 := (by linarith)
  have ha2 : e ^ 2 = e2 := (by dsimp [e, e2]; rw [← Real.exp_nat_mul]; congr 1; ring)
  have hint_dxx := i_ouK hM0 hm (m_ouKDxx t x) hbd fun u => (ouK_dom ht le_rfl hxR).2.2.1
  have hker1 : ∫ u, K u = 1 := by
    simpa [ouFlow, K] using (ouFlow_eq_kernel ht (measurable_const : Measurable fun _ : ℝ => (1 : ℝ)) 1 0
      (fun _ => by rw [pow_zero]; norm_num) x).symm
  have hker2 : ∫ u, (u - e * x) ^ 2 * K u = v := by
    have hlin : ∀ u, |(u - e * x) ^ 2| ≤ 2 * (1 + x ^ 2) * (1 + |u| ^ 2) := fun u => by
      have ha1 := Real.exp_le_one_iff.2 (show -t ≤ 0 by linarith)
      have hsq1 : e ^ 2 ≤ 1 := (by nlinarith [Real.exp_pos (-t)])
      rw [abs_of_nonneg (sq_nonneg _), sq_abs]; nlinarith [sq_nonneg (u + e * x), sq_nonneg u, sq_nonneg x]
    have heq := ouFlow_eq_kernel ht (by fun_prop : Measurable fun u => (u - e * x) ^ 2) (2 * (1 + x ^ 2)) 2 hlin x
    unfold ouFlow at heq; dsimp [e, v, e2, K] at heq ⊢
    rw [show (fun z : ℝ => ((Real.exp (-t) * x + √(1 - Real.exp (-2 * t)) * z) - Real.exp (-t) * x) ^ 2) =
        fun z => (1 - Real.exp (-2 * t)) * z ^ 2 from funext fun z => by
          rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt (one_sub_exp_pos ht).le],
      integral_const_mul, integral_stdGaussian_sq, mul_one] at heq; exact heq.symm
  have hk : Integrable K volume := (i_ouK zero_le_one measurable_const (m_ouK t x) (fun _ => by rw [abs_one])
    fun u => (ouK_dom ht le_rfl hxR).1).congr (ae_of_all _ fun u => one_mul _)
  have hk2 : Integrable K2 volume := (i_ouK zero_le_one measurable_const (m_ouKDxx t x) (fun _ => by rw [abs_one])
    fun u => (ouK_dom ht le_rfl hxR).2.2.1).congr (ae_of_all _ fun u => one_mul _)
  have hsq : Integrable (fun u => (u - e * x) ^ 2 * K u) volume := by
    have hpt : (fun u => v ^ 2 / e2 * (K2 u + e2 / v * K u)) = fun u => (u - e * x) ^ 2 * K u := funext fun u => by
      dsimp only [K2, K]; unfold ouKernelDxx
      change (v ^ 2 / e2) * (((e * (u - e * x) / v) ^ 2 - e2 / v) * ouKernel t x u +
        e2 / v * ouKernel t x u) = (u - e * x) ^ 2 * ouKernel t x u
      dsimp [v]; rw [div_pow, mul_pow, ha2]
      field_simp [show (1 - e2) ≠ 0 from hvpos.ne', show e2 ≠ 0 from (Real.exp_pos _).ne']; ring
    exact ((hk2.add (hk.const_mul (e2 / v))).const_mul (v ^ 2 / e2)).congr (ae_of_all _ fun u => congrFun hpt u)
  let dom : ℝ → ℝ := fun u => M * ((e2 / v ^ 2) * ((u - e * x) ^ 2 * K u) + (e2 / v) * K u)
  have hle : |ouFlowDeriv2 t f x| ≤ ∫ u, dom u :=
    (Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans
    (integral_mono hint_dxx.norm (((hsq.const_mul _).add (hk.const_mul _)).const_mul M) fun u => by
      have hk0 : 0 ≤ K u := (by unfold K ouKernel; positivity); rw [Real.norm_eq_abs, abs_mul]
      have hd : |K2 u| ≤ (e2 / v ^ 2) * (u - e * x) ^ 2 * K u + (e2 / v) * K u := by
        have hk0' : 0 ≤ ouKernel t x u := hk0
        dsimp only [K2, K]; unfold ouKernelDxx; dsimp [e, e2, v]; rw [abs_mul, abs_of_nonneg hk0']
        have h1 := abs_sub ((Real.exp (-t) * (u - Real.exp (-t) * x) / (1 - Real.exp (-2 * t))) ^ 2)
          (Real.exp (-2 * t) / (1 - Real.exp (-2 * t)))
        rw [abs_sq, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hvpos.le), div_pow, mul_pow, ha2] at h1
        rw [show (Real.exp (-t) * (u - Real.exp (-t) * x) / (1 - Real.exp (-2 * t))) ^ 2 -
            Real.exp (-2 * t) / (1 - Real.exp (-2 * t)) = Real.exp (-2 * t) * (u - Real.exp (-t) * x) ^ 2 /
            (1 - Real.exp (-2 * t)) ^ 2 - Real.exp (-2 * t) / (1 - Real.exp (-2 * t)) by rw [div_pow, mul_pow, ha2]]
        exact (mul_le_mul_of_nonneg_right h1 hk0').trans_eq (by ring)
      exact (mul_le_mul (hbd u) hd (abs_nonneg _) hM0).trans_eq (by dsimp [dom]; ring)))
  refine hle.trans_eq ?_; dsimp [dom]; rw [integral_const_mul, integral_add (hsq.const_mul _) (hk.const_mul _),
    integral_const_mul, integral_const_mul, hker2, hker1]; dsimp [e2, v]; field_simp [hvpos.ne']; ring
/-- Borell heat-flow energy functional `Ψ(t) = 𝔼_{(X,Y) ∼ G_ρ}[Λ_ρ(P_t f(X), P_t g(Y))]`. -/
noncomputable def borellEnergy (ρ : ℝ) (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ p, gaussianQuadrant ρ (ouFlow t f p.1) (ouFlow t g p.2) ∂(correlatedGaussian ρ)
private lemma iso_ge_Icc {δ u : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1 / 2) (hu0 : δ ≤ u) (hu1 : u ≤ 1 - δ) :
    gaussianIsoProfile δ ≤ gaussianIsoProfile u := by
  have hδlt : δ < 1 := (by linarith); have h1δ0 : 0 < 1 - δ := (by linarith)
  have hu_pos : 0 < u := lt_of_lt_of_le hδ0 hu0; have hu_lt : u < 1 := lt_of_le_of_lt hu1 (by linarith)
  have hδ_pair : 0 < δ ∧ δ < 1 := ⟨hδ0, hδlt⟩; have hu_pair : 0 < u ∧ u < 1 := ⟨hu_pos, hu_lt⟩
  simp only [gaussianIsoProfile, hδ_pair, hu_pair, and_self, ↓reduceIte, stdGaussianPDF_eq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have hlo : stdGaussianQuantile δ ≤ stdGaussianQuantile u := by
    rcases eq_or_lt_of_le hu0 with rfl | hlt; { exact le_rfl }
    { exact (strictMonoOn_stdGaussianQuantile ⟨hδ0, hδlt⟩ ⟨hu_pos, hu_lt⟩ hlt).le }
  have hhi : stdGaussianQuantile u ≤ stdGaussianQuantile (1 - δ) := by
    rcases eq_or_lt_of_le hu1 with rfl | hlt
    { exact le_rfl }; { exact (strictMonoOn_stdGaussianQuantile ⟨hu_pos, hu_lt⟩ ⟨h1δ0, by linarith⟩ hlt).le }
  rw [stdGaussianQuantile_one_sub hδ0 hδlt] at hhi
  have hsq : stdGaussianQuantile u ^ 2 ≤ stdGaussianQuantile δ ^ 2 := (by simpa using sq_le_sq' (by linarith) hhi)
  linarith
private lemma cont_gq_comp {α : Type*} [TopologicalSpace α]
    {u : α → ℝ} (hc : Continuous u) (hu : ∀ x, 0 < u x ∧ u x < 1) :
    Continuous (fun x => stdGaussianQuantile (u x)) :=
  continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_stdGaussianQuantile (hu x).1 (hu x).2).continuousAt.comp hc.continuousAt
private lemma cont_iso_comp {α : Type*} [TopologicalSpace α]
    {u : α → ℝ} (hc : Continuous u) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) :
    Continuous (fun x => gaussianIsoProfile (u x)) := continuousOn_gaussianIsoProfile.comp_continuous hc fun x => hu x
private lemma cont_qd1_comp {α : Type*} [TopologicalSpace α] (ρ : ℝ)
    {u v : α → ℝ} (hu_c : Continuous u) (hv_c : Continuous v)
    (hu : ∀ x, 0 < u x ∧ u x < 1) (hv : ∀ x, 0 < v x ∧ v x < 1) :
    Continuous (fun x => qDeriv1 ρ (u x) (v x)) := by
  unfold qDeriv1
  exact continuous_stdGaussianCDF.comp (((cont_gq_comp hv_c hv).sub ((cont_gq_comp hu_c hu).const_mul ρ)).div_const _)
private lemma cont_bivQ {α : Type*} [TopologicalSpace α] (ρ : ℝ)
    {u v : α → ℝ} (hu_c : Continuous u) (hv_c : Continuous v)
    (hu : ∀ x, 0 < u x ∧ u x < 1) (hv : ∀ x, 0 < v x ∧ v x < 1) :
    Continuous (fun x => bivQ ρ (u x) (v x)) := by
  unfold bivQ bivariateGaussianPDF; have hqu := cont_gq_comp hu_c hu
  have hqv := cont_gq_comp hv_c hv; exact continuous_const.mul (Real.continuous_exp.comp
    ((((hqu.pow 2).sub ((hqu.const_mul (2 * ρ)).mul hqv) |>.add (hqv.pow 2)).neg).div_const _))
private lemma meas_gq_comp {α : Type*} [MeasurableSpace α]
    {ρ : ℝ} (hρ : |ρ| < 1) {a b : α → ℝ} (ha_m : Measurable a) (hb_m : Measurable b)
    (ha01 : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (hb01 : ∀ x, 0 ≤ b x ∧ b x ≤ 1) :
    Measurable fun x => gaussianQuadrant ρ (a x) (b x) :=
  (continuousOn_gaussianQuadrant hρ).domRestrict.measurable.comp
    ((ha_m.prodMk hb_m).codRestrict (s := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) fun x => ⟨ha01 x, hb01 x⟩)
private lemma hd_gq_c {ρ a' b' t : ℝ} (hρ : |ρ| < 1) {a b : ℝ → ℝ}
    (ha0 : 0 < a t) (ha1 : a t < 1) (hb0 : 0 < b t) (hb1 : b t < 1) (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => gaussianQuadrant ρ (a s) (b s))
      (qDeriv1 ρ (a t) (b t) * a' + qDeriv2 ρ (a t) (b t) * b') t := by
  have hqa := (hasDerivAt_stdGaussianQuantile ha0 ha1).comp t ha
  have hqb := (hasDerivAt_stdGaussianQuantile hb0 hb1).comp t hb; have hev : ∀ᶠ s in 𝓝 t,
      gaussianQuadrant ρ (a s) (b s) = corrOrthant ρ (stdGaussianQuantile (a s)) (stdGaussianQuantile (b s)) := by
    filter_upwards [ha.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ⟨ha0, ha1⟩),
      hb.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ⟨hb0, hb1⟩)] with s hsa hsb
    exact gaussianQuadrant_eq_corrOrthant hsa.1 hsa.2 hsb.1 hsb.2
  convert (hasDerivAt_corrOrthant_comp hρ hqa hqb).congr_of_eventuallyEq hev using 1
  unfold qDeriv2 qDeriv1 qIntegrand; dsimp only [Function.comp_def]
  field_simp [stdGaussianPDF_ne_zero (stdGaussianQuantile (a t)), stdGaussianPDF_ne_zero (stdGaussianQuantile (b t))]
private noncomputable def qHTerm (ρ a b da db : ℝ) : ℝ :=
  (-ρ * bivQ ρ a b / gaussianIsoProfile a ^ 2) * da ^ 2 +
    ρ * (bivQ ρ a b / (gaussianIsoProfile a * gaussianIsoProfile b)) * (da * db)
private noncomputable def ouC1 (t : ℝ) : ℝ := (Real.exp (-t) / √(1 - Real.exp (-2 * t))) * ∫ z, |z| ∂stdGaussian
private noncomputable def ouC2 (t : ℝ) : ℝ := 2 * Real.exp (-2 * t) / (1 - Real.exp (-2 * t))
private lemma ouC1_nonneg (t : ℝ) : 0 ≤ ouC1 t := by
  unfold ouC1; exact mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)
private lemma ouC2_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ ouC2 t := by have hv := one_sub_exp_pos ht; unfold ouC2; positivity
private lemma qH_abs_le {ρ δ a b da db C₁ : ℝ} (hρ : |ρ| < 1) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (ha : δ ≤ a ∧ a ≤ 1 - δ) (hb : δ ≤ b ∧ b ≤ 1 - δ)
    (hda : |da| ≤ C₁) (hdb : |db| ≤ C₁) (hC₁ : 0 ≤ C₁) : |qHTerm ρ a b da db| ≤
      ((2 * Real.pi * √(1 - ρ ^ 2))⁻¹ / gaussianIsoProfile δ ^ 2) * (C₁ ^ 2 + C₁ ^ 2) := by
  have hIδ := gaussianIsoProfile_pos hδ0 (by linarith); have h1ρ := one_sub_sq_pos_of_abs_lt_one hρ
  let Bq : ℝ := (2 * Real.pi * √(1 - ρ ^ 2))⁻¹; let D := Bq / gaussianIsoProfile δ ^ 2
  have hbiv_bd : bivQ ρ a b ≤ Bq := by
    unfold bivQ bivariateGaussianPDF
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))) (by
      positivity)).trans_eq (mul_one _)
    have : ρ ^ 2 ≤ 1 := (by have := abs_lt.1 hρ; nlinarith)
    nlinarith [sq_nonneg (stdGaussianQuantile a - ρ * stdGaussianQuantile b), sq_nonneg (stdGaussianQuantile b)]
  have hbiv0 : 0 ≤ bivQ ρ a b := bivariateGaussianPDF_nonneg _ _; have hIa := iso_ge_Icc hδ0 hδ1 ha.1 ha.2
  have hIb := iso_ge_Icc hδ0 hδ1 hb.1 hb.2; have hdivA : |bivQ ρ a b / gaussianIsoProfile a ^ 2| ≤ D := by
    rw [abs_div, abs_of_nonneg hbiv0, abs_of_nonneg (sq_nonneg _)]
    exact div_le_div₀ (by positivity) hbiv_bd (sq_pos_of_pos hIδ) (sq_le_sq' (by linarith) hIa)
  have hdivAB : |bivQ ρ a b / (gaussianIsoProfile a * gaussianIsoProfile b)| ≤ D := by
    rw [abs_div, abs_of_nonneg hbiv0,
      abs_of_nonneg (mul_nonneg (gaussianIsoProfile_nonneg _) (gaussianIsoProfile_nonneg _))]
    dsimp [D]; rw [sq]; exact div_le_div₀ (by positivity) hbiv_bd (mul_pos hIδ hIδ)
      (mul_le_mul hIa hIb hIδ.le (gaussianIsoProfile_nonneg _))
  have ht1 : |(-ρ * bivQ ρ a b / gaussianIsoProfile a ^ 2) * da ^ 2| ≤ D * C₁ ^ 2 := by
    rw [show -ρ * bivQ ρ a b / gaussianIsoProfile a ^ 2 = (-ρ) * (bivQ ρ a b / gaussianIsoProfile a ^ 2) by ring,
      abs_mul, abs_mul, abs_neg, abs_pow]
    exact mul_le_mul (by simpa using mul_le_mul hρ.le hdivA (abs_nonneg _) zero_le_one)
      (sq_le_sq' (by linarith [hda, abs_nonneg da]) hda) (sq_nonneg _) (by positivity)
  have ht2 : |ρ * (bivQ ρ a b / (gaussianIsoProfile a * gaussianIsoProfile b)) * (da * db)| ≤ D * C₁ ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul]
    exact (mul_le_mul (by simpa using mul_le_mul hρ.le hdivAB (abs_nonneg _) zero_le_one)
      (mul_le_mul hda hdb (abs_nonneg _) hC₁) (by positivity) (by positivity)).trans_eq (by ring)
  unfold qHTerm; exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by dsimp [D, Bq]; ring))
private lemma qH_cont {α : Type*} [TopologicalSpace α] {ρ : ℝ}
    {a b da db : α → ℝ} (ha_c : Continuous a) (hb_c : Continuous b)
    (hda_c : Continuous da) (hdb_c : Continuous db) (ha : ∀ x, 0 < a x ∧ a x < 1) (hb : ∀ x, 0 < b x ∧ b x < 1) :
    Continuous fun x => qHTerm ρ (a x) (b x) (da x) (db x) := by
  have hbiv_c := cont_bivQ ρ ha_c hb_c ha hb; have hIa_c := cont_iso_comp ha_c fun x => ⟨(ha x).1.le, (ha x).2.le⟩
  have hIb_c := cont_iso_comp hb_c fun x => ⟨(hb x).1.le, (hb x).2.le⟩
  have hIa_ne : ∀ x, gaussianIsoProfile (a x) ^ 2 ≠ 0 :=
    fun x => pow_ne_zero 2 (gaussianIsoProfile_pos (ha x).1 (ha x).2).ne'
  have hIab_ne : ∀ x, gaussianIsoProfile (a x) * gaussianIsoProfile (b x) ≠ 0 :=
    fun x => mul_ne_zero (gaussianIsoProfile_pos (ha x).1 (ha x).2).ne' (gaussianIsoProfile_pos (hb x).1 (hb x).2).ne'
  exact ((((hbiv_c.const_mul (-ρ)).div (hIa_c.pow 2) hIa_ne).mul (hda_c.pow 2)).add
    (((hbiv_c.div (hIa_c.mul hIb_c) hIab_ne).const_mul ρ).mul (hda_c.mul hdb_c)))
private lemma abs_qDeriv1_le (ρ a b : ℝ) : |qDeriv1 ρ a b| ≤ 1 :=
  abs_le.2 ⟨by linarith [(qDeriv1_mem_Ioo ρ a b).1], by linarith [(qDeriv1_mem_Ioo ρ a b).2]⟩
private lemma abs_qDeriv2_le (ρ a b : ℝ) : |qDeriv2 ρ a b| ≤ 1 :=
  abs_le.2 ⟨by linarith [(qDeriv2_mem_Ioo ρ a b).1], by linarith [(qDeriv2_mem_Ioo ρ a b).2]⟩
private lemma int_gq_Icc {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {ρ : ℝ} (hρ : |ρ| < 1) {u v : α → ℝ}
    (hu_m : Measurable u) (hv_m : Measurable v) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) :
    Integrable (fun x => gaussianQuadrant ρ (u x) (v x)) μ :=
  iI01 (meas_gq_comp hρ hu_m hv_m hu hv) fun x =>
    ⟨gaussianQuadrant_nonneg ρ (hu x).1 (hv x).1, (gaussianQuadrant_le_left (hu x).1 (hu x).2 (hv x).1).trans (hu x).2⟩
private lemma int_gau_Icc {f : ℝ → ℝ} (hf_m : Measurable f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∫ x, f x ∂stdGaussian ∈ Set.Icc (0 : ℝ) 1 := int_I01_m hf_m hf01
private lemma corr_swap_int {ρ : ℝ} (hρ : |ρ| < 1)
    {F : ℝ × ℝ → ℝ} (hFm : AEStronglyMeasurable F (correlatedGaussian ρ)) :
    ∫ p, F p.swap ∂(correlatedGaussian ρ) = ∫ p, F p ∂(correlatedGaussian ρ) := by
  have hFm' : AEStronglyMeasurable F ((correlatedGaussian ρ).map Prod.swap) := (by rwa [correlatedGaussian_map_swap hρ])
  have heq := integral_map measurable_swap.aemeasurable hFm'; rw [correlatedGaussian_map_swap hρ] at heq; exact heq.symm
private lemma ouFlow_reg {t δ : ℝ} (ht : 0 < t) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {f : ℝ → ℝ} (hf : Continuous f) (hfbd : ∀ u, δ ≤ f u ∧ f u ≤ 1 - δ) :
    (∀ u, |f u| ≤ 1) ∧ (∀ u, 0 ≤ f u ∧ f u ≤ 1) ∧
    (∀ x, δ ≤ ouFlow t f x ∧ ouFlow t f x ≤ 1 - δ) ∧ (∀ x, 0 < ouFlow t f x ∧ ouFlow t f x < 1) ∧
    (∀ x, HasDerivAt (ouFlow t f) (ouFlowDeriv1 t f x) x) ∧
    (∀ x, HasDerivAt (ouFlowDeriv1 t f) (ouFlowDeriv2 t f x) x) ∧
    Continuous (ouFlow t f) ∧ Continuous (ouFlowDeriv1 t f) ∧ Measurable (ouFlowDeriv2 t f) ∧
    (∀ x, |ouFlowDeriv1 t f x| ≤ ouC1 t) ∧ (∀ x, |ouFlowDeriv2 t f x| ≤ ouC2 t) := by
  have hf_abs : ∀ u, |f u| ≤ 1 := fun u => abs_le.2 ⟨by linarith [(hfbd u).1], by linarith [(hfbd u).2]⟩
  have hf01 : ∀ u, 0 ≤ f u ∧ f u ≤ 1 := fun u => ⟨by linarith [(hfbd u).1], by linarith [(hfbd u).2]⟩
  have hbd : ∀ x, δ ≤ ouFlow t f x ∧ ouFlow t f x ≤ 1 - δ := fun x => ouFlow_mem_Icc hf.measurable hfbd x
  have hIoo : ∀ x, 0 < ouFlow t f x ∧ ouFlow t f x < 1 := fun x =>
    ⟨lt_of_lt_of_le hδ0 (hbd x).1, lt_of_le_of_lt (hbd x).2 (by linarith)⟩
  have hd1 := fun x => hasDerivAt_ouFlow_x ht hf.measurable 1 hf_abs x
  have hd2 := fun x => hasDerivAt_ouFlowDeriv1_x ht hf.measurable 1 hf_abs x
  refine ⟨hf_abs, hf01, hbd, hIoo, hd1, hd2, continuous_iff_continuousAt.2 fun x => (hd1 x).continuousAt,
    continuous_iff_continuousAt.2 fun x => (hd2 x).continuousAt, meas_deriv hd2,
    fun x => by simpa [ouC1] using abs_ouFlowDeriv1_le ht hf.measurable 1 hf_abs x,
    fun x => by simpa [ouC2] using abs_ouFlowDeriv2_le ht hf.measurable 1 hf_abs x⟩
private lemma int_qH_ou {ρ δ t₀ t : ℝ} (hρ : |ρ| < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfbd : ∀ u, δ ≤ f u ∧ f u ≤ 1 - δ) (hgbd : ∀ u, δ ≤ g u ∧ g u ≤ 1 - δ)
    (hf_abs : ∀ u, |f u| ≤ 1) (hg_abs : ∀ u, |g u| ≤ 1) :
    Integrable (fun p : ℝ × ℝ => qHTerm ρ (ouFlow t f p.1) (ouFlow t g p.2)
      (ouFlowDeriv1 t f p.1) (ouFlowDeriv1 t g p.2)) (correlatedGaussian ρ) := by
  have htpos : 0 < t := lt_of_lt_of_le ht₀ ht
  obtain ⟨_, _, hF_bd, hF_Ioo, _, _, hF_c, hF'_c, _, _, _⟩ := ouFlow_reg htpos hδ0 hδ1 hf hfbd
  obtain ⟨_, _, hG_bd, hG_Ioo, _, _, hG_c, hG'_c, _, _, _⟩ := ouFlow_reg htpos hδ0 hδ1 hg hgbd
  have h1c := qH_cont (ρ := ρ) (hF_c.comp continuous_fst) (hG_c.comp continuous_snd)
    (hF'_c.comp continuous_fst) (hG'_c.comp continuous_snd) (fun p => hF_Ioo p.1) (fun p => hG_Ioo p.2)
  have hvs : 1 - Real.exp (-2 * t₀) ≤ 1 - Real.exp (-2 * t) := by
    linarith [Real.exp_le_exp.2 (show -2 * t ≤ -2 * t₀ by linarith)]
  have hc1s : ouC1 t ≤ ouC1 t₀ := by
    unfold ouC1; exact mul_le_mul_of_nonneg_right (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith))
      (Real.sqrt_pos.2 (one_sub_exp_pos ht₀)) (Real.sqrt_le_sqrt hvs)) (integral_nonneg fun _ => abs_nonneg _)
  have h1f : ∀ x, |ouFlowDeriv1 t f x| ≤ ouC1 t₀ := fun x =>
    le_trans (by simpa only [ouC1, one_mul] using abs_ouFlowDeriv1_le htpos hf.measurable 1 hf_abs x) hc1s
  have h1g : ∀ y, |ouFlowDeriv1 t g y| ≤ ouC1 t₀ := fun y =>
    le_trans (by simpa only [ouC1, one_mul] using abs_ouFlowDeriv1_le htpos hg.measurable 1 hg_abs y) hc1s
  exact Integrable.of_mem_Icc _ _ h1c.measurable.aemeasurable (ae_of_all _ fun p => abs_le.1
    (qH_abs_le hρ hδ0 hδ1 (hF_bd p.1) (hG_bd p.2) (h1f p.1) (h1g p.2) (ouC1_nonneg t₀)))
private lemma borell_ibp {ρ δ t : ℝ} (hρ : |ρ| < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (ht : 0 < t) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfbd : ∀ u, δ ≤ f u ∧ f u ≤ 1 - δ) (hgbd : ∀ u, δ ≤ g u ∧ g u ≤ 1 - δ) :
    let F := ouFlow t f; let G := ouFlow t g; let F' := ouFlowDeriv1 t f; let F'' := ouFlowDeriv2 t f;
    let G' := ouFlowDeriv1 t g
    ∫ p, qDeriv1 ρ (F p.1) (G p.2) * (F'' p.1 - p.1 * F' p.1) ∂(correlatedGaussian ρ) =
      -∫ p, qHTerm ρ (F p.1) (G p.2) (F' p.1) (G' p.2) ∂(correlatedGaussian ρ) := by
  intro F G F' F'' G'; have h1ρ := one_sub_sq_pos_of_abs_lt_one hρ
  obtain ⟨hf_abs, _, hF_bd, hF_Ioo, hF_d, hF'_d, hF_c, hF'_c, hF''_m, hF'_bd, hF''_bd⟩ := ouFlow_reg ht hδ0 hδ1 hf hfbd
  obtain ⟨hg_abs, _, hG_bd, hG_Ioo, hG_d, _, hG_c, hG'_c, _, hG'_bd, _⟩ := ouFlow_reg ht hδ0 hδ1 hg hgbd
  have hC₁ := ouC1_nonneg t; have hC₂ := ouC2_nonneg ht; let Bq := (2 * Real.pi * √(1 - ρ ^ 2))⁻¹
  let D := Bq / gaussianIsoProfile δ ^ 2; let K := D * (ouC1 t ^ 2 + ouC1 t ^ 2) + ouC2 t + ouC1 t
  have hD0 : 0 ≤ D := div_nonneg (inv_nonneg.2 (by positivity)) (sq_nonneg _)
  have hC₁K : ouC1 t ≤ K := (by dsimp [K]; linarith [mul_nonneg hD0 (by positivity : 0 ≤ ouC1 t ^ 2 + ouC1 t ^ 2), hC₂])
  have hK : 0 ≤ K := hC₁.trans hC₁K; let q1 := qDeriv1 ρ; let ϕ := stdGaussianPDF
  have hstein_z : ∀ z : ℝ, ∫ x, q1 (F x) (G (ρ * x + √(1 - ρ ^ 2) * z)) * (F'' x - x * F' x) * ϕ x =
      -∫ x, qHTerm ρ (F x) (G (ρ * x + √(1 - ρ ^ 2) * z)) (F' x) (G' (ρ * x + √(1 - ρ ^ 2) * z)) * ϕ x := fun z => by
    let y : ℝ → ℝ := fun x => ρ * x + √(1 - ρ ^ 2) * z; let h : ℝ → ℝ := fun x => q1 (F x) (G (y x)) * F' x
    let Q : ℝ → ℝ := fun x => qHTerm ρ (F x) (G (y x)) (F' x) (G' (y x))
    let h' : ℝ → ℝ := fun x => Q x + q1 (F x) (G (y x)) * F'' x; have hy_d : ∀ x, HasDerivAt y ρ x := fun x => by
      convert (((hasDerivAt_id' x).const_mul ρ).add_const (√(1 - ρ ^ 2) * z)) using 1; ring
    have hh_d : ∀ x : ℝ, HasDerivAt h (h' x) x := fun x => by
      have hFx := hF_Ioo x; have hGy := hG_Ioo (y x); let α := stdGaussianQuantile (F x)
      let β := stdGaussianQuantile (G (y x))
      have hcdf := (hasDerivAt_stdGaussianCDF ((β - ρ * α) / √(1 - ρ ^ 2))).comp x
        ((((hasDerivAt_stdGaussianQuantile hGy.1 hGy.2).comp x ((hG_d (y x)).comp x (hy_d x))).sub
          (((hasDerivAt_stdGaussianQuantile hFx.1 hFx.2).comp x (hF_d x)).const_mul ρ)).div_const √(1 - ρ ^ 2))
      have hIa : gaussianIsoProfile (F x) = ϕ α := by
        unfold gaussianIsoProfile; split_ifs with hi <;> [rfl; exact absurd hFx hi]
      have hIb : gaussianIsoProfile (G (y x)) = ϕ β := by
        unfold gaussianIsoProfile; split_ifs with hi <;> [rfl; exact absurd hGy hi]
      have hq1_eq : HasDerivAt (fun x' => q1 (F x') (G (y x'))) ((-ρ * bivQ ρ (F x) (G (y x)) /
          gaussianIsoProfile (F x) ^ 2) * F' x + (bivQ ρ (F x) (G (y x)) /
          (gaussianIsoProfile (F x) * gaussianIsoProfile (G (y x)))) * (ρ * G' (y x))) x := by
        refine (by simpa only [Function.comp_def, Pi.sub_apply, q1, qDeriv1, α, β] using hcdf :
          HasDerivAt (fun x' => q1 (F x') (G (y x'))) _ x).congr_deriv ?_
        unfold bivQ; rw [hIa, hIb, ← stdGaussianPDF_cond_div_sqrt_eq hρ α β]; dsimp [ϕ]
        field_simp [stdGaussianPDF_ne_zero _, (Real.sqrt_pos.2 h1ρ).ne']; ring
      refine (hq1_eq.mul (hF'_d x)).congr_deriv ?_; dsimp only [h', Q, q1, qHTerm, F', G']; ring
    have hhx : ∀ x, |h x| ≤ ouC1 t := fun x => by
      dsimp [h]; rw [abs_mul];
      exact (mul_le_mul (abs_qDeriv1_le ρ _ _) (hF'_bd x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hy_c : Continuous y := (by fun_prop); have hQ_bd : ∀ x, |Q x| ≤ D * (ouC1 t ^ 2 + ouC1 t ^ 2) := fun x =>
      qH_abs_le hρ hδ0 hδ1 (hF_bd x) (hG_bd (y x)) (hF'_bd x) (hG'_bd (y x)) hC₁
    have hK_ge : D * (ouC1 t ^ 2 + ouC1 t ^ 2) + ouC2 t ≤ K := (by dsimp [K]; linarith)
    have hst := stdGaussian_stein_identity hh_d K 0 fun x => by
      have hp0 : (1 + |x| ^ 0 : ℝ) = 2 := (by rw [pow_zero]; norm_num)
      have h2' : |q1 (F x) (G (y x)) * F'' x| ≤ ouC2 t := by
        rw [abs_mul];
        exact (mul_le_mul (abs_qDeriv1_le ρ _ _) (hF''_bd x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [hp0];
      exact ⟨(hhx x).trans (by linarith), ((abs_add_le _ _).trans (add_le_add (hQ_bd x) h2')).trans (by linarith)⟩
    have hq1_c := cont_qd1_comp ρ hF_c (hG_c.comp hy_c) hF_Ioo (fun x => hG_Ioo (y x))
    have hQ_c := qH_cont (ρ := ρ) hF_c (hG_c.comp hy_c) hF'_c (hG'_c.comp hy_c) hF_Ioo (fun x => hG_Ioo (y x))
    have hint1 : Integrable (fun x => q1 (F x) (G (y x)) * F'' x * ϕ x) :=
      integrable_mul_stdGaussianPDF_of_poly_bound (hq1_c.measurable.mul hF''_m) (ouC2 t) 0 fun x => by
        rw [pow_zero, abs_mul]; nlinarith [abs_qDeriv1_le ρ (F x) (G (y x)), abs_nonneg (q1 (F x) (G (y x))), hF''_bd x]
    have hint2 : Integrable (fun x => x * h x * ϕ x) := integrable_mul_stdGaussianPDF_of_poly_bound
      (measurable_id.mul (continuous_iff_continuousAt.2 fun x => (hh_d x).continuousAt).measurable) K 1 fun x => by
        rw [pow_one, abs_mul]; nlinarith [abs_nonneg x, hhx x, hC₁K, hK]
    have hintQ : Integrable (fun x => Q x * ϕ x) :=
      integrable_mul_stdGaussianPDF_of_poly_bound hQ_c.measurable K 0 fun x => by
      rw [pow_zero]; linarith [hQ_bd x, hK_ge, hC₂]
    rw [show (fun x => h' x * ϕ x) = fun x => Q x * ϕ x + q1 (F x) (G (y x)) * F'' x * ϕ x from
      funext fun x => by dsimp [h']; ring, integral_add hintQ hint1] at hst
    rw [show (fun x => q1 (F x) (G (y x)) * (F'' x - x * F' x) * ϕ x) =
      fun x => q1 (F x) (G (y x)) * F'' x * ϕ x - x * h x * ϕ x from funext fun x => by dsimp [h]; ring,
      integral_sub hint1 hint2, hst]; dsimp [Q, y]; ring
  let A : ℝ × ℝ → ℝ := fun p => q1 (F p.1) (G p.2) * (F'' p.1 - p.1 * F' p.1)
  let B : ℝ × ℝ → ℝ := fun p => qHTerm ρ (F p.1) (G p.2) (F' p.1) (G' p.2)
  let T : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2); have hTm : Measurable T := (by fun_prop)
  have hB_c : Continuous B := qH_cont (hF_c.comp continuous_fst) (hG_c.comp continuous_snd)
    (hF'_c.comp continuous_fst) (hG'_c.comp continuous_snd) (fun p => hF_Ioo p.1) (fun p => hG_Ioo p.2)
  have hA_m : Measurable A := (cont_qd1_comp ρ (hF_c.comp continuous_fst) (hG_c.comp continuous_snd)
    (fun p => hF_Ioo p.1) (fun p => hG_Ioo p.2)).measurable.mul
    ((hF''_m.comp measurable_fst).sub (measurable_fst.mul (hF'_c.measurable.comp measurable_fst)))
  have hBT_int : Integrable (fun p => B (T p)) (stdGaussian.prod stdGaussian) :=
    (integrable_map_measure hB_c.aestronglyMeasurable hTm.aemeasurable).1
      (int_qH_ou hρ hδ0 hδ1 ht le_rfl hf hg hfbd hgbd hf_abs hg_abs)
  have hAT_int : Integrable (fun p => A (T p)) (stdGaussian.prod stdGaussian) := by
    refine (((integrable_const K).add ((integrable_abs_pow_stdGaussian 1).const_mul K)).comp_fst
      stdGaussian).mono' (hA_m.comp hTm).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have hsub : |F'' p.1 - p.1 * F' p.1| ≤ ouC2 t + |p.1| * ouC1 t := (abs_sub _ _).trans
      (by rw [abs_mul]; exact add_le_add (hF''_bd p.1) (mul_le_mul_of_nonneg_left (hF'_bd p.1) (abs_nonneg _)))
    have h1 : |A (T p)| ≤ ouC2 t + |p.1| * ouC1 t := by
      dsimp only [A, T]; rw [abs_mul]
      exact (mul_le_mul (abs_qDeriv1_le ρ _ _) hsub (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hpos : 0 ≤ K + K * |p.1| ^ 1 := add_nonneg hK (mul_nonneg hK (by positivity))
    have hC2K : ouC2 t ≤ K := by dsimp [K]; linarith [mul_nonneg hD0 (by positivity : 0 ≤ ouC1 t ^ 2 + ouC1 t ^ 2), hC₁]
    simpa only [Real.norm_eq_abs, Pi.add_apply, abs_of_nonneg hpos] using
      (by rw [pow_one]; nlinarith [h1, hC₁K, hC2K, abs_nonneg p.1] : |A (T p)| ≤ K + K * |p.1| ^ 1)
  change ∫ p, A p ∂(correlatedGaussian ρ) = -∫ p, B p ∂(correlatedGaussian ρ)
  rw [correlatedGaussian, integral_map hTm.aemeasurable hA_m.aestronglyMeasurable,
    integral_map hTm.aemeasurable hB_c.aestronglyMeasurable, integral_prod_symm _ hAT_int,
      integral_prod_symm _ hBT_int, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun z => ?_); dsimp only [T];
  rw [integral_stdGaussian_eq, integral_stdGaussian_eq]; exact hstein_z z
private lemma abs_ouD_mono {t₀ s : ℝ} (ht₀ : 0 < t₀) (hs : t₀ < s) {f : ℝ → ℝ}
    (hm : Measurable f) (hf_abs : ∀ u, |f u| ≤ 1) :
    (∀ x, |ouFlowDeriv1 s f x| ≤ ouC1 t₀) ∧ (∀ x, |ouFlowDeriv2 s f x| ≤ ouC2 t₀) := by
  have hs_pos : 0 < s := lt_trans ht₀ hs; have hv₀pos := one_sub_exp_pos ht₀
  have hvs : 1 - Real.exp (-2 * t₀) ≤ 1 - Real.exp (-2 * s) := by
    linarith [Real.exp_le_exp.2 (show -2 * s ≤ -2 * t₀ by linarith)]
  have hc1s : Real.exp (-s) / √(1 - Real.exp (-2 * s)) ≤ Real.exp (-t₀) / √(1 - Real.exp (-2 * t₀)) :=
    div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith)) (Real.sqrt_pos.2 hv₀pos) (Real.sqrt_le_sqrt hvs)
  have hc2s : ouC2 s ≤ ouC2 t₀ :=
    div_le_div₀ (by positivity) (by nlinarith [Real.exp_le_exp.2 (show -2 * s ≤ -2 * t₀ by linarith)]) hv₀pos hvs
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have h1 : |ouFlowDeriv1 s f x| ≤ Real.exp (-s) / √(1 - Real.exp (-2 * s)) * ∫ z, |z| ∂stdGaussian := by
      simpa only [one_mul, div_eq_mul_inv] using abs_ouFlowDeriv1_le hs_pos hm 1 hf_abs x
    exact h1.trans (mul_le_mul_of_nonneg_right hc1s (integral_nonneg fun _ => abs_nonneg _))
  · exact ((by simpa only [ouC2, one_mul] using abs_ouFlowDeriv2_le hs_pos hm 1 hf_abs x) :
      |ouFlowDeriv2 s f x| ≤ ouC2 s).trans hc2s
/-- OU derivative of `borellEnergy ρ f g` for smooth-clamped `f, g`. -/
theorem borellEnergy_deriv_eq {ρ δ t : ℝ} (hρ : |ρ| < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (ht : 0 < t) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfbd : ∀ u, δ ≤ f u ∧ f u ≤ 1 - δ) (hgbd : ∀ u, δ ≤ g u ∧ g u ≤ 1 - δ) :
    HasDerivAt (borellEnergy ρ f g) (∫ p, ρ * bivQ ρ (ouFlow t f p.1) (ouFlow t g p.2) *
      (ouFlowDeriv1 t f p.1 / gaussianIsoProfile (ouFlow t f p.1) -
        ouFlowDeriv1 t g p.2 / gaussianIsoProfile (ouFlow t g p.2)) ^ 2 ∂(correlatedGaussian ρ)) t := by
  let t₀ := t / 2; have ht₀ : 0 < t₀ := (by dsimp [t₀]; linarith)
  have hC₁₀ := ouC1_nonneg t₀; have hC₂₀ := ouC2_nonneg ht₀; let ν := correlatedGaussian ρ
  let P0 := ouFlow; let P1 := ouFlowDeriv1; let P2 := ouFlowDeriv2; let q1 := qDeriv1 ρ; let q2 := qDeriv2 ρ
  obtain ⟨hf_abs, hf01, _, hF_Ioo_t, _, _, hFt_c, hF't_c, hF''t_m, _, _⟩ := ouFlow_reg ht hδ0 hδ1 hf hfbd
  obtain ⟨hg_abs, hg01, _, hG_Ioo_t, _, _, hGt_c, hG't_c, hG''t_m, _, _⟩ := ouFlow_reg ht hδ0 hδ1 hg hgbd
  have hdu : ∀ {s : ℝ}, t₀ < s → (∀ x, |P1 s f x| ≤ ouC1 t₀) ∧ (∀ y, |P1 s g y| ≤ ouC1 t₀) ∧
      (∀ x, |P2 s f x| ≤ ouC2 t₀) ∧ (∀ y, |P2 s g y| ≤ ouC2 t₀) := fun {s} hs =>
    let a := abs_ouD_mono ht₀ hs hf.measurable hf_abs; let b := abs_ouD_mono ht₀ hs hg.measurable hg_abs
    ⟨a.1, b.1, a.2, b.2⟩
  let G : ℝ → ℝ × ℝ → ℝ := fun s p => gaussianQuadrant ρ (P0 s f p.1) (P0 s g p.2)
  let G' : ℝ → ℝ × ℝ → ℝ := fun s p => q1 (P0 s f p.1) (P0 s g p.2) * (P2 s f p.1 - p.1 * P1 s f p.1) +
    q2 (P0 s f p.1) (P0 s g p.2) * (P2 s g p.2 - p.2 * P1 s g p.2)
  let bound : ℝ × ℝ → ℝ := fun p => 2 * ouC2 t₀ + ouC1 t₀ * (|p.1| + |p.2|)
  have hball : Metric.ball t t₀ ∈ 𝓝 t := Metric.ball_mem_nhds t ht₀
  have hG_m_of : ∀ {s : ℝ}, 0 < s → Measurable (G s) := fun {s} hsp => meas_gq_comp hρ
    ((continuous_iff_continuousAt.2 fun x =>
      (hasDerivAt_ouFlow_x hsp hf.measurable 1 hf_abs x).continuousAt).measurable.comp measurable_fst)
    ((continuous_iff_continuousAt.2 fun y =>
      (hasDerivAt_ouFlow_x hsp hg.measurable 1 hg_abs y).continuousAt).measurable.comp measurable_snd)
    (fun p => ouFlow_mem_Icc hf.measurable hf01 p.1) (fun p => ouFlow_mem_Icc hg.measurable hg01 p.2)
  have hG_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (G s) ν := by
    filter_upwards [hball] with s hs; have h1 : |s - t| < t₀ := (by simpa [Real.dist_eq] using hs)
    exact (hG_m_of (by dsimp [t₀] at h1 ⊢; linarith [(abs_lt.1 h1).1])).aestronglyMeasurable
  have hG_int : Integrable (G t) ν := int_gq_Icc hρ (hFt_c.measurable.comp measurable_fst)
    (hGt_c.measurable.comp measurable_snd) (fun p => ouFlow_mem_Icc hf.measurable hf01 p.1)
    (fun p => ouFlow_mem_Icc hg.measurable hg01 p.2)
  have hm1 : Measurable (fun p : ℝ × ℝ => q1 (P0 t f p.1) (P0 t g p.2) * (P2 t f p.1 - p.1 * P1 t f p.1)) :=
    (cont_qd1_comp ρ (hFt_c.comp continuous_fst) (hGt_c.comp continuous_snd)
      (fun p => hF_Ioo_t p.1) (fun p => hG_Ioo_t p.2)).measurable.mul
      ((hF''t_m.comp measurable_fst).sub (measurable_fst.mul (hF't_c.measurable.comp measurable_fst)))
  have hm2 : Measurable (fun p : ℝ × ℝ => q2 (P0 t f p.1) (P0 t g p.2) * (P2 t g p.2 - p.2 * P1 t g p.2)) :=
    (cont_qd1_comp ρ (hGt_c.comp continuous_snd) (hFt_c.comp continuous_fst)
      (fun p => hG_Ioo_t p.2) (fun p => hF_Ioo_t p.1)).measurable.mul
      ((hG''t_m.comp measurable_snd).sub (measurable_snd.mul (hG't_c.measurable.comp measurable_snd)))
  have hp1 := (im_eq measurable_fst (correlatedGaussian_fst ρ) continuous_abs.measurable
    (by simpa using integrable_abs_pow_stdGaussian 1)).1
  have hp2 := (im_eq measurable_snd (correlatedGaussian_snd hρ) continuous_abs.measurable
    (by simpa using integrable_abs_pow_stdGaussian 1)).1
  have hbi : Integrable bound ν := (integrable_const (2 * ouC2 t₀)).add ((hp1.add hp2).const_mul (ouC1 t₀))
  have htb : ∀ {s : ℝ}, t₀ < s → ∀ p : ℝ × ℝ,
      |q1 (P0 s f p.1) (P0 s g p.2) * (P2 s f p.1 - p.1 * P1 s f p.1)| ≤ ouC2 t₀ + |p.1| * ouC1 t₀ ∧
      |q2 (P0 s f p.1) (P0 s g p.2) * (P2 s g p.2 - p.2 * P1 s g p.2)| ≤ ouC2 t₀ + |p.2| * ouC1 t₀ :=
      fun {s} hs p => by
    obtain ⟨h1f, h1g, h2f, h2g⟩ := hdu hs; constructor <;> rw [abs_mul]
    · have h : |P2 s f p.1 - p.1 * P1 s f p.1| ≤ ouC2 t₀ + |p.1| * ouC1 t₀ := (abs_sub _ _).trans
        (by rw [abs_mul]; exact add_le_add (h2f p.1) (mul_le_mul_of_nonneg_left (h1f p.1) (abs_nonneg _)))
      exact (mul_le_mul (abs_qDeriv1_le ρ _ _) h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · have h : |P2 s g p.2 - p.2 * P1 s g p.2| ≤ ouC2 t₀ + |p.2| * ouC1 t₀ := (abs_sub _ _).trans
        (by rw [abs_mul]; exact add_le_add (h2g p.2) (mul_le_mul_of_nonneg_left (h1g p.2) (abs_nonneg _)))
      exact (mul_le_mul (abs_qDeriv2_le ρ _ _) h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hdom : ∀ᵐ p ∂ν, ∀ s ∈ Metric.ball t t₀, ‖G' s p‖ ≤ bound p := ae_of_all _ fun p s hs => by
    have h1 : |s - t| < t₀ := (by simpa [Real.dist_eq] using hs)
    obtain ⟨ha, hb⟩ := htb (s := s) (by dsimp [t₀] at h1 ⊢; linarith [(abs_lt.1 h1).1]) p
    rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by dsimp [bound]; ring))
  have hdiff : ∀ᵐ p ∂ν, ∀ s ∈ Metric.ball t t₀, HasDerivAt (fun w => G w p) (G' s p) s := ae_of_all _ fun p s hs => by
    have h1 : |s - t| < t₀ := (by simpa [Real.dist_eq] using hs)
    have hsp : 0 < s := (by dsimp [t₀] at h1 ⊢; linarith [(abs_lt.1 h1).1])
    have hFs := ouFlow_mem_Icc hf.measurable hfbd p.1 (t := s);
    have hGs := ouFlow_mem_Icc hg.measurable hgbd p.2 (t := s)
    exact hd_gq_c hρ (lt_of_lt_of_le hδ0 hFs.1) (lt_of_le_of_lt hFs.2 (by linarith)) (lt_of_lt_of_le hδ0 hGs.1)
      (lt_of_le_of_lt hGs.2 (by linarith)) (ouFlow_heat_pde hsp hf.measurable 1 hf_abs p.1)
      (ouFlow_heat_pde hsp hg.measurable 1 hg_abs p.2)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hG_meas hG_int
    (hm1.add hm2).aestronglyMeasurable hdom hbi hdiff).2
  have ht_gt : t₀ < t := (by dsimp [t₀]; linarith)
  have ht1_int := hbi.mono' hm1.aestronglyMeasurable (ae_of_all _ fun p => by
    rw [Real.norm_eq_abs]; exact (htb ht_gt p).1.trans (by dsimp [bound]; nlinarith [hC₂₀, hC₁₀, abs_nonneg p.2]))
  have ht2_int := hbi.mono' hm2.aestronglyMeasurable (ae_of_all _ fun p => by
    rw [Real.norm_eq_abs]; exact (htb ht_gt p).2.trans (by dsimp [bound]; nlinarith [hC₂₀, hC₁₀, abs_nonneg p.1]))
  have hibp1 := borell_ibp hρ hδ0 hδ1 ht hf hg hfbd hgbd; have hibp2_raw := borell_ibp hρ hδ0 hδ1 ht hg hf hgbd hfbd
  have hc2 := qH_cont (ρ := ρ) (hGt_c.comp continuous_snd) (hFt_c.comp continuous_fst)
    (hG't_c.comp continuous_snd) (hF't_c.comp continuous_fst) (fun p => hG_Ioo_t p.2) (fun p => hF_Ioo_t p.1)
  have hibp2 : ∫ p, q2 (P0 t f p.1) (P0 t g p.2) * (P2 t g p.2 - p.2 * P1 t g p.2) ∂ν =
      -∫ p, qHTerm ρ (P0 t g p.2) (P0 t f p.1) (P1 t g p.2) (P1 t f p.1) ∂ν := by
    have hR := corr_swap_int hρ hc2.aestronglyMeasurable;
    simp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] at hR
    rw [← corr_swap_int hρ hm2.aestronglyMeasurable, show (fun p : ℝ × ℝ => q2 (P0 t f p.swap.1) (P0 t g p.swap.2) *
      (P2 t g p.swap.2 - p.swap.2 * P1 t g p.swap.2)) = fun q => q1 (P0 t g q.1) (P0 t f q.2) *
      (P2 t g q.1 - q.1 * P1 t g q.1) from rfl, hibp2_raw, hR]
  have hint_b1 := int_qH_ou hρ hδ0 hδ1 ht₀ ht_gt.le hf hg hfbd hgbd hf_abs hg_abs
  have hint_b2_raw := int_qH_ou hρ hδ0 hδ1 ht₀ ht_gt.le hg hf hgbd hfbd hg_abs hf_abs
  have hint_b2 : Integrable (fun p : ℝ × ℝ => qHTerm ρ (P0 t g p.2) (P0 t f p.1) (P1 t g p.2) (P1 t f p.1)) ν := by
    have hmap : Integrable (fun p : ℝ × ℝ => qHTerm ρ (P0 t g p.1) (P0 t f p.2) (P1 t g p.1) (P1 t f p.2))
        (ν.map Prod.swap) := by rwa [correlatedGaussian_map_swap hρ]
    exact (integrable_map_measure hmap.aestronglyMeasurable measurable_swap.aemeasurable).1 hmap
  have heq : ∫ p, G' t p ∂ν = ∫ p, ρ * bivQ ρ (P0 t f p.1) (P0 t g p.2) *
      (P1 t f p.1 / gaussianIsoProfile (P0 t f p.1) - P1 t g p.2 / gaussianIsoProfile (P0 t g p.2)) ^ 2 ∂ν := by
    change (∫ p, q1 (P0 t f p.1) (P0 t g p.2) * (P2 t f p.1 - p.1 * P1 t f p.1) +
        q2 (P0 t f p.1) (P0 t g p.2) * (P2 t g p.2 - p.2 * P1 t g p.2) ∂ν) = _
    rw [integral_add ht1_int ht2_int, hibp1, hibp2, ← neg_add, ← integral_add hint_b1 hint_b2, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun p => ?_); dsimp only [Function.comp_def, P0, P1, P2]; unfold qHTerm
    rw [bivQ_symm ρ (ouFlow t g p.2) (ouFlow t f p.1)]
    field_simp [(gaussianIsoProfile_pos (hF_Ioo_t p.1).1 (hF_Ioo_t p.1).2).ne',
      (gaussianIsoProfile_pos (hG_Ioo_t p.2).1 (hG_Ioo_t p.2).2).ne']; ring
  rwa [heq] at hd
private lemma bk_contr_c {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1 / 2) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfbd : ∀ u, δ ≤ f u ∧ f u ≤ 1 - δ) (hgbd : ∀ u, δ ≤ g u ∧ g u ≤ 1 - δ) :
    ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂(correlatedGaussian ρ) ≤
      gaussianQuadrant ρ (∫ x, f x ∂stdGaussian) (∫ y, g y ∂stdGaussian) := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  have hf_abs : ∀ u, |f u| ≤ 1 := fun u => abs_le.2 ⟨by linarith [(hfbd u).1], by linarith [(hfbd u).2]⟩
  have hg_abs : ∀ u, |g u| ≤ 1 := fun u => abs_le.2 ⟨by linarith [(hgbd u).1], by linarith [(hgbd u).2]⟩
  have hf01 : ∀ u, 0 ≤ f u ∧ f u ≤ 1 := fun u => ⟨by linarith [(hfbd u).1], by linarith [(hfbd u).2]⟩
  have hg01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1 := fun u => ⟨by linarith [(hgbd u).1], by linarith [(hgbd u).2]⟩
  let deriv : ℝ → ℝ := fun t => ∫ p, ρ * bivQ ρ (ouFlow t f p.1) (ouFlow t g p.2) *
    (ouFlowDeriv1 t f p.1 / gaussianIsoProfile (ouFlow t f p.1) - ouFlowDeriv1 t g p.2 /
      gaussianIsoProfile (ouFlow t g p.2)) ^ 2 ∂(correlatedGaussian ρ)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (borellEnergy ρ f g) (deriv t) t := fun t ht =>
    borellEnergy_deriv_eq hρ hδ0 _hδ1 ht hf hg hfbd hgbd
  have hmono : MonotoneOn (borellEnergy ρ f g) (Set.Ioi 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (0 : ℝ))
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt) (f' := deriv)
    (fun t ht => by rw [interior_Ioi] at ht; exact (hderiv t ht).hasDerivWithinAt)
    fun t _ => integral_nonneg fun p => mul_nonneg (mul_nonneg hρ0 (bivariateGaussianPDF_nonneg _ _)) (sq_nonneg _)
  have hmeas_t : ∀ t : ℝ, AEStronglyMeasurable (fun p : ℝ × ℝ =>
    gaussianQuadrant ρ (ouFlow t f p.1) (ouFlow t g p.2)) (correlatedGaussian ρ) := fun t => by
    have hm_in : Measurable (fun p : ℝ × ℝ => Real.exp (-t) * p.1 + √(1 - Real.exp (-2 * t)) * p.2) := (by fun_prop)
    exact (meas_gq_comp hρ
      (((hf.measurable.comp hm_in).stronglyMeasurable.integral_prod_right'.measurable).comp measurable_fst)
      (((hg.measurable.comp hm_in).stronglyMeasurable.integral_prod_right'.measurable).comp measurable_snd)
      (fun p => ouFlow_mem_Icc hf.measurable hf01 p.1) (fun p =>
        ouFlow_mem_Icc hg.measurable hg01 p.2)).aestronglyMeasurable
  have hlim_aux : ∀ {l : Filter ℝ} [l.IsCountablyGenerated] {u v : ℝ → ℝ}
      (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ y, v y ∈ Set.Icc (0 : ℝ) 1)
      (ht1 : ∀ x, Tendsto (fun t => ouFlow t f x) l (𝓝 (u x))) (ht2 : ∀ y, Tendsto (fun t => ouFlow t g y) l (𝓝 (v y))),
      Tendsto (borellEnergy ρ f g) l (𝓝 (∫ p, gaussianQuadrant ρ (u p.1) (v p.2) ∂(correlatedGaussian ρ))) :=
    fun {l} _ {u} {v} hu hv ht1 ht2 => tendsto_integral_filter_of_norm_le_const (Eventually.of_forall hmeas_t)
      ⟨1, Eventually.of_forall fun t => ae_of_all _ fun p => by
        have hF := ouFlow_mem_Icc hf.measurable hf01 p.1 (t := t);
        have hG := ouFlow_mem_Icc hg.measurable hg01 p.2 (t := t)
        rw [Real.norm_of_nonneg (gaussianQuadrant_nonneg ρ hF.1 hG.1)];
        exact (gaussianQuadrant_le_left hF.1 hF.2 hG.1).trans hF.2⟩
      (ae_of_all _ fun p => ((continuousOn_gaussianQuadrant hρ (u p.1, v p.2) ⟨hu p.1, hv p.2⟩).tendsto).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((ht1 p.1).prodMk_nhds (ht2 p.2))
          (Eventually.of_forall fun t => ⟨ouFlow_mem_Icc hf.measurable hf01 p.1,
            ouFlow_mem_Icc hg.measurable hg01 p.2⟩)))
  have hle1 : ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂(correlatedGaussian ρ) ≤ borellEnergy ρ f g 1 :=
    le_of_tendsto (hlim_aux hf01 hg01 (fun x => tendsto_ouFlow_right_atZero hf 1 hf_abs x) (fun y =>
      tendsto_ouFlow_right_atZero hg 1 hg_abs y))
      (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht;
        exact hmono (Set.mem_Ioi.2 ht.1) (Set.mem_Ioi.2 zero_lt_one) ht.2.le)
  have hlimInf := hlim_aux (fun _ => int_gau_Icc hf.measurable hf01) (fun _ => int_gau_Icc hg.measurable hg01)
    (fun x => tendsto_ouFlow_atTop_continuous hf 1 hf_abs x) (fun y => tendsto_ouFlow_atTop_continuous hg 1 hg_abs y)
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hlimInf
  exact hle1.trans (ge_of_tendsto hlimInf (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht;
      exact hmono (Set.mem_Ioi.2 zero_lt_one) (Set.mem_Ioi.2 (by linarith)) ht))
private lemma bk_contr_l1 {ρ η : ℝ} (hρ : |ρ| < 1) {f f' g g' : ℝ →
  ℝ} (hf_m : Measurable f) (hf'_m : Measurable f') (hg_m : Measurable g) (hg'_m : Measurable g')
    (hf01 : ∀ u, 0 ≤ f u ∧ f u ≤ 1) (hf'01 : ∀ u, 0 ≤ f' u ∧ f' u ≤ 1) (hg01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1) (hg'01 : ∀ u,
      0 ≤ g' u ∧ g' u ≤ 1)
    (hf_l1 : ∫ x, |f x - f' x| ∂stdGaussian ≤ η) (hg_l1 : ∫ y, |g y - g' y| ∂stdGaussian ≤ η)
    (hmid : ∫ p, gaussianQuadrant ρ (f' p.1) (g' p.2) ∂(correlatedGaussian ρ) ≤ gaussianQuadrant ρ (∫ x,
      f' x ∂stdGaussian) (∫ y, g' y ∂stdGaussian)) :
    ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂(correlatedGaussian ρ) ≤ gaussianQuadrant ρ (∫ x, f x ∂stdGaussian) (∫ y,
      g y ∂stdGaussian) + 4 * η := by
  let ν := correlatedGaussian ρ; have hf_i := iI01 hf_m hf01 (μ := stdGaussian);
  have hf'_i := iI01 hf'_m hf'01 (μ := stdGaussian)
  have hg_i := iI01 hg_m hg01 (μ := stdGaussian); have hg'_i := iI01 hg'_m hg'01 (μ := stdGaussian)
  have hQ_fg := int_gq_Icc hρ (hf_m.comp measurable_fst) (hg_m.comp measurable_snd) (fun p => hf01 p.1) (fun p =>
    hg01 p.2) (μ := ν)
  have hQ_f'g' := int_gq_Icc hρ (hf'_m.comp measurable_fst) (hg'_m.comp measurable_snd) (fun p => hf'01 p.1) (fun p =>
    hg'01 p.2) (μ := ν)
  obtain ⟨hf_fst_int, hm1⟩ :=
    im_eq measurable_fst (correlatedGaussian_fst ρ) (continuous_abs.measurable.comp (hf_m.sub hf'_m)) (hf_i.sub
    hf'_i).abs
  obtain ⟨hg_snd_int, hm2⟩ :=
    im_eq measurable_snd (correlatedGaussian_snd hρ) (continuous_abs.measurable.comp (hg_m.sub hg'_m)) (hg_i.sub
    hg'_i).abs
  have hpt := integral_mono (hQ_fg.sub hQ_f'g') (hf_fst_int.add hg_snd_int) fun p =>
    (abs_le.1 (gaussianQuadrant_lipschitz_joint hρ (hf01 p.1).1 (hf01 p.1).2 (hf'01 p.1).1 (hf'01 p.1).2 (hg01
    p.2).1 (hg01 p.2).2 (hg'01 p.2).1 (hg'01 p.2).2)).2
  simp only [Pi.sub_apply, Pi.add_apply] at hpt;
  rw [integral_sub hQ_fg hQ_f'g', integral_add hf_fst_int hg_snd_int, hm1, hm2] at hpt;
  simp only [Function.comp_apply, Pi.sub_apply] at hpt
  have havg : ∀ {h h' : ℝ → ℝ}, Integrable h stdGaussian → Integrable h' stdGaussian → ∫ x, |h x -
    h' x| ∂stdGaussian ≤ η → |∫ x, h' x ∂stdGaussian - ∫ x, h x ∂stdGaussian| ≤ η :=
    fun hi hi' hl1 => by
      rw [abs_sub_comm, ← integral_sub hi hi'];
      exact (Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans (by
        simpa [Real.norm_eq_abs] using hl1))
  have hfa := int_gau_Icc hf_m hf01; have hga := int_gau_Icc hg_m hg01; have hf'a := int_gau_Icc hf'_m hf'01;
  have hg'a := int_gau_Icc hg'_m hg'01
  linarith [(abs_le.1 (gaussianQuadrant_lipschitz_joint hρ hf'a.1 hf'a.2 hfa.1 hfa.2 hg'a.1 hg'a.2 hga.1 hga.2)).2,
    hpt, hmid, havg hf_i hf'_i hf_l1, havg hg_i hg'_i hg_l1]
private lemma bk_cont {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf01 : ∀ u, 0 ≤ f u ∧ f u ≤ 1) (hg01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1) :
    ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂(correlatedGaussian ρ) ≤
      gaussianQuadrant ρ (∫ x, f x ∂stdGaussian) (∫ y, g y ∂stdGaussian) := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩; refine le_of_forall_pos_lt_add fun ε hε => ?_
  let δ := min (1 / 4 : ℝ) (ε / 5); have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ12 : δ ≤ 1 / 2 := (min_le_left (1 / 4 : ℝ) (ε / 5)).trans (by norm_num)
  let cA (h : ℝ → ℝ) : ℝ → ℝ := fun u => (1 - 2 * δ) * h u + δ
  have hbd : ∀ {h : ℝ → ℝ}, (∀ u, 0 ≤ h u ∧ h u ≤ 1) → ∀ u, δ ≤ cA h u ∧ cA h u ≤ 1 - δ :=
    fun hh u => ⟨by nlinarith [(hh u).1], by nlinarith [(hh u).2]⟩
  have h01 : ∀ {h : ℝ → ℝ}, (∀ u, 0 ≤ h u ∧ h u ≤ 1) → ∀ u, 0 ≤ cA h u ∧ cA h u ≤ 1 :=
    fun hh u => ⟨by linarith [(hbd hh u).1], by linarith [(hbd hh u).2]⟩
  have hl1 : ∀ {h : ℝ → ℝ}, Continuous h → (∀ u, 0 ≤ h u ∧ h u ≤ 1) → ∫ x, |h x - cA h x| ∂stdGaussian ≤ δ :=
    fun {h} hc hh => by
      have hc' : Continuous (cA h) := (hc.const_mul _).add continuous_const
      refine (integral_mono ((iI01 hc.measurable hh).sub (iI01 hc'.measurable (h01 hh))).abs
        (integrable_const δ) fun u => ?_).trans_eq (by simp)
      have h2 : |2 * h u - 1| ≤ 1 := abs_le.2 ⟨by linarith [(hh u).1], by linarith [(hh u).2]⟩
      dsimp only [Pi.sub_apply];
      rw [show h u - cA h u = δ * (2 * h u - 1) by dsimp [cA]; ring, abs_mul, abs_of_pos hδ0]; nlinarith
  have hmain := bk_contr_l1 hρ hf.measurable ((hf.const_mul _).add continuous_const).measurable
    hg.measurable ((hg.const_mul _).add continuous_const).measurable hf01 (h01 hf01) hg01 (h01 hg01)
    (hl1 hf hf01) (hl1 hg hg01) (bk_contr_c hρ0 hρ1 hδ0 hδ12
      ((hf.const_mul _).add continuous_const) ((hg.const_mul _).add continuous_const) (hbd hf01) (hbd hg01))
  linarith [show δ ≤ ε / 5 from min_le_right _ _]
/-- **1D Borell Kernel Contraction:** `𝔼[Λ_ρ(f(X), g(Y))] ≤ Λ_ρ(𝔼[f], 𝔼[g])` for `0 ≤ ρ < 1`. -/
theorem borell_kernel_contraction_oneD {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {f g : ℝ → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    (hf01 : ∀ u, 0 ≤ f u ∧ f u ≤ 1) (hg01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1) :
    ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂(correlatedGaussian ρ) ≤ gaussianQuadrant ρ (∫ x, f x ∂stdGaussian) (∫ y,
      g y ∂stdGaussian) := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_; let η := ε / 5; have hη : 0 < η := by dsimp [η]; linarith
  have hf_i := iI01 hf_m hf01 (μ := stdGaussian); have hg_i := iI01 hg_m hg01 (μ := stdGaussian)
  obtain ⟨f₀, _, hf_sub, hf₀_c, hf₀_int⟩ := hf_i.exists_hasCompactSupport_integral_sub_le hη
  obtain ⟨g₀, _, hg_sub, hg₀_c, hg₀_int⟩ := hg_i.exists_hasCompactSupport_integral_sub_le hη
  let clamp : ℝ → ℝ := fun u => max 0 (min 1 u)
  have hc_bd : ∀ u, 0 ≤ clamp u ∧ clamp u ≤ 1 := fun u => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hc_lip : ∀ {a b : ℝ}, 0 ≤ a → a ≤ 1 → |a - clamp b| ≤ |a - b| := fun {a b} _ _ => by
    simp only [clamp]; rw [abs_le]; rcases le_total b 0 with h | h
    · rw [min_eq_right (h.trans zero_le_one), max_eq_left h]; constructor <;> linarith [le_abs_self (a - b),
      neg_le_abs (a - b)]
    rw [max_eq_right (le_min zero_le_one h)]; rcases le_total b 1 with h1 | h1
    { rw [min_eq_right h1]; exact abs_le.1 le_rfl }
    { rw [min_eq_left h1]; constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)] }
  let f₁ := clamp ∘ f₀; let g₁ := clamp ∘ g₀
  have hf₁_c : Continuous f₁ := (continuous_const.max (continuous_const.min continuous_id)).comp hf₀_c
  have hg₁_c : Continuous g₁ := (continuous_const.max (continuous_const.min continuous_id)).comp hg₀_c
  have hf₁_l1 : ∫ x, |f x - f₁ x| ∂stdGaussian ≤ η :=
    (integral_mono (hf_i.sub (iI01 hf₁_c.measurable fun _ => hc_bd _)).abs
    (hf_i.sub hf₀_int).norm fun x => by simpa [Real.norm_eq_abs, f₁] using hc_lip (hf01 x).1 (hf01 x).2).trans hf_sub
  have hg₁_l1 : ∫ y, |g y - g₁ y| ∂stdGaussian ≤ η :=
    (integral_mono (hg_i.sub (iI01 hg₁_c.measurable fun _ => hc_bd _)).abs
    (hg_i.sub hg₀_int).norm fun y => by simpa [Real.norm_eq_abs, g₁] using hc_lip (hg01 y).1 (hg01 y).2).trans hg_sub
  have hm := bk_contr_l1 (abs_lt.2 ⟨by linarith, hρ1⟩) hf_m hf₁_c.measurable hg_m hg₁_c.measurable
    hf01 (fun _ => hc_bd _) hg01 (fun _ => hc_bd _) hf₁_l1 hg₁_l1 (bk_cont hρ0 hρ1 hf₁_c hg₁_c (fun _ =>
      hc_bd _) (fun _ => hc_bd _))
  dsimp [η] at hm; linarith
/-- **1D Two-Function Borell Inequality:** `𝔼[f(X) g(Y)] ≤ Λ_ρ(𝔼[f], 𝔼[g])` for `0 ≤ ρ < 1`. -/
theorem twoFunctionBorell_oneD {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {f g : ℝ →
  ℝ} (hf_m : Measurable f) (hg_m : Measurable g) (hf01 : ∀ u, 0 ≤ f u ∧ f u ≤ 1) (hg01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1) :
    ∫ p, f p.1 * g p.2 ∂(correlatedGaussian ρ) ≤ gaussianQuadrant ρ (∫ x, f x ∂stdGaussian) (∫ y, g y ∂stdGaussian) :=
      by
  have hint1 : Integrable (fun p : ℝ × ℝ => f p.1 * g p.2) (correlatedGaussian ρ) :=
    iI01 ((hf_m.comp measurable_fst).mul (hg_m.comp measurable_snd))
    fun p => ⟨mul_nonneg (hf01 p.1).1 (hg01 p.2).1,
      (mul_le_of_le_one_left (hg01 p.2).1 (hf01 p.1).2).trans (hg01 p.2).2⟩
  have hint2 := int_gq_Icc (abs_lt.2 ⟨by linarith, hρ1⟩) (hf_m.comp measurable_fst) (hg_m.comp measurable_snd)
    (fun p => hf01 p.1) (fun p => hg01 p.2) (μ := correlatedGaussian ρ)
  exact (integral_mono hint1 hint2 fun p =>
    gaussianQuadrant_ge_mul_of_nonneg hρ0 hρ1 (hf01 p.1).1 (hf01 p.1).2 (hg01 p.2).1 (hg01 p.2).2).trans
    (borell_kernel_contraction_oneD hρ0 hρ1 hf_m hg_m hf01 hg01)
private lemma m_fCons (n : ℕ) : Measurable (fun r : ℝ × (Fin n → ℝ) => Fin.cons (α := fun _ => ℝ) r.1 r.2) := by
  refine measurable_pi_iff.2 fun i => ?_; induction i using Fin.induction with
  | zero => simpa using measurable_fst
  | succ j => simpa [Function.comp_def] using (measurable_pi_apply j).comp measurable_snd
/-- Splitting `stdGaussianPi (n + 1)` into coordinate `0` and tail `Fin n`. -/
lemma stdGaussianPi_succ (n : ℕ) : stdGaussianPi (n + 1) = (stdGaussian.prod (stdGaussianPi n)).map (fun q =>
  Fin.cons q.1 q.2) := by
  have hcons_m := m_fCons n; have hψ_m : Measurable (fun q : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
      (Fin.cons (α := fun _ => ℝ) q.1.1 q.2.1, Fin.cons (α := fun _ => ℝ) q.1.2 q.2.2)) :=
    Measurable.prodMk (hcons_m.comp (measurable_fst.prodMap measurable_fst)) (hcons_m.comp (measurable_snd.prodMap
      measurable_snd))
  have h0 := congrArg Measure.fst (correlatedGaussianPi_succ n 0); rw [correlatedGaussianPi_fst] at h0
  rw [h0, Measure.fst, Measure.map_map measurable_fst hψ_m,
    show (Prod.fst ∘ fun q : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) => (Fin.cons (α := fun _ => ℝ) q.1.1 q.2.1,
      Fin.cons (α := fun _ => ℝ) q.1.2 q.2.2)) =
      (fun r : ℝ × (Fin n → ℝ) => Fin.cons r.1 r.2) ∘ Prod.map Prod.fst Prod.fst from rfl,
    ← Measure.map_map hcons_m (measurable_fst.prodMap measurable_fst),
      ← Measure.map_prod_map _ _ measurable_fst measurable_fst]
  change Measure.map (fun r : ℝ × (Fin n → ℝ) => Fin.cons (α := fun _ =>
    ℝ) r.1 r.2) (((correlatedGaussian 0).fst).prod ((correlatedGaussianPi n 0).fst)) = _
  rw [correlatedGaussian_fst, correlatedGaussianPi_fst]
private lemma fSl_reg {n : ℕ} {h : (Fin (n + 1) → ℝ) → ℝ} (hm : Measurable h) (h01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    Measurable (fun x₀ => ∫ x', h (Fin.cons x₀ x') ∂stdGaussianPi n) ∧ (∀ x₀, Measurable (fun x' =>
      h (Fin.cons x₀ x'))) ∧
    (∀ x₀, 0 ≤ (∫ x', h (Fin.cons x₀ x') ∂stdGaussianPi n) ∧ (∫ x', h (Fin.cons x₀ x') ∂stdGaussianPi n) ≤ 1) := by
  have hcons_m := m_fCons n;
  have hsm : ∀ x₀, Measurable (fun x' => h (Fin.cons x₀ x')) := fun _ => hm.comp (hcons_m.comp measurable_prodMk_left)
  exact ⟨(hm.comp hcons_m).stronglyMeasurable.integral_prod_right' (ν := stdGaussianPi n) |>.measurable, hsm,
    fun x₀ => int_I01_m (hsm x₀) fun _ => h01 _⟩
/-- Inductive tensorization of the Borell kernel contraction on `Fin n → ℝ` for `0 ≤ ρ < 1`. -/
theorem twoFunctionBorell_kernel_fin (n : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {f g : (Fin n → ℝ) →
  ℝ} (hf_m : Measurable f) (hg_m : Measurable g) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂(correlatedGaussianPi n ρ) ≤ gaussianQuadrant ρ (∫ x,
      f x ∂stdGaussianPi n) (∫ x, g x ∂stdGaussianPi n) := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩; induction n with
  | zero =>
    have hc : ∀ h : (Fin 0 → ℝ) → ℝ, ∫ x, h x ∂stdGaussianPi 0 = h 0 := fun h => by
      rw [show h = fun _ => h 0 from funext fun x => congrArg h (Subsingleton.elim x 0), integral_const];
      simp [measureReal_def]
    rw [show (fun p : (Fin 0 → ℝ) × (Fin 0 → ℝ) => gaussianQuadrant ρ (f p.1) (g p.2)) = fun _ =>
      gaussianQuadrant ρ (f 0) (g 0) from funext fun p => by
        rw [Subsingleton.elim p.1 0, Subsingleton.elim p.2 0], integral_const, hc f, hc g]; simp [measureReal_def]
  | succ n ih =>
    let cons_f : ℝ × (Fin n → ℝ) → Fin (n + 1) → ℝ := fun r => Fin.cons r.1 r.2;
    have hcons_m : Measurable cons_f := m_fCons n
    let ψ : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) := fun q => (Fin.cons (α :=
      fun _ => ℝ) q.1.1 q.2.1, Fin.cons (α := fun _ => ℝ) q.1.2 q.2.2)
    have hψ_m : Measurable ψ :=
      Measurable.prodMk (hcons_m.comp (measurable_fst.prodMap measurable_fst)) (hcons_m.comp (measurable_snd.prodMap
      measurable_snd))
    let f₁ : ℝ → ℝ := fun x₀ => ∫ x', f (Fin.cons x₀ x') ∂stdGaussianPi n;
    let g₁ : ℝ → ℝ := fun y₀ => ∫ y', g (Fin.cons y₀ y') ∂stdGaussianPi n
    obtain ⟨hf₁_m, hf_sm, hf₁01⟩ := fSl_reg hf_m hf01; obtain ⟨hg₁_m, hg_sm, hg₁01⟩ := fSl_reg hg_m hg01
    have hQm : Measurable (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) => gaussianQuadrant ρ (f p.1) (g p.2)) :=
      meas_gq_comp hρ (hf_m.comp measurable_fst) (hg_m.comp measurable_snd) (fun p => hf01 p.1) (fun p => hg01 p.2)
    have hQψ_int : Integrable (fun q =>
      gaussianQuadrant ρ (f (ψ q).1) (g (ψ q).2)) ((correlatedGaussian ρ).prod (correlatedGaussianPi n ρ)) :=
      int_gq_Icc hρ (hf_m.comp (measurable_fst.comp hψ_m)) (hg_m.comp (measurable_snd.comp hψ_m)) (fun _ =>
        hf01 _) (fun _ => hg01 _)
    have hQ₁_int : Integrable (fun q₁ : ℝ × ℝ => gaussianQuadrant ρ (f₁ q₁.1) (g₁ q₁.2)) (correlatedGaussian ρ) :=
      int_gq_Icc hρ (hf₁_m.comp measurable_fst) (hg₁_m.comp measurable_snd) (fun q₁ => hf₁01 q₁.1) (fun q₁ =>
        hg₁01 q₁.2)
    have hstep1 : ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂(correlatedGaussianPi (n + 1) ρ) ≤ ∫ q₁,
      gaussianQuadrant ρ (f₁ q₁.1) (g₁ q₁.2) ∂(correlatedGaussian ρ) := by
      rw [correlatedGaussianPi_succ, integral_map hψ_m.aemeasurable hQm.aestronglyMeasurable, integral_prod (fun q =>
        gaussianQuadrant ρ (f (ψ q).1) (g (ψ q).2)) hQψ_int]
      exact integral_mono hQψ_int.integral_prod_left hQ₁_int fun q₁ => ih (hf_sm q₁.1) (hg_sm q₁.2) (fun _ =>
        hf01 _) (fun _ => hg01 _)
    have havg : ∀ {h : (Fin (n + 1) → ℝ) → ℝ}, Measurable h → (∀ x, 0 ≤ h x ∧ h x ≤ 1) → ∫ x₀, (∫ x',
      h (Fin.cons x₀ x') ∂stdGaussianPi n) ∂stdGaussian = ∫ x, h x ∂stdGaussianPi (n + 1) := fun {h} hm h01 => by
      rw [stdGaussianPi_succ, integral_map hcons_m.aemeasurable hm.aestronglyMeasurable];
      exact (integral_prod (fun r : ℝ × (Fin n → ℝ) => h (Fin.cons r.1 r.2)) (iI01 (hm.comp hcons_m) fun _ =>
        h01 _)).symm
    have hstep2 := borell_kernel_contraction_oneD hρ0 hρ1 hf₁_m hg₁_m hf₁01 hg₁01
    change _ ≤ gaussianQuadrant ρ (∫ x₀, f₁ x₀ ∂stdGaussian) (∫ y₀, g₁ y₀ ∂stdGaussian) at hstep2;
    rw [havg hf_m hf01, havg hg_m hg01] at hstep2; exact hstep1.trans hstep2
/-- **nD Borell Two-Function Inequality:** `𝔼[f(X) g(Y)] ≤ Λ_ρ(𝔼[f], 𝔼[g])` on `ℝ^n` for `0 ≤ ρ < 1`. -/
theorem twoFunctionBorell_fin (n : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {f g : (Fin n → ℝ) → ℝ}
    (hf_m : Measurable f) (hg_m : Measurable g) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    ∫ p, f p.1 * g p.2 ∂(correlatedGaussianPi n ρ) ≤ gaussianQuadrant ρ (∫ x, f x ∂stdGaussianPi n) (∫ x,
      g x ∂stdGaussianPi n) :=
  (integral_mono (iI01 ((hf_m.comp measurable_fst).mul (hg_m.comp measurable_snd)) fun p =>
      ⟨mul_nonneg (hf01 p.1).1 (hg01 p.2).1, (mul_le_of_le_one_left (hg01 p.2).1 (hf01 p.1).2).trans (hg01 p.2).2⟩)
    (int_gq_Icc (abs_lt.2 ⟨by linarith, hρ1⟩) (hf_m.comp measurable_fst) (hg_m.comp measurable_snd) (fun p =>
      hf01 p.1) (fun p => hg01 p.2) (μ := correlatedGaussianPi n ρ))
    fun p => gaussianQuadrant_ge_mul_of_nonneg hρ0 hρ1 (hf01 p.1).1 (hf01 p.1).2 (hg01 p.2).1 (hg01 p.2).2).trans
    (twoFunctionBorell_kernel_fin n hρ0 hρ1 hf_m hg_m hf01 hg01)
/-- `Fin 1` specialization of `twoFunctionBorell_fin` (discharging `cslib-frontier` `Fin 1` base case). -/
theorem twoFunctionBorell_fin_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {f g : (Fin 1 → ℝ) → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1) : ∫ p, f p.1 * g p.2 ∂(correlatedGaussianPi 1 ρ) ≤
      gaussianQuadrant ρ (∫ x, f x ∂stdGaussianPi 1) (∫ x, g x ∂stdGaussianPi 1) :=
  twoFunctionBorell_fin 1 hρ0 hρ1 hf_m hg_m hf01 hg01

end OUHeatFlow

section MOO10Resolution
/-! ## Section 4: Honest `MOO10` Resolution & Unconditional Majority-Is-Stablest -/
private noncomputable def indPos (t : ℝ) : ℝ := if 0 < t then 1 else 0
private noncomputable def indNeg (t : ℝ) : ℝ := if t < 0 then 1 else 0
private noncomputable def indZero (t : ℝ) : ℝ := if t = 0 then 1 else 0
private lemma fp_le {n : ℕ} {f g : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) : (∏ i, f i) ≤ ∏ i, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact mul_le_mul (hfg 0) (ih (fun j => hf j.succ) (fun j => hfg j.succ))
      (Finset.prod_nonneg fun j _ => hf j.succ) (le_trans (hf 0) (hfg 0))
private noncomputable def gLex : (n : ℕ) → (Fin n → ℝ) → ℝ
  | 0, _ => 1 / 2
  | n + 1, x => if 0 < x 0 then 1 else if x 0 < 0 then 0 else gLex n (fun j => x j.succ)
private lemma gLex_mem_Icc : ∀ (n : ℕ) (y : Fin n → ℝ), 0 ≤ gLex n y ∧ gLex n y ≤ 1
  | 0, _ => by unfold gLex; constructor <;> norm_num
  | n + 1, y => by
    unfold gLex; split_ifs; { exact ⟨zero_le_one, le_rfl⟩ }; { exact ⟨le_rfl, zero_le_one⟩ }; { exact gLex_mem_Icc n _ }
private lemma gLex_cons_eq (n : ℕ) (a : ℝ) (y : Fin n → ℝ) :
    gLex (n + 1) (Fin.cons a y) = indPos a + indZero a * gLex n y := by
  have htail : (fun j : Fin n => (Fin.cons a y : Fin (n + 1) → ℝ) j.succ) = y := (by ext j; simp)
  rw [gLex]; simp only [indPos, indZero, Fin.cons_zero, htail]; rcases lt_trichotomy a 0 with hlt | rfl | hgt
  { have h1 : ¬(0 < a) := not_lt.2 hlt.le; simp [hlt, h1, hlt.ne] }; { simp }; { simp [hgt, hgt.ne'] }
private def fin2Flip : Fin 2 ≃ Fin 2 where
  toFun k := ⟨1 - k.1, by omega⟩
  invFun k := ⟨1 - k.1, by omega⟩
  left_inv k := by ext; simp; omega
  right_inv k := by ext; simp; omega
private lemma r_flip_p (k : Fin 2) : rademacherRV.prob (fin2Flip k) = rademacherRV.prob k := by
  fin_cases k <;> simp [fin2Flip, rademacherRV]
private lemma r_flip_v (k : Fin 2) : rademacherRV.val (fin2Flip k) = -rademacherRV.val k := by
  fin_cases k <;> simp [fin2Flip, rademacherRV]
private lemma r_flip_pp {n : ℕ} (f : (Fin n → Fin 2) ≃ (Fin n → Fin 2))
    (hf : ∀ ω i, f ω i = ω i ∨ f ω i = fin2Flip (ω i)) (ω : Fin n → Fin 2) :
    prodProb (rademacherEnsemble n) (f ω) = prodProb (rademacherEnsemble n) ω := by
  unfold prodProb; refine Finset.prod_congr rfl fun i _ => ?_
  rcases hf ω i with h | h <;> simp [h, rademacherEnsemble, r_flip_p]
private lemma p0_bin (m : ℕ) : (stdBinomRV (m + 1)).expect indZero ≤ 1 / 2 := by
  let E := rademacherEnsemble (m + 1); rw [stdBinomRV_expect_eq (m + 1)]
  let flip0 : (Fin (m + 1) → Fin 2) ≃ (Fin (m + 1) → Fin 2) := Equiv.piCongrRight fun j => if j =
    0 then fin2Flip else Equiv.refl (Fin 2)
  let s : (Fin (m + 1) → Fin 2) → ℝ := fun ω => (√((m + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin (m + 1), prodVal E ω j
  have hp : ∀ ω, prodProb E (flip0 ω) = prodProb E ω := r_flip_pp flip0 fun ω i => by
    by_cases h : i = 0 <;> [right; left] <;> simp [flip0, h]
  have hpt : ∀ ω, indZero (s (flip0 ω)) + indZero (s ω) ≤ 1 := fun ω => by
    by_cases h1 : s ω = 0
    · have h2 : s (flip0 ω) ≠ 0 := fun h2 => by
        have hs1 := (mul_eq_zero.1 h1).resolve_left (by positivity : (√((m + 1 : ℕ) : ℝ))⁻¹ ≠ 0)
        have hs2 := (mul_eq_zero.1 h2).resolve_left (by positivity : (√((m + 1 : ℕ) : ℝ))⁻¹ ≠ 0)
        rw [Fin.sum_univ_succ] at hs1 hs2
        have htail : ∑ j : Fin m, prodVal E (flip0 ω) j.succ = ∑ j : Fin m, prodVal E ω j.succ :=
          Finset.sum_congr rfl fun j _ => by simp [prodVal, flip0, Fin.succ_ne_zero]
        have hval0 : rademacherRV.val (fin2Flip (ω 0)) ≠ rademacherRV.val (ω 0) := by
          by_cases h0 : ω 0 = 0
          · simp [h0, fin2Flip, rademacherRV]; norm_num
          · have h1 : ω 0 = 1 := by omega
            simp [h1, fin2Flip, rademacherRV]; norm_num
        exact hval0 (by
          simpa [prodVal, E, rademacherEnsemble, flip0] using (by linarith : prodVal E (flip0 ω) 0 = prodVal E ω 0))
      unfold indZero; simp [h1, h2]
    { unfold indZero; split_ifs with h2 <;> norm_num [h1, h2] }
  have hlhs : expectProd E (fun x => indZero ((√((m + 1 : ℕ) : ℝ))⁻¹ * ∑ j, x j)) = ∑ ω : SampleSpace E,
    prodProb E ω * indZero (s ω) := rfl
  have heq : expectProd E (fun x => indZero ((√((m + 1 : ℕ) : ℝ))⁻¹ * ∑ j, x j)) = ∑ ω : SampleSpace E, prodProb E ω *
    indZero (s (flip0 ω)) := by
    let e : SampleSpace E ≃ SampleSpace E := flip0; rw [hlhs, ← Equiv.sum_comp e];
    exact Finset.sum_congr rfl fun ω _ => by change prodProb E (flip0 ω) * _ = _; rw [hp ω]; rfl
  have hsum : 2 * expectProd E (fun x => indZero ((√((m + 1 : ℕ) : ℝ))⁻¹ * ∑ j, x j)) ≤ 1 := by
    calc 2 * expectProd E _
        = (∑ ω, prodProb E ω * indZero (s (flip0 ω))) + (∑ ω, prodProb E ω * indZero (s ω)) := by
          rw [two_mul]; nth_rw 1 [heq]; rw [hlhs]
      _ = ∑ ω, prodProb E ω * (indZero (s (flip0 ω)) + indZero (s ω)) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ω _ => by ring
      _ ≤ ∑ ω, prodProb E ω * 1 := Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (prodProb_nonneg _ ω)
      _ = 1 := by simp only [mul_one]; exact sum_prodProb E
  linarith
private lemma ep_bin (m : ℕ) : (stdBinomRV (m + 1)).expect indPos = (1 - (stdBinomRV (m + 1)).expect indZero) / 2 := by
  let X := stdBinomRV (m + 1); let E := rademacherEnsemble (m + 1); have hflip : X.expect indPos = X.expect indNeg := by
    dsimp [X]; rw [stdBinomRV_expect_eq (m + 1), stdBinomRV_expect_eq (m + 1)]
    let flip : (Fin (m + 1) → Fin 2) ≃ (Fin (m + 1) → Fin 2) := Equiv.piCongrRight fun _ => fin2Flip
    unfold expectProd; change (∑ ω : Fin (m + 1) → Fin 2, _) = ∑ ω : Fin (m + 1) → Fin 2, _
    rw [← Equiv.sum_comp flip]; refine Finset.sum_congr rfl fun ω _ => ?_
    have hv : ∑ j : Fin (m + 1), prodVal E (flip ω) j = -∑ j : Fin (m + 1), prodVal E ω j := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      simpa [prodVal, flip, E, rademacherEnsemble] using r_flip_v (ω j)
    change prodProb E (flip ω) * indPos ((√((m + 1 : ℕ) : ℝ))⁻¹ * ∑ j, prodVal E (flip ω) j) = _
    rw [r_flip_pp flip (fun _ _ => Or.inr rfl) ω, hv]; simp [E, indPos, indNeg, mul_neg]
  have hpart : ∀ t : ℝ, indPos t + indNeg t + indZero t = 1 := fun t => by
    unfold indPos indNeg indZero; by_cases h1 : 0 < t <;> by_cases h2 : t < 0 <;> simp [h1, h2] <;> linarith
  have h1 : X.expect (fun t => indPos t + indNeg t + indZero t) = 1 := (by simp_rw [hpart]; exact X.expect_const 1)
  rw [X.expect_add, X.expect_add, ← hflip] at h1; linarith
private lemma ep_gLx (X : FinRV) (hpos : X.expect indPos = (1 - X.expect indZero) / 2) :
    ∀ n : ℕ, expectProd (fun _ : Fin n => X) (gLex n) = 1 / 2
  | 0 => by rw [expectProd_zero]; unfold gLex; rfl
  | n + 1 => by
    rw [expectProd_cons]
    have hstep : ∀ y : Fin n → ℝ, X.expect (fun a => gLex (n + 1) (Fin.cons a y)) = (1 - X.expect indZero) / 2 +
      X.expect indZero * gLex n y := fun y => by
      rw [show (fun a => gLex (n + 1) (Fin.cons a y)) = fun a => indPos a + gLex n y * indZero a from funext fun a =>
        by rw [gLex_cons_eq]; ring,
        X.expect_add, X.expect_const_mul, hpos]; ring
    simp_rw [hstep, expectProd_add, expectProd_const, expectProd_const_mul]; rw [ep_gLx X hpos n]; ring
private lemma ec1_m (X : FinRV) (ρ : ℝ) (f g : ℝ → ℝ) :
    (∑ a : Fin X.support, ∑ b : Fin X.support, corrProb1 X ρ a b * (f (X.val a) * g (X.val b))) =
      (1 - ρ) * X.expect f * X.expect g + ρ * X.expect (fun u => f u * g u) := by
  unfold corrProb1 FinRV.expect
  have hsplit : ∀ a : Fin X.support, (∑ b, ((1 - ρ) * X.prob a * X.prob b + if a = b then ρ * X.prob a else 0) *
    (f (X.val a) * g (X.val b))) =
      (1 - ρ) * (X.prob a * f (X.val a)) * (∑ b, X.prob b * g (X.val b)) + ρ * (X.prob a * (f (X.val a) *
        g (X.val a))) := fun a => by
    have hpt : ∀ b, ((1 - ρ) * X.prob a * X.prob b + if a = b then ρ * X.prob a else 0) * (f (X.val a) * g (X.val b)) =
        ((1 - ρ) * (X.prob a * f (X.val a))) * (X.prob b * g (X.val b)) + if a = b then ρ * (X.prob a * (f (X.val a) *
          g (X.val a))) else 0 :=
      fun b => by by_cases hab : a = b <;> simp [hab] <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq]; simp
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
private lemma ec_succ (X : FinRV) (ρ : ℝ) (n : ℕ) (f₀ : ℝ → ℝ → ℝ) (f' : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) :
    expectCorr (fun _ : Fin (n + 1) => X) ρ (fun x y => f₀ (x 0) (y 0) * f' (Fin.tail x) (Fin.tail y)) =
      (∑ a : Fin X.support, ∑ b : Fin X.support, corrProb1 X ρ a b * f₀ (X.val a) (X.val b)) *
        expectCorr (fun _ : Fin n => X) ρ f' := by
  let Y1 : Ensemble (n + 1) := fun _ => X; let Yn : Ensemble n := fun _ => X
  let e : (Fin X.support × SampleSpace Yn) ≃ SampleSpace Y1 :=
    ⟨fun q => Fin.cons q.1 q.2, fun ω => (ω 0, Fin.tail ω), fun _ => Prod.ext rfl (funext fun _ => rfl),
      Fin.cons_self_tail⟩
  unfold expectCorr; let K (x y : SampleSpace Y1) :=
    corrProb1 X ρ (x 0) (y 0) * f₀ (X.val (x 0)) (X.val (y 0)) *
      (corrProb Yn ρ (Fin.tail x) (Fin.tail y) * f' (prodVal Yn (Fin.tail x)) (prodVal Yn (Fin.tail y)))
  have hK : ∀ x y : SampleSpace Y1,
      corrProb Y1 ρ x y * (f₀ (prodVal Y1 x 0) (prodVal Y1 y 0) *
        f' (Fin.tail (prodVal Y1 x)) (Fin.tail (prodVal Y1 y))) = K x y := fun x y => by
    have hc : corrProb Y1 ρ x y = corrProb1 X ρ (x 0) (y 0) * corrProb Yn ρ (Fin.tail x) (Fin.tail y) := by
      unfold corrProb Y1 Yn; rw [Fin.prod_univ_succ]; rfl
    rw [hc]; change corrProb1 X ρ (x 0) (y 0) * corrProb Yn ρ (Fin.tail x) (Fin.tail y) *
      (f₀ (X.val (x 0)) (X.val (y 0)) * f' (prodVal Yn (Fin.tail x)) (prodVal Yn (Fin.tail y))) = _
    dsimp [K]; ring
  rw [show (∑ x : SampleSpace Y1, ∑ y : SampleSpace Y1, corrProb Y1 ρ x y *
        (f₀ (prodVal Y1 x 0) (prodVal Y1 y 0) * f' (Fin.tail (prodVal Y1 x)) (Fin.tail (prodVal Y1 y)))) =
      ∑ x, ∑ y, K x y from Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hK x y]
  rw [← e.sum_comp (fun x => ∑ y : SampleSpace Y1, K x y)]
  simp_rw [fun q => (e.sum_comp (K (e q))).symm, Fintype.sum_prod_type]
  change (∑ a, ∑ ω, ∑ b, ∑ ω', (corrProb1 X ρ a b * f₀ (X.val a) (X.val b)) *
    (corrProb Yn ρ ω ω' * f' (prodVal Yn ω) (prodVal Yn ω'))) = _
  rw [show (∑ a, ∑ ω, ∑ b, ∑ ω', (corrProb1 X ρ a b * f₀ (X.val a) (X.val b)) *
      (corrProb Yn ρ ω ω' * f' (prodVal Yn ω) (prodVal Yn ω'))) =
      ∑ a, ∑ b, ∑ ω, ∑ ω', (corrProb1 X ρ a b * f₀ (X.val a) (X.val b)) *
        (corrProb Yn ρ ω ω' * f' (prodVal Yn ω) (prodVal Yn ω')) from Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
  simp_rw [← Finset.mul_sum]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm
private lemma ens_gLx (X : FinRV) (hpos : X.expect indPos = (1 - X.expect indZero) / 2) (n : ℕ) :
    ensembleNoiseStab (fun _ : Fin (n + 1) => X) (1 / 2) (gLex (n + 1)) =
      (3 - 2 * X.expect indZero - (X.expect indZero) ^ 2) / 8 +
        ((X.expect indZero + (X.expect indZero) ^ 2) / 2) * ensembleNoiseStab (fun _ : Fin n => X) (1 / 2) (gLex n) :=
          by
  have hcons : ∀ z : Fin (n + 1) → ℝ, gLex (n + 1) z = indPos (z 0) + indZero (z 0) * gLex n (Fin.tail z) := fun z => by
    conv_lhs => rw [← Fin.cons_self_tail z]; exact gLex_cons_eq n (z 0) (Fin.tail z)
  have hsplit : ∀ x y : Fin (n + 1) → ℝ, gLex (n + 1) x * gLex (n + 1) y =
      ((indPos (x 0) * indPos (y 0)) * (1 : ℝ) + (indPos (x 0) * indZero (y 0)) * gLex n (Fin.tail y)) +
      ((indZero (x 0) * indPos (y 0)) * gLex n (Fin.tail x) + (indZero (x 0) * indZero (y 0)) * (gLex n (Fin.tail x) *
        gLex n (Fin.tail y))) :=
    fun x y => by rw [hcons x, hcons y]; ring
  unfold ensembleNoiseStab; simp_rw [hsplit]; rw [expectCorr_add, expectCorr_add, expectCorr_add]
  have hp2 : (fun t : ℝ => indPos t * indPos t) = indPos := (by ext t; unfold indPos; split_ifs <;> ring)
  have hz2 : (fun t : ℝ => indZero t * indZero t) = indZero := (by ext t; unfold indZero; split_ifs <;> ring)
  have hpz : (fun t : ℝ => indPos t * indZero t) = fun _ => 0 := by
    ext t; unfold indPos indZero; split_ifs with h1 h2 <;> first | exact absurd h2 (ne_of_gt h1) | ring
  have hzp : (fun t : ℝ => indZero t * indPos t) = fun _ => 0 := by
    ext t; unfold indPos indZero; split_ifs with h1 h2 <;> first | exact absurd h1 (ne_of_gt h2) | ring
  rw [ec_succ X (1 / 2) n (fun a b => indPos a * indPos b) (fun _ _ => 1),
    ec_succ X (1 / 2) n (fun a b => indPos a * indZero b) (fun _ y => gLex n y),
    ec_succ X (1 / 2) n (fun a b => indZero a * indPos b) (fun x _ => gLex n x),
    ec_succ X (1 / 2) n (fun a b => indZero a * indZero b) (fun x y => gLex n x * gLex n y), ec1_m, ec1_m, ec1_m, ec1_m,
    show expectCorr (fun _ : Fin n => X) (1 / 2) (fun _ _ => 1) = 1 by rw [expectCorr_left, expectProd_const],
    show expectCorr (fun _ : Fin n => X) (1 / 2) (fun _ y => gLex n y) = 1 / 2 by
      rw [expectCorr_right]; exact ep_gLx X hpos n,
    show expectCorr (fun _ : Fin n => X) (1 / 2) (fun x _ => gLex n x) = 1 / 2 by
      rw [expectCorr_left]; exact ep_gLx X hpos n,
    hp2, hz2, hpz, hzp, X.expect_const 0, hpos]; ring
/-- Counterexample: `BorellGaussianIsoperimetry (1/2) Λ` fails at `Λ(1/2)=1/3` on `stdBinomEnsemble` via `gLex 2`. -/
theorem not_borellGaussianIsoperimetry_of_balanced_half (Λ : ℝ → ℝ) (hΛ : Λ (1 / 2) = borellBalancedStab01 (1 / 2)) :
    ¬ BorellGaussianIsoperimetry (1 / 2) Λ (fun m n => stdBinomEnsemble (m + 1) n) ∧
    ¬ BorellGaussianIsoperimetry (1 / 2) Λ stdBinomEnsemble := by
  have hhalf : borellBalancedStab01 (1 / 2) = 1 / 3 := by
    unfold borellBalancedStab01; have hpm := half_stability_hierarchy.1; unfold borellBalancedStabPM at hpm
    have h4 : 4 * (1 / (2 * Real.pi) * Real.arcsin (1 / 2)) = 2 / Real.pi * Real.arcsin (1 / 2) := (by ring); linarith
  constructor
  · intro hB; obtain ⟨m, hm⟩ := hB.gaussian_bound (1 / 400) (by norm_num)
    have hm2 := hm 2 (gLex 2) (gLex_mem_Icc 2); have hpos := ep_bin m; have hp0_le := p0_bin m
    have hp0_nn : 0 ≤ (stdBinomRV (m + 1)).expect indZero := FinRV.expect_nonneg _ fun t => by
      unfold indZero; split_ifs <;> norm_num
    have hmean : expectProd (fun _ : Fin 2 => stdBinomRV (m + 1)) (gLex 2) = 1 / 2 := ep_gLx _ hpos 2
    have h0 : ensembleNoiseStab (fun _ : Fin 0 => stdBinomRV (m + 1)) (1 / 2) (gLex 0) = 1 / 4 := by
      unfold ensembleNoiseStab gLex; change expectCorr _ (1 / 2) (fun _ _ => (1 / 2 : ℝ) * (1 / 2 : ℝ)) = 1 / 4
      rw [expectCorr_left, expectProd_const]; norm_num
    have h1 := ens_gLx (stdBinomRV (m + 1)) hpos 0; have h2 := ens_gLx (stdBinomRV (m + 1)) hpos 1
    rw [h0] at h1; rw [h1] at h2
    have h43 : 43 / 128 ≤ ensembleNoiseStab (fun _ : Fin 2 => stdBinomRV (m + 1)) (1 / 2) (gLex 2) := by
      have hp3 : (stdBinomRV (m + 1)).expect indZero ^ 3 ≤ 1 / 8 := (by nlinarith)
      change _ ≤ ensembleNoiseStab (fun _ : Fin 2 => stdBinomRV (m + 1)) (1 / 2) (gLex 2); linarith
    change ensembleNoiseStab (fun _ : Fin 2 => stdBinomRV (m + 1)) (1 / 2) (gLex 2) ≤
      Λ (expectProd (fun _ : Fin 2 => stdBinomRV (m + 1)) (gLex 2)) + 1 / 400 at hm2
    rw [hmean, hΛ, hhalf] at hm2; linarith
  · intro hB; obtain ⟨C, B₃, _, _, hhc, _⟩ := hB.uniform_hypercontractive
    have hstd := (hhc 0 1 0).second_moment_one; have hzero : (stdBinomEnsemble 0 1 0).expect (fun t => t ^ 2) = 0 := by
      change (stdBinomRV 0).expect (fun t => t ^ 2) = 0; rw [stdBinomRV_expect_eq 0]; simp [expectProd]
    linarith
private lemma b_bin_hc : ∃ C B₃ : ℝ, 3 ≤ C ∧ 1 ≤ B₃ ∧
      (∀ m n (i : Fin n), IsHypercontractive24 (stdBinomEnsemble (m + 1) n i) C) ∧
      (∀ m n (i : Fin n), (stdBinomEnsemble (m + 1) n i).expect (fun t => |t| ^ 3) ≤ B₃) := by
  refine ⟨3, 2, by norm_num, by norm_num,
    fun m _ _ => stdBinomRV_hypercontractive (Nat.succ_pos m), fun m _ _ => ?_⟩
  change (stdBinomRV (m + 1)).expect (fun t => |t| ^ 3) ≤ 2
  have h1 := (stdBinomRV_isStandard (Nat.succ_pos m)).expect_abs_cube_le_sqrt
    (stdBinomRV_fourth_moment_le_three (Nat.succ_pos m))
  exact h1.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
/-- Valid `MOO10.BorellGaussianIsoperimetry` instance at `ρ = 0` (`Λ μ = μ^2`). -/
theorem borellGaussianIsoperimetry_zero :
    BorellGaussianIsoperimetry 0 (fun μ => μ ^ 2) (fun m n => stdBinomEnsemble (m + 1) n) where
  uniform_hypercontractive := b_bin_hc
  ceiling_cont := fun μ ε hε => ⟨min 1 (ε / (2 * |μ| + 2)), lt_min zero_lt_one (by positivity), fun μ' h => by
    have hsum : |μ' + μ| ≤ 2 * |μ| + 2 := (abs_add_le (μ' - μ) (2 * μ)).trans_eq' (by ring_nf) |>.trans (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [h.trans (min_le_left _ _)])
    have hmul := (mul_le_mul (h.trans (min_le_right _ _)) hsum (abs_nonneg _)
      (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
    linarith [(abs_le.1 (by rw [← abs_mul, show (μ' - μ) * (μ' + μ) = μ' ^ 2 - μ ^ 2 by ring] at hmul; exact hmul)).2]⟩
  gaussian_bound := fun ε hε => ⟨0, fun n g _ => by
    unfold ensembleNoiseStab expectCorr expectProd corrProb prodProb
    simp_rw [fun ω ω' : SampleSpace (stdBinomEnsemble 1 n) => show (∏ i : Fin n,
      corrProb1 (stdBinomEnsemble 1 n i) 0 (ω i) (ω' i)) = (∏ i : Fin n, (stdBinomEnsemble 1 n i).prob (ω i)) *
      (∏ i : Fin n, (stdBinomEnsemble 1 n i).prob (ω' i)) by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by unfold corrProb1; simp]
    rw [show ∑ ω, ∑ ω', (∏ i, (stdBinomEnsemble 1 n i).prob (ω i)) * (∏ i, (stdBinomEnsemble 1 n i).prob (ω' i)) *
      (g (prodVal _ ω) * g (prodVal _ ω')) = (∑ ω, (∏ i, (stdBinomEnsemble 1 n i).prob (ω i)) *
      g (prodVal _ ω)) ^ 2 by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun ω _ => ?_; rw [Finset.mul_sum];
        exact Finset.sum_congr rfl fun ω' _ => by ring]; linarith⟩
/-- Valid trivial upper-bound `MOO10.BorellGaussianIsoperimetry` instance (`Λ ≡ 1`) for `0 ≤ ρ ≤ 1`. -/
theorem borellGaussianIsoperimetry_trivial_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    BorellGaussianIsoperimetry ρ (fun _ => 1) (fun m n => stdBinomEnsemble (m + 1) n) where
  uniform_hypercontractive := b_bin_hc
  ceiling_cont := fun _ ε hε => ⟨1, zero_lt_one, fun _ _ => by linarith⟩
  gaussian_bound := fun ε hε => ⟨0, fun n g hg => by
    have hbd : ensembleNoiseStab (stdBinomEnsemble 1 n) ρ g ≤ 1 := by
      unfold ensembleNoiseStab expectCorr
      have h1 : ∑ ω, ∑ ω', corrProb (stdBinomEnsemble 1 n) ρ ω ω' * (g (prodVal _ ω) * g (prodVal _ ω')) ≤ ∑ ω, ∑ ω',
        corrProb (stdBinomEnsemble 1 n) ρ ω ω' * 1 :=
        Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left (by
          nlinarith [hg (prodVal (stdBinomEnsemble 1 n) ω),
          hg (prodVal (stdBinomEnsemble 1 n) ω')]) (corrProb_nonneg _ hρ0 hρ1 ω ω')
      exact h1.trans_eq (by simp_rw [mul_one, sum_corrProb_right]; exact sum_prodProb _)
    linarith⟩
private lemma int_abs3_le4 : ∫ z : ℝ, |z| ^ 3 ∂stdGaussian ≤ 4 := by
  have hint4 : Integrable (fun z : ℝ => z ^ 4) stdGaussian :=
    (integrable_abs_pow_stdGaussian 4).mono' (by fun_prop) (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_pow])
  have hle := integral_mono (integrable_abs_pow_stdGaussian 3) ((integrable_const 1).add hint4) fun z => by
    dsimp only [Pi.add_apply];
    have h4 : z ^ 4 = |z| ^ 4 := (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs])
    rcases le_total |z| 1 with h | h
    · have h31 : |z| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg z) h; linarith [h31, sq_nonneg (z ^ 2)]
    · have hc : |z| ^ 3 ≤ |z| ^ 4 := (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq' (mul_one _)
      |>.trans_eq (pow_succ |z| 3).symm; linarith [h4, hc]
  simp only [Pi.add_apply] at hle; have hrhs : ∫ z : ℝ, (1 + z ^ 4) ∂stdGaussian = 4 := by
    rw [integral_add (integrable_const 1) hint4, integral_const, integral_stdGaussian_pow4]; simp; norm_num
  linarith [hle, hrhs]
private lemma tb3_growth {ψ ψ₁ ψ₂ : ℝ → ℝ} {C₃ : ℝ} (hψ : HasTaylorBound3 ψ ψ₁ ψ₂ C₃) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |ψ t| ≤ K * (1 + |t| ^ 3) := by
  have hC₃ := hψ.const_nonneg; refine ⟨|ψ 0| + |ψ₁ 0| + (1 / 2) * |ψ₂ 0| + C₃ / 6, by positivity, fun t => ?_⟩
  have hrem := hψ.remainder_le 0 t; rw [zero_add] at hrem
  have htri := (abs_sub_le (ψ t) (ψ 0 + ψ₁ 0 * t + (1 / 2) * ψ₂ 0 * t ^ 2) 0).trans' le_rfl
  have h2' : |ψ 0 + ψ₁ 0 * t + (1 / 2) * ψ₂ 0 * t ^ 2| ≤ |ψ 0| + |ψ₁ 0| * |t| + (1 / 2) * |ψ₂ 0| * t ^ 2 :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (by rw [abs_mul]))
      (by rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_sq]))
  have ht1 : |t| ≤ 1 + |t| ^ 3 := (by rcases le_total |t| 1 with h | h <;> nlinarith [sq_nonneg |t|, abs_nonneg t])
  have ht2 : t ^ 2 ≤ 1 + |t| ^ 3 := by
    rw [← sq_abs t]; rcases le_total |t| 1 with h | h <;> nlinarith [sq_nonneg |t|, abs_nonneg t]
  have h1 : |ψ t| ≤ |ψ 0| + |ψ₁ 0| * |t| + (1 / 2) * |ψ₂ 0| * t ^ 2 + (C₃ / 6) * |t| ^ 3 := by
    have ha := abs_add_le (ψ t - (ψ 0 + ψ₁ 0 * t + (1 / 2) * ψ₂ 0 * t ^ 2)) (ψ 0 + ψ₁ 0 * t + (1 / 2) * ψ₂ 0 * t ^ 2)
    rw [sub_add_cancel] at ha; linarith
  nlinarith [abs_nonneg (ψ 0), abs_nonneg (ψ₁ 0), abs_nonneg (ψ₂ 0), pow_nonneg (abs_nonneg t) 3]
private lemma int_poly_pi (n : ℕ) : Integrable (fun x : Fin n → ℝ => ∏ i : Fin n, (1 +
  |x i| ^ 3)) (stdGaussianPi n) := by
  unfold stdGaussianPi; exact Integrable.fin_nat_prod (f := fun _ t => 1 + |t| ^ 3) fun _ =>
    (integrable_const 1).add (integrable_abs_pow_stdGaussian 3)
private lemma one_add3_le (t : ℝ) : (1 + |t|) ^ 3 ≤ 4 * (1 + |t| ^ 3) := by
  nlinarith [sq_nonneg (|t| - 1), abs_nonneg t]
private noncomputable def polyL1 {n : ℕ} (Q : Finset (Fin n) → ℝ) : ℝ := ∑ S : Finset (Fin n), |Q S|
private lemma meas_evalP {n : ℕ} (Q : Finset (Fin n) → ℝ) : Measurable (evalPoly Q) := by
  unfold evalPoly monomial; fun_prop
private lemma cont_evalP {n : ℕ} (Q : Finset (Fin n) → ℝ) : Continuous (evalPoly Q) := by
  unfold evalPoly monomial; fun_prop
private lemma evalP_abs_le {n : ℕ} (Q : Finset (Fin n) → ℝ) (y : Fin n → ℝ) : |evalPoly Q y| ≤ polyL1 Q * ∏ i : Fin n,
  (1 + |y i|) := by
  have hmono : ∀ S : Finset (Fin n), |monomial S y| ≤ ∏ i : Fin n, (1 + |y i|) := fun S => by
    unfold monomial; rw [Finset.abs_prod, ← Finset.univ_inter S, ← Finset.prod_ite_mem]
    exact fp_le (fun _ => by split_ifs <;> positivity) fun i => by split_ifs <;> linarith [abs_nonneg (y i)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; unfold polyL1; rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun S _ => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hmono S) (abs_nonneg _))
private lemma int_tb3_poly {n : ℕ} {ψ ψ₁ ψ₂ : ℝ → ℝ} {C₃ : ℝ}
    (hψ : HasTaylorBound3 ψ ψ₁ ψ₂ C₃) (hψm : Measurable ψ) (P : Finset (Fin n) → ℝ) :
    Integrable (fun x : Fin n → ℝ => ψ (evalPoly P x)) (stdGaussianPi n) := by
  obtain ⟨K, hK, hbd⟩ := tb3_growth hψ; have hL1_nn : 0 ≤ polyL1 P := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpow3 : ∀ x : Fin n → ℝ, |evalPoly P x| ^ 3 ≤ polyL1 P ^ 3 * 4 ^ n * ∏ i : Fin n, (1 + |x i| ^ 3) := fun x => by
    have h1 := (pow_le_pow_left₀ (abs_nonneg _) (evalP_abs_le P x) 3).trans_eq (by rw [mul_pow, ← Finset.prod_pow])
    have hprod : ∏ i : Fin n, (1 + |x i|) ^ 3 ≤ 4 ^ n * ∏ i : Fin n, (1 + |x i| ^ 3) :=
      (fp_le (fun _ => by positivity) fun i => one_add3_le (x i)).trans_eq (by simp [Finset.prod_mul_distrib])
    exact h1.trans ((mul_le_mul_of_nonneg_left hprod (pow_nonneg hL1_nn 3)).trans_eq (by ring))
  have hprod_ge1 : ∀ x : Fin n → ℝ, 1 ≤ ∏ i : Fin n, (1 + |x i| ^ 3) := fun x =>
    (fp_le (fun _ => zero_le_one) fun i => by linarith [pow_nonneg (abs_nonneg (x i)) 3]).trans_eq' (by simp)
  have hpoly0 : 0 ≤ polyL1 P ^ 3 * 4 ^ n := (by positivity)
  refine ((int_poly_pi n).const_mul (K * (1 + polyL1 P ^ 3 * 4 ^ n))).mono'
    (hψm.comp (meas_evalP P)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hle : 1 + |evalPoly P x| ^ 3 ≤ (1 + polyL1 P ^ 3 * 4 ^ n) * ∏ i : Fin n, (1 + |x i| ^ 3) := by
    nlinarith [hpow3 x, hprod_ge1 x]
  rw [Real.norm_eq_abs]; exact (hbd _).trans ((mul_le_mul_of_nonneg_left hle hK).trans_eq (by ring))
private lemma int_tb3_aff {ψ ψ₁ ψ₂ : ℝ → ℝ} {C₃ : ℝ} (hψ : HasTaylorBound3 ψ ψ₁ ψ₂ C₃) (hψm : Measurable ψ) (u v : ℝ) :
    Integrable (fun t : ℝ => ψ (u + v * t)) stdGaussian := by
  obtain ⟨K, hK, hbd⟩ := tb3_growth hψ
  refine (((integrable_const (1 + 4 * |u| ^ 3)).add ((integrable_abs_pow_stdGaussian 3).const_mul (4 * |v| ^
    3))).const_mul K).mono'
    (hψm.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have hsum : (|u| + |v| * |t|) ^ 3 ≤ 4 * |u| ^ 3 + 4 * |v| ^ 3 * |t| ^ 3 := by
    have : 0 ≤ 3 * (|u| - |v| * |t|) ^ 2 * (|u| + |v| * |t|) := (by positivity); linarith
  have htri : |u + v * t| ^ 3 ≤ 4 * |u| ^ 3 + 4 * |v| ^ 3 * |t| ^ 3 :=
    (pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le u (v * t)).trans (by rw [abs_mul])) 3).trans hsum
  change |ψ (u + v * t)| ≤ K * ((1 + 4 * |u| ^ 3) + 4 * |v| ^ 3 * |t| ^ 3);
  exact (hbd _).trans (mul_le_mul_of_nonneg_left (by linarith [htri]) hK)
private lemma gR_map_stdGau (v₀ : ℝ≥0) : gaussianReal 0 v₀ = stdGaussian.map (√(v₀ : ℝ) * ·) := by
  rw [stdGaussian, gaussianReal_map_const_mul, mul_zero]; congr 1; ext; simp
private lemma int_tb3_gR {ψ ψ₁ ψ₂ : ℝ →
  ℝ} {C₃ : ℝ} (hψ : HasTaylorBound3 ψ ψ₁ ψ₂ C₃) (hψm : Measurable ψ) (w v : ℝ) (v₀ : ℝ≥0) :
    Integrable (fun z : ℝ => ψ (w + v * z)) (gaussianReal 0 v₀) := by
  rw [gR_map_stdGau]; exact (integrable_map_measure (hψm.comp (by fun_prop)).aestronglyMeasurable (by fun_prop)).2
    (by simpa only [Function.comp_def, mul_assoc] using int_tb3_aff hψ hψm w (v * √(v₀ : ℝ)))
private lemma rad_vs_gau {ψ ψ₁ ψ₂ : ℝ → ℝ} {C₃ : ℝ} (hψ : HasTaylorBound3 ψ ψ₁ ψ₂ C₃) (hψm : Measurable ψ) (w v : ℝ) :
    |rademacherRV.expect (fun b => ψ (w + v * b)) - ∫ a : ℝ, ψ (w + v * a) ∂stdGaussian| ≤ (5 * C₃ / 6) * |v| ^ 3 := by
  let poly : ℝ → ℝ := fun t => ψ w + (ψ₁ w * v) * t + ((1 / 2) * ψ₂ w * v ^ 2) * t ^ 2;
  let rem : ℝ → ℝ := fun t => ψ (w + v * t) - poly t
  have hrem_bd : ∀ t, |rem t| ≤ (C₃ / 6) * |v| ^ 3 * |t| ^ 3 := fun t => by
    have h1 := hψ.remainder_le w (v * t);
    rw [show ψ w + ψ₁ w * (v * t) + 1 / 2 * ψ₂ w * (v * t) ^ 2 = poly t by dsimp [poly]; ring] at h1
    simpa [rem, abs_mul, mul_pow] using h1.trans_eq (by rw [abs_mul, mul_pow]; ring)
  have hrad_poly : rademacherRV.expect poly = ψ w + (1 / 2) * ψ₂ w * v ^ 2 := by
    change rademacherRV.expect (fun t => ψ w + (ψ₁ w * v) * t + ((1 / 2) * ψ₂ w * v ^ 2) * t ^ 2) = _
    rw [rademacherRV.expect_add, rademacherRV.expect_add, rademacherRV.expect_const, rademacherRV.expect_const_mul,
      rademacherRV.expect_const_mul, rademacherRV_isStandard.mean_zero, rademacherRV_isStandard.second_moment_one]; ring
  have hpoly_int1 : Integrable (fun t : ℝ => ψ w + (ψ₁ w * v) * t) stdGaussian :=
    (integrable_const _).add (int_id_gau.const_mul _)
  have hpoly_int2 : Integrable (fun t : ℝ => ((1 / 2) * ψ₂ w * v ^ 2) * t ^ 2) stdGaussian := int_sq_gau.const_mul _
  have hint_rem : Integrable rem stdGaussian := ((integrable_abs_pow_stdGaussian 3).const_mul ((C₃ / 6) *
    |v| ^ 3)).mono'
    ((hψm.comp (by fun_prop)).sub (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs]; exact hrem_bd t)
  have hgau_poly : ∫ a : ℝ, poly a ∂stdGaussian = ψ w + (1 / 2) * ψ₂ w * v ^ 2 := by
    change ∫ a : ℝ, (ψ w + (ψ₁ w * v) * a) + ((1 / 2) * ψ₂ w * v ^ 2) * a ^ 2 ∂stdGaussian = _
    rw [integral_add hpoly_int1 hpoly_int2, integral_add (integrable_const _) (int_id_gau.const_mul _),
      integral_const_mul, integral_const_mul, integral_stdGaussian_id, integral_stdGaussian_sq]; simp
  have heq : rademacherRV.expect (fun b => ψ (w + v * b)) - ∫ a : ℝ, ψ (w + v * a) ∂stdGaussian =
    rademacherRV.expect rem - ∫ a : ℝ, rem a ∂stdGaussian := by
    have h1 := rademacherRV.expect_sub (fun b => ψ (w + v * b)) poly
    have h2 := integral_sub (int_tb3_aff hψ hψm w v) (hpoly_int1.add hpoly_int2)
    have h1' : rademacherRV.expect rem = rademacherRV.expect (fun b => ψ (w + v * b)) - rademacherRV.expect poly := h1
    have h2' : ∫ a : ℝ, rem a ∂stdGaussian = (∫ a : ℝ, ψ (w + v * a) ∂stdGaussian) - ∫ a : ℝ, poly a ∂stdGaussian := h2
    linarith
  have hrad_bd : |rademacherRV.expect rem| ≤ (C₃ / 6) * |v| ^ 3 :=
    (rademacherRV.abs_expect_le rem).trans (by
      have := rademacherRV.expect_mono hrem_bd;
      rwa [rademacherRV.expect_const_mul, rademacherRV_abs_third_moment, mul_one] at this)
  have hgau_bd : |∫ a : ℝ, rem a ∂stdGaussian| ≤ (C₃ / 6) * |v| ^ 3 * 4 := by
    have h2 := integral_mono hint_rem.abs ((integrable_abs_pow_stdGaussian 3).const_mul _) hrem_bd;
    rw [integral_const_mul] at h2; exact (Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm rem).trans
      (h2.trans (mul_le_mul_of_nonneg_left int_abs3_le4 (by have := hψ.const_nonneg; positivity))))
  rw [heq]; exact (abs_sub _ _).trans (by linarith)
private noncomputable def hybE (ψ : ℝ → ℝ) (u v : ℝ) (k l : ℕ) : ℝ :=
  expectProd (rademacherEnsemble k) fun x => ∫ z : ℝ, ψ (u + v * (∑ i : Fin k, x i + z)) ∂(gaussianReal 0 (l : ℝ≥0))
private lemma abs_expProd_le {n : ℕ} (E : Ensemble n) (F : (Fin n → ℝ) → ℝ) :
    |expectProd E F| ≤ expectProd E (fun x => |F x|) := by
  unfold expectProd; exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun ω _ => by
    rw [abs_mul, abs_of_nonneg (prodProb_nonneg E ω)])
private lemma hybExpect_step {ψ ψ₁ ψ₂ : ℝ → ℝ} {C₃ : ℝ}
    (hψ : HasTaylorBound3 ψ ψ₁ ψ₂ C₃) (hψm : Measurable ψ) (u v : ℝ) (k l : ℕ) :
    |hybE ψ u v (k + 1) l - hybE ψ u v k (l + 1)| ≤ (5 * C₃ / 6) * |v| ^ 3 := by
  let R := rademacherEnsemble k; let μ := gaussianReal 0 (l : ℝ≥0)
  have hint_z : ∀ w : ℝ, Integrable (fun z : ℝ => ψ (w + v * z)) μ := fun w => int_tb3_gR hψ hψm w v (l : ℝ≥0)
  have hconv : gaussianReal 0 ((l + 1 : ℕ) : ℝ≥0) = μ ∗ stdGaussian := by
    rw [stdGaussian, gaussianReal_conv_gaussianReal, zero_add]; congr 1; ext; push_cast; ring
  have hprod_int : ∀ x : Fin k → ℝ, Integrable (fun p : ℝ × ℝ => ψ (u + v * (∑ i, x i + p.1) + v *
    p.2)) (μ.prod stdGaussian) := fun x => by
    have hadd := int_tb3_gR hψ hψm (u + v * ∑ i, x i) v ((l + 1 : ℕ) : ℝ≥0); rw [hconv, Measure.conv] at hadd
    exact ((integrable_map_measure (hψm.comp (by fun_prop)).aestronglyMeasurable (by fun_prop)).1
      hadd).congr (ae_of_all _ fun p => by simp only [Function.comp_def]; ring_nf)
  have h1 : hybE ψ u v (k + 1) l = expectProd R fun x => ∫ z : ℝ, rademacherRV.expect (fun b => ψ (u + v *
    (∑ i, x i + z) + v * b)) ∂μ := by
    unfold hybE; rw [expectProd_cons]; refine Finset.sum_congr rfl fun ω _ => ?_; congr 1
    have hpt_z : ∀ b, ∫ z : ℝ, ψ (u + v * (∑ i, Fin.cons b (prodVal R ω) i + z)) ∂μ = ∫ z : ℝ, ψ ((u + v * ∑ i,
      prodVal R ω i + v * b) + v * z) ∂μ := fun b =>
      integral_congr_ae (ae_of_all _ fun z => congrArg ψ (by
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring))
    change rademacherRV.expect (fun b => ∫ z, ψ (u + v * (∑ i, Fin.cons b (prodVal R ω) i + z)) ∂μ) = _
    simp_rw [hpt_z]; unfold FinRV.expect; simp_rw [← integral_const_mul];
    rw [← MeasureTheory.integral_finsetSum _ fun _ _ => (hint_z _).const_mul _]
    exact integral_congr_ae (ae_of_all _ fun z => Finset.sum_congr rfl fun _ _ => congrArg _ (congrArg ψ (by ring)))
  have h2 : hybE ψ u v k (l + 1) = expectProd R fun x => ∫ z : ℝ, ∫ a : ℝ, ψ (u + v * (∑ i, x i + z) + v *
    a) ∂stdGaussian ∂μ := by
    unfold hybE; refine Finset.sum_congr rfl fun ω _ => ?_; congr 1; dsimp only
    have hmeas_f : Measurable (fun z : ℝ => ψ (u + v * (∑ i, prodVal R ω i + z))) := hψm.comp (by fun_prop)
    rw [hconv, Measure.conv, integral_map measurable_add.aemeasurable hmeas_f.aestronglyMeasurable,
      integral_prod _ ((hprod_int (prodVal R ω)).congr (ae_of_all _ fun _ => congrArg ψ (by ring)))]
    exact integral_congr_ae (ae_of_all _ fun _ => integral_congr_ae (ae_of_all _ fun _ => congrArg ψ (by ring)))
  rw [h1, h2, ← expectProd_sub];
  refine (abs_expProd_le _ _).trans ((expectProd_mono _ fun x => ?_).trans_eq (expectProd_const _ _))
  have hiA : Integrable (fun z => rademacherRV.expect (fun b => ψ (u + v * (∑ i, x i + z) + v * b))) μ := by
    unfold FinRV.expect; refine MeasureTheory.integrable_finsetSum _ fun idx _ => ?_
    rw [show (fun z => rademacherRV.prob idx * ψ (u + v * (∑ i, x i + z) + v * rademacherRV.val idx)) =
        fun z => rademacherRV.prob idx * ψ ((u + v * ∑ i, x i + v * rademacherRV.val idx) + v *
          z) from funext fun z => by ring_nf]
    exact (hint_z _).const_mul _
  have hiB : Integrable (fun z => ∫ a, ψ (u + v * (∑ i, x i + z) + v * a) ∂stdGaussian) μ :=
    (hprod_int x).integral_prod_left
  rw [← integral_sub hiA hiB]; exact (Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans
    ((integral_mono (hiA.sub hiB).abs (integrable_const _) fun z =>
      rad_vs_gau hψ hψm (u + v * (∑ i, x i + z)) v).trans_eq (by simp)))
/-- 1D CLT error for `stdBinomRV m` vs. `stdGaussian` against `HasTaylorBound3` test functions. -/
lemma stdBinom_vs_stdGaussian_taylor3 {ψ ψ₁ ψ₂ : ℝ → ℝ} {C₃ : ℝ}
    (hψ : HasTaylorBound3 ψ ψ₁ ψ₂ C₃) (hψm : Measurable ψ) {m : ℕ} (hm : 1 ≤ m) (u c : ℝ) :
    |(stdBinomRV m).expect (fun t => ψ (u + t * c)) - ∫ t : ℝ, ψ (u + t * c) ∂stdGaussian| ≤
      (5 * C₃ / 6) * |c| ^ 3 / √(m : ℝ) := by
  let v := (√(m : ℝ))⁻¹ * c
  have hchain : ∀ k l : ℕ, |hybE ψ u v (k + l) 0 - hybE ψ u v k l| ≤ (l : ℝ) * ((5 * C₃ / 6) * |v| ^ 3) := by
    intro k l; revert k; induction l with
    | zero => intro k; simp
    | succ l ih =>
      intro k; have h1 := ih (k + 1); have h2 := hybExpect_step hψ hψm u v k l
      have htri := abs_sub_le (hybE ψ u v (k + (l + 1)) 0) (hybE ψ u v (k + 1) l) (hybE ψ u v k (l + 1))
      rw [show k + (l + 1) = (k + 1) + l by omega] at htri ⊢; push_cast; linarith
  have hm0 := hchain 0 m; rw [zero_add] at hm0
  have hLHS : hybE ψ u v m 0 = (stdBinomRV m).expect (fun t => ψ (u + t * c)) := by
    unfold hybE; rw [stdBinomRV_expect_eq m]; congr 1; ext x;
    rw [Nat.cast_zero, gaussianReal_zero_var, integral_dirac]; simp [v]; ring_nf
  have hRHS : hybE ψ u v 0 m = ∫ t : ℝ, ψ (u + t * c) ∂stdGaussian := by
    unfold hybE; rw [expectProd_zero, gR_map_stdGau]
    have hmeas_f : Measurable (fun z : ℝ => ψ (u + v * (∑ i : Fin 0, Fin.elim0 i + z))) := hψm.comp (by fun_prop)
    rw [integral_map (measurable_const_mul _).aemeasurable hmeas_f.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun t => congrArg ψ ?_)
    have hsr0 : √(m : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hm)).ne'
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, v, NNReal.coe_natCast]; field_simp [hsr0]
  rw [hLHS, hRHS] at hm0; refine hm0.trans_eq ?_; have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [show |v| ^ 3 = (√(m : ℝ))⁻¹ ^ 3 * |c| ^ 3 by dsimp [v]; rw [abs_mul, abs_of_nonneg (by positivity), mul_pow]]
  field_simp [(Real.sqrt_pos.2 hmpos).ne']; rw [pow_three, Real.sq_sqrt hmpos.le]; ring
private noncomputable def cltC : ℕ → ℝ
  | 0 => 0
  | n + 1 => (5 / 6) * 12 ^ n + 20 * cltC n
private lemma cltDC_nn : ∀ n : ℕ, 0 ≤ cltC n
  | 0 => by simp [cltC]
  | n + 1 => by have := cltDC_nn n; rw [cltC]; positivity
private lemma polyL1_sp {n : ℕ} (Q : Finset (Fin (n + 1)) → ℝ) :
    polyL1 (polyHeadFree Q) + polyL1 (polyHeadCoeff Q) = polyL1 Q := by
  let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩
  have hnot0 : ∀ S : Finset (Fin n), (0 : Fin (n + 1)) ∉ S.map emb := fun S h0 => by
    rcases Finset.mem_map.1 h0 with ⟨j, _, hj⟩; exact Fin.succ_ne_zero j hj
  unfold polyL1 polyHeadFree polyHeadCoeff
  conv_rhs =>
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun T : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ T), add_comm]
  congr 1
  · refine Finset.sum_bij (fun S _ => S.map emb)
      (fun S _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot0 S⟩)
      (fun _ _ _ _ h => (Finset.map_inj (f := emb)).1 h) (fun T hT => ?_) (fun _ _ => rfl)
    have h0T : (0 : Fin (n + 1)) ∉ T := (Finset.mem_filter.1 hT).2
    refine ⟨Finset.univ.filter (fun j : Fin n => j.succ ∈ T), Finset.mem_univ _, ?_⟩
    ext k; cases k using Fin.cases with | zero => simp [emb, h0T] | succ j => simp [emb]
  · refine Finset.sum_bij (fun S _ => insert 0 (S.map emb))
      (fun S _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
      (fun S₁ _ S₂ _ hEq => ?_) (fun T hT => ?_) (fun _ _ => rfl)
    · have h1 := congrArg (fun R => R.erase 0) hEq
      rw [Finset.erase_insert (hnot0 S₁), Finset.erase_insert (hnot0 S₂)] at h1; exact (Finset.map_inj (f := emb)).1 h1
    · refine ⟨Finset.univ.filter (fun j : Fin n => j.succ ∈ T), Finset.mem_univ _, ?_⟩
      ext k; cases k using Fin.cases with
      | zero => simp [emb, (Finset.mem_filter.1 hT).2] | succ j => simp [emb]
private lemma expProd_bin3 {n m : ℕ} (hm : 1 ≤ m) (Q : Finset (Fin n) → ℝ) :
    expectProd (stdBinomEnsemble m n) (fun y => |evalPoly Q y| ^ 3) ≤ (polyL1 Q) ^ 3 * 12 ^ n := by
  have hpt : ∀ y : Fin n → ℝ, |evalPoly Q y| ^ 3 ≤ (polyL1 Q) ^ 3 * ∏ i : Fin n, (1 + |y i|) ^ 3 := fun y =>
    (pow_le_pow_left₀ (abs_nonneg _) (evalP_abs_le Q y) 3).trans_eq (by rw [mul_pow, ← Finset.prod_pow])
  have hprod_le : ∀ k : ℕ, expectProd (stdBinomEnsemble m k) (fun y => ∏ i : Fin k, (1 + |y i|) ^ 3) ≤ 12 ^ k := by
    intro k; induction k with
    | zero => rw [expectProd_zero]; simp
    | succ k ih =>
      rw [expectProd_cons]; have h1_rv : (stdBinomRV m).expect (fun t => (1 + |t|) ^ 3) ≤ 12 := by
        have h2 : (stdBinomRV m).expect (fun t => |t| ^ 3) ≤ 2 :=
          ((stdBinomRV_isStandard hm).expect_abs_cube_le_sqrt (stdBinomRV_fourth_moment_le_three hm)).trans
            (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
        have hmono := (stdBinomRV m).expect_mono one_add3_le
        rw [(stdBinomRV m).expect_const_mul, (stdBinomRV m).expect_add, (stdBinomRV m).expect_const] at hmono; linarith
      have hstep : ∀ y : Fin k → ℝ, (stdBinomRV m).expect (fun a => ∏ i : Fin (k + 1), (1 +
        |(Fin.cons a y : Fin (k + 1) → ℝ) i|) ^ 3) ≤ 12 * ∏ i : Fin k, (1 + |y i|) ^ 3 := fun y => by
        rw [show (fun a : ℝ => ∏ i : Fin (k + 1), (1 + |(Fin.cons a y : Fin (k + 1) → ℝ) i|) ^ 3) =
            fun a => (∏ i : Fin k, (1 + |y i|) ^ 3) * (1 + |a|) ^ 3 from funext fun a => by
              rw [Fin.prod_univ_succ]; simp [mul_comm],
          (stdBinomRV m).expect_const_mul]
        exact (mul_le_mul_of_nonneg_left h1_rv (Finset.prod_nonneg fun _ _ => by positivity)).trans_eq (by ring)
      exact ((expectProd_mono _ hstep).trans_eq (expectProd_const_mul _ _ _)).trans
        (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left ih (by norm_num))
  exact (expectProd_mono _ hpt).trans ((expectProd_const_mul _ _ _).le.trans
    (mul_le_mul_of_nonneg_left (hprod_le n) (pow_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) 3)))
/-- `n`-D CLT bound for `stdBinomEnsemble m n` vs. `stdGaussianPi n` on `ψ ∘ evalPoly Q`. -/
lemma stdBinomEnsemble_vs_stdGaussianPi_taylor3 {ψ ψ₁ ψ₂ : ℝ → ℝ} {C₃ : ℝ}
    (hψ : HasTaylorBound3 ψ ψ₁ ψ₂ C₃) (hψm : Measurable ψ) {m : ℕ} (hm : 1 ≤ m) : ∀ (n : ℕ) (Q : Finset (Fin n) → ℝ),
      |expectProd (stdBinomEnsemble m n) (fun x => ψ (evalPoly Q x)) - ∫ x, ψ (evalPoly Q x) ∂(stdGaussianPi n)| ≤
        cltC n * C₃ * (polyL1 Q) ^ 3 / √(m : ℝ)
  | 0, Q => by
    rw [expectProd_zero, show (fun x : Fin 0 → ℝ => ψ (evalPoly Q x)) = fun _ => ψ (evalPoly Q Fin.elim0) from
      funext fun x => by congr 2; ext i; exact Fin.elim0 i, integral_const]; simp [cltC]
  | n + 1, Q => by
    let U := polyHeadFree Q; let V := polyHeadCoeff Q; let μ := stdBinomEnsemble m n; let γ := stdGaussianPi n
    let rv := stdBinomRV m; have hL1 := polyL1_sp Q
    have hU_nn : 0 ≤ polyL1 U := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hV_nn : 0 ≤ polyL1 V := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hQ_nn : 0 ≤ polyL1 Q := (by linarith); have hC₃ := hψ.const_nonneg; have hm_Q := meas_evalP Q
    let E := cltC n * C₃ * (polyL1 Q) ^ 3 / √(m : ℝ)
    have hstep1 : |expectProd (stdBinomEnsemble m (n + 1)) (fun x => ψ (evalPoly Q x)) -
        expectProd μ (fun y => ∫ a : ℝ, ψ (evalPoly U y + a * evalPoly V y) ∂stdGaussian)| ≤
          (5 / 6) * 12 ^ n * C₃ * (polyL1 Q) ^ 3 / √(m : ℝ) := by
      rw [expectProd_cons]; change |expectProd μ (fun y => rv.expect (fun a => ψ (evalPoly Q (Fin.cons a y)))) - _| ≤ _
      simp_rw [fun y => show rv.expect (fun a => ψ (evalPoly Q (Fin.cons a y))) =
        rv.expect (fun a => ψ (evalPoly U y + a * evalPoly V y)) by congr 1; ext a; rw [evalPoly_cons_decomp]]
      rw [← expectProd_sub]; refine (abs_expProd_le _ _).trans ((expectProd_mono _ fun y => by
        simpa only [mul_comm _ (evalPoly V y)] using
          stdBinom_vs_stdGaussian_taylor3 hψ hψm hm (evalPoly U y) (evalPoly V y)).trans ?_)
      rw [show (fun y => (5 * C₃ / 6) * |evalPoly V y| ^ 3 / √(m : ℝ)) =
        fun y => ((5 * C₃ / 6) / √(m : ℝ)) * |evalPoly V y| ^ 3 from funext fun y => by ring, expectProd_const_mul]
      exact (mul_le_mul_of_nonneg_left ((expProd_bin3 hm V).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hV_nn (show polyL1 V ≤ polyL1 Q by
          linarith) 3) (by positivity))) (by positivity)).trans_eq (by ring)
    let Qa : ℝ → Finset (Fin n) → ℝ := fun a S => U S + a * V S
    have hQa_eq : ∀ a y, evalPoly U y + a * evalPoly V y = evalPoly (Qa a) y := fun a y => by
      dsimp [Qa]; rw [evalPoly_add, evalPoly_const_mul]
    have hint_ω : ∀ ω, Integrable (fun a => ψ (evalPoly (Qa a) (prodVal μ ω))) stdGaussian := fun ω =>
      (int_tb3_aff hψ hψm (evalPoly U (prodVal _ ω)) (evalPoly V (prodVal _ ω))).congr
        (ae_of_all _ fun a => by dsimp only; rw [mul_comm _ a, hQa_eq])
    have hswap_bin : expectProd μ (fun y => ∫ a : ℝ, ψ (evalPoly U y + a * evalPoly V y) ∂stdGaussian) =
        ∫ a : ℝ, expectProd μ (fun y => ψ (evalPoly (Qa a) y)) ∂stdGaussian := by
      unfold expectProd; simp_rw [fun ω => show prodProb μ ω * ∫ a, ψ (evalPoly U (prodVal μ ω) +
        a * evalPoly V (prodVal μ ω)) ∂stdGaussian =
          ∫ a, prodProb μ ω * ψ (evalPoly (Qa a) (prodVal μ ω)) ∂stdGaussian by
        rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun a => by dsimp only; rw [hQa_eq])]
      rw [← MeasureTheory.integral_finsetSum _ fun ω _ => (hint_ω ω).const_mul _]
    have hgauss_int : Integrable (fun p : ℝ × (Fin n → ℝ) => ψ (evalPoly Q (Fin.cons p.1 p.2)))
        (stdGaussian.prod γ) := (integrable_map_measure (hψm.comp hm_Q).aestronglyMeasurable
      (m_fCons n).aemeasurable).1 (stdGaussianPi_succ n ▸ int_tb3_poly hψ hψm Q)
    have hswap_gau : ∫ x : Fin (n + 1) → ℝ, ψ (evalPoly Q x) ∂(stdGaussianPi (n + 1)) =
        ∫ a : ℝ, ∫ y : Fin n → ℝ, ψ (evalPoly (Qa a) y) ∂γ ∂stdGaussian := by
      have hm_qf : Measurable (fun x : Fin (n + 1) → ℝ => ψ (evalPoly Q x)) := hψm.comp hm_Q
      rw [stdGaussianPi_succ n, integral_map (m_fCons n).aemeasurable hm_qf.aestronglyMeasurable,
        integral_prod _ hgauss_int]
      exact integral_congr_ae (ae_of_all _ fun a => integral_congr_ae (ae_of_all _ fun y => by
        dsimp only [Qa, Function.comp_apply]; rw [evalPoly_cons_decomp, evalPoly_add, evalPoly_const_mul]))
    let diff : ℝ → ℝ := fun a => expectProd μ (fun y => ψ (evalPoly (Qa a) y)) -
      ∫ y : Fin n → ℝ, ψ (evalPoly (Qa a) y) ∂γ
    have hA : Integrable (fun a => expectProd μ (fun y => ψ (evalPoly (Qa a) y))) stdGaussian :=
      MeasureTheory.integrable_finsetSum _ fun ω _ => (hint_ω ω).const_mul _
    have hB : Integrable (fun a => ∫ y : Fin n → ℝ, ψ (evalPoly (Qa a) y) ∂γ) stdGaussian :=
      (hgauss_int.integral_prod_left).congr (ae_of_all _ fun a => integral_congr_ae (ae_of_all _ fun y => by
        dsimp only; rw [evalPoly_cons_decomp, hQa_eq]))
    have hQa_l1 : ∀ a : ℝ, polyL1 (Qa a) ≤ (1 + |a|) * polyL1 Q := fun a => by
      unfold polyL1 Qa; refine (Finset.sum_le_sum fun S _ => (abs_add_le _ _).trans (by rw [abs_mul])).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; change polyL1 U + |a| * polyL1 V ≤ (1 + |a|) * polyL1 Q
      rw [← hL1]; nlinarith [abs_nonneg a, hU_nn, hV_nn]
    have hstep2 : |expectProd μ (fun y => ∫ a, ψ (evalPoly U y + a * evalPoly V y) ∂stdGaussian) -
        ∫ x, ψ (evalPoly Q x) ∂(stdGaussianPi (n + 1))| ≤ 20 * E := by
      rw [hswap_bin, hswap_gau, ← integral_sub hA hB]
      have hdom_a : ∀ a : ℝ, |diff a| ≤ E * (4 * (1 + |a| ^ 3)) := fun a => by
        have hQa3 : (polyL1 (Qa a)) ^ 3 ≤ (polyL1 Q) ^ 3 * (4 * (1 + |a| ^ 3)) :=
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hQa_l1 a) 3).trans ((by
            ring : ((1 + |a|) * polyL1 Q) ^ 3 = (polyL1 Q) ^ 3 * (1 + |a|) ^ 3).symm ▸
            mul_le_mul_of_nonneg_left (one_add3_le a) (pow_nonneg hQ_nn 3))
        have hCn := cltDC_nn n; exact (stdBinomEnsemble_vs_stdGaussianPi_taylor3 hψ hψm hm n (Qa a)).trans
          ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQa3 (by positivity)) (Real.sqrt_nonneg _)).trans_eq
            (by dsimp [E]; ring))
      have h20 : ∫ a : ℝ, 4 * (1 + |a| ^ 3) ∂stdGaussian ≤ 20 := by
        rw [integral_const_mul, integral_add (integrable_const 1) (integrable_abs_pow_stdGaussian 3)]; simp;
        linarith [int_abs3_le4]
      have hmono := integral_mono (hA.sub hB).abs
        (((integrable_const 1).add (integrable_abs_pow_stdGaussian 3)).const_mul 4 |>.const_mul E) hdom_a
      rw [integral_const_mul] at hmono; have hK_nn : 0 ≤ E := by have := cltDC_nn n; dsimp [E]; positivity
      exact ((norm_integral_le_integral_norm diff).trans_eq' (Real.norm_eq_abs _).symm |>.trans
        (hmono.trans (mul_le_mul_of_nonneg_left h20 hK_nn))).trans_eq (by ring)
    have htri := abs_sub_le (expectProd (stdBinomEnsemble m (n + 1)) (fun x => ψ (evalPoly Q x)))
      (expectProd μ (fun y => ∫ a, ψ (evalPoly U y + a * evalPoly V y) ∂stdGaussian))
      (∫ x, ψ (evalPoly Q x) ∂(stdGaussianPi (n + 1)))
    have hclt : cltC (n + 1) * C₃ * (polyL1 Q) ^ 3 / √(m : ℝ) = (5 / 6) * 12 ^ n * C₃ * (polyL1 Q) ^ 3 / √(m : ℝ) +
      20 * E := by
      rw [cltC]; dsimp [E]; ring
    linarith
private lemma mm_pair_prod {n : ℕ} (S T : Finset (Fin n)) (x y : Fin n → ℝ) :
    monomial S x * monomial T y = ∏ i : Fin n, (if i ∈ S then x i else 1) * (if i ∈ T then y i else 1) := by
  have h1 : ∀ (A : Finset (Fin n)) (z : Fin n → ℝ),
      (∏ i ∈ A, z i) = ∏ i : Fin n, if i ∈ A then z i else 1 := fun A z => by
    conv_lhs => rw [← Finset.univ_inter A]
    rw [Finset.prod_ite_mem Finset.univ A z]
  unfold monomial; rw [h1 S x, h1 T y, ← Finset.prod_mul_distrib]
private lemma fp_d0 {n : ℕ} {S T : Finset (Fin n)} (hST : S ≠ T) (c : Fin n → ℝ) :
    (∏ i : Fin n, if decide (i ∈ S) = decide (i ∈ T) then c i else 0) = 0 := by
  have hdiff : ∃ i : Fin n, decide (i ∈ S) ≠ decide (i ∈ T) := by
    by_contra hall; push Not at hall; apply hST; ext i; simpa using congrArg (· = true) (hall i)
  rcases hdiff with ⟨i, hi⟩; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
private lemma int_pi_mmul_eq (n : ℕ) (S T : Finset (Fin n)) :
    ∫ x : Fin n → ℝ, monomial S x * monomial T x ∂(stdGaussianPi n) = if S = T then 1 else 0 := by
  let f : (i : Fin n) → ℝ → ℝ := fun i t => (if i ∈ S then t else 1) * (if i ∈ T then t else 1)
  have hpt : (fun x : Fin n → ℝ => monomial S x * monomial T x) = fun x => ∏ i : Fin n, f i (x i) :=
    funext fun x => mm_pair_prod S T x x
  rw [hpt, stdGaussianPi, integral_fin_nat_prod_eq_prod f]; have hcoord : ∀ i : Fin n,
      (∫ t : ℝ, f i t ∂stdGaussian) = if decide (i ∈ S) = decide (i ∈ T) then 1 else 0 := fun i => by
    dsimp [f]; by_cases hS : i ∈ S <;> by_cases hT : i ∈ T; { simpa [hS, hT, ← sq] using integral_stdGaussian_sq }
    { simpa [hS, hT] using integral_stdGaussian_id }
    { simpa [hS, hT] using integral_stdGaussian_id }; { simp [hS, hT] }
  simp_rw [hcoord]; by_cases hST : S = T; { subst hST; simp }
  { simpa only [hST, ↓reduceIte, decide_eq_decide] using fp_d0 hST (fun _ => 1) }
private lemma int_cg_m (ρ : ℝ) : ∫ p : ℝ × ℝ, p.1 * p.2 ∂(correlatedGaussian ρ) = ρ := by
  rw [correlatedGaussian]
  have hint : Integrable (fun q : ℝ × ℝ => q.1 * (ρ * q.1 + √(1 - ρ ^ 2) * q.2)) (stdGaussian.prod stdGaussian) := by
    have h1 := ((integrable_abs_pow_stdGaussian 2).comp_fst stdGaussian).const_mul |ρ|
    have h2 := ((integrable_abs_pow_stdGaussian 1).mul_prod (integrable_abs_pow_stdGaussian 1)).const_mul |√(1 - ρ ^ 2)|
    refine (h1.add h2).mono' (by fun_prop) (ae_of_all _ fun q => ?_); rw [Real.norm_eq_abs, abs_mul]
    have htri := abs_add_le (ρ * q.1) (√(1 - ρ ^ 2) * q.2); rw [abs_mul, abs_mul] at htri
    calc |q.1| * |ρ * q.1 + √(1 - ρ ^ 2) * q.2|
        ≤ |q.1| * (|ρ| * |q.1| + |√(1 - ρ ^ 2)| * |q.2|) := mul_le_mul_of_nonneg_left htri (abs_nonneg _)
      _ = |ρ| * |q.1| ^ 2 + |√(1 - ρ ^ 2)| * (|q.1| ^ 1 * |q.2| ^ 1) := by ring
  rw [integral_map (by fun_prop) (by fun_prop), integral_prod _ hint]
  have h1 : ∀ x : ℝ, ∫ y : ℝ, x * (ρ * x + √(1 - ρ ^ 2) * y) ∂stdGaussian = ρ * x ^ 2 := fun x => by
    have h1 : Integrable (fun y : ℝ => (x * √(1 - ρ ^ 2)) * y) stdGaussian := int_id_gau.const_mul _
    have hpt : (fun y : ℝ => x * (ρ * x + √(1 - ρ ^ 2) * y)) = fun y => ρ * x ^ 2 + (x * √(1 - ρ ^ 2)) * y :=
      funext fun y => by ring
    rw [hpt, integral_add (integrable_const _) h1, integral_const, integral_const_mul, integral_stdGaussian_id]; simp
  simp_rw [h1, integral_const_mul, integral_stdGaussian_sq, mul_one]
private lemma mm_pair_corr (n : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (S T : Finset (Fin n)) :
    Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => monomial S p.1 * monomial T p.2) (correlatedGaussianPi n ρ) ∧
    ∫ p : (Fin n → ℝ) × (Fin n → ℝ), monomial S p.1 * monomial T p.2 ∂(correlatedGaussianPi n ρ) =
      if S = T then ρ ^ S.card else 0 := by
  let Gρ := correlatedGaussian ρ;
  let g : (i : Fin n) → (ℝ × ℝ) → ℝ := fun i ab => (if i ∈ S then ab.1 else 1) * (if i ∈ T then ab.2 else 1)
  have hpt : (fun f : Fin n → ℝ × ℝ => monomial S (fun i => (f i).1) * monomial T (fun i => (f i).2)) = fun f => ∏ i,
    g i (f i) := funext fun f => mm_pair_prod S T _ _
  have hm : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => monomial S p.1 * monomial T p.2) := by
    unfold monomial; fun_prop
  have hint_pi : Integrable (fun f => ∏ i, g i (f i)) (Measure.pi fun _ => Gρ) := by
    refine Integrable.fin_nat_prod fun i => ?_; have hi2 : Integrable (fun ab : ℝ × ℝ => |ab.1| ^ 2 + |ab.2| ^ 2) Gρ :=
      ((im_eq measurable_fst (correlatedGaussian_fst ρ) (continuous_abs.measurable.pow_const
        2) (integrable_abs_pow_stdGaussian 2)).1).add
        ((im_eq measurable_snd (correlatedGaussian_snd_of_nonneg_le_one hρ0 hρ1) (continuous_abs.measurable.pow_const
          2) (integrable_abs_pow_stdGaussian 2)).1)
    exact (hi2.add (integrable_const 1)).mono'
      (by
        dsimp [g]; by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS,
        hT] <;> fun_prop : Measurable (g i)).aestronglyMeasurable
      (ae_of_all _ fun ab => by
        rw [Real.norm_eq_abs, abs_mul]; dsimp [g]; by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT] <;>
          nlinarith [sq_abs ab.1, sq_abs ab.2, sq_nonneg (|ab.1| - |ab.2|), sq_nonneg (|ab.1| - 1),
            sq_nonneg (|ab.2| - 1)])
  refine ⟨by unfold correlatedGaussianPi; exact (integrable_map_measure hm.aestronglyMeasurable
    (by fun_prop)).2 (hint_pi.congr (ae_of_all _ fun f => (congrFun hpt f).symm)), ?_⟩
  unfold correlatedGaussianPi; rw [integral_map (by fun_prop) hm.aestronglyMeasurable]
  change ∫ f : Fin n → ℝ × ℝ, _ ∂(Measure.pi fun _ => Gρ) = _; rw [hpt, integral_fin_nat_prod_eq_prod g]
  have hf : ∫ ab : ℝ × ℝ, ab.1 ∂Gρ = 0 := by
    rw [show ∫ ab : ℝ × ℝ, ab.1 ∂Gρ = ∫ x, x ∂Gρ.fst from by
      rw [Measure.fst]; exact (integral_map measurable_fst.aemeasurable measurable_id.aestronglyMeasurable).symm,
      correlatedGaussian_fst ρ, integral_stdGaussian_id]
  have hs : ∫ ab : ℝ × ℝ, ab.2 ∂Gρ = 0 := by
    rw [show ∫ ab : ℝ × ℝ, ab.2 ∂Gρ = ∫ x, x ∂Gρ.snd from by
      rw [Measure.snd]; exact (integral_map measurable_snd.aemeasurable measurable_id.aestronglyMeasurable).symm,
      correlatedGaussian_snd_of_nonneg_le_one hρ0 hρ1, integral_stdGaussian_id]
  simp_rw [show ∀ i : Fin n, (∫ ab : ℝ × ℝ, g i ab ∂Gρ) = if decide (i ∈ S) =
    decide (i ∈ T) then (if i ∈ S then ρ else 1) else 0 from fun i => by
    dsimp [g]; by_cases hS : i ∈ S <;> by_cases hT : i ∈ T
    · simpa [hS, hT] using int_cg_m ρ
    · simpa [hS, hT] using hf
    · simpa [hS, hT] using hs
    · simp [hS, hT]]
  by_cases hST : S = T; · subst hST; simp [Finset.prod_ite_mem]
  simpa only [hST, ↓reduceIte, decide_eq_decide] using fp_d0 hST _
/-- Exact Gaussian correlated-pair noise stability of any multilinear polynomial `evalPoly Q`. -/
lemma integral_correlatedGaussianPi_evalPoly_mul {n : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (Q : Finset (Fin n) → ℝ) :
    ∫ p : (Fin n → ℝ) × (Fin n → ℝ), evalPoly Q p.1 * evalPoly Q p.2 ∂(correlatedGaussianPi n ρ) =
      ∑ S : Finset (Fin n), ρ ^ S.card * (Q S) ^ 2 := by
  let hres := fun S T => mm_pair_corr n hρ0 hρ1 S T
  rw [show (fun p : (Fin n → ℝ) × (Fin n → ℝ) => evalPoly Q p.1 * evalPoly Q p.2) = fun p => ∑ S, ∑ T, (Q S * Q T) *
    (monomial S p.1 * monomial T p.2) by
      ext p; unfold evalPoly; rw [Finset.sum_mul];
      exact Finset.sum_congr rfl fun S _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ => by ring,
    MeasureTheory.integral_finsetSum _ fun S _ => MeasureTheory.integrable_finsetSum _ fun T _ =>
      (hres S T).1.const_mul _]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [MeasureTheory.integral_finsetSum _ fun T _ => (hres S T).1.const_mul _];
  simp_rw [integral_const_mul, (hres S _).2]; simp [sq]; ring
private lemma prob_cs {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    {u v : α → ℝ} (hum : Measurable u) (hvm : Measurable v) (hu2 : Integrable (fun x =>
      u x ^ 2) ν) (hv2 : Integrable (fun x => v x ^ 2) ν) :
    |∫ x, u x * v x ∂ν| ≤ √(∫ x, u x ^ 2 ∂ν) * √(∫ x, v x ^ 2 ∂ν) := by
  have huv := int_mul_sq hum hvm hu2 hv2
  have hq : ∀ s : ℝ, 0 ≤ s ^ 2 * ∫ x, u x ^ 2 ∂ν + 2 * s * ∫ x, u x * v x ∂ν + ∫ x, v x ^ 2 ∂ν := fun s => by
    have hnn : (0 : ℝ) ≤ ∫ x, s ^ 2 * u x ^ 2 + (2 * s * (u x * v x) + v x ^ 2) ∂ν :=
      integral_nonneg (fun x => (by
        nlinarith [sq_nonneg (s * u x + v x)] : (0 : ℝ) ≤ s ^ 2 * u x ^ 2 + (2 * s * (u x * v x) + v x ^ 2)))
    have hadd1 := integral_add (hu2.const_mul (s ^ 2)) ((huv.const_mul (2 * s)).add hv2);
    have hadd2 := integral_add (huv.const_mul (2 * s)) hv2
    simp only [Pi.add_apply, integral_const_mul] at hadd1 hadd2; linarith
  set A := ∫ x, u x ^ 2 ∂ν; set B := ∫ x, u x * v x ∂ν; set C := ∫ x, v x ^ 2 ∂ν
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _; have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have hB2 : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hne; have h1 := hq (-(C + 1) / (2 * B)); rw [hA0, mul_zero, zero_add] at h1;
        rw [show 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) by field_simp [hne]] at h1; linarith
      simp [hA0, hB0]
    · have hApos := lt_of_le_of_ne hA (Ne.symm hA0); have h1 := hq (-B / A)
      rw [show (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A by field_simp [hA0]; ring] at h1
      have h3 := mul_nonneg h1 hApos.le; rw [div_mul_cancel₀ _ hA0] at h3; linarith
  exact (Real.sqrt_sq_eq_abs B).symm.trans_le ((Real.sqrt_le_sqrt hB2).trans_eq (Real.sqrt_mul hA C))
private lemma int_pi_mmul {n : ℕ} (S T : Finset (Fin n)) :
    Integrable (fun x => monomial S x * monomial T x) (stdGaussianPi n) := by
  let f₀ : Fin n → ℝ → ℝ := fun i t => (if i ∈ S then t else 1) * (if i ∈ T then t else 1)
  have hpt : (fun x => monomial S x * monomial T x) = fun x => ∏ i, f₀ i (x i) := funext fun x => mm_pair_prod S T x x
  rw [hpt, stdGaussianPi]; refine Integrable.fin_nat_prod fun i => ?_
  dsimp [f₀]; by_cases hS : i ∈ S <;> by_cases hT : i ∈ T; { simp only [hS, hT, ↓reduceIte, ← sq]; exact int_sq_gau }
  { simpa [hS, hT] using int_id_gau }; { simpa [hS, hT] using int_id_gau }; { simp [hS, hT] }
private lemma int_evalP_pi {n : ℕ} (Q : Finset (Fin n) → ℝ) :
    Integrable (evalPoly Q) (stdGaussianPi n) ∧ Integrable (fun x => evalPoly Q x ^ 2) (stdGaussianPi n) := by
  refine ⟨MeasureTheory.integrable_finsetSum _ fun S _ => ?_, ?_⟩
  · simpa only [monomial_empty, mul_one] using (int_pi_mmul S ∅).const_mul (Q S)
  · have heq : (fun x => evalPoly Q x ^ 2) = fun x => ∑ S, ∑ T, (Q S * Q T) * (monomial S x * monomial T x) := by
      ext x; rw [sq, evalPoly, Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ => by ring
    rw [heq]; exact MeasureTheory.integrable_finsetSum _ fun S _ =>
      MeasureTheory.integrable_finsetSum _ fun T _ => (int_pi_mmul S T).const_mul _
private lemma corrPi_cs {n : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {a b : (Fin n → ℝ) → ℝ} (hma : Measurable a) (hmb : Measurable b)
    (ha : Integrable (fun x => a x ^ 2) (stdGaussianPi n)) (hb : Integrable (fun y => b y ^ 2) (stdGaussianPi n)) :
    Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => a p.1 * b p.2) (correlatedGaussianPi n ρ) ∧
    |∫ p, a p.1 * b p.2 ∂(correlatedGaussianPi n ρ)| ≤
      √(∫ x, a x ^ 2 ∂(stdGaussianPi n)) * √(∫ y, b y ^ 2 ∂(stdGaussianPi n)) := by
  have ha1 := im_eq measurable_fst (correlatedGaussianPi_fst n ρ) (hma.pow_const 2) ha
  have hb2 := im_eq measurable_snd (correlatedGaussianPi_snd n hρ0 hρ1) (hmb.pow_const 2) hb
  refine ⟨int_mul_sq (hma.comp measurable_fst) (hmb.comp measurable_snd) ha1.1 hb2.1, ?_⟩
  have hcs := prob_cs (correlatedGaussianPi n ρ) (hma.comp measurable_fst) (hmb.comp measurable_snd) ha1.1 hb2.1
  rwa [show ∫ p, ((a ∘ Prod.fst) p) ^ 2 ∂(correlatedGaussianPi n ρ) = ∫ x, a x ^ 2 ∂(stdGaussianPi n) from ha1.2,
    show ∫ p, ((b ∘ Prod.snd) p) ^ 2 ∂(correlatedGaussianPi n ρ) = ∫ y, b y ^ 2 ∂(stdGaussianPi n) from hb2.2] at hcs
private lemma gau_clip_l2 {n : ℕ} {ρ μ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (Q : Finset (Fin n) → ℝ)
    (hQ_l2 : l2Sq Q ≤ 1) (hQ_zero : Q ∅ = μ) (hclip_gau : ∫ x, clipDistSq (evalPoly Q x) ∂(stdGaussianPi n) ≤ 3 * δ) :
    let g : (Fin n → ℝ) → ℝ := fun y => clip01 (evalPoly Q y)
    |∫ x, g x ∂(stdGaussianPi n) - μ| ≤ √(3 * δ) ∧ |∫ p, evalPoly Q p.1 * evalPoly Q p.2 ∂(correlatedGaussianPi n ρ) -
        ∫ p, g p.1 * g p.2 ∂(correlatedGaussianPi n ρ)| ≤ 2 * √(3 * δ) := by
  intro g; let γn := stdGaussianPi n; let ν := correlatedGaussianPi n ρ; let q := evalPoly Q
  have hm_Q := meas_evalP Q; have hg_01 := fun y => clip01_mem_Icc (q y)
  have hg_c : Continuous g := (continuous_const.max (continuous_const.min continuous_id)).comp (cont_evalP Q)
  have ⟨hint_Q, hQ_sq_int⟩ := int_evalP_pi Q; have hQ_mean : ∫ x, q x ∂γn = μ := by
    change ∫ x, ∑ S, Q S * monomial S x ∂γn = μ; rw [MeasureTheory.integral_finsetSum _ fun S _ =>
      (by simpa only [monomial_empty, mul_one] using (int_pi_mmul S ∅).const_mul (Q S)),
      Finset.sum_eq_single (∅ : Finset (Fin n))]
    · rw [integral_const_mul]; simp [monomial_empty, hQ_zero]
    · intro S _ hne; rw [integral_const_mul]
      simpa [monomial_empty, hne] using congrArg (Q S * ·) (int_pi_mmul_eq n S ∅)
    { exact fun h => (h (Finset.mem_univ _)).elim }
  have hQ_l2_le : ∫ x, q x ^ 2 ∂γn ≤ 1 := by
    have hi := fun S T : Finset (Fin n) => (int_pi_mmul S T).const_mul (Q S * Q T)
    rw [show (fun x => q x ^ 2) = fun x => ∑ S, ∑ T, (Q S * Q T) * (monomial S x * monomial T x) by
      ext x; rw [sq]; dsimp [q]; rw [evalPoly, Finset.sum_mul]
      exact Finset.sum_congr rfl fun S _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ => by ring]
    rw [MeasureTheory.integral_finsetSum _ fun S _ => MeasureTheory.integrable_finsetSum _ fun T _ => hi S T]
    exact (Finset.sum_le_sum fun S _ => le_of_eq (by
      rw [MeasureTheory.integral_finsetSum _ fun T _ => hi S T];
      simp [integral_const_mul, int_pi_mmul_eq, sq])).trans hQ_l2
  have hg_int := iI01 hg_c.measurable hg_01 (μ := γn); have hg_sq_int := int_sq01 hg_c.measurable hg_01 (μ := γn)
  have hg_l2_le : ∫ x, g x ^ 2 ∂γn ≤ 1 :=
    (integral_mono hg_sq_int (integrable_const 1) fun x => by nlinarith [(hg_01 x).1, (hg_01 x).2]).trans_eq (by simp)
  have hclip_int := int_ssq hg_c.measurable hm_Q hg_sq_int hQ_sq_int
  have hmean_diff : |∫ x, g x ∂γn - μ| ≤ √(3 * δ) := by
    have h1 := prob_cs γn measurable_const (hg_c.measurable.sub hm_Q)
      ((integrable_const (1 : ℝ)).congr (ae_of_all _ fun _ => (one_pow 2).symm)) hclip_int
    rw [show ∫ _ : Fin n → ℝ, (1 : ℝ) ^ 2 ∂γn = 1 by simp, Real.sqrt_one, one_mul] at h1
    dsimp only [Function.comp_def, Pi.sub_apply] at h1; simp_rw [one_mul] at h1
    rw [show (fun x => (g x - q x) ^ 2) = fun x => clipDistSq (q x) by ext x; unfold clipDistSq; ring] at h1
    rw [← hQ_mean, ← integral_sub hg_int hint_Q]; exact h1.trans (Real.sqrt_le_sqrt hclip_gau)
  refine ⟨hmean_diff, ?_⟩; have hdiff_sq_int := int_ssq hm_Q hg_c.measurable hQ_sq_int hg_sq_int
  obtain ⟨hQQ_int, _⟩ := corrPi_cs hρ0 hρ1.le hm_Q hm_Q hQ_sq_int hQ_sq_int
  obtain ⟨hgg_int, _⟩ := corrPi_cs hρ0 hρ1.le hg_c.measurable hg_c.measurable hg_sq_int hg_sq_int
  obtain ⟨h1_int, hcs1⟩ := corrPi_cs hρ0 hρ1.le (hm_Q.sub hg_c.measurable) hm_Q hdiff_sq_int hQ_sq_int
  obtain ⟨h2_int, hcs2⟩ := corrPi_cs hρ0 hρ1.le hg_c.measurable (hm_Q.sub hg_c.measurable) hg_sq_int hdiff_sq_int
  simp only [Pi.sub_apply] at h1_int h2_int hcs1 hcs2; have hb1 : √(∫ x, (q x - g x) ^ 2 ∂γn) ≤ √(3 * δ) := by
    rw [show (fun x => (q x - g x) ^ 2) = fun x => clipDistSq (q x) by ext x; unfold clipDistSq; ring]
    exact Real.sqrt_le_sqrt hclip_gau
  have hbQ : √(∫ x, q x ^ 2 ∂γn) ≤ 1 := (by simpa using Real.sqrt_le_sqrt hQ_l2_le)
  have hbg : √(∫ x, g x ^ 2 ∂γn) ≤ 1 := (by simpa using Real.sqrt_le_sqrt hg_l2_le)
  have hp1 : |∫ p, (q p.1 - g p.1) * q p.2 ∂ν| ≤ √(3 * δ) := hcs1.trans (by
    nlinarith [Real.sqrt_nonneg (∫ x, (q x - g x) ^ 2 ∂γn), Real.sqrt_nonneg (∫ x, q x ^ 2 ∂γn)])
  have hp2 : |∫ p, g p.1 * (q p.2 - g p.2) ∂ν| ≤ √(3 * δ) := hcs2.trans (by
    nlinarith [Real.sqrt_nonneg (∫ x, (q x - g x) ^ 2 ∂γn), Real.sqrt_nonneg (∫ x, g x ^ 2 ∂γn)])
  rw [show ∫ p, q p.1 * q p.2 ∂ν - ∫ p, g p.1 * g p.2 ∂ν =
      ∫ p, (q p.1 - g p.1) * q p.2 ∂ν + ∫ p, g p.1 * (q p.2 - g p.2) ∂ν by
    rw [← integral_sub hQQ_int hgg_int, ← integral_add h1_int h2_int];
    exact integral_congr_ae (ae_of_all _ fun p => by ring)]
  exact (abs_add_le _ _).trans (by linarith)
/-- **Unconditional MOO10 Majority-Is-Stablest (`[0, 1]`):** proved via `twoFunctionBorell_fin` + CLT invariance. -/
theorem moo10_majority_is_stablest_unconditional {ρ μ η : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤
  1) (hη : 0 < η) :
    ∃ τ₀ > 0, ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) → expectBool f = μ →
      (∀ i : Fin n, infCoord (fourierCoeff f) i ≤ τ₀) → noiseStab ρ f ≤ gaussianQuadrant ρ μ μ + η := by
  let δ := min (η / 2) ((η / 20) ^ 2); have hδ : 0 < δ := lt_min (by linarith) (sq_pos_of_pos (by linarith))
  obtain ⟨γ, d, τ₀, _, _, hτ₀, hinv⟩ := moo10_noise_stability_invariance_stdBinom hρ0 hρ1 hδ;
  refine ⟨τ₀, hτ₀, fun n f hf hμ hinf => ?_⟩
  let Q := truncPoly d (noisePoly γ (fourierCoeff f)); let g := fun y => clip01 (evalPoly Q y);
  have hm_Q := meas_evalP Q; have hg_01 := fun y => clip01_mem_Icc (evalPoly Q y)
  have hg_c : Continuous g := (continuous_const.max (continuous_const.min continuous_id)).comp (cont_evalP Q)
  let ε := Real.sqrt δ; have hε : 0 < ε := Real.sqrt_pos.2 hδ; have hε2 : ε ^ 2 = δ := Real.sq_sqrt hδ.le
  have hsq_c : Continuous (smoothSqPos ε) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_smoothSqPos hε t).continuousAt
  have hsmooth_c : Continuous (smoothClipDistSq ε) :=
    (hsq_c.comp continuous_neg).add (hsq_c.comp (continuous_id.sub continuous_const))
  let Km := cltC n * (144480 / ε) * (polyL1 Q) ^ 3; obtain ⟨m, hm_gt⟩ := exists_nat_gt ((Km / δ) ^ 2 + 1)
  have hm1 : 1 ≤ m := (by exact_mod_cast (by linarith [sq_nonneg (Km / δ)] : (1 : ℝ) < m).le)
  have hm_clt := stdBinomEnsemble_vs_stdGaussianPi_taylor3 (smoothClipDistSq_hasTaylorBound3 hε) hsmooth_c.measurable
    hm1 n Q
  have hclt_le : Km / √(m : ℝ) ≤ δ := by
    have hKm0 : 0 ≤ Km :=
      mul_nonneg (mul_nonneg (cltDC_nn n) (by positivity)) (pow_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) 3)
    exact (div_le_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 hm1))).2 (by
      nlinarith [(div_lt_iff₀ hδ).1 (by
        nlinarith [Real.sqrt_nonneg m, Real.sq_sqrt (Nat.cast_nonneg m), show 0 ≤ Km / δ by
          positivity] : Km / δ < √(m : ℝ))])
  have hres := hinv n m hm1 f hf hinf; let μn := stdBinomEnsemble m n
  have hclip_gau : ∫ x, clipDistSq (evalPoly Q x) ∂(stdGaussianPi n) ≤ 3 * δ := by
    have h1 : ∀ x, clipDistSq (evalPoly Q x) ≤ smoothClipDistSq ε (evalPoly Q x) + δ := fun x => by
      linarith [(smoothClipDistSq_bounds hε (evalPoly Q x)).2.2, hε2]
    have hint_s := int_tb3_poly (smoothClipDistSq_hasTaylorBound3 hε) hsmooth_c.measurable Q
    have hpt_cd : (fun x => clipDistSq (evalPoly Q x)) = fun x => (g x - evalPoly Q x) ^ 2 := funext fun x => by
      unfold clipDistSq g; ring
    have hint_c : Integrable (fun x => clipDistSq (evalPoly Q x)) (stdGaussianPi n) := by
      rw [hpt_cd]; exact (hint_s.add (integrable_const δ)).mono' ((hg_c.measurable.sub hm_Q).pow_const
        2).aestronglyMeasurable (ae_of_all _ fun x => by
          change |(g x - evalPoly Q x) ^ 2| ≤ _;
          rw [← congrFun hpt_cd x, abs_of_nonneg (by unfold clipDistSq; exact sq_nonneg _)]; exact h1 x)
    have hm1' := integral_mono hint_c (hint_s.add (integrable_const _)) h1; simp only [Pi.add_apply] at hm1'
    rw [integral_add hint_s (integrable_const _), integral_const] at hm1';
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hm1'
    linarith [(abs_le.1 hm_clt).1, expectProd_mono μn fun x => (smoothClipDistSq_bounds hε (evalPoly Q x)).2.1,
      hres.2.1]
  have hQ_l2 : l2Sq Q ≤ 1 := (l2Sq_trunc_noise_le (abs_le.2 ⟨by linarith [hres.1 0], by
    linarith⟩) (fourierCoeff f)).trans (fourier_l2Sq_le_one_of_Icc hf).1
  obtain ⟨_, hstab_gau_diff⟩ := gau_clip_l2 (μ := μ) hρ0 hρ1 Q hQ_l2 (by
    simp [Q, truncPoly, noisePoly, fourierCoeff, monomial_empty, hμ]) hclip_gau
  have hstd : IsStandardEnsemble μn := fun _ => stdBinomRV_isStandard hm1
  have hstab_bin_diff : |ensembleNoiseStab μn ρ (evalPoly Q) - ensembleNoiseStab μn ρ g| ≤ 2 * √δ := by
    have hg2 : expectProd μn (fun y => g y ^ 2) ≤ 1 := (expectProd_mono _ fun y => (by
      nlinarith [(hg_01 y).1, (hg_01 y).2] : g y ^ 2 ≤ 1)).trans_eq (expectProd_const _ 1)
    have hcont := abs_ensembleNoiseStab_sub_le μn hρ0 hρ1.le ((expectProd_evalPoly_sq hstd Q).symm ▸ hQ_l2) hg2
    rw [show (fun y => (evalPoly Q y - g y) ^ 2) = fun y => clipDistSq (evalPoly Q y) from funext fun y => by
      unfold clipDistSq g; ring] at hcont
    exact hcont.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hres.2.1) (by norm_num))
  have heval_eq : ensembleNoiseStab μn ρ (evalPoly Q) = ∫ p, evalPoly Q p.1 *
    evalPoly Q p.2 ∂(correlatedGaussianPi n ρ) := by
      rw [ensembleNoiseStab_evalPoly hstd, integral_correlatedGaussianPi_evalPoly_mul hρ0 hρ1.le Q]
  have hborell := twoFunctionBorell_fin n hρ0 hρ1 hg_c.measurable hg_c.measurable hg_01 hg_01;
  obtain ⟨hg_avg0, hg_avg1⟩ := int_I01_m (μ := stdGaussianPi n) hg_c.measurable hg_01; have hquad_bd :=
    (abs_le.1 (gaussianQuadrant_lipschitz_joint (abs_lt.2 ⟨by linarith, hρ1⟩) hg_avg0 hg_avg1 hμ0 hμ1 hg_avg0 hg_avg1
    hμ0 hμ1)).2
  have hsqrt3 : √(3 * δ) ≤ 2 * √δ := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)];
    exact Real.sqrt_le_sqrt (by linarith)
  have hδ2 : √δ ≤ η / 20 := (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by linarith))
  linarith [(abs_le.1 hres.2.2.2).2, (abs_le.1 hstab_bin_diff).1, (abs_le.1 hstab_gau_diff).2, heval_eq, hborell,
    hquad_bd, hsqrt3, show δ ≤ η / 2 from min_le_left _ _, hδ2]
/-- **Unconditional Balanced `±1` MOO10 Majority-Is-Stablest:** `Stab_ρ(f) ≤ (2/π) arcsin ρ + η`. -/
theorem moo10_majority_is_stablest_balanced_pm_unconditional {ρ η : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η) :
    ∃ τ₀ > 0, ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ), (∀ x, |f x| ≤ 1) → expectBool f = 0 →
      (∀ i : Fin n, infCoord (fourierCoeff f) i ≤ τ₀) →
      noiseStab ρ f ≤ borellBalancedStabPM ρ + η := by
  obtain ⟨τ₁, hτ₁, hmain⟩ := moo10_majority_is_stablest_unconditional hρ0 hρ1
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (by linarith : 0 < η / 4)
  refine ⟨4 * τ₁, by linarith, fun n f hf hbal hinf => ?_⟩; let f01 : (Fin n → Bool) → ℝ := fun x => (1 + f x) / 2
  have hf01 : ∀ x, 0 ≤ f01 x ∧ f01 x ≤ 1 := fun x => ⟨by unfold f01; linarith [(abs_le.1 (hf x)).1], by
    unfold f01; linarith [(abs_le.1 (hf x)).2]⟩
  have hmean01 : expectBool f01 = 1 / 2 := by
    unfold f01 expectBool; have hsumf : ∑ x : Fin n → Bool, f x = 0 :=
      mul_left_cancel₀ (by positivity : ((2 : ℝ) ^ n)⁻¹ ≠ 0) (by simpa [expectBool, mul_zero] using hbal)
    have hsplit : (∑ x : Fin n → Bool, (1 + f x) / 2) = (1 / 2) * (2 : ℝ) ^ n + (1 / 2) * ∑ x, f x := by
      simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, ← Finset.sum_div]
      simp [div_eq_mul_inv]; ring
    rw [hsplit, hsumf]; field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]; ring
  have hinf01 : ∀ i : Fin n, infCoord (fourierCoeff f01) i ≤ τ₁ := fun i => by
    have := infCoord_shift_to_01 f i;
    change infCoord (fourierCoeff f01) i = (1 / 4) * infCoord (fourierCoeff f) i at this; linarith [hinf i]
  have hbd := hmain n f01 hf01 hmean01 hinf01; rw [gaussianQuadrant_half_eq (abs_lt.2 ⟨by linarith, hρ1⟩)] at hbd
  have hshift := noiseStab_shift_to_01 ρ hbal; change noiseStab ρ f01 = 1 / 4 + (1 / 4) * noiseStab ρ f at hshift
  unfold borellBalancedStab01 at hbd; unfold borellBalancedStabPM
  have h4 : 4 * (1 / (2 * Real.pi) * Real.arcsin ρ) = 2 / Real.pi * Real.arcsin ρ := (by ring); linarith

end MOO10Resolution

section KKO18FourierTails

open scoped Complex InnerProductSpace RealInnerProductSpace ENNReal
/-- Exact numeric check for `1 / (2π) ≈ 0.159155` within `1e-6`. -/
theorem inv_two_mul_pi_approx : |(1 : ℝ) / (2 * Real.pi) - 0.159155| < 1e-6 := by
  have h1 := Real.pi_gt_d6; have h2 := Real.pi_lt_d6; have hpi : 0 < 2 * Real.pi := (by linarith)
  rw [abs_lt]; constructor; { rw [lt_sub_iff_add_lt, lt_div_iff₀ hpi]; linarith }
  { rw [sub_lt_iff_lt_add, div_lt_iff₀ hpi]; linarith }
/-- Probabilists' univariate Hermite polynomial `He_d(x)` via the three-term recurrence. -/
noncomputable def probHermite : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | d + 2, x => x * probHermite (d + 1) x - (d + 1 : ℝ) * probHermite d x
/-- Pointwise polynomial growth bound `|He_d(x)| ≤ C (1 + |x|^d)`. -/
lemma probHermite_poly_bound : ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |probHermite d x| ≤ C * (1 + |x| ^ d)
  | 0 => ⟨1, zero_le_one, fun x => by simp [probHermite]⟩
  | 1 => ⟨1, zero_le_one, fun x => by simp [probHermite]⟩
  | d + 2 => by
    obtain ⟨C1, hC1, hb1⟩ := probHermite_poly_bound (d + 1); obtain ⟨C0, hC0, hb0⟩ := probHermite_poly_bound d
    refine ⟨2 * C1 + 2 * ((d + 1 : ℝ) * C0), by positivity, fun x => ?_⟩
    have hx1 : |x| * (1 + |x| ^ (d + 1)) ≤ 2 * (1 + |x| ^ (d + 2)) := by
      simpa only [show d + 1 + 1 = d + 2 by omega] using abs_mul_1add (d + 1) x
    have hx0 := one_add_le2 d (d + 2) (by omega) x
    have htri : |probHermite (d + 2) x| ≤ |x| * |probHermite (d + 1) x| + (d + 1 : ℝ) * |probHermite d x| := by
      rw [probHermite]; exact (abs_sub _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ)≤d+1)])
    have ha : |x| * |probHermite (d + 1) x| ≤ 2 * C1 * (1 + |x| ^ (d + 2)) :=
      calc |x| * |probHermite (d + 1) x|
          ≤ C1 * (|x| * (1 + |x| ^ (d + 1))) := (mul_le_mul_of_nonneg_left (hb1 x) (abs_nonneg x)).trans_eq (by ring)
        _ ≤ 2 * C1 * (1 + |x| ^ (d + 2)) := (mul_le_mul_of_nonneg_left hx1 hC1).trans_eq (by ring)
    have hb : (d + 1 : ℝ) * |probHermite d x| ≤ 2 * ((d + 1 : ℝ) * C0) * (1 + |x| ^ (d + 2)) :=
      calc (d + 1 : ℝ) * |probHermite d x|
          ≤ ((d + 1 : ℝ) * C0) * (1 + |x| ^ d) := (mul_le_mul_of_nonneg_left (hb0 x) (by positivity)).trans_eq (by ring)
        _ ≤ 2 * ((d + 1 : ℝ) * C0) * (1 + |x| ^ (d + 2)) :=
            (mul_le_mul_of_nonneg_left hx0 (mul_nonneg (by positivity) hC0)).trans_eq (by ring)
    linarith [htri, ha, hb]
private lemma pH_s (n : ℕ) (x : ℝ) : probHermite (n + 1) x = x * probHermite n x - (n : ℝ) * probHermite (n - 1) x := by
  cases n <;> simp [probHermite]
/-- Derivative formula `d/dx He_d(x) = d * He_{d-1}(x)`. -/
lemma hasDerivAt_probHermite : ∀ (d : ℕ) (x : ℝ), HasDerivAt (probHermite d) ((d : ℝ) * probHermite (d - 1) x) x
  | 0, x => by simpa [probHermite] using hasDerivAt_const x (1 : ℝ)
  | 1, x => by simpa [probHermite] using hasDerivAt_id' x
  | 2, x => by
    rw [show probHermite 2 = fun t : ℝ => t * probHermite 1 t - (1 : ℝ) * probHermite 0 t from funext fun t => by
      simp [probHermite]]
    refine (((hasDerivAt_id' x).mul (hasDerivAt_probHermite 1 x)).sub ((hasDerivAt_probHermite 0 x).const_mul
      1)).congr_deriv ?_; simp [probHermite]; ring
  | d + 3, x => by
    rw [show probHermite (d + 3) = fun t : ℝ => t * probHermite (d + 2) t - (d + 2 : ℝ) * probHermite (d + 1) t from
      funext fun t => by simpa using pH_s (d + 2) t]
    refine (((hasDerivAt_id' x).mul (hasDerivAt_probHermite (d + 2) x)).sub ((hasDerivAt_probHermite (d + 1)
      x).const_mul (d + 2 : ℝ))).congr_deriv ?_
    rw [show d + 2 - 1 = d + 1 by omega, show d + 1 - 1 = d by omega, pH_s (d + 1) x,
      show d + 1 - 1 = d by omega, show d + 3 - 1 = d + 2 by omega, pH_s (d + 1) x,
      show d + 1 - 1 = d by omega]; push_cast; ring
/-- Continuity of `probHermite d`. -/
lemma continuous_probHermite (d : ℕ) : Continuous (probHermite d) := continuous_iff_continuousAt.2 fun x =>
  (hasDerivAt_probHermite d x).continuousAt
private lemma pH_st (d e : ℕ) : ∫ x, x * (probHermite d x * probHermite e x) * stdGaussianPDF x =
      ∫ x, ((d : ℝ) * probHermite (d - 1) x * probHermite e x + (e : ℝ) * probHermite d x * probHermite (e - 1) x) *
        stdGaussianPDF x := by
  obtain ⟨Cd, _, hbd⟩ := probHermite_poly_bound d; obtain ⟨Ce, _, hbe⟩ := probHermite_poly_bound e
  obtain ⟨Cd1, _, hbd1⟩ := probHermite_poly_bound (d - 1); obtain ⟨Ce1, _, hbe1⟩ := probHermite_poly_bound (e - 1)
  let K := 8 * (Cd * Ce + (d : ℝ) * Cd1 * Ce + (e : ℝ) * Cd * Ce1) + 1; refine stdGaussian_stein_identity (fun x => by
    convert ((hasDerivAt_probHermite d x).mul (hasDerivAt_probHermite e x)) using 1; ring) K (d + e) fun x => ?_
  have h1 := prod_one_add d e x
  have hde : |probHermite d x * probHermite e x| ≤ 4 * (Cd * Ce) * (1 + |x| ^ (d + e)) := by
    rw [abs_mul];
    exact (mul_le_mul (hbd x) (hbe x) (abs_nonneg _) (by positivity)).trans (by
      nlinarith [h1, show 0 ≤ Cd * Ce by positivity])
  have hd1e : |(d : ℝ) * probHermite (d - 1) x * probHermite e x| ≤ 8 * ((d : ℝ) * Cd1 * Ce) * (1 + |x| ^ (d + e)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ d)]
    have := mul_le_mul (hbd1 x) (hbe x) (abs_nonneg _) (by positivity);
    have := one_add_le2 (d - 1 + e) (d + e) (by omega) x
    have := prod_one_add (d - 1) e x; nlinarith [show 0 ≤ (d : ℝ) * Cd1 * Ce by positivity]
  have hde1 : |(e : ℝ) * probHermite d x * probHermite (e - 1) x| ≤ 8 * ((e : ℝ) * Cd * Ce1) * (1 + |x| ^ (d + e)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ e)]
    have := mul_le_mul (hbd x) (hbe1 x) (abs_nonneg _) (by positivity);
    have := one_add_le2 (d + (e - 1)) (d + e) (by omega) x
    have := prod_one_add d (e - 1) x; nlinarith [show 0 ≤ (e : ℝ) * Cd * Ce1 by positivity]
  have := pow_nonneg (abs_nonneg x) (d + e)
  have hC0 : 0 ≤ Cd * Ce ∧ 0 ≤ (d : ℝ) * Cd1 * Ce ∧ 0 ≤ (e : ℝ) * Cd * Ce1 := ⟨by positivity, by
    positivity, by positivity⟩
  exact ⟨hde.trans (by dsimp [K]; nlinarith), (abs_add_le _ _).trans (by dsimp [K]; nlinarith)⟩
private lemma i_pH_p (d e : ℕ) : Integrable (fun x : ℝ => probHermite d x * probHermite e x * stdGaussianPDF x) := by
  obtain ⟨Cd, _, hbd⟩ := probHermite_poly_bound d; obtain ⟨Ce, _, hbe⟩ := probHermite_poly_bound e
  refine integrable_mul_stdGaussianPDF_of_poly_bound ((continuous_probHermite
    d).measurable.mul (continuous_probHermite e).measurable) (4 * (Cd * Ce) + 1) (d + e) fun x => ?_
  rw [abs_mul]; have := prod_one_add d e x; have := mul_le_mul (hbd x) (hbe x) (abs_nonneg _) (by positivity);
  nlinarith [pow_nonneg (abs_nonneg x) (d + e), show 0 ≤ Cd * Ce by positivity]
private lemma int_xpH (d e : ℕ) : Integrable (fun x : ℝ => x * (probHermite d x * probHermite e x) *
  stdGaussianPDF x) := by
  obtain ⟨Cd, _, hbd⟩ := probHermite_poly_bound d; obtain ⟨Ce, _, hbe⟩ := probHermite_poly_bound e
  refine integrable_mul_stdGaussianPDF_of_poly_bound (measurable_id.mul ((continuous_probHermite
    d).measurable.mul (continuous_probHermite e).measurable)) (8 * (Cd * Ce) + 1) (d + e + 1) fun x => ?_
  rw [abs_mul, abs_mul]
  have hmul : |probHermite d x| * |probHermite e x| ≤ (Cd * Ce) * ((1 + |x| ^ d) * (1 + |x| ^ e)) :=
    (mul_le_mul (hbd x) (hbe x) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h1 := hmul.trans (mul_le_mul_of_nonneg_left (prod_one_add d e x) (by positivity))
  have h2 := (mul_le_mul_of_nonneg_left h1 (abs_nonneg x)).trans
    ((mul_le_mul_of_nonneg_left (abs_mul_1add (d + e) x) (by positivity : 0 ≤ (Cd * Ce) * 4)).trans_eq' (by ring))
  linarith [pow_nonneg (abs_nonneg x) (d + e + 1), show (0 : ℝ) ≤ Cd * Ce by positivity]
/-- Orthogonality of `probHermite` polynomials under `stdGaussian`: `∫ He_d He_e dγ = d!` if `d = e` else `0`. -/
theorem integral_probHermite_mul :
    ∀ d e : ℕ, ∫ x, probHermite d x * probHermite e x ∂stdGaussian = if d = e then (d.factorial : ℝ) else 0
  | 0, 0 => by simp [probHermite]
  | 0, e' + 1 => by
    rw [integral_stdGaussian_eq, show (fun x => probHermite 0 x * probHermite (e' + 1) x * stdGaussianPDF x) =
      fun x => x * (probHermite 0 x * probHermite e' x) * stdGaussianPDF x - ((e' : ℝ) * (probHermite 0 x *
      probHermite (e' - 1) x * stdGaussianPDF x)) from funext fun x => by rw [pH_s e' x]; simp [probHermite]; ring,
      integral_sub (int_xpH 0 e') ((i_pH_p 0 (e' - 1)).const_mul _), show ∫ x, x * (probHermite 0 x *
        probHermite e' x) * stdGaussianPDF x = ∫ x, (e' : ℝ) * (probHermite 0 x * probHermite (e' - 1) x *
        stdGaussianPDF x) by convert pH_st 0 e' using 2 with x; ring, sub_self]; simp
  | d + 1, 0 => by
    rw [show ∫ x, probHermite (d + 1) x * probHermite 0 x ∂stdGaussian = ∫ x, probHermite 0 x * probHermite (d +
    1) x ∂stdGaussian by congr 1; ext x; ring, integral_probHermite_mul 0 (d + 1)]; simp
  | d + 1, e' + 1 => by
    rw [integral_stdGaussian_eq]; have hst := pH_st d (e' + 1); simp only [Nat.add_sub_cancel] at hst
    rw [show (fun x =>
      ((d : ℝ) * probHermite (d - 1) x * probHermite (e' + 1) x + ((e' + 1 : ℕ) : ℝ) * probHermite d x *
      probHermite e' x) * stdGaussianPDF x) = fun x => (d : ℝ) * (probHermite (d - 1) x * probHermite (e' + 1) x *
      stdGaussianPDF x) + (e' + 1 : ℝ) * (probHermite d x * probHermite e' x * stdGaussianPDF x) from funext fun x =>
      by push_cast; ring,
      integral_add ((i_pH_p (d - 1) (e' + 1)).const_mul _) ((i_pH_p d e').const_mul _)] at hst
    simp_rw [integral_const_mul] at hst
    rw [show (fun x => probHermite (d + 1) x * probHermite (e' + 1) x * stdGaussianPDF x) = fun x => x *
      (probHermite d x * probHermite (e' + 1) x) * stdGaussianPDF x - ((d : ℝ) * (probHermite (d - 1) x *
      probHermite (e' + 1) x * stdGaussianPDF x)) from funext fun x => by rw [pH_s d x]; ring,
      integral_sub (int_xpH d (e' + 1)) ((i_pH_p (d - 1) (e' + 1)).const_mul _), integral_const_mul, hst,
        add_sub_cancel_left]
    have h1 := integral_probHermite_mul d e'; rw [integral_stdGaussian_eq] at h1; rw [h1];
    by_cases hde : d = e' <;> simp [hde, Nat.factorial_succ]
private lemma pH_rot_bd (d : ℕ) (θ x : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, |probHermite d (Real.cos θ * x + Real.sin θ * y)| ≤ C * (1 + |y| ^ d) := by
  obtain ⟨C, hC, hbd⟩ := probHermite_poly_bound d; refine ⟨2 * C * (2 * (1 + |x|)) ^ d + 1, by positivity, fun y => ?_⟩
  have harg : |Real.cos θ * x + Real.sin θ * y| ≤ (1 + |x|) * (1 + |y|) := (abs_add_le _ _).trans (by
    rw [abs_mul, abs_mul]; nlinarith [mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (abs_nonneg x),
      mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (abs_nonneg y), abs_nonneg x, abs_nonneg y])
  have h1y : (1 + |y|) ^ d ≤ 2 ^ d * (1 + |y| ^ d) := by
    rcases le_total |y| 1 with hy | hy
    · exact (pow_le_pow_left₀ (by positivity) (by linarith) d).trans (le_mul_of_one_le_right (by positivity) (by
        linarith [pow_nonneg (abs_nonneg y) d]))
    · have hp' : (1 + |y|) ^ d ≤ (2 : ℝ) ^ d * |y| ^ d := (pow_le_pow_left₀ (by positivity) (by linarith)
      d).trans_eq (mul_pow _ _ _)
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ d by positivity]
  have hpow : |Real.cos θ * x + Real.sin θ * y| ^ d ≤ (2 * (1 + |x|)) ^ d * (1 + |y| ^ d) :=
    (pow_le_pow_left₀ (abs_nonneg _) harg d).trans ((by rw [mul_pow] : ((1 + |x|) * (1 + |y|)) ^ d = _).symm ▸
      ((mul_le_mul_of_nonneg_left h1y (by positivity)).trans_eq (by rw [mul_pow]; ring)))
  have h1p : 1 ≤ (2 * (1 + |x|)) ^ d := one_le_pow₀ (by linarith [abs_nonneg x])
  have h2p : 0 ≤ (2 * (1 + |x|)) ^ d := (by positivity)
  have h1_le : 1 ≤ (2 * (1 + |x|)) ^ d * (1 + |y| ^ d) := one_le_mul_of_one_le_of_one_le h1p (by
    linarith [pow_nonneg (abs_nonneg y) d])
  have hsum_le : 1 + |Real.cos θ * x + Real.sin θ * y| ^ d ≤ 2 * (2 * (1 + |x|)) ^ d * (1 + |y| ^ d) := (by linarith)
  exact (hbd _).trans ((mul_le_mul_of_nonneg_left hsum_le hC).trans (by nlinarith [mul_nonneg hC h2p]))
private lemma int_pH_rot_pdf (d : ℕ) (θ x : ℝ) :
    Integrable (fun y : ℝ => probHermite d (Real.cos θ * x + Real.sin θ * y) * stdGaussianPDF y) := by
  obtain ⟨C, _, hbd⟩ := pH_rot_bd d θ x
  exact integrable_mul_stdGaussianPDF_of_poly_bound ((continuous_probHermite d).measurable.comp (by fun_prop)) C d hbd
private lemma int_ypH_rot_pdf (d : ℕ) (θ x : ℝ) :
    Integrable (fun y : ℝ => y * probHermite d (Real.cos θ * x + Real.sin θ * y) * stdGaussianPDF y) := by
  obtain ⟨C, hC, hbd⟩ := pH_rot_bd d θ x; refine integrable_mul_stdGaussianPDF_of_poly_bound
    (measurable_id.mul ((continuous_probHermite d).measurable.comp (by fun_prop))) (2 * C) (d + 1) fun y => ?_
  have hy := abs_mul_1add d y
  rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hbd y) (abs_nonneg y)).trans (by nlinarith)
/-- Mehler identity on univariate Hermite polynomials: `∫ He_d(cos θ x + sin θ y) dγ(y) = (cos θ)^d He_d(x)`. -/
theorem integral_probHermite_rot : ∀ (d : ℕ) (θ x : ℝ),
      ∫ y, probHermite d (Real.cos θ * x + Real.sin θ * y) ∂stdGaussian = Real.cos θ ^ d * probHermite d x
  | 0, _, _ => by simp [probHermite]
  | 1, θ, x => by
    simp only [probHermite, pow_one]
    rw [show (fun y : ℝ => Real.cos θ * x + Real.sin θ * y) = fun y => (Real.cos θ * x) + Real.sin θ * y from rfl,
      integral_add (integrable_const _) (int_id_gau.const_mul _), integral_const, integral_const_mul,
        integral_stdGaussian_id]; simp
  | d + 2, θ, x => by
    rw [integral_stdGaussian_eq]; let g : ℝ → ℝ := fun y => probHermite (d + 1) (Real.cos θ * x + Real.sin θ * y)
    let g' : ℝ → ℝ := fun y => Real.sin θ * ((d + 1 : ℝ) * probHermite d (Real.cos θ * x + Real.sin θ * y))
    have hgd : ∀ y : ℝ, HasDerivAt g (g' y) y := fun y => by
      have ha : HasDerivAt (fun t : ℝ => Real.cos θ * x + Real.sin θ * t) (Real.sin θ) y := by
        convert (hasDerivAt_const y _).add ((hasDerivAt_id' y).const_mul (Real.sin θ)) using 1; ring
      refine ((hasDerivAt_probHermite (d + 1) _).comp y ha).congr_deriv ?_; dsimp [g']; push_cast; ring
    obtain ⟨C1, _, hbd1⟩ := pH_rot_bd (d + 1) θ x; obtain ⟨C0, _, hbd0⟩ := pH_rot_bd d θ x
    have hst : ∫ y, y * g y * stdGaussianPDF y = ∫ y, g' y * stdGaussianPDF y := by
      let K := C1 + 2 * |Real.sin θ| * (d + 1 : ℝ) * C0 + 1; refine stdGaussian_stein_identity hgd K (d + 1) fun y => ?_
      have := one_add_le2 d (d + 1) (by omega) y
      have hg2 : |g' y| ≤ |Real.sin θ| * (d + 1 : ℝ) * C0 * (1 + |y| ^ d) := by
        dsimp [g']; rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ d + 1)]
        have := mul_le_mul_of_nonneg_left (hbd0 y) (by positivity : (0 : ℝ) ≤ |Real.sin θ| * (d + 1 : ℝ)); nlinarith
      have := pow_nonneg (abs_nonneg y) (d + 1); have : 0 ≤ |Real.sin θ| * (d + 1 : ℝ) * C0 := by positivity
      refine ⟨(hbd1 y).trans (by dsimp [K]; nlinarith), hg2.trans (by dsimp [K]; nlinarith)⟩
    have hi1 := (int_pH_rot_pdf (d + 1) θ x).const_mul (Real.cos θ * x)
    have hi2 := (int_ypH_rot_pdf (d + 1) θ x).const_mul (Real.sin θ)
    have hi3 := (int_pH_rot_pdf d θ x).const_mul (d + 1 : ℝ)
    have hadd_i := integral_add hi1 (hi2.sub hi3); have hsub_i := integral_sub hi2 hi3;
    simp only [Pi.sub_apply] at hadd_i hsub_i
    have hpt : (fun y => probHermite (d + 2) (Real.cos θ * x + Real.sin θ * y) * stdGaussianPDF y) =
        fun y => (Real.cos θ * x) * (g y * stdGaussianPDF y) + (Real.sin θ * (y * g y * stdGaussianPDF y) - (d +
          1 : ℝ) * (probHermite d (Real.cos θ * x + Real.sin θ * y) * stdGaussianPDF y)) :=
      funext fun y => by rw [probHermite]; dsimp [g]; ring
    rw [hpt, hadd_i, hsub_i, integral_const_mul, integral_const_mul, integral_const_mul, hst,
      show ∫ y, g' y * stdGaussianPDF y = Real.sin θ * (d + 1 : ℝ) * ∫ y, probHermite d (Real.cos θ * x + Real.sin θ *
        y) * stdGaussianPDF y from by
        rw [← integral_const_mul]; congr 1; ext y; dsimp [g']; ring]
    have hih1 := integral_probHermite_rot (d + 1) θ x; have hih0 := integral_probHermite_rot d θ x
    rw [integral_stdGaussian_eq] at hih1 hih0; rw [hih1, hih0]
    have hs2 : Real.sin θ ^ 2 - 1 = -(Real.cos θ ^ 2) := (by linarith [Real.cos_sq_add_sin_sq θ])
    calc _ = Real.cos θ ^ (d + 2) * (x * probHermite (d + 1) x) + (Real.sin θ ^ 2 - 1) * ((d + 1 : ℝ) *
          (Real.cos θ ^ d * probHermite d x)) := by ring
      _ = _ := by rw [hs2, probHermite]; ring
/-- Orthonormal univariate probabilists' Hermite polynomial `h_d(x) = He_d(x) / √(d!)`. -/
noncomputable def normHermite (d : ℕ) (x : ℝ) : ℝ := probHermite d x / √(d.factorial : ℝ)
/-- Orthonormality `∫ h_d h_e dγ = δ_{d, e}` under `stdGaussian`. -/
lemma integral_normHermite_mul (d e : ℕ) :
    ∫ x, normHermite d x * normHermite e x ∂stdGaussian = if d = e then 1 else 0 := by
  have hpt : (fun x => normHermite d x * normHermite e x) =
      fun x => (√(d.factorial : ℝ) * √(e.factorial : ℝ))⁻¹ * (probHermite d x * probHermite e x) := by
    ext x; unfold normHermite; ring
  rw [hpt, integral_const_mul, integral_probHermite_mul]; by_cases h : d = e
  · subst h; simp only [↓reduceIte]; have hf : 0 < (d.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos d)
    rw [Real.mul_self_sqrt hf.le, inv_mul_cancel₀ hf.ne']
  { simp [h] }
/-- Mehler eigenvalue identity on orthonormal `normHermite d`. -/
lemma integral_normHermite_rot (d : ℕ) (θ x : ℝ) :
    ∫ y, normHermite d (Real.cos θ * x + Real.sin θ * y) ∂stdGaussian = Real.cos θ ^ d * normHermite d x := by
  have hpt : (fun y => normHermite d (Real.cos θ * x + Real.sin θ * y)) =
      fun y => (√(d.factorial : ℝ))⁻¹ * probHermite d (Real.cos θ * x + Real.sin θ * y) := by
    ext y; unfold normHermite; ring
  rw [hpt, integral_const_mul, integral_probHermite_rot]; unfold normHermite; ring
/-- Tensorized multivariate orthonormal Hermite polynomial `H_α(x) = ∏_i h_{α i}(x i)`. -/
noncomputable def hermiteProd (n : ℕ) (α : Fin n → ℕ) (x : Fin n → ℝ) : ℝ := ∏ i : Fin n, normHermite (α i) (x i)
/-- Total Hermite degree `|α| = ∑_i α_i`. -/
def multiDeg (n : ℕ) (α : Fin n → ℕ) : ℕ := ∑ i : Fin n, α i
/-- Finite index set `{α : Fin n → ℕ | ∑_i α_i < k}` for degree-`< k` Hermite projection. -/
def degLtSet (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range k).filter fun α => multiDeg n α < k
/-- Membership characterization for `degLtSet n k`. -/
lemma mem_degLtSet {n k : ℕ} {α : Fin n → ℕ} : α ∈ degLtSet n k ↔ multiDeg n α < k := by
  unfold degLtSet; rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun i => Finset.mem_range.2 ?_, h⟩⟩
  exact lt_of_le_of_lt (Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)) h
/-- Measurability of multivariate orthonormal Hermite polynomials. -/
lemma measurable_hermiteProd (n : ℕ) (α : Fin n → ℕ) : Measurable (hermiteProd n α) := by
  unfold hermiteProd normHermite; exact Finset.measurable_prod _ fun i _ =>
    (((continuous_probHermite (α i)).measurable.comp (measurable_pi_apply i)).div_const _)
/-- Gaussian integrability of products of multivariate Hermite polynomials. -/
lemma integrable_hermiteProd_mul (n : ℕ) (α β : Fin n → ℕ) :
    Integrable (fun x : Fin n → ℝ => hermiteProd n α x * hermiteProd n β x) (stdGaussianPi n) := by
  let f : (i : Fin n) → ℝ → ℝ := fun i t => normHermite (α i) t * normHermite (β i) t
  have hpt : (fun x : Fin n → ℝ => hermiteProd n α x * hermiteProd n β x) = fun x => ∏ i, f i (x i) := by
    ext x; unfold hermiteProd; rw [← Finset.prod_mul_distrib]
  rw [hpt, stdGaussianPi]; refine Integrable.fin_nat_prod fun i => ?_
  have hid : Integrable (fun t : ℝ => probHermite (α i) t * probHermite (β i) t) stdGaussian := by
    rw [stdGaussian, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    convert i_pH_p (α i) (β i) using 1; ext t; rw [toReal_gaussianPDF, stdGaussianPDF_eq_gaussianPDFReal]
  have hsc : f i = fun t => (√((α i).factorial : ℝ) * √((β i).factorial : ℝ))⁻¹ *
      (probHermite (α i) t * probHermite (β i) t) := by ext t; dsimp [f]; unfold normHermite; ring
  rw [hsc]; exact hid.const_mul _
/-- Orthonormality `∫ H_α H_β dγⁿ = δ_{α, β}`. -/
theorem hermiteProd_orthogonal (n : ℕ) (α β : Fin n → ℕ) :
    ∫ x, hermiteProd n α x * hermiteProd n β x ∂(stdGaussianPi n) = if α = β then 1 else 0 := by
  let f : (i : Fin n) → ℝ → ℝ := fun i t => normHermite (α i) t * normHermite (β i) t
  have hpt : (fun x : Fin n → ℝ => hermiteProd n α x * hermiteProd n β x) = fun x => ∏ i, f i (x i) := by
    ext x; unfold hermiteProd; rw [← Finset.prod_mul_distrib]
  rw [hpt, stdGaussianPi, integral_fin_nat_prod_eq_prod f]; simp_rw [f, integral_normHermite_mul]; by_cases h : α = β
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i, α i ≠ β i := (by by_contra ha; push Not at ha; exact h (funext ha))
    rcases hex with ⟨i, hi⟩; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
/-- Rotation vector `cos θ · p.1 + sin θ · p.2` on `ℝ^n × ℝ^n`. -/
noncomputable def rotVec (n : ℕ) (θ : ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℝ :=
  fun i => Real.cos θ * p.1 i + Real.sin θ * p.2 i
/-- Orthogonal complement `-sin θ · p.1 + cos θ · p.2`. -/
noncomputable def rotVec' (n : ℕ) (θ : ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℝ :=
  fun i => -Real.sin θ * p.1 i + Real.cos θ * p.2 i
/-- Orthogonal rotation map `(x, y) ↦ (cos θ x + sin θ y, -sin θ x + cos θ y)` on `ℝ^n × ℝ^n`. -/
noncomputable def rotStep (n : ℕ) (θ : ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    (Fin n → ℝ) × (Fin n → ℝ) := (rotVec n θ p, rotVec' n θ p)
@[fun_prop]
private lemma m_rV (n : ℕ) (θ : ℝ) : Measurable (rotVec n θ) := by unfold rotVec; fun_prop
@[fun_prop]
private lemma m_rS (n : ℕ) (θ : ℝ) : Measurable (rotStep n θ) := by unfold rotStep rotVec rotVec'; fun_prop
private lemma rotP2_pres (θ : ℝ) : (stdGaussian.prod stdGaussian).map (fun p : ℝ × ℝ =>
      (Real.cos θ * p.1 + Real.sin θ * p.2, -Real.sin θ * p.1 + Real.cos θ * p.2)) = stdGaussian.prod stdGaussian := by
  let R : ℝ × ℝ → ℝ × ℝ := fun p => (Real.cos θ * p.1 + Real.sin θ * p.2, -Real.sin θ * p.1 + Real.cos θ * p.2)
  have hRm : Measurable R := (by fun_prop); have : IsProbabilityMeasure ((stdGaussian.prod stdGaussian).map R) :=
    (Measure.isProbabilityMeasure_map_iff hRm.aemeasurable).2 inferInstance
  rw [← charFun_eq_prod_iff]; intro t; let t1 := (WithLp.ofLp t).1; let t2 := (WithLp.ofLp t).2
  let u1 := Real.cos θ * t1 - Real.sin θ * t2; let u2 := Real.sin θ * t1 + Real.cos θ * t2
  have htoLp_m : Measurable (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ)) := (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurable
  rw [Measure.map_map htoLp_m hRm, charFun_apply, integral_map (htoLp_m.comp hRm).aemeasurable (by fun_prop)]
  have hexp : (fun p : ℝ × ℝ => Complex.exp (inner ℝ ((WithLp.toLp 2 ∘ R) p) t * Complex.I)) =
      fun p => Complex.exp ((p.1 : ℂ) * (u1 : ℂ) * Complex.I) * Complex.exp ((p.2 : ℂ) * (u2 : ℂ) * Complex.I) := by
    ext p; have hin : inner ℝ ((WithLp.toLp 2 ∘ R) p) t = p.1 * u1 + p.2 * u2 := by
      change inner ℝ (WithLp.toLp 2 (R p)) t = _; rw [WithLp.prod_inner_apply]; simp only [Real.inner_apply];
      dsimp [R, t1, t2, u1, u2]; ring
    rw [hin, Complex.ofReal_add, add_mul, Complex.exp_add]; simp only [Complex.ofReal_mul]
  rw [hexp, integral_prod_mul (f := fun x : ℝ => Complex.exp ((x : ℂ) * (u1 : ℂ) * Complex.I))
    (g := fun y : ℝ => Complex.exp ((y : ℂ) * (u2 : ℂ) * Complex.I))]
  have hc : ∀ w : ℝ, ∫ p1 : ℝ, Complex.exp ((p1 : ℂ) * (w : ℂ) * Complex.I) ∂stdGaussian = charFun stdGaussian w :=
    fun w => by
    rw [charFun_apply_real]; congr 1; ext x; ring_nf
  rw [hc u1, hc u2, stdGaussian, charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal,
    charFun_gaussianReal, ← Complex.exp_add, ← Complex.exp_add]; congr 1
  have hu : u1 ^ 2 + u2 ^ 2 = t1 ^ 2 + t2 ^ 2 := by
    dsimp [u1, u2]; exact (show (Real.cos θ * t1 - Real.sin θ * t2) ^ 2 + (Real.sin θ * t1 + Real.cos θ * t2) ^ 2 =
      (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (t1 ^ 2 + t2 ^ 2) by ring).trans (by rw [Real.cos_sq_add_sin_sq θ, one_mul])
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one, Complex.ofReal_one, one_mul]
  calc -((u1 : ℂ) ^ 2 / 2) + -((u2 : ℂ) ^ 2 / 2) = -(((u1 ^ 2 + u2 ^ 2 : ℝ) : ℂ) / 2) := by push_cast; ring
    _ = -(((t1 ^ 2 + t2 ^ 2 : ℝ) : ℂ) / 2) := by rw [hu]
    _ = -((t.ofLp.1 : ℂ) ^ 2 / 2) + -((t.ofLp.2 : ℂ) ^ 2 / 2) := by dsimp [t1, t2]; push_cast; ring
private lemma swapMid_pres {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μ₁ : Measure α) (μ₂ : Measure β) (ν₁ : Measure γ)
    (ν₂ : Measure δ) [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂] :
    ((μ₁.prod μ₂).prod (ν₁.prod ν₂)).map (fun q : (α × β) × (γ × δ) => ((q.1.1, q.2.1), (q.1.2, q.2.2))) =
      (μ₁.prod ν₁).prod (μ₂.prod ν₂) := by
  let sw : (α × β) × (γ × δ) → (α × γ) × (β × δ) := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
  have hswm : Measurable sw := (by fun_prop)
  ext S hS; rw [Measure.map_apply hswm hS, ← lintegral_indicator_one (hswm hS), ← lintegral_indicator_one hS]
  let I : (α × γ) × (β × δ) → ℝ≥0∞ := S.indicator 1
  have hm_l : Measurable (fun q => I (sw q)) := (measurable_one.indicator hS).comp hswm
  have hm_r : Measurable I := measurable_one.indicator hS
  rw [show (sw ⁻¹' S).indicator (1 : (α × β) × (γ × δ) → ℝ≥0∞) = fun q => I (sw q) from rfl,
    lintegral_prod _ hm_l.aemeasurable, lintegral_prod _ hm_r.aemeasurable,
    lintegral_prod _ (hm_l.lintegral_prod_right' (ν := ν₁.prod ν₂)).aemeasurable,
    lintegral_prod _ (hm_r.lintegral_prod_right' (ν := μ₂.prod ν₂)).aemeasurable]
  refine lintegral_congr fun a => ?_; have hm_in := (hm_r.comp (((measurable_const (a := a)).prodMk (measurable_snd.comp
    measurable_fst)).prodMk ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right' (ν :=
    ν₂)
  rw [show (fun b => ∫⁻ q2, I (sw ((a, b), q2)) ∂(ν₁.prod ν₂)) = fun b => ∫⁻ c, ∫⁻ d', I ((a, c), (b, d')) ∂ν₂ ∂ν₁ from
      funext fun b =>
        lintegral_prod _ ((hm_r.comp (((measurable_const (a := a)).prodMk measurable_fst).prodMk ((measurable_const (a
        := b)).prodMk measurable_snd))).aemeasurable),
    show (fun c => ∫⁻ q2, I ((a, c), q2) ∂(μ₂.prod ν₂)) = fun c => ∫⁻ b, ∫⁻ d', I ((a, c), (b, d')) ∂ν₂ ∂μ₂ from
      funext fun c => lintegral_prod _ ((hm_r.comp (((measurable_const (a := a)).prodMk (measurable_const (a :=
        c))).prodMk (measurable_fst.prodMk measurable_snd))).aemeasurable)]
  exact lintegral_lintegral_swap hm_in.aemeasurable
/-- Rotational invariance of `(stdGaussianPi n).prod (stdGaussianPi n)` under `rotStep n θ`. -/
theorem rotStep_preserves : ∀ (n : ℕ) (θ : ℝ), ((stdGaussianPi n).prod (stdGaussianPi n)).map (rotStep n θ) =
  (stdGaussianPi n).prod (stdGaussianPi n)
  | 0, θ => by
    ext S hS;
    rw [Measure.map_apply (m_rS 0 θ) hS, show rotStep 0 θ ⁻¹' S = S by
      ext p; simp only [Set.mem_preimage]; convert Iff.rfl;
      exact Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)]
  | n + 1, θ => by
    let fc : ℝ × (Fin n → ℝ) → Fin (n + 1) → ℝ := fun q => Fin.cons q.1 q.2;
    let sw : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) → (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) := fun q => ((q.1.1,
      q.2.1), (q.1.2, q.2.2))
    let r2 : ℝ × ℝ → ℝ × ℝ := fun p => (Real.cos θ * p.1 + Real.sin θ * p.2, -Real.sin θ * p.1 + Real.cos θ * p.2);
    let fcs : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) := fun q =>
      (Fin.cons q.1.1 q.2.1, Fin.cons q.1.2 q.2.2)
    have hr2m : Measurable r2 := (by fun_prop); have hfcsm : Measurable fcs := (by fun_prop)
    have hprod_eq : (stdGaussianPi (n + 1)).prod (stdGaussianPi (n + 1)) =
      (((stdGaussian.prod stdGaussian).prod ((stdGaussianPi n).prod (stdGaussianPi n))).map fcs) := by
      rw [stdGaussianPi_succ n];
      change ((stdGaussian.prod (stdGaussianPi n)).map fc).prod ((stdGaussian.prod (stdGaussianPi n)).map fc) = _
      rw [Measure.map_prod_map _ _ (by fun_prop : Measurable fc) (by fun_prop : Measurable fc),
        ← swapMid_pres stdGaussian (stdGaussianPi n) stdGaussian (stdGaussianPi n), Measure.map_map hfcsm (by
          fun_prop : Measurable sw)]; rfl
    have hcomp : rotStep (n + 1) θ ∘ fcs = fcs ∘ Prod.map r2 (rotStep n θ) := by
      ext q i <;> refine Fin.cases ?_ ?_ i <;> simp [fcs, rotStep, rotVec, rotVec', r2]
    rw [hprod_eq, Measure.map_map (m_rS (n + 1) θ) hfcsm, hcomp, ← Measure.map_map hfcsm (hr2m.prodMap (m_rS n θ)),
      ← Measure.map_prod_map _ _ hr2m (m_rS n θ), rotP2_pres θ, rotStep_preserves n θ]
/-- Marginal of `rotVec n θ` under `γⁿ × γⁿ` is `γⁿ`. -/
lemma rotVec_marginal (n : ℕ) (θ : ℝ) :
    ((stdGaussianPi n).prod (stdGaussianPi n)).map (rotVec n θ) = stdGaussianPi n := by
  have hfst : rotVec n θ = Prod.fst ∘ rotStep n θ := rfl
  rw [hfst, ← Measure.map_map measurable_fst (m_rS n θ), rotStep_preserves n θ, ← Measure.fst, Measure.fst_prod]
private lemma stdGau_neg : stdGaussian.map Neg.neg = stdGaussian := by
  rw [show (Neg.neg : ℝ → ℝ) = fun x => -1 * x from funext fun x => by
    ring, stdGaussian, gaussianReal_map_const_mul]; simp
private lemma stdGauPi_neg (n : ℕ) : (stdGaussianPi n).map Neg.neg = stdGaussianPi n := by
  rw [stdGaussianPi, show (Neg.neg : (Fin n → ℝ) → Fin n → ℝ) = fun x i => -x i from rfl,
    Measure.pi_map_pi fun _ => measurable_neg.aemeasurable]; simp_rw [stdGau_neg]
/-- Law of `(x, cos θ x + sin θ y)` equals law of `(cos θ x + sin θ y, x)`. -/
lemma rotPair_swap_preserves (n : ℕ) (θ : ℝ) :
    ((stdGaussianPi n).prod (stdGaussianPi n)).map (fun p => (rotVec n θ p, p.1)) =
      ((stdGaussianPi n).prod (stdGaussianPi n)).map (fun p => (p.1, rotVec n θ p)) := by
  let flipSnd : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) := fun q => (q.1, -q.2)
  let T := flipSnd ∘ rotStep n θ; have hTm : Measurable T := (measurable_fst.prodMk measurable_snd.neg).comp (m_rS n θ)
  have hT_pres : ((stdGaussianPi n).prod (stdGaussianPi n)).map T = (stdGaussianPi n).prod (stdGaussianPi n) := by
    change ((stdGaussianPi n).prod (stdGaussianPi n)).map (flipSnd ∘ rotStep n θ) = _
    rw [← Measure.map_map (by fun_prop : Measurable flipSnd) (m_rS n θ), rotStep_preserves n θ,
      show flipSnd = Prod.map id Neg.neg from rfl, ← Measure.map_prod_map _ _ measurable_id measurable_neg,
        Measure.map_id, stdGauPi_neg]
  have hinv : (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (p.1, rotVec n θ p)) ∘ T = fun p => (rotVec n θ p, p.1) := by
    ext p i
    · rfl
    · simp only [Function.comp_def, T, flipSnd, rotStep, rotVec, rotVec', Pi.neg_apply]
      calc Real.cos θ * (Real.cos θ * p.1 i + Real.sin θ * p.2 i) + Real.sin θ * -(-Real.sin θ * p.1 i + Real.cos θ *
            p.2 i)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * p.1 i := by ring
        _ = p.1 i := by rw [Real.cos_sq_add_sin_sq θ, one_mul]
  rw [← hinv, ← Measure.map_map (measurable_fst.prodMk (m_rV n θ)) hTm, hT_pres]
/-- Rotational `L¹` noise sensitivity `𝔼_{(x,y)}[|f(x) - f(cos θ x + sin θ y)|]`. -/
noncomputable def rotL1Sens (n : ℕ) (θ : ℝ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ p : (Fin n → ℝ) × (Fin n → ℝ), |f p.1 - f (rotVec n θ p)| ∂((stdGaussianPi n).prod (stdGaussianPi n))
/-- **KKO '12/'18 Rotational Subadditivity:** `rotL1Sens n (m * θ) f ≤ m * rotL1Sens n θ f`. -/
theorem kko_rotL1Sens_subadditive (n : ℕ) (θ : ℝ) (m : ℕ) {f : (Fin n → ℝ) → ℝ} (hm : Measurable f) (M : ℝ) (hf : ∀ x,
  |f x| ≤ M) : rotL1Sens n ((m : ℝ) * θ) f ≤ (m : ℝ) * rotL1Sens n θ f := by
  let ν := (stdGaussianPi n).prod (stdGaussianPi n)
  have hint_m : ∀ α β : ℝ, Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => |f (rotVec n α p) -
    f (rotVec n β p)|) ν := fun α β =>
    Integrable.of_mem_Icc 0 (2 *
      M) (((hm.comp (m_rV n _)).sub (hm.comp (m_rV n _))).norm.aemeasurable) (ae_of_all _ fun p => ⟨abs_nonneg _,
      (abs_sub _ _).trans (by linarith [hf (rotVec n α p), hf (rotVec n β p)])⟩)
  have hz : ∀ p, rotVec n 0 p = p.1 := fun p => by ext i; simp [rotVec]
  have hstep : ∀ j : ℕ, ∫ p, |f (rotVec n ((j : ℝ) * θ) p) - f (rotVec n (((j + 1 : ℕ) : ℝ) * θ) p)| ∂ν =
    rotL1Sens n θ f := fun j => by
    have hpt : (fun p : (Fin n → ℝ) × (Fin n → ℝ) => |f (rotVec n ((j : ℝ) * θ) p) -
      f (rotVec n (((j + 1 : ℕ) : ℝ) * θ) p)|) = fun p => |f (rotStep n ((j : ℝ) * θ) p).1 -
      f (rotVec n θ (rotStep n ((j : ℝ) * θ) p))| := funext fun p => by
      rw [show rotVec n (((j + 1 : ℕ) : ℝ) * θ) p = rotVec n θ (rotStep n ((j : ℝ) * θ) p) by
        ext i; simp only [rotVec, rotStep, rotVec', Nat.cast_add, Nat.cast_one];
        rw [show ((j : ℝ) + 1) * θ = (j : ℝ) * θ + θ by ring, Real.cos_add, Real.sin_add]; ring]; rfl
    have hmap_eq := (integral_map (μ := ν) (m_rS n ((j : ℝ) *
      θ)).aemeasurable (continuous_abs.measurable.comp ((hm.comp measurable_fst).sub (hm.comp (m_rV n
      θ)))).aestronglyMeasurable).symm
    rw [rotStep_preserves] at hmap_eq; rw [hpt]; exact hmap_eq
  have htri : ∀ p : (Fin n → ℝ) × (Fin n → ℝ), |f p.1 - f (rotVec n ((m : ℝ) * θ) p)| ≤ ∑ j ∈ Finset.range m,
    |f (rotVec n ((j : ℝ) * θ) p) - f (rotVec n (((j + 1 : ℕ) : ℝ) * θ) p)| := fun p => by
    rw [← hz p]; induction m with
    | zero => simp | succ k ih => rw [Finset.sum_range_succ]; exact (abs_sub_le _ _ _).trans (add_le_add ih le_rfl)
  calc rotL1Sens n ((m : ℝ) * θ) f ≤ ∫ p, ∑ j ∈ Finset.range m, |f (rotVec n ((j : ℝ) * θ) p) -
        f (rotVec n (((j + 1 : ℕ) : ℝ) * θ) p)| ∂ν :=
        integral_mono ((hint_m 0 ((m : ℝ) * θ)).congr (ae_of_all _ fun p => by
          dsimp only; rw [hz p])) (MeasureTheory.integrable_finsetSum _ fun j _ => hint_m _ _) htri
    _ = ∑ j ∈ Finset.range m, ∫ p, |f (rotVec n ((j : ℝ) * θ) p) - f (rotVec n (((j + 1 : ℕ) : ℝ) * θ) p)| ∂ν :=
      MeasureTheory.integral_finsetSum _ fun j _ => hint_m _ _
    _ = (m : ℝ) * rotL1Sens n θ f := by simp_rw [hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
/-- Hermite coefficient `f̂(α) = ∫ f H_α dγⁿ`. -/
noncomputable def hermiteCoeff (n : ℕ) (f : (Fin n → ℝ) → ℝ) (α : Fin n → ℕ) : ℝ :=
  ∫ x, f x * hermiteProd n α x ∂(stdGaussianPi n)
/-- Degree-`< k` Hermite projection `f^{< k}(x) = ∑_{|α| < k} f̂(α) H_α(x)`. -/
noncomputable def hermiteProjLt (n k : ℕ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ α ∈ degLtSet n k, hermiteCoeff n f α * hermiteProd n α x
/-- Gaussian expectation `𝔼[f] = ∫ f dγⁿ`. -/
noncomputable def gaussianExpect (n : ℕ) (f : (Fin n → ℝ) → ℝ) : ℝ := ∫ x, f x ∂(stdGaussianPi n)
/-- Gaussian `L²` squared norm `𝔼[f²] = ∫ f² dγⁿ`. -/
noncomputable def gaussianL2Sq (n : ℕ) (f : (Fin n → ℝ) → ℝ) : ℝ := ∫ x, f x ^ 2 ∂(stdGaussianPi n)
/-- Gaussian variance `Var(f) = 𝔼[(f - 𝔼 f)²]`. -/
noncomputable def gaussianVar (n : ℕ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ x, (f x - gaussianExpect n f) ^ 2 ∂(stdGaussianPi n)
/-- Degree-`≥ k` Gaussian Hermite tail weight `W^{≥ k}[f] = ‖f - f^{< k}‖₂²`. -/
noncomputable def gaussianFourierTail (n k : ℕ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ x, (f x - hermiteProjLt n k f x) ^ 2 ∂(stdGaussianPi n)
private lemma i_mhP {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hm : Measurable f) (hf2 : Integrable (fun x => f x ^ 2) (stdGaussianPi n)) (α : Fin n → ℕ) :
    Integrable (fun x => f x * hermiteProd n α x) (stdGaussianPi n) := by
  refine (hf2.add (integrable_hermiteProd_mul n α α)).mono'
    (hm.mul (measurable_hermiteProd n α)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  change |f x * hermiteProd n α x| ≤ f x ^ 2 + hermiteProd n α x * hermiteProd n α x
  rw [abs_mul]; nlinarith [sq_abs (f x), sq_abs (hermiteProd n α x), sq_nonneg (|f x| - |hermiteProd n α x|)]
private lemma hermiteProjLt_sq_eq (n k : ℕ) (f : (Fin n → ℝ) → ℝ) :
    (fun x => hermiteProjLt n k f x ^ 2) = fun x => ∑ α ∈ degLtSet n k, ∑ β ∈ degLtSet n k,
      (hermiteCoeff n f α * hermiteCoeff n f β) * (hermiteProd n α x * hermiteProd n β x) := by
  ext x; unfold hermiteProjLt; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ => by ring
/-- Orthogonal expansion of `W^{≥ k}[f] = 𝔼[f²] - ∑_{|α|<k} f̂(α)²`. -/
lemma gaussianFourierTail_eq {n : ℕ} (k : ℕ) {f : (Fin n → ℝ) → ℝ}
    (hm : Measurable f) (hf2 : Integrable (fun x => f x ^ 2) (stdGaussianPi n)) :
    gaussianFourierTail n k f = gaussianL2Sq n f - ∑ α ∈ degLtSet n k, hermiteCoeff n f α ^ 2 := by
  let γn := stdGaussianPi n; let P := hermiteProjLt n k f; let D := degLtSet n k
  have hP2_int : Integrable (fun x => P x ^ 2) γn := by
    rw [show (fun x => P x ^ 2) = _ from hermiteProjLt_sq_eq n k f]
    exact MeasureTheory.integrable_finsetSum _ fun _ _ => MeasureTheory.integrable_finsetSum _ fun _ _ =>
      (integrable_hermiteProd_mul n _ _).const_mul _
  have hfP_eq_pt : (fun x => f x * P x) = fun x => ∑ α ∈ D, hermiteCoeff n f α * (f x * hermiteProd n α x) :=
    funext fun x => by
    dsimp [P, D, hermiteProjLt]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hfP_int : Integrable (fun x => f x * P x) γn := by
    rw [hfP_eq_pt]; exact MeasureTheory.integrable_finsetSum _ fun α _ => (i_mhP hm hf2 α).const_mul _
  have hP2_eq : ∫ x, P x ^ 2 ∂γn = ∑ α ∈ D, hermiteCoeff n f α ^ 2 := by
    rw [show (fun x => P x ^ 2) = _ from hermiteProjLt_sq_eq n k f,
      MeasureTheory.integral_finsetSum _ fun α _ => MeasureTheory.integrable_finsetSum _ fun β _ =>
        (integrable_hermiteProd_mul n α β).const_mul _]
    refine Finset.sum_congr rfl fun α hα => ?_;
    rw [MeasureTheory.integral_finsetSum _ fun β _ => (integrable_hermiteProd_mul n α β).const_mul _]
    simp_rw [integral_const_mul, hermiteProd_orthogonal]; simp [D, hα, sq]
  have hfP_eq : ∫ x, f x * P x ∂γn = ∑ α ∈ D, hermiteCoeff n f α ^ 2 := by
    rw [hfP_eq_pt, MeasureTheory.integral_finsetSum _ fun α _ => (i_mhP hm hf2 α).const_mul _]
    exact Finset.sum_congr rfl fun α _ => by
      rw [integral_const_mul]; change hermiteCoeff n f α * hermiteCoeff n f α = _; rw [sq]
  unfold gaussianFourierTail gaussianL2Sq; rw [int_sq_sub hf2 hP2_int hfP_int, hfP_eq, hP2_eq]; ring
private lemma gV_l2 {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf1 : Integrable f (stdGaussianPi n)) (hf2 : Integrable (fun x =>
  f x ^ 2) (stdGaussianPi n)) : gaussianVar n f = gaussianL2Sq n f - gaussianExpect n f ^ 2 := by
  unfold gaussianVar gaussianL2Sq;
  rw [int_sq_sub hf2 (integrable_const _) (hf1.mul_const _), integral_mul_const, integral_const];
  simp [gaussianExpect]; ring
/-- Decomposition of Gaussian variance `Var(f)` into degree `1..k-1` Hermite weights plus `W^{≥ k}[f]`. -/
lemma gaussianVar_eq_sum_pos {n k : ℕ} (hk : 1 ≤ k) {f : (Fin n → ℝ) → ℝ} (hm : Measurable f)
    (hf1 : Integrable f (stdGaussianPi n)) (hf2 : Integrable (fun x => f x ^ 2) (stdGaussianPi n)) :
    gaussianVar n f = (∑ α ∈ degLtSet n k, if 0 < multiDeg n α then hermiteCoeff n f α ^ 2 else 0) +
      gaussianFourierTail n k f := by
  have h0m : (fun _ : Fin n => 0) ∈ degLtSet n k := mem_degLtSet.2 (by simpa [multiDeg])
  have hc0 : hermiteCoeff n f (fun _ => 0) = gaussianExpect n f := by
    unfold hermiteCoeff hermiteProd normHermite probHermite; simp [gaussianExpect]
  have hsplit : ∑ α ∈ degLtSet n k, hermiteCoeff n f α ^ 2 = gaussianExpect n f ^ 2 + ∑ α ∈ degLtSet n k, if 0 <
    multiDeg n α then hermiteCoeff n f α ^ 2 else 0 := by
    have hpt2 : ∀ α : Fin n → ℕ, hermiteCoeff n f α ^ 2 = (if α = (fun _ => 0) then hermiteCoeff n f α ^ 2 else 0) +
        (if 0 < multiDeg n α then hermiteCoeff n f α ^ 2 else 0) := fun α => by
      by_cases h0 : α = fun _ => 0; · simp [h0, multiDeg]
      have hp : 0 < multiDeg n α := by
        by_contra hz; apply h0; ext i;
        have := Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i); unfold multiDeg at hz; omega
      simp [h0, hp]
    rw [Finset.sum_congr rfl fun α _ => hpt2 α, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp [h0m, hc0]
  rw [gV_l2 hf1 hf2, gaussianFourierTail_eq k hm hf2, hsplit]; ring
/-- Multivariate Mehler identity: `∫ H_α(cos θ x + sin θ y) dγⁿ(y) = (cos θ)^{|α|} H_α(x)`. -/
lemma integral_hermiteProd_rot (n : ℕ) (α : Fin n → ℕ) (θ : ℝ) (x : Fin n → ℝ) :
    ∫ y, hermiteProd n α (rotVec n θ (x, y)) ∂(stdGaussianPi n) = Real.cos θ ^ multiDeg n α * hermiteProd n α x := by
  let f : (i : Fin n) → ℝ → ℝ := fun i t => normHermite (α i) (Real.cos θ * x i + Real.sin θ * t)
  change ∫ y, ∏ i, f i (y i) ∂(stdGaussianPi n) = _; rw [stdGaussianPi, integral_fin_nat_prod_eq_prod f]
  simp_rw [f, integral_normHermite_rot, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
/-- Rotational sensitivity at angle `π / 2` for `{0, 1}`-valued functions equals `2 * Var(f)`. -/
theorem rotL1Sens_pi_div_two {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hm : Measurable f)
    (hf01 : ∀ x, f x = 0 ∨ f x = 1) : rotL1Sens n (Real.pi / 2) f = 2 * gaussianVar n f := by
  let γn := stdGaussianPi n
  have hf_01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x => by rcases hf01 x with h | h <;> simp [h]
  have hf1 := iI01 hm hf_01 (μ := γn); have hf2 := int_sq01 hm hf_01 (μ := γn)
  have hsq : ∀ x y : Fin n → ℝ, |f x - f y| = (f x - f y) ^ 2 := fun x y => by
    rcases hf01 x with hx | hx <;> rcases hf01 y with hy | hy <;> simp [hx, hy]
  have hvec : ∀ p : (Fin n → ℝ) × (Fin n → ℝ), rotVec n (Real.pi / 2) p = p.2 := fun p => by
    ext i; simp [rotVec, Real.cos_pi_div_two, Real.sin_pi_div_two]
  unfold rotL1Sens; simp_rw [hvec, hsq]
  have hinner : ∀ x, ∫ y, (f x - f y) ^ 2 ∂γn = f x ^ 2 - 2 * f x * gaussianExpect n f + gaussianL2Sq n f := fun x => by
    rw [int_sq_sub (integrable_const _) hf2 (hf1.const_mul (f x)), integral_const_mul, integral_const]
    simp [γn, gaussianExpect, gaussianL2Sq]; ring
  rw [integral_prod _ (iI01 (by fun_prop) fun p => ⟨sq_nonneg _, by
    rcases hf01 p.1 with h1 | h1 <;> rcases hf01 p.2 with h2 | h2 <;> simp [h1, h2]⟩)]
  change ∫ x, (∫ y, (f x - f y) ^ 2 ∂γn) ∂γn = _; simp_rw [hinner]
  rw [show (fun x => f x ^ 2 - 2 * f x * gaussianExpect n f + gaussianL2Sq n f) =
      fun x => (f x - gaussianExpect n f) ^ 2 + (gaussianL2Sq n f - gaussianExpect n f ^ 2) from funext fun x => by
        ring]
  have hadd_i := integral_add (int_ssq hm measurable_const hf2 (integrable_const ((gaussianExpect n f) ^ 2)))
    (integrable_const (gaussianL2Sq n f - gaussianExpect n f ^ 2))
  rw [hadd_i, integral_const]; have hvar := gV_l2 hf1 hf2
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  linarith [show ∫ x, (f x - gaussianExpect n f) ^ 2 ∂γn = gaussianVar n f from rfl]
private lemma one_sub_pow_le_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : ∀ d : ℕ, 1 - r ^ d ≤ (d : ℝ) * (1 - r)
  | 0 => by simp
  | d + 1 => by
    have h := one_sub_pow_le_mul hr0 hr1 d; have hp := pow_le_one₀ (n := d) hr0 hr1
    have hd0 : 0 ≤ (d : ℝ) * (1 - r) := mul_nonneg (Nat.cast_nonneg d) (by linarith)
    calc 1 - r ^ (d + 1) = (1 - r) + r * (1 - r ^ d) := by ring
      _ ≤ (1 - r) + 1 * ((d : ℝ) * (1 - r)) := add_le_add (le_refl _) (mul_le_mul hr1 h (by linarith [hp]) zero_le_one)
      _ = ((d + 1 : ℕ) : ℝ) * (1 - r) := by push_cast; ring
private lemma kko_rot_imul {n : ℕ} (θ : ℝ) {u v : (Fin n → ℝ) → ℝ}
    (hum : Measurable u) (hu2 : Integrable (fun x => u x ^ 2) (stdGaussianPi n))
    (hvm : Measurable v) (hv2 : Integrable (fun x => v x ^ 2) (stdGaussianPi n)) :
    Integrable (fun p => u p.1 * v (rotVec n θ p)) ((stdGaussianPi n).prod (stdGaussianPi n)) :=
  int_mul_sq (hum.comp measurable_fst) (hvm.comp (m_rV n θ))
    (im_eq measurable_fst (Measure.fst_prod (μ := stdGaussianPi n) (ν := stdGaussianPi n)) (hum.pow_const 2) hu2).1
    (im_eq (m_rV n θ) (rotVec_marginal n θ) (hvm.pow_const 2) hv2).1
/-- **KKO '12/'18 Fourier Tail Lower Bound:** `(1 / 16) * Var(f) / k ≤ W^{≥ k}[f]` for `{0, 1}`-valued `f`. -/
theorem kko18_fourier_tail_lower_bound {n k : ℕ} (hk : 1 ≤ k) {f : (Fin n → ℝ) → ℝ} (hm : Measurable f)
    (hf01 : ∀ x, f x = 0 ∨ f x = 1) : (1 / 16 : ℝ) * gaussianVar n f / (k : ℝ) ≤ gaussianFourierTail n k f := by
  let γn := stdGaussianPi n; let ν := γn.prod γn; let θ := (Real.pi / 2) / ((4 * k : ℕ) : ℝ)
  let rv := rotVec n θ; let mH := measurable_hermiteProd n; let iHm := integrable_hermiteProd_mul n
  have hm_pos : (0 : ℝ) < (4 * k : ℕ) := Nat.cast_pos.2 (by omega); have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hmθ : ((4 * k : ℕ) : ℝ) * θ = Real.pi / 2 := (by dsimp [θ]; field_simp [hm_pos.ne'])
  have hf_01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x => (by rcases hf01 x with h | h <;> simp [h])
  have hf1 := iI01 hm hf_01 (μ := γn); have hf2 := int_sq01 hm hf_01 (μ := γn)
  have hsub := kko_rotL1Sens_subadditive n θ (4 * k) hm 1 fun x => abs_le.2 ⟨by linarith [(hf_01 x).1], (hf_01 x).2⟩
  rw [hmθ, rotL1Sens_pi_div_two hm hf01] at hsub; have hs_lb : gaussianVar n f / (2 * (k : ℝ)) ≤ rotL1Sens n θ f := by
    rw [show ((4 * k : ℕ) : ℝ) = 4 * (k : ℝ) by push_cast; ring] at hsub
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  let D := degLtSet n k; let H := hermiteProd n; let c := hermiteCoeff n f; let P := hermiteProjLt n k f
  let R (x : Fin n → ℝ) := f x - P x; have hPm : Measurable P := Finset.measurable_sum _ fun α _ => (mH α).const_mul _
  have hRm : Measurable R := hm.sub hPm
  have hH2 : ∀ α, Integrable (fun x => H α x ^ 2) γn := fun α => (iHm α α).congr (ae_of_all _ fun x => (sq _).symm)
  have hP2 : Integrable (fun x => P x ^ 2) γn := by
    rw [show (fun x => P x ^ 2) = _ from hermiteProjLt_sq_eq n k f]
    exact MeasureTheory.integrable_finsetSum _ fun _ _ => MeasureTheory.integrable_finsetSum _ fun _ _ =>
      (iHm _ _).const_mul _
  have hR2 : Integrable (fun x => R x ^ 2) γn := int_ssq hm hPm hf2 hP2
  have hsens_eq : rotL1Sens n θ f = 2 * gaussianL2Sq n f - 2 * ∫ p, f p.1 * f (rv p) ∂ν := by
    unfold rotL1Sens gaussianL2Sq
    have h1 := im_eq measurable_fst (Measure.fst_prod (μ := γn) (ν := γn)) (hm.pow_const 2) hf2
    have h2 := im_eq (m_rV n θ) (rotVec_marginal n θ) (hm.pow_const 2) hf2
    simp_rw [fun x y => show |f x - f y| = (f x - f y) ^ 2 by
      rcases hf01 x with hx | hx <;> rcases hf01 y with hy | hy <;> simp [hx, hy]]
    rw [int_sq_sub h1.1 h2.1 (kko_rot_imul θ hm hf2 hm hf2), h1.2, h2.2]; ring
  have hPa : ∀ α ∈ D, ∫ x, P x * H α x ∂γn = c α := fun α hα => by
    rw [show (fun x => P x * H α x) = fun x => ∑ β ∈ D, c β * (H β x * H α x) from funext fun x => by
      dsimp [P, hermiteProjLt]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring,
      MeasureTheory.integral_finsetSum _ fun β _ => (iHm β α).const_mul _]
    simp_rw [integral_const_mul, hermiteProd_orthogonal]; simp [hα]
  have hRo : ∀ α ∈ D, ∫ x, R x * H α x ∂γn = 0 := fun α hα => by
    rw [show (fun x => R x * H α x) = fun x => f x * H α x - P x * H α x from
      funext fun x => by dsimp [R]; ring, integral_sub (i_mhP hm hf2 α) (int_mul_sq hPm (mH α) hP2 (hH2 α)),
      hPa α hα]; change c α - c α = 0; ring
  have hP_rot : ∀ u, Measurable u → Integrable (fun x => u x ^ 2) γn →
      ∫ p, u p.1 * P (rv p) ∂ν = ∑ α ∈ D, c α * Real.cos θ ^ multiDeg n α * ∫ x, u x * H α x ∂γn :=
      fun u hum hu2 => by
    have mi := fun α => kko_rot_imul θ hum hu2 (mH α) (hH2 α)
    rw [show (fun p : (Fin n → ℝ) × (Fin n → ℝ) => u p.1 * P (rv p)) = fun p => ∑ α ∈ D, c α * (u p.1 * H α (rv p))
      from funext fun p => by
        dsimp [P, hermiteProjLt]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      MeasureTheory.integral_finsetSum _ fun α _ => (mi α).const_mul _]
    refine Finset.sum_congr rfl fun α _ => ?_
    have ho : ∫ x, ∫ y, u x * H α (rv (x, y)) ∂γn ∂γn = ∫ x, Real.cos θ ^ multiDeg n α * (u x * H α x) ∂γn :=
      integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [integral_const_mul, integral_hermiteProd_rot]; ring)
    rw [integral_const_mul, integral_prod _ (mi α)]
    change _ * ∫ x, ∫ y, u x * H α (rv (x, y)) ∂γn ∂γn = _; rw [ho, integral_const_mul]; ring
  have hRP : ∫ p, R p.1 * P (rv p) ∂ν = 0 := by
    rw [hP_rot R hRm hR2]; exact Finset.sum_eq_zero fun α hα => by rw [hRo α hα, mul_zero]
  have hPR : ∫ p, P p.1 * R (rv p) ∂ν = 0 := by
    have hmp : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) => P q.1 * R q.2) :=
      (hPm.comp measurable_fst).mul (hRm.comp measurable_snd)
    rw [show ∫ p, P p.1 * R (rv p) ∂ν = ∫ q, P q.1 * R q.2 ∂(ν.map (fun p => (p.1, rv p))) from
      (integral_map (μ := ν) (measurable_fst.prodMk (m_rV n θ)).aemeasurable hmp.aestronglyMeasurable).symm,
      ← rotPair_swap_preserves n θ, integral_map (μ := ν) ((m_rV n θ).prodMk measurable_fst).aemeasurable
      hmp.aestronglyMeasurable, show (fun p => P (rv p) * R p.1) = fun p => R p.1 * P (rv p) from
      funext fun p => by ring, hRP]
  have hRR : |∫ p, R p.1 * R (rv p) ∂ν| ≤ gaussianFourierTail n k f := by
    have h1 := im_eq measurable_fst (Measure.fst_prod (μ := γn) (ν := γn)) (hRm.pow_const 2) hR2
    have h2 := im_eq (m_rV n θ) (rotVec_marginal n θ) (hRm.pow_const 2) hR2
    have hcs := prob_cs ν (hRm.comp measurable_fst) (hRm.comp (m_rV n θ)) h1.1 h2.1
    simp only [Function.comp_def] at hcs;
    rwa [h1.2, h2.2, Real.mul_self_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hcs
  have hff : ∫ p, f p.1 * f (rv p) ∂ν = (∑ α ∈ D, Real.cos θ ^ multiDeg n α * c α ^ 2) + ∫ p, R p.1 * R (rv p) ∂ν := by
    have mi : ∀ {a b : (Fin n → ℝ) → ℝ}, Measurable a → Integrable (fun x => a x ^ 2) γn → Measurable b →
      Integrable (fun x => b x ^ 2) γn → Integrable (fun p => a p.1 * b (rv p)) ν :=
        fun hma ha hmb hb => kko_rot_imul θ hma ha hmb hb
    have hPP : ∫ p, P p.1 * P (rv p) ∂ν = ∑ α ∈ D, Real.cos θ ^ multiDeg n α * c α ^ 2 := by
      rw [hP_rot P hPm hP2]; exact Finset.sum_congr rfl fun α hα => by rw [hPa α hα]; ring
    have ha1 := integral_add (mi hPm hP2 hPm hP2) ((mi hPm hP2 hRm hR2).add ((mi hRm hR2 hPm hP2).add (mi hRm hR2 hRm
      hR2)))
    have ha2 := integral_add (mi hPm hP2 hRm hR2) ((mi hRm hR2 hPm hP2).add (mi hRm hR2 hRm hR2))
    have ha3 := integral_add (mi hRm hR2 hPm hP2) (mi hRm hR2 hRm hR2); simp only [Pi.add_apply] at ha1 ha2 ha3
    rw [show (fun p => f p.1 * f (rv p)) = fun p => P p.1 * P (rv p) + (P p.1 * R (rv p) +
      (R p.1 * P (rv p) + R p.1 * R (rv p))) from funext fun p => by dsimp [R]; ring,
      ha1.trans (congrArg _ (ha2.trans (congrArg _ ha3))), hPP, hPR, hRP]; ring
  have hcos_lb : 0 ≤ Real.cos θ ∧ Real.cos θ ≤ 1 := by
    have hθ0 : 0 ≤ θ := (by dsimp [θ]; positivity)
    have h4k : (4 : ℝ) ≤ (4 * k : ℕ) := (by exact_mod_cast (by omega : 4 ≤ 4 * k))
    have hθ1 : θ ≤ 1 := (by dsimp [θ]; rw [div_le_one hm_pos]; linarith [Real.pi_lt_four])
    exact ⟨by nlinarith [Real.one_sub_sq_div_two_le_cos (x := θ)], Real.cos_le_one θ⟩
  have hlow_sum : gaussianL2Sq n f - ∑ α ∈ D, Real.cos θ ^ multiDeg n α * c α ^ 2 ≤
      gaussianFourierTail n k f + (1 / (8 * (k : ℝ))) * gaussianVar n f := by
    have := gaussianFourierTail_eq k hm hf2; have := gaussianVar_eq_sum_pos hk hm hf1 hf2
    have hsum_pos : (∑ α ∈ D, if 0 < multiDeg n α then c α ^ 2 else 0) ≤ gaussianVar n f := by
      linarith [show 0 ≤ gaussianFourierTail n k f from integral_nonneg fun _ => sq_nonneg _]
    have hdiff : (∑ α ∈ D, c α ^ 2) - ∑ α ∈ D, Real.cos θ ^ multiDeg n α * c α ^ 2 ≤
        (1 / (8 * (k : ℝ))) * ∑ α ∈ D, if 0 < multiDeg n α then c α ^ 2 else 0 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun α hα => ?_
      rw [show c α ^ 2 - Real.cos θ ^ multiDeg n α * c α ^ 2 = (1 - Real.cos θ ^ multiDeg n α) * c α ^ 2 by ring]
      by_cases hp : 0 < multiDeg n α
      · simp only [hp, ↓reduceIte]
        have h4 : (k : ℝ) * (θ ^ 2 / 2) ≤ 1 / (8 * (k : ℝ)) := by
          rw [show (k : ℝ) * (θ ^ 2 / 2) = Real.pi ^ 2 / (128 * (k : ℝ)) by
            dsimp [θ]; rw [show ((4 * k : ℕ) : ℝ) = 4 * (k : ℝ) by push_cast; ring]; field_simp [hk_pos.ne']; ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [mul_le_mul_of_nonneg_right (show Real.pi ^ 2 ≤ 16 by nlinarith [Real.pi_pos, Real.pi_lt_four])
            (by positivity : (0 : ℝ) ≤ 8 * k)]
        exact mul_le_mul_of_nonneg_right ((one_sub_pow_le_mul hcos_lb.1 hcos_lb.2 _).trans ((mul_le_mul
          (by exact_mod_cast (mem_degLtSet.1 hα).le) (by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)])
          (by linarith [hcos_lb.2]) (by positivity)).trans h4)) (sq_nonneg _)
      · simp [show multiDeg n α = 0 by omega]
    linarith [mul_le_mul_of_nonneg_left hsum_pos (by positivity : 0 ≤ 1 / (8 * (k : ℝ)))]
  have h14 : (1 / (4 * (k : ℝ))) * gaussianVar n f = 2 * ((1 / (8 * (k : ℝ))) * gaussianVar n f) := by
    field_simp [hk_pos.ne']; ring
  linarith [(abs_le.1 hRR).1, hs_lb, hsens_eq, hff, hlow_sum,
    show gaussianVar n f / (2 * (k : ℝ)) - (1 / (4 * (k : ℝ))) * gaussianVar n f = gaussianVar n f / (4 * (k : ℝ)) by
      field_simp [hk_pos.ne']; ring,
    show (1 / 16 : ℝ) * gaussianVar n f / (k : ℝ) = (gaussianVar n f / (4 * (k : ℝ))) / 4 by
      field_simp [hk_pos.ne']; ring]

end KKO18FourierTails

end PNP.Borell1D
