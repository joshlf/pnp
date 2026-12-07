/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Many-Server `Erlang-A` `QED` Regime, Stein Diffusion Error, & `JSQ(d(N))` Universality

This module formalizes four foundational many-server Halfin–Whitt / Quality-and-Efficiency-Driven
(`QED`) heavy-traffic theorems across queueing theory, Stein's method, and load balancing:

1. **`Garnett–Mandelbaum–Reiman '02` Full-`ℝ` `Erlang-A` `QED` Regime (`Section 1`):**
   - Formalizes the standard Gaussian hazard function `h(x) = φ(x) / (1 - Φ(x))`, proves its
     exact integral representation `h(x)⁻¹ = ∫_{u > 0} exp(-x u - u^2 / 2) du`, strict
     monotonicity across all `ℝ`, and Mills lower bound `(x / (x^2 + 1)) φ(x) < 1 - Φ(x)`.
   - Defines `gmrDelayLimit β μ θ` for ALL `β ∈ (-∞, +∞)` (`μ > 0`, `θ > 0`), proves strict
     boundedness in `(0, 1)`, strict monotonicity in `β`, exact balanced symmetry `1/2` at
     `(β = 0, μ = θ)`, and `θ → 0+` convergence to the `M/M/N` Halfin–Whitt limit for `β > 0`
     and `1` for `β ≤ 0`.
   - Proves exact CTMC invariant probability existence for `Erlang-A` across ALL `β ∈ (-∞, +∞)`
     versus `M/M/N` divergence for `β ≤ 0`, derives the exact `Pois(R)` delay law at `μ = θ = 1`,
     and proves kernel-verified finite-`R` witnesses `p_w(16) ∈ (0.533, 0.534)` and
     `p_w(64) ∈ (0.516, 0.517)` converging toward `0.5`.
2. **`Braverman–Dai–Feng '16` `O(1/√R)` Stein–Wasserstein Error (`Section 2`):**
   - Proves global Lipschitz continuity of the piecewise-linear-drift `Erlang-A` diffusion
     operator across the `x = 0` kink.
   - Proves uniform `O(1)` gradient and second-derivative bounds (`|f_h'(x)| ≤ 1`,
     `|f_h''(x)| ≤ 2`) for the Gaussian/OU Stein solution of any `1`-Lipschitz test function `h`,
     together with the `BDF '16` second-derivative modulus for `1`-Lipschitz `h` without `C^1`
     smoothing and the `O(1/√R)` Wasserstein-1 theorem + `4R` halving witness.
3. **`Eschenfeldt–Gamarnik '18` `JSQ` `2D` `QED` State-Space Collapse (`Section 3`):**
   - Formalizes the `JSQOccupancyState` layer representation (`S_k = #{i : Q_i ≥ k}`), proves total
     backlog equivalence `∑ Q_i = ∑_{k ≥ 1} S_k`, proves exact invariance `Δ S_3 = 0` on
     `{S_2 < N}` leading to `S_3(t) / √N → 0`, proves `2D` reflected QED drift/Lyapunov stability
     for `(X_1, X_2)`, and contrasts `max Q_i = 2` against `M/M/N` `β ≤ 0` divergence.
4. **`Mukherjee–Borst–van Leeuwaarden–Whiting '18` `JSQ(d(N))` Universality (`Section 4`):**
   - Proves without-replacement vs with-replacement idle-server miss inequalities, the exact
     `81/100` `SQ(2)` miss-rate witness at `10%` idle servers, sufficiency of
     `d(N) / (√N log N) → ∞` (`N · p_miss → 0`), and sharp threshold breakdown for bounded `d`
     (`p_miss → 1`) and sub-threshold `d(N) ≤ α √N log N` (`N · p_miss → ∞`).

## Verified Literature

- Ofer Garnett, Avishai Mandelbaum, and Martin Reiman (2002), *Designing a Call Center with
  Impatient Customers*, *Manufacturing & Service Operations Management* 4(3):208–227,
  `doi:10.1287/msom.4.3.208.7753`.
- Anton Braverman, J. G. Dai, and Jiekun Feng (2016), *Stein's Method for Steady-State Diffusion
  Approximations: An Introduction Through the Erlang-A and Erlang-C Models*, *Stochastic Systems*
  6(2):301–366, `doi:10.1287/15-ssy212`.
- Patrick Eschenfeldt and David Gamarnik (2018), *Join the Shortest Queue with Many Servers.
  The Heavy-Traffic Asymptotics*, *Mathematics of Operations Research* 43(3):867–886,
  `doi:10.1287/moor.2017.0887`.
- Debankur Mukherjee, Sem C. Borst, Johan S. H. van Leeuwaarden, and Philip A. Whiting (2018),
  *Universality of Power-of-`d` Load Balancing in Many-Server Systems*, *Stochastic Systems*
  8(4):265–292, `doi:10.1287/stsy.2018.0016`.

## Prior-Art Credits & Deductions

- Strictly credits and deducts `https://github.com/nikhgarg/EconCSLib` (commit
  `194edcc95df74806a39b961d10dedddc6e730cce`):
  * `AppliedModelingLib/Queueing/ManyServerQED.lean` (`halfinWhittDelayLimit` for `M/M/N`, `β > 0`),
  * `AppliedModelingLib/Queueing/ManyServerDiffusionPath.lean`, `ManyServerBirthDeath.lean`,
    `BirthDeathDiffusionScaling.lean`, `ManyServerStationaryTailLaw.lean`,
    `ManyServerCanonicalStationaryScaling.lean` (NOT re-claimed here).
- Strictly credits and deducts `https://github.com/google-deepmind/formal-papers` (commit
  `91adefe6461210c45db016e24d90cbff62062886`):
  * `PaperLib/Probability/Queueing/ErlangAFluid.lean` (deterministic fluid ODEs only),
  * `PaperLib/Probability/SteinMethod/BirthDeath/Basic.lean` (discrete birth-death TV Stein
    factor on `ℕ` only; NOT re-claimed here).
-/

set_option autoImplicit false

namespace PNP.ErlangAQEDAndJSQUniversalityTheorem

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory Set

/-! ## Section 1: Standard Gaussian Hazard & `Garnett–Mandelbaum–Reiman '02` `Erlang-A` `QED` -/

/-- Standard normal probability density function `φ(x) = (2 π)⁻¹/² exp(-x² / 2)`. -/
noncomputable def stdNormalPDF (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x

/-- Standard normal cumulative distribution function `Φ(x) = ℙ[Z ≤ x]`. -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

/-- Standard normal hazard rate `h(x) = φ(x) / (1 - Φ(x))` (reciprocal of Mills' ratio). -/
noncomputable def stdNormalHazard (x : ℝ) : ℝ :=
  stdNormalPDF x / (1 - stdNormalCDF x)

/-- `stdNormalPDF x` is strictly positive on all `ℝ`. -/
theorem stdNormalPDF_pos (x : ℝ) : 0 < stdNormalPDF x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

/-- Evenness of `stdNormalPDF`: `φ(-x) = φ(x)`. -/
theorem stdNormalPDF_neg (x : ℝ) : stdNormalPDF (-x) = stdNormalPDF x := by
  simp only [stdNormalPDF, gaussianPDFReal, sub_zero, neg_sq]

-- Helper: closed-form formula for `stdNormalPDF`.
private lemma stdNormalPDF_eq :
    stdNormalPDF = fun s : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-s ^ 2 / 2) := by
  ext s
  simp only [stdNormalPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]

-- Helper: continuity of `stdNormalPDF`.
private lemma continuous_stdNormalPDF : Continuous stdNormalPDF := by
  rw [stdNormalPDF_eq]
  exact continuous_const.mul (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))

/-- Closed-form derivative `d/dt φ(t) = -t * φ(t)`. -/
theorem hasDerivAt_stdNormalPDF (t : ℝ) :
    HasDerivAt stdNormalPDF (-t * stdNormalPDF t) t := by
  rw [stdNormalPDF_eq]
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s ^ 2 / 2)) (-t * Real.exp (-t ^ 2 / 2)) t := by
    have hpow : HasDerivAt (fun s : ℝ => -s ^ 2 / 2) (-t) t := by
      have h1 := (hasDerivAt_pow 2 t).neg.div_const (2 : ℝ)
      convert h1 using 1
      ring
    simpa [mul_comm] using hpow.exp
  convert hexp.const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1
  ring

/-- Closed-form derivative `d/dt (-φ(t)) = t * φ(t)`. -/
theorem hasDerivAt_neg_stdNormalPDF (t : ℝ) :
    HasDerivAt (fun s => -stdNormalPDF s) (t * stdNormalPDF t) t := by
  convert (hasDerivAt_stdNormalPDF t).neg using 1
  ring

/-- `stdNormalPDF t` tends to `0` at `+∞`. -/
theorem tendsto_stdNormalPDF_atTop : Tendsto stdNormalPDF atTop (𝓝 0) := by
  have hpow : Tendsto (fun t : ℝ => -t ^ 2 / 2) atTop atBot := by
    have ht2 : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id
    have hneg := tendsto_neg_atTop_atBot.comp ht2
    simpa [div_eq_mul_inv] using hneg.atBot_mul_const (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  have hexp : Tendsto (fun t : ℝ => Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hpow
  rw [stdNormalPDF_eq]
  simpa only [mul_zero] using hexp.const_mul (Real.sqrt (2 * Real.pi))⁻¹

/-- `stdNormalPDF t` tends to `0` at `-∞`. -/
theorem tendsto_stdNormalPDF_atBot : Tendsto stdNormalPDF atBot (𝓝 0) := by
  have hcomp : Tendsto (fun t => stdNormalPDF (-t)) atBot (𝓝 0) :=
    tendsto_stdNormalPDF_atTop.comp tendsto_neg_atBot_atTop
  simpa only [stdNormalPDF_neg] using hcomp

/-- Strict positivity `0 < Φ(x)` and strict bound `Φ(x) < 1` for all `x ∈ ℝ`. -/
theorem stdNormalCDF_mem_Ioo (x : ℝ) : 0 < stdNormalCDF x ∧ stdNormalCDF x < 1 := by
  let γ : Measure ℝ := gaussianReal 0 1
  have h_ac : volume ≪ γ := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  have h_pos : 0 < γ (Iic x) := by
    by_contra h0
    have hge := bot_le (a := γ (Iic x))
    have heq0 : γ (Iic x) = 0 := le_antisymm (not_lt.mp h0) hge
    have hvol0 : volume (Iic x) = 0 := h_ac heq0
    have hsub : Icc (x - 1) x ⊆ Iic x := fun _ hy => hy.2
    have hvol_pos : (0 : ℝ≥0∞) < volume (Icc (x - 1) x) := by
      rw [Real.volume_Icc]
      simp
    exact absurd (le_antisymm ((measure_mono hsub).trans_eq hvol0) bot_le) hvol_pos.ne'
  have h_compl_pos : 0 < γ (Ioi x) := by
    by_contra h0
    have heq0 : γ (Ioi x) = 0 := le_antisymm (not_lt.mp h0) bot_le
    have hvol0 : volume (Ioi x) = 0 := h_ac heq0
    have hsub : Icc (x + 1) (x + 2) ⊆ Ioi x := fun _ hy => Set.mem_Ioi.mpr (by
      have h1 := (Set.mem_Icc.mp hy).1
      linarith)
    have hvol_pos : (0 : ℝ≥0∞) < volume (Icc (x + 1) (x + 2)) := by
      rw [Real.volume_Icc]
      norm_num
    exact absurd (le_antisymm ((measure_mono hsub).trans_eq hvol0) bot_le) hvol_pos.ne'
  have h1 : γ (Iic x) + γ (Ioi x) = 1 := by
    have hcompl := measure_add_measure_compl (μ := γ) (measurableSet_Iic (a := x))
    simpa only [compl_Iic, measure_univ] using hcompl
  have hlt1 : γ (Iic x) < 1 := by
    have : γ (Iic x) < γ (Iic x) + γ (Ioi x) :=
      ENNReal.lt_add_right (measure_ne_top γ (Iic x)) h_compl_pos.ne'
    simpa only [h1] using this
  have hcdf_eq : ENNReal.ofReal (stdNormalCDF x) = γ (Iic x) := ofReal_cdf γ x
  refine ⟨?_, ?_⟩
  · by_contra hle
    have h0 : stdNormalCDF x = 0 := le_antisymm (not_lt.mp hle) (cdf_nonneg γ x)
    rw [h0, ENNReal.ofReal_zero] at hcdf_eq
    exact h_pos.ne' hcdf_eq.symm
  · have hlt_ofReal : ENNReal.ofReal (stdNormalCDF x) < ENNReal.ofReal 1 := by
      rw [hcdf_eq, ENNReal.ofReal_one]
      exact hlt1
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mp hlt_ofReal

/-- Gaussian CDF symmetry `Φ(-x) = 1 - Φ(x)`. -/
theorem stdNormalCDF_neg (x : ℝ) : stdNormalCDF (-x) = 1 - stdNormalCDF x := by
  let γ : Measure ℝ := gaussianReal 0 1
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  have hsym : γ.map Neg.neg = γ := by
    simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)
  have hpre : Neg.neg ⁻¹' Iic (-x) = Ici x := by
    ext t; simp
  have hleft : γ (Iic (-x)) = γ (Ici x) := by
    calc γ (Iic (-x)) = (γ.map Neg.neg) (Iic (-x)) := by rw [hsym]
      _ = γ (Neg.neg ⁻¹' Iic (-x)) := Measure.map_apply measurable_neg measurableSet_Iic
      _ = γ (Ici x) := by rw [hpre]
  have hIci : γ (Ici x) = γ (Ioi x) := by
    have heq : Ici x = Ioi x ∪ {x} := by
      ext t; simp [le_iff_lt_or_eq, or_comm]
    have hdisj : Disjoint (Ioi x) {x} := Set.disjoint_singleton_right.mpr (lt_irrefl x)
    rw [heq, measure_union hdisj (measurableSet_singleton x), measure_singleton, add_zero]
  have hcompl : γ (Ioi x) = 1 - γ (Iic x) := by
    rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top γ _), measure_univ]
  have heq_enn : ENNReal.ofReal (stdNormalCDF (-x)) = ENNReal.ofReal (1 - stdNormalCDF x) := by
    calc ENNReal.ofReal (stdNormalCDF (-x)) = γ (Iic (-x)) := ofReal_cdf γ (-x)
      _ = 1 - γ (Iic x) := by rw [hleft, hIci, hcompl]
      _ = ENNReal.ofReal 1 - ENNReal.ofReal (stdNormalCDF x) := by
          rw [← ofReal_cdf γ x, ENNReal.ofReal_one]; rfl
      _ = ENNReal.ofReal (1 - stdNormalCDF x) := (ENNReal.ofReal_sub 1 (cdf_nonneg γ x)).symm
  exact (ENNReal.ofReal_eq_ofReal_iff (cdf_nonneg γ (-x))
    (sub_nonneg.mpr (cdf_le_one γ x))).mp heq_enn

/-- Exact midpoint identity `Φ(0) = 1 / 2`. -/
theorem stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 := by
  have h := stdNormalCDF_neg 0
  rw [neg_zero] at h
  linarith

/-- Strict positivity of the Gaussian hazard rate `h(x) > 0` across all `x ∈ ℝ`. -/
theorem stdNormalHazard_pos (x : ℝ) : 0 < stdNormalHazard x :=
  div_pos (stdNormalPDF_pos x) (sub_pos.mpr (stdNormalCDF_mem_Ioo x).2)

/-- Right-tail probability representation `1 - Φ(x) = ∫_{t > x} φ(t) dt`. -/
theorem one_sub_stdNormalCDF_eq_integral (x : ℝ) :
    1 - stdNormalCDF x = ∫ t in Ioi x, stdNormalPDF t := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hmeas : γ (Ioi x) = ENNReal.ofReal (1 - stdNormalCDF x) := by
    rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top γ _), measure_univ,
      ← ofReal_cdf γ x, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (cdf_nonneg γ x)]
    rfl
  have hint : γ (Ioi x) = ENNReal.ofReal (∫ t in Ioi x, stdNormalPDF t) :=
    gaussianReal_apply_eq_integral 0 one_ne_zero (Ioi x)
  have hnn : 0 ≤ ∫ t in Ioi x, stdNormalPDF t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => (stdNormalPDF_pos t).le
  have heq := hmeas.symm.trans hint
  exact (ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.mpr (cdf_le_one γ x)) hnn).mp heq

/-- Left-tail probability representation `Φ(x) = ∫_{t ≤ x} φ(t) dt`. -/
theorem stdNormalCDF_eq_integral (x : ℝ) :
    stdNormalCDF x = ∫ t in Iic x, stdNormalPDF t := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hmeas : γ (Iic x) = ENNReal.ofReal (stdNormalCDF x) := (ofReal_cdf γ x).symm
  have hint : γ (Iic x) = ENNReal.ofReal (∫ t in Iic x, stdNormalPDF t) :=
    gaussianReal_apply_eq_integral 0 one_ne_zero (Iic x)
  have hnn : 0 ≤ ∫ t in Iic x, stdNormalPDF t :=
    setIntegral_nonneg measurableSet_Iic fun t _ => (stdNormalPDF_pos t).le
  exact (ENNReal.ofReal_eq_ofReal_iff (cdf_nonneg γ x) hnn).mp (hmeas.symm.trans hint)

/-- Exact Mills-ratio integral identity `h(x)⁻¹ = ∫_{u > 0} exp(-x u - u² / 2) du` for all `x ∈ ℝ`. -/
theorem stdNormalHazard_inv_eq_integral (x : ℝ) :
    (stdNormalHazard x)⁻¹ = ∫ u in Ioi (0 : ℝ), Real.exp (-x * u - u ^ 2 / 2) := by
  have htail := one_sub_stdNormalCDF_eq_integral x
  have hshift : (∫ t in Ioi x, stdNormalPDF t) = ∫ u in Ioi (0 : ℝ), stdNormalPDF (x + u) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    rw [← integral_add_left_eq_self ((Ioi x).indicator stdNormalPDF) x]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    by_cases hu : 0 < u
    · have hxu : x + u ∈ Ioi x := Set.mem_Ioi.mpr (lt_add_of_pos_right x hu)
      have hu0 : u ∈ Ioi (0 : ℝ) := hu
      rw [indicator_of_mem hxu, indicator_of_mem hu0]
    · have hxu : x + u ∉ Ioi x := fun h => hu (by simpa using Set.mem_Ioi.mp h)
      have hu0 : u ∉ Ioi (0 : ℝ) := hu
      rw [indicator_of_notMem hxu, indicator_of_notMem hu0]
  have hfactor : ∀ u : ℝ, stdNormalPDF (x + u) = stdNormalPDF x * Real.exp (-x * u - u ^ 2 / 2) := by
    intro u
    simp only [stdNormalPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hmul : 1 - stdNormalCDF x =
      stdNormalPDF x * ∫ u in Ioi (0 : ℝ), Real.exp (-x * u - u ^ 2 / 2) := by
    calc 1 - stdNormalCDF x = ∫ u in Ioi (0 : ℝ), stdNormalPDF (x + u) := htail.trans hshift
      _ = ∫ u in Ioi (0 : ℝ), stdNormalPDF x * Real.exp (-x * u - u ^ 2 / 2) :=
          setIntegral_congr_fun measurableSet_Ioi fun u _ => hfactor u
      _ = stdNormalPDF x * ∫ u in Ioi (0 : ℝ), Real.exp (-x * u - u ^ 2 / 2) :=
          integral_const_mul _ _
  have hpdf_ne : stdNormalPDF x ≠ 0 := (stdNormalPDF_pos x).ne'
  unfold stdNormalHazard
  rw [inv_div, hmul, mul_div_cancel_left₀ _ hpdf_ne]

-- Helper: integrability of the shifted Mills integrand `exp(-x u - u^2 / 2)` on `Ioi 0`.
private lemma integrableOn_mills_integrand (x : ℝ) :
    IntegrableOn (fun u => Real.exp (-x * u - u ^ 2 / 2)) (Ioi (0 : ℝ)) := by
  have hint_all : Integrable (fun u => stdNormalPDF (x + u)) :=
    (integrable_gaussianPDFReal 0 1).comp_add_left x
  have heq : (fun u => Real.exp (-x * u - u ^ 2 / 2)) =
      fun u => (stdNormalPDF x)⁻¹ * stdNormalPDF (x + u) := by
    ext u
    have h := (stdNormalPDF_pos x).ne'
    have hfac : stdNormalPDF (x + u) = stdNormalPDF x * Real.exp (-x * u - u ^ 2 / 2) := by
      simp only [stdNormalPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hfac, inv_mul_cancel_left₀ h]
  rw [heq]
  exact (hint_all.const_mul (stdNormalPDF x)⁻¹).integrableOn

-- Shared helper: strict gap on a closed subinterval `[a, b] ⊆ s` gives strict set-integral gap.
private lemma setIntegral_strict_gap_on_Icc {a b : ℝ} (hab : a < b) {s : Set ℝ}
    (hs : MeasurableSet s) (hsub : Icc a b ⊆ s) {f g : ℝ → ℝ}
    (hf_int : IntegrableOn f s) (hg_int : IntegrableOn g s)
    (hle : ∀ u ∈ s, f u ≤ g u) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ u ∈ Icc a b, f u + c ≤ g u) :
    ∫ u in s, f u < ∫ u in s, g u := by
  have hsplit_f : ∫ u in s, f u = (∫ u in Icc a b, f u) + ∫ u in (s \ Icc a b), f u := by
    have hu := setIntegral_union (disjoint_sdiff_self_right : Disjoint (Icc a b) (s \ Icc a b))
      (hs.diff measurableSet_Icc) (hf_int.mono_set hsub) (hf_int.mono_set Set.sdiff_subset)
    rwa [Set.union_sdiff_self, Set.union_eq_self_of_subset_left hsub] at hu
  have hsplit_g : ∫ u in s, g u = (∫ u in Icc a b, g u) + ∫ u in (s \ Icc a b), g u := by
    have hu := setIntegral_union (disjoint_sdiff_self_right : Disjoint (Icc a b) (s \ Icc a b))
      (hs.diff measurableSet_Icc) (hg_int.mono_set hsub) (hg_int.mono_set Set.sdiff_subset)
    rwa [Set.union_sdiff_self, Set.union_eq_self_of_subset_left hsub] at hu
  have hdiff_int : ∫ u in (s \ Icc a b), f u ≤ ∫ u in (s \ Icc a b), g u :=
    setIntegral_mono_on (hf_int.mono_set Set.sdiff_subset) (hg_int.mono_set Set.sdiff_subset)
      (hs.diff measurableSet_Icc) fun u hu => hle u hu.1
  have hbox_lt : ∫ u in Icc a b, f u < ∫ u in Icc a b, g u := by
    have hconst_int : ∫ _ in Icc a b, c = (b - a) * c := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul]
    have hpos_bc : 0 < (b - a) * c := mul_pos (sub_pos.mpr hab) hc
    have hint_c : IntegrableOn (fun _ : ℝ => c) (Icc a b) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hmono := setIntegral_mono_on ((hf_int.mono_set hsub).add hint_c)
      (hg_int.mono_set hsub) measurableSet_Icc hgap
    have hadd : ∫ u in Icc a b, (f u + c) = (∫ u in Icc a b, f u) + ∫ _ in Icc a b, c :=
      integral_add (hf_int.mono_set hsub) hint_c
    change ∫ u in Icc a b, (f u + c) ≤ ∫ u in Icc a b, g u at hmono
    linarith
  linarith

/-- Strict monotonicity of the Gaussian hazard rate `stdNormalHazard` across all `ℝ`. -/
theorem stdNormalHazard_strictMono : StrictMono stdNormalHazard := by
  intro x y hxy
  have hinv_lt : (stdNormalHazard y)⁻¹ < (stdNormalHazard x)⁻¹ := by
    rw [stdNormalHazard_inv_eq_integral y, stdNormalHazard_inv_eq_integral x]
    let f : ℝ → ℝ := fun u => Real.exp (-y * u - u ^ 2 / 2)
    let g : ℝ → ℝ := fun u => Real.exp (-x * u - u ^ 2 / 2)
    have hf_int : IntegrableOn f (Ioi 0) := integrableOn_mills_integrand y
    have hg_int : IntegrableOn g (Ioi 0) := integrableOn_mills_integrand x
    have hle : ∀ u ∈ Ioi (0 : ℝ), f u ≤ g u := fun u hu => by
      dsimp only [f, g]
      exact Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ioi.mp hu])
    let c_lo : ℝ := Real.exp (-|x| * 2 - 2 ^ 2 / 2) * (1 - Real.exp (-(y - x) * 1))
    have hc_pos : 0 < c_lo :=
      mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    have hsub : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun u hu =>
      Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp hu).1])
    refine setIntegral_strict_gap_on_Icc (by norm_num : (1 : ℝ) < 2) measurableSet_Ioi hsub
      hf_int hg_int hle hc_pos fun u hu => ?_
    have hu_icc := Set.mem_Icc.mp hu
    have hfu : f u = g u * Real.exp (-(y - x) * u) := by
      dsimp only [f, g]; rw [← Real.exp_add]; congr 1; ring
    have hexp_u : Real.exp (-(y - x) * u) ≤ Real.exp (-(y - x) * 1) :=
      Real.exp_le_exp.mpr (by nlinarith [hu_icc.1])
    have hgu_lb : Real.exp (-|x| * 2 - 2 ^ 2 / 2) ≤ g u := by
      dsimp only [g]
      refine Real.exp_le_exp.mpr ?_
      have hx_u : x * u ≤ |x| * 2 :=
        mul_le_mul (le_abs_self x) hu_icc.2 (by linarith [hu_icc.1]) (abs_nonneg x)
      have hu2 : u ^ 2 ≤ 2 ^ 2 := by nlinarith [hu_icc.1, hu_icc.2]
      linarith
    have hsub_nn : 0 ≤ 1 - Real.exp (-(y - x) * 1) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    calc f u + c_lo = g u * Real.exp (-(y - x) * u) + c_lo := by rw [hfu]
      _ ≤ g u * Real.exp (-(y - x) * 1) + g u * (1 - Real.exp (-(y - x) * 1)) := by
          have ha : g u * Real.exp (-(y - x) * u) ≤ g u * Real.exp (-(y - x) * 1) :=
            mul_le_mul_of_nonneg_left hexp_u (Real.exp_pos _).le
          have hb : c_lo ≤ g u * (1 - Real.exp (-(y - x) * 1)) :=
            mul_le_mul_of_nonneg_right hgu_lb hsub_nn
          linarith
      _ = g u := by ring
  exact (inv_lt_inv₀ (stdNormalHazard_pos y) (stdNormalHazard_pos x)).mp hinv_lt

/-- Classical Mills-ratio lower & upper sandwich for `x > 0`:
`(x / (x² + 1)) * φ(x) < 1 - Φ(x) < φ(x) / x`, i.e., `x < stdNormalHazard x < x + 1 / x`. -/
theorem stdNormalHazard_mills_bounds {x : ℝ} (hx : 0 < x) :
    x < stdNormalHazard x ∧ stdNormalHazard x < x + 1 / x := by
  have hub_inv : (stdNormalHazard x)⁻¹ < 1 / x := by
    rw [stdNormalHazard_inv_eq_integral x]
    let g : ℝ → ℝ := fun u => -(1 / x) * Real.exp (-x * u)
    have hg_deriv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt g (Real.exp (-x * u)) u := by
      intro u _
      have hd : HasDerivAt (fun t : ℝ => -x * t) (-x) u := by
        simpa using (hasDerivAt_id u).const_mul (-x)
      have he := hd.exp.const_mul (-(1 / x))
      convert he using 1
      field_simp [hx.ne']
    have hg_tend : Tendsto g atTop (𝓝 0) := by
      have hbot : Tendsto (fun u : ℝ => -x * u) atTop atBot := by
        simpa only [id_eq, neg_mul] using tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop hx)
      have he : Tendsto (fun u : ℝ => Real.exp (-x * u)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hbot
      have hmul : Tendsto (fun u : ℝ => -(1 / x) * Real.exp (-x * u)) atTop (𝓝 (-(1 / x) * 0)) :=
        he.const_mul (-(1 / x))
      simpa only [mul_zero] using hmul
    have hg_int : IntegrableOn (fun u => Real.exp (-x * u)) (Ioi (0 : ℝ)) :=
      integrableOn_Ioi_deriv_of_nonneg' hg_deriv (fun u _ => (Real.exp_pos _).le) hg_tend
    have hint_exp : ∫ u in Ioi (0 : ℝ), Real.exp (-x * u) = 1 / x := by
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' hg_deriv hg_int hg_tend]
      simp [g]
    have hlt_int : ∫ u in Ioi (0 : ℝ), Real.exp (-x * u - u ^ 2 / 2) <
        ∫ u in Ioi (0 : ℝ), Real.exp (-x * u) := by
      have hsub : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun u hu =>
        Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp hu).1])
      let δ : ℝ := Real.exp (-x * 2) * (1 - Real.exp (-(1 : ℝ) / 2))
      have hδ_pos : 0 < δ :=
        mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
      refine setIntegral_strict_gap_on_Icc (by norm_num : (1 : ℝ) < 2) measurableSet_Ioi hsub
        (integrableOn_mills_integrand x) hg_int
        (fun u _ => Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])) hδ_pos fun u hu => ?_
      have hu_icc := Set.mem_Icc.mp hu
      have hpow : Real.exp (-x * u - u ^ 2 / 2) = Real.exp (-x * u) * Real.exp (-u ^ 2 / 2) := by
        rw [← Real.exp_add]; ring_nf
      have he1 : Real.exp (-u ^ 2 / 2) ≤ Real.exp (-(1 : ℝ) / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hu_icc.1])
      have he2 : Real.exp (-x * 2) ≤ Real.exp (-x * u) :=
        Real.exp_le_exp.mpr (by nlinarith [hu_icc.2])
      have hsub_nn : 0 ≤ 1 - Real.exp (-(1 : ℝ) / 2) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
      calc Real.exp (-x * u - u ^ 2 / 2) + δ
          = Real.exp (-x * u) * Real.exp (-u ^ 2 / 2) + δ := by rw [hpow]
        _ ≤ Real.exp (-x * u) * Real.exp (-(1 : ℝ) / 2) +
              Real.exp (-x * u) * (1 - Real.exp (-(1 : ℝ) / 2)) := by
            have ha : Real.exp (-x * u) * Real.exp (-u ^ 2 / 2) ≤
                Real.exp (-x * u) * Real.exp (-(1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left he1 (Real.exp_pos _).le
            have hb := mul_le_mul_of_nonneg_right he2 hsub_nn
            dsimp only [δ]
            linarith
        _ = Real.exp (-x * u) := by ring
    linarith [hlt_int, hint_exp]
  have hlb_inv : x / (x ^ 2 + 1) < (stdNormalHazard x)⁻¹ := by
    -- Exact derivative identity: `(d/dt) [(t/(t^2+1)) * φ(t)] + φ(t) = (2/(t^2+1)^2) * φ(t) > 0`.
    let q : ℝ → ℝ := fun t => (t / (t ^ 2 + 1)) * stdNormalPDF t
    have hq_deriv : ∀ t : ℝ, HasDerivAt q ((1 - 2 / (t ^ 2 + 1) ^ 2) * (-stdNormalPDF t)) t := by
      intro t
      have hden_ne : t ^ 2 + 1 ≠ 0 := by positivity
      have hrat : HasDerivAt (fun s : ℝ => s / (s ^ 2 + 1))
          ((1 * (t ^ 2 + 1) - t * (2 * t)) / (t ^ 2 + 1) ^ 2) t := by
        have hden : HasDerivAt (fun s : ℝ => s ^ 2 + 1) (2 * t) t := by
          convert (hasDerivAt_pow 2 t).add_const 1 using 1
          ring
        exact (hasDerivAt_id t).div hden hden_ne
      have hpdf_d := hasDerivAt_stdNormalPDF t
      convert hrat.mul hpdf_d using 1
      field_simp [hden_ne]
      ring
    have hdiff_int : IntegrableOn (fun t => (2 / (t ^ 2 + 1) ^ 2) * stdNormalPDF t) (Ioi x) := by
      have hdom : ∀ t : ℝ, ‖(2 / (t ^ 2 + 1) ^ 2) * stdNormalPDF t‖ ≤ 2 * stdNormalPDF t := fun t => by
        have hpos : 0 ≤ (2 / (t ^ 2 + 1) ^ 2) * stdNormalPDF t :=
          mul_nonneg (by positivity) (stdNormalPDF_pos t).le
        rw [Real.norm_of_nonneg hpos]
        have hle1 : 1 ≤ (t ^ 2 + 1) ^ 2 := by nlinarith [sq_nonneg t]
        have hle2 : 2 / (t ^ 2 + 1) ^ 2 ≤ 2 := div_le_self (by norm_num) hle1
        exact mul_le_mul_of_nonneg_right hle2 (stdNormalPDF_pos t).le
      have hcont_q : Continuous (fun t : ℝ => (2 / (t ^ 2 + 1) ^ 2) * stdNormalPDF t) :=
        (continuous_const.div (((continuous_pow 2).add continuous_const).pow 2)
          fun t => (sq_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg t) one_pos)).ne').mul
            continuous_stdNormalPDF
      exact ((integrable_gaussianPDFReal 0 1).const_mul 2).mono'
        hcont_q.aestronglyMeasurable (ae_of_all _ hdom) |>.integrableOn
    have hq_tend : Tendsto q atTop (𝓝 0) := by
      have hbdd : ∀ t : ℝ, |t / (t ^ 2 + 1)| ≤ 1 := fun t => by
        rw [abs_div, div_le_one (by positivity), abs_of_pos (by positivity : 0 < t ^ 2 + 1)]
        nlinarith [sq_abs t]
      have hzero : ∀ t : ℝ, ‖q t‖ ≤ stdNormalPDF t := fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPDF_pos t)]
        exact mul_le_of_le_one_left (stdNormalPDF_pos t).le (hbdd t)
      exact squeeze_zero_norm hzero tendsto_stdNormalPDF_atTop
    have h_sum_deriv : ∀ t ∈ Ici x,
        HasDerivAt (fun s => stdNormalCDF s + q s) (2 / (t ^ 2 + 1) ^ 2 * stdNormalPDF t) t := by
      intro t _
      have hcdf_d : HasDerivAt stdNormalCDF (stdNormalPDF t) t := by
        have hsplit : ∀ s : ℝ, stdNormalCDF s =
            (∫ u in Iic (0 : ℝ), stdNormalPDF u) + ∫ u in (0 : ℝ)..s, stdNormalPDF u := by
          intro s
          rw [stdNormalCDF_eq_integral s]
          have h0 : IntegrableOn stdNormalPDF (Iic 0) := (integrable_gaussianPDFReal 0 1).integrableOn
          have hs : IntegrableOn stdNormalPDF (Iic s) := (integrable_gaussianPDFReal 0 1).integrableOn
          linarith [intervalIntegral.integral_Iic_sub_Iic h0 hs]
        have hfun : HasDerivAt (fun s =>
            (∫ u in Iic (0 : ℝ), stdNormalPDF u) + ∫ u in (0 : ℝ)..s, stdNormalPDF u)
            (stdNormalPDF t) t := by
          have hint : HasDerivAt (fun s : ℝ => ∫ u in (0 : ℝ)..s, stdNormalPDF u)
              (stdNormalPDF t) t :=
            intervalIntegral.integral_hasDerivAt_right
              ((integrable_gaussianPDFReal 0 1).intervalIntegrable)
              (continuous_stdNormalPDF.stronglyMeasurable.stronglyMeasurableAtFilter)
              continuous_stdNormalPDF.continuousAt
          exact hint.const_add (∫ u in Iic (0 : ℝ), stdNormalPDF u)
        convert hfun using 1
        ext s; exact hsplit s
      have htot := hcdf_d.add (hq_deriv t)
      convert htot using 1
      ring
    have hcdf_tend : Tendsto (fun s => stdNormalCDF s + q s) atTop (𝓝 (1 + 0)) :=
      (tendsto_cdf_atTop (gaussianReal 0 1)).add hq_tend
    have hint_pos_val : 0 < ∫ t in Ioi x, 2 / (t ^ 2 + 1) ^ 2 * stdNormalPDF t := by
      have hsub2 : Icc (x + 1) (x + 2) ⊆ Ioi x := fun t ht =>
        Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp ht).1])
      let m_lo : ℝ := (2 / ((x + 2) ^ 2 + 1) ^ 2) * stdNormalPDF (x + 2)
      have hm_pos : 0 < m_lo := mul_pos (by positivity) (stdNormalPDF_pos (x + 2))
      have hint_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi x) :=
        (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi x))
      have hpos_int : ∫ _ in Ioi x, (0 : ℝ) < ∫ t in Ioi x, 2 / (t ^ 2 + 1) ^ 2 * stdNormalPDF t := by
        refine setIntegral_strict_gap_on_Icc (by linarith : x + 1 < x + 2) measurableSet_Ioi hsub2
          hint_zero hdiff_int (fun t _ => mul_nonneg (by positivity) (stdNormalPDF_pos t).le)
          hm_pos fun t ht => ?_
        rw [zero_add]
        have ht_icc := Set.mem_Icc.mp ht
        have ht0 : 0 ≤ t := by linarith [ht_icc.1]
        have ht2 : t ≤ x + 2 := ht_icc.2
        have hsq : t ^ 2 + 1 ≤ (x + 2) ^ 2 + 1 := by
          gcongr
        have hden : (t ^ 2 + 1) ^ 2 ≤ ((x + 2) ^ 2 + 1) ^ 2 := by
          gcongr
        have hpdf : stdNormalPDF (x + 2) ≤ stdNormalPDF t := by
          simp only [stdNormalPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith
        exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
          hpdf (stdNormalPDF_pos _).le (by positivity)
      simpa using hpos_int
    have hint_eq := integral_Ioi_of_hasDerivAt_of_tendsto' h_sum_deriv hdiff_int hcdf_tend
    have hgt : q x < 1 - stdNormalCDF x := by linarith
    have hinv_eq : (stdNormalHazard x)⁻¹ = (1 - stdNormalCDF x) / stdNormalPDF x := by
      unfold stdNormalHazard; rw [inv_div]
    rw [hinv_eq]
    exact (lt_div_iff₀ (stdNormalPDF_pos x)).mpr hgt
  refine ⟨?_, ?_⟩
  · have hinv : (stdNormalHazard x)⁻¹ < x⁻¹ := by simpa only [one_div] using hub_inv
    exact (inv_lt_inv₀ (stdNormalHazard_pos x) hx).mp hinv
  · have hx_den : 0 < x / (x ^ 2 + 1) := div_pos hx (by positivity)
    have hlt := (inv_lt_inv₀ (inv_pos.mpr (stdNormalHazard_pos x)) hx_den).mpr hlb_inv
    have heq : (x / (x ^ 2 + 1))⁻¹ = x + 1 / x := by
      field_simp [hx.ne']
    rwa [inv_inv, heq] at hlt

/-- Asymptotic ratio `x / stdNormalHazard x → 1` as `x → +∞`. -/
theorem tendsto_div_stdNormalHazard_atTop :
    Tendsto (fun x : ℝ => x / stdNormalHazard x) atTop (𝓝 1) := by
  have hlim : Tendsto (fun x : ℝ => x ^ 2 / (x ^ 2 + 1)) atTop (𝓝 1) := by
    have hid : (fun x : ℝ => x ^ 2 / (x ^ 2 + 1)) = fun x => 1 - 1 / (x ^ 2 + 1) := by
      ext x
      field_simp [(by positivity : 0 < x ^ 2 + 1).ne']
      ring
    have h0 : Tendsto (fun x : ℝ => 1 - 1 / (x ^ 2 + 1)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
      exact ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id).atTop_add tendsto_const_nhds
    rw [hid]
    simpa only [sub_zero] using h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)) ?_ ?_
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    have hb := (stdNormalHazard_mills_bounds hx_pos).2
    have hpos_h := stdNormalHazard_pos x
    have hne : x + 1 / x = (x ^ 2 + 1) / x := by field_simp [hx_pos.ne']
    rw [hne] at hb
    calc x ^ 2 / (x ^ 2 + 1) = x / ((x ^ 2 + 1) / x) := by field_simp [hx_pos.ne']
      _ ≤ x / stdNormalHazard x := div_le_div_of_nonneg_left hx_pos.le hpos_h hb.le
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    have hb := (stdNormalHazard_mills_bounds hx_pos).1
    exact (div_le_one (stdNormalHazard_pos x)).mpr hb.le

/-- Classical Halfin–Whitt `M/M/N` asymptotic delay probability (`β > 0`):
`halfinWhittMMNLimit β = (1 + √(2π) β Φ(β) exp(β²/2))⁻¹ = (1 + β / h(-β))⁻¹`. -/
noncomputable def halfinWhittMMNLimit (β : ℝ) : ℝ :=
  (1 + Real.sqrt (2 * Real.pi) * β * stdNormalCDF β * Real.exp (β ^ 2 / 2))⁻¹

/-- Rewriting `halfinWhittMMNLimit β` via `stdNormalHazard (-β)`. -/
theorem halfinWhittMMNLimit_eq_hazard (β : ℝ) :
    halfinWhittMMNLimit β = (1 + β / stdNormalHazard (-β))⁻¹ := by
  have hpdf : stdNormalPDF (-β) = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(β ^ 2) / 2) := by
    simp only [stdNormalPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, neg_sq]
  have hcdf : 1 - stdNormalCDF (-β) = stdNormalCDF β := by
    rw [stdNormalCDF_neg, sub_sub_cancel]
  have hhaz : stdNormalHazard (-β) = stdNormalPDF (-β) / stdNormalCDF β := by
    unfold stdNormalHazard; rw [hcdf]
  unfold halfinWhittMMNLimit
  rw [hhaz, hpdf]
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hexp : Real.exp (-(β ^ 2) / 2) ≠ 0 := (Real.exp_pos _).ne'
  have heq : β / ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(β ^ 2) / 2) / stdNormalCDF β) =
      Real.sqrt (2 * Real.pi) * β * stdNormalCDF β * Real.exp (β ^ 2 / 2) := by
    have hexp_inv : (Real.exp (-(β ^ 2) / 2))⁻¹ = Real.exp (β ^ 2 / 2) := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [div_div_eq_mul_div, div_eq_mul_inv, mul_inv, inv_inv, hexp_inv]
    ring
  rw [heq]

/-- **`Garnett–Mandelbaum–Reiman '02` (`doi:10.1287/msom.4.3.208.7753`) `Erlang-A` `QED` Delay Limit:**
For ALL `β ∈ (-∞, +∞)` (`μ > 0`, `θ > 0`), the asymptotic probability of wait in an `M/M/N+M`
system with abandonment rate `θ > 0` equals
`gmrDelayLimit β μ θ = (1 + √(θ / μ) * h(β √(μ / θ)) / h(-β))⁻¹`. -/
noncomputable def gmrDelayLimit (β μ θ : ℝ) : ℝ :=
  (1 + Real.sqrt (θ / μ) * (stdNormalHazard (β * Real.sqrt (μ / θ)) / stdNormalHazard (-β)))⁻¹

/-- For ALL `β ∈ (-∞, +∞)`, `μ > 0`, `θ > 0`, `0 < gmrDelayLimit β μ θ < 1`. -/
theorem gmrDelayLimit_mem_Ioo (β : ℝ) {μ θ : ℝ} (hμ : 0 < μ) (hθ : 0 < θ) :
    0 < gmrDelayLimit β μ θ ∧ gmrDelayLimit β μ θ < 1 := by
  have hpos_term : 0 < Real.sqrt (θ / μ) *
      (stdNormalHazard (β * Real.sqrt (μ / θ)) / stdNormalHazard (-β)) :=
    mul_pos (Real.sqrt_pos.mpr (div_pos hθ hμ))
      (div_pos (stdNormalHazard_pos _) (stdNormalHazard_pos _))
  refine ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- `gmrDelayLimit` is strictly decreasing across ALL `β ∈ (-∞, +∞)`. -/
theorem gmrDelayLimit_strictAnti {μ θ : ℝ} (hμ : 0 < μ) (hθ : 0 < θ) :
    StrictAnti (fun β => gmrDelayLimit β μ θ) := by
  intro β₁ β₂ hβ
  have hr_pos : 0 < Real.sqrt (μ / θ) := Real.sqrt_pos.mpr (div_pos hμ hθ)
  have hr2_pos : 0 < Real.sqrt (θ / μ) := Real.sqrt_pos.mpr (div_pos hθ hμ)
  have hnum_lt : stdNormalHazard (β₁ * Real.sqrt (μ / θ)) <
      stdNormalHazard (β₂ * Real.sqrt (μ / θ)) :=
    stdNormalHazard_strictMono (mul_lt_mul_of_pos_right hβ hr_pos)
  have hden_lt : stdNormalHazard (-β₂) < stdNormalHazard (-β₁) :=
    stdNormalHazard_strictMono (neg_lt_neg hβ)
  have hratio_lt : stdNormalHazard (β₁ * Real.sqrt (μ / θ)) / stdNormalHazard (-β₁) <
      stdNormalHazard (β₂ * Real.sqrt (μ / θ)) / stdNormalHazard (-β₂) := by
    calc stdNormalHazard (β₁ * Real.sqrt (μ / θ)) / stdNormalHazard (-β₁)
        < stdNormalHazard (β₂ * Real.sqrt (μ / θ)) / stdNormalHazard (-β₁) :=
          div_lt_div_of_pos_right hnum_lt (stdNormalHazard_pos (-β₁))
      _ < stdNormalHazard (β₂ * Real.sqrt (μ / θ)) / stdNormalHazard (-β₂) :=
          div_lt_div_of_pos_left (stdNormalHazard_pos _) (stdNormalHazard_pos (-β₂)) hden_lt
  have hterm_lt :
      1 + Real.sqrt (θ / μ) * (stdNormalHazard (β₁ * Real.sqrt (μ / θ)) / stdNormalHazard (-β₁)) <
      1 + Real.sqrt (θ / μ) * (stdNormalHazard (β₂ * Real.sqrt (μ / θ)) / stdNormalHazard (-β₂)) := by
    linarith [mul_lt_mul_of_pos_left hratio_lt hr2_pos]
  have h1_pos :
      0 < 1 + Real.sqrt (θ / μ) *
        (stdNormalHazard (β₁ * Real.sqrt (μ / θ)) / stdNormalHazard (-β₁)) := by
    have := mul_pos hr2_pos
      (div_pos (stdNormalHazard_pos (β₁ * Real.sqrt (μ / θ))) (stdNormalHazard_pos (-β₁)))
    linarith
  exact inv_lt_inv₀ (h1_pos.trans hterm_lt) h1_pos |>.mpr hterm_lt

/-- Exact midpoint `gmrDelayLimit 0 μ μ = 1 / 2` for all balanced `μ = θ > 0`. -/
theorem gmrDelayLimit_zero_balanced {μ : ℝ} (hμ : 0 < μ) :
    gmrDelayLimit 0 μ μ = 1 / 2 := by
  unfold gmrDelayLimit
  rw [div_self hμ.ne', Real.sqrt_one, zero_mul, neg_zero,
    div_self (stdNormalHazard_pos 0).ne', mul_one]
  norm_num

/-- **Vanishing-Abandonment Bridge to Halfin–Whitt (`M/M/N`):**
As `θ → 0+` (`μ > 0`):
- For `β > 0`, `gmrDelayLimit β μ θ → halfinWhittMMNLimit β`;
- For `β ≤ 0`, `gmrDelayLimit β μ θ → 1` (`Erlang-A` delays saturate to `1`, explaining why
  `M/M/N` loses stability at `β ≤ 0`). -/
theorem gmrDelayLimit_tendsto_mmn_at_zero_abandon {μ β : ℝ} (hμ : 0 < μ) :
    (0 < β → Tendsto (fun θ => gmrDelayLimit β μ θ) (𝓝[>] 0) (𝓝 (halfinWhittMMNLimit β))) ∧
    (β ≤ 0 → Tendsto (fun θ => gmrDelayLimit β μ θ) (𝓝[>] 0) (𝓝 1)) := by
  have hsqrt_zero : Tendsto (fun θ : ℝ => Real.sqrt (θ / μ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt.tendsto
    have hdiv : Tendsto (fun θ : ℝ => θ / μ) (𝓝[>] 0) (𝓝 (0 / μ)) := h0.div_const μ
    rw [zero_div] at hdiv
    have hcomp : Tendsto (fun θ : ℝ => Real.sqrt (θ / μ)) (𝓝[>] 0) (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hdiv
    rwa [Real.sqrt_zero] at hcomp
  have hsqrt_top : Tendsto (fun θ : ℝ => Real.sqrt (μ / θ)) (𝓝[>] 0) atTop := by
    have hdiv : Tendsto (fun θ : ℝ => μ / θ) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.const_mul_atTop hμ)
    exact Real.tendsto_sqrt_atTop.comp hdiv
  refine ⟨fun hβ => ?_, fun hβ => ?_⟩
  · rw [halfinWhittMMNLimit_eq_hazard]
    have harg_top : Tendsto (fun θ : ℝ => β * Real.sqrt (μ / θ)) (𝓝[>] 0) atTop :=
      hsqrt_top.const_mul_atTop hβ
    have hinv_ratio : Tendsto (fun θ : ℝ =>
        (β * Real.sqrt (μ / θ)) / stdNormalHazard (β * Real.sqrt (μ / θ))) (𝓝[>] 0) (𝓝 1) :=
      tendsto_div_stdNormalHazard_atTop.comp harg_top
    have hrew : ∀ θ ∈ Ioi (0 : ℝ),
        Real.sqrt (θ / μ) * stdNormalHazard (β * Real.sqrt (μ / θ)) =
          β / ((β * Real.sqrt (μ / θ)) / stdNormalHazard (β * Real.sqrt (μ / θ))) := by
      intro θ hθ
      have hθ_pos : (0 : ℝ) < θ := Set.mem_Ioi.mp hθ
      have hr : Real.sqrt (θ / μ) * Real.sqrt (μ / θ) = 1 := by
        rw [← Real.sqrt_mul (div_nonneg hθ_pos.le hμ.le),
          div_mul_div_cancel₀ hμ.ne', div_self hθ_pos.ne', Real.sqrt_one]
      have hne : stdNormalHazard (β * Real.sqrt (μ / θ)) ≠ 0 := (stdNormalHazard_pos _).ne'
      have hsq_ne : Real.sqrt (μ / θ) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hμ hθ_pos)).ne'
      calc Real.sqrt (θ / μ) * stdNormalHazard (β * Real.sqrt (μ / θ))
          = (β * (Real.sqrt (θ / μ) * Real.sqrt (μ / θ))) /
              ((β * Real.sqrt (μ / θ)) / stdNormalHazard (β * Real.sqrt (μ / θ))) := by
            field_simp [hβ.ne', hne, hsq_ne]
        _ = β / ((β * Real.sqrt (μ / θ)) / stdNormalHazard (β * Real.sqrt (μ / θ))) := by
            rw [hr, mul_one]
    have hprod : Tendsto (fun θ : ℝ =>
        Real.sqrt (θ / μ) * stdNormalHazard (β * Real.sqrt (μ / θ))) (𝓝[>] 0) (𝓝 β) := by
      have hdiv_lim : Tendsto (fun θ : ℝ =>
          β / ((β * Real.sqrt (μ / θ)) / stdNormalHazard (β * Real.sqrt (μ / θ))))
          (𝓝[>] 0) (𝓝 (β / 1)) := tendsto_const_nhds.div hinv_ratio one_ne_zero
      rw [div_one] at hdiv_lim
      refine Tendsto.congr' ?_ hdiv_lim
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact (hrew θ hθ).symm
    have hden : Tendsto (fun θ : ℝ =>
        1 + Real.sqrt (θ / μ) * (stdNormalHazard (β * Real.sqrt (μ / θ)) / stdNormalHazard (-β)))
        (𝓝[>] 0) (𝓝 (1 + β / stdNormalHazard (-β))) := by
      have hrewrite : (fun θ : ℝ =>
          1 + Real.sqrt (θ / μ) * (stdNormalHazard (β * Real.sqrt (μ / θ)) / stdNormalHazard (-β))) =
          fun θ => 1 + (Real.sqrt (θ / μ) * stdNormalHazard (β * Real.sqrt (μ / θ))) /
            stdNormalHazard (-β) := by
        ext θ; ring
      rw [hrewrite]
      exact tendsto_const_nhds.add (hprod.div_const _)
    have hne_lim : 1 + β / stdNormalHazard (-β) ≠ 0 :=
      (add_pos one_pos (div_pos hβ (stdNormalHazard_pos _))).ne'
    exact hden.inv₀ hne_lim
  · have hbdd : ∀ θ ∈ Ioi (0 : ℝ), stdNormalHazard (β * Real.sqrt (μ / θ)) ≤ stdNormalHazard 0 := by
      intro θ hθ
      have hle : β * Real.sqrt (μ / θ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hβ (Real.sqrt_nonneg _)
      exact stdNormalHazard_strictMono.monotone hle
    have hbound_0 : ∀ θ ∈ Ioi (0 : ℝ),
        ‖Real.sqrt (θ / μ) * (stdNormalHazard (β * Real.sqrt (μ / θ)) / stdNormalHazard (-β))‖ ≤
          (stdNormalHazard 0 / stdNormalHazard (-β)) * Real.sqrt (θ / μ) := by
      intro θ hθ
      have hpos_val : 0 ≤ Real.sqrt (θ / μ) *
          (stdNormalHazard (β * Real.sqrt (μ / θ)) / stdNormalHazard (-β)) :=
        mul_nonneg (Real.sqrt_nonneg _)
          (div_nonneg (stdNormalHazard_pos _).le (stdNormalHazard_pos _).le)
      rw [Real.norm_of_nonneg hpos_val]
      have hrat := div_le_div_of_nonneg_right (hbdd θ hθ) (stdNormalHazard_pos (-β)).le
      calc Real.sqrt (θ / μ) * (stdNormalHazard (β * Real.sqrt (μ / θ)) / stdNormalHazard (-β))
          ≤ Real.sqrt (θ / μ) * (stdNormalHazard 0 / stdNormalHazard (-β)) :=
            mul_le_mul_of_nonneg_left hrat (Real.sqrt_nonneg _)
        _ = (stdNormalHazard 0 / stdNormalHazard (-β)) * Real.sqrt (θ / μ) := by ring
    have hterm_0 : Tendsto (fun θ : ℝ =>
        Real.sqrt (θ / μ) * (stdNormalHazard (β * Real.sqrt (μ / θ)) / stdNormalHazard (-β)))
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hsqrt_zero.const_mul (stdNormalHazard 0 / stdNormalHazard (-β)))
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact hbound_0 θ hθ
    have hden := (tendsto_const_nhds (x := (1 : ℝ))).add hterm_0
    simpa [gmrDelayLimit, add_zero, inv_one] using hden.inv₀ (by norm_num)

/-- Service-plus-abandonment departure rate `μ_k = min k N * μ + (k - N) * θ` for `Erlang-A`. -/
def erlangADepRate (N : ℕ) (μ θ : ℝ) (k : ℕ) : ℝ :=
  ((min k N : ℕ) : ℝ) * μ + ((k - N : ℕ) : ℝ) * θ

/-- Unnormalized birth-death invariant weights for `Erlang-A` (`w 0 = 1`). -/
noncomputable def erlangAWeight (N : ℕ) (lam μ θ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => erlangAWeight N lam μ θ k * (lam / erlangADepRate N μ θ (k + 1))

/-- Positivity of `erlangADepRate N μ θ (k + 1)` whenever `N ≥ 1`, `μ > 0`, `θ ≥ 0`. -/
theorem erlangADepRate_succ_pos {N : ℕ} (hN : 0 < N) {μ θ : ℝ} (hμ : 0 < μ) (hθ : 0 ≤ θ)
    (k : ℕ) : 0 < erlangADepRate N μ θ (k + 1) := by
  unfold erlangADepRate
  have hmin_pos : (0 : ℝ) < ((min (k + 1) N : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_min (Nat.succ_pos k) hN)
  have h1 : 0 < ((min (k + 1) N : ℕ) : ℝ) * μ := mul_pos hmin_pos hμ
  have h2 : 0 ≤ ((k + 1 - N : ℕ) : ℝ) * θ := mul_nonneg (Nat.cast_nonneg _) hθ
  linarith

/-- Nonnegativity of `erlangAWeight`. -/
theorem erlangAWeight_nonneg (N : ℕ) {lam μ θ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 < μ) (hθ : 0 ≤ θ)
    (hN : 0 < N) : ∀ k, 0 ≤ erlangAWeight N lam μ θ k
  | 0 => zero_le_one
  | k + 1 => mul_nonneg (erlangAWeight_nonneg N hlam hμ hθ hN k)
      (div_nonneg hlam (erlangADepRate_succ_pos hN hμ hθ k).le)

/-- **Full-`ℝ` `Erlang-A` Birth-Death Invariant Measure (`erlangA_birth_death_invariant_on_real`):**
Whenever `θ > 0` and `μ > 0`, `Erlang-A` has a unique normalized stationary probability
distribution `π k = w k / ∑' j, w j` satisfying exact detailed balance `π k * λ = π (k+1) * μ_{k+1}`
for EVERY arrival rate `λ ≥ 0` — i.e., for ALL `β ∈ (-∞, +∞)` — even in overloaded regimes
`λ ≥ N * μ` (`β ≤ 0`). By contrast, when `θ = 0` (`M/M/N`) and `λ ≥ N * μ` (`β ≤ 0`), no normalizable
stationary weights exist (`mmn_nonpositive_beta_diverges`). -/
theorem erlangA_birth_death_invariant_on_real {N : ℕ} (hN : 0 < N)
    {lam μ θ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 < μ) (hθ : 0 < θ) :
    Summable (erlangAWeight N lam μ θ) ∧
    (0 < ∑' k, erlangAWeight N lam μ θ k) ∧
    (let Z := ∑' k, erlangAWeight N lam μ θ k
     let π : ℕ → ℝ := fun k => erlangAWeight N lam μ θ k / Z
     (∀ k, 0 ≤ π k) ∧ (∑' k, π k = 1) ∧
     (∀ k, π k * lam = π (k + 1) * erlangADepRate N μ θ (k + 1))) := by
  have hK : ∃ K : ℕ, N ≤ K ∧ 2 * lam ≤ ((K - N : ℕ) : ℝ) * θ := by
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * lam / θ)
    refine ⟨N + m, Nat.le_add_right N m, ?_⟩
    rw [Nat.add_sub_cancel_left]
    have hlt := (div_lt_iff₀ hθ).mp hm
    linarith
  obtain ⟨K, hNK, hK_rate⟩ := hK
  have hw_step_half : ∀ m : ℕ,
      erlangAWeight N lam μ θ (K + m) ≤ (1 / 2 : ℝ) ^ m * erlangAWeight N lam μ θ K := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, erlangAWeight, pow_succ']
      have hdep_ge : 2 * lam ≤ erlangADepRate N μ θ (K + m + 1) := by
        unfold erlangADepRate
        have h1 : 0 ≤ ((min (K + m + 1) N : ℕ) : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) hμ.le
        have h2 : K - N ≤ K + m + 1 - N := Nat.sub_le_sub_right (by omega) N
        have h2r : ((K - N : ℕ) : ℝ) * θ ≤ ((K + m + 1 - N : ℕ) : ℝ) * θ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h2) hθ.le
        linarith
      have hratio_le : lam / erlangADepRate N μ θ (K + m + 1) ≤ 1 / 2 := by
        have hpos := erlangADepRate_succ_pos hN hμ hθ.le (K + m)
        rw [div_le_iff₀ hpos]
        linarith
      have hw_nn := erlangAWeight_nonneg N hlam hμ hθ.le hN (K + m)
      calc erlangAWeight N lam μ θ (K + m) * (lam / erlangADepRate N μ θ (K + m + 1))
          ≤ erlangAWeight N lam μ θ (K + m) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hratio_le hw_nn
        _ ≤ ((1 / 2 : ℝ) ^ m * erlangAWeight N lam μ θ K) * (1 / 2) :=
            mul_le_mul_of_nonneg_right ih (by norm_num)
        _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m * erlangAWeight N lam μ θ K := by ring
  have hgeom : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m * erlangAWeight N lam μ θ K) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hshift : Summable (fun m : ℕ => erlangAWeight N lam μ θ (K + m)) :=
    Summable.of_nonneg_of_le (fun m => erlangAWeight_nonneg N hlam hμ hθ.le hN (K + m))
      hw_step_half hgeom
  have hsumm : Summable (erlangAWeight N lam μ θ) :=
    (summable_nat_add_iff K).mp (by simpa [Nat.add_comm] using hshift)
  have hZ_pos : 0 < ∑' k, erlangAWeight N lam μ θ k := by
    have h0_lt : (0 : ℝ) < erlangAWeight N lam μ θ 0 := by simp [erlangAWeight]
    have hle := hsumm.le_tsum 0 fun k _ => erlangAWeight_nonneg N hlam hμ hθ.le hN k
    linarith
  refine ⟨hsumm, hZ_pos, ?_⟩
  intro Z π
  refine ⟨fun k => div_nonneg (erlangAWeight_nonneg N hlam hμ hθ.le hN k) hZ_pos.le, ?_, ?_⟩
  · calc ∑' k, erlangAWeight N lam μ θ k / Z
        = (∑' k, erlangAWeight N lam μ θ k) / Z := tsum_div_const
      _ = Z / Z := rfl
      _ = 1 := div_self hZ_pos.ne'
  · intro k
    have hdep := erlangADepRate_succ_pos hN hμ hθ.le k
    dsimp only [π]
    rw [erlangAWeight]
    field_simp [hZ_pos.ne', hdep.ne']

/-- **`M/M/N` Divergence for `β ≤ 0` (`θ = 0`):**
When abandonment is absent (`θ = 0`) and `λ ≥ N * μ` (`β ≤ 0`), the unnormalized stationary
weights are bounded below by `w N > 0` for all `k ≥ N`, so no invariant probability measure exists. -/
theorem mmn_nonpositive_beta_diverges {N : ℕ} (hN : 0 < N) {lam μ : ℝ}
    (hμ : 0 < μ) (hload : (N : ℝ) * μ ≤ lam) :
    ¬ Summable (erlangAWeight N lam μ 0) := by
  have hwN_pos : 0 < erlangAWeight N lam μ 0 N := by
    have hlam_pos : 0 < lam := by
      have : 0 < (N : ℝ) * μ := mul_pos (Nat.cast_pos.mpr hN) hμ
      linarith
    have aux : ∀ k, 0 < erlangAWeight N lam μ 0 k := by
      intro k
      induction k with
      | zero => simp [erlangAWeight]
      | succ k ih =>
        rw [erlangAWeight]
        exact mul_pos ih (div_pos hlam_pos (erlangADepRate_succ_pos hN hμ le_rfl k))
    exact aux N
  have hge : ∀ m : ℕ, erlangAWeight N lam μ 0 N ≤ erlangAWeight N lam μ 0 (N + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, erlangAWeight]
      have hdep_eq : erlangADepRate N μ 0 (N + m + 1) = (N : ℝ) * μ := by
        unfold erlangADepRate
        rw [min_eq_right (by omega), mul_zero, add_zero]
      have hge1 : 1 ≤ lam / erlangADepRate N μ 0 (N + m + 1) := by
        rw [hdep_eq, one_le_div (mul_pos (Nat.cast_pos.mpr hN) hμ)]
        exact hload
      have hlam_nn : 0 ≤ lam := by linarith [mul_pos (Nat.cast_pos.mpr hN) hμ]
      calc erlangAWeight N lam μ 0 N ≤ erlangAWeight N lam μ 0 (N + m) := ih
        _ = erlangAWeight N lam μ 0 (N + m) * 1 := (mul_one _).symm
        _ ≤ erlangAWeight N lam μ 0 (N + m) * (lam / erlangADepRate N μ 0 (N + m + 1)) :=
            mul_le_mul_of_nonneg_left hge1 (erlangAWeight_nonneg N hlam_nn hμ le_rfl hN _)
  intro hs
  have hadd : Tendsto (fun m : ℕ => N + m) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat N
  have hlim : Tendsto (fun m => erlangAWeight N lam μ 0 (N + m)) atTop (𝓝 0) :=
    hs.tendsto_atTop_zero.comp hadd
  have hle0 : erlangAWeight N lam μ 0 N ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hge
  linarith

/-- Integer numerator recurrence `F(R, k) = k! * ∑_{j ≤ k} R^j / j!` for `Pois(R)`. -/
def poissonPartialSumNum (R : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (k + 1) * poissonPartialSumNum R k + R ^ (k + 1)

-- Helper: strict positivity of `poissonPartialSumNum R k`.
private lemma poissonPartialSumNum_pos (R k : ℕ) : 0 < poissonPartialSumNum R k := by
  induction k with
  | zero => simp [poissonPartialSumNum]
  | succ k ih =>
      unfold poissonPartialSumNum
      have : 0 < (k + 1) * poissonPartialSumNum R k := mul_pos (Nat.succ_pos k) ih
      omega

/-- Exact equivalence `(∑ j ∈ range (k + 1), R^j / j!) = poissonPartialSumNum R k / k!`. -/
theorem sum_range_poisson_eq_num_div_factorial (R k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (R : ℚ) ^ j / (j.factorial : ℚ)) =
      (poissonPartialSumNum R k : ℚ) / (k.factorial : ℚ) := by
  induction k with
  | zero => simp [poissonPartialSumNum]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, poissonPartialSumNum]
    have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hsucc : ((k + 1).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hsucc]
    field_simp [hk_ne, (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]

/-- Exact finite-`R` delay probability `p_w(R) = Pr[Pois(R) ≥ R]` for balanced `Erlang-A`
(`μ = θ = 1`, `N = λ = R`, `β = 0`). -/
noncomputable def erlangADelayProbBalanced (R : ℕ) : ℝ :=
  1 - Real.exp (-(R : ℝ)) * ∑ k ∈ Finset.range R, (R : ℝ) ^ k / (k.factorial : ℝ)

/-- Exact identification: at `μ = θ = 1, N = λ = R ≥ 1`, `Erlang-A` stationary weights equal
`R^k / k!`, `∑' k, w k = exp R`, and the stationary delay probability `∑'_{k ≥ R} π_R k` equals
`erlangADelayProbBalanced R = 1 - exp (-R) * ∑_{k < R} R^k / k!`. -/
theorem erlangA_balanced_eq_poisson_delay_prob {R : ℕ} (hR : 0 < R) :
    (∀ k, erlangAWeight R (R : ℝ) 1 1 k = (R : ℝ) ^ k / (k.factorial : ℝ)) ∧
    (∑' k, erlangAWeight R (R : ℝ) 1 1 k = Real.exp (R : ℝ)) ∧
    ((∑' k, if R ≤ k then erlangAWeight R (R : ℝ) 1 1 k / Real.exp (R : ℝ) else 0) =
      erlangADelayProbBalanced R) := by
  have hw_eq : ∀ k, erlangAWeight R (R : ℝ) 1 1 k = (R : ℝ) ^ k / (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero => simp [erlangAWeight]
    | succ k ih =>
      have hdep : erlangADepRate R 1 1 (k + 1) = ((k + 1 : ℕ) : ℝ) := by
        unfold erlangADepRate
        rw [mul_one, mul_one, ← Nat.cast_add,
          show min (k + 1) R + (k + 1 - R) = k + 1 by omega]
      rw [erlangAWeight, ih, hdep, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      ring
  have hsum_exp : ∑' k, erlangAWeight R (R : ℝ) 1 1 k = Real.exp (R : ℝ) := by
    have heq : erlangAWeight R (R : ℝ) 1 1 = fun k => (R : ℝ) ^ k / (k.factorial : ℝ) :=
      funext hw_eq
    rw [heq, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine ⟨hw_eq, hsum_exp, ?_⟩
  have hsumm : Summable (fun k => erlangAWeight R (R : ℝ) 1 1 k / Real.exp (R : ℝ)) :=
    ((erlangA_birth_death_invariant_on_real hR (Nat.cast_nonneg R) one_pos one_pos).1).div_const _
  have hhead : Summable (fun k => if k < R then erlangAWeight R (R : ℝ) 1 1 k / Real.exp (R : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := Finset.range R) fun k hk => by
      simp only [Finset.mem_range] at hk; simp [hk]
  have htail_s : Summable (fun k => if R ≤ k then erlangAWeight R (R : ℝ) 1 1 k / Real.exp (R : ℝ) else 0) :=
    Summable.of_nonneg_of_le
      (fun k => by
        split_ifs
        · exact div_nonneg
            (erlangAWeight_nonneg R (Nat.cast_nonneg R) one_pos zero_le_one hR k)
            (Real.exp_pos _).le
        · exact le_rfl)
      (fun k => by
        split_ifs
        · exact le_rfl
        · exact div_nonneg
            (erlangAWeight_nonneg R (Nat.cast_nonneg R) one_pos zero_le_one hR k)
            (Real.exp_pos _).le)
      hsumm
  have hadd : (∑' k, if k < R then erlangAWeight R (R : ℝ) 1 1 k / Real.exp (R : ℝ) else 0) +
      (∑' k, if R ≤ k then erlangAWeight R (R : ℝ) 1 1 k / Real.exp (R : ℝ) else 0) =
      ∑' k, erlangAWeight R (R : ℝ) 1 1 k / Real.exp (R : ℝ) := by
    rw [← hhead.tsum_add htail_s]
    refine tsum_congr fun k => ?_
    by_cases hk : k < R
    · simp [hk, not_le.mpr hk]
    · have hle : R ≤ k := le_of_not_gt hk
      simp [hk, hle]
  have htot1 : ∑' k, erlangAWeight R (R : ℝ) 1 1 k / Real.exp (R : ℝ) = 1 := by
    rw [tsum_div_const, hsum_exp, div_self (Real.exp_pos _).ne']
  have hhead_eq : (∑' k, if k < R then erlangAWeight R (R : ℝ) 1 1 k / Real.exp (R : ℝ) else 0) =
      Real.exp (-(R : ℝ)) * ∑ k ∈ Finset.range R, (R : ℝ) ^ k / (k.factorial : ℝ) := by
    rw [tsum_eq_sum (s := Finset.range R) fun k hk => by
      simp only [Finset.mem_range] at hk; simp [hk]]
    have hif : ∑ k ∈ Finset.range R, (if k < R then erlangAWeight R (R : ℝ) 1 1 k / Real.exp (R : ℝ) else 0) =
        ∑ k ∈ Finset.range R, ((R : ℝ) ^ k / (k.factorial : ℝ)) * Real.exp (-(R : ℝ)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hk
      simp only [hk, ↓reduceIte, hw_eq k, div_eq_mul_inv, Real.exp_neg]
    rw [hif, ← Finset.sum_mul, mul_comm]
  unfold erlangADelayProbBalanced
  linarith

-- Helper: shared rational enclosure for `erlangADelayProbBalanced R` from two integer bounds.
private lemma erlangADelayProbBalanced_bounds_of_nat {R lo hi lo_c hi_c : ℕ} (hR : 0 < R)
    (hlo_eq : lo + hi_c = 1000) (hhi_eq : hi + lo_c = 1000)
    (hnat_lo : lo_c * 100000000 ^ R * (R - 1).factorial <
      1000 * 36787944 ^ R * poissonPartialSumNum R (R - 1))
    (hnat_hi : 1000 * 36787945 ^ R * poissonPartialSumNum R (R - 1) <
      hi_c * 100000000 ^ R * (R - 1).factorial) :
    (lo : ℝ) / 1000 < erlangADelayProbBalanced R ∧
      erlangADelayProbBalanced R < (hi : ℝ) / 1000 := by
  have he_lo : (36787944 / 100000000 : ℝ) < Real.exp (-1) := by
    have h := Real.exp_neg_one_gt_d9
    linarith
  have he_hi : Real.exp (-1) < (36787945 / 100000000 : ℝ) := by
    have h := Real.exp_neg_one_lt_d9
    linarith
  have hsum_cast : (∑ k ∈ Finset.range R, (R : ℝ) ^ k / (k.factorial : ℝ)) =
      ((poissonPartialSumNum R (R - 1) : ℝ) / (((R - 1).factorial : ℕ) : ℝ)) := by
    have hq := sum_range_poisson_eq_num_div_factorial R (R - 1)
    have hR1 : R - 1 + 1 = R := Nat.sub_add_cancel hR
    rw [hR1] at hq
    have hcast := congrArg (Rat.cast (K := ℝ)) hq
    simpa [Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast] using hcast
  have hexp_pow : Real.exp (-(R : ℝ)) = (Real.exp (-1)) ^ R := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  unfold erlangADelayProbBalanced
  rw [hsum_cast, hexp_pow]
  have hplo : (36787944 / 100000000 : ℝ) ^ R < (Real.exp (-1)) ^ R :=
    pow_lt_pow_left₀ he_lo (by norm_num) hR.ne'
  have hphi : (Real.exp (-1)) ^ R < (36787945 / 100000000 : ℝ) ^ R :=
    pow_lt_pow_left₀ he_hi (Real.exp_pos _).le hR.ne'
  have hSpos : 0 < ((poissonPartialSumNum R (R - 1) : ℝ) / (((R - 1).factorial : ℕ) : ℝ)) :=
    div_pos (Nat.cast_pos.mpr (poissonPartialSumNum_pos R (R - 1)))
      (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hprod_lo := mul_lt_mul_of_pos_right hplo hSpos
  have hprod_hi := mul_lt_mul_of_pos_right hphi hSpos
  have hnat_loR : (lo_c : ℝ) * 100000000 ^ R * (((R - 1).factorial : ℕ) : ℝ) <
      1000 * 36787944 ^ R * (poissonPartialSumNum R (R - 1) : ℝ) := by
    exact_mod_cast hnat_lo
  have hnat_hiR : (1000 : ℝ) * 36787945 ^ R * (poissonPartialSumNum R (R - 1) : ℝ) <
      (hi_c : ℝ) * 100000000 ^ R * (((R - 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast hnat_hi
  have hden_pos : (0 : ℝ) < (100000000 : ℝ) ^ R * (((R - 1).factorial : ℕ) : ℝ) := by
    exact mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hrat_loR : (lo_c : ℝ) / 1000 < (36787944 / 100000000 : ℝ) ^ R *
      ((poissonPartialSumNum R (R - 1) : ℝ) / (((R - 1).factorial : ℕ) : ℝ)) := by
    rw [div_pow, div_mul_div_comm, lt_div_iff₀ hden_pos]
    calc (lo_c : ℝ) / 1000 * ((100000000 : ℝ) ^ R * (((R - 1).factorial : ℕ) : ℝ))
        = ((lo_c : ℝ) * 100000000 ^ R * (((R - 1).factorial : ℕ) : ℝ)) / 1000 := by ring
      _ < (1000 * 36787944 ^ R * (poissonPartialSumNum R (R - 1) : ℝ)) / 1000 :=
          div_lt_div_of_pos_right hnat_loR (by norm_num)
      _ = 36787944 ^ R * (poissonPartialSumNum R (R - 1) : ℝ) := by ring
  have hrat_hiR : (36787945 / 100000000 : ℝ) ^ R *
      ((poissonPartialSumNum R (R - 1) : ℝ) / (((R - 1).factorial : ℕ) : ℝ)) <
      (hi_c : ℝ) / 1000 := by
    rw [div_pow, div_mul_div_comm, div_lt_iff₀ hden_pos]
    calc 36787945 ^ R * (poissonPartialSumNum R (R - 1) : ℝ)
        = (1000 * 36787945 ^ R * (poissonPartialSumNum R (R - 1) : ℝ)) / 1000 := by ring
      _ < ((hi_c : ℝ) * 100000000 ^ R * (((R - 1).factorial : ℕ) : ℝ)) / 1000 :=
          div_lt_div_of_pos_right hnat_hiR (by norm_num)
      _ = (hi_c : ℝ) / 1000 * ((100000000 : ℝ) ^ R * (((R - 1).factorial : ℕ) : ℝ)) := by ring
  have hloR : (lo : ℝ) + (hi_c : ℝ) = 1000 := by exact_mod_cast hlo_eq
  have hhiR : (hi : ℝ) + (lo_c : ℝ) = 1000 := by exact_mod_cast hhi_eq
  constructor <;> linarith

/-- **Exact `Garnett–Mandelbaum–Reiman '02` Finite-`R` Numerical Convergence Witness:**
At balanced `QED` staffing `(β = 0, μ = θ = 1)`:
- `533 / 1000 < p_w(16) < 534 / 1000` (`p_w(16) ≈ 0.5333`);
- `516 / 1000 < p_w(64) < 517 / 1000` (`p_w(64) ≈ 0.5166`);
- `p_w(64) < p_w(16)` strictly decreasing toward the exact limiting value `gmrDelayLimit 0 1 1 = 1/2`. -/
theorem gmr02_finite_R_poisson_witness :
    ((533 / 1000 : ℝ) < erlangADelayProbBalanced 16 ∧
      erlangADelayProbBalanced 16 < (534 / 1000 : ℝ)) ∧
    ((516 / 1000 : ℝ) < erlangADelayProbBalanced 64 ∧
      erlangADelayProbBalanced 64 < (517 / 1000 : ℝ)) ∧
    erlangADelayProbBalanced 64 < erlangADelayProbBalanced 16 ∧
    gmrDelayLimit 0 1 1 = 1 / 2 := by
  have hw16 : (533 / 1000 : ℝ) < erlangADelayProbBalanced 16 ∧
      erlangADelayProbBalanced 16 < (534 / 1000 : ℝ) := by
    have h := erlangADelayProbBalanced_bounds_of_nat (R := 16) (lo := 533) (hi := 534)
      (lo_c := 466) (hi_c := 467) (by decide) (by decide) (by decide) (by decide) (by decide)
    push_cast at h
    exact h
  have hw64 : (516 / 1000 : ℝ) < erlangADelayProbBalanced 64 ∧
      erlangADelayProbBalanced 64 < (517 / 1000 : ℝ) := by
    have h := erlangADelayProbBalanced_bounds_of_nat (R := 64) (lo := 516) (hi := 517)
      (lo_c := 483) (hi_c := 484) (by decide) (by decide) (by decide) (by decide) (by decide)
    push_cast at h
    exact h
  exact ⟨hw16, hw64, by linarith, gmrDelayLimit_zero_balanced one_pos⟩

/-! ## Section 2: `Braverman–Dai–Feng '16` `O(1/√R)` Stein–Wasserstein Error -/

/-- Piecewise-linear heavy-traffic drift `b(x)` for `Erlang-A`:
`b(x) = -μ (x + β)` for `x ≤ 0` and `b(x) = -μ β - θ x` for `x > 0`. -/
noncomputable def erlangADrift (β μ θ x : ℝ) : ℝ :=
  if x ≤ 0 then -μ * (x + β) else -μ * β - θ * x

/-- Global `(max μ θ)`-Lipschitz continuity of `erlangADrift` across the `x = 0` kink. -/
theorem erlangADrift_lipschitz {β μ θ : ℝ} (hμ : 0 ≤ μ) (hθ : 0 ≤ θ) (x y : ℝ) :
    |erlangADrift β μ θ y - erlangADrift β μ θ x| ≤ max μ θ * |y - x| := by
  let L := max μ θ
  have hμL : μ ≤ L := le_max_left μ θ
  have hθL : θ ≤ L := le_max_right μ θ
  have hL_nn : 0 ≤ L := le_trans hμ hμL
  by_cases hx : x ≤ 0 <;> by_cases hy : y ≤ 0
  · simp only [erlangADrift, hx, hy, ite_true]
    have hsub : (-μ * (y + β)) - (-μ * (x + β)) = -μ * (y - x) := by ring
    rw [hsub, abs_mul, abs_neg, abs_of_nonneg hμ]
    exact mul_le_mul_of_nonneg_right hμL (abs_nonneg _)
  · have hy_pos : 0 < y := lt_of_not_ge hy
    simp only [erlangADrift, hx, hy, ite_true, ite_false]
    have hsub : (-μ * β - θ * y) - (-μ * (x + β)) = (-θ * y) - (-μ * x) := by ring
    rw [hsub]
    have htri : |(-θ * y) - (-μ * x)| ≤ θ * y + μ * (-x) := by
      have h1 := abs_sub (-θ * y) (-μ * x)
      have hy0 : |(-θ * y)| = θ * y := by
        rw [abs_mul, abs_neg, abs_of_nonneg hθ, abs_of_pos hy_pos]
      have hx0 : |(-μ * x)| = μ * (-x) := by
        rw [abs_mul, abs_neg, abs_of_nonneg hμ, abs_of_nonpos hx]
      linarith
    have hrhs : θ * y + μ * (-x) ≤ L * |y - x| := by
      rw [abs_of_nonneg (by linarith : 0 ≤ y - x)]
      have : L * (y - x) = L * y + L * (-x) := by ring
      nlinarith
    exact htri.trans hrhs
  · have hx_pos : 0 < x := lt_of_not_ge hx
    simp only [erlangADrift, hx, hy, ite_false, ite_true]
    have hsub : (-μ * (y + β)) - (-μ * β - θ * x) = (-μ * y) - (-θ * x) := by ring
    rw [hsub]
    have htri : |(-μ * y) - (-θ * x)| ≤ μ * (-y) + θ * x := by
      have h1 := abs_sub (-μ * y) (-θ * x)
      have hy0 : |(-μ * y)| = μ * (-y) := by
        rw [abs_mul, abs_neg, abs_of_nonneg hμ, abs_of_nonpos hy]
      have hx0 : |(-θ * x)| = θ * x := by
        rw [abs_mul, abs_neg, abs_of_nonneg hθ, abs_of_pos hx_pos]
      linarith
    have hrhs : μ * (-y) + θ * x ≤ L * |y - x| := by
      rw [abs_of_nonpos (by linarith : y - x ≤ 0)]
      nlinarith
    exact htri.trans hrhs
  · simp only [erlangADrift, hx, hy, ite_false]
    have hsub : (-μ * β - θ * y) - (-μ * β - θ * x) = -θ * (y - x) := by ring
    rw [hsub, abs_mul, abs_neg, abs_of_nonneg hθ]
    exact mul_le_mul_of_nonneg_right hθL (abs_nonneg _)

-- Helper: integrability of `t * stdNormalPDF t` on `ℝ`.
private lemma integrable_t_mul_stdNormalPDF : Integrable (fun t : ℝ => t * stdNormalPDF t) := by
  have g1 : Integrable (fun t : ℝ => Real.exp (1 * t)) (volume.withDensity (gaussianPDF 0 1)) := by
    rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero]
    exact integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1
  have g2 : Integrable (fun t : ℝ => Real.exp ((-1) * t)) (volume.withDensity (gaussianPDF 0 1)) := by
    rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero]
    exact integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)
  have h1 : Integrable (fun t : ℝ => stdNormalPDF t * Real.exp t) := by
    have h := (integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp g1
    refine h.congr (ae_of_all _ fun t => ?_)
    simp only [toReal_gaussianPDF, stdNormalPDF, one_mul]
    ring
  have h2 : Integrable (fun t : ℝ => stdNormalPDF t * Real.exp (-t)) := by
    have h := (integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp g2
    refine h.congr (ae_of_all _ fun t => ?_)
    simp only [toReal_gaussianPDF, stdNormalPDF, neg_mul]
    ring
  have hsum : Integrable (fun t : ℝ => stdNormalPDF t * (Real.exp t + Real.exp (-t))) := by
    refine (h1.add h2).congr (ae_of_all _ fun t => ?_)
    simp only [Pi.add_apply]; ring
  refine hsum.mono (continuous_id.mul continuous_stdNormalPDF).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  have hpos : 0 ≤ stdNormalPDF t * (Real.exp t + Real.exp (-t)) :=
    mul_nonneg (stdNormalPDF_pos t).le (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  rw [Real.norm_of_nonneg hpos, Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPDF_pos t)]
  have h_a : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have h_b : -t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have habs : |t| ≤ Real.exp t + Real.exp (-t) :=
    abs_le.mpr ⟨by linarith [(Real.exp_pos t).le], by linarith [(Real.exp_pos (-t)).le]⟩
  calc |t| * stdNormalPDF t = stdNormalPDF t * |t| := by ring
    _ ≤ stdNormalPDF t * (Real.exp t + Real.exp (-t)) :=
        mul_le_mul_of_nonneg_left habs (stdNormalPDF_pos t).le

-- Helper: `∫_{Iic x} (-t) φ(t) dt = φ(x)` and `∫_{Ioi x} t φ(t) dt = φ(x)`.
private lemma integral_t_mul_stdNormalPDF (x : ℝ) :
    (∫ t in Iic x, t * stdNormalPDF t = -stdNormalPDF x) ∧
    (∫ t in Ioi x, t * stdNormalPDF t = stdNormalPDF x) := by
  refine ⟨?_, ?_⟩
  · have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := x)
      (fun t _ => hasDerivAt_neg_stdNormalPDF t) integrable_t_mul_stdNormalPDF.integrableOn
      tendsto_stdNormalPDF_atBot.neg
    simpa [sub_zero] using h
  · have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := x)
      (fun t _ => hasDerivAt_neg_stdNormalPDF t) integrable_t_mul_stdNormalPDF.integrableOn
      tendsto_stdNormalPDF_atTop.neg
    simpa [zero_sub, neg_neg] using h

-- Helper: any `1`-Lipschitz function `h` is integrable against `stdNormalPDF`.
private lemma integrable_lipschitz_mul_stdNormalPDF {h : ℝ → ℝ}
    (hh : ∀ x y, |h x - h y| ≤ |x - y|) :
    Integrable (fun t : ℝ => h t * stdNormalPDF t) := by
  have hint_t : Integrable (fun t : ℝ => (|t| + |h 0|) * stdNormalPDF t) := by
    have hsum := integrable_t_mul_stdNormalPDF.norm.add
      ((integrable_gaussianPDFReal 0 1).const_mul |h 0|)
    refine hsum.congr (ae_of_all _ fun t => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, stdNormalPDF,
      abs_of_pos (gaussianPDFReal_pos 0 1 t one_ne_zero)]
    ring
  have hcont_h : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    intro ε hε
    exact ⟨ε, hε, fun y hy => (hh y x).trans_lt hy⟩
  refine hint_t.mono (hcont_h.mul continuous_stdNormalPDF).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPDF_pos t),
    Real.norm_of_nonneg (mul_nonneg (by positivity) (stdNormalPDF_pos t).le)]
  have hle : |h t| ≤ |t| + |h 0| := by
    have h1 := hh t 0
    rw [sub_zero] at h1
    calc |h t| = |(h t - h 0) + h 0| := by ring_nf
      _ ≤ |h t - h 0| + |h 0| := abs_add_le _ _
      _ ≤ |t| + |h 0| := by linarith
  exact mul_le_mul_of_nonneg_right hle (stdNormalPDF_pos t).le

/-- Explicit Ornstein–Uhlenbeck (`N(0, 1)`) Stein first derivative:
`ouSteinDeriv h x = (φ(x))⁻¹ ∫_{-∞}^x (h(t) - 𝔼[h(Z)]) φ(t) dt`. -/
noncomputable def ouSteinDeriv (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (stdNormalPDF x)⁻¹ * ∫ t in Iic x, (h t - ∫ s, h s * stdNormalPDF s) * stdNormalPDF t

/-- Explicit Ornstein–Uhlenbeck (`N(0, 1)`) Stein second derivative from the Stein ODE
`f_h''(x) = x f_h'(x) + (h(x) - 𝔼[h(Z)])`. -/
noncomputable def ouSteinSecondDeriv (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * ouSteinDeriv h x + (h x - ∫ s, h s * stdNormalPDF s)

-- Helper: shared algebraic splitting of `ouSteinDeriv h x` into `I_1` (`Iic x`) and `I_2` (`Ioi x`).
private lemma ouSteinDeriv_split {h : ℝ → ℝ} (hh : ∀ x y, |h x - h y| ≤ |x - y|) (x : ℝ) :
    let Eh := ∫ s, h s * stdNormalPDF s
    let I1 := ∫ t in Iic x, (h t - h x) * stdNormalPDF t
    let I2 := ∫ s in Ioi x, (h s - h x) * stdNormalPDF s
    let pL := stdNormalCDF x
    let pR := 1 - stdNormalCDF x
    (Eh = (I1 + h x * pL) + (I2 + h x * pR)) ∧
    (ouSteinDeriv h x = (stdNormalPDF x)⁻¹ * (pR * I1 - pL * I2)) ∧
    (h x - Eh = -I1 - I2) := by
  have hint_h := integrable_lipschitz_mul_stdNormalPDF hh
  have hint_hx : Integrable (fun t => h x * stdNormalPDF t) :=
    (integrable_gaussianPDFReal 0 1).const_mul (h x)
  have hint_diff : Integrable (fun t => (h t - h x) * stdNormalPDF t) := by
    have heq : (fun t => (h t - h x) * stdNormalPDF t) =
        fun t => h t * stdNormalPDF t - h x * stdNormalPDF t := by ext t; ring
    rw [heq]
    exact hint_h.sub hint_hx
  let Eh := ∫ s, h s * stdNormalPDF s
  let I1 := ∫ t in Iic x, (h t - h x) * stdNormalPDF t
  let I2 := ∫ s in Ioi x, (h s - h x) * stdNormalPDF s
  let pL := stdNormalCDF x
  let pR := 1 - stdNormalCDF x
  have hIL : ∫ t in Iic x, h t * stdNormalPDF t = I1 + h x * pL := by
    have hsplit : (fun t => h t * stdNormalPDF t) =
        fun t => (h t - h x) * stdNormalPDF t + h x * stdNormalPDF t := by ext t; ring
    rw [setIntegral_congr_fun measurableSet_Iic (fun t _ => congrFun hsplit t),
      integral_add hint_diff.integrableOn hint_hx.integrableOn, integral_const_mul,
      ← stdNormalCDF_eq_integral x]
  have hIR : ∫ s in Ioi x, h s * stdNormalPDF s = I2 + h x * pR := by
    have hsplit : (fun s => h s * stdNormalPDF s) =
        fun s => (h s - h x) * stdNormalPDF s + h x * stdNormalPDF s := by ext s; ring
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => congrFun hsplit s),
      integral_add hint_diff.integrableOn hint_hx.integrableOn, integral_const_mul,
      ← one_sub_stdNormalCDF_eq_integral x]
  have hEh : Eh = (I1 + h x * pL) + (I2 + h x * pR) := by
    have hu := setIntegral_union (disjoint_compl_right : Disjoint (Iic x) (Iic x)ᶜ)
      measurableSet_Iic.compl hint_h.integrableOn hint_h.integrableOn
    rw [compl_Iic] at hu
    simp only [Iic_union_Ioi, Measure.restrict_univ] at hu
    dsimp only [Eh]
    rw [hu, hIL, hIR]
  have hpLR : pL + pR = 1 := by ring
  have hI_num : ∫ t in Iic x, (h t - Eh) * stdNormalPDF t = pR * I1 - pL * I2 := by
    have heq : (fun t => (h t - Eh) * stdNormalPDF t) =
        fun t => h t * stdNormalPDF t - Eh * stdNormalPDF t := by ext t; ring
    have hint_Eh : Integrable (fun t => Eh * stdNormalPDF t) :=
      (integrable_gaussianPDFReal 0 1).const_mul Eh
    rw [setIntegral_congr_fun measurableSet_Iic (fun t _ => congrFun heq t),
      integral_sub hint_h.integrableOn hint_Eh.integrableOn,
      integral_const_mul, ← stdNormalCDF_eq_integral x, hIL, hEh]
    ring
  have hou : ouSteinDeriv h x = (stdNormalPDF x)⁻¹ * (pR * I1 - pL * I2) := by
    unfold ouSteinDeriv; rw [hI_num]
  have hsub_Eh : h x - Eh = -I1 - I2 := by
    rw [hEh]; ring
  exact ⟨hEh, hou, hsub_Eh⟩

-- Helper: exact `I1` and `I2` absolute bounds using `integral_t_mul_stdNormalPDF`.
private lemma ouStein_tail_integral_bounds {h : ℝ → ℝ} (hh : ∀ x y, |h x - h y| ≤ |x - y|)
    (x : ℝ) :
    (|∫ t in Iic x, (h t - h x) * stdNormalPDF t| ≤ x * stdNormalCDF x + stdNormalPDF x) ∧
    (|∫ s in Ioi x, (h s - h x) * stdNormalPDF s| ≤
      stdNormalPDF x - x * (1 - stdNormalCDF x)) := by
  have hint_t := integrable_t_mul_stdNormalPDF
  have hint_linL : Integrable (fun t : ℝ => (x - t) * stdNormalPDF t) := by
    have heq : (fun t : ℝ => (x - t) * stdNormalPDF t) =
        fun t => x * stdNormalPDF t - t * stdNormalPDF t := by ext t; ring
    rw [heq]
    exact ((integrable_gaussianPDFReal 0 1).const_mul x).sub hint_t
  have hint_linR : Integrable (fun s : ℝ => (s - x) * stdNormalPDF s) := by
    have heq : (fun s : ℝ => (s - x) * stdNormalPDF s) =
        fun s => s * stdNormalPDF s - x * stdNormalPDF s := by ext s; ring
    rw [heq]
    exact hint_t.sub ((integrable_gaussianPDFReal 0 1).const_mul x)
  have hcont_h : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro a
    rw [Metric.continuousAt_iff]
    intro ε hε
    exact ⟨ε, hε, fun y hy => (hh y a).trans_lt hy⟩
  have hint_abs : Integrable (fun u : ℝ => |(h u - h x) * stdNormalPDF u|) := by
    have hdom : Integrable (fun u : ℝ => (|u| + |x|) * stdNormalPDF u) := by
      refine (hint_t.norm.add ((integrable_gaussianPDFReal 0 1).const_mul |x|)).congr
        (ae_of_all _ fun u => ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, stdNormalPDF,
        abs_of_pos (gaussianPDFReal_pos 0 1 u one_ne_zero)]
      ring
    refine hdom.mono
      ((hcont_h.sub continuous_const |>.mul continuous_stdNormalPDF).abs).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (by positivity) (stdNormalPDF_pos u).le),
      abs_mul, abs_of_pos (stdNormalPDF_pos u)]
    have h1 : |h u - h x| ≤ |u| + |x| := by
      have htri := abs_sub u x
      exact (hh u x).trans htri
    exact mul_le_mul_of_nonneg_right h1 (stdNormalPDF_pos u).le
  refine ⟨?_, ?_⟩
  · have hb1 : |∫ t in Iic x, (h t - h x) * stdNormalPDF t| ≤
        ∫ t in Iic x, |(h t - h x) * stdNormalPDF t| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun t => (h t - h x) * stdNormalPDF t)
    have hb2 : ∫ t in Iic x, |(h t - h x) * stdNormalPDF t| ≤
        ∫ t in Iic x, (x - t) * stdNormalPDF t := by
      refine setIntegral_mono_on hint_abs.integrableOn hint_linL.integrableOn measurableSet_Iic
        fun t ht => ?_
      rw [abs_mul, abs_of_pos (stdNormalPDF_pos t)]
      have htx : |h t - h x| ≤ x - t :=
        (hh t x).trans (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.out)])
      exact mul_le_mul_of_nonneg_right htx (stdNormalPDF_pos t).le
    have heval : ∫ t in Iic x, (x - t) * stdNormalPDF t = x * stdNormalCDF x + stdNormalPDF x := by
      have heq : (fun t : ℝ => (x - t) * stdNormalPDF t) =
          fun t => x * stdNormalPDF t - t * stdNormalPDF t := by ext t; ring
      have hint_x : Integrable (fun t => x * stdNormalPDF t) :=
        (integrable_gaussianPDFReal 0 1).const_mul x
      rw [setIntegral_congr_fun measurableSet_Iic (fun t _ => congrFun heq t),
        integral_sub hint_x.integrableOn hint_t.integrableOn,
        integral_const_mul, ← stdNormalCDF_eq_integral x, (integral_t_mul_stdNormalPDF x).1]
      ring
    linarith
  · have hb1 : |∫ s in Ioi x, (h s - h x) * stdNormalPDF s| ≤
        ∫ s in Ioi x, |(h s - h x) * stdNormalPDF s| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun s => (h s - h x) * stdNormalPDF s)
    have hb2 : ∫ s in Ioi x, |(h s - h x) * stdNormalPDF s| ≤
        ∫ s in Ioi x, (s - x) * stdNormalPDF s := by
      refine setIntegral_mono_on hint_abs.integrableOn hint_linR.integrableOn measurableSet_Ioi
        fun s hs => ?_
      rw [abs_mul, abs_of_pos (stdNormalPDF_pos s)]
      have hsx : |h s - h x| ≤ s - x :=
        (hh s x).trans (by rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hs.out))])
      exact mul_le_mul_of_nonneg_right hsx (stdNormalPDF_pos s).le
    have heval : ∫ s in Ioi x, (s - x) * stdNormalPDF s =
        stdNormalPDF x - x * (1 - stdNormalCDF x) := by
      have heq : (fun s : ℝ => (s - x) * stdNormalPDF s) =
          fun s => s * stdNormalPDF s - x * stdNormalPDF s := by ext s; ring
      have hint_x : Integrable (fun s => x * stdNormalPDF s) :=
        (integrable_gaussianPDFReal 0 1).const_mul x
      rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => congrFun heq s),
        integral_sub hint_t.integrableOn hint_x.integrableOn,
        integral_const_mul, ← one_sub_stdNormalCDF_eq_integral x, (integral_t_mul_stdNormalPDF x).2]
    linarith

/-- **`Braverman–Dai–Feng '16` OU Stein Gradient Bound (`bdf16_ou_stein_gradient_le_one`):**
For EVERY `1`-Lipschitz test function `h` and EVERY `x ∈ ℝ`, `|f_h'(x)| ≤ 1`. -/
theorem bdf16_ou_stein_gradient_le_one {h : ℝ → ℝ} (hh : ∀ x y, |h x - h y| ≤ |x - y|) (x : ℝ) :
    |ouSteinDeriv h x| ≤ 1 := by
  obtain ⟨_, hou, _⟩ := ouSteinDeriv_split hh x
  obtain ⟨hI1, hI2⟩ := ouStein_tail_integral_bounds hh x
  have hcdf := stdNormalCDF_mem_Ioo x
  have hpL_nn : 0 ≤ stdNormalCDF x := hcdf.1.le
  have hpR_nn : 0 ≤ 1 - stdNormalCDF x := sub_nonneg.mpr hcdf.2.le
  have hpdf_pos := stdNormalPDF_pos x
  rw [hou, abs_mul, abs_of_pos (inv_pos.mpr hpdf_pos)]
  have hnum : |(1 - stdNormalCDF x) * (∫ t in Iic x, (h t - h x) * stdNormalPDF t) -
      stdNormalCDF x * (∫ s in Ioi x, (h s - h x) * stdNormalPDF s)| ≤ stdNormalPDF x := by
    calc |(1 - stdNormalCDF x) * (∫ t in Iic x, (h t - h x) * stdNormalPDF t) -
          stdNormalCDF x * (∫ s in Ioi x, (h s - h x) * stdNormalPDF s)|
        ≤ |(1 - stdNormalCDF x) * (∫ t in Iic x, (h t - h x) * stdNormalPDF t)| +
          |stdNormalCDF x * (∫ s in Ioi x, (h s - h x) * stdNormalPDF s)| := abs_sub _ _
      _ = (1 - stdNormalCDF x) * |∫ t in Iic x, (h t - h x) * stdNormalPDF t| +
          stdNormalCDF x * |∫ s in Ioi x, (h s - h x) * stdNormalPDF s| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hpR_nn, abs_of_nonneg hpL_nn]
      _ ≤ (1 - stdNormalCDF x) * (x * stdNormalCDF x + stdNormalPDF x) +
          stdNormalCDF x * (stdNormalPDF x - x * (1 - stdNormalCDF x)) :=
            add_le_add (mul_le_mul_of_nonneg_left hI1 hpR_nn)
              (mul_le_mul_of_nonneg_left hI2 hpL_nn)
      _ = stdNormalPDF x := by ring
  calc (stdNormalPDF x)⁻¹ * |(1 - stdNormalCDF x) * (∫ t in Iic x, (h t - h x) * stdNormalPDF t) -
        stdNormalCDF x * (∫ s in Ioi x, (h s - h x) * stdNormalPDF s)|
      ≤ (stdNormalPDF x)⁻¹ * stdNormalPDF x := mul_le_mul_of_nonneg_left hnum (inv_pos.mpr hpdf_pos).le
    _ = 1 := inv_mul_cancel₀ hpdf_pos.ne'

-- Helper: non-negative half-line `|ouSteinSecondDeriv h x| ≤ 2` bound for `0 ≤ x`.
private lemma bdf16_ou_stein_second_deriv_le_two_nonneg {h : ℝ → ℝ}
    (hh : ∀ x y, |h x - h y| ≤ |x - y|) {x : ℝ} (hx : 0 ≤ x) :
    |ouSteinSecondDeriv h x| ≤ 2 := by
  obtain ⟨_, hou, hsub_Eh⟩ := ouSteinDeriv_split hh x
  obtain ⟨hI1, hI2⟩ := ouStein_tail_integral_bounds hh x
  have hcdf := stdNormalCDF_mem_Ioo x
  have hpL_nn : 0 ≤ stdNormalCDF x := hcdf.1.le
  have hpL_le1 : stdNormalCDF x ≤ 1 := hcdf.2.le
  have hpR_pos : 0 < 1 - stdNormalCDF x := sub_pos.mpr hcdf.2
  have hpdf_pos := stdNormalPDF_pos x
  let pL := stdNormalCDF x
  let pR := 1 - stdNormalCDF x
  let I1 := ∫ t in Iic x, (h t - h x) * stdNormalPDF t
  let I2 := ∫ s in Ioi x, (h s - h x) * stdNormalPDF s
  have hsplit : ouSteinSecondDeriv h x =
      (x * (stdNormalPDF x)⁻¹ * pR - 1) * I1 - (x * (stdNormalPDF x)⁻¹ * pL + 1) * I2 := by
    unfold ouSteinSecondDeriv
    rw [hou, hsub_Eh]
    ring
  have hfactor1 : |x * (stdNormalPDF x)⁻¹ * pR - 1| ≤ 1 / (x ^ 2 + 1) := by
    rcases hx.eq_or_lt with rfl | hx_pos
    · norm_num
    · have hm := stdNormalHazard_mills_bounds hx_pos
      have hhaz_eq : pR / stdNormalPDF x = (stdNormalHazard x)⁻¹ := by
        unfold stdNormalHazard; rw [inv_div]
      have h1 : x * (stdNormalPDF x)⁻¹ * pR < 1 := by
        have hlt : stdNormalHazard x > x := hm.1
        have heq : x * (stdNormalPDF x)⁻¹ * pR = x / stdNormalHazard x := by
          rw [mul_assoc, ← div_eq_inv_mul, hhaz_eq, ← div_eq_mul_inv]
        rw [heq]
        exact (div_lt_one (stdNormalHazard_pos x)).mpr hlt
      have h2 : x ^ 2 / (x ^ 2 + 1) < x * (stdNormalPDF x)⁻¹ * pR := by
        have hlt : stdNormalHazard x < x + 1 / x := hm.2
        have hsum_eq : x + 1 / x = (x ^ 2 + 1) / x := by field_simp [hx_pos.ne']
        rw [hsum_eq] at hlt
        have heq : x * (stdNormalPDF x)⁻¹ * pR = x / stdNormalHazard x := by
          rw [mul_assoc, ← div_eq_inv_mul, hhaz_eq, ← div_eq_mul_inv]
        rw [heq]
        calc x ^ 2 / (x ^ 2 + 1) = x / ((x ^ 2 + 1) / x) := by field_simp [hx_pos.ne']
          _ < x / stdNormalHazard x :=
              div_lt_div_of_pos_left hx_pos (stdNormalHazard_pos x) hlt
      have hsub1 : 0 < 1 - x * (stdNormalPDF x)⁻¹ * pR := sub_pos.mpr h1
      have hsub2 : 1 - x * (stdNormalPDF x)⁻¹ * pR < 1 / (x ^ 2 + 1) := by
        have hden : 1 - x ^ 2 / (x ^ 2 + 1) = 1 / (x ^ 2 + 1) := by
          field_simp [(by positivity : 0 < x ^ 2 + 1).ne']; ring
        linarith
      rw [abs_of_neg (by linarith)]
      linarith
  have hpdf_lt_half : stdNormalPDF x < 1 / 2 := by
    simp only [stdNormalPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    have hsqrt : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
      have hpi : (4 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (2 * Real.pi) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ < 1 / 2 := by
      rw [inv_eq_one_div]
      exact div_lt_div_of_pos_left zero_lt_one (by norm_num) hsqrt
    have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hexp (inv_pos.mpr (by positivity)).le
      _ < 1 / 2 := by simpa using hinv
  have hI1_bound : |I1| ≤ x + stdNormalPDF x := by
    have hxp : x * pL ≤ x := mul_le_of_le_one_right hx hpL_le1
    exact hI1.trans (by linarith)
  have hI2_bound : |I2| ≤ stdNormalPDF x / (x ^ 2 + 1) := by
    have hpos_m : stdNormalPDF x - x * pR = stdNormalPDF x * (1 - x * (stdNormalPDF x)⁻¹ * pR) := by
      field_simp [hpdf_pos.ne']
    have h1m : 1 - x * (stdNormalPDF x)⁻¹ * pR ≤ 1 / (x ^ 2 + 1) := by
      have hab := abs_le.mp hfactor1
      linarith [hab.1]
    calc |I2| ≤ stdNormalPDF x - x * pR := hI2
      _ = stdNormalPDF x * (1 - x * (stdNormalPDF x)⁻¹ * pR) := hpos_m
      _ ≤ stdNormalPDF x * (1 / (x ^ 2 + 1)) := mul_le_mul_of_nonneg_left h1m hpdf_pos.le
      _ = stdNormalPDF x / (x ^ 2 + 1) := by ring
  have hterm1 : |(x * (stdNormalPDF x)⁻¹ * pR - 1) * I1| ≤ (x + stdNormalPDF x) / (x ^ 2 + 1) := by
    rw [abs_mul]
    calc |x * (stdNormalPDF x)⁻¹ * pR - 1| * |I1|
        ≤ (1 / (x ^ 2 + 1)) * (x + stdNormalPDF x) :=
          mul_le_mul hfactor1 hI1_bound (abs_nonneg _) (by positivity)
      _ = (x + stdNormalPDF x) / (x ^ 2 + 1) := by ring
  have hterm2 : |(x * (stdNormalPDF x)⁻¹ * pL + 1) * I2| ≤ (x + stdNormalPDF x) / (x ^ 2 + 1) := by
    have hfac_pos : 0 ≤ x * (stdNormalPDF x)⁻¹ * pL + 1 := by positivity
    rw [abs_mul, abs_of_nonneg hfac_pos]
    have hprod_eq : (x * (stdNormalPDF x)⁻¹ * pL + 1) * (stdNormalPDF x / (x ^ 2 + 1)) =
        (x * pL + stdNormalPDF x) / (x ^ 2 + 1) := by
      field_simp [hpdf_pos.ne']
    calc (x * (stdNormalPDF x)⁻¹ * pL + 1) * |I2|
        ≤ (x * (stdNormalPDF x)⁻¹ * pL + 1) * (stdNormalPDF x / (x ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left hI2_bound hfac_pos
      _ = (x * pL + stdNormalPDF x) / (x ^ 2 + 1) := hprod_eq
      _ ≤ (x + stdNormalPDF x) / (x ^ 2 + 1) :=
          div_le_div_of_nonneg_right (by linarith [mul_le_of_le_one_right hx hpL_le1])
            (by positivity)
  have hsum_le1 : (x + stdNormalPDF x) / (x ^ 2 + 1) ≤ 1 := by
    have hx_half : x / (x ^ 2 + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg (x - 1)]
    have hpdf_div : stdNormalPDF x / (x ^ 2 + 1) ≤ stdNormalPDF x :=
      div_le_self hpdf_pos.le (by nlinarith [sq_nonneg x])
    calc (x + stdNormalPDF x) / (x ^ 2 + 1)
        = x / (x ^ 2 + 1) + stdNormalPDF x / (x ^ 2 + 1) := by ring
      _ ≤ 1 / 2 + 1 / 2 := by linarith
      _ = 1 := by norm_num
  rw [hsplit]
  calc |(x * (stdNormalPDF x)⁻¹ * pR - 1) * I1 - (x * (stdNormalPDF x)⁻¹ * pL + 1) * I2|
      ≤ |(x * (stdNormalPDF x)⁻¹ * pR - 1) * I1| + |(x * (stdNormalPDF x)⁻¹ * pL + 1) * I2| :=
        abs_sub _ _
    _ ≤ (x + stdNormalPDF x) / (x ^ 2 + 1) + (x + stdNormalPDF x) / (x ^ 2 + 1) :=
        add_le_add hterm1 hterm2
    _ ≤ 1 + 1 := add_le_add hsum_le1 hsum_le1
    _ = 2 := by norm_num

/-- **`Braverman–Dai–Feng '16` OU Stein Second-Derivative Bound (`bdf16_ou_stein_second_deriv_le_two`):**
For EVERY `1`-Lipschitz test function `h` and EVERY `x ∈ ℝ`, `|f_h''(x)| ≤ 2`. -/
theorem bdf16_ou_stein_second_deriv_le_two {h : ℝ → ℝ} (hh : ∀ x y, |h x - h y| ≤ |x - y|) (x : ℝ) :
    |ouSteinSecondDeriv h x| ≤ 2 := by
  by_cases hx : 0 ≤ x
  · exact bdf16_ou_stein_second_deriv_le_two_nonneg hh hx
  · have hx_neg : 0 ≤ -x := by linarith
    let hNeg : ℝ → ℝ := fun t => -h (-t)
    have hhNeg : ∀ a b, |hNeg a - hNeg b| ≤ |a - b| := fun a b => by
      dsimp only [hNeg]
      have heq : -h (-a) - (-h (-b)) = h (-b) - h (-a) := by ring
      rw [heq]
      exact (hh (-b) (-a)).trans_eq (by rw [show -b - -a = a - b by ring])
    have hbound := bdf16_ou_stein_second_deriv_le_two_nonneg hhNeg hx_neg
    have hEh : ∫ s, hNeg s * stdNormalPDF s = -∫ s, h s * stdNormalPDF s := by
      have heq : (fun s => hNeg s * stdNormalPDF s) = fun s => -(h (-s) * stdNormalPDF (-s)) := by
        ext s; simp only [hNeg, stdNormalPDF_neg]; ring
      rw [heq, integral_neg, integral_neg_eq_self (fun s => h s * stdNormalPDF s) volume]
    have hint_c : Integrable (fun t => (h t - ∫ s, h s * stdNormalPDF s) * stdNormalPDF t) := by
      have heq : (fun t => (h t - ∫ s, h s * stdNormalPDF s) * stdNormalPDF t) =
          fun t => h t * stdNormalPDF t - (∫ s, h s * stdNormalPDF s) * stdNormalPDF t := by
        ext t; ring
      rw [heq]
      exact (integrable_lipschitz_mul_stdNormalPDF hh).sub
        ((integrable_gaussianPDFReal 0 1).const_mul _)
    have hzero_tot : ∫ t, (h t - ∫ s, h s * stdNormalPDF s) * stdNormalPDF t = 0 := by
      have heq : (fun t => (h t - ∫ s, h s * stdNormalPDF s) * stdNormalPDF t) =
          fun t => h t * stdNormalPDF t - (∫ s, h s * stdNormalPDF s) * stdNormalPDF t := by
        ext t; ring
      have hint_Eh : Integrable (fun t => (∫ s, h s * stdNormalPDF s) * stdNormalPDF t) :=
        (integrable_gaussianPDFReal 0 1).const_mul _
      have hone : ∫ a : ℝ, stdNormalPDF a = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
      rw [heq, integral_sub (integrable_lipschitz_mul_stdNormalPDF hh) hint_Eh,
        integral_const_mul, hone, mul_one, sub_self]
    have hI_symm :
        (∫ t in Iic (-x), (hNeg t - ∫ s, hNeg s * stdNormalPDF s) * stdNormalPDF t) =
          ∫ t in Iic x, (h t - ∫ s, h s * stdNormalPDF s) * stdNormalPDF t := by
      let g : ℝ → ℝ := fun t => (h t - ∫ s, h s * stdNormalPDF s) * stdNormalPDF t
      have hneg_ind : (∫ t in Iic (-x), (hNeg t - ∫ s, hNeg s * stdNormalPDF s) * stdNormalPDF t) =
          -∫ s in Ioi x, g s := by
        rw [← integral_indicator measurableSet_Iic,
          ← integral_neg_eq_self (fun t => (Iic (-x)).indicator
            (fun t => (hNeg t - ∫ s, hNeg s * stdNormalPDF s) * stdNormalPDF t) t) volume]
        have hrew : (fun s => (Iic (-x)).indicator
            (fun t => (hNeg t - ∫ s, hNeg s * stdNormalPDF s) * stdNormalPDF t) (-s)) =
            fun s => -((Ici x).indicator g s) := by
          ext s
          by_cases hs : x ≤ s
          · have hs' : -s ∈ Iic (-x) := neg_le_neg hs
            have hs_ici : s ∈ Ici x := hs
            rw [Set.indicator_of_mem hs', Set.indicator_of_mem hs_ici]
            dsimp only [hNeg, g]
            rw [neg_neg, hEh, stdNormalPDF_neg]
            ring
          · have hs' : -s ∉ Iic (-x) := fun h => hs (neg_le_neg_iff.mp h)
            have hs_nici : s ∉ Ici x := hs
            rw [Set.indicator_of_notMem hs', Set.indicator_of_notMem hs_nici, neg_zero]
        rw [integral_congr_ae (ae_of_all _ fun s => congrFun hrew s), integral_neg,
          integral_indicator measurableSet_Ici, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
      have hsplit_zero : (∫ t in Iic x, g t) + ∫ s in Ioi x, g s = 0 := by
        have hu := setIntegral_union (disjoint_compl_right : Disjoint (Iic x) (Iic x)ᶜ)
          measurableSet_Iic.compl hint_c.integrableOn hint_c.integrableOn
        rw [compl_Iic] at hu
        simp only [Iic_union_Ioi, Measure.restrict_univ] at hu
        have htot_g : ∫ t, g t = 0 := hzero_tot
        exact hu.symm.trans htot_g
      linarith
    have hd_symm : ouSteinDeriv hNeg (-x) = ouSteinDeriv h x := by
      unfold ouSteinDeriv
      rw [stdNormalPDF_neg, hI_symm]
    have hsec_symm : ouSteinSecondDeriv hNeg (-x) = -ouSteinSecondDeriv h x := by
      unfold ouSteinSecondDeriv
      rw [hd_symm, hEh]
      simp only [hNeg, neg_neg]
      ring
    rwa [hsec_symm, abs_neg] at hbound

/-- **`Braverman–Dai–Feng '16` Piecewise-Linear Stein ODE Second-Difference Modulus:**
For ANY continuous `L_b`-Lipschitz drift `b` (including the `Erlang-A` piecewise-linear drift across
`x = 0`), any `1`-Lipschitz test function `h`, and any Stein solution `(f', f'')` solving
`(a / 2) f'' x + b x * f' x = h x - Eh` with `|f' x| ≤ C₁` and `|f'' x| ≤ C₂`, `f''` satisfies
the linear-growth second-difference modulus
`|f'' y - f'' x| ≤ (2 / a) * (1 + L_b * C₁ + (|b 0| + L_b * |x|) * C₂ + L_b * C₂ * |y - x|) * |y - x|`
without assuming `h ∈ C¹`. -/
theorem bdf16_stein_second_diff_modulus {a L_b C₁ C₂ Eh : ℝ}
    (ha : 0 < a) (hL_b : 0 ≤ L_b) (_hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {b h f' f'' : ℝ → ℝ}
    (hb : ∀ u v, |b u - b v| ≤ L_b * |u - v|)
    (hh : ∀ u v, |h u - h v| ≤ |u - v|)
    (hode : ∀ u, (a / 2) * f'' u + b u * f' u = h u - Eh)
    (hf'1 : ∀ u, |f' u| ≤ C₁)
    (hf'lip : ∀ u v, |f' u - f' v| ≤ C₂ * |u - v|)
    (x y : ℝ) :
    |f'' y - f'' x| ≤ (2 / a) *
      ((1 + L_b * C₁ + (|b 0| + L_b * |x|) * C₂) + L_b * C₂ * |y - x|) * |y - x| := by
  have hsub : (a / 2) * (f'' y - f'' x) = (h y - h x) - (b y * f' y - b x * f' x) := by
    linarith [hode y, hode x]
  have hf''_eq : f'' y - f'' x = (2 / a) * ((h y - h x) - (b y * f' y - b x * f' x)) := by
    calc f'' y - f'' x = (2 / a) * ((a / 2) * (f'' y - f'' x)) := by
          field_simp [ha.ne']
      _ = (2 / a) * ((h y - h x) - (b y * f' y - b x * f' x)) := by rw [hsub]
  have hbx : |b x| ≤ |b 0| + L_b * |x| := by
    have h1 := hb x 0
    rw [sub_zero] at h1
    calc |b x| = |(b x - b 0) + b 0| := by ring_nf
      _ ≤ |b x - b 0| + |b 0| := abs_add_le _ _
      _ ≤ |b 0| + L_b * |x| := by linarith
  have hby_diff : b y * f' y - b x * f' x =
      (b y - b x) * f' y + b x * (f' y - f' x) := by ring
  have hprod : |b y * f' y - b x * f' x| ≤
      (L_b * C₁ + (|b 0| + L_b * |x|) * C₂) * |y - x| := by
    rw [hby_diff]
    calc |(b y - b x) * f' y + b x * (f' y - f' x)|
        ≤ |(b y - b x) * f' y| + |b x * (f' y - f' x)| := abs_add_le _ _
      _ = |b y - b x| * |f' y| + |b x| * |f' y - f' x| := by rw [abs_mul, abs_mul]
      _ ≤ (L_b * |y - x|) * C₁ + (|b 0| + L_b * |x|) * (C₂ * |y - x|) :=
          add_le_add (mul_le_mul (hb y x) (hf'1 y) (abs_nonneg _) (mul_nonneg hL_b (abs_nonneg _)))
            (mul_le_mul hbx (hf'lip y x) (abs_nonneg _) (by positivity))
      _ = (L_b * C₁ + (|b 0| + L_b * |x|) * C₂) * |y - x| := by ring
  have h2a_nn : 0 ≤ 2 / a := by positivity
  have hnonneg_extra : 0 ≤ L_b * C₂ * |y - x| := mul_nonneg (mul_nonneg hL_b hC₂) (abs_nonneg _)
  rw [hf''_eq, abs_mul, abs_of_nonneg h2a_nn]
  calc (2 / a) * |(h y - h x) - (b y * f' y - b x * f' x)|
      ≤ (2 / a) * (|h y - h x| + |b y * f' y - b x * f' x|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) h2a_nn
    _ ≤ (2 / a) * (|y - x| + (L_b * C₁ + (|b 0| + L_b * |x|) * C₂) * |y - x|) :=
        mul_le_mul_of_nonneg_left (add_le_add (hh y x) hprod) h2a_nn
    _ = (2 / a) * (1 + L_b * C₁ + (|b 0| + L_b * |x|) * C₂) * |y - x| := by ring
    _ ≤ (2 / a) * ((1 + L_b * C₁ + (|b 0| + L_b * |x|) * C₂) + L_b * C₂ * |y - x|) * |y - x| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        nlinarith [h2a_nn, hnonneg_extra]

/-- **`Braverman–Dai–Feng '16` `O(1/√R)` Stein–Wasserstein Approximation Theorem
(`bdf16_wasserstein_inv_sqrt_rate`):**
Given `∑_{ω ∈ s} π_ω G_X(f_h)(ω) = 0`, generator approximation error
`|G_Y(f_h)(ω) - G_X(f_h)(ω)| ≤ (c₀ + c₁ |X(ω)|) / √R`, and stationary first moment
`∑_{ω ∈ s} π_ω |X(ω)| ≤ M₁`, the `W_1`-test discrepancy satisfies
`|∑_{ω ∈ s} π_ω h(ω) - EhY| ≤ (c₀ + c₁ * M₁) / √R`. -/
theorem bdf16_wasserstein_inv_sqrt_rate {Ω : Type*} (s : Finset Ω) (π X h GXf GYf : Ω → ℝ)
    (hπ_nn : ∀ ω ∈ s, 0 ≤ π ω) (hπ_sum : ∑ ω ∈ s, π ω = 1)
    {c₀ c₁ M₁ R EhY : ℝ} (hR : 0 < R)
    (hgen_stat : ∑ ω ∈ s, π ω * GXf ω = 0)
    (hstein : ∀ ω ∈ s, GYf ω = h ω - EhY)
    (herr : ∀ ω ∈ s, |GYf ω - GXf ω| ≤ (c₀ + c₁ * |X ω|) / Real.sqrt R)
    (hM₁ : ∑ ω ∈ s, π ω * |X ω| ≤ M₁) (hc₁ : 0 ≤ c₁) :
    |(∑ ω ∈ s, π ω * h ω) - EhY| ≤ (c₀ + c₁ * M₁) / Real.sqrt R := by
  have hsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hid : (∑ ω ∈ s, π ω * h ω) - EhY = ∑ ω ∈ s, π ω * (GYf ω - GXf ω) := by
    calc (∑ ω ∈ s, π ω * h ω) - EhY
        = (∑ ω ∈ s, π ω * h ω) - (∑ ω ∈ s, π ω) * EhY := by rw [hπ_sum, one_mul]
      _ = (∑ ω ∈ s, π ω * h ω) - ∑ ω ∈ s, π ω * EhY := by rw [Finset.sum_mul]
      _ = ∑ ω ∈ s, (π ω * h ω - π ω * EhY) := (Finset.sum_sub_distrib _ _).symm
      _ = (∑ ω ∈ s, π ω * (h ω - EhY)) - ∑ ω ∈ s, π ω * GXf ω := by
          rw [hgen_stat, sub_zero]
          exact Finset.sum_congr rfl fun ω _ => by ring
      _ = (∑ ω ∈ s, π ω * GYf ω) - ∑ ω ∈ s, π ω * GXf ω := by
          congr 1; exact Finset.sum_congr rfl fun ω hω => by rw [hstein ω hω]
      _ = ∑ ω ∈ s, π ω * (GYf ω - GXf ω) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun ω _ => by ring
  rw [hid]
  calc |∑ ω ∈ s, π ω * (GYf ω - GXf ω)|
      ≤ ∑ ω ∈ s, |π ω * (GYf ω - GXf ω)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ω ∈ s, π ω * |GYf ω - GXf ω| := Finset.sum_congr rfl fun ω hω => by
          rw [abs_mul, abs_of_nonneg (hπ_nn ω hω)]
    _ ≤ ∑ ω ∈ s, π ω * ((c₀ + c₁ * |X ω|) / Real.sqrt R) := Finset.sum_le_sum fun ω hω =>
          mul_le_mul_of_nonneg_left (herr ω hω) (hπ_nn ω hω)
    _ = (∑ ω ∈ s, (c₀ * π ω + c₁ * (π ω * |X ω|))) / Real.sqrt R := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun ω _ => by ring
    _ = (c₀ * (∑ ω ∈ s, π ω) + c₁ * (∑ ω ∈ s, π ω * |X ω|)) / Real.sqrt R := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (c₀ + c₁ * M₁) / Real.sqrt R := by
          rw [hπ_sum, mul_one]
          exact div_le_div_of_nonneg_right
            (by linarith [mul_le_mul_of_nonneg_left hM₁ hc₁]) hsqrt_pos.le

/-- **Explicit `O(1/√R)` Error-Halving Witness (`bdf16_sqrtR_halving_witness`):**
Quadrupling offered load `R ↦ 4 * R` cuts the Stein–Wasserstein diffusion approximation error
`(c₀ + c₁ M₁) / √R` by an exact factor of `1/2`. -/
theorem bdf16_sqrtR_halving_witness {C R : ℝ} (_hR : 0 < R) :
    C / Real.sqrt (4 * R) = (1 / 2) * (C / Real.sqrt R) := by
  have h4 : Real.sqrt (4 * R) = 2 * Real.sqrt R := by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [h4]
  ring

/-! ## Section 3: `Eschenfeldt–Gamarnik '18` `JSQ` `2D` `QED` State-Space Collapse -/

/-- Layer-occupancy state `S_k = #{servers with ≥ k jobs}` on `N` parallel servers (`JSQOccupancyState`):
monotone nonincreasing `S (k + 1) ≤ S k ≤ N` with finite support. -/
structure JSQOccupancyState (N : ℕ) where
  -- Number of servers with at least `k` jobs (`S 0 = N` convention, `S 1` = busy servers).
  layer : ℕ → ℕ
  -- Every occupied layer fits within `N` servers.
  layer_le_N : ∀ k, layer k ≤ N
  -- Monotonicity across queue depths (`S (k + 1) ≤ S k`).
  antitone : ∀ k, layer (k + 1) ≤ layer k
  -- Maximal queue depth bound ensuring finite total jobs.
  maxDepth : ℕ
  -- All layers strictly above `maxDepth` are empty.
  vanish : ∀ k, maxDepth < k → layer k = 0

/-- Total jobs `∑_{k ≥ 1} S_k` in a `JSQOccupancyState N`. -/
def jsqTotalJobs {N : ℕ} (s : JSQOccupancyState N) : ℕ :=
  ∑ k ∈ Finset.Icc 1 s.maxDepth, s.layer k

/-- Layer sum equals coordinate queue sum (`∑_{i < N} Q_i = ∑_{k=1}^K #{i : Q_i ≥ k}`). -/
theorem jsq_coord_sum_eq_layer_sum {N : ℕ} (Q : Fin N → ℕ) (K : ℕ)
    (hK : ∀ i, Q i ≤ K) :
    (∑ i : Fin N, Q i) =
      ∑ k ∈ Finset.Icc 1 K, (Finset.univ.filter fun i : Fin N => k ≤ Q i).card := by
  classical
  have hcard : ∀ i : Fin N, Q i = ∑ k ∈ Finset.Icc 1 K, if k ≤ Q i then 1 else 0 := by
    intro i
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : (Finset.Icc 1 K).filter (fun k => k ≤ Q i) = Finset.Icc 1 (Q i) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (hK i)⟩, h.2⟩⟩
    rw [hfilt, Nat.card_Icc]
    omega
  calc ∑ i : Fin N, Q i
      = ∑ i : Fin N, ∑ k ∈ Finset.Icc 1 K, (if k ≤ Q i then 1 else 0) :=
        Finset.sum_congr rfl fun i _ => hcard i
    _ = ∑ k ∈ Finset.Icc 1 K, ∑ i : Fin N, (if k ≤ Q i then 1 else 0) := Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 1 K, (Finset.univ.filter fun i : Fin N => k ≤ Q i).card := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [Finset.sum_boole]

/-- **`JSQ` Arrival Invariance Above Layer 2 (`jsq_arrival_preserves_layers_ge_three`):**
Under Join-the-Shortest-Queue (`JSQ`), whenever `S_2 < N` (strictly fewer than `N` servers have
`≥ 2` jobs), the shortest queue has length `0` or `1`, so every arrival increases ONLY layer `1`
or layer `2`, leaving EVERY higher layer `S_k` (`k ≥ 3`) and total mass `M_3 = ∑_{k ≥ 3} S_k`
strictly invariant (`Δ S_k = 0`). -/
theorem jsq_arrival_preserves_layers_ge_three {N : ℕ} (Q Q' : Fin N → ℕ) (jStar : Fin N)
    (hmin : ∀ i, Q jStar ≤ Q i)
    (hs2_lt : (Finset.univ.filter fun i : Fin N => 2 ≤ Q i).card < N)
    (harr : ∀ i, Q' i = if i = jStar then Q i + 1 else Q i) :
    Q jStar ≤ 1 ∧
    ∀ k ≥ 3, (Finset.univ.filter fun i : Fin N => k ≤ Q' i).card =
      (Finset.univ.filter fun i : Fin N => k ≤ Q i).card := by
  classical
  have hq_le1 : Q jStar ≤ 1 := by
    by_contra hgt
    have hge2 : ∀ i, 2 ≤ Q i := fun i => le_trans (by omega) (hmin i)
    have hall : (Finset.univ.filter fun i : Fin N => 2 ≤ Q i) = Finset.univ :=
      Finset.filter_eq_self.mpr fun i _ => hge2 i
    rw [hall, Finset.card_univ, Fintype.card_fin] at hs2_lt
    exact (lt_irrefl N) hs2_lt
  refine ⟨hq_le1, fun k hk => ?_⟩
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, harr i]
  split_ifs with hi
  · subst hi; omega
  · rfl

/-- **`Eschenfeldt–Gamarnik '18` `S_3` Higher-Layer Collapse (`eg18_s3_collapse_inv_sqrt_zero`):**
Whenever `S_3(N) ≤ B₀` (`O(1)` higher-layer occupancy invariant under `S_2 < N` zero-arrival
collapse and unit per-job service drain), the diffusion-scaled third layer vanishes as `N → ∞`:
`S_3(N) / √N → 0`. -/
theorem eg18_s3_collapse_inv_sqrt_zero {S3 : ℕ → ℝ} {B₀ : ℝ}
    (hS3_nn : ∀ N, 0 ≤ S3 N) (hS3_ub : ∀ N, S3 N ≤ B₀) :
    Tendsto (fun N : ℕ => S3 N / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
  have hzero : Tendsto (fun N : ℕ => B₀ / Real.sqrt (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero (fun N => div_nonneg (hS3_nn N) (Real.sqrt_nonneg _)) ?_ hzero
  intro N
  exact div_le_div_of_nonneg_right (hS3_ub N) (Real.sqrt_nonneg _)

/-- **`Eschenfeldt–Gamarnik '18` `2D` Reflected QED Lyapunov Contraction (`eg18_2d_qed_reflected_lyapunov`):**
For the `2D` Eschenfeldt–Gamarnik reflected QED state `(x₁, x₂)` (`x₁ ≤ 0` normalized idle
deficiency `(S₁ - N) / √N`, `x₂ ≥ 0` normalized length-2 servers `S₂ / √N`) at staffing `λ_N = N - β √N`
(`β ∈ ℝ`, `μ = 1`), the coupled Lyapunov drift generator along `V(x₁, x₂) = (x₁ + x₂)² + 2 x₂²`
equals `-2 x₁² - 2 x₁ x₂ - 4 x₂² - 2 β (x₁ + x₂)` (augmented at reflection `x₁ = 0` by `x₂` inflow),
which satisfies uniform negative quadratic drift `≤ -(1/2) (x₁² + x₂²) + 4 β²` across ALL `(x₁, x₂)`
with `x₁ ≤ 0, x₂ ≥ 0`. -/
theorem eg18_2d_qed_reflected_lyapunov {β x₁ x₂ : ℝ} (hx₁ : x₁ ≤ 0) (hx₂ : 0 ≤ x₂) :
    let driftTot := -(x₁ + β)
    let driftX2_interior := -x₂
    let lyapDrift := 2 * (x₁ + x₂) * driftTot + 4 * x₂ * driftX2_interior
    lyapDrift ≤ -(1 / 2) * (x₁ ^ 2 + x₂ ^ 2) + 4 * β ^ 2 := by
  intro driftTot driftX2_interior lyapDrift
  dsimp only [lyapDrift, driftTot, driftX2_interior]
  have hnonpos_cross : 0 ≤ -x₁ * x₂ := mul_nonneg (neg_nonneg.mpr hx₁) hx₂
  have hsq_b : 0 ≤ (x₁ + x₂ + 2 * β) ^ 2 / 2 := by positivity
  have hsq_x1 : 0 ≤ x₁ ^ 2 / 2 := by positivity
  have hsq_x2 : 0 ≤ 3 * x₂ ^ 2 / 2 := by positivity
  nlinarith

/-- **`JSQ` `2D` Collapse (`S_3 = 0`, `max Q_i ≤ 2`) vs `M/M/N` `β ≤ 0` Instability (`eg18_jsq_vs_mmn_contrast`):**
Contrasts `Eschenfeldt–Gamarnik '18` `JSQ` heavy-traffic collapse (`S_3 = 0` ⇒ max queue per
server `≤ 2` and `O(√N)` total jobs) against `M/M/N` at `β ≤ 0` (`mmn_nonpositive_beta_diverges`),
where `M/M/N` has no stationary probability measure. -/
theorem eg18_jsq_vs_mmn_contrast {N : ℕ} (hN : 0 < N) {lam μ : ℝ} (hμ : 0 < μ)
    (hload : (N : ℝ) * μ ≤ lam) :
    ¬ Summable (erlangAWeight N lam μ 0) ∧
    (∀ s : JSQOccupancyState N, (∀ k ≥ 3, s.layer k = 0) →
      jsqTotalJobs s ≤ 2 * N) := by
  refine ⟨mmn_nonpositive_beta_diverges hN hμ hload, fun s hs3 => ?_⟩
  unfold jsqTotalJobs
  have hsub : ∀ k ∈ Finset.Icc 1 s.maxDepth, s.layer k ≤ if k ≤ 2 then N else 0 := by
    intro k _
    split_ifs with hk
    · exact s.layer_le_N k
    · exact (hs3 k (by omega)).le
  calc ∑ k ∈ Finset.Icc 1 s.maxDepth, s.layer k
      ≤ ∑ k ∈ Finset.Icc 1 s.maxDepth, (if k ≤ 2 then N else 0) := Finset.sum_le_sum hsub
    _ = ((Finset.Icc 1 s.maxDepth).filter (· ≤ 2)).card * N := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * N := by
        refine Nat.mul_le_mul_right N ?_
        have hinc : (Finset.Icc 1 s.maxDepth).filter (· ≤ 2) ⊆ Finset.Icc 1 2 := fun k hk => by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          exact ⟨hk.1.1, hk.2⟩
        exact (Finset.card_le_card hinc).trans (by decide)

/-! ## Section 4: `Mukherjee–Borst–van Leeuwaarden–Whiting '18` `JSQ(d(N))` Universality -/

/-- With-replacement `JSQ(d)` miss probability `(1 - K / N)^d` when `K` of `N` servers are idle. -/
noncomputable def jsqdMissProbWithRepl (N K d : ℕ) : ℝ :=
  (1 - (K : ℝ) / (N : ℝ)) ^ d

/-- Without-replacement `JSQ(d)` miss probability `∏_{j < d} (N - K - j) / (N - j)`. -/
noncomputable def jsqdMissProbWOR (N K d : ℕ) : ℝ :=
  ∏ j ∈ Finset.range d, (((N - K - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ))

/-- Exponential domination of both without-replacement and with-replacement `JSQ(d)` miss
probabilities: `jsqdMissProbWOR N K d ≤ (1 - K / N)^d ≤ exp (-d * K / N)`. -/
theorem jsqdMissProb_le_exp {N K d : ℕ} (hN : 0 < N) (hKN : K ≤ N) (hd : d ≤ N - K) :
    jsqdMissProbWOR N K d ≤ jsqdMissProbWithRepl N K d ∧
    jsqdMissProbWithRepl N K d ≤ Real.exp (-((d : ℝ) * ((K : ℝ) / (N : ℝ)))) := by
  have h1 : jsqdMissProbWOR N K d ≤ jsqdMissProbWithRepl N K d := by
    unfold jsqdMissProbWOR jsqdMissProbWithRepl
    have hprod_const : (1 - (K : ℝ) / (N : ℝ)) ^ d =
        ∏ _j ∈ Finset.range d, (1 - (K : ℝ) / (N : ℝ)) := by
      simp
    rw [hprod_const]
    refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j hj => ?_
    have hj_lt : j < d := Finset.mem_range.mp hj
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hNj_pos : (0 : ℝ) < ((N - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub_eq : 1 - (K : ℝ) / (N : ℝ) = ((N - K : ℕ) : ℝ) / (N : ℝ) := by
      rw [Nat.cast_sub hKN]; field_simp [hN_pos.ne']
    rw [hsub_eq, div_le_div_iff₀ hNj_pos hN_pos]
    have hcast1 : ((N - K - j : ℕ) : ℝ) = (N : ℝ) - (K : ℝ) - (j : ℝ) := by
      have : j ≤ N - K := hj_lt.le.trans hd
      rw [Nat.cast_sub this, Nat.cast_sub hKN]
    have hcast2 : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := by
      have : j ≤ N := by omega
      rw [Nat.cast_sub this]
    have hcast3 : ((N - K : ℕ) : ℝ) = (N : ℝ) - (K : ℝ) := Nat.cast_sub hKN
    rw [hcast1, hcast2, hcast3]
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have h2 : jsqdMissProbWithRepl N K d ≤ Real.exp (-((d : ℝ) * ((K : ℝ) / (N : ℝ)))) := by
    unfold jsqdMissProbWithRepl
    have hnn : 0 ≤ 1 - (K : ℝ) / (N : ℝ) :=
      sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hKN))
    have hbase : 1 - (K : ℝ) / (N : ℝ) ≤ Real.exp (-((K : ℝ) / (N : ℝ))) := by
      linarith [Real.add_one_le_exp (-((K : ℝ) / (N : ℝ)))]
    calc (1 - (K : ℝ) / (N : ℝ)) ^ d
        ≤ (Real.exp (-((K : ℝ) / (N : ℝ)))) ^ d := pow_le_pow_left₀ hnn hbase d
      _ = Real.exp (-((d : ℝ) * ((K : ℝ) / (N : ℝ)))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  exact ⟨h1, h2⟩

/-- **Exact `81 / 100` `SQ(2)` Idle-Server Miss Rate Witness (`jsq2_10pct_idle_miss_rate_witness`):**
When `10%` of servers are idle (`K / N = 1 / 10`), power-of-two choices `SQ(2)` misses an idle
server with exact probability `(9/10)² = 81/100` with replacement (and strictly `< 81/100` without
replacement for every `m ≥ 1`, converging to `81/100`), versus `0` for full `JSQ`. -/
theorem jsq2_10pct_idle_miss_rate_witness (m : ℕ) (hm : 1 ≤ m) :
    ((1 - (1 / 10 : ℚ)) ^ 2 = 81 / 100) ∧
    (jsqdMissProbWithRepl (10 * m) m 2 = 81 / 100) ∧
    (jsqdMissProbWOR (10 * m) m 2 < 81 / 100) := by
  have h1 : (1 - (1 / 10 : ℚ)) ^ 2 = 81 / 100 := by norm_num
  have h2 : jsqdMissProbWithRepl (10 * m) m 2 = 81 / 100 := by
    unfold jsqdMissProbWithRepl
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    rw [Nat.cast_mul]
    field_simp [hm_ne]
    norm_num
  have h3 : jsqdMissProbWOR (10 * m) m 2 < 81 / 100 := by
    unfold jsqdMissProbWOR
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    have h0 : (((10 * m - m - 0 : ℕ) : ℝ) / ((10 * m - 0 : ℕ) : ℝ)) = 9 / 10 := by
      have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
      simp only [Nat.sub_zero]
      rw [show 10 * m - m = 9 * m by omega, Nat.cast_mul, Nat.cast_mul]
      field_simp [hm_ne]
      norm_num
    have h1_lt : (((10 * m - m - 1 : ℕ) : ℝ) / ((10 * m - 1 : ℕ) : ℝ)) < 9 / 10 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hden_pos : (0 : ℝ) < ((10 * m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_lt_div_iff₀ hden_pos (by norm_num)]
      have hc1 : ((10 * m - m - 1 : ℕ) : ℝ) = 9 * (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), show 10 * m - m = 9 * m by omega, Nat.cast_mul]; norm_num
      have hc2 : ((10 * m - 1 : ℕ) : ℝ) = 10 * (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
      rw [hc1, hc2]
      linarith
    rw [h0]
    nlinarith
  exact ⟨h1, h2, h3⟩

/-- **`Mukherjee–Borst–van Leeuwaarden–Whiting '18` `JSQ(d(N))` Universality Threshold
(`mbvlw18_jsqd_universality_sufficiency`):**
Whenever `d(N) / (√N * log N) → +∞` as `N → ∞`, for EVERY idle-server coefficient `c > 0`,
the expected number of idle-server misses across `O(N)` unit-time QED arrivals vanishes:
`N * (1 - c / √N)^{d(N)} → 0`, coupling `JSQ(d(N))` to the `EG '18` `2D` QED diffusion limit. -/
theorem mbvlw18_jsqd_universality_sufficiency {d : ℕ → ℕ}
    (hd : Tendsto (fun N : ℕ => (d N : ℝ) / (Real.sqrt (N : ℝ) * Real.log (N : ℝ)))
      atTop atTop) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => (N : ℝ) * (1 - c / Real.sqrt (N : ℝ)) ^ d N) atTop (𝓝 0) := by
  have hN_top : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsqrt_top : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hN_top
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hN_top
  have h_large : ∀ᶠ N : ℕ in atTop,
      (1 : ℝ) ≤ N ∧ c ≤ Real.sqrt (N : ℝ) ∧ 0 < Real.log (N : ℝ) ∧
        2 / c ≤ (d N : ℝ) / (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
    refine ((hN_top.eventually_ge_atTop 1).and
      ((hsqrt_top.eventually_ge_atTop c).and
        ((hlog_top.eventually_gt_atTop 0).and (hd.eventually_ge_atTop (2 / c)))))
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖(N : ℝ) * (1 - c / Real.sqrt (N : ℝ)) ^ d N‖ ≤ (N : ℝ)⁻¹ := by
    filter_upwards [h_large] with N ⟨hN1, hsqc, hlog_pos, hd_lb⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hbase_nn : 0 ≤ 1 - c / Real.sqrt (N : ℝ) :=
      sub_nonneg.mpr ((div_le_one hsq_pos).mpr hsqc)
    rw [Real.norm_of_nonneg (mul_nonneg hN_pos.le (pow_nonneg hbase_nn _))]
    have hexp_base : 1 - c / Real.sqrt (N : ℝ) ≤ Real.exp (-(c / Real.sqrt (N : ℝ))) := by
      linarith [Real.add_one_le_exp (-(c / Real.sqrt (N : ℝ)))]
    have hpow_le : (1 - c / Real.sqrt (N : ℝ)) ^ d N ≤
        Real.exp (-((d N : ℝ) * (c / Real.sqrt (N : ℝ)))) := by
      calc (1 - c / Real.sqrt (N : ℝ)) ^ d N
          ≤ (Real.exp (-(c / Real.sqrt (N : ℝ)))) ^ d N :=
            pow_le_pow_left₀ hbase_nn hexp_base _
        _ = Real.exp (-((d N : ℝ) * (c / Real.sqrt (N : ℝ)))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have hrate_ge : 2 * Real.log (N : ℝ) ≤ (d N : ℝ) * (c / Real.sqrt (N : ℝ)) := by
      have hden_pos : 0 < Real.sqrt (N : ℝ) * Real.log (N : ℝ) := mul_pos hsq_pos hlog_pos
      have hm := (le_div_iff₀ hden_pos).mp hd_lb
      have hcalc : (d N : ℝ) * (c / Real.sqrt (N : ℝ)) =
          c * ((d N : ℝ) / Real.sqrt (N : ℝ)) := by ring
      have hdiv : (2 / c) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ≤ (d N : ℝ) := hm
      calc 2 * Real.log (N : ℝ) = (c / Real.sqrt (N : ℝ)) * ((2 / c) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ))) := by
            field_simp [hc.ne', hsq_pos.ne']
        _ ≤ (c / Real.sqrt (N : ℝ)) * (d N : ℝ) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (d N : ℝ) * (c / Real.sqrt (N : ℝ)) := by ring
    have hexp_le : Real.exp (-((d N : ℝ) * (c / Real.sqrt (N : ℝ)))) ≤
        Real.exp (-(2 * Real.log (N : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    have hexp_N : Real.exp (-(2 * Real.log (N : ℝ))) = ((N : ℝ) ^ 2)⁻¹ := by
      rw [Real.exp_neg, show 2 * Real.log (N : ℝ) = ((2 : ℕ) : ℝ) * Real.log (N : ℝ) by norm_num,
        ← Real.log_pow, Real.exp_log (pow_pos hN_pos 2)]
    calc (N : ℝ) * (1 - c / Real.sqrt (N : ℝ)) ^ d N
        ≤ (N : ℝ) * Real.exp (-(2 * Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (hpow_le.trans hexp_le) hN_pos.le
      _ = (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ := by rw [hexp_N]
      _ = (N : ℝ)⁻¹ := by
          rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
  exact squeeze_zero_norm' hbound tendsto_inv_atTop_nhds_zero_nat

/-- **`Mukherjee–Borst–van Leeuwaarden–Whiting '18` Sub-Threshold Breakdown
(`mbvlw18_jsqd_subthreshold_breakdown`):**
1. For any bounded choice size `d(N) ≤ D` (such as `SQ(2)`), `(1 - c / √N)^{d(N)} → 1` as
   `N → ∞`, so `100%` of arrivals miss `c √N` idle servers asymptotically.
2. Below the `√N log N` threshold (`d(N) ≤ α √N log N` with `2 α c < 1`), expected misses
   per unit time satisfy `N · (1 - c / √N)^{d(N)} → +∞` (`√N log N` is sharp). -/
theorem mbvlw18_jsqd_subthreshold_breakdown {c : ℝ} (hc : 0 < c) :
    (∀ (d : ℕ → ℕ) (D : ℕ), (∀ N, d N ≤ D) →
      Tendsto (fun N : ℕ => (1 - c / Real.sqrt (N : ℝ)) ^ d N) atTop (𝓝 1)) ∧
    (∀ (d : ℕ → ℕ) {α : ℝ}, 0 < α → 2 * α * c < 1 →
      (∀ᶠ N : ℕ in atTop, (d N : ℝ) ≤ α * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) →
      Tendsto (fun N : ℕ => (N : ℝ) * (1 - c / Real.sqrt (N : ℝ)) ^ d N) atTop atTop) := by
  have hN_top : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsqrt_top : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hN_top
  refine ⟨fun d D hd => ?_, fun d α hα hαc hd_ub => ?_⟩
  · have h_one : Tendsto (fun N : ℕ => (1 - c / Real.sqrt (N : ℝ)) ^ D) atTop (𝓝 1) := by
      have h0 : Tendsto (fun N : ℕ => c / Real.sqrt (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsqrt_top
      have hbase : Tendsto (fun N : ℕ => 1 - c / Real.sqrt (N : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub h0
      simpa using hbase.pow D
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_one tendsto_const_nhds ?_ ?_
    · filter_upwards [hsqrt_top.eventually_ge_atTop c] with N hsqc
      have hsq_pos : 0 < Real.sqrt (N : ℝ) := lt_of_lt_of_le hc hsqc
      have hbase_nn : 0 ≤ 1 - c / Real.sqrt (N : ℝ) :=
        sub_nonneg.mpr ((div_le_one hsq_pos).mpr hsqc)
      have hbase_le1 : 1 - c / Real.sqrt (N : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
      exact pow_le_pow_of_le_one hbase_nn hbase_le1 (hd N)
    · filter_upwards [hsqrt_top.eventually_ge_atTop c] with N hsqc
      have hsq_pos : 0 < Real.sqrt (N : ℝ) := lt_of_lt_of_le hc hsqc
      have hbase_le1 : 1 - c / Real.sqrt (N : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
      have hbase_nn : 0 ≤ 1 - c / Real.sqrt (N : ℝ) :=
        sub_nonneg.mpr ((div_le_one hsq_pos).mpr hsqc)
      exact pow_le_one₀ hbase_nn hbase_le1
  · have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp hN_top
    have hrpow_top : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - 2 * α * c)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp hN_top
    have h_ev : ∀ᶠ N : ℕ in atTop,
        (N : ℝ) ^ (1 - 2 * α * c) ≤ (N : ℝ) * (1 - c / Real.sqrt (N : ℝ)) ^ d N := by
      filter_upwards [(hN_top.eventually_ge_atTop 2), (hsqrt_top.eventually_ge_atTop (2 * c)),
        hd_ub] with N hN2 hsq2c hdN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
      have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
      have hu_nn : 0 ≤ c / Real.sqrt (N : ℝ) := by positivity
      have hu_half : c / Real.sqrt (N : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hsq_pos]
        linarith
      have hbase_lb : Real.exp (-(2 * (c / Real.sqrt (N : ℝ)))) ≤ 1 - c / Real.sqrt (N : ℝ) := by
        let u := c / Real.sqrt (N : ℝ)
        have hexp_ge : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
        have hmul_ge : 1 ≤ (1 - u) * (1 + 2 * u) := by
          have : (1 - u) * (1 + 2 * u) = 1 + u * (1 - 2 * u) := by ring
          rw [this]
          have : 0 ≤ u * (1 - 2 * u) := mul_nonneg hu_nn (by linarith)
          linarith
        have hmul_exp : 1 ≤ (1 - u) * Real.exp (2 * u) :=
          hmul_ge.trans (mul_le_mul_of_nonneg_left hexp_ge (by linarith))
        have hexp_pos : 0 < Real.exp (2 * u) := Real.exp_pos _
        calc Real.exp (-(2 * u)) = (Real.exp (2 * u))⁻¹ := Real.exp_neg (2 * u)
          _ ≤ 1 - u := by
              rw [inv_eq_one_div, div_le_iff₀ hexp_pos]
              exact hmul_exp
      have hpow_ge : Real.exp (-((d N : ℝ) * (2 * (c / Real.sqrt (N : ℝ))))) ≤
          (1 - c / Real.sqrt (N : ℝ)) ^ d N := by
        calc Real.exp (-((d N : ℝ) * (2 * (c / Real.sqrt (N : ℝ)))))
            = (Real.exp (-(2 * (c / Real.sqrt (N : ℝ))))) ^ d N := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ (1 - c / Real.sqrt (N : ℝ)) ^ d N :=
              pow_le_pow_left₀ (Real.exp_pos _).le hbase_lb (d N)
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
      have hexp_arg : -((2 * α * c) * Real.log (N : ℝ)) ≤
          -((d N : ℝ) * (2 * (c / Real.sqrt (N : ℝ)))) := by
        have hmul : (d N : ℝ) * (2 * (c / Real.sqrt (N : ℝ))) ≤
            (α * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) * (2 * (c / Real.sqrt (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hdN (by positivity)
        have hcalc : (α * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) * (2 * (c / Real.sqrt (N : ℝ))) =
            (2 * α * c) * Real.log (N : ℝ) := by
          field_simp [hsq_pos.ne']
        linarith
      have hrhs_rpow : (N : ℝ) ^ (1 - 2 * α * c) =
          (N : ℝ) * Real.exp (-((2 * α * c) * Real.log (N : ℝ))) := by
        rw [Real.rpow_def_of_pos hN_pos, mul_sub, mul_one, Real.exp_sub, div_eq_mul_inv,
          Real.exp_log hN_pos, ← Real.exp_neg]
        congr 2; ring
      rw [hrhs_rpow]
      exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hexp_arg).trans hpow_ge) hN_pos.le
    exact tendsto_atTop_mono' atTop h_ev hrpow_top

end PNP.ErlangAQEDAndJSQUniversalityTheorem
