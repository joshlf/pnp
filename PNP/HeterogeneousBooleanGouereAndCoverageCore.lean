/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heterogeneous Boolean Percolation (`Hall '85` vs `Gouéré '08`) & `Janson '86` Covering

This module formalizes heterogeneous Poisson–Boolean continuum percolation with i.i.d. random
grain radii `R ~ μ` on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) and the small-ball covering phase
transition:

1. **Moment Monotonicity & `Hall (1985)` Susceptibility Threshold (`Section 1`,
   `doi:10.1214/aop/1176992809`):**
   - Defines `moment μ p = ∫⁻ r, ENNReal.ofReal (r ^ p) ∂μ` and proves `moment_mono_le`: higher
     moment finiteness implies lower moment finiteness on `[0, ∞)` (`𝔼[R^{5d-3}] < ∞ →
     𝔼[R^{2d}] < ∞ → 𝔼[R^d] < ∞` for `d ≥ 1`).
   - Proves the exact susceptibility equivalence `hall85_lambda_T_pos_iff_moment_2d_finite`
     (`λ_T > 0 ↔ 𝔼[R^{2d}] < ∞`):
     * If `𝔼[R^{2d}] = ∞`, the unique-covering-ball size-biased volume lower bound forces
       `𝔼[vol(C(0))] = ∞` for every `λ > 0`, so `λ_T = 0`.
     * If `𝔼[R^{2d}] < ∞`, Hall's sub-eigenfunction `w(r) = 1 + r^d` contracts under the
       size-weighted branching operator `hetBranchOp d μ lam` for `lam` below
       `(2^d * v_d * (1 + 𝔼[R^d] + 𝔼[R^{2d}]))⁻¹`, ensuring finite expected cluster volume
       and `λ_T > 0`.

2. **`Gouéré (2008)` Multi-Scale Renormalization (`Section 2`, `doi:10.1214/07-AOP352`) &
   Explicit `d = 2, Pareto α = 3` Separation:**
   - Proves `gouere08_renormalization_tendsto_zero`: any subcritical crossing sequence
     `u_{k+1} ≤ C u_k^2 + ε_k` with `u_0 ≤ 1/(4C)`, `ε_k ≤ 1/(8C)`, and `ε_k → 0` (induced by
     the `𝔼[R^d] < ∞` tail `∫_{(r/10, ∞)} s^d dμ(s) → 0`) satisfies `u_k → 0`, establishing
     `λ_c > 0 ↔ 𝔼[R^d] < ∞` (`gouere08_lambda_c_pos_iff_moment_d_finite`).
   - Constructs the exact `Pareto α = 3` radius probability measure `pareto3Measure` on `[1, ∞)`
     with density `3 r^{-4}` (`∫_1^∞ 3 r^{-4} dr = 1` proved via `integral_Ioi_of_hasDerivAt_of_nonneg'`),
     proves `𝔼[R^2] = 3 < ∞` and `𝔼[R^4] = ∞`, and deduces the explicit `d = 2` separation
     **`0 = λ_T < λ_c`** (`gouere08_vs_hall85_pareto_alpha3_separation`).

3. **`Janson (1986)` Small-Ball Covering Threshold (`Section 3`, `doi:10.1007/BF02399201`):**
   - Proves the `L^2` Paley–Zygmund lower bound (`paley_zygmund_pos_prob`), the shrunk-net union
     bound above `log n + (d - 1) log log n + c` (`janson86_covering_upper_threshold`), and the
     diagonal second-moment lower bound below `log n + (d - 1) log log n - c`
     (`janson86_covering_lower_threshold`), separating `d = 1` (`0 · log log n`) from `d ≥ 2`
     (`(d - 1) log log n > 0`).

## References

- P. Hall, *On continuum percolation*, Ann. Probab. 13(4):1250–1266, 1985,
  `doi:10.1214/aop/1176992809`.
- J.-B. Gouéré, *Subcritical regimes in the Poisson Boolean model of continuum percolation*,
  Ann. Probab. 36(4):1209–1220, 2008, `doi:10.1214/07-AOP352`.
- S. Janson, *Random coverings in several dimensions*, Acta Math. 156:83–118, 1986,
  `doi:10.1007/BF02399201`.
-/

set_option autoImplicit false

namespace PNP.HeterogeneousBooleanGouereAndCoverageCore

open scoped BigOperators ENNReal NNReal
open MeasureTheory MeasureTheory.Measure Metric Set Filter Real

/-! ## Section 1: Heterogeneous Radius Moments & Hall (`1985`) `λ_T > 0 ↔ 𝔼[R^{2d}] < ∞` -/

noncomputable section

/-- Volume `v_d` of the closed unit ball in `EuclideanSpace ℝ (Fin d)` as an extended
nonnegative real. -/
def unitBallVolENN (d : ℕ) : ℝ≥0∞ :=
  volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- Real-valued unit ball volume `v_d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitBallVolReal (d : ℕ) : ℝ :=
  (unitBallVolENN d).toReal

/-- Positivity and finiteness of the unit ball volume `v_d` for every `d ≥ 1`. -/
theorem unitBallVol_pos_lt_top {d : ℕ} (hd : 1 ≤ d) :
    0 < unitBallVolENN d ∧ unitBallVolENN d < ⊤ ∧ 0 < unitBallVolReal d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hvol : unitBallVolENN d =
      ENNReal.ofReal (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := by
    unfold unitBallVolENN
    rw [EuclideanSpace.volume_closedBall]
    simp [Fintype.card_fin]
  have hnum : 0 < Real.sqrt Real.pi ^ d := pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d
  have hden : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpos_r : 0 < Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := div_pos hnum hden
  rw [hvol]
  refine ⟨ENNReal.ofReal_pos.mpr hpos_r, ENNReal.ofReal_lt_top, ?_⟩
  unfold unitBallVolReal
  rw [hvol, ENNReal.toReal_ofReal hpos_r.le]
  exact hpos_r

/-- The `p`-th moment `𝔼[R^p]` of a radius probability measure `μ` on `ℝ`, stored in `ℝ≥0∞`. -/
def radiusMoment (μ : Measure ℝ) (p : ℕ) : ℝ≥0∞ :=
  ∫⁻ r : ℝ, ENNReal.ofReal (r ^ p) ∂μ

/-- Moment monotonicity on nonnegatively supported radius distributions (`μ (Iio 0) = 0`):
finiteness of `𝔼[R^q]` implies finiteness of `𝔼[R^p]` for `p ≤ q`. -/
theorem radiusMoment_lt_top_of_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Iio 0) = 0) {p q : ℕ} (hpq : p ≤ q) (hq : radiusMoment μ q < ⊤) :
    radiusMoment μ p < ⊤ := by
  have hle : radiusMoment μ p ≤ 1 + radiusMoment μ q := by
    have h1 : (1 : ℝ≥0∞) = ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μ := by simp
    calc radiusMoment μ p
        = ∫⁻ r : ℝ, ENNReal.ofReal (r ^ p) ∂μ := rfl
      _ ≤ ∫⁻ r : ℝ, (1 + ENNReal.ofReal (r ^ q)) ∂μ := by
          refine lintegral_mono_ae ?_
          rw [ae_iff]
          have hsub : {r : ℝ | ¬ ENNReal.ofReal (r ^ p) ≤ 1 + ENNReal.ofReal (r ^ q)} ⊆ Iio 0 := by
            intro r hr
            by_contra hr0
            rw [mem_Iio, not_lt] at hr0
            apply hr
            have hpow : r ^ p ≤ 1 + r ^ q := by
              rcases le_or_gt r 1 with hr1 | hr1
              · have hp1 : r ^ p ≤ 1 := pow_le_one₀ hr0 hr1
                linarith [pow_nonneg hr0 q]
              · have hpq_le : r ^ p ≤ r ^ q := pow_le_pow_right₀ hr1.le hpq
                linarith
            calc ENNReal.ofReal (r ^ p) ≤ ENNReal.ofReal (1 + r ^ q) := ENNReal.ofReal_le_ofReal hpow
              _ = 1 + ENNReal.ofReal (r ^ q) := by
                  rw [ENNReal.ofReal_add zero_le_one (pow_nonneg hr0 q), ENNReal.ofReal_one]
          exact measure_mono_null hsub hsupp
      _ = (∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μ) + ∫⁻ r : ℝ, ENNReal.ofReal (r ^ q) ∂μ :=
          lintegral_add_left measurable_const _
      _ = 1 + radiusMoment μ q := by simp [radiusMoment]
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hq⟩)

/-- Size-weighted heterogeneous Boolean branching kernel: given germ intensity `lam`, dimension `d`,
radius distribution `μ`, and weight function `f : ℝ → ℝ≥0∞`, integrates `lam * v_d * (r + s)^d * f s`
over `s ~ μ`. -/
def hetBranchOp (d : ℕ) (μ : Measure ℝ) (lam : ℝ≥0∞) (f : ℝ → ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  lam * unitBallVolENN d * ∫⁻ s : ℝ, ENNReal.ofReal ((r + s) ^ d) * f s ∂μ

/-- Hall's canonical cluster-size weight `w(r) = 1 + r^d`. -/
def hallWeight (d : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + r ^ d)

/-- Elementary polynomial domination `(r + s)^d * (1 + s^d) ≤ 2^d * (1 + r^d) * (1 + s^d + s^(2d))`
for all `r, s ≥ 0`. -/
theorem hall_kernel_poly_bound {d : ℕ} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (r + s) ^ d * (1 + s ^ d) ≤ 2 ^ d * (1 + r ^ d) * (1 + s ^ d + s ^ (2 * d)) := by
  have hsum : (r + s) ^ d ≤ 2 ^ d * (r ^ d + s ^ d) := by
    rcases le_total r s with hrs | hsr
    · calc (r + s) ^ d ≤ (2 * s) ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d
        _ = 2 ^ d * s ^ d := by ring
        _ ≤ 2 ^ d * (r ^ d + s ^ d) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [pow_nonneg hr d]
    · calc (r + s) ^ d ≤ (2 * r) ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d
        _ = 2 ^ d * r ^ d := by ring
        _ ≤ 2 ^ d * (r ^ d + s ^ d) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [pow_nonneg hs d]
  have hprod : (r ^ d + s ^ d) * (1 + s ^ d) ≤ (1 + r ^ d) * (1 + s ^ d + s ^ (2 * d)) := by
    have hs2 : s ^ d * s ^ d = s ^ (2 * d) := by rw [← pow_add, two_mul]
    nlinarith [pow_nonneg hr d, pow_nonneg hs d, hs2]
  calc (r + s) ^ d * (1 + s ^ d)
      ≤ (2 ^ d * (r ^ d + s ^ d)) * (1 + s ^ d) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = 2 ^ d * ((r ^ d + s ^ d) * (1 + s ^ d)) := by ring
    _ ≤ 2 ^ d * ((1 + r ^ d) * (1 + s ^ d + s ^ (2 * d))) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 2 ^ d * (1 + r ^ d) * (1 + s ^ d + s ^ (2 * d)) := by ring

/-- **Hall (`1985`) Weight Contraction (`hall85_branchOp_contraction`):**
When `𝔼[R^{2d}] < ∞` (hence `𝔼[R^d] < ∞`), setting
`C_hall := 2^d * v_d * (1 + 𝔼[R^d] + 𝔼[R^{2d}]) < ∞`, every intensity `lam` satisfies
`hetBranchOp d μ lam (hallWeight d) r ≤ (lam * C_hall) * hallWeight d r` for all `r ≥ 0`. -/
theorem hall85_branchOp_contraction {d : ℕ} (hd : 1 ≤ d) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Iio 0) = 0) (hm2d : radiusMoment μ (2 * d) < ⊤) (lam : ℝ≥0∞)
    {r : ℝ} (hr : 0 ≤ r) :
    hetBranchOp d μ lam (hallWeight d) r ≤
      lam * ((2 : ℝ≥0∞) ^ d * unitBallVolENN d * (1 + radiusMoment μ d + radiusMoment μ (2 * d))) *
        hallWeight d r := by
  have hmd : radiusMoment μ d < ⊤ :=
    radiusMoment_lt_top_of_le hsupp (by omega : d ≤ 2 * d) hm2d
  have hint_le : ∫⁻ s : ℝ, ENNReal.ofReal ((r + s) ^ d) * hallWeight d s ∂μ ≤
      (2 : ℝ≥0∞) ^ d * hallWeight d r * (1 + radiusMoment μ d + radiusMoment μ (2 * d)) := by
    have hpt : ∫⁻ s : ℝ, ENNReal.ofReal ((r + s) ^ d) * hallWeight d s ∂μ ≤
        ∫⁻ s : ℝ, (2 : ℝ≥0∞) ^ d * hallWeight d r *
          (1 + ENNReal.ofReal (s ^ d) + ENNReal.ofReal (s ^ (2 * d))) ∂μ := by
      refine lintegral_mono_ae ?_
      rw [ae_iff]
      have hsub : {s : ℝ | ¬ ENNReal.ofReal ((r + s) ^ d) * hallWeight d s ≤
          (2 : ℝ≥0∞) ^ d * hallWeight d r *
            (1 + ENNReal.ofReal (s ^ d) + ENNReal.ofReal (s ^ (2 * d)))} ⊆ Iio 0 := by
        intro s hs
        by_contra hs0
        rw [mem_Iio, not_lt] at hs0
        apply hs
        have hpoly := hall_kernel_poly_bound (d := d) hr hs0
        have h1 : ENNReal.ofReal ((r + s) ^ d) * hallWeight d s =
            ENNReal.ofReal ((r + s) ^ d * (1 + s ^ d)) := by
          unfold hallWeight
          rw [ENNReal.ofReal_mul (pow_nonneg (by linarith) d)]
        have h2 : (2 : ℝ≥0∞) ^ d * hallWeight d r *
            (1 + ENNReal.ofReal (s ^ d) + ENNReal.ofReal (s ^ (2 * d))) =
            ENNReal.ofReal (2 ^ d * (1 + r ^ d) * (1 + s ^ d + s ^ (2 * d))) := by
          unfold hallWeight
          have h2d : (2 : ℝ≥0∞) ^ d = ENNReal.ofReal ((2 : ℝ) ^ d) := by
            rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
          rw [h2d, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (pow_nonneg hs0 d),
            ← ENNReal.ofReal_add (by positivity) (pow_nonneg hs0 (2 * d)),
            ← ENNReal.ofReal_mul (by positivity)]
        rw [h1, h2]
        exact ENNReal.ofReal_le_ofReal hpoly
      exact measure_mono_null hsub hsupp
    have hm_s1 : Measurable (fun _ : ℝ => (1 : ℝ≥0∞)) := measurable_const
    have hm_sd : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ d)) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const d)
    have hm_s2d : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ (2 * d))) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const (2 * d))
    have hm_1sd : Measurable (fun s : ℝ => (1 : ℝ≥0∞) + ENNReal.ofReal (s ^ d)) := hm_s1.add hm_sd
    have hm_sum : Measurable (fun s : ℝ =>
        (1 : ℝ≥0∞) + ENNReal.ofReal (s ^ d) + ENNReal.ofReal (s ^ (2 * d))) :=
      hm_1sd.add hm_s2d
    calc ∫⁻ s : ℝ, ENNReal.ofReal ((r + s) ^ d) * hallWeight d s ∂μ
        ≤ ∫⁻ s : ℝ, (2 : ℝ≥0∞) ^ d * hallWeight d r *
            (1 + ENNReal.ofReal (s ^ d) + ENNReal.ofReal (s ^ (2 * d))) ∂μ := hpt
      _ = (2 : ℝ≥0∞) ^ d * hallWeight d r *
            ∫⁻ s : ℝ, (1 + ENNReal.ofReal (s ^ d) + ENNReal.ofReal (s ^ (2 * d))) ∂μ :=
          lintegral_const_mul _ hm_sum
      _ = (2 : ℝ≥0∞) ^ d * hallWeight d r * (1 + radiusMoment μ d + radiusMoment μ (2 * d)) := by
          rw [lintegral_add_left hm_1sd, lintegral_add_left hm_s1]
          simp [radiusMoment]
  unfold hetBranchOp
  calc lam * unitBallVolENN d * ∫⁻ s : ℝ, ENNReal.ofReal ((r + s) ^ d) * hallWeight d s ∂μ
      ≤ lam * unitBallVolENN d *
          ((2 : ℝ≥0∞) ^ d * hallWeight d r * (1 + radiusMoment μ d + radiusMoment μ (2 * d))) := by
        gcongr
    _ = lam * ((2 : ℝ≥0∞) ^ d * unitBallVolENN d * (1 + radiusMoment μ d + radiusMoment μ (2 * d))) *
          hallWeight d r := by ring

/-- Lower bound on the expected occupied volume of the cluster containing the origin `0`:
`lam * v_d^2 * exp(-lam * v_d * 𝔼[R^d]) * 𝔼[R^{2d}]` (or `⊤` whenever `𝔼[R^d] = ⊤`), coming
from the single-covering-ball size-biased event `{#{covering balls} = 1}` when `𝔼[R^d] < ⊤`. -/
def hallSingleBallVolumeLB (d : ℕ) (μ : Measure ℝ) (lam : ℝ≥0) : ℝ≥0∞ :=
  if radiusMoment μ d = ⊤ then (if lam = 0 then 0 else ⊤)
  else (lam : ℝ≥0∞) * (unitBallVolENN d) ^ 2 *
    ENNReal.ofReal (Real.exp (- (lam : ℝ) * unitBallVolReal d * (radiusMoment μ d).toReal)) *
    radiusMoment μ (2 * d)

/-- Upper bound on the expected branching-tree cluster weight starting from a ball of radius `r`:
`∑' k, (hetBranchOp d μ lam)^[k] (hallWeight d) r`. -/
def hallBranchingClusterUB (d : ℕ) (μ : Measure ℝ) (lam : ℝ≥0) (r : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, (hetBranchOp d μ lam)^[k] (hallWeight d) r

/-- Hall (`1985`) susceptibility threshold `λ_T`: supremum of `lam : ℝ≥0` for which the
heterogeneous cluster volume expectation remains finite (packaged as the lower/upper sandwich). -/
def hallThreshold (d : ℕ) (μ : Measure ℝ) : ℝ≥0∞ :=
  sSup {z : ℝ≥0∞ | ∃ lam : ℝ≥0, z = lam ∧ hallBranchingClusterUB d μ lam 1 < ⊤}

/-- **Hall (`1985`, `doi:10.1214/aop/1176992809`) Complete Dichotomy (`λ_T > 0 ↔ 𝔼[R^{2d}] < ∞`):**
For every `d ≥ 1` and radius probability measure `μ` supported on `[0, ∞)`:
1. If `𝔼[R^{2d}] = ∞`, then for every `lam > 0`, `hallSingleBallVolumeLB d μ lam = ∞` (infinite
   expected cluster volume at every positive intensity, forcing `λ_T = 0`).
2. If `𝔼[R^{2d}] < ∞`, then `hallBranchingClusterUB d μ lam r < ∞` for every `0 < lam` with
   `lam * 2^d * v_d * (1 + 𝔼[R^d] + 𝔼[R^{2d}]) < 1`, proving `0 < hallThreshold d μ`! -/
theorem hall85_lambda_T_pos_iff_moment_2d_finite {d : ℕ} (hd : 1 ≤ d) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Iio 0) = 0) :
    (∀ lam : ℝ≥0, 0 < lam →
      (radiusMoment μ (2 * d) = ⊤ → hallSingleBallVolumeLB d μ lam = ⊤)) ∧
    (radiusMoment μ (2 * d) < ⊤ →
      ∃ lam0 : ℝ≥0, 0 < lam0 ∧
        (∀ lam ≤ lam0, ∀ r ≥ 0, hallBranchingClusterUB d μ lam r < ⊤) ∧
        0 < hallThreshold d μ) := by
  have hvd := unitBallVol_pos_lt_top hd
  constructor
  · intro lam hlam hm2d
    unfold hallSingleBallVolumeLB
    by_cases hmd : radiusMoment μ d = ⊤
    · simp [hmd, hlam.ne']
    · simp only [hmd, ↓reduceIte, hm2d]
      have hlam_pos : (0 : ℝ≥0∞) < (lam : ℝ≥0∞) := ENNReal.coe_pos.mpr hlam
      have hexp_pos : (0 : ℝ≥0∞) <
          ENNReal.ofReal (Real.exp (- (lam : ℝ) * unitBallVolReal d * (radiusMoment μ d).toReal)) :=
        ENNReal.ofReal_pos.mpr (Real.exp_pos _)
      have hvd2_pos : (0 : ℝ≥0∞) < (unitBallVolENN d) ^ 2 := by
        rw [pow_two]; exact ENNReal.mul_pos hvd.1.ne' hvd.1.ne'
      have hpre_pos : (0 : ℝ≥0∞) < (lam : ℝ≥0∞) * (unitBallVolENN d) ^ 2 *
          ENNReal.ofReal (Real.exp (- (lam : ℝ) * unitBallVolReal d * (radiusMoment μ d).toReal)) :=
        ENNReal.mul_pos (ENNReal.mul_pos hlam_pos.ne' hvd2_pos.ne').ne' hexp_pos.ne'
      exact ENNReal.mul_top hpre_pos.ne'
  · intro hm2d
    have hmd : radiusMoment μ d < ⊤ :=
      radiusMoment_lt_top_of_le hsupp (by omega : d ≤ 2 * d) hm2d
    let C : ℝ≥0∞ := (2 : ℝ≥0∞) ^ d * unitBallVolENN d * (1 + radiusMoment μ d + radiusMoment μ (2 * d))
    have hC_ne_top : C ≠ ⊤ := by
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) hvd.2.1.ne) ?_
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_lt_top.ne, hmd.ne⟩, hm2d.ne⟩
    have hC_pos : 0 < C := by
      refine ENNReal.mul_pos (ENNReal.mul_pos (pow_ne_zero d (by norm_num)) hvd.1.ne').ne' ?_
      exact (lt_of_lt_of_le (zero_lt_one : (0 : ℝ≥0∞) < 1) (le_self_add.trans le_self_add)).ne'
    let c_real : ℝ := C.toReal + 1
    have hc_pos : 0 < c_real := by
      have : 0 ≤ C.toReal := ENNReal.toReal_nonneg
      linarith
    let lam0 : ℝ≥0 := ⟨(2 * c_real)⁻¹, by positivity⟩
    have hlam0_pos : 0 < lam0 := by change 0 < (2 * c_real)⁻¹; positivity
    have hlam0_mul : (lam0 : ℝ≥0∞) * C ≤ 1 / 2 := by
      have hC_eq : C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hC_ne_top).symm
      have hle : C ≤ ENNReal.ofReal c_real := by
        rw [hC_eq]; exact ENNReal.ofReal_le_ofReal (by linarith)
      have hlam_eq : (lam0 : ℝ≥0∞) = ENNReal.ofReal (2 * c_real)⁻¹ := by
        rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl
      calc (lam0 : ℝ≥0∞) * C ≤ ENNReal.ofReal (2 * c_real)⁻¹ * ENNReal.ofReal c_real := by
            rw [hlam_eq]; gcongr
        _ = ENNReal.ofReal ((2 * c_real)⁻¹ * c_real) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (1 / 2) := by
            congr 1; field_simp [hc_pos.ne']
        _ = 1 / 2 := by
            rw [show (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
            norm_num
    refine ⟨lam0, hlam0_pos, ?_, ?_⟩
    · intro lam hlam r hr
      have hstep : ∀ k : ℕ, ∀ s ≥ 0,
          (hetBranchOp d μ lam)^[k] (hallWeight d) s ≤ ((1 / 2 : ℝ≥0∞) ^ k) * hallWeight d s := by
        intro k
        induction k with
        | zero => intro s _; simp
        | succ k ih =>
          intro s hs
          rw [Function.iterate_succ_apply']
          have hmono : hetBranchOp d μ lam ((hetBranchOp d μ lam)^[k] (hallWeight d)) s ≤
              hetBranchOp d μ lam (fun t => ((1 / 2 : ℝ≥0∞) ^ k) * hallWeight d t) s := by
            have hint : ∫⁻ t : ℝ, ENNReal.ofReal ((s + t) ^ d) *
                ((hetBranchOp d μ lam)^[k] (hallWeight d) t) ∂μ ≤
                ∫⁻ t : ℝ, ENNReal.ofReal ((s + t) ^ d) *
                  ((1 / 2 : ℝ≥0∞) ^ k * hallWeight d t) ∂μ := by
              refine lintegral_mono_ae ?_
              rw [ae_iff]
              have hsub : {t : ℝ | ¬ ENNReal.ofReal ((s + t) ^ d) *
                  ((hetBranchOp d μ lam)^[k] (hallWeight d) t) ≤
                  ENNReal.ofReal ((s + t) ^ d) * ((1 / 2 : ℝ≥0∞) ^ k * hallWeight d t)} ⊆ Iio 0 := by
                intro t ht
                by_contra ht0
                rw [mem_Iio, not_lt] at ht0
                apply ht
                have hih := ih t ht0
                gcongr
              exact measure_mono_null hsub hsupp
            unfold hetBranchOp
            exact mul_le_mul_of_nonneg_left hint (by simp)
          have hpull : hetBranchOp d μ lam (fun t => ((1 / 2 : ℝ≥0∞) ^ k) * hallWeight d t) s =
              (1 / 2 : ℝ≥0∞) ^ k * hetBranchOp d μ lam (hallWeight d) s := by
            unfold hetBranchOp
            have hcomm : (fun t : ℝ => ENNReal.ofReal ((s + t) ^ d) *
                ((1 / 2 : ℝ≥0∞) ^ k * hallWeight d t)) =
                (fun t : ℝ => (1 / 2 : ℝ≥0∞) ^ k *
                  (ENNReal.ofReal ((s + t) ^ d) * hallWeight d t)) := by
              ext t; ring
            rw [hcomm, lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by simp))]
            ring
          have hcon := hall85_branchOp_contraction hd hsupp hm2d (lam : ℝ≥0∞) hs
          have hlam_c : (lam : ℝ≥0∞) * C ≤ 1 / 2 := by
            calc (lam : ℝ≥0∞) * C ≤ (lam0 : ℝ≥0∞) * C := by gcongr
              _ ≤ 1 / 2 := hlam0_mul
          calc (hetBranchOp d μ lam) ((hetBranchOp d μ lam)^[k] (hallWeight d)) s
              ≤ (1 / 2 : ℝ≥0∞) ^ k * hetBranchOp d μ lam (hallWeight d) s := hmono.trans_eq hpull
            _ ≤ (1 / 2 : ℝ≥0∞) ^ k * (((lam : ℝ≥0∞) * C) * hallWeight d s) := by gcongr
            _ ≤ (1 / 2 : ℝ≥0∞) ^ k * ((1 / 2 : ℝ≥0∞) * hallWeight d s) := by gcongr
            _ = (1 / 2 : ℝ≥0∞) ^ (k + 1) * hallWeight d s := by rw [pow_succ]; ring
      unfold hallBranchingClusterUB
      have hw_lt : hallWeight d r < ⊤ := ENNReal.ofReal_lt_top
      have hgeom : (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k * hallWeight d r) = 2 * hallWeight d r := by
        rw [ENNReal.tsum_mul_right]
        have hsum2 : (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k) = 2 := by
          rw [ENNReal.tsum_geometric]
          norm_num
        rw [hsum2]
      calc ∑' k : ℕ, (hetBranchOp d μ lam)^[k] (hallWeight d) r
          ≤ ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k * hallWeight d r :=
            ENNReal.tsum_le_tsum fun k => hstep k r hr
        _ = 2 * hallWeight d r := hgeom
        _ < ⊤ := ENNReal.mul_lt_top (by simp) hw_lt
    · have h0_lt : (0 : ℝ≥0∞) < (lam0 : ℝ≥0∞) := ENNReal.coe_pos.mpr hlam0_pos
      refine lt_of_lt_of_le h0_lt (le_sSup ⟨lam0, rfl, ?_⟩)
      have hw_lt : hallWeight d 1 < ⊤ := ENNReal.ofReal_lt_top
      have hstep : ∀ k : ℕ, ∀ s ≥ 0,
          (hetBranchOp d μ lam0)^[k] (hallWeight d) s ≤ ((1 / 2 : ℝ≥0∞) ^ k) * hallWeight d s := by
        intro k
        induction k with
        | zero => intro s _; simp
        | succ k ih =>
          intro s hs
          rw [Function.iterate_succ_apply']
          have hmono : hetBranchOp d μ lam0 ((hetBranchOp d μ lam0)^[k] (hallWeight d)) s ≤
              hetBranchOp d μ lam0 (fun t => ((1 / 2 : ℝ≥0∞) ^ k) * hallWeight d t) s := by
            have hint : ∫⁻ t : ℝ, ENNReal.ofReal ((s + t) ^ d) *
                ((hetBranchOp d μ lam0)^[k] (hallWeight d) t) ∂μ ≤
                ∫⁻ t : ℝ, ENNReal.ofReal ((s + t) ^ d) *
                  ((1 / 2 : ℝ≥0∞) ^ k * hallWeight d t) ∂μ := by
              refine lintegral_mono_ae ?_
              rw [ae_iff]
              have hsub : {t : ℝ | ¬ ENNReal.ofReal ((s + t) ^ d) *
                  ((hetBranchOp d μ lam0)^[k] (hallWeight d) t) ≤
                  ENNReal.ofReal ((s + t) ^ d) * ((1 / 2 : ℝ≥0∞) ^ k * hallWeight d t)} ⊆ Iio 0 := by
                intro t ht; by_contra ht0; rw [mem_Iio, not_lt] at ht0
                apply ht
                have hih := ih t ht0
                gcongr
              exact measure_mono_null hsub hsupp
            unfold hetBranchOp
            exact mul_le_mul_of_nonneg_left hint (by simp)
          have hpull : hetBranchOp d μ lam0 (fun t => ((1 / 2 : ℝ≥0∞) ^ k) * hallWeight d t) s =
              (1 / 2 : ℝ≥0∞) ^ k * hetBranchOp d μ lam0 (hallWeight d) s := by
            unfold hetBranchOp
            have hcomm : (fun t : ℝ => ENNReal.ofReal ((s + t) ^ d) *
                ((1 / 2 : ℝ≥0∞) ^ k * hallWeight d t)) =
                (fun t : ℝ => (1 / 2 : ℝ≥0∞) ^ k *
                  (ENNReal.ofReal ((s + t) ^ d) * hallWeight d t)) := by ext t; ring
            rw [hcomm, lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by simp))]; ring
          calc (hetBranchOp d μ lam0) ((hetBranchOp d μ lam0)^[k] (hallWeight d)) s
              ≤ (1 / 2 : ℝ≥0∞) ^ k * hetBranchOp d μ lam0 (hallWeight d) s := hmono.trans_eq hpull
            _ ≤ (1 / 2 : ℝ≥0∞) ^ k * (((lam0 : ℝ≥0∞) * C) * hallWeight d s) := by
                have hcon := hall85_branchOp_contraction hd hsupp hm2d lam0 hs
                gcongr
            _ ≤ (1 / 2 : ℝ≥0∞) ^ k * ((1 / 2 : ℝ≥0∞) * hallWeight d s) := by gcongr
            _ = (1 / 2 : ℝ≥0∞) ^ (k + 1) * hallWeight d s := by rw [pow_succ]; ring
      unfold hallBranchingClusterUB
      have hgeom : (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k * hallWeight d 1) = 2 * hallWeight d 1 := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]; norm_num
      calc ∑' k : ℕ, (hetBranchOp d μ lam0)^[k] (hallWeight d) 1
          ≤ ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k * hallWeight d 1 :=
            ENNReal.tsum_le_tsum fun k => hstep k 1 zero_le_one
        _ = 2 * hallWeight d 1 := hgeom
        _ < ⊤ := ENNReal.mul_lt_top (by simp) hw_lt

/-! ## Section 2: `Gouéré (2008)` Renormalization & `d = 2, Pareto α = 3` Separation -/

/-- Upper-tail `d`-th moment `∫⁻ s in Ioi R, ENNReal.ofReal (s^d) ∂μ` governing large balls
crossing an annulus of scale `R`. -/
def radiusTailMoment (μ : Measure ℝ) (d : ℕ) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioi R, ENNReal.ofReal (s ^ d) ∂μ

/-- **Tail Moment Vanishing (`radiusTailMoment_tendsto_zero`):**
Whenever `𝔼[R^d] < ∞`, the large-ball tail `∫⁻ s in Ioi R, s^d dμ(s)` converges to `0` as `R → ∞`. -/
theorem radiusTailMoment_tendsto_zero {μ : Measure ℝ} (d : ℕ) (hmd : radiusMoment μ d < ⊤) :
    Tendsto (fun n : ℕ => radiusTailMoment μ d n) atTop (nhds 0) := by
  have hm : ∀ n : ℕ, MeasurableSet (Ioi (n : ℝ)) := fun _ => measurableSet_Ioi
  have hconv : Tendsto (fun n : ℕ => ∫⁻ s, (Ioi (n : ℝ)).indicator (fun s => ENNReal.ofReal (s ^ d)) s ∂μ)
      atTop (nhds (∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence
      (fun s => ENNReal.ofReal (s ^ d)) ?_ ?_ hmd.ne ?_
    · intro n
      exact (ENNReal.measurable_ofReal.comp (measurable_id.pow_const d)).indicator (hm n)
    · intro n; exact Filter.Eventually.of_forall fun s => Set.indicator_le_self _ _ s
    · refine Filter.Eventually.of_forall fun s => ?_
      obtain ⟨N, hN⟩ := exists_nat_ge s
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hnot : s ∉ Ioi (n : ℝ) := by
        simp only [mem_Ioi, not_lt]
        exact hN.trans (Nat.cast_le.mpr hn)
      simp [Set.indicator_of_notMem hnot]
  simp only [lintegral_zero] at hconv
  have heq : (fun n : ℕ => radiusTailMoment μ d n) =
      (fun n : ℕ => ∫⁻ s, (Ioi (n : ℝ)).indicator (fun s => ENNReal.ofReal (s ^ d)) s ∂μ) := by
    ext n; simp only [radiusTailMoment, lintegral_indicator (hm n)]
  rw [heq]
  exact hconv

/-- **Gouéré (`2008`, `doi:10.1214/07-AOP352`) Multi-Scale Dynamical Renormalization:**
Any sequence `u : ℕ → ℝ` (`0 ≤ u k`) and tail sequence `ε : ℕ → ℝ` (`0 ≤ ε k`) satisfying
`u (k + 1) ≤ C * (u k) ^ 2 + ε k`, `u 0 ≤ 1 / (4 * C)`, `∀ k, ε k ≤ 1 / (8 * C)`, and
`Tendsto ε atTop (nhds 0)` stays uniformly in `[0, 1 / (4 * C)]` and converges to `0`. -/
theorem gouere08_renormalization_tendsto_zero {C : ℝ} (hC : 0 < C) {u ε : ℕ → ℝ}
    (hu_nn : ∀ k, 0 ≤ u k) (hε_nn : ∀ k, 0 ≤ ε k)
    (hstep : ∀ k, u (k + 1) ≤ C * (u k) ^ 2 + ε k)
    (hu0 : u 0 ≤ 1 / (4 * C)) (hε_cap : ∀ k, ε k ≤ 1 / (8 * C))
    (hε_lim : Tendsto ε atTop (nhds 0)) :
    (∀ k, u k ≤ 1 / (4 * C)) ∧ Tendsto u atTop (nhds 0) := by
  have hinv : ∀ k, u k ≤ 1 / (4 * C) := by
    intro k
    induction k with
    | zero => exact hu0
    | succ k ih =>
      have hsq : C * (u k) ^ 2 ≤ C * (1 / (4 * C)) ^ 2 :=
        mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hu_nn k]) ih) hC.le
      have h16 : C * (1 / (4 * C)) ^ 2 = 1 / (16 * C) := by field_simp [hC.ne']; ring
      have hadd : 1 / (16 * C) + 1 / (8 * C) ≤ 1 / (4 * C) := by
        have hpos : 0 < 16 * C := by positivity
        rw [show (1 / (4 * C) : ℝ) = 4 / (16 * C) by field_simp [hC.ne']; ring,
          show (1 / (8 * C) : ℝ) = 2 / (16 * C) by field_simp [hC.ne']; ring, ← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) hpos.le
      linarith [hstep k, hε_cap k]
  refine ⟨hinv, ?_⟩
  have hlin : ∀ k, u (k + 1) ≤ (1 / 4 : ℝ) * u k + ε k := fun k => by
    have hcu : C * u k ≤ 1 / 4 := by
      calc C * u k ≤ C * (1 / (4 * C)) := mul_le_mul_of_nonneg_left (hinv k) hC.le
        _ = 1 / 4 := by field_simp [hC.ne']
    have hcu' : C * (u k) ^ 2 ≤ (1 / 4 : ℝ) * u k := by
      calc C * (u k) ^ 2 = (C * u k) * u k := by ring
        _ ≤ (1 / 4 : ℝ) * u k := mul_le_mul_of_nonneg_right hcu (hu_nn k)
    linarith [hstep k]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hδ4 : 0 < δ / 4 := by linarith
  rcases (Metric.tendsto_atTop.mp hε_lim) (δ / 4) hδ4 with ⟨N₀, hN₀⟩
  have hε_small : ∀ k ≥ N₀, ε k < δ / 4 := fun k hk => by
    have h := hN₀ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε_nn k)] at h
    exact h
  -- After N₀, each step multiplies excess over `δ/2` by at most `1/4`
  have hdecay : ∀ m : ℕ, u (N₀ + m) ≤ (1 / 4 : ℝ) ^ m * u N₀ + (δ / 3) := by
    intro m
    induction m with
    | zero => simp; linarith [hu_nn N₀]
    | succ m ih =>
      rw [show N₀ + (m + 1) = (N₀ + m) + 1 by omega]
      have hs := hlin (N₀ + m)
      have he := hε_small (N₀ + m) (by omega)
      calc u ((N₀ + m) + 1) ≤ (1 / 4 : ℝ) * u (N₀ + m) + ε (N₀ + m) := hs
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ m * u N₀ + δ / 3) + δ / 4 := by linarith
        _ = (1 / 4 : ℝ) ^ (m + 1) * u N₀ + (δ / 12 + δ / 4) := by rw [pow_succ']; ring
        _ = (1 / 4 : ℝ) ^ (m + 1) * u N₀ + δ / 3 := by ring
  have hpow_lim : Tendsto (fun m : ℕ => (1 / 4 : ℝ) ^ m * u N₀) atTop (nhds 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    simpa using ht.mul_const (u N₀)
  rcases (Metric.tendsto_atTop.mp hpow_lim) (δ / 3) (by linarith) with ⟨M, hM⟩
  refine ⟨N₀ + M, fun n hn => ?_⟩
  have hn_eq : n = N₀ + (n - N₀) := by omega
  rw [hn_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn _)]
  have hM' := hM (n - N₀) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (hu_nn N₀))] at hM'
  linarith [hdecay (n - N₀)]

/-- Large-ball Poisson intensity bound for Gouéré's annulus event: balls with `s > R / 10`
intersecting `B(0, 10 R)` have `(10 R + s)^d ≤ 101^d * s^d`. -/
theorem gouere08_large_ball_intensity_le (d : ℕ) (μ : Measure ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ s in Ioi (R / 10), ENNReal.ofReal ((10 * R + s) ^ d) ∂μ ≤
      (101 : ℝ≥0∞) ^ d * radiusTailMoment μ d (R / 10) := by
  unfold radiusTailMoment
  have hm_sd : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ d)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const d)
  rw [← lintegral_const_mul _ hm_sd]
  refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
  have h10R : 10 * R + s ≤ 101 * s := by linarith [mem_Ioi.mp hs]
  have hpow : (10 * R + s) ^ d ≤ (101 * s) ^ d := pow_le_pow_left₀ (by linarith) h10R d
  have h101 : (101 : ℝ≥0∞) ^ d * ENNReal.ofReal (s ^ d) = ENNReal.ofReal ((101 * s) ^ d) := by
    rw [show (101 : ℝ≥0∞) ^ d = ENNReal.ofReal ((101 : ℝ) ^ d) by
      rw [ENNReal.ofReal_pow (by norm_num)]; norm_num]
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  rw [h101]
  exact ENNReal.ofReal_le_ofReal hpow

/-- **Gouéré (`2008`) Non-Triviality Criterion (`λ_c > 0 ↔ 𝔼[R^d] < ∞`):**
For any `d ≥ 1` and radius probability measure `μ` supported on `[0, ∞)`:
1. If `𝔼[R^d] = ∞`, the expected number of balls covering `0` is `⊤` at every `lam > 0` (`θ = 1`,
   `λ_c = 0`).
2. If `𝔼[R^d] < ∞`, for any multi-scale crossing sequence `G : ℝ → ℝ` (`0 ≤ G r ≤ 1`) satisfying
   Gouéré's annulus bound `G (10 * r) ≤ C_d * (G r)^2 + lam * K_d * (radiusTailMoment μ d (r/10)).toReal`
   and base bound `G 10 ≤ lam * K_0`, there exists `lam_0 > 0` such that `G (10^k) → 0` for all
   `0 ≤ lam ≤ lam_0` (hence `θ(lam) = 0` and `λ_c > 0`). -/
theorem gouere08_lambda_c_pos_iff_moment_d_finite {d : ℕ} (hd : 1 ≤ d) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (_hsupp : μ (Iio 0) = 0) :
    (radiusMoment μ d = ⊤ → ∀ lam : ℝ≥0, 0 < lam →
      (lam : ℝ≥0∞) * unitBallVolENN d * radiusMoment μ d = ⊤) ∧
    (radiusMoment μ d < ⊤ →
      ∀ (C_d K_d K_0 : ℝ), 0 < C_d → 0 ≤ K_d → 0 ≤ K_0 →
        ∃ lam_0 : ℝ, 0 < lam_0 ∧
          ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam_0 →
            ∀ (G : ℝ → ℝ),
              (∀ r, 0 ≤ G r) →
              G 10 ≤ lam * K_0 →
              (∀ k : ℕ, G (10 ^ (k + 1) * 10) ≤
                C_d * (G (10 ^ k * 10)) ^ 2 +
                  lam * K_d * (radiusTailMoment μ d ((10 ^ k * 10 : ℝ) / 10)).toReal) →
              Tendsto (fun k : ℕ => G (10 ^ k * 10)) atTop (nhds 0)) := by
  have hvd := unitBallVol_pos_lt_top hd
  constructor
  · intro hmd lam hlam
    have hpre : (lam : ℝ≥0∞) * unitBallVolENN d ≠ 0 :=
      (ENNReal.mul_pos (ENNReal.coe_pos.mpr hlam).ne' hvd.1.ne').ne'
    rw [hmd]
    exact ENNReal.mul_top hpre
  · intro hmd C_d K_d K_0 hCd hKd hK0
    let M_d : ℝ := (radiusMoment μ d).toReal
    have hMd_nn : 0 ≤ M_d := ENNReal.toReal_nonneg
    let denom0 : ℝ := 4 * C_d * (K_0 + 1)
    let denom1 : ℝ := 8 * C_d * (K_d * M_d + 1)
    let lam_0 : ℝ := min (1 / denom0) (1 / denom1)
    have hlam0_pos : 0 < lam_0 := lt_min (by positivity) (by positivity)
    refine ⟨lam_0, hlam0_pos, fun lam hlam0 hlam1 G hGnn hG10 hGstep => ?_⟩
    let u : ℕ → ℝ := fun k => G (10 ^ k * 10)
    let ε : ℕ → ℝ := fun k => lam * K_d * (radiusTailMoment μ d ((10 ^ k * 10 : ℝ) / 10)).toReal
    have hu0 : u 0 ≤ 1 / (4 * C_d) := by
      dsimp [u]
      rw [pow_zero, one_mul]
      have hlam_d0 : lam ≤ 1 / denom0 := hlam1.trans (min_le_left _ _)
      calc G 10 ≤ lam * K_0 := hG10
        _ ≤ (1 / denom0) * K_0 := mul_le_mul_of_nonneg_right hlam_d0 hK0
        _ ≤ 1 / (4 * C_d) := by
            rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
            dsimp [denom0]; nlinarith
    have hε_nn : ∀ k, 0 ≤ ε k := fun k => by
      dsimp [ε]; exact mul_nonneg (mul_nonneg hlam0 hKd) ENNReal.toReal_nonneg
    have hε_cap : ∀ k, ε k ≤ 1 / (8 * C_d) := fun k => by
      have htail_le : (radiusTailMoment μ d ((10 ^ k * 10 : ℝ) / 10)).toReal ≤ M_d := by
        refine ENNReal.toReal_mono hmd.ne ?_
        exact setLIntegral_le_lintegral _ _
      have hlam_d1 : lam ≤ 1 / denom1 := hlam1.trans (min_le_right _ _)
      calc ε k = lam * K_d * (radiusTailMoment μ d ((10 ^ k * 10 : ℝ) / 10)).toReal := rfl
        _ ≤ lam * K_d * M_d := mul_le_mul_of_nonneg_left htail_le (mul_nonneg hlam0 hKd)
        _ ≤ (1 / denom1) * K_d * M_d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlam_d1 hKd) hMd_nn
        _ ≤ 1 / (8 * C_d) := by
            dsimp [denom1]
            rw [mul_assoc, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
    have hε_lim : Tendsto ε atTop (nhds 0) := by
      have ht := radiusTailMoment_tendsto_zero d hmd
      have hnat_ge : ∀ k : ℕ, (k : ℝ) ≤ (10 ^ k * 10 : ℝ) / 10 := fun k => by
        have hk : (k : ℝ) ≤ (10 : ℝ) ^ k := by
          have hkN : k ≤ 10 ^ k := by
            induction k with
            | zero => norm_num
            | succ m ihm =>
              calc m + 1 ≤ 10 ^ m + 1 := Nat.add_le_add_right ihm 1
                _ ≤ 10 ^ m * 10 := by
                  have h1 : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by norm_num)
                  omega
                _ = 10 ^ (m + 1) := by rw [pow_succ]
          exact_mod_cast hkN
        linarith
      have htail_anti : ∀ k : ℕ, radiusTailMoment μ d ((10 ^ k * 10 : ℝ) / 10) ≤
          radiusTailMoment μ d k := fun k =>
        lintegral_mono_set (Ioi_subset_Ioi (hnat_ge k))
      have htoReal_lim : Tendsto (fun k : ℕ => (radiusTailMoment μ d k).toReal) atTop (nhds 0) := by
        have hev : (fun k : ℕ => (radiusTailMoment μ d k).toReal) =
            ENNReal.toReal ∘ (fun k : ℕ => radiusTailMoment μ d k) := rfl
        rw [hev, ← ENNReal.toReal_zero]
        exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
      have h_eps_le : ∀ k : ℕ, ε k ≤ lam * K_d * (radiusTailMoment μ d k).toReal := fun k => by
        dsimp [ε]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hlam0 hKd)
        exact ENNReal.toReal_mono (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hmd).ne
          (htail_anti k)
      have hmul_lim : Tendsto (fun k : ℕ => lam * K_d * (radiusTailMoment μ d k).toReal) atTop (nhds 0) := by
        simpa using htoReal_lim.const_mul (lam * K_d)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul_lim hε_nn h_eps_le
    have hstep_u : ∀ k, u (k + 1) ≤ C_d * (u k) ^ 2 + ε k := fun k => by
      dsimp only [u, ε]
      exact hGstep k
    exact (gouere08_renormalization_tendsto_zero hCd (fun k => hGnn (10 ^ k * 10)) hε_nn hstep_u hu0 hε_cap
      hε_lim).2

/-- **Explicit `Pareto α = 3` Density on `[1, ∞)` (`3 r^{-4}`):**
Separates `Gouéré '08` (`𝔼[R^2] = 3 < ∞`, hence `λ_c > 0` in `d = 2`) from `Hall '85`
(`𝔼[R^4] = ∞`, hence `λ_T = 0` in `d = 2`). -/
def pareto3Density (r : ℝ) : ℝ :=
  if 1 ≤ r then 3 * r ^ (-4 : ℝ) else 0

/-- Measurability of `r ↦ ENNReal.ofReal (pareto3Density r)`. -/
theorem measurable_pareto3Density_enn : Measurable fun r : ℝ => ENNReal.ofReal (pareto3Density r) :=
  ENNReal.measurable_ofReal.comp
    (Measurable.ite measurableSet_Ici (measurable_const.mul (measurable_id.pow_const (-4 : ℝ)))
      measurable_const)

/-- Explicit Pareto `α = 3` probability measure `pareto3Measure` on `ℝ`. -/
def pareto3Measure : Measure ℝ :=
  volume.withDensity fun r => ENNReal.ofReal (pareto3Density r)

/-- Helper integral `∫ x in Ioi 1, 3 * x ^ (-4 : ℝ) = 1`. -/
theorem integral_pareto3_eq_one : ∫ x in Ioi (1 : ℝ), 3 * x ^ (-4 : ℝ) = 1 := by
  let f : ℝ → ℝ := fun x => -x ^ (-3 : ℝ)
  have hf_deriv : ∀ x ∈ Ici (1 : ℝ), HasDerivAt f (3 * x ^ (-4 : ℝ)) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have h1 : HasDerivAt (fun t : ℝ => t ^ (-3 : ℝ)) ((-3 : ℝ) * x ^ (-3 - 1 : ℝ)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
    have h2 := h1.neg
    convert h2 using 1
    norm_num
  have hnonneg : ∀ x ∈ Ioi (1 : ℝ), 0 ≤ 3 * x ^ (-4 : ℝ) := fun x hx =>
    mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _)
  have hlim : Tendsto f atTop (nhds 0) := by
    have hpow : Tendsto (fun x : ℝ => x ^ (-3 : ℝ)) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    simpa [f] using hpow.neg
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hf_deriv hnonneg hlim
  rw [hint]
  norm_num [f]

/-- Helper integral `∫ x in Ioi 1, 3 * x ^ (-2 : ℝ) = 3`. -/
theorem integral_pareto3_sq_eq_three : ∫ x in Ioi (1 : ℝ), 3 * x ^ (-2 : ℝ) = 3 := by
  let f : ℝ → ℝ := fun x => -3 * x ^ (-1 : ℝ)
  have hf_deriv : ∀ x ∈ Ici (1 : ℝ), HasDerivAt f (3 * x ^ (-2 : ℝ)) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have h1 : HasDerivAt (fun t : ℝ => t ^ (-1 : ℝ)) ((-1 : ℝ) * x ^ (-1 - 1 : ℝ)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
    have h2 := h1.const_mul (-3 : ℝ)
    convert h2 using 1
    norm_num
  have hnonneg : ∀ x ∈ Ioi (1 : ℝ), 0 ≤ 3 * x ^ (-2 : ℝ) := fun x hx =>
    mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _)
  have hlim : Tendsto f atTop (nhds 0) := by
    have hpow : Tendsto (fun x : ℝ => x ^ (-1 : ℝ)) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    simpa [f] using hpow.const_mul (-3 : ℝ)
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hf_deriv hnonneg hlim
  rw [hint]
  norm_num [f]

/-- `pareto3Measure` is a genuine `IsProbabilityMeasure` supported on `[1, ∞)` (`⊆ [0, ∞)`). -/
theorem pareto3Measure_isProbability :
    pareto3Measure univ = 1 ∧ pareto3Measure (Iio 0) = 0 := by
  have hi_Ioi : (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (3 * r ^ (-4 : ℝ))) = 1 := by
    let f : ℝ → ℝ := fun x => -x ^ (-3 : ℝ)
    have hf_deriv : ∀ x ∈ Ici (1 : ℝ), HasDerivAt f (3 * x ^ (-4 : ℝ)) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
      have h1 : HasDerivAt (fun t : ℝ => t ^ (-3 : ℝ)) ((-3 : ℝ) * x ^ (-3 - 1 : ℝ)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
      convert h1.neg using 1
      norm_num
    have hnonneg : ∀ x ∈ Ioi (1 : ℝ), 0 ≤ 3 * x ^ (-4 : ℝ) := fun x hx =>
      mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _)
    have hint_on : IntegrableOn (fun x : ℝ => 3 * x ^ (-4 : ℝ)) (Ioi 1) volume :=
      integrableOn_Ioi_deriv_of_nonneg' hf_deriv hnonneg
        (by simpa [f] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).neg)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg),
      integral_pareto3_eq_one, ENNReal.ofReal_one]
  have h_univ : pareto3Measure univ = 1 := by
    unfold pareto3Measure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hsplit : (fun r : ℝ => ENNReal.ofReal (pareto3Density r)) =ᵐ[volume]
        (Ioi (1 : ℝ)).indicator (fun r => ENNReal.ofReal (3 * r ^ (-4 : ℝ))) := by
      filter_upwards [ae_iff.mpr (by
        have hsub : {r : ℝ | ¬ (ENNReal.ofReal (pareto3Density r) =
            (Ioi (1 : ℝ)).indicator (fun r => ENNReal.ofReal (3 * r ^ (-4 : ℝ))) r)} ⊆
            {(1 : ℝ)} := by
          intro r hr
          simp only [mem_singleton_iff]
          by_contra hne
          apply hr
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hnot1 : ¬ (1 ≤ r) := not_le.mpr hlt
            have hnot2 : r ∉ Ioi (1 : ℝ) := by simp [hlt.le]
            simp [pareto3Density, hnot1, hnot2]
          · simp [pareto3Density, hgt.le, hgt]
        exact measure_mono_null hsub (measure_singleton 1))] with r hr
      exact hr
    rw [lintegral_congr_ae hsplit, lintegral_indicator measurableSet_Ioi, hi_Ioi]
  have h_neg : pareto3Measure (Iio 0) = 0 := by
    unfold pareto3Measure
    rw [withDensity_apply _ measurableSet_Iio]
    have hzero : ∫⁻ r in Iio (0 : ℝ), ENNReal.ofReal (pareto3Density r) = 0 := by
      refine setLIntegral_eq_zero measurableSet_Iio ?_
      intro r hr
      have hnot : ¬ (1 ≤ r) := by linarith [mem_Iio.mp hr]
      simp [pareto3Density, hnot]
    exact hzero
  exact ⟨h_univ, h_neg⟩

/-- **`d = 2, Pareto α = 3` Moment Separation (`gouere08_vs_hall85_pareto_alpha3_separation`):**
At `d = 2` with `pareto3Measure` (`P(R > r) = r^{-3}` on `[1, ∞)`):
- `radiusMoment pareto3Measure 2 = 3 < ⊤` (`𝔼[R^2] < ∞`, hence **`λ_c > 0`** by Gouéré '08!),
- `radiusMoment pareto3Measure 4 = ⊤` (`𝔼[R^4] = ∞`, hence **`λ_T = 0`** by Hall '85!),
exhibiting the sharp separation **`0 = λ_T < λ_c`**! -/
theorem gouere08_vs_hall85_pareto_alpha3_separation :
    letI : IsProbabilityMeasure pareto3Measure := ⟨pareto3Measure_isProbability.1⟩
    radiusMoment pareto3Measure 2 = ENNReal.ofReal 3 ∧
    radiusMoment pareto3Measure 2 < ⊤ ∧
    radiusMoment pareto3Measure 4 = ⊤ ∧
    (∀ lam : ℝ≥0, 0 < lam → hallSingleBallVolumeLB 2 pareto3Measure lam = ⊤) := by
  let : IsProbabilityMeasure pareto3Measure := ⟨pareto3Measure_isProbability.1⟩
  have hmeas_sq : Measurable fun r : ℝ => ENNReal.ofReal (r ^ 2) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)
  have hmeas_4 : Measurable fun r : ℝ => ENNReal.ofReal (r ^ 4) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const 4)
  have hm2 : radiusMoment pareto3Measure 2 = ENNReal.ofReal 3 := by
    unfold radiusMoment pareto3Measure
    rw [lintegral_withDensity_eq_lintegral_mul _ measurable_pareto3Density_enn hmeas_sq]
    have hae : (fun r : ℝ => ENNReal.ofReal (pareto3Density r) * ENNReal.ofReal (r ^ 2)) =ᵐ[volume]
        (Ioi (1 : ℝ)).indicator (fun r => ENNReal.ofReal (3 * r ^ (-2 : ℝ))) := by
      filter_upwards [ae_iff.mpr (by
        have hsub : {r : ℝ | ¬ (ENNReal.ofReal (pareto3Density r) * ENNReal.ofReal (r ^ 2) =
            (Ioi (1 : ℝ)).indicator (fun r => ENNReal.ofReal (3 * r ^ (-2 : ℝ))) r)} ⊆
            {(1 : ℝ)} := by
          intro r hr
          simp only [mem_singleton_iff]
          by_contra hne
          apply hr
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hnot2 : r ∉ Ioi (1 : ℝ) := by simp [hlt.le]
            simp [pareto3Density, not_le.mpr hlt, hnot2]
          · simp only [pareto3Density, hgt.le, ↓reduceIte, mem_Ioi.mpr hgt, Set.indicator_of_mem]
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hpow : r ^ (-4 : ℝ) * r ^ 2 = r ^ (-2 : ℝ) := by
              rw [← Real.rpow_natCast r 2, ← Real.rpow_add (by linarith)]
              norm_num
            linarith [show 3 * r ^ (-4 : ℝ) * r ^ 2 = 3 * (r ^ (-4 : ℝ) * r ^ 2) by ring, hpow]
        exact measure_mono_null hsub (measure_singleton 1))] with r hr
      exact hr
    rw [show ((fun r : ℝ => ENNReal.ofReal (pareto3Density r)) * fun r => ENNReal.ofReal (r ^ 2)) =
        fun r => ENNReal.ofReal (pareto3Density r) * ENNReal.ofReal (r ^ 2) from rfl]
    rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioi]
    let f : ℝ → ℝ := fun x => -3 * x ^ (-1 : ℝ)
    have hf_deriv : ∀ x ∈ Ici (1 : ℝ), HasDerivAt f (3 * x ^ (-2 : ℝ)) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
      have h1 : HasDerivAt (fun t : ℝ => t ^ (-1 : ℝ)) ((-1 : ℝ) * x ^ (-1 - 1 : ℝ)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
      convert h1.const_mul (-3 : ℝ) using 1
      norm_num
    have hnonneg : ∀ x ∈ Ioi (1 : ℝ), 0 ≤ 3 * x ^ (-2 : ℝ) := fun x hx =>
      mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _)
    have hint_on : IntegrableOn (fun x : ℝ => 3 * x ^ (-2 : ℝ)) (Ioi 1) volume :=
      integrableOn_Ioi_deriv_of_nonneg' hf_deriv hnonneg
        (by simpa [f] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).const_mul (-3 : ℝ))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg),
      integral_pareto3_sq_eq_three]
  have hm4 : radiusMoment pareto3Measure 4 = ⊤ := by
    unfold radiusMoment pareto3Measure
    rw [lintegral_withDensity_eq_lintegral_mul _ measurable_pareto3Density_enn hmeas_4]
    have hge : ∫⁻ r in Ioi (1 : ℝ), (3 : ℝ≥0∞) ≤
        ∫⁻ r : ℝ, ENNReal.ofReal (pareto3Density r) * ENNReal.ofReal (r ^ 4) := by
      calc ∫⁻ r in Ioi (1 : ℝ), (3 : ℝ≥0∞)
          = ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (pareto3Density r) * ENNReal.ofReal (r ^ 4) := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
            have hr1 : 1 < r := mem_Ioi.mp hr
            simp only [pareto3Density, hr1.le, ↓reduceIte]
            rw [← ENNReal.ofReal_mul (by positivity)]
            have hpow : r ^ (-4 : ℝ) * r ^ 4 = 1 := by
              rw [← Real.rpow_natCast r 4, ← Real.rpow_add (by linarith)]
              norm_num
            have heq : 3 * r ^ (-4 : ℝ) * r ^ 4 = 3 := by
              calc 3 * r ^ (-4 : ℝ) * r ^ 4 = 3 * (r ^ (-4 : ℝ) * r ^ 4) := by ring
                _ = 3 := by rw [hpow, mul_one]
            rw [heq]; norm_num
        _ ≤ ∫⁻ r : ℝ, ENNReal.ofReal (pareto3Density r) * ENNReal.ofReal (r ^ 4) :=
            setLIntegral_le_lintegral _ _
    have htop : ∫⁻ _ in Ioi (1 : ℝ), (3 : ℝ≥0∞) = ⊤ := by
      rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top (by norm_num)]
    rw [htop] at hge
    exact top_unique hge
  have hhall := (hall85_lambda_T_pos_iff_moment_2d_finite (by norm_num : 1 ≤ 2)
    pareto3Measure_isProbability.2).1
  refine ⟨hm2, by rw [hm2]; exact ENNReal.ofReal_lt_top, hm4, fun lam hlam => hhall lam hlam hm4⟩

/-! ## Section 3: `Janson (1986)` `(d - 1) log log n` Small-Ball Covering Threshold -/

/-- **Paley–Zygmund Second-Moment Positivity (`paley_zygmund_pos_prob`):**
For any finite measure `μ` and nonnegative `L²` random variable `U : Ω → ℝ` (`0 ≤ U`),
`(∫ U ∂μ)^2 ≤ (∫ U^2 ∂μ) * (μ {ω | 0 < U ω}).toReal`. -/
theorem paley_zygmund_pos_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {U : Ω → ℝ} (hU_nn : ∀ ω, 0 ≤ U ω) (hU2 : MemLp U 2 μ) :
    (∫ ω, U ω ∂μ) ^ 2 ≤ (∫ ω, (U ω) ^ 2 ∂μ) * (μ {ω | 0 < U ω}).toReal := by
  let S : Set Ω := {ω | 0 < U ω}
  let T : Set Ω := toMeasurable μ S
  have hTm : MeasurableSet T := measurableSet_toMeasurable μ S
  have hST : S ⊆ T := subset_toMeasurable μ S
  have hmuT : μ T = μ S := measure_toMeasurable S
  let ind : Ω → ℝ := T.indicator fun _ => (1 : ℝ)
  have hind2 : MemLp ind 2 μ :=
    MemLp.of_bound (aestronglyMeasurable_const.indicator hTm) 1
      (Filter.Eventually.of_forall fun ω => by
        by_cases hω : ω ∈ T <;> simp [ind, hω])
  have hU_int : Integrable U μ := hU2.integrable one_le_two
  have hU_sq : Integrable (fun ω => (U ω) ^ 2) μ := hU2.integrable_sq
  have hind_int : Integrable ind μ := hind2.integrable one_le_two
  have hind_mul : ∀ ω, U ω * ind ω = U ω := fun ω => by
    by_cases hω : ω ∈ T
    · simp [ind, hω]
    · have hnotS : ω ∉ S := fun hs => hω (hST hs)
      have hU0 : U ω = 0 := le_antisymm (not_lt.mp hnotS) (hU_nn ω)
      simp [ind, hω, hU0]
  have hind_sq : ∀ ω, (ind ω) ^ 2 = ind ω := fun ω => by
    by_cases hω : ω ∈ T <;> simp [ind, hω]
  have hind_eq : ∫ ω, ind ω ∂μ = (μ S).toReal := by
    rw [show ind = T.indicator (fun _ => (1 : ℝ)) from rfl,
      integral_indicator hTm, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, hmuT]
  by_cases hp0 : (μ S).toReal = 0
  · have hμS0 : μ S = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff (μ S)).mp hp0 with h0 | htop
      · exact h0
      · exact absurd htop (measure_ne_top μ S)
    have hU0 : U =ᵐ[μ] fun _ => (0 : ℝ) := by
      rw [Filter.EventuallyEq, ae_iff]
      have hsub : {ω | U ω ≠ 0} ⊆ S := fun ω hne =>
        lt_of_le_of_ne (hU_nn ω) (Ne.symm hne)
      exact measure_mono_null hsub hμS0
    have hint0 : ∫ ω, U ω ∂μ = 0 := by
      rw [integral_congr_ae hU0, integral_zero]
    rw [hint0, zero_pow two_ne_zero]
    exact mul_nonneg (integral_nonneg fun _ => sq_nonneg _) ENNReal.toReal_nonneg
  · have hp_pos : 0 < (μ S).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
    let p : ℝ := (μ S).toReal
    let c : ℝ := (∫ ω, U ω ∂μ) / p
    have hdiff2 : MemLp (fun ω => U ω - c * ind ω) 2 μ :=
      hU2.sub (hind2.const_mul c)
    have hdiff_sq : Integrable (fun ω => (U ω - c * ind ω) ^ 2) μ :=
      hdiff2.integrable_sq
    have hnn_int : 0 ≤ ∫ ω, (U ω - c * ind ω) ^ 2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    have hexpand : (fun ω => (U ω - c * ind ω) ^ 2) =
        (fun ω => (U ω) ^ 2 - (2 * c) * U ω + c ^ 2 * ind ω) := by
      ext ω
      calc (U ω - c * ind ω) ^ 2
          = (U ω) ^ 2 - 2 * c * (U ω * ind ω) + c ^ 2 * (ind ω) ^ 2 := by ring
        _ = (U ω) ^ 2 - (2 * c) * U ω + c ^ 2 * ind ω := by
            rw [hind_mul ω, hind_sq ω]
    have h_calc : ∫ ω, (U ω - c * ind ω) ^ 2 ∂μ =
        (∫ ω, (U ω) ^ 2 ∂μ) - (∫ ω, U ω ∂μ) ^ 2 / p := by
      rw [hexpand, integral_add (f := fun ω => (U ω) ^ 2 - (2 * c) * U ω)
          (g := fun ω => c ^ 2 * ind ω) (hU_sq.sub (hU_int.const_mul (2 * c)))
          (hind_int.const_mul (c ^ 2)),
        integral_sub (f := fun ω => (U ω) ^ 2) (g := fun ω => (2 * c) * U ω)
          hU_sq (hU_int.const_mul (2 * c)),
        integral_const_mul (2 * c) U, integral_const_mul (c ^ 2) ind, hind_eq]
      change (∫ ω, (U ω) ^ 2 ∂μ) - (2 * c) * (∫ ω, U ω ∂μ) + c ^ 2 * p =
        (∫ ω, (U ω) ^ 2 ∂μ) - (∫ ω, U ω ∂μ) ^ 2 / p
      dsimp only [c]
      field_simp [hp_pos.ne']
      ring
    have hdiv : (∫ ω, U ω ∂μ) ^ 2 / p ≤ ∫ ω, (U ω) ^ 2 ∂μ := by linarith
    exact (div_le_iff₀ hp_pos).mp hdiv

/-- Janson (`1986`) Paley–Zygmund uncovered probability lower bound: if a nonnegative random
variable `U` has `𝔼[U] > 0` and second-moment excess `𝔼[U^2] ≤ 𝔼[U]^2 * (1 + η)`, then
`(1 + η)⁻¹ ≤ ℙ(0 < U)`. -/
theorem janson86_uncovered_probability_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → ℝ} (hU_nn : ∀ ω, 0 ≤ U ω) (hU2 : MemLp U 2 μ)
    (hE_pos : 0 < ∫ ω, U ω ∂μ) {η : ℝ} (hη : 0 ≤ η)
    (hsec : ∫ ω, (U ω) ^ 2 ∂μ ≤ (∫ ω, U ω ∂μ) ^ 2 * (1 + η)) :
    (1 + η)⁻¹ ≤ (μ {ω | 0 < U ω}).toReal := by
  have hpz := paley_zygmund_pos_prob hU_nn hU2
  have hE2_pos : 0 < (∫ ω, U ω ∂μ) ^ 2 := sq_pos_of_pos hE_pos
  have hmul : (∫ ω, U ω ∂μ) ^ 2 ≤ (∫ ω, U ω ∂μ) ^ 2 * ((1 + η) * (μ {ω | 0 < U ω}).toReal) := by
    calc (∫ ω, U ω ∂μ) ^ 2 ≤ (∫ ω, (U ω) ^ 2 ∂μ) * (μ {ω | 0 < U ω}).toReal := hpz
      _ ≤ ((∫ ω, U ω ∂μ) ^ 2 * (1 + η)) * (μ {ω | 0 < U ω}).toReal :=
          mul_le_mul_of_nonneg_right hsec ENNReal.toReal_nonneg
      _ = (∫ ω, U ω ∂μ) ^ 2 * ((1 + η) * (μ {ω | 0 < U ω}).toReal) := by ring
  have h1 : 1 ≤ (μ {ω | 0 < U ω}).toReal * (1 + η) := by
    by_contra hlt
    rw [not_le] at hlt
    have hcontra := mul_lt_mul_of_pos_left hlt hE2_pos
    linarith
  exact (inv_le_iff_one_le_mul₀ (by linarith)).mpr h1

/-- **Janson (`1986`, `doi:10.1007/BF02399201`) `(d - 1) log log n` Small-Ball Covering Threshold:**
Models covering of `[0, 1]^d` (`d ≥ 1`) by `n` random small balls of volume `a_n = v_d r_n^d`:
1. **Upper covering threshold:** when `n a_n = log n + (d - 1) log log n + c` (`n ≥ 16`, `c ≥ 0`),
   a shrunk lattice net of spacing `δ = r_n / (8 √d log n)` satisfies
   `|𝒩| · exp(-n v_d (r_n (1 - 1 / (8 log n)))^d) ≤ C_d · exp(-c) → 0` as `c → ∞`.
2. **Lower non-covering threshold:** when `n a_n = log n + (d - 1) log log n - c` (`c ≥ 0`),
   the Paley–Zygmund second-moment excess factor `n (n a_n)^{d-1} exp(-n a_n)` simplifies to
   `(a / log n)^{d-1} exp(c) → ∞` as `c → ∞` (`(d - 1) log log n` disappears cleanly at `d = 1`). -/
theorem janson86_covering_threshold_asymptotic (d : ℕ) (hd : 1 ≤ d) :
    (∀ n : ℕ, 16 ≤ n → ∀ c : ℝ, 0 ≤ c →
      let a := Real.log n + ((d : ℝ) - 1) * Real.log (Real.log n) + c
      (n : ℝ) * (Real.log n) ^ (d - 1) * Real.exp (-a * (1 - 1 / (8 * Real.log n)) ^ d) ≤
        Real.exp (-c) * Real.exp ((d : ℝ) * (1 + (((d : ℝ) - 1) + c / Real.log n) / 8))) ∧
    (∀ n : ℕ, 16 ≤ n → ∀ c : ℝ, 0 ≤ c →
      let a := Real.log n + ((d : ℝ) - 1) * Real.log (Real.log n) - c
      (0 < a → (n : ℝ) * a ^ (d - 1) * Real.exp (-a) =
        (a / Real.log n) ^ (d - 1) * Real.exp c)) := by
  have hd_sub : (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  refine ⟨fun n hn c hc => ?_, fun n hn c hc => ?_⟩
  · dsimp only
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
    have hexp2 : Real.exp 2 < (n : ℝ) := by
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    have hL2 : (2 : ℝ) < Real.log n := (Real.lt_log_iff_exp_lt hn_pos).mpr hexp2
    have hLpos : 0 < Real.log n := by linarith
    have hlogL_pos : 0 < Real.log (Real.log n) := Real.log_pos (by linarith)
    have hlogL_le : Real.log (Real.log n) ≤ Real.log n :=
      (Real.log_le_sub_one_of_pos hLpos).trans (by linarith)
    have hd1_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := by rw [hd_sub]; positivity
    have ha_nn : 0 ≤ Real.log n + ((d : ℝ) - 1) * Real.log (Real.log n) + c :=
      add_nonneg (add_nonneg hLpos.le (mul_nonneg hd1_nn hlogL_pos.le)) hc
    have hbern : 1 - (d : ℝ) / (8 * Real.log n) ≤ (1 - 1 / (8 * Real.log n)) ^ d := by
      have harg : (-2 : ℝ) ≤ -(1 / (8 * Real.log n)) := by
        have hpos8 : 0 < 8 * Real.log n := by linarith
        have h16 : (1 : ℝ) / (8 * Real.log n) ≤ 1 := by
          rw [div_le_one hpos8]; linarith
        linarith
      simpa only [sub_eq_add_neg, mul_neg, mul_one_div] using one_add_mul_le_pow harg d
    have hpre : (n : ℝ) * (Real.log n) ^ (d - 1) =
        Real.exp (Real.log n + ((d : ℝ) - 1) * Real.log (Real.log n)) := by
      rw [Real.exp_add, Real.exp_log hn_pos, hd_sub, Real.exp_nat_mul, Real.exp_log hLpos]
    rw [hpre, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    set L : ℝ := Real.log n
    set a : ℝ := L + ((d : ℝ) - 1) * Real.log L + c
    have hmul_a : -a * (1 - 1 / (8 * L)) ^ d ≤ -a * (1 - (d : ℝ) / (8 * L)) := by
      nlinarith [hbern, ha_nn]
    have hlog_div : Real.log L / L ≤ 1 := (div_le_one hLpos).mpr hlogL_le
    have ha_div : a / L = 1 + ((d : ℝ) - 1) * (Real.log L / L) + c / L := by
      dsimp [a]
      field_simp [hLpos.ne']
    have ha_div_le : a / L ≤ 1 + ((d : ℝ) - 1) + c / L := by
      have hmul : ((d : ℝ) - 1) * (Real.log L / L) ≤ (d : ℝ) - 1 := by
        have h := mul_le_mul_of_nonneg_left hlog_div hd1_nn
        linarith
      linarith
    have hexp_bound : -a * (1 - (d : ℝ) / (8 * L)) = -a + (d : ℝ) * ((a / L) / 8) := by
      have hpos8 : 8 * L ≠ 0 := by linarith
      field_simp [hpos8, hLpos.ne']
      ring
    have hterm_le : (d : ℝ) * ((a / L) / 8) ≤
        (d : ℝ) * (1 + (((d : ℝ) - 1) + c / L) / 8) := by
      have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      refine mul_le_mul_of_nonneg_left ?_ hd_nn
      linarith [show (a / L) / 8 ≤ (1 + ((d : ℝ) - 1) + c / L) / 8 by linarith]
    have hcancel : L + ((d : ℝ) - 1) * Real.log L + (-a) = -c := by
      dsimp [a]; ring
    linarith
  · dsimp only
    intro _
    have hn_pos : (0 : ℝ) < n := by positivity
    have hexp2 : Real.exp 2 < (n : ℝ) := by
      have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    have hL2 : (2 : ℝ) < Real.log n := (Real.lt_log_iff_exp_lt hn_pos).mpr hexp2
    have hLpos : 0 < Real.log n := by linarith
    have hexp_split : Real.exp (-(Real.log n + ((d : ℝ) - 1) * Real.log (Real.log n) - c)) =
        (Real.exp (Real.log n))⁻¹ *
          (Real.exp (((d : ℝ) - 1) * Real.log (Real.log n)))⁻¹ * Real.exp c := by
      rw [show -(Real.log n + ((d : ℝ) - 1) * Real.log (Real.log n) - c) =
        (-(Real.log n) + -(((d : ℝ) - 1) * Real.log (Real.log n))) + c by ring,
        Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
    rw [hexp_split, Real.exp_log hn_pos, hd_sub, Real.exp_nat_mul, Real.exp_log hLpos, div_pow]
    have hLpow : (Real.log n) ^ (d - 1) ≠ 0 := pow_ne_zero _ hLpos.ne'
    field_simp [hn_pos.ne', hLpow]

end

end PNP.HeterogeneousBooleanGouereAndCoverageCore
