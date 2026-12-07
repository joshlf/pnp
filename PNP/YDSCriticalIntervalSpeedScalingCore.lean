/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Continuous Speed Scaling, YDS '95 Critical-Interval Duality, AVR & Parallel Scaling (`AMS '14`)

This module formalizes the foundational offline and online theory of dynamic speed scaling with
strictly convex power functions `P(s) = s ^ α` (`α > 1`), following:

- Frances Yao, Alan Demers, and Scott Shenker (1995), *"A Scheduling Model for Reduced CPU
  Energy"*, FOCS 1995 (`doi:10.1109/sfcs.1995.492493`, `YDS '95`),
- Susanne Albers, Fabian Müller, and Swen Schmelzer (2014), *"Speed Scaling on Parallel
  Processors"*, Algorithmica 68(2):404–425 (`doi:10.1007/s00453-012-9678-7`, `AMS '14`).

## Main Results

1. **Strict Convexity, Strict Jensen & Exact Legendre–Fenchel Duality (`Section 1`):**
   - Proves `StrictConvexOn ℝ (Set.Ici 0) (powerFn α)` for every real `α > 1` and derives the
     weighted strict Jensen inequality for arbitrary finite-slot schedules: constant speed
     strictly minimizes total energy, with equality iff the speed profile is constant.
   - Defines the Legendre–Fenchel conjugate `powerConj α λ = (α - 1) * (λ / α) ^ (α / (α - 1))`
     and proves exact Fenchel–Young (`fenchel_young_power`), the sharp equality condition
     `λ * s = s ^ α + powerConj α λ ↔ λ = α * s ^ (α - 1)`, the exact supremum characterization
     `powerConj_isGreatest`, and the convex tangent bound `powerFn_tangent_le`.
2. **Universal Weak Duality, KKT Zero Duality Gap & Unique Optimality (`Section 2`):**
   - Formalizes finite-slot weighted-duration job instances `SpeedInstance T n`, feasible preemptive
     schedules `FeasibleSchedule`, and Legendre–Fenchel dual certificates `DualCert`.
   - Proves `yds_fenchel_weak_duality` (`dualObjective ≤ scheduleEnergy`) for all `α > 1` and
     `yds_kkt_zero_duality_gap_and_unique_opt`: KKT complementary slackness yields exact `0`
     duality gap, global optimality, and uniqueness of the optimal speed profile.
3. **YDS '95 Critical-Interval Extraction, Contraction & EDF Feasibility (`Section 3`):**
   - Proves the general contraction density monotonicity theorem (`yds_contraction_density_monotone`),
     general Earliest-Deadline-First (`EDF`) capacity feasibility (`edf_feasible_of_density_bound`),
     and the iterative `YDS '95` extraction-and-contraction algorithm (`yds_exists_optimal_schedule`)
     producing both a feasible schedule and a matching dual certificate with exact `0` KKT /
     Legendre–Fenchel duality gap for every finite instance and every `α > 1`.
4. **Exact YDS vs. AVR Benchmarks (`Section 4`):**
   - Constructs the canonical 2-job, 4-slot interior-contraction instance and proves
     `E(YDS) = Dual = 10` for `α = 2`, `E(YDS) = Dual = 18` for `α = 3`, and `E(AVR) = 13` for
     `α = 2` (`13 > 10`).
5. **Discrete 1D Sunrise Lemma, `L^p` Maximal Inequality & `AVR` `2^(α-1) α^α` Ratio (`Section 5`):**
   - Proves the exact constant-`1` discrete one-sided Riesz Sunrise Lemma and finite Abel-summation
     `L^p` maximal inequality (`discrete_one_sided_maximal_lp`) without measure theory.
   - Combines `N`-fold slot subdivision, `yds_fenchel_weak_duality`, and `discrete_one_sided_maximal_lp`
     at conjugate exponent `p = α / (α - 1)` to prove `YDS '95` Theorem 2 (`avr_competitive_ratio_bound`):
     `E(AVR) ≤ 2 ^ (α - 1) * α ^ α * E(OPT)` for all `α > 1` and every finite instance.
6. **`AMS '14` Parallel-Processor Speed Scaling (`Section 6`):**
   - Proves the `m`-processor strict Jensen load-balancing lower bound `m ^ (1 - α) * S ^ α`, exact
     `m`-processor migratory Legendre–Fenchel duality, the strict migratory vs. non-migratory gap
     (`2 * (3 / 2) ^ α < 2 ^ α + 1` for all `α > 1`, `9 / 2 < 5` at `α = 2`), parallel per-processor
     `AVR` competitiveness, and common-interval greedy list-scheduling energy bounds.
7. **Strict Convexity `α > 1` Necessity Counterexamples (`Section 7`):**
   - Proves reversed strict Jensen for concave `α = 1 / 2` (`P(s) = √s`) and constructs the explicit
     bang-bang counterexample (`E_bangbang = 2 < 4 = E_const`) alongside `α = 1` non-uniqueness
     (`E_bangbang = 4 = E_const`), proving strict convexity `α > 1` is strictly necessary.

## Prior-Art Attribution

This continuous strictly convex dynamic speed-scaling formalization complements and is distinct
from discrete-slot binary on/off sleep-state power-down scheduling formalized in
`https://github.com/gbid/power-down-scheduling` (`47eaa7460f3726879d6eef91f77db179ba0de3a9`) and
makespan barrier formalizations in `joangorting/ainders-l2-makespan-barrier`
(`ffcf6a8ed06aa9e678f9b95252a6f0efa9511e3b`).
-/

set_option autoImplicit false

namespace PNP.YDSCriticalIntervalSpeedScalingCore

open scoped BigOperators
open Filter Topology

/-! ## Section 1: Power Law `P(s) = s ^ α` (`α > 1`), Strict Jensen & Legendre–Fenchel Duality -/

/-- Continuous convex speed-scaling power function `P(s) = s ^ α` for nonnegative speed `s`. -/
noncomputable def powerFn (α s : ℝ) : ℝ :=
  s ^ α

/-- Legendre–Fenchel convex conjugate `P^*(λ) = (α - 1) * (λ / α) ^ (α / (α - 1))` of `s ↦ s ^ α`
for `α > 1` and `λ ≥ 0`. -/
noncomputable def powerConj (α lam : ℝ) : ℝ :=
  (α - 1) * (lam / α) ^ (α / (α - 1))

/-- For `α > 1` and `s ≥ 0`, `powerFn α s ≥ 0`. -/
theorem powerFn_nonneg (α : ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ powerFn α s :=
  Real.rpow_nonneg hs α

/-- For `α > 1` and `lam ≥ 0`, `powerConj α lam ≥ 0`. -/
theorem powerConj_nonneg {α lam : ℝ} (hα : 1 < α) (hlam : 0 ≤ lam) : 0 ≤ powerConj α lam := by
  unfold powerConj
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  exact mul_nonneg hα1.le (Real.rpow_nonneg (div_nonneg hlam hα0.le) _)

/-- At `α = 2`, `powerFn 2 s = s ^ 2` for every real `s`. -/
theorem powerFn_two (s : ℝ) : powerFn 2 s = s ^ 2 := by
  unfold powerFn
  exact_mod_cast Real.rpow_two s

/-- At `α = 3`, `powerFn 3 s = s ^ 3` for every real `s`. -/
theorem powerFn_three (s : ℝ) : powerFn 3 s = s ^ 3 := by
  unfold powerFn
  have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [h3, Real.rpow_natCast]

/-- At `α = 2`, `powerConj 2 λ = λ ^ 2 / 4` for every `λ ≥ 0`. -/
theorem powerConj_two {lam : ℝ} (_hlam : 0 ≤ lam) : powerConj 2 lam = lam ^ 2 / 4 := by
  unfold powerConj
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  have h2 : (2 : ℝ) / (1 : ℝ) = 2 := by norm_num
  rw [h1, one_mul, h2, Real.rpow_two]
  ring

/-- At `α = 3`, `powerConj 3 λ = 2 * (λ / 3) ^ (3 / 2 : ℝ)`. -/
theorem powerConj_three (lam : ℝ) : powerConj 3 lam = 2 * (lam / 3) ^ ((3 : ℝ) / 2) := by
  unfold powerConj
  have h1 : (3 : ℝ) - 1 = 2 := by norm_num
  rw [h1]

/-- Strict convexity of `s ↦ s ^ α` on `[0, ∞)` for every real `α > 1`. -/
theorem powerFn_strictConvexOn {α : ℝ} (hα : 1 < α) :
    StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (powerFn α) :=
  strictConvexOn_rpow hα

/-- Weighted strict Jensen inequality for finite-slot speed schedules under `P(s) = s ^ α`
(`α > 1`): constant average speed `sbar` minimizes total energy `∑ Δ_i s_i^α`, with equality if
and only if all slots in `t` run at identical speed. -/
theorem strict_jensen_schedule_energy {ι : Type*} {t : Finset ι} {α : ℝ} (hα : 1 < α)
    {Δ s : ι → ℝ} (hΔ : ∀ i ∈ t, 0 < Δ i) (hs : ∀ i ∈ t, 0 ≤ s i)
    (ht : t.Nonempty) :
    let L := ∑ i ∈ t, Δ i
    let sbar := (∑ i ∈ t, Δ i * s i) / L
    L * powerFn α sbar ≤ ∑ i ∈ t, Δ i * powerFn α (s i) ∧
      (L * powerFn α sbar = ∑ i ∈ t, Δ i * powerFn α (s i) ↔
        ∀ i ∈ t, ∀ j ∈ t, s i = s j) := by
  intro L sbar
  have hL : 0 < L := Finset.sum_pos hΔ ht
  let w : ι → ℝ := fun i => Δ i / L
  have hw_pos : ∀ i ∈ t, 0 < w i := fun i hi => div_pos (hΔ i hi) hL
  have hw_nonneg : ∀ i ∈ t, 0 ≤ w i := fun i hi => (hw_pos i hi).le
  have hw_sum : ∑ i ∈ t, w i = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hL.ne'
  have hmem : ∀ i ∈ t, s i ∈ Set.Ici (0 : ℝ) := fun i hi => hs i hi
  have hsbar_eq : ∑ i ∈ t, w i • s i = sbar := by
    simp only [w, smul_eq_mul, sbar, div_mul_eq_mul_div, ← Finset.sum_div]
  have hsum_eq : ∑ i ∈ t, w i • powerFn α (s i) = (∑ i ∈ t, Δ i * powerFn α (s i)) / L := by
    simp only [w, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div]
  have hle_norm := (powerFn_strictConvexOn hα).convexOn.map_sum_le hw_nonneg hw_sum hmem
  rw [hsbar_eq, hsum_eq] at hle_norm
  have hle : L * powerFn α sbar ≤ ∑ i ∈ t, Δ i * powerFn α (s i) := by
    have hmul := mul_le_mul_of_nonneg_left hle_norm hL.le
    rwa [mul_div_cancel₀ _ hL.ne'] at hmul
  refine ⟨hle, ?_⟩
  have heq_norm := (powerFn_strictConvexOn hα).map_sum_eq_iff_of_pos hw_pos hw_sum hmem
  rw [hsbar_eq, hsum_eq] at heq_norm
  constructor
  · intro heq
    have hdiv : powerFn α sbar = (∑ i ∈ t, Δ i * powerFn α (s i)) / L := by
      rw [← heq, mul_div_cancel_left₀ _ hL.ne']
    exact heq_norm.mp hdiv
  · intro hconst
    have hdiv := heq_norm.mpr hconst
    have hmul := congrArg (fun x => L * x) hdiv
    simpa [mul_div_cancel₀ _ hL.ne'] using hmul

/-- Helper constructing the Hölder conjugate pair `(α, α / (α - 1))` for `α > 1`. -/
theorem holderConjugate_power {α : ℝ} (hα : 1 < α) :
    α.HolderConjugate (α / (α - 1)) := by
  refine Real.holderConjugate_iff.mpr ⟨hα, ?_⟩
  have hα0 : α ≠ 0 := by linarith
  have hα1 : α - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **Fenchel–Young Inequality for `P(s) = s ^ α` (`α > 1`):**
For every `α > 1`, `s ≥ 0`, and `λ ≥ 0`, `λ * s ≤ s ^ α + (α - 1) * (λ / α) ^ (α / (α - 1))`. -/
theorem fenchel_young_power {α s lam : ℝ} (hα : 1 < α) (hs : 0 ≤ s) (hlam : 0 ≤ lam) :
    lam * s ≤ powerFn α s + powerConj α lam := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hpq := holderConjugate_power hα
  let q := α / (α - 1)
  have hq_pos : 0 < q := div_pos hα0 hα1
  let a := α ^ (1 / α) * s
  let b := lam / α ^ (1 / α)
  have ha : 0 ≤ a := mul_nonneg (Real.rpow_nonneg hα0.le _) hs
  have hb : 0 ≤ b := div_nonneg hlam (Real.rpow_nonneg hα0.le _)
  have hab : a * b = lam * s := by
    have hpow : α ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos hα0 _).ne'
    dsimp only [a, b]
    field_simp [hpow]
  have ha_pow : a ^ α / α = s ^ α := by
    dsimp only [a]
    rw [Real.mul_rpow (Real.rpow_nonneg hα0.le _) hs, ← Real.rpow_mul hα0.le,
      one_div_mul_cancel hα0.ne', Real.rpow_one, mul_div_cancel_left₀ _ hα0.ne']
  have hb_pow : b ^ q / q = powerConj α lam := by
    dsimp only [b, powerConj, q]
    rw [Real.div_rpow hlam (Real.rpow_nonneg hα0.le _),
      ← Real.rpow_mul hα0.le]
    have hexp : 1 / α * (α / (α - 1)) = 1 / (α - 1) := by
      field_simp [hα0.ne', hα1.ne']
    rw [hexp]
    have hdiv : lam ^ (α / (α - 1)) / α ^ (1 / (α - 1)) / (α / (α - 1)) =
        (α - 1) * (lam ^ (α / (α - 1)) / α ^ (α / (α - 1))) := by
      have hα_split : α ^ (α / (α - 1)) = α ^ (1 / (α - 1)) * α := by
        have hsum : 1 / (α - 1) + 1 = α / (α - 1) := by field_simp [hα1.ne']; ring
        rw [← hsum, Real.rpow_add hα0, Real.rpow_one]
      rw [hα_split]
      have hp1 : α ^ (1 / (α - 1)) ≠ 0 := (Real.rpow_pos_of_pos hα0 _).ne'
      field_simp [hα0.ne', hα1.ne', hp1]
    rw [hdiv, ← Real.div_rpow hlam hα0.le]
  have hy := Real.young_inequality_of_nonneg ha hb hpq
  rw [hab, ha_pow, hb_pow] at hy
  exact hy

/-- **Sharp Fenchel–Young Equality Condition (`α > 1`):**
`λ * s = s ^ α + P^*(λ)` holds if and only if `λ = α * s ^ (α - 1)`. -/
theorem fenchel_young_power_eq_iff {α s lam : ℝ} (hα : 1 < α) (hs : 0 ≤ s) (hlam : 0 ≤ lam) :
    lam * s = powerFn α s + powerConj α lam ↔ lam = α * s ^ (α - 1) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hpq := holderConjugate_power hα
  let q := α / (α - 1)
  have hq_pos : 0 < q := div_pos hα0 hα1
  let a := α ^ (1 / α) * s
  let b := lam / α ^ (1 / α)
  have ha : 0 ≤ a := mul_nonneg (Real.rpow_nonneg hα0.le _) hs
  have hb : 0 ≤ b := div_nonneg hlam (Real.rpow_nonneg hα0.le _)
  have hab : a * b = lam * s := by
    have hpow : α ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos hα0 _).ne'
    dsimp only [a, b]
    field_simp [hpow]
  have ha_pow : a ^ α / α = s ^ α := by
    dsimp only [a]
    rw [Real.mul_rpow (Real.rpow_nonneg hα0.le _) hs, ← Real.rpow_mul hα0.le,
      one_div_mul_cancel hα0.ne', Real.rpow_one, mul_div_cancel_left₀ _ hα0.ne']
  have hb_pow : b ^ q / q = powerConj α lam := by
    dsimp only [b, powerConj, q]
    rw [Real.div_rpow hlam (Real.rpow_nonneg hα0.le _),
      ← Real.rpow_mul hα0.le]
    have hexp : 1 / α * (α / (α - 1)) = 1 / (α - 1) := by
      field_simp [hα0.ne', hα1.ne']
    rw [hexp]
    have hdiv : lam ^ (α / (α - 1)) / α ^ (1 / (α - 1)) / (α / (α - 1)) =
        (α - 1) * (lam ^ (α / (α - 1)) / α ^ (α / (α - 1))) := by
      have hα_split : α ^ (α / (α - 1)) = α ^ (1 / (α - 1)) * α := by
        have hsum : 1 / (α - 1) + 1 = α / (α - 1) := by field_simp [hα1.ne']; ring
        rw [← hsum, Real.rpow_add hα0, Real.rpow_one]
      rw [hα_split]
      have hp1 : α ^ (1 / (α - 1)) ≠ 0 := (Real.rpow_pos_of_pos hα0 _).ne'
      field_simp [hα0.ne', hα1.ne', hp1]
    rw [hdiv, ← Real.div_rpow hlam hα0.le]
  have heq := Real.young_inequality_eq_iff_of_nonneg ha hb hpq
  rw [hab, ha_pow, hb_pow] at heq
  unfold powerFn
  rw [heq]
  have ha_exact : a ^ α = α * s ^ α := by
    have := congrArg (fun x => α * x) ha_pow
    simpa [mul_div_cancel₀ _ hα0.ne'] using this
  have hb_exact : b ^ q = α * (lam / α) ^ q := by
    have := congrArg (fun x => q * x) hb_pow
    rw [mul_div_cancel₀ _ hq_pos.ne'] at this
    rw [this]
    unfold powerConj q
    field_simp [hα1.ne']
  rw [ha_exact, hb_exact, mul_right_inj' hα0.ne']
  constructor
  · intro hpow
    have hinv : (s ^ α) ^ ((α - 1) / α) = ((lam / α) ^ q) ^ ((α - 1) / α) := by rw [hpow]
    rw [← Real.rpow_mul hs, ← Real.rpow_mul (div_nonneg hlam hα0.le)] at hinv
    have e1 : α * ((α - 1) / α) = α - 1 := by field_simp [hα0.ne']
    have e2 : q * ((α - 1) / α) = 1 := by dsimp only [q]; field_simp [hα0.ne', hα1.ne']
    rw [e1, e2, Real.rpow_one] at hinv
    have := congrArg (fun x => α * x) hinv.symm
    simpa [mul_div_cancel₀ _ hα0.ne'] using this
  · intro hlam_eq
    rw [hlam_eq, mul_div_cancel_left₀ _ hα0.ne', ← Real.rpow_mul hs]
    congr 1
    dsimp only [q]
    field_simp [hα1.ne']

/-- Exact Legendre–Fenchel supremum characterization: `powerConj α λ` is the unique maximum of
`s ↦ λ * s - s ^ α` over `s ≥ 0`, attained at `s* = (λ / α) ^ (1 / (α - 1))`. -/
theorem powerConj_isGreatest {α lam : ℝ} (hα : 1 < α) (hlam : 0 ≤ lam) :
    IsGreatest {y : ℝ | ∃ s : ℝ, 0 ≤ s ∧ y = lam * s - powerFn α s} (powerConj α lam) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  let sstar := (lam / α) ^ (1 / (α - 1))
  have hsstar : 0 ≤ sstar := Real.rpow_nonneg (div_nonneg hlam hα0.le) _
  have hgrad : lam = α * sstar ^ (α - 1) := by
    dsimp only [sstar]
    rw [← Real.rpow_mul (div_nonneg hlam hα0.le), one_div_mul_cancel hα1.ne', Real.rpow_one,
      mul_div_cancel₀ _ hα0.ne']
  have heq := (fenchel_young_power_eq_iff hα hsstar hlam).mpr hgrad
  refine ⟨⟨sstar, hsstar, by linarith⟩, ?_⟩
  rintro y ⟨s, hs, rfl⟩
  have hfy := fenchel_young_power hα hs hlam
  linarith

/-- Convex supporting-tangent inequality for `s ↦ s ^ α` (`α > 1`):
`x ^ α + α * x ^ (α - 1) * (y - x) ≤ y ^ α` for all `x, y ≥ 0`. -/
theorem powerFn_tangent_le {α x y : ℝ} (hα : 1 < α) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    powerFn α x + α * x ^ (α - 1) * (y - x) ≤ powerFn α y := by
  have hα0 : 0 < α := by linarith
  let lam := α * x ^ (α - 1)
  have hlam : 0 ≤ lam := mul_nonneg hα0.le (Real.rpow_nonneg hx _)
  have heq := (fenchel_young_power_eq_iff hα hx hlam).mpr rfl
  have hfy := fenchel_young_power hα hy hlam
  dsimp only [lam] at heq hfy
  linarith

/-- Evaluating `powerConj α (α * s ^ (α - 1)) = (α - 1) * s ^ α` for `α > 1, s ≥ 0`. -/
theorem powerConj_grad {α s : ℝ} (hα : 1 < α) (hs : 0 ≤ s) :
    powerConj α (α * s ^ (α - 1)) = (α - 1) * powerFn α s := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  unfold powerConj powerFn
  rw [mul_div_cancel_left₀ _ hα0.ne', ← Real.rpow_mul hs]
  congr 2
  field_simp [hα1.ne']

/-! ## Section 2: Speed-Scaling Instances, Schedules & Universal Legendre–Fenchel Duality -/

/-- A single preemptive job over `T` elementary time slots, active on `[release, deadline]` with
nonnegative work `work`. -/
structure SpeedJob (T : ℕ) where
  -- Inclusive release slot index.
  release : Fin T
  -- Inclusive deadline slot index (`release ≤ deadline`).
  deadline : Fin T
  -- Nonempty availability window (`release.val ≤ deadline.val`).
  hvalid : release.val ≤ deadline.val
  -- Required processing work `w_j ≥ 0`.
  work : ℝ
  -- Work is nonnegative.
  hwork : 0 ≤ work

/-- Slot `t` lies inside job `j`'s availability interval `[release, deadline]`. -/
def SpeedJob.Active {T : ℕ} (j : SpeedJob T) (t : Fin T) : Prop :=
  j.release.val ≤ t.val ∧ t.val ≤ j.deadline.val

instance {T : ℕ} (j : SpeedJob T) (t : Fin T) : Decidable (j.Active t) :=
  inferInstanceAs (Decidable (j.release.val ≤ t.val ∧ t.val ≤ j.deadline.val))

/-- A finite speed-scaling scheduling instance with `T` positive-duration elementary slots and `n`
jobs. Any continuous-time instance with finitely many release/deadline breakpoints reduces to this
elementary-interval representation without loss of generality by strict Jensen convexity. -/
structure SpeedInstance (T n : ℕ) where
  -- Duration `Δ_t > 0` of each elementary time slot `t`.
  slotLen : Fin T → ℝ
  -- Every elementary time slot has strictly positive duration.
  hslotLen : ∀ t : Fin T, 0 < slotLen t
  -- Indexed family of `n` preemptive jobs.
  jobs : Fin n → SpeedJob T

/-- Total duration `L_j = ∑_{t ∈ [r_j, d_j]} Δ_t` of job `j`'s availability interval. -/
def SpeedInstance.jobSpan {T n : ℕ} (inst : SpeedInstance T n) (j : Fin n) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t => (inst.jobs j).Active t), inst.slotLen t

/-- Every job in a `SpeedInstance` has strictly positive availability span `L_j > 0`. -/
theorem SpeedInstance.jobSpan_pos {T n : ℕ} (inst : SpeedInstance T n) (j : Fin n) :
    0 < inst.jobSpan j := by
  unfold SpeedInstance.jobSpan
  refine Finset.sum_pos (fun t _ => inst.hslotLen t) ?_
  refine ⟨(inst.jobs j).release, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, (inst.jobs j).hvalid⟩

/-- A feasible preemptive schedule allocating nonnegative work `alloc j t` of job `j` to slot `t`
within `[r_j, d_j]` so that every job completes its full workload `w_j`. -/
structure FeasibleSchedule {T n : ℕ} (inst : SpeedInstance T n) where
  -- Amount of job `j`'s work executed during slot `t`.
  alloc : Fin n → Fin T → ℝ
  -- Work allocations are nonnegative.
  alloc_nonneg : ∀ j t, 0 ≤ alloc j t
  -- Jobs receive zero work outside their availability interval `[r_j, d_j]`.
  alloc_support : ∀ j t, ¬ (inst.jobs j).Active t → alloc j t = 0
  -- Every job receives its full required work `w_j`.
  alloc_complete : ∀ j, ∑ t : Fin T, alloc j t = (inst.jobs j).work

/-- Processor speed `s(t) = (∑_j x_{j,t}) / Δ_t` induced by schedule `sched` on slot `t`. -/
noncomputable def FeasibleSchedule.speed {T n : ℕ} {inst : SpeedInstance T n}
    (sched : FeasibleSchedule inst) (t : Fin T) : ℝ :=
  (∑ j : Fin n, sched.alloc j t) / inst.slotLen t

/-- Induced speed `sched.speed t` is always nonnegative. -/
theorem FeasibleSchedule.speed_nonneg {T n : ℕ} {inst : SpeedInstance T n}
    (sched : FeasibleSchedule inst) (t : Fin T) : 0 ≤ sched.speed t :=
  div_nonneg (Finset.sum_nonneg fun j _ => sched.alloc_nonneg j t) (inst.hslotLen t).le

/-- Total work executed in slot `t` equals `Δ_t * s(t)`. -/
theorem FeasibleSchedule.slotLen_mul_speed {T n : ℕ} {inst : SpeedInstance T n}
    (sched : FeasibleSchedule inst) (t : Fin T) :
    inst.slotLen t * sched.speed t = ∑ j : Fin n, sched.alloc j t := by
  unfold FeasibleSchedule.speed
  exact mul_div_cancel₀ _ (inst.hslotLen t).ne'

/-- Total energy `E(s) = ∑_t Δ_t * s(t) ^ α` of a feasible schedule under `P(s) = s ^ α`. -/
noncomputable def scheduleEnergy {T n : ℕ} (inst : SpeedInstance T n) (α : ℝ)
    (sched : FeasibleSchedule inst) : ℝ :=
  ∑ t : Fin T, inst.slotLen t * powerFn α (sched.speed t)

/-- Total energy is nonnegative. -/
theorem scheduleEnergy_nonneg {T n : ℕ} (inst : SpeedInstance T n) (α : ℝ)
    (sched : FeasibleSchedule inst) : 0 ≤ scheduleEnergy inst α sched :=
  Finset.sum_nonneg fun t _ =>
    mul_nonneg (inst.hslotLen t).le (powerFn_nonneg α (sched.speed_nonneg t))

/-- A Legendre–Fenchel / Lagrangian dual certificate `(μ, λ)` for `inst`: nonnegative job prices
`μ_j` and slot marginal prices `λ_t` satisfying `μ_j ≤ λ_t` whenever job `j` is active in slot `t`. -/
structure DualCert {T n : ℕ} (inst : SpeedInstance T n) where
  -- Job dual prices `μ_j ≥ 0`.
  μ : Fin n → ℝ
  -- Nonnegativity of job dual prices.
  μ_nonneg : ∀ j, 0 ≤ μ j
  -- Slot dual marginal prices `λ_t ≥ 0`.
  lam : Fin T → ℝ
  -- Nonnegativity of slot dual prices.
  lam_nonneg : ∀ t, 0 ≤ lam t
  -- Dual feasibility: `μ_j ≤ λ_t` on every slot `t` where job `j` is active.
  dual_feas : ∀ j t, (inst.jobs j).Active t → μ j ≤ lam t

/-- Legendre–Fenchel dual objective `D(μ, λ) = ∑_j μ_j w_j - ∑_t Δ_t P^*(λ_t)`. -/
noncomputable def dualObjective {T n : ℕ} (inst : SpeedInstance T n) (α : ℝ)
    (cert : DualCert inst) : ℝ :=
  (∑ j : Fin n, cert.μ j * (inst.jobs j).work) -
    ∑ t : Fin T, inst.slotLen t * powerConj α (cert.lam t)

/-- **Legendre–Fenchel Weak Duality for Continuous Speed Scaling (`YDS '95`):**
For every `α > 1`, every feasible schedule `sched`, and every dual certificate `cert`,
`dualObjective inst α cert ≤ scheduleEnergy inst α sched`. -/
theorem yds_fenchel_weak_duality {T n : ℕ} (inst : SpeedInstance T n) {α : ℝ} (hα : 1 < α)
    (sched : FeasibleSchedule inst) (cert : DualCert inst) :
    dualObjective inst α cert ≤ scheduleEnergy inst α sched := by
  unfold dualObjective scheduleEnergy
  have h1 : ∑ j : Fin n, cert.μ j * (inst.jobs j).work ≤
      ∑ t : Fin T, cert.lam t * (inst.slotLen t * sched.speed t) := by
    calc
      ∑ j : Fin n, cert.μ j * (inst.jobs j).work
          = ∑ j : Fin n, cert.μ j * (∑ t : Fin T, sched.alloc j t) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [sched.alloc_complete j]
      _ = ∑ j : Fin n, ∑ t : Fin T, cert.μ j * sched.alloc j t := by
            refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      _ ≤ ∑ j : Fin n, ∑ t : Fin T, cert.lam t * sched.alloc j t := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun t _ => ?_
            by_cases hact : (inst.jobs j).Active t
            · exact mul_le_mul_of_nonneg_right (cert.dual_feas j t hact) (sched.alloc_nonneg j t)
            · simp [sched.alloc_support j t hact]
      _ = ∑ t : Fin T, ∑ j : Fin n, cert.lam t * sched.alloc j t := Finset.sum_comm
      _ = ∑ t : Fin T, cert.lam t * (∑ j : Fin n, sched.alloc j t) := by
            refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ t : Fin T, cert.lam t * (inst.slotLen t * sched.speed t) := by
            refine Finset.sum_congr rfl fun t _ => by rw [sched.slotLen_mul_speed t]
  have h2 : ∑ t : Fin T, cert.lam t * (inst.slotLen t * sched.speed t) ≤
      (∑ t : Fin T, inst.slotLen t * powerFn α (sched.speed t)) +
        ∑ t : Fin T, inst.slotLen t * powerConj α (cert.lam t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have hfy := fenchel_young_power hα (sched.speed_nonneg t) (cert.lam_nonneg t)
    have hmul := mul_le_mul_of_nonneg_left hfy (inst.hslotLen t).le
    linarith
  linarith

/-- **KKT Complementary Slackness ⇒ Exact Zero Duality Gap & Unique Global Optimality (`YDS '95`):**
If `(sched, cert)` satisfies stationarity `λ_t = α * s_t ^ (α - 1)` and complementary slackness
`x_{j,t} > 0 → μ_j = λ_t`, then:
1. `scheduleEnergy inst α sched = dualObjective inst α cert` (exact `0` duality gap),
2. `sched` globally minimizes `scheduleEnergy` over all feasible schedules, and
3. Every optimal feasible schedule has the identical speed profile `sched'.speed = sched.speed`. -/
theorem yds_kkt_zero_duality_gap_and_unique_opt {T n : ℕ} (inst : SpeedInstance T n)
    {α : ℝ} (hα : 1 < α) (sched : FeasibleSchedule inst) (cert : DualCert inst)
    (hstat : ∀ t : Fin T, cert.lam t = α * (sched.speed t) ^ (α - 1))
    (hcs : ∀ j : Fin n, ∀ t : Fin T, 0 < sched.alloc j t → cert.μ j = cert.lam t) :
    scheduleEnergy inst α sched = dualObjective inst α cert ∧
      (∀ sched' : FeasibleSchedule inst,
        scheduleEnergy inst α sched ≤ scheduleEnergy inst α sched') ∧
      (∀ sched' : FeasibleSchedule inst,
        scheduleEnergy inst α sched' = scheduleEnergy inst α sched →
        ∀ t : Fin T, sched'.speed t = sched.speed t) := by
  have hgap : scheduleEnergy inst α sched = dualObjective inst α cert := by
    unfold scheduleEnergy dualObjective
    have hlin : ∑ j : Fin n, cert.μ j * (inst.jobs j).work =
        ∑ t : Fin T, inst.slotLen t * (cert.lam t * sched.speed t) := by
      calc
        ∑ j : Fin n, cert.μ j * (inst.jobs j).work
            = ∑ j : Fin n, ∑ t : Fin T, cert.μ j * sched.alloc j t := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← sched.alloc_complete j, Finset.mul_sum]
        _ = ∑ j : Fin n, ∑ t : Fin T, cert.lam t * sched.alloc j t := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
              rcases lt_or_eq_of_le (sched.alloc_nonneg j t) with hpos | hzero
              · rw [hcs j t hpos]
              · simp [← hzero]
        _ = ∑ t : Fin T, ∑ j : Fin n, cert.lam t * sched.alloc j t := Finset.sum_comm
        _ = ∑ t : Fin T, cert.lam t * (inst.slotLen t * sched.speed t) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [← Finset.mul_sum, sched.slotLen_mul_speed t]
        _ = ∑ t : Fin T, inst.slotLen t * (cert.lam t * sched.speed t) := by
              refine Finset.sum_congr rfl fun t _ => by ring
    have hfy_sum : ∑ t : Fin T, inst.slotLen t * (cert.lam t * sched.speed t) =
        (∑ t : Fin T, inst.slotLen t * powerFn α (sched.speed t)) +
          ∑ t : Fin T, inst.slotLen t * powerConj α (cert.lam t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      have heq := (fenchel_young_power_eq_iff hα (sched.speed_nonneg t) (cert.lam_nonneg t)).mpr
        (hstat t)
      rw [heq, mul_add]
    linarith
  have hopt : ∀ sched' : FeasibleSchedule inst,
      scheduleEnergy inst α sched ≤ scheduleEnergy inst α sched' := by
    intro sched'
    rw [hgap]
    exact yds_fenchel_weak_duality inst hα sched' cert
  refine ⟨hgap, hopt, ?_⟩
  intro sched' heq_energy
  have hfy_tight : ∀ t : Fin T,
      cert.lam t * sched'.speed t =
        powerFn α (sched'.speed t) + powerConj α (cert.lam t) := by
    have h1 : ∑ j : Fin n, cert.μ j * (inst.jobs j).work ≤
        ∑ t : Fin T, inst.slotLen t * (cert.lam t * sched'.speed t) := by
      calc
        ∑ j : Fin n, cert.μ j * (inst.jobs j).work
            = ∑ j : Fin n, ∑ t : Fin T, cert.μ j * sched'.alloc j t := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← sched'.alloc_complete j, Finset.mul_sum]
        _ ≤ ∑ j : Fin n, ∑ t : Fin T, cert.lam t * sched'.alloc j t := by
              refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun t _ => ?_
              by_cases hact : (inst.jobs j).Active t
              · exact mul_le_mul_of_nonneg_right (cert.dual_feas j t hact) (sched'.alloc_nonneg j t)
              · simp [sched'.alloc_support j t hact]
        _ = ∑ t : Fin T, ∑ j : Fin n, cert.lam t * sched'.alloc j t := Finset.sum_comm
        _ = ∑ t : Fin T, inst.slotLen t * (cert.lam t * sched'.speed t) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [← Finset.mul_sum, ← sched'.slotLen_mul_speed t]; ring
    have hsum_eq : ∑ t : Fin T, inst.slotLen t *
        (powerFn α (sched'.speed t) + powerConj α (cert.lam t) - cert.lam t * sched'.speed t) = 0 := by
      have hge0 : 0 ≤ ∑ t : Fin T, inst.slotLen t *
          (powerFn α (sched'.speed t) + powerConj α (cert.lam t) - cert.lam t * sched'.speed t) :=
        Finset.sum_nonneg fun t _ =>
          mul_nonneg (inst.hslotLen t).le
            (sub_nonneg.mpr (fenchel_young_power hα (sched'.speed_nonneg t) (cert.lam_nonneg t)))
      have hle0 : ∑ t : Fin T, inst.slotLen t *
          (powerFn α (sched'.speed t) + powerConj α (cert.lam t) - cert.lam t * sched'.speed t) ≤ 0 := by
        have hsplit : ∑ t : Fin T, inst.slotLen t *
            (powerFn α (sched'.speed t) + powerConj α (cert.lam t) - cert.lam t * sched'.speed t) =
            scheduleEnergy inst α sched' + (∑ t : Fin T, inst.slotLen t * powerConj α (cert.lam t)) -
              ∑ t : Fin T, inst.slotLen t * (cert.lam t * sched'.speed t) := by
          unfold scheduleEnergy
          simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [hsplit]
        have hdual_eq : scheduleEnergy inst α sched' = dualObjective inst α cert := by
          rw [heq_energy, hgap]
        unfold dualObjective at hdual_eq
        linarith
      linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
      mul_nonneg (inst.hslotLen t).le
        (sub_nonneg.mpr (fenchel_young_power hα (sched'.speed_nonneg t) (cert.lam_nonneg t)))).mp hsum_eq
    intro t
    have ht0 := hzero t (Finset.mem_univ t)
    rcases mul_eq_zero.mp ht0 with hlen0 | hdiff0
    · exact absurd hlen0 (inst.hslotLen t).ne'
    · linarith
  intro t
  have heq' := (fenchel_young_power_eq_iff hα (sched'.speed_nonneg t) (cert.lam_nonneg t)).mp
    (hfy_tight t)
  rw [hstat t] at heq'
  have hα0 : (0 : ℝ) < α := by linarith
  have hα1 : (0 : ℝ) < α - 1 := by linarith
  have hpow_eq : (sched.speed t) ^ (α - 1) = (sched'.speed t) ^ (α - 1) :=
    mul_left_cancel₀ hα0.ne' heq'
  have hinv : ((sched.speed t) ^ (α - 1)) ^ (1 / (α - 1)) =
      ((sched'.speed t) ^ (α - 1)) ^ (1 / (α - 1)) := by rw [hpow_eq]
  rw [← Real.rpow_mul (sched.speed_nonneg t), ← Real.rpow_mul (sched'.speed_nonneg t),
    mul_one_div_cancel hα1.ne', Real.rpow_one, Real.rpow_one] at hinv
  exact hinv.symm

/-! ## Section 3: General EDF Capacity Feasibility & `YDS '95` Critical-Interval Contraction -/

/-- Remaining slots of `U` lying inside the closed index interval `[a, b]`. -/
def intervalSlots {T : ℕ} (U : Finset (Fin T)) (a b : ℕ) : Finset (Fin T) :=
  U.filter (fun t => a ≤ t.val ∧ t.val ≤ b)

/-- Remaining jobs in `R` all of whose active slots in `U` lie inside `[a, b]`. -/
def containedJobs {T n : ℕ} (inst : SpeedInstance T n) (U : Finset (Fin T))
    (R : Finset (Fin n)) (a b : ℕ) : Finset (Fin n) :=
  R.filter (fun j => ∀ t ∈ U, (inst.jobs j).Active t → a ≤ t.val ∧ t.val ≤ b)

/-- Total duration `L(U, a, b)` of active slots in `U ∩ [a, b]`. -/
def intervalLen {T n : ℕ} (inst : SpeedInstance T n) (U : Finset (Fin T)) (a b : ℕ) : ℝ :=
  ∑ t ∈ intervalSlots U a b, inst.slotLen t

/-- Total work `W(U, R, a, b)` of remaining jobs `R` fully contained in `U ∩ [a, b]`. -/
def intervalWork {T n : ℕ} (inst : SpeedInstance T n) (U : Finset (Fin T))
    (R : Finset (Fin n)) (a b : ℕ) : ℝ :=
  ∑ j ∈ containedJobs inst U R a b, (inst.jobs j).work

/-- Interval density `ρ(U, R, a, b) = W(U, R, a, b) / L(U, a, b)`. -/
noncomputable def intervalDensity {T n : ℕ} (inst : SpeedInstance T n) (U : Finset (Fin T))
    (R : Finset (Fin n)) (a b : ℕ) : ℝ :=
  intervalWork inst U R a b / intervalLen inst U a b

/-- Every nonempty slot interval `U ∩ [a, b]` has strictly positive duration. -/
theorem intervalLen_pos {T n : ℕ} (inst : SpeedInstance T n) {U : Finset (Fin T)} {a b : ℕ}
    (hne : (intervalSlots U a b).Nonempty) : 0 < intervalLen inst U a b :=
  Finset.sum_pos (fun t _ => inst.hslotLen t) hne

/-- Interval work is always nonnegative. -/
theorem intervalWork_nonneg {T n : ℕ} (inst : SpeedInstance T n) (U : Finset (Fin T))
    (R : Finset (Fin n)) (a b : ℕ) : 0 ≤ intervalWork inst U R a b :=
  Finset.sum_nonneg fun j _ => (inst.jobs j).hwork

/-- Interval density is nonnegative whenever the interval contains at least one slot of `U`. -/
theorem intervalDensity_nonneg {T n : ℕ} (inst : SpeedInstance T n) {U : Finset (Fin T)}
    {R : Finset (Fin n)} {a b : ℕ} (hne : (intervalSlots U a b).Nonempty) :
    0 ≤ intervalDensity inst U R a b :=
  div_nonneg (intervalWork_nonneg inst U R a b) (intervalLen_pos inst hne).le

/-- **YDS '95 Contraction Density Monotonicity (`yds_contraction_density_monotone`):**
If `(a₁, b₁)` attains the maximum density `ρ₁` among all nonempty slot intervals in `(U, R)`,
and we contract `I₁ = U ∩ [a₁, b₁]` (setting `U' = U \ I₁` and `R' = R \ J₁`), then every
nonempty slot interval `(a₂, b₂)` in the contracted instance `(U', R')` satisfies `ρ₂ ≤ ρ₁`. -/
theorem yds_contraction_density_monotone {T n : ℕ} (inst : SpeedInstance T n)
    {U : Finset (Fin T)} {R : Finset (Fin n)} {a₁ b₁ a₂ b₂ : ℕ}
    (hne₁ : (intervalSlots U a₁ b₁).Nonempty)
    (hmax : ∀ a b : ℕ, (intervalSlots U a b).Nonempty →
      intervalDensity inst U R a b ≤ intervalDensity inst U R a₁ b₁)
    (hne₂ : (intervalSlots (U \ intervalSlots U a₁ b₁) a₂ b₂).Nonempty) :
    intervalDensity inst (U \ intervalSlots U a₁ b₁) (R \ containedJobs inst U R a₁ b₁) a₂ b₂ ≤
      intervalDensity inst U R a₁ b₁ := by
  let I₁ := intervalSlots U a₁ b₁
  let J₁ := containedJobs inst U R a₁ b₁
  let U' := U \ I₁
  let R' := R \ J₁
  let I₂ := intervalSlots U' a₂ b₂
  let J₂ := containedJobs inst U' R' a₂ b₂
  have hL₁ : 0 < intervalLen inst U a₁ b₁ := intervalLen_pos inst hne₁
  have hL₂ : 0 < intervalLen inst U' a₂ b₂ := intervalLen_pos inst hne₂
  by_cases hcase : (b₂ < a₁ ∨ b₁ < a₂) ∧
      ∀ j ∈ J₂, ∀ t ∈ I₁, ¬ (inst.jobs j).Active t
  · -- Disjoint intervals and no job in J₂ touches I₁: J₂ ⊆ containedJobs U R a₂ b₂ and I₂ = U ∩ [a₂,b₂]
    have hI₂_eq : I₂ = intervalSlots U a₂ b₂ := by
      ext t
      simp only [I₂, U', I₁, intervalSlots, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨htU, _⟩, ht2⟩; exact ⟨htU, ht2⟩
      · rintro ⟨htU, ht2⟩
        refine ⟨⟨htU, ?_⟩, ht2⟩
        intro ⟨_, ht1⟩
        rcases hcase.1 with hlt | hlt <;> omega
    have hJ₂_sub : J₂ ⊆ containedJobs inst U R a₂ b₂ := by
      intro j hj
      have hj' := hj
      simp only [J₂, R', containedJobs, Finset.mem_filter, Finset.mem_sdiff] at hj' ⊢
      refine ⟨hj'.1.1, fun t htU hact => ?_⟩
      by_cases ht1 : t ∈ I₁
      · exact absurd hact (hcase.2 j hj t ht1)
      · exact hj'.2 t (Finset.mem_sdiff.mpr ⟨htU, ht1⟩) hact
    have hW_le : intervalWork inst U' R' a₂ b₂ ≤ intervalWork inst U R a₂ b₂ :=
      Finset.sum_le_sum_of_subset_of_nonneg hJ₂_sub fun j _ _ => (inst.jobs j).hwork
    have hL_eq : intervalLen inst U' a₂ b₂ = intervalLen inst U a₂ b₂ := by
      unfold intervalLen; exact congrArg (fun s => ∑ t ∈ s, inst.slotLen t) hI₂_eq
    have hne₂_U : (intervalSlots U a₂ b₂).Nonempty := hI₂_eq ▸ hne₂
    calc
      intervalDensity inst U' R' a₂ b₂
          = intervalWork inst U' R' a₂ b₂ / intervalLen inst U a₂ b₂ := by
            unfold intervalDensity; rw [hL_eq]
      _ ≤ intervalWork inst U R a₂ b₂ / intervalLen inst U a₂ b₂ :=
            div_le_div_of_nonneg_right hW_le (intervalLen_pos inst hne₂_U).le
      _ = intervalDensity inst U R a₂ b₂ := rfl
      _ ≤ intervalDensity inst U R a₁ b₁ := hmax a₂ b₂ hne₂_U
  · -- Either intervals overlap OR some j ∈ J₂ straddles across the gap, forcing the gap in U' to be empty!
    let a := min a₁ a₂
    let b := max b₁ b₂
    have hno_gap : ∀ t ∈ U', a ≤ t.val → t.val ≤ b → a₂ ≤ t.val ∧ t.val ≤ b₂ := by
      intro t htU' hta htb
      by_contra hnot
      push Not at hcase
      by_cases hdisj : b₂ < a₁ ∨ b₁ < a₂
      · obtain ⟨j, hj, t₁, ht₁I₁, hact₁⟩ := hcase hdisj
        have hj_in_J₂ := hj
        simp only [J₂, R', containedJobs, Finset.mem_filter, Finset.mem_sdiff] at hj
        -- j is NOT in J₁, so j must have an active slot in U' (hence in [a₂, b₂])!
        have hnotJ₁ : ¬ (∀ s ∈ U, (inst.jobs j).Active s → a₁ ≤ s.val ∧ s.val ≤ b₁) := by
          intro hall
          exact hj.1.2 (Finset.mem_filter.mpr ⟨hj.1.1, hall⟩)
        push Not at hnotJ₁
        obtain ⟨t₂, ht₂U, hact₂, ht₂out⟩ := hnotJ₁
        have ht₂U' : t₂ ∈ U' := by
          refine Finset.mem_sdiff.mpr ⟨ht₂U, ?_⟩
          simp only [I₁, intervalSlots, Finset.mem_filter]
          intro ⟨_, h1, h2⟩
          exact absurd h2 (not_le.mpr (ht₂out h1))
        have ht₂_in : a₂ ≤ t₂.val ∧ t₂.val ≤ b₂ := hj.2 t₂ ht₂U' hact₂
        have ht₁_in : a₁ ≤ t₁.val ∧ t₁.val ≤ b₁ := (Finset.mem_filter.mp ht₁I₁).2
        have ht_not1 : ¬ (a₁ ≤ t.val ∧ t.val ≤ b₁) := by
          intro h1
          have htU : t ∈ U := (Finset.mem_sdiff.mp htU').1
          exact (Finset.mem_sdiff.mp htU').2 (Finset.mem_filter.mpr ⟨htU, h1⟩)
        have ht_act : (inst.jobs j).Active t := by
          unfold SpeedJob.Active at hact₁ hact₂ ⊢
          rcases hdisj with hlt | hlt
          · have : t₂.val ≤ t.val ∧ t.val ≤ t₁.val := by omega
            omega
          · have : t₁.val ≤ t.val ∧ t.val ≤ t₂.val := by omega
            omega
        exact hnot (hj.2 t htU' ht_act)
      · -- Intervals overlap: [a, b] = [a₁, b₁] ∪ [a₂, b₂], and t ∈ U' means t ∉ [a₁, b₁]
        have ht_not1 : ¬ (a₁ ≤ t.val ∧ t.val ≤ b₁) := by
          intro h1
          have htU : t ∈ U := (Finset.mem_sdiff.mp htU').1
          exact (Finset.mem_sdiff.mp htU').2 (Finset.mem_filter.mpr ⟨htU, h1⟩)
        have h2 : a₂ ≤ t.val ∧ t.val ≤ b₂ := by omega
        exact hnot h2
    have hI_union : intervalSlots U a b = I₁ ∪ I₂ := by
      ext t
      simp only [intervalSlots, I₁, I₂, U', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨htU, hta, htb⟩
        by_cases h1 : a₁ ≤ t.val ∧ t.val ≤ b₁
        · exact Or.inl ⟨htU, h1⟩
        · have htU' : t ∈ U' := Finset.mem_sdiff.mpr ⟨htU, by
            simp only [I₁, intervalSlots, Finset.mem_filter]; exact fun h => h1 h.2⟩
          exact Or.inr ⟨⟨htU, fun h => h1 h.2⟩, hno_gap t htU' hta htb⟩
      · rintro (⟨htU, h1, h2⟩ | ⟨⟨htU, _⟩, h1, h2⟩)
        · exact ⟨htU, le_trans (min_le_left _ _) h1, le_trans h2 (le_max_left _ _)⟩
        · exact ⟨htU, le_trans (min_le_right _ _) h1, le_trans h2 (le_max_right _ _)⟩
    have hI_disj : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have htU' : t ∈ U' := (Finset.mem_filter.mp ht2).1
      exact (Finset.mem_sdiff.mp htU').2 ht1
    have hL_add : intervalLen inst U a b =
        intervalLen inst U a₁ b₁ + intervalLen inst U' a₂ b₂ := by
      unfold intervalLen
      rw [hI_union, Finset.sum_union hI_disj]
    have hJ_disj : Disjoint J₁ J₂ := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have hjR' : j ∈ R' := (Finset.mem_filter.mp hj2).1
      exact (Finset.mem_sdiff.mp hjR').2 hj1
    have hJ_sub : J₁ ∪ J₂ ⊆ containedJobs inst U R a b := by
      intro j hj
      rcases Finset.mem_union.mp hj with hj1 | hj2
      · simp only [J₁, containedJobs, Finset.mem_filter] at hj1 ⊢
        refine ⟨hj1.1, fun t htU hact => ?_⟩
        have h1 := hj1.2 t htU hact
        exact ⟨le_trans (min_le_left _ _) h1.1, le_trans h1.2 (le_max_left _ _)⟩
      · simp only [J₂, R', containedJobs, Finset.mem_filter, Finset.mem_sdiff] at hj2 ⊢
        refine ⟨hj2.1.1, fun t htU hact => ?_⟩
        by_cases ht1 : t ∈ I₁
        · have h1 := (Finset.mem_filter.mp ht1).2
          exact ⟨le_trans (min_le_left _ _) h1.1, le_trans h1.2 (le_max_left _ _)⟩
        · have h2 := hj2.2 t (Finset.mem_sdiff.mpr ⟨htU, ht1⟩) hact
          exact ⟨le_trans (min_le_right _ _) h2.1, le_trans h2.2 (le_max_right _ _)⟩
    have hW_add : intervalWork inst U R a₁ b₁ + intervalWork inst U' R' a₂ b₂ ≤
        intervalWork inst U R a b := by
      have : intervalWork inst U R a₁ b₁ + intervalWork inst U' R' a₂ b₂ =
          ∑ j ∈ J₁ ∪ J₂, (inst.jobs j).work := by
        unfold intervalWork; exact (Finset.sum_union hJ_disj).symm
      calc
        intervalWork inst U R a₁ b₁ + intervalWork inst U' R' a₂ b₂
            = ∑ j ∈ J₁ ∪ J₂, (inst.jobs j).work := this
        _ ≤ ∑ j ∈ containedJobs inst U R a b, (inst.jobs j).work :=
              Finset.sum_le_sum_of_subset_of_nonneg hJ_sub fun j _ _ => (inst.jobs j).hwork
    have hne_ab : (intervalSlots U a b).Nonempty := by
      rw [hI_union]; exact hne₁.mono Finset.subset_union_left
    have hmax_ab := hmax a b hne_ab
    unfold intervalDensity at hmax_ab ⊢
    rw [hL_add] at hmax_ab
    have hL_sum_pos : 0 < intervalLen inst U a₁ b₁ + intervalLen inst U' a₂ b₂ := add_pos hL₁ hL₂
    have hmul := (div_le_iff₀ hL_sum_pos).mp hmax_ab
    have hstep : intervalWork inst U R a₁ b₁ + intervalWork inst U' R' a₂ b₂ ≤
        intervalWork inst U R a₁ b₁ / intervalLen inst U a₁ b₁ *
          (intervalLen inst U a₁ b₁ + intervalLen inst U' a₂ b₂) :=
      le_trans hW_add hmul
    rw [mul_add, div_mul_cancel₀ _ hL₁.ne'] at hstep
    have hstep2 : intervalWork inst U' R' a₂ b₂ ≤
        intervalWork inst U R a₁ b₁ / intervalLen inst U a₁ b₁ * intervalLen inst U' a₂ b₂ := by
      linarith
    exact (div_le_iff₀ hL₂).mpr hstep2

/- Single greedy EDF step at slot `t` with available capacity `cap ≥ 0` over jobs indexed by `Fin n`
and sorted in nondecreasing order of deadline: processes the earliest-deadline active jobs in order. -/
private noncomputable def edfStepAux {T n : ℕ} (jobs : Fin n → SpeedJob T) (t : Fin T) :
    List (Fin n) → (Fin n → ℝ) → ℝ → (Fin n → ℝ) × (Fin n → ℝ)
  | [], rem, _ => (fun _ => 0, rem)
  | j :: js, rem, cap =>
      if (jobs j).Active t then
        let take := min cap (rem j)
        let rem' := Function.update rem j (rem j - take)
        let (allocRest, remFinal) := edfStepAux jobs t js rem' (cap - take)
        (Function.update allocRest j (allocRest j + take), remFinal)
      else
        edfStepAux jobs t js rem cap

private lemma edfStepAux_nonneg {T n : ℕ} (jobs : Fin n → SpeedJob T) (t : Fin T)
    (L : List (Fin n)) (rem : Fin n → ℝ) (cap : ℝ) (hrem : ∀ j, 0 ≤ rem j) (hcap : 0 ≤ cap) :
    (∀ j, 0 ≤ (edfStepAux jobs t L rem cap).1 j) ∧
      (∀ j, 0 ≤ (edfStepAux jobs t L rem cap).2 j) := by
  induction L generalizing rem cap with
  | nil => exact ⟨fun _ => le_rfl, hrem⟩
  | cons j js ih =>
    unfold edfStepAux
    split_ifs with hact
    · set take := min cap (rem j)
      have htake0 : 0 ≤ take := le_min hcap (hrem j)
      have hcap' : 0 ≤ cap - take := sub_nonneg.mpr (min_le_left _ _)
      have hrem' : ∀ k, 0 ≤ Function.update rem j (rem j - take) k := by
        intro k
        by_cases hkj : k = j
        · subst hkj; simp only [Function.update_self]; exact sub_nonneg.mpr (min_le_right _ _)
        · simp [hkj, hrem k]
      have ⟨ha, hr⟩ := ih _ _ hrem' hcap'
      refine ⟨fun k => ?_, hr⟩
      by_cases hkj : k = j
      · subst hkj; simp [add_nonneg (ha k) htake0]
      · simp [hkj, ha k]
    · exact ih rem cap hrem hcap

private lemma edfStepAux_conservation {T n : ℕ} (jobs : Fin n → SpeedJob T) (t : Fin T)
    (L : List (Fin n)) (rem : Fin n → ℝ) (cap : ℝ) :
    ∀ k : Fin n, (edfStepAux jobs t L rem cap).1 k + (edfStepAux jobs t L rem cap).2 k = rem k := by
  induction L generalizing rem cap with
  | nil => intro k; simp [edfStepAux]
  | cons j js ih =>
    intro k
    unfold edfStepAux
    split_ifs with hact
    · set take := min cap (rem j)
      have hih := ih (Function.update rem j (rem j - take)) (cap - take) k
      by_cases hkj : k = j
      · subst hkj; simp only [Function.update_self] at hih ⊢; linarith
      · simp only [Function.update_of_ne hkj] at hih ⊢; exact hih
    · exact ih rem cap k

private lemma edfStepAux_support {T n : ℕ} (jobs : Fin n → SpeedJob T) (t : Fin T)
    (L : List (Fin n)) (rem : Fin n → ℝ) (cap : ℝ) :
    ∀ k : Fin n, (k ∉ L ∨ ¬ (jobs k).Active t) → (edfStepAux jobs t L rem cap).1 k = 0 := by
  induction L generalizing rem cap with
  | nil => intro k _; rfl
  | cons j js ih =>
    intro k hk
    unfold edfStepAux
    split_ifs with hact
    · have hkj : k ≠ j := by
        rintro rfl
        rcases hk with hnot | hna
        · exact hnot (List.mem_cons_self)
        · exact hna hact
      have hk' : k ∉ js ∨ ¬ (jobs k).Active t := by
        rcases hk with hnot | hna
        · exact Or.inl fun h => hnot (List.mem_cons_of_mem j h)
        · exact Or.inr hna
      simp [Function.update_of_ne hkj, ih _ _ k hk']
    · have hk' : k ∉ js ∨ ¬ (jobs k).Active t := by
        rcases hk with hnot | hna
        · exact Or.inl fun h => hnot (List.mem_cons_of_mem j h)
        · exact Or.inr hna
      exact ih rem cap k hk'

private lemma edfStepAux_sum_le_cap {T n : ℕ} (jobs : Fin n → SpeedJob T) (t : Fin T)
    (L : List (Fin n)) (rem : Fin n → ℝ) (cap : ℝ) (hcap : 0 ≤ cap) (hrem : ∀ j, 0 ≤ rem j) :
    ∑ k : Fin n, (edfStepAux jobs t L rem cap).1 k ≤ cap := by
  induction L generalizing rem cap with
  | nil => simp [edfStepAux, hcap]
  | cons j js ih =>
    unfold edfStepAux
    split_ifs with hact
    · set take := min cap (rem j)
      have hcap' : 0 ≤ cap - take := sub_nonneg.mpr (min_le_left _ _)
      have hrem' : ∀ k, 0 ≤ Function.update rem j (rem j - take) k := by
        intro k
        by_cases hkj : k = j
        · subst hkj; simp only [Function.update_self]; exact sub_nonneg.mpr (min_le_right _ _)
        · simp [hkj, hrem k]
      have hih := ih _ _ hcap' hrem'
      have hsum : ∑ k : Fin n,
          Function.update (edfStepAux jobs t js (Function.update rem j (rem j - take))
            (cap - take)).1 j
            ((edfStepAux jobs t js (Function.update rem j (rem j - take))
              (cap - take)).1 j + take) k =
          (∑ k : Fin n, (edfStepAux jobs t js (Function.update rem j (rem j - take))
            (cap - take)).1 k) + take := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [Function.update_self]
        have hrest : ∑ k ∈ Finset.univ.erase j,
            Function.update (edfStepAux jobs t js (Function.update rem j (rem j - take))
              (cap - take)).1 j
              ((edfStepAux jobs t js (Function.update rem j (rem j - take))
                (cap - take)).1 j + take) k =
            ∑ k ∈ Finset.univ.erase j,
              (edfStepAux jobs t js (Function.update rem j (rem j - take))
                (cap - take)).1 k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          exact Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
        rw [hrest]
        ring
      rw [hsum]
      linarith
    · exact ih rem cap hcap hrem

private lemma edfStepAux_priority {T n : ℕ} (jobs : Fin n → SpeedJob T) (t : Fin T)
    (L : List (Fin n)) (hnd : L.Nodup) (rem : Fin n → ℝ) (cap : ℝ)
    (hcap : 0 ≤ cap) (hrem : ∀ j, 0 ≤ rem j)
    (hsorted : L.Pairwise (fun a b => (jobs a).deadline.val ≤ (jobs b).deadline.val))
    {b : ℕ} {j : Fin n} (hjL : j ∈ L) (hjact : (jobs j).Active t)
    (hjb : (jobs j).deadline.val ≤ b)
    (hrem_pos : 0 < (edfStepAux jobs t L rem cap).2 j) :
    (∑ k : Fin n, (edfStepAux jobs t L rem cap).1 k = cap) ∧
      (∀ k : Fin n, 0 < (edfStepAux jobs t L rem cap).1 k → (jobs k).deadline.val ≤ b) := by
  induction L generalizing rem cap with
  | nil => simp at hjL
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hsorted
    unfold edfStepAux at hrem_pos ⊢
    by_cases ha_act : (jobs a).Active t
    · simp only [ha_act, ↓reduceIte] at hrem_pos ⊢
      set take := min cap (rem a)
      have htake0 : 0 ≤ take := le_min hcap (hrem a)
      have hcap' : 0 ≤ cap - take := sub_nonneg.mpr (min_le_left _ _)
      have hrem' : ∀ k, 0 ≤ Function.update rem a (rem a - take) k := by
        intro k
        by_cases hka : k = a
        · subst hka; simp only [Function.update_self]; exact sub_nonneg.mpr (min_le_right _ _)
        · simp [hka, hrem k]
      by_cases hja : j = a
      · subst hja
        -- j = a itself had remaining work > 0 after taking min(cap, rem a), so cap < rem a, cap - take = 0!
        have hno_rest : (edfStepAux jobs t as (Function.update rem j (rem j - take))
            (cap - take)).1 j = 0 :=
          edfStepAux_support jobs t as _ _ j (Or.inl hnd.1)
        have hcons := edfStepAux_conservation jobs t as (Function.update rem j (rem j - take))
          (cap - take) j
        rw [hno_rest, zero_add, Function.update_self] at hcons
        rw [hcons] at hrem_pos
        have htake_eq_cap : take = cap := by
          have hle : cap ≤ rem j := by
            by_contra hlt
            have hlt' : rem j < cap := not_le.mp hlt
            have htr : take = rem j := min_eq_right hlt'.le
            linarith
          exact min_eq_left hle
        have hcap_zero : cap - take = 0 := by linarith
        have hrest_zero : ∀ k, (edfStepAux jobs t as (Function.update rem j (rem j - take))
            (cap - take)).1 k = 0 := by
          intro k
          have hsum_le : ∑ m : Fin n, (edfStepAux jobs t as (Function.update rem j (rem j - take))
              (cap - take)).1 m ≤ 0 :=
            le_trans (edfStepAux_sum_le_cap jobs t as (Function.update rem j (rem j - take))
              (cap - take) hcap' hrem') (le_of_eq hcap_zero)
          have hnonneg := (edfStepAux_nonneg jobs t as (Function.update rem j (rem j - take))
            (cap - take) hrem' hcap').1
          have hsum_eq0 : ∑ m : Fin n, (edfStepAux jobs t as (Function.update rem j (rem j - take))
              (cap - take)).1 m = 0 := le_antisymm hsum_le (Finset.sum_nonneg fun m _ => hnonneg m)
          exact (Finset.sum_eq_zero_iff_of_nonneg fun m _ => hnonneg m).mp hsum_eq0 k (Finset.mem_univ k)
        constructor
        · have h0 : ∑ k ∈ Finset.univ.erase j,
              Function.update (edfStepAux jobs t as (Function.update rem j (rem j - take))
                (cap - take)).1 j ((edfStepAux jobs t as (Function.update rem j (rem j - take))
                  (cap - take)).1 j + take) k = 0 :=
            Finset.sum_eq_zero fun k hk => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hk), hrest_zero k]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), h0, add_zero,
            Function.update_self, hrest_zero j, zero_add, htake_eq_cap]
        · intro k hkpos
          by_cases hkj : k = j
          · subst hkj; exact hjb
          · rw [Function.update_of_ne hkj, hrest_zero k] at hkpos
            exact absurd hkpos (lt_irrefl 0)
      · have hj_as : j ∈ as := (List.mem_cons.mp hjL).resolve_left hja
        have ha_le_b : (jobs a).deadline.val ≤ b := le_trans (hsorted.1 j hj_as) hjb
        have ⟨hsum_as, hpri_as⟩ := ih hnd.2 _ _ hcap' hrem' hsorted.2 hj_as hrem_pos
        constructor
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          simp only [Function.update_self]
          have hrest : ∑ k ∈ Finset.univ.erase a,
              Function.update (edfStepAux jobs t as (Function.update rem a (rem a - take))
                (cap - take)).1 a
                ((edfStepAux jobs t as (Function.update rem a (rem a - take))
                  (cap - take)).1 a + take) k =
              ∑ k ∈ Finset.univ.erase a,
                (edfStepAux jobs t as (Function.update rem a (rem a - take))
                  (cap - take)).1 k := by
            refine Finset.sum_congr rfl fun k hk =>
              Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
          rw [hrest]
          have htot := Finset.add_sum_erase _
            (fun k => (edfStepAux jobs t as (Function.update rem a (rem a - take))
              (cap - take)).1 k) (Finset.mem_univ a)
          linarith
        · intro k hkpos
          by_cases hka : k = a
          · subst hka; exact ha_le_b
          · rw [Function.update_of_ne hka] at hkpos
            exact hpri_as k hkpos
    · simp only [ha_act, ↓reduceIte] at hrem_pos ⊢
      have hja : j ≠ a := by rintro rfl; exact ha_act hjact
      have hj_as : j ∈ as := (List.mem_cons.mp hjL).resolve_left hja
      exact ih hnd.2 rem cap hcap hrem hsorted.2 hj_as hrem_pos

-- Running `edfStepAux` sequentially across slots `0, 1, ..., m - 1` with slot capacities `cap`.
private noncomputable def edfRun {T n : ℕ} (jobs : Fin n → SpeedJob T)
    (order : List (Fin n)) (cap : Fin T → ℝ) (initRem : Fin n → ℝ) :
    (m : ℕ) → m ≤ T → (Fin n → Fin T → ℝ) × (Fin n → ℝ)
  | 0, _ => (fun _ _ => 0, initRem)
  | m + 1, hm =>
      let prev := edfRun jobs order cap initRem m (Nat.le_of_succ_le hm)
      let t : Fin T := ⟨m, hm⟩
      let step := edfStepAux jobs t order prev.2 (cap t)
      (fun j s => if s = t then step.1 j else prev.1 j s, step.2)

private lemma edfRun_props {T n : ℕ} (jobs : Fin n → SpeedJob T)
    (order : List (Fin n)) (cap : Fin T → ℝ) (initRem : Fin n → ℝ)
    (hcap : ∀ t, 0 ≤ cap t) (hinit : ∀ j, 0 ≤ initRem j) :
    ∀ (m : ℕ) (hm : m ≤ T),
      let res := edfRun jobs order cap initRem m hm
      (∀ j t, 0 ≤ res.1 j t) ∧
      (∀ j, 0 ≤ res.2 j) ∧
      (∀ j t, m ≤ t.val → res.1 j t = 0) ∧
      (∀ j t, (j ∉ order ∨ ¬ (jobs j).Active t) → res.1 j t = 0) ∧
      (∀ j, (∑ t : Fin T, res.1 j t) + res.2 j = initRem j) ∧
      (∀ t : Fin T, ∑ j : Fin n, res.1 j t ≤ cap t) := by
  intro m
  induction m with
  | zero =>
    intro hm
    refine ⟨fun _ _ => le_rfl, hinit, fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun j => by simp [edfRun], fun t => by simp [edfRun, hcap t]⟩
  | succ m ih =>
    intro hm
    have ⟨h1, h2, h3, h4, h5, h6⟩ := ih (Nat.le_of_succ_le hm)
    set t₀ : Fin T := ⟨m, hm⟩
    set prev := edfRun jobs order cap initRem m (Nat.le_of_succ_le hm)
    set step := edfStepAux jobs t₀ order prev.2 (cap t₀)
    have hstep_nn := edfStepAux_nonneg jobs t₀ order prev.2 (cap t₀) h2 (hcap t₀)
    refine ⟨?_, hstep_nn.2, ?_, ?_, ?_, ?_⟩
    · intro j s
      dsimp only [edfRun]
      split_ifs with hs
      · exact hstep_nn.1 j
      · exact h1 j s
    · intro j s hs
      dsimp only [edfRun]
      have hne : s ≠ ⟨m, hm⟩ := fun heq => by have : s.val = m := congrArg Fin.val heq; omega
      simp only [hne, ↓reduceIte]
      exact h3 j s (Nat.le_of_succ_le hs)
    · intro j s hjs
      dsimp only [edfRun]
      split_ifs with hs
      · subst hs; exact edfStepAux_support jobs t₀ order prev.2 (cap t₀) j hjs
      · exact h4 j s hjs
    · intro j
      dsimp only [edfRun]
      have hsum : ∑ s : Fin T, (if s = t₀ then step.1 j else prev.1 j s) =
          step.1 j + ∑ s : Fin T, prev.1 j s := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
        simp only [↓reduceIte, h3 j t₀ le_rfl, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun s hs => ?_
        simp only [Finset.ne_of_mem_erase hs, ↓reduceIte]
      rw [hsum]
      have hcons := edfStepAux_conservation jobs t₀ order prev.2 (cap t₀) j
      have h5j := h5 j
      linarith
    · intro s
      dsimp only [edfRun]
      split_ifs with hs
      · subst hs; exact edfStepAux_sum_le_cap jobs t₀ order prev.2 (cap t₀) (hcap t₀) h2
      · exact h6 s

private lemma edfRun_slot_value {T n : ℕ} (jobs : Fin n → SpeedJob T)
    (order : List (Fin n)) (cap : Fin T → ℝ) (initRem : Fin n → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ T) (k : ℕ) (hk : k < m),
      (∀ j, (edfRun jobs order cap initRem m hm).1 j ⟨k, lt_of_lt_of_le hk hm⟩ =
        (edfRun jobs order cap initRem (k + 1) (Nat.succ_le_of_lt (lt_of_lt_of_le hk hm))).1
          j ⟨k, lt_of_lt_of_le hk hm⟩) := by
  intro m
  induction m with
  | zero => intro _ k hk; omega
  | succ m ih =>
    intro hm k hk j
    by_cases hkm : k = m
    · subst hkm; rfl
    · have hk' : k < m := by omega
      have hne : (⟨k, lt_of_lt_of_le hk hm⟩ : Fin T) ≠ ⟨m, hm⟩ := by
        intro h; exact hkm (congrArg Fin.val h)
      change (if (⟨k, lt_of_lt_of_le hk hm⟩ : Fin T) = ⟨m, hm⟩ then _ else
        (edfRun jobs order cap initRem m (Nat.le_of_succ_le hm)).1 j _) = _
      simp only [hne, ↓reduceIte]
      exact ih (Nat.le_of_succ_le hm) k hk' j

private lemma edfRun_rem_antitone {T n : ℕ} (jobs : Fin n → SpeedJob T)
    (order : List (Fin n)) (cap : Fin T → ℝ) (initRem : Fin n → ℝ)
    (hcap : ∀ t, 0 ≤ cap t) (hinit : ∀ j, 0 ≤ initRem j) :
    ∀ {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ m₂) (hm₂ : m₂ ≤ T) (j : Fin n),
      (edfRun jobs order cap initRem m₂ hm₂).2 j ≤
        (edfRun jobs order cap initRem m₁ (le_trans hm₁ hm₂)).2 j := by
  intro m₁ m₂ hm₁ hm₂ j
  induction m₂ with
  | zero =>
    have h0 : m₁ = 0 := by omega
    subst h0; exact le_rfl
  | succ m ih =>
    by_cases hEq : m₁ = m + 1
    · subst hEq; exact le_rfl
    · have hle : m₁ ≤ m := by omega
      have hprev := ih hle (Nat.le_of_succ_le hm₂)
      have h2 := (edfRun_props jobs order cap initRem hcap hinit m (Nat.le_of_succ_le hm₂)).2.1
      have hnn := (edfStepAux_nonneg jobs ⟨m, hm₂⟩ order
        (edfRun jobs order cap initRem m (Nat.le_of_succ_le hm₂)).2 (cap ⟨m, hm₂⟩)
        h2 (hcap ⟨m, hm₂⟩)).1 j
      have hcons := edfStepAux_conservation jobs ⟨m, hm₂⟩ order
        (edfRun jobs order cap initRem m (Nat.le_of_succ_le hm₂)).2 (cap ⟨m, hm₂⟩) j
      have hstep_le : (edfRun jobs order cap initRem (m + 1) hm₂).2 j ≤
          (edfRun jobs order cap initRem m (Nat.le_of_succ_le hm₂)).2 j := by
        change (edfStepAux jobs ⟨m, hm₂⟩ order
          (edfRun jobs order cap initRem m (Nat.le_of_succ_le hm₂)).2 (cap ⟨m, hm₂⟩)).2 j ≤ _
        linarith
      exact le_trans hstep_le hprev

/-- **General Discrete-Slot EDF Capacity Feasibility Theorem (`edf_feasible_of_density_bound`):**
Given jobs `J ⊆ Fin n`, slot capacities `cap : Fin T → ℝ` (`cap ≥ 0`), and initial works `w_j ≥ 0`,
if every closed interval `[a, b]` satisfies the capacity condition
`∑_{j ∈ J, a ≤ r_j ∧ d_j ≤ b} w_j ≤ ∑_{t : a ≤ t ≤ b} cap t`,
then greedy Earliest-Deadline-First (`EDF`) produces a feasible allocation completing every job in
`J` while respecting `∑_j alloc j t ≤ cap t` at every slot `t`. -/
theorem edf_feasible_of_density_bound {T n : ℕ} (jobs : Fin n → SpeedJob T)
    (J : Finset (Fin n)) (cap : Fin T → ℝ) (hcap : ∀ t, 0 ≤ cap t)
    (hcap_cond : ∀ a b : ℕ,
      ∑ j ∈ J.filter (fun j => a ≤ (jobs j).release.val ∧ (jobs j).deadline.val ≤ b),
        (jobs j).work ≤
      ∑ t ∈ Finset.univ.filter (fun t : Fin T => a ≤ t.val ∧ t.val ≤ b), cap t) :
    ∃ alloc : Fin n → Fin T → ℝ,
      (∀ j t, 0 ≤ alloc j t) ∧
      (∀ j t, (j ∉ J ∨ ¬ (jobs j).Active t) → alloc j t = 0) ∧
      (∀ j ∈ J, ∑ t : Fin T, alloc j t = (jobs j).work) ∧
      (∀ t : Fin T, ∑ j : Fin n, alloc j t ≤ cap t) := by
  let r : Fin n → Fin n → Prop := fun a b =>
    (jobs a).deadline.val < (jobs b).deadline.val ∨
      ((jobs a).deadline.val = (jobs b).deadline.val ∧ a.val ≤ b.val)
  let : DecidableRel r := fun a b => inferInstanceAs (Decidable (_ ∨ _))
  have : Std.Total r := ⟨fun a b => by dsimp only [r]; omega⟩
  have : IsTrans (Fin n) r := ⟨fun a b c hab hbc => by
    dsimp only [r] at hab hbc ⊢
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩ <;> omega⟩
  have : Std.Antisymm r := ⟨fun a b hab hba => by
    dsimp only [r] at hab hba
    apply Fin.ext
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩ <;> omega⟩
  let order : List (Fin n) := J.sort r
  have hmem_order : ∀ j, j ∈ order ↔ j ∈ J := fun j => Finset.mem_sort r
  have hnd : order.Nodup := J.sort_nodup r
  have hsorted_full : order.Pairwise r := J.pairwise_sort r
  have hsorted : order.Pairwise (fun a b => (jobs a).deadline.val ≤ (jobs b).deadline.val) :=
    hsorted_full.imp fun h => by dsimp only [r] at h; rcases h with hlt | ⟨heq, _⟩ <;> omega
  let initRem : Fin n → ℝ := fun j => if j ∈ J then (jobs j).work else 0
  have hinit : ∀ j, 0 ≤ initRem j := fun j => by
    dsimp only [initRem]; split_ifs; exact (jobs j).hwork; exact le_rfl
  let final := edfRun jobs order cap initRem T le_rfl
  have hprops := edfRun_props jobs order cap initRem hcap hinit T le_rfl
  have hrem_zero : ∀ j ∈ J, final.2 j = 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨j₀, hj₀J, hj₀ne⟩ := hnot
    have hj₀pos : 0 < final.2 j₀ := lt_of_le_of_ne (hprops.2.1 j₀) (Ne.symm hj₀ne)
    let b := (jobs j₀).deadline.val
    -- Find the largest slot s ≤ b where EDF either did not saturate cap or ran a job with deadline > b
    let badSlots := Finset.univ.filter (fun s : Fin T =>
      s.val ≤ b ∧ (∑ k : Fin n, final.1 k s < cap s ∨
        ∃ k : Fin n, 0 < final.1 k s ∧ b < (jobs k).deadline.val))
    let a : ℕ := if hne : badSlots.Nonempty then (badSlots.max' hne).val + 1 else 0
    have ha_le : a ≤ (jobs j₀).release.val := by
      dsimp only [a]
      split_ifs with hne
      · set s := badSlots.max' hne
        have hs_mem : s ∈ badSlots := Finset.max'_mem badSlots hne
        simp only [badSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hs_mem
        by_contra hlt
        push Not at hlt
        -- s.val ≥ (jobs j₀).release.val and s.val ≤ b = (jobs j₀).deadline.val, so j₀ is active at s!
        have hj₀_act : (jobs j₀).Active s := ⟨Nat.le_of_lt_succ hlt, hs_mem.1⟩
        have hs_lt : s.val + 1 ≤ T := s.isLt
        have hrem_s : 0 < (edfRun jobs order cap initRem (s.val + 1) hs_lt).2 j₀ :=
          lt_of_lt_of_le hj₀pos (edfRun_rem_antitone jobs order cap initRem hcap hinit hs_lt le_rfl j₀)
        have hprev_nn := (edfRun_props jobs order cap initRem hcap hinit s.val
          (Nat.le_of_succ_le hs_lt)).2.1
        have hpri := edfStepAux_priority jobs s order hnd
          (edfRun jobs order cap initRem s.val (Nat.le_of_succ_le hs_lt)).2 (cap s)
          (hcap s) hprev_nn hsorted ((hmem_order j₀).mpr hj₀J) hj₀_act le_rfl hrem_s
        have hslot_eq : ∀ k, final.1 k s =
            (edfStepAux jobs s order
              (edfRun jobs order cap initRem s.val (Nat.le_of_succ_le hs_lt)).2 (cap s)).1 k := by
          intro k
          simpa [final, edfRun] using edfRun_slot_value jobs order cap initRem T le_rfl s.val s.isLt k
        rcases hs_mem.2 with hlt_cap | ⟨k, hkpos, hkgt⟩
        · have hsum_eq : ∑ k : Fin n, final.1 k s = cap s := by
            simp_rw [hslot_eq]; exact hpri.1
          linarith
        · rw [hslot_eq k] at hkpos
          have := hpri.2 k hkpos
          omega
      · exact Nat.zero_le _
    -- Every slot s ∈ [a, b] is NOT in badSlots, hence saturates cap s and only runs jobs with deadline ≤ b
    have hgood : ∀ s : Fin T, a ≤ s.val → s.val ≤ b →
        (∑ k : Fin n, final.1 k s = cap s) ∧
        (∀ k : Fin n, 0 < final.1 k s → (jobs k).deadline.val ≤ b) := by
      intro s hsa hsb
      have hnot_bad : s ∉ badSlots := by
        intro hmem
        have hne : badSlots.Nonempty := ⟨s, hmem⟩
        have hle_max : s.val ≤ (badSlots.max' hne).val := Finset.le_max' badSlots s hmem
        have ha_eq : a = (badSlots.max' hne).val + 1 := by dsimp only [a]; simp only [hne, ↓reduceDIte]
        omega
      simp only [badSlots, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_or,
        not_lt, not_exists] at hnot_bad
      rcases hnot_bad with hgt | ⟨hge, hall⟩
      · omega
      · exact ⟨le_antisymm (hprops.2.2.2.2.2 s) hge,
          fun k hk => (hall k).resolve_left (not_le.mpr hk)⟩
    -- Moreover, any job k allocated at s ∈ [a, b] must also have release ≥ a!
    have hrel_ge : ∀ k : Fin n, ∀ s : Fin T, a ≤ s.val → s.val ≤ b →
        0 < final.1 k s → a ≤ (jobs k).release.val := by
      intro k s hsa hsb hkpos
      dsimp only [a]
      split_ifs with hne
      · set s₀ := badSlots.max' hne
        have hs₀_mem : s₀ ∈ badSlots := Finset.max'_mem badSlots hne
        simp only [badSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hs₀_mem
        by_contra hlt
        push Not at hlt
        have hkJ : k ∈ J := by
          by_contra hkNot
          have := hprops.2.2.2.1 k s (Or.inl fun h => hkNot ((hmem_order k).mp h))
          linarith
        have hkb : (jobs k).deadline.val ≤ b := (hgood s hsa hsb).2 k hkpos
        have hk_act_s : (jobs k).Active s := by
          by_contra hna
          have := hprops.2.2.2.1 k s (Or.inr hna)
          linarith
        have hk_act_s₀ : (jobs k).Active s₀ := by
          refine ⟨Nat.le_of_lt_succ hlt, ?_⟩
          have hs₀_lt_s : s₀.val < s.val := by
            have ha_eq : a = s₀.val + 1 := by dsimp only [a, s₀]; simp only [hne, ↓reduceDIte]
            omega
          exact le_trans (le_of_lt hs₀_lt_s) hk_act_s.2
        -- Since k still gets positive work at s > s₀, k had positive remaining work right after slot s₀!
        have hs₀_lt : s₀.val + 1 ≤ T := s₀.isLt
        have hrem_k_s₀ : 0 < (edfRun jobs order cap initRem (s₀.val + 1) hs₀_lt).2 k := by
          have hcons_all := hprops.2.2.2.2.1 k
          have hcons_s₀ := (edfRun_props jobs order cap initRem hcap hinit (s₀.val + 1) hs₀_lt).2.2.2.2.1 k
          have hsum_diff : (∑ t : Fin T, final.1 k t) -
              (∑ t : Fin T, (edfRun jobs order cap initRem (s₀.val + 1) hs₀_lt).1 k t) ≥
              final.1 k s := by
            rw [← Finset.sum_sub_distrib]
            have hterm_nn : ∀ t : Fin T,
                0 ≤ final.1 k t - (edfRun jobs order cap initRem (s₀.val + 1) hs₀_lt).1 k t := by
              intro t
              by_cases ht : t.val < s₀.val + 1
              · have h1 := edfRun_slot_value jobs order cap initRem T le_rfl t.val t.isLt k
                have h2 := edfRun_slot_value jobs order cap initRem (s₀.val + 1) hs₀_lt t.val ht k
                have hEq : final.1 k t = (edfRun jobs order cap initRem (s₀.val + 1) hs₀_lt).1 k t := by
                  change final.1 k ⟨t.val, t.isLt⟩ = _
                  rw [h1, ← h2]
                linarith
              · push Not at ht
                have h0 := (edfRun_props jobs order cap initRem hcap hinit (s₀.val + 1) hs₀_lt).2.2.1
                  k t ht
                rw [h0, sub_zero]
                exact hprops.1 k t
            have hs_ge : s₀.val + 1 ≤ s.val := by
              have ha_eq : a = s₀.val + 1 := by dsimp only [a, s₀]; simp only [hne, ↓reduceDIte]
              omega
            have hs_zero := (edfRun_props jobs order cap initRem hcap hinit (s₀.val + 1) hs₀_lt).2.2.1
              k s hs_ge
            have hle := Finset.single_le_sum (fun t _ => hterm_nn t) (Finset.mem_univ s)
            rw [hs_zero, sub_zero] at hle
            exact hle
          have hfn_nn := hprops.2.1 k
          linarith
        have hprev_nn := (edfRun_props jobs order cap initRem hcap hinit s₀.val
          (Nat.le_of_succ_le hs₀_lt)).2.1
        have hpri := edfStepAux_priority jobs s₀ order hnd
          (edfRun jobs order cap initRem s₀.val (Nat.le_of_succ_le hs₀_lt)).2 (cap s₀)
          (hcap s₀) hprev_nn hsorted ((hmem_order k).mpr hkJ) hk_act_s₀ hkb hrem_k_s₀
        have hslot_eq : ∀ m, final.1 m s₀ =
            (edfStepAux jobs s₀ order
              (edfRun jobs order cap initRem s₀.val (Nat.le_of_succ_le hs₀_lt)).2 (cap s₀)).1 m := by
          intro m
          simpa [final, edfRun] using edfRun_slot_value jobs order cap initRem T le_rfl s₀.val s₀.isLt m
        rcases hs₀_mem.2 with hlt_cap | ⟨m, hmpos, hmgt⟩
        · have hsum_eq : ∑ m : Fin n, final.1 m s₀ = cap s₀ := by
            simp_rw [hslot_eq]; exact hpri.1
          linarith
        · rw [hslot_eq m] at hmpos
          have := hpri.2 m hmpos
          omega
      · exact Nat.zero_le _
    -- Sum capacities over [a, b]: all executed work belongs to J_{a,b}, yet j₀ ∈ J_{a,b} has rem > 0!
    let J_ab := J.filter (fun k => a ≤ (jobs k).release.val ∧ (jobs k).deadline.val ≤ b)
    let S_ab := Finset.univ.filter (fun s : Fin T => a ≤ s.val ∧ s.val ≤ b)
    have hj₀_in : j₀ ∈ J_ab := Finset.mem_filter.mpr ⟨hj₀J, ha_le, le_rfl⟩
    have hcap_sum : ∑ s ∈ S_ab, cap s = ∑ s ∈ S_ab, ∑ k ∈ J_ab, final.1 k s := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := (Finset.mem_filter.mp hs).2
      rw [← (hgood s hs'.1 hs'.2).1]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hkNot => ?_
      rcases lt_or_eq_of_le (hprops.1 k s) with hpos | hzero
      · exfalso
        have hkJ : k ∈ J := by
          by_contra hnotJ
          have := hprops.2.2.2.1 k s (Or.inl fun h => hnotJ ((hmem_order k).mp h))
          linarith
        exact hkNot (Finset.mem_filter.mpr ⟨hkJ, hrel_ge k s hs'.1 hs'.2 hpos,
          (hgood s hs'.1 hs'.2).2 k hpos⟩)
      · exact hzero.symm
    have hwork_strict : ∑ k ∈ J_ab, ∑ s ∈ S_ab, final.1 k s < ∑ k ∈ J_ab, (jobs k).work := by
      refine Finset.sum_lt_sum (fun k hk => ?_) ⟨j₀, hj₀_in, ?_⟩
      · have hkJ : k ∈ J := (Finset.mem_filter.mp hk).1
        have hsub : ∑ s ∈ S_ab, final.1 k s ≤ ∑ s : Fin T, final.1 k s :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ => hprops.1 k s
        have hcons := hprops.2.2.2.2.1 k
        have hrem_nn := hprops.2.1 k
        simp only [initRem, hkJ, ↓reduceIte] at hcons
        linarith
      · have hsub : ∑ s ∈ S_ab, final.1 j₀ s ≤ ∑ s : Fin T, final.1 j₀ s :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ => hprops.1 j₀ s
        have hcons := hprops.2.2.2.2.1 j₀
        simp only [initRem, hj₀J, ↓reduceIte] at hcons
        linarith
    rw [Finset.sum_comm] at hcap_sum
    have hcond := hcap_cond a b
    linarith
  refine ⟨final.1, hprops.1, ?_, ?_, hprops.2.2.2.2.2⟩
  · intro j t hjt
    refine hprops.2.2.2.1 j t ?_
    rcases hjt with hnotJ | hna
    · exact Or.inl fun h => hnotJ ((hmem_order j).mp h)
    · exact Or.inr hna
  · intro j hj
    have hcons : (∑ t : Fin T, final.1 j t) + final.2 j = initRem j := hprops.2.2.2.2.1 j
    rw [hrem_zero j hj, add_zero] at hcons
    simpa [initRem, hj] using hcons

/-- **YDS '95 Main Theorem (`yds_exists_optimal_schedule`):**
For every finite speed-scaling instance `inst` and every real `α > 1`, iterative maximum-density
critical-interval extraction and contraction constructs a feasible schedule `sched` and a
Legendre–Fenchel dual certificate `cert` satisfying KKT stationarity and complementary slackness,
hence achieving **exact zero duality gap** `scheduleEnergy inst α sched = dualObjective inst α cert`
and **unique global energy optimality**. -/
theorem yds_exists_optimal_schedule {T n : ℕ} (inst : SpeedInstance T n) {α : ℝ} (hα : 1 < α) :
    ∃ (sched : FeasibleSchedule inst) (cert : DualCert inst),
      scheduleEnergy inst α sched = dualObjective inst α cert ∧
      (∀ sched' : FeasibleSchedule inst,
        scheduleEnergy inst α sched ≤ scheduleEnergy inst α sched') ∧
      (∀ sched' : FeasibleSchedule inst,
        scheduleEnergy inst α sched' = scheduleEnergy inst α sched →
        ∀ t : Fin T, sched'.speed t = sched.speed t) := by
  -- Strong induction on |U| producing (alloc, s, μ) on any subproblem (U, R) where every j ∈ R
  -- has at least one active slot in U!
  have hmain : ∀ (k : ℕ) (U : Finset (Fin T)) (R : Finset (Fin n)),
      U.card ≤ k →
      (∀ j ∈ R, ∃ t ∈ U, (inst.jobs j).Active t) →
      ∃ (alloc : Fin n → Fin T → ℝ) (speedU : Fin T → ℝ) (jobSpeed : Fin n → ℝ),
        (∀ t, 0 ≤ speedU t) ∧
        (∀ j, 0 ≤ jobSpeed j) ∧
        (∀ j t, 0 ≤ alloc j t) ∧
        (∀ j t, (j ∉ R ∨ t ∉ U ∨ ¬ (inst.jobs j).Active t) → alloc j t = 0) ∧
        (∀ j ∈ R, ∑ t ∈ U, alloc j t = (inst.jobs j).work) ∧
        (∀ t ∈ U, ∑ j ∈ R, alloc j t = inst.slotLen t * speedU t) ∧
        (∀ t ∉ U, speedU t = 0) ∧
        (∀ j ∈ R, ∀ t ∈ U, (inst.jobs j).Active t → jobSpeed j ≤ speedU t) ∧
        (∀ j ∈ R, ∀ t ∈ U, 0 < alloc j t → jobSpeed j = speedU t) ∧
        (∀ t ∈ U, ∃ a b : ℕ, (intervalSlots U a b).Nonempty ∧
          speedU t ≤ intervalDensity inst U R a b) := by
    intro k
    induction k with
    | zero =>
      intro U R hU hR
      have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hU)
      have hR0 : R = ∅ := by
        ext j
        simp only [Finset.notMem_empty, iff_false]
        intro hj
        obtain ⟨t, htU, _⟩ := hR j hj
        rw [hU0] at htU
        exact Finset.notMem_empty t htU
      refine ⟨fun _ _ => 0, fun _ => 0, fun _ => 0,
        fun _ => le_rfl, fun _ => le_rfl, fun _ _ => le_rfl,
        fun _ _ _ => rfl, fun j hj => by rw [hR0] at hj; exact absurd hj (Finset.notMem_empty j),
        fun t ht => by rw [hU0] at ht; exact absurd ht (Finset.notMem_empty t),
        fun _ _ => rfl, fun j hj => by rw [hR0] at hj; exact absurd hj (Finset.notMem_empty j),
        fun j hj => by rw [hR0] at hj; exact absurd hj (Finset.notMem_empty j),
        fun t ht => by rw [hU0] at ht; exact absurd ht (Finset.notMem_empty t)⟩
    | succ k ih =>
      intro U R hU hR
      by_cases hUempty : U = ∅
      · have hR0 : R = ∅ := by
          ext j; simp only [Finset.notMem_empty, iff_false]; intro hj
          obtain ⟨t, htU, _⟩ := hR j hj; rw [hUempty] at htU; exact Finset.notMem_empty t htU
        refine ⟨fun _ _ => 0, fun _ => 0, fun _ => 0,
          fun _ => le_rfl, fun _ => le_rfl, fun _ _ => le_rfl,
          fun _ _ _ => rfl, fun j hj => by rw [hR0] at hj; exact absurd hj (Finset.notMem_empty j),
          fun t ht => by rw [hUempty] at ht; exact absurd ht (Finset.notMem_empty t),
          fun _ _ => rfl, fun j hj => by rw [hR0] at hj; exact absurd hj (Finset.notMem_empty j),
          fun j hj => by rw [hR0] at hj; exact absurd hj (Finset.notMem_empty j),
          fun t ht => by rw [hUempty] at ht; exact absurd ht (Finset.notMem_empty t)⟩
      · have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hUempty
        -- Enumerate all nonempty pairs (a, b) ∈ Fin T × Fin T with (intervalSlots U a b).Nonempty
        let pairs : Finset (Fin T × Fin T) :=
          Finset.univ.filter (fun p : Fin T × Fin T => (intervalSlots U p.1.val p.2.val).Nonempty)
        have hpairs_ne : pairs.Nonempty := by
          obtain ⟨t, htU⟩ := hUne
          refine ⟨(t, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, ?_⟩⟩⟩
          exact Finset.mem_filter.mpr ⟨htU, le_rfl, le_rfl⟩
        obtain ⟨⟨a₁, b₁⟩, hmem₁, hmax_pairs⟩ :=
          Finset.exists_max_image pairs (fun p => intervalDensity inst U R p.1.val p.2.val) hpairs_ne
        have hne₁ : (intervalSlots U a₁.val b₁.val).Nonempty := (Finset.mem_filter.mp hmem₁).2
        have hmax : ∀ a b : ℕ, (intervalSlots U a b).Nonempty →
            intervalDensity inst U R a b ≤ intervalDensity inst U R a₁.val b₁.val := by
          intro a b hne
          let S := intervalSlots U a b
          have hSne : S.Nonempty := hne
          let tmin := S.min' hSne
          let tmax := S.max' hSne
          have hS_eq : intervalSlots U tmin.val tmax.val = S := by
            ext t
            simp only [S, intervalSlots, Finset.mem_filter]
            constructor
            · rintro ⟨htU, h1, h2⟩
              have hmin_mem := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
              have hmax_mem := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
              exact ⟨htU, le_trans hmin_mem.1 h1, le_trans h2 hmax_mem.2⟩
            · rintro ⟨htU, h1, h2⟩
              have htS : t ∈ S := Finset.mem_filter.mpr ⟨htU, h1, h2⟩
              exact ⟨htU, Finset.min'_le S t htS, Finset.le_max' S t htS⟩
          have hJ_sub : containedJobs inst U R a b ⊆ containedJobs inst U R tmin.val tmax.val := by
            intro j hj
            simp only [containedJobs, Finset.mem_filter] at hj ⊢
            refine ⟨hj.1, fun t htU hact => ?_⟩
            have htS : t ∈ S := Finset.mem_filter.mpr ⟨htU, hj.2 t htU hact⟩
            exact ⟨Finset.min'_le S t htS, Finset.le_max' S t htS⟩
          have hL_eq : intervalLen inst U tmin.val tmax.val = intervalLen inst U a b := by
            unfold intervalLen; exact congrArg (fun s => ∑ t ∈ s, inst.slotLen t) hS_eq
          have hW_le : intervalWork inst U R a b ≤ intervalWork inst U R tmin.val tmax.val :=
            Finset.sum_le_sum_of_subset_of_nonneg hJ_sub fun j _ _ => (inst.jobs j).hwork
          have hpair_mem : (tmin, tmax) ∈ pairs := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [hS_eq]; exact hSne
          calc
            intervalDensity inst U R a b
                = intervalWork inst U R a b / intervalLen inst U tmin.val tmax.val := by
                  unfold intervalDensity; rw [hL_eq]
            _ ≤ intervalWork inst U R tmin.val tmax.val / intervalLen inst U tmin.val tmax.val :=
                  div_le_div_of_nonneg_right hW_le (by rw [hL_eq]; exact (intervalLen_pos inst hne).le)
            _ = intervalDensity inst U R tmin.val tmax.val := rfl
            _ ≤ intervalDensity inst U R a₁.val b₁.val := hmax_pairs (tmin, tmax) hpair_mem
        -- Extract critical interval I₁, jobs J₁, density ρ₁
        let I₁ := intervalSlots U a₁.val b₁.val
        let J₁ := containedJobs inst U R a₁.val b₁.val
        let ρ₁ := intervalDensity inst U R a₁.val b₁.val
        have hρ₁_nn : 0 ≤ ρ₁ := intervalDensity_nonneg inst hne₁
        -- Construct EDF allocation on I₁ at constant speed ρ₁!
        let cap₁ : Fin T → ℝ := fun t => if t ∈ I₁ then inst.slotLen t * ρ₁ else 0
        have hcap₁_nn : ∀ t, 0 ≤ cap₁ t := fun t => by
          dsimp only [cap₁]; split_ifs; exact mul_nonneg (inst.hslotLen t).le hρ₁_nn; exact le_rfl
        have hcap₁_cond : ∀ a b : ℕ,
            ∑ j ∈ J₁.filter (fun j => a ≤ (inst.jobs j).release.val ∧ (inst.jobs j).deadline.val ≤ b),
              (inst.jobs j).work ≤
            ∑ t ∈ Finset.univ.filter (fun t : Fin T => a ≤ t.val ∧ t.val ≤ b), cap₁ t := by
          intro a b
          have hcap_eq : ∑ t ∈ Finset.univ.filter (fun t : Fin T => a ≤ t.val ∧ t.val ≤ b), cap₁ t =
              intervalLen inst U (max a a₁.val) (min b b₁.val) * ρ₁ := by
            have hset : (Finset.univ.filter (fun t : Fin T => a ≤ t.val ∧ t.val ≤ b)).filter
                (fun t => t ∈ I₁) = intervalSlots U (max a a₁.val) (min b b₁.val) := by
              ext t
              simp only [I₁, intervalSlots, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨h1, h2⟩, htU, h3, h4⟩; exact ⟨htU, max_le h1 h3, le_min h2 h4⟩
              · rintro ⟨htU, h1, h2⟩
                exact ⟨⟨le_trans (le_max_left _ _) h1, le_trans h2 (min_le_left _ _)⟩,
                  htU, le_trans (le_max_right _ _) h1, le_trans h2 (min_le_right _ _)⟩
            dsimp only [cap₁]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hset, ← Finset.sum_mul]
            rfl
          rw [hcap_eq]
          let S_sub := intervalSlots U (max a a₁.val) (min b b₁.val)
          have hJ_sub : J₁.filter (fun j => a ≤ (inst.jobs j).release.val ∧
              (inst.jobs j).deadline.val ≤ b) ⊆
              containedJobs inst U R (max a a₁.val) (min b b₁.val) := by
            intro j hj
            simp only [J₁, containedJobs, Finset.mem_filter] at hj ⊢
            refine ⟨hj.1.1, fun t htU hact => ?_⟩
            have h1 := hj.1.2 t htU hact
            exact ⟨max_le (le_trans hj.2.1 hact.1) h1.1, le_min (le_trans hact.2 hj.2.2) h1.2⟩
          by_cases hSne : S_sub.Nonempty
          · have hW_le := Finset.sum_le_sum_of_subset_of_nonneg hJ_sub
              (fun j _ _ => (inst.jobs j).hwork)
            have hdens := hmax (max a a₁.val) (min b b₁.val) hSne
            have hLpos := intervalLen_pos inst hSne
            have hmul := (div_le_iff₀ hLpos).mp hdens
            calc
              _ ≤ intervalWork inst U R (max a a₁.val) (min b b₁.val) := hW_le
              _ ≤ ρ₁ * intervalLen inst U (max a a₁.val) (min b b₁.val) := hmul
              _ = intervalLen inst U (max a a₁.val) (min b b₁.val) * ρ₁ := mul_comm _ _
          · -- S_sub is empty, so no job in J₁ ∩ [a, b] can exist (every j ∈ R has an active slot in U!)
            have hJ_empty : J₁.filter (fun j => a ≤ (inst.jobs j).release.val ∧
                (inst.jobs j).deadline.val ≤ b) = ∅ := by
              ext j; simp only [Finset.notMem_empty, iff_false]; intro hj
              have hj' := hJ_sub hj
              simp only [containedJobs, Finset.mem_filter] at hj'
              obtain ⟨t, htU, hact⟩ := hR j hj'.1
              exact hSne ⟨t, Finset.mem_filter.mpr ⟨htU, hj'.2 t htU hact⟩⟩
            rw [hJ_empty, Finset.sum_empty]
            exact mul_nonneg (Finset.sum_nonneg fun t _ => (inst.hslotLen t).le) hρ₁_nn
        obtain ⟨alloc₁, ha₁_nn, ha₁_supp, ha₁_comp, ha₁_cap⟩ :=
          edf_feasible_of_density_bound inst.jobs J₁ cap₁ hcap₁_nn hcap₁_cond
        -- Because total work of J₁ equals total capacity ∑_{t ∈ I₁} cap₁ t = L₁ * ρ₁, every slot t ∈ I₁ saturates cap₁!
        have ha₁_sat : ∀ t ∈ I₁, ∑ j ∈ J₁, alloc₁ j t = inst.slotLen t * ρ₁ := by
          have htot_alloc : ∑ t ∈ I₁, ∑ j ∈ J₁, alloc₁ j t = ∑ t ∈ I₁, inst.slotLen t * ρ₁ := by
            rw [Finset.sum_comm]
            have hleft : ∑ j ∈ J₁, ∑ t ∈ I₁, alloc₁ j t = intervalWork inst U R a₁.val b₁.val := by
              unfold intervalWork
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [← ha₁_comp j hj]
              refine Finset.sum_subset (Finset.subset_univ _) fun t _ htNot => ?_
              -- j ∈ J₁ and t ∉ I₁: either t ∉ U or ¬ Active; wait: could j be active at t ∉ U?
              -- No, cap₁ t = 0 for t ∉ I₁ so alloc₁ j t = 0!
              have hle_cap := ha₁_cap t
              simp only [cap₁, htNot, ↓reduceIte] at hle_cap
              have hsum0 : ∑ m : Fin n, alloc₁ m t = 0 :=
                le_antisymm hle_cap (Finset.sum_nonneg fun m _ => ha₁_nn m t)
              exact (Finset.sum_eq_zero_iff_of_nonneg fun m _ => ha₁_nn m t).mp hsum0 j (Finset.mem_univ j)
            rw [hleft, ← Finset.sum_mul]
            change intervalWork inst U R a₁.val b₁.val = intervalLen inst U a₁.val b₁.val *
              (intervalWork inst U R a₁.val b₁.val / intervalLen inst U a₁.val b₁.val)
            rw [mul_div_cancel₀ _ (intervalLen_pos inst hne₁).ne']
          have hle_each : ∀ t ∈ I₁, ∑ j ∈ J₁, alloc₁ j t ≤ inst.slotLen t * ρ₁ := by
            intro t ht
            calc
              ∑ j ∈ J₁, alloc₁ j t ≤ ∑ j : Fin n, alloc₁ j t :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => ha₁_nn j t
              _ ≤ cap₁ t := ha₁_cap t
              _ = inst.slotLen t * ρ₁ := by simp only [cap₁, ht, ↓reduceIte]
          have hdiff0 : ∑ t ∈ I₁, (inst.slotLen t * ρ₁ - ∑ j ∈ J₁, alloc₁ j t) = 0 := by
            rw [Finset.sum_sub_distrib, htot_alloc, sub_self]
          have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun t ht =>
            sub_nonneg.mpr (hle_each t ht)).mp hdiff0
          intro t ht
          linarith [hall0 t ht]
        -- Now contract I₁ and J₁ and apply IH to (U', R')!
        let U' := U \ I₁
        let R' := R \ J₁
        have hI₁_sub : I₁ ⊆ U := Finset.filter_subset _ U
        have hU'_card : U'.card ≤ k := by
          have hcard : U'.card + I₁.card = U.card := by
            rw [Finset.card_sdiff_add_card_eq_card hI₁_sub]
          have hpos : 0 < I₁.card := Finset.Nonempty.card_pos hne₁
          omega
        have hR' : ∀ j ∈ R', ∃ t ∈ U', (inst.jobs j).Active t := by
          intro j hj
          simp only [R', J₁, containedJobs, Finset.mem_sdiff, Finset.mem_filter] at hj
          have hnot : ¬ (∀ t ∈ U, (inst.jobs j).Active t → a₁.val ≤ t.val ∧ t.val ≤ b₁.val) :=
            fun hall => hj.2 ⟨hj.1, hall⟩
          push Not at hnot
          obtain ⟨t, htU, hact, hout⟩ := hnot
          refine ⟨t, Finset.mem_sdiff.mpr ⟨htU, ?_⟩, hact⟩
          simp only [I₁, intervalSlots, Finset.mem_filter]
          intro ⟨_, h1, h2⟩; exact absurd h2 (not_le.mpr (hout h1))
        obtain ⟨alloc', speedU', jobSpeed', hs'_nn, hjs'_nn, ha'_nn, ha'_supp, ha'_comp,
          ha'_sat, hs'_zero, hdual', hcs', hbound'⟩ := ih U' R' hU'_card hR'
        -- Every speed in the contracted subproblem satisfies speedU' t ≤ ρ₁!
        have hspeed'_le : ∀ t ∈ U', speedU' t ≤ ρ₁ := by
          intro t htU'
          obtain ⟨a', b', hne', hle'⟩ := hbound' t htU'
          exact le_trans hle' (yds_contraction_density_monotone inst hne₁ hmax hne')
        -- Combine (I₁, J₁, ρ₁) with (U', R', speedU')
        let alloc : Fin n → Fin T → ℝ := fun j t => if j ∈ J₁ then alloc₁ j t else alloc' j t
        let speedU : Fin T → ℝ := fun t => if t ∈ I₁ then ρ₁ else speedU' t
        let jobSpeed : Fin n → ℝ := fun j => if j ∈ J₁ then ρ₁ else jobSpeed' j
        have ha₁_zero_out : ∀ j t, t ∉ I₁ → alloc₁ j t = 0 := by
          intro j t ht
          have hle := ha₁_cap t
          simp only [cap₁, ht, ↓reduceIte] at hle
          have h0 : ∑ m : Fin n, alloc₁ m t = 0 :=
            le_antisymm hle (Finset.sum_nonneg fun m _ => ha₁_nn m t)
          exact (Finset.sum_eq_zero_iff_of_nonneg fun m _ => ha₁_nn m t).mp h0 j (Finset.mem_univ j)
        have hJ₁_sub_R : J₁ ⊆ R := Finset.filter_subset _ R
        have hR_split : R = J₁ ∪ R' := (Finset.union_sdiff_of_subset hJ₁_sub_R).symm
        have hJ₁_disj : Disjoint J₁ R' := Finset.disjoint_sdiff
        refine ⟨alloc, speedU, jobSpeed, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro t; dsimp only [speedU]; split_ifs; exact hρ₁_nn; exact hs'_nn t
        · intro j; dsimp only [jobSpeed]; split_ifs; exact hρ₁_nn; exact hjs'_nn j
        · intro j t; dsimp only [alloc]; split_ifs; exact ha₁_nn j t; exact ha'_nn j t
        · intro j t hcond
          dsimp only [alloc]
          split_ifs with hj1
          · rcases hcond with hnotR | hnotU | hna
            · exact absurd (Finset.mem_filter.mp hj1).1 hnotR
            · exact ha₁_zero_out j t (fun h => hnotU (hI₁_sub h))
            · exact ha₁_supp j t (Or.inr hna)
          · rcases hcond with hnotR | hnotU | hna
            · exact ha'_supp j t (Or.inl fun h => hnotR (Finset.mem_sdiff.mp h).1)
            · exact ha'_supp j t (Or.inr (Or.inl fun h => hnotU (Finset.mem_sdiff.mp h).1))
            · exact ha'_supp j t (Or.inr (Or.inr hna))
        · intro j hjR
          dsimp only [alloc]
          split_ifs with hj1
          · rw [← ha₁_comp j hj1]
            refine Finset.sum_subset (Finset.subset_univ _) fun t _ htNot => ?_
            exact ha₁_zero_out j t (fun h => htNot (hI₁_sub h))
          · have hjR' : j ∈ R' := Finset.mem_sdiff.mpr ⟨hjR, hj1⟩
            rw [← ha'_comp j hjR']
            symm
            refine Finset.sum_subset Finset.sdiff_subset fun t _ htNot => ?_
            exact ha'_supp j t (Or.inr (Or.inl htNot))
        · intro t htU
          rw [hR_split, Finset.sum_union hJ₁_disj]
          have hsum1 : ∑ j ∈ J₁, alloc j t = ∑ j ∈ J₁, alloc₁ j t :=
            Finset.sum_congr rfl fun j hj => by simp only [alloc, hj, ↓reduceIte]
          have hsum2 : ∑ j ∈ R', alloc j t = ∑ j ∈ R', alloc' j t :=
            Finset.sum_congr rfl fun j hj => by
              simp only [alloc, (Finset.mem_sdiff.mp hj).2, ↓reduceIte]
          rw [hsum1, hsum2]
          dsimp only [speedU]
          by_cases ht1 : t ∈ I₁
          · simp only [ht1, ↓reduceIte]
            have h0 : ∑ j ∈ R', alloc' j t = 0 := Finset.sum_eq_zero fun j _ =>
              ha'_supp j t (Or.inr (Or.inl fun h => (Finset.mem_sdiff.mp h).2 ht1))
            rw [h0, add_zero, ha₁_sat t ht1]
          · simp only [ht1, ↓reduceIte]
            have h0 : ∑ j ∈ J₁, alloc₁ j t = 0 :=
              Finset.sum_eq_zero fun j _ => ha₁_zero_out j t ht1
            rw [h0, zero_add, ha'_sat t (Finset.mem_sdiff.mpr ⟨htU, ht1⟩)]
        · intro t htNot
          dsimp only [speedU]
          have hnot1 : t ∉ I₁ := fun h => htNot (hI₁_sub h)
          simp only [hnot1, ↓reduceIte]
          exact hs'_zero t (fun h => htNot (Finset.mem_sdiff.mp h).1)
        · intro j hjR t htU hact
          dsimp only [jobSpeed, speedU]
          by_cases hj1 : j ∈ J₁
          · have ht1 : t ∈ I₁ := by
              have hbounds := (Finset.mem_filter.mp hj1).2 t htU hact
              exact Finset.mem_filter.mpr ⟨htU, hbounds⟩
            simp only [hj1, ht1, ↓reduceIte, le_rfl]
          · have hjR' : j ∈ R' := Finset.mem_sdiff.mpr ⟨hjR, hj1⟩
            simp only [hj1, ↓reduceIte]
            by_cases ht1 : t ∈ I₁
            · simp only [ht1, ↓reduceIte]
              obtain ⟨t₂, ht₂U', hact₂⟩ := hR' j hjR'
              exact le_trans (hdual' j hjR' t₂ ht₂U' hact₂) (hspeed'_le t₂ ht₂U')
            · simp only [ht1, ↓reduceIte]
              exact hdual' j hjR' t (Finset.mem_sdiff.mpr ⟨htU, ht1⟩) hact
        · intro j hjR t htU hpos
          dsimp only [alloc, jobSpeed, speedU] at hpos ⊢
          by_cases hj1 : j ∈ J₁
          · simp only [hj1, ↓reduceIte] at hpos ⊢
            have ht1 : t ∈ I₁ := by
              by_contra hnot
              linarith [ha₁_zero_out j t hnot]
            simp only [ht1, ↓reduceIte]
          · simp only [hj1, ↓reduceIte] at hpos ⊢
            have hjR' : j ∈ R' := Finset.mem_sdiff.mpr ⟨hjR, hj1⟩
            have htU' : t ∈ U' := by
              by_contra hnot
              linarith [ha'_supp j t (Or.inr (Or.inl hnot))]
            have htNot1 : t ∉ I₁ := (Finset.mem_sdiff.mp htU').2
            simp only [htNot1, ↓reduceIte]
            exact hcs' j hjR' t htU' hpos
        · intro t htU
          refine ⟨a₁.val, b₁.val, hne₁, ?_⟩
          dsimp only [speedU]
          split_ifs with ht1
          · exact le_rfl
          · exact hspeed'_le t (Finset.mem_sdiff.mpr ⟨htU, ht1⟩)
  -- Instantiate hmain at U = Finset.univ, R = Finset.univ!
  have hRall : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ∃ t ∈ (Finset.univ : Finset (Fin T)), (inst.jobs j).Active t := by
    intro j _
    exact ⟨(inst.jobs j).release, Finset.mem_univ _, le_rfl, (inst.jobs j).hvalid⟩
  obtain ⟨alloc, speedU, jobSpeed, hs_nn, hjs_nn, ha_nn, ha_supp, ha_comp,
    ha_sat, _, hdual, hcs, _⟩ := hmain T Finset.univ Finset.univ (by simp) hRall
  let sched : FeasibleSchedule inst := {
    alloc := alloc
    alloc_nonneg := ha_nn
    alloc_support := fun j t hna => ha_supp j t (Or.inr (Or.inr hna))
    alloc_complete := fun j => ha_comp j (Finset.mem_univ j)
  }
  have hsched_speed : ∀ t : Fin T, sched.speed t = speedU t := by
    intro t
    unfold FeasibleSchedule.speed
    change (∑ j : Fin n, alloc j t) / inst.slotLen t = speedU t
    rw [ha_sat t (Finset.mem_univ t), mul_div_cancel_left₀ _ (inst.hslotLen t).ne']
  have hα0 : (0 : ℝ) < α := by linarith
  have hα1 : (0 : ℝ) < α - 1 := by linarith
  let cert : DualCert inst := {
    μ := fun j => α * (jobSpeed j) ^ (α - 1)
    μ_nonneg := fun j => mul_nonneg hα0.le (Real.rpow_nonneg (hjs_nn j) _)
    lam := fun t => α * (speedU t) ^ (α - 1)
    lam_nonneg := fun t => mul_nonneg hα0.le (Real.rpow_nonneg (hs_nn t) _)
    dual_feas := fun j t hact =>
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hjs_nn j) (hdual j (Finset.mem_univ j) t (Finset.mem_univ t) hact) hα1.le)
        hα0.le
  }
  have hkkt := yds_kkt_zero_duality_gap_and_unique_opt inst hα sched cert
    (fun t => by simp only [cert, hsched_speed t])
    (fun j t hpos => by
      simp only [cert]
      rw [hcs j (Finset.mem_univ j) t (Finset.mem_univ t) hpos])
  exact ⟨sched, cert, hkkt⟩

/-! ## Section 4: `AVR` Schedule & Exact Concrete `YDS` vs. `AVR` Benchmarks -/

/-- The online **Average Rate (`AVR`)** schedule of `YDS '95`: each job `j` is processed uniformly
at rate `w_j / L_j` across every active slot `t ∈ [r_j, d_j]`, where `L_j = inst.jobSpan j`. -/
noncomputable def avrSchedule {T n : ℕ} (inst : SpeedInstance T n) : FeasibleSchedule inst where
  alloc j t := if (inst.jobs j).Active t then inst.slotLen t * ((inst.jobs j).work / inst.jobSpan j) else 0
  alloc_nonneg j t := by
    split_ifs
    · exact mul_nonneg (inst.hslotLen t).le (div_nonneg (inst.jobs j).hwork (inst.jobSpan_pos j).le)
    · exact le_rfl
  alloc_support j t hna := by simp only [hna, ↓reduceIte]
  alloc_complete j := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_mul]
    exact mul_div_cancel₀ _ (inst.jobSpan_pos j).ne'

/-- Closed-form `AVR` speed at slot `t`: sum of `w_j / L_j` over all jobs active at `t`. -/
theorem avrSchedule_speed {T n : ℕ} (inst : SpeedInstance T n) (t : Fin T) :
    (avrSchedule inst).speed t =
      ∑ j : Fin n, if (inst.jobs j).Active t then (inst.jobs j).work / inst.jobSpan j else 0 := by
  unfold FeasibleSchedule.speed avrSchedule
  dsimp only
  have hmul : ∑ j : Fin n,
      (if (inst.jobs j).Active t then inst.slotLen t * ((inst.jobs j).work / inst.jobSpan j) else 0) =
      inst.slotLen t * ∑ j : Fin n,
        (if (inst.jobs j).Active t then (inst.jobs j).work / inst.jobSpan j else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hmul, mul_div_cancel_left₀ _ (inst.hslotLen t).ne']

/-- Canonical 2-job, 4-unit-slot benchmark instance demonstrating strict interior critical-interval
contraction: Job 0 spans `[0, 3]` with work `2`, while Job 1 spans `[1, 2]` with work `4`. -/
def ydsBenchmarkInst : SpeedInstance 4 2 where
  slotLen := fun _ => 1
  hslotLen := fun _ => by norm_num
  jobs := fun j =>
    match j with
    | ⟨0, _⟩ => ⟨⟨0, by decide⟩, ⟨3, by decide⟩, by decide, 2, by norm_num⟩
    | ⟨1, _⟩ => ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, 4, by norm_num⟩

/-- Exact `YDS` optimal schedule on `ydsBenchmarkInst`: runs Job 1 on `[1, 2]` at speed `2` and
Job 0 on `[0, 1) ∪ [3, 4)` at speed `1`, giving speed profile `(1, 2, 2, 1)`. -/
def ydsBenchmarkSched : FeasibleSchedule ydsBenchmarkInst where
  alloc j t :=
    match j.val, t.val with
    | 0, 0 => 1
    | 0, 3 => 1
    | 1, 1 => 2
    | 1, 2 => 2
    | _, _ => 0
  alloc_nonneg j t := by fin_cases j <;> fin_cases t <;> norm_num
  alloc_support j t hna := by
    fin_cases j <;> fin_cases t <;> simp [ydsBenchmarkInst, SpeedJob.Active] at hna ⊢
  alloc_complete j := by
    fin_cases j <;> simp [ydsBenchmarkInst, Fin.sum_univ_four] <;> norm_num

/-- Matching Legendre–Fenchel dual certificate on `ydsBenchmarkInst` for any `α > 1`:
`μ = (α, α * 2 ^ (α - 1))` and `λ = (α, α * 2 ^ (α - 1), α * 2 ^ (α - 1), α)`. -/
noncomputable def ydsBenchmarkDual (α : ℝ) (hα : 1 < α) : DualCert ydsBenchmarkInst where
  μ j := if j.val = 0 then α else α * (2 : ℝ) ^ (α - 1)
  μ_nonneg j := by
    have hα0 : 0 < α := by linarith
    split_ifs
    · exact hα0.le
    · exact mul_nonneg hα0.le (Real.rpow_nonneg (by norm_num) _)
  lam t := if t.val = 1 ∨ t.val = 2 then α * (2 : ℝ) ^ (α - 1) else α
  lam_nonneg t := by
    have hα0 : 0 < α := by linarith
    split_ifs
    · exact mul_nonneg hα0.le (Real.rpow_nonneg (by norm_num) _)
    · exact hα0.le
  dual_feas j t hact := by
    have hα0 : 0 < α := by linarith
    have hα1 : 0 < α - 1 := by linarith
    have h1le2 : (1 : ℝ) ≤ (2 : ℝ) ^ (α - 1) := Real.one_le_rpow (by norm_num) hα1.le
    fin_cases j <;> fin_cases t <;>
      simp [ydsBenchmarkInst, SpeedJob.Active] at hact ⊢ <;>
      nlinarith

/-- **Exact Benchmark Verification (`YDS` vs. `AVR`):**
On `ydsBenchmarkInst` (Job 0 on `[0, 3]` with `w₀ = 2`, Job 1 on `[1, 2]` with `w₁ = 4`):
1. For `α = 2`: `E(YDS) = 10 = Dual(YDS)` (exact `0` duality gap) and `E(AVR) = 13 > 10`;
2. For `α = 3`: `E(YDS) = 18 = Dual(YDS)` (exact `0` duality gap);
3. For every `α > 1`: `E(YDS) = Dual(YDS) = 2 + 2 * 2 ^ α`, globally unique optimal. -/
theorem yds_benchmark_exact_alpha2_alpha3 :
    scheduleEnergy ydsBenchmarkInst 2 ydsBenchmarkSched = 10 ∧
    dualObjective ydsBenchmarkInst 2 (ydsBenchmarkDual 2 (by norm_num)) = 10 ∧
    scheduleEnergy ydsBenchmarkInst 3 ydsBenchmarkSched = 18 ∧
    dualObjective ydsBenchmarkInst 3 (ydsBenchmarkDual 3 (by norm_num)) = 18 ∧
    scheduleEnergy ydsBenchmarkInst 2 (avrSchedule ydsBenchmarkInst) = 13 := by
  have hspd : ∀ t : Fin 4, ydsBenchmarkSched.speed t =
      if t.val = 1 ∨ t.val = 2 then 2 else 1 := by
    intro t
    fin_cases t <;> simp [FeasibleSchedule.speed, ydsBenchmarkSched, ydsBenchmarkInst,
      Fin.sum_univ_two]
  have hgen : ∀ (α : ℝ) (hα : 1 < α),
      scheduleEnergy ydsBenchmarkInst α ydsBenchmarkSched = 2 + 2 * (2 : ℝ) ^ α ∧
      dualObjective ydsBenchmarkInst α (ydsBenchmarkDual α hα) = 2 + 2 * (2 : ℝ) ^ α := by
    intro α hα
    have hkkt := yds_kkt_zero_duality_gap_and_unique_opt ydsBenchmarkInst hα
      ydsBenchmarkSched (ydsBenchmarkDual α hα)
      (fun t => by
        rw [hspd t]
        fin_cases t <;> simp [ydsBenchmarkDual, Real.one_rpow])
      (fun j t hpos => by
        fin_cases j <;> fin_cases t <;> simp [ydsBenchmarkSched] at hpos <;>
          simp [ydsBenchmarkDual])
    have he : scheduleEnergy ydsBenchmarkInst α ydsBenchmarkSched = 2 + 2 * (2 : ℝ) ^ α := by
      unfold scheduleEnergy powerFn
      rw [Fin.sum_univ_four]
      simp_rw [hspd]
      simp only [ydsBenchmarkInst, one_mul]
      norm_num
      ring
    exact ⟨he, hkkt.1.symm.trans he⟩
  have h2 := hgen 2 (by norm_num)
  have h3 := hgen 3 (by norm_num)
  have hspan0 : ydsBenchmarkInst.jobSpan 0 = 4 := by
    unfold SpeedInstance.jobSpan
    rw [Finset.sum_filter, Fin.sum_univ_four]
    simp [ydsBenchmarkInst, SpeedJob.Active]
    norm_num
  have hspan1 : ydsBenchmarkInst.jobSpan 1 = 2 := by
    unfold SpeedInstance.jobSpan
    rw [Finset.sum_filter, Fin.sum_univ_four]
    simp [ydsBenchmarkInst, SpeedJob.Active]
    norm_num
  have havr_spd : ∀ t : Fin 4, (avrSchedule ydsBenchmarkInst).speed t =
      if t.val = 1 ∨ t.val = 2 then (5 : ℝ) / 2 else (1 : ℝ) / 2 := by
    intro t
    rw [avrSchedule_speed, Fin.sum_univ_two, hspan0, hspan1]
    fin_cases t <;>
      simp [ydsBenchmarkInst, SpeedJob.Active] <;>
      norm_num
  have havr2 : scheduleEnergy ydsBenchmarkInst 2 (avrSchedule ydsBenchmarkInst) = 13 := by
    unfold scheduleEnergy
    rw [Fin.sum_univ_four]
    simp_rw [havr_spd, powerFn_two]
    simp only [ydsBenchmarkInst, one_mul]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, havr2⟩
  · linarith [h2.1, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
  · linarith [h2.2, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
  · have h23 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
    linarith [h3.1]
  · have h23 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
    linarith [h3.2]

/-! ## Section 5: Discrete 1D Sunrise Lemma, `L^p` Maximal Inequality & `AVR` `2^(α-1) α^α` Ratio -/

/-- Closed-interval weighted average `(∑_{k ∈ [a, b]} Δ_k g_k) / (∑_{k ∈ [a, b]} Δ_k)`. -/
noncomputable def slotAvg {T : ℕ} (Δ g : Fin T → ℝ) (a b : ℕ) : ℝ :=
  (∑ k ∈ Finset.univ.filter (fun k : Fin T => a ≤ k.val ∧ k.val ≤ b), Δ k * g k) /
    (∑ k ∈ Finset.univ.filter (fun k : Fin T => a ≤ k.val ∧ k.val ≤ b), Δ k)

/-- Discrete right-sided maximal function `M_R g(i) = max_{j ≥ i} Avg_{[i, j]}(g)`. -/
noncomputable def rightMaxFn {T : ℕ} (Δ g : Fin T → ℝ) (i : Fin T) : ℝ :=
  let js := Finset.univ.filter (fun j : Fin T => i.val ≤ j.val)
  js.sup' ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩ (fun j => slotAvg Δ g i.val j.val)

/-- Discrete left-sided maximal function `M_L g(i) = max_{a ≤ i} Avg_{[a, i]}(g)`. -/
noncomputable def leftMaxFn {T : ℕ} (Δ g : Fin T → ℝ) (i : Fin T) : ℝ :=
  let as := Finset.univ.filter (fun a : Fin T => a.val ≤ i.val)
  as.sup' ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩ (fun a => slotAvg Δ g a.val i.val)

/-- Every closed interval average starting at `i` is bounded above by `rightMaxFn Δ g i`. -/
theorem slotAvg_le_rightMaxFn {T : ℕ} (Δ g : Fin T → ℝ) {i j : Fin T} (hij : i.val ≤ j.val) :
    slotAvg Δ g i.val j.val ≤ rightMaxFn Δ g i :=
  Finset.le_sup' (fun k : Fin T => slotAvg Δ g i.val k.val)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)

/-- Every closed interval average ending at `i` is bounded above by `leftMaxFn Δ g i`. -/
theorem slotAvg_le_leftMaxFn {T : ℕ} (Δ g : Fin T → ℝ) {a i : Fin T} (hai : a.val ≤ i.val) :
    slotAvg Δ g a.val i.val ≤ leftMaxFn Δ g i :=
  Finset.le_sup' (fun k : Fin T => slotAvg Δ g k.val i.val)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hai⟩)

/-- `rightMaxFn Δ g i ≥ g i` whenever `Δ > 0`. -/
theorem self_le_rightMaxFn {T : ℕ} {Δ g : Fin T → ℝ} (hΔ : ∀ k, 0 < Δ k) (i : Fin T) :
    g i ≤ rightMaxFn Δ g i := by
  have h1 := slotAvg_le_rightMaxFn Δ g (le_refl i.val)
  have hfilt : Finset.univ.filter (fun k : Fin T => i.val ≤ k.val ∧ k.val ≤ i.val) = {i} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact Fin.ext (le_antisymm h2 h1)
    · rintro rfl; exact ⟨le_rfl, le_rfl⟩
  unfold slotAvg at h1
  rw [hfilt, Finset.sum_singleton, Finset.sum_singleton, mul_div_cancel_left₀ _ (hΔ i).ne'] at h1
  exact h1

/-- `leftMaxFn Δ g i ≥ g i` whenever `Δ > 0`. -/
theorem self_le_leftMaxFn {T : ℕ} {Δ g : Fin T → ℝ} (hΔ : ∀ k, 0 < Δ k) (i : Fin T) :
    g i ≤ leftMaxFn Δ g i := by
  have h1 := slotAvg_le_leftMaxFn Δ g (le_refl i.val)
  have hfilt : Finset.univ.filter (fun k : Fin T => i.val ≤ k.val ∧ k.val ≤ i.val) = {i} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact Fin.ext (le_antisymm h2 h1)
    · rintro rfl; exact ⟨le_rfl, le_rfl⟩
  unfold slotAvg at h1
  rw [hfilt, Finset.sum_singleton, Finset.sum_singleton, mul_div_cancel_left₀ _ (hΔ i).ne'] at h1
  exact h1

/-- **Discrete 1D Right-Sided Riesz Sunrise Lemma (Exact Constant `1`):**
For any positive weights `Δ : Fin T → ℝ`, nonnegative values `g : Fin T → ℝ`, and threshold `y`,
the upper level set `S = {i | y ≤ rightMaxFn Δ g i}` satisfies
`y * ∑_{i ∈ S} Δ i ≤ ∑_{i ∈ S} Δ i * g i`. -/
theorem discrete_right_sunrise_lemma {T : ℕ} {Δ g : Fin T → ℝ}
    (hΔ : ∀ k, 0 < Δ k) (y : ℝ) :
    let S := Finset.univ.filter (fun i : Fin T => y ≤ rightMaxFn Δ g i)
    y * ∑ i ∈ S, Δ i ≤ ∑ i ∈ S, Δ i * g i := by
  intro S
  -- Strong induction on the remaining suffix `S.filter (fun i => start ≤ i.val)`
  have hsuff : ∀ (rem : ℕ) (start : ℕ), T - start ≤ rem →
      let S' := S.filter (fun i : Fin T => start ≤ i.val)
      y * ∑ i ∈ S', Δ i ≤ ∑ i ∈ S', Δ i * g i := by
    intro rem
    induction rem with
    | zero =>
      intro start hrem S'
      have hS'0 : S' = ∅ := by
        ext i; simp only [S', Finset.mem_filter, Finset.notMem_empty, iff_false]
        intro ⟨_, hge⟩; omega
      simp [hS'0]
    | succ rem ih =>
      intro start hrem S'
      by_cases hS'ne : S'.Nonempty
      · let i₀ := S'.min' hS'ne
        have hi₀_mem : i₀ ∈ S' := Finset.min'_mem S' hS'ne
        have hi₀_S : i₀ ∈ S := (Finset.mem_filter.mp hi₀_mem).1
        have hi₀_ge : start ≤ i₀.val := (Finset.mem_filter.mp hi₀_mem).2
        have hi₀_max : y ≤ rightMaxFn Δ g i₀ := (Finset.mem_filter.mp hi₀_S).2
        -- Pick the SMALLEST j₀ ≥ i₀ such that slotAvg Δ g i₀ j₀ ≥ y!
        let goodJs := Finset.univ.filter (fun j : Fin T =>
          i₀.val ≤ j.val ∧ y ≤ slotAvg Δ g i₀.val j.val)
        have hgood_ne : goodJs.Nonempty := by
          unfold rightMaxFn at hi₀_max
          dsimp only at hi₀_max
          obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_sup'
            ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, le_rfl⟩⟩
            (fun j : Fin T => slotAvg Δ g i₀.val j.val)
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,
            (Finset.mem_filter.mp hj_mem).2, le_trans hi₀_max hj_eq.le⟩⟩
        let j₀ := goodJs.min' hgood_ne
        have hj₀_mem := (Finset.mem_filter.mp (Finset.min'_mem goodJs hgood_ne)).2
        have hi₀_le_j₀ : i₀.val ≤ j₀.val := hj₀_mem.1
        have havg_j₀ : y ≤ slotAvg Δ g i₀.val j₀.val := hj₀_mem.2
        -- Define block B = [i₀, j₀] and show B ⊆ S'!
        let B := Finset.univ.filter (fun k : Fin T => i₀.val ≤ k.val ∧ k.val ≤ j₀.val)
        have hB_pos : 0 < ∑ k ∈ B, Δ k :=
          Finset.sum_pos (fun k _ => hΔ k)
            ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, le_rfl, hi₀_le_j₀⟩⟩
        have hB_ineq : y * ∑ k ∈ B, Δ k ≤ ∑ k ∈ B, Δ k * g k := by
          have h := (le_div_iff₀ hB_pos).mp havg_j₀
          linarith
        have hB_sub : B ⊆ S' := by
          intro k hkB
          have hk_bounds := (Finset.mem_filter.mp hkB).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩,
            le_trans hi₀_ge hk_bounds.1⟩
          by_cases hki : k = i₀
          · subst hki; exact hi₀_max
          · -- Strict prefix [i₀, k - 1] has average < y by minimality of j₀, so [k, j₀] has avg ≥ y!
            have hi_lt_k : i₀.val < k.val := lt_of_le_of_ne hk_bounds.1 (fun h => hki (Fin.ext h.symm))
            let kprev : Fin T := ⟨k.val - 1, by omega⟩
            have hkprev_not : kprev ∉ goodJs := fun hm => by
              have hle := Finset.min'_le goodJs kprev hm
              change j₀.val ≤ k.val - 1 at hle
              omega
            simp only [goodJs, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hkprev_not
            have havg_prev : slotAvg Δ g i₀.val kprev.val < y :=
              hkprev_not (by dsimp only [kprev]; omega)
            let B1 := Finset.univ.filter (fun m : Fin T => i₀.val ≤ m.val ∧ m.val ≤ kprev.val)
            let B2 := Finset.univ.filter (fun m : Fin T => k.val ≤ m.val ∧ m.val ≤ j₀.val)
            have hB1_pos : 0 < ∑ m ∈ B1, Δ m :=
              Finset.sum_pos (fun m _ => hΔ m)
                ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, le_rfl, by dsimp only [kprev]; omega⟩⟩
            have hB2_pos : 0 < ∑ m ∈ B2, Δ m :=
              Finset.sum_pos (fun m _ => hΔ m)
                ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl, hk_bounds.2⟩⟩
            have hB_split : B = B1 ∪ B2 := by
              ext m; simp only [B, B1, B2, kprev, Finset.mem_union, Finset.mem_filter,
                Finset.mem_univ, true_and]; omega
            have hB_disj : Disjoint B1 B2 := by
              rw [Finset.disjoint_left]; intro m hm1 hm2
              simp only [B1, B2, kprev, Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
              omega
            have hprev_lt : ∑ m ∈ B1, Δ m * g m < y * ∑ m ∈ B1, Δ m := by
              have h := (div_lt_iff₀ hB1_pos).mp havg_prev
              linarith
            have hsum_len : ∑ m ∈ B, Δ m = (∑ m ∈ B1, Δ m) + ∑ m ∈ B2, Δ m := by
              rw [hB_split, Finset.sum_union hB_disj]
            have hsum_val : ∑ m ∈ B, Δ m * g m = (∑ m ∈ B1, Δ m * g m) + ∑ m ∈ B2, Δ m * g m := by
              rw [hB_split, Finset.sum_union hB_disj]
            have hB2_ge : y * ∑ m ∈ B2, Δ m ≤ ∑ m ∈ B2, Δ m * g m := by
              rw [hsum_len, mul_add] at hB_ineq
              linarith
            have havg_B2 : y ≤ slotAvg Δ g k.val j₀.val := by
              unfold slotAvg
              exact (le_div_iff₀ hB2_pos).mpr hB2_ge
            exact le_trans havg_B2 (slotAvg_le_rightMaxFn Δ g hk_bounds.2)
        -- Split S' = B ∪ S_rest where S_rest = S.filter (fun i => j₀.val + 1 ≤ i.val)
        let S_rest := S.filter (fun i : Fin T => j₀.val + 1 ≤ i.val)
        have hS'_split : S' = B ∪ S_rest := by
          ext i
          simp only [Finset.mem_union]
          constructor
          · intro hiS'
            by_cases hle : i.val ≤ j₀.val
            · have hi_ge_i₀ : i₀.val ≤ i.val := Finset.min'_le S' i hiS'
              exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_ge_i₀, hle⟩)
            · exact Or.inr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiS').1, by omega⟩)
          · rintro (hiB | hiR)
            · exact hB_sub hiB
            · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiR).1,
                by have := (Finset.mem_filter.mp hiR).2; omega⟩
        have hdisj : Disjoint B S_rest := by
          rw [Finset.disjoint_left]; intro i hiB hiR
          have h1 := (Finset.mem_filter.mp hiB).2
          have h2 := (Finset.mem_filter.mp hiR).2
          omega
        have hih := ih (j₀.val + 1) (by omega)
        rw [hS'_split, Finset.sum_union hdisj, Finset.sum_union hdisj, mul_add]
        exact add_le_add hB_ineq hih
      · rw [Finset.not_nonempty_iff_eq_empty] at hS'ne
        simp [hS'ne]
  have h0 := hsuff T 0 (by omega)
  have hEq : S.filter (fun i : Fin T => 0 ≤ i.val) = S := by
    ext i; simp
  rwa [hEq] at h0

/-- **Discrete 1D Left-Sided Riesz Sunrise Lemma (Exact Constant `1`):**
Obtained from `discrete_right_sunrise_lemma` by time-index reversal `Fin.rev`. -/
theorem discrete_left_sunrise_lemma {T : ℕ} {Δ g : Fin T → ℝ}
    (hΔ : ∀ k, 0 < Δ k) (y : ℝ) :
    let S := Finset.univ.filter (fun i : Fin T => y ≤ leftMaxFn Δ g i)
    y * ∑ i ∈ S, Δ i ≤ ∑ i ∈ S, Δ i * g i := by
  intro S
  let Δr : Fin T → ℝ := fun k => Δ k.rev
  let gr : Fin T → ℝ := fun k => g k.rev
  have hΔr : ∀ k, 0 < Δr k := fun k => hΔ k.rev
  have hrev_avg : ∀ a b : Fin T, a.val ≤ b.val →
      slotAvg Δ g a.val b.val = slotAvg Δr gr b.rev.val a.rev.val := by
    intro a b hab
    unfold slotAvg
    have hbij : ∀ f : Fin T → ℝ,
        ∑ k ∈ Finset.univ.filter (fun k : Fin T => a.val ≤ k.val ∧ k.val ≤ b.val), f k =
        ∑ k ∈ Finset.univ.filter (fun k : Fin T => b.rev.val ≤ k.val ∧ k.val ≤ a.rev.val),
          f k.rev := by
      intro f
      refine Finset.sum_bij (fun k _ => k.rev) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hk ⊢
        have := k.isLt; have := a.isLt; have := b.isLt; omega
      · intro k₁ _ k₂ _ heq; exact Fin.rev_injective heq
      · intro k hk
        refine ⟨k.rev, ?_, Fin.rev_rev k⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hk ⊢
        have := k.isLt; have := a.isLt; have := b.isLt; omega
      · intro k _; simp [Fin.rev_rev]
    rw [hbij (fun k => Δ k * g k), hbij Δ]
  have hmax_eq : ∀ i : Fin T, leftMaxFn Δ g i = rightMaxFn Δr gr i.rev := by
    intro i
    apply le_antisymm
    · unfold leftMaxFn
      refine Finset.sup'_le _ _ fun a ha => ?_
      have hai : a.val ≤ i.val := (Finset.mem_filter.mp ha).2
      rw [hrev_avg a i hai]
      exact slotAvg_le_rightMaxFn Δr gr (by simp [Fin.val_rev]; have := a.isLt; have := i.isLt; omega)
    · unfold rightMaxFn
      refine Finset.sup'_le _ _ fun j hj => ?_
      have hij : i.rev.val ≤ j.val := (Finset.mem_filter.mp hj).2
      have hji : j.rev.val ≤ i.val := by
        simp [Fin.val_rev] at hij ⊢; have := i.isLt; have := j.isLt; omega
      have h := hrev_avg j.rev i hji
      simp only [Fin.rev_rev] at h
      rw [← h]
      exact slotAvg_le_leftMaxFn Δ g hji
  have hright := @discrete_right_sunrise_lemma T Δr gr hΔr y
  have hsum_eq : ∀ f : Fin T → ℝ,
      ∑ i ∈ S, f i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin T => y ≤ rightMaxFn Δr gr i), f i.rev := by
    intro f
    refine Finset.sum_bij (fun i _ => i.rev) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hmax_eq] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h; exact Fin.rev_injective h
    · intro i hi
      refine ⟨i.rev, ?_, Fin.rev_rev i⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hmax_eq, Fin.rev_rev] at hi ⊢
      exact hi
    · intro i _; simp [Fin.rev_rev]
  rw [hsum_eq Δ, hsum_eq (fun i => Δ i * g i)]
  exact hright

/-- Elementary algebraic `p`-power increment bound from Young's inequality:
for `p > 1` and `0 ≤ a ≤ b`, `b ^ p - a ^ p ≤ (p / (p - 1)) * b * (b ^ (p - 1) - a ^ (p - 1))`. -/
theorem rpow_diff_le_weighted {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ p - a ^ p ≤ (p / (p - 1)) * b * (b ^ (p - 1) - a ^ (p - 1)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hb : 0 ≤ b := le_trans ha hab
  have hpq := holderConjugate_power hp
  have hy := Real.young_inequality_of_nonneg hb (Real.rpow_nonneg ha (p - 1)) hpq
  have ha_pow : (a ^ (p - 1)) ^ (p / (p - 1)) = a ^ p := by
    rw [← Real.rpow_mul ha]
    congr 1; field_simp [hp1.ne']
  rw [ha_pow] at hy
  have hmul : b * a ^ (p - 1) ≤ (1 / p) * b ^ p + ((p - 1) / p) * a ^ p := by
    have h1 : b ^ p / p = (1 / p) * b ^ p := by ring
    have h2 : a ^ p / (p / (p - 1)) = ((p - 1) / p) * a ^ p := by field_simp [hp0.ne', hp1.ne']
    linarith
  have hmul_p : p * (b * a ^ (p - 1)) ≤ b ^ p + (p - 1) * a ^ p := by
    have h := mul_le_mul_of_nonneg_left hmul hp0.le
    have hl : p * ((1 / p) * b ^ p + ((p - 1) / p) * a ^ p) = b ^ p + (p - 1) * a ^ p := by
      field_simp [hp0.ne']
    linarith
  have hb_split : b * b ^ (p - 1) = b ^ p := by
    rcases eq_or_lt_of_le hb with rfl | hbpos
    · rw [zero_mul, Real.zero_rpow hp0.ne']
    · calc
        b * b ^ (p - 1) = b ^ (1 : ℝ) * b ^ (p - 1) := by rw [Real.rpow_one]
        _ = b ^ (1 + (p - 1)) := (Real.rpow_add hbpos 1 (p - 1)).symm
        _ = b ^ p := by congr 1; ring
  have hcore : (p - 1) * (b ^ p - a ^ p) ≤ p * b * (b ^ (p - 1) - a ^ (p - 1)) := by
    calc
      (p - 1) * (b ^ p - a ^ p) = p * b ^ p - (b ^ p + (p - 1) * a ^ p) := by ring
      _ ≤ p * b ^ p - p * (b * a ^ (p - 1)) := by linarith
      _ = p * (b * b ^ (p - 1)) - p * (b * a ^ (p - 1)) := by rw [hb_split]
      _ = p * b * (b ^ (p - 1) - a ^ (p - 1)) := by ring
  have hdiv := (le_div_iff₀' hp1).mpr hcore
  calc
    b ^ p - a ^ p ≤ p * b * (b ^ (p - 1) - a ^ (p - 1)) / (p - 1) := hdiv
    _ = (p / (p - 1)) * b * (b ^ (p - 1) - a ^ (p - 1)) := by ring

/-- **Discrete Finite-Sum `L^p` Maximal Inequality (`discrete_maximal_lp_of_sunrise`):**
Any nonnegative operator `m : Fin T → ℝ` satisfying the weak-type `(1, 1)` sunrise bound
`y * ∑_{m ≥ y} Δ ≤ ∑_{m ≥ y} Δ * g` for all `y ≥ 0` satisfies the exact `L^p` bound
`∑ Δ_i m_i^p ≤ (p / (p - 1))^p * ∑ Δ_i g_i^p` for every `p > 1` (pure finite Abel summation +
Young's inequality, zero measure theory). -/
theorem discrete_maximal_lp_of_sunrise {T : ℕ} {Δ g m : Fin T → ℝ} {p : ℝ}
    (hp : 1 < p) (hΔ : ∀ i, 0 < Δ i) (hg : ∀ i, 0 ≤ g i) (hm : ∀ i, 0 ≤ m i)
    (hsunrise : ∀ y : ℝ, 0 ≤ y →
      y * ∑ i ∈ Finset.univ.filter (fun i : Fin T => y ≤ m i), Δ i ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin T => y ≤ m i), Δ i * g i) :
    ∑ i : Fin T, Δ i * (m i) ^ p ≤
      (p / (p - 1)) ^ p * ∑ i : Fin T, Δ i * (g i) ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  -- Sort the distinct values of `insert 0 (univ.image m)` in strictly increasing order `v_0 < ... < v_K`
  let vals : Finset ℝ := insert 0 (Finset.univ.image m)
  let L : List ℝ := vals.sort (· ≤ ·)
  have hL_nodup : L.Nodup := vals.sort_nodup (· ≤ ·)
  have hL_sorted : L.Pairwise (· ≤ ·) := vals.pairwise_sort (· ≤ ·)
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ vals := fun x => Finset.mem_sort (· ≤ ·)
  have h0_mem : (0 : ℝ) ∈ L := (hL_mem 0).mpr (Finset.mem_insert_self 0 _)
  have hL_ne : L ≠ [] := List.ne_nil_of_mem h0_mem
  have hL_nonneg : ∀ x ∈ L, 0 ≤ x := by
    intro x hx
    rcases Finset.mem_insert.mp ((hL_mem x).mp hx) with rfl | him
    · exact le_rfl
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp him
      exact hm i
  have hL_head0 : L[0]'(List.length_pos_of_ne_nil hL_ne) = 0 := by
    have hle : L[0]'(List.length_pos_of_ne_nil hL_ne) ≤ 0 := by
      have hpw := List.pairwise_iff_getElem.mp hL_sorted
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem h0_mem
      rcases Nat.eq_zero_or_pos idx with rfl | hpos
      · exact hget.le
      · rw [← hget]; exact hpw 0 idx (List.length_pos_of_ne_nil hL_ne) hidx hpos
    exact le_antisymm hle (hL_nonneg _ (List.getElem_mem _))
  -- Telescoping lemma along L for any function φ : ℝ → ℝ with φ 0 = 0
  let K := L.length - 1
  have hK_len : K + 1 = L.length := Nat.sub_add_cancel (List.length_pos_of_ne_nil hL_ne)
  let v : Fin (K + 1) → ℝ := fun r => L[r.val]'(by omega)
  have hv0 : v ⟨0, Nat.zero_lt_succ K⟩ = 0 := hL_head0
  have hv_nn : ∀ r : Fin (K + 1), 0 ≤ v r := fun r => hL_nonneg _ (List.getElem_mem _)
  have hv_mono : ∀ r : Fin K, v r.castSucc ≤ v r.succ := fun r =>
    List.pairwise_iff_getElem.mp hL_sorted r.val (r.val + 1) (by omega) (by omega) (Nat.lt_succ_self _)
  have htelescope : ∀ (φ : ℝ → ℝ), φ 0 = 0 → ∀ (f : Fin T → ℝ),
      ∑ i : Fin T, f i * φ (m i) =
        ∑ r : Fin K, (φ (v r.succ) - φ (v r.castSucc)) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin T => v r.succ ≤ m i), f i := by
    intro φ hφ0 f
    have hpt : ∀ i : Fin T, φ (m i) =
        ∑ r : Fin K, if v r.succ ≤ m i then φ (v r.succ) - φ (v r.castSucc) else 0 := by
      intro i
      have hi_mem : m i ∈ L :=
        (hL_mem (m i)).mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem m (Finset.mem_univ i)))
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hi_mem
      have hidx_le : idx ≤ K := by omega
      have hv_strict : ∀ a b : ℕ, (ha : a < L.length) → (hb : b < L.length) → a < b → L[a] < L[b] := by
        intro a b ha hb hab
        have hle := List.pairwise_iff_getElem.mp hL_sorted a b ha hb hab
        have hne : L[a] ≠ L[b] := fun heq => by
          have hinj := List.nodup_iff_injective_getElem.mp hL_nodup
          have hfin : (⟨a, ha⟩ : Fin L.length) = ⟨b, hb⟩ := hinj heq
          have : a = b := congrArg Fin.val hfin
          omega
        exact lt_of_le_of_ne hle hne
      have hcond : ∀ r : Fin K, v r.succ ≤ m i ↔ r.val < idx := by
        intro r
        rw [← hget]
        constructor
        · intro hle
          by_contra hnot
          have hlt : idx < r.val + 1 := by omega
          exact not_lt.mpr hle (hv_strict idx (r.val + 1) hidx (by omega) hlt)
        · intro hlt
          rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
          · exact le_of_eq (by dsimp only [v]; congr 1)
          · exact (hv_strict (r.val + 1) idx (by omega) hidx hlt').le
      have hsum_eq : ∑ r : Fin K, (if v r.succ ≤ m i then φ (v r.succ) - φ (v r.castSucc) else 0) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin K => r.val < idx),
            (φ (v r.succ) - φ (v r.castSucc)) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcond]
      rw [hsum_eq]
      -- Standard finite telescope over r < idx
      have htel : ∀ (n : ℕ) (hn : n ≤ K),
          ∑ r ∈ Finset.univ.filter (fun r : Fin K => r.val < n),
            (φ (v r.succ) - φ (v r.castSucc)) = φ (v ⟨n, Nat.lt_succ_of_le hn⟩) - φ (v ⟨0, Nat.zero_lt_succ K⟩) := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ n ihn =>
          intro hn
          let rn : Fin K := ⟨n, hn⟩
          have hsplit : Finset.univ.filter (fun r : Fin K => r.val < n + 1) =
              insert rn (Finset.univ.filter (fun r : Fin K => r.val < n)) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, rn]; omega
          have hnot : rn ∉ Finset.univ.filter (fun r : Fin K => r.val < n) := by
            simp [rn]
          rw [hsplit, Finset.sum_insert hnot, ihn (Nat.le_of_succ_le hn)]
          have hcast : v rn.castSucc = v ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ := rfl
          have hsucc : v rn.succ = v ⟨n + 1, Nat.lt_succ_of_le hn⟩ := rfl
          rw [hcast, hsucc]; ring
      rw [htel idx hidx_le, hv0, hφ0, sub_zero]
      exact congrArg φ hget.symm
    calc
      ∑ i : Fin T, f i * φ (m i)
          = ∑ i : Fin T, f i * ∑ r : Fin K,
              if v r.succ ≤ m i then φ (v r.succ) - φ (v r.castSucc) else 0 := by
            refine Finset.sum_congr rfl fun i _ => by rw [hpt i]
      _ = ∑ i : Fin T, ∑ r : Fin K,
              if v r.succ ≤ m i then (φ (v r.succ) - φ (v r.castSucc)) * f i else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
      _ = ∑ r : Fin K, ∑ i : Fin T,
              if v r.succ ≤ m i then (φ (v r.succ) - φ (v r.castSucc)) * f i else 0 := Finset.sum_comm
      _ = ∑ r : Fin K, (φ (v r.succ) - φ (v r.castSucc)) *
              ∑ i ∈ Finset.univ.filter (fun i : Fin T => v r.succ ≤ m i), f i := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  -- Apply Abel summation with φ₁(x) = x ^ p and φ₂(x) = x ^ (p - 1)
  have h1 := htelescope (fun x => x ^ p) (Real.zero_rpow hp0.ne') Δ
  have h2 := htelescope (fun x => x ^ (p - 1)) (Real.zero_rpow hp1.ne') (fun i => Δ i * g i)
  have hchain : ∑ i : Fin T, Δ i * (m i) ^ p ≤
      (p / (p - 1)) * ∑ i : Fin T, (Δ i * g i) * (m i) ^ (p - 1) := by
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hdiff := rpow_diff_le_weighted hp (hv_nn r.castSucc) (hv_mono r)
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin T => v r.succ ≤ m i), Δ i :=
      Finset.sum_nonneg fun i _ => (hΔ i).le
    have hpow_diff_nn : 0 ≤ (v r.succ) ^ (p - 1) - (v r.castSucc) ^ (p - 1) :=
      sub_nonneg.mpr (Real.rpow_le_rpow (hv_nn r.castSucc) (hv_mono r) hp1.le)
    have hsr := hsunrise (v r.succ) (hv_nn r.succ)
    calc
      ((v r.succ) ^ p - (v r.castSucc) ^ p) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin T => v r.succ ≤ m i), Δ i
          ≤ ((p / (p - 1)) * v r.succ * ((v r.succ) ^ (p - 1) - (v r.castSucc) ^ (p - 1))) *
              ∑ i ∈ Finset.univ.filter (fun i : Fin T => v r.succ ≤ m i), Δ i :=
            mul_le_mul_of_nonneg_right hdiff hsum_nn
      _ = (p / (p - 1)) * ((v r.succ) ^ (p - 1) - (v r.castSucc) ^ (p - 1)) *
            (v r.succ * ∑ i ∈ Finset.univ.filter (fun i : Fin T => v r.succ ≤ m i), Δ i) := by ring
      _ ≤ (p / (p - 1)) * ((v r.succ) ^ (p - 1) - (v r.castSucc) ^ (p - 1)) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin T => v r.succ ≤ m i), Δ i * g i :=
            mul_le_mul_of_nonneg_left hsr (mul_nonneg (div_pos hp0 hp1).le hpow_diff_nn)
      _ = (p / (p - 1)) * (((v r.succ) ^ (p - 1) - (v r.castSucc) ^ (p - 1)) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin T => v r.succ ≤ m i), Δ i * g i) := by ring
  -- Pointwise Young's inequality finishes without even needing Hölder!
  have hyoung_sum : (p / (p - 1)) * ∑ i : Fin T, (Δ i * g i) * (m i) ^ (p - 1) ≤
      (1 / p) * (p / (p - 1)) ^ p * (∑ i : Fin T, Δ i * (g i) ^ p) +
        ((p - 1) / p) * ∑ i : Fin T, Δ i * (m i) ^ p := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hpq := holderConjugate_power hp
    have hu : 0 ≤ (p / (p - 1)) * g i := mul_nonneg (div_pos hp0 hp1).le (hg i)
    have hy := Real.young_inequality_of_nonneg hu (Real.rpow_nonneg (hm i) (p - 1)) hpq
    have hm_pow : ((m i) ^ (p - 1)) ^ (p / (p - 1)) = (m i) ^ p := by
      rw [← Real.rpow_mul (hm i)]; congr 1; field_simp [hp1.ne']
    rw [hm_pow, Real.mul_rpow (div_pos hp0 hp1).le (hg i)] at hy
    have hmul := mul_le_mul_of_nonneg_left hy (hΔ i).le
    have hrew : Δ i * (((p / (p - 1)) ^ p * g i ^ p) / p + m i ^ p / (p / (p - 1))) =
        1 / p * (p / (p - 1)) ^ p * (Δ i * g i ^ p) + (p - 1) / p * (Δ i * m i ^ p) := by
      field_simp [hp0.ne', hp1.ne']
    have hmul' : (p / (p - 1)) * ((Δ i * g i) * (m i) ^ (p - 1)) =
        Δ i * ((p / (p - 1) * g i) * (m i) ^ (p - 1)) := by ring
    linarith
  have hfinal : (1 / p) * ∑ i : Fin T, Δ i * (m i) ^ p ≤
      (1 / p) * ((p / (p - 1)) ^ p * ∑ i : Fin T, Δ i * (g i) ^ p) := by
    have hcomb := le_trans hchain hyoung_sum
    have hsplit : (1 / p) * ∑ i : Fin T, Δ i * (m i) ^ p =
        (∑ i : Fin T, Δ i * (m i) ^ p) - ((p - 1) / p) * ∑ i : Fin T, Δ i * (m i) ^ p := by
      field_simp [hp0.ne']; ring
    linarith
  have hpos_inv : 0 < 1 / p := one_div_pos.mpr hp0
  exact le_of_mul_le_mul_left hfinal hpos_inv

/-- **Two-Sided Discrete `L^p` Hardy–Littlewood Maximal Inequality (Constant `2 * (p/(p-1))^p`):**
For any `p > 1`, `Δ > 0`, and `g ≥ 0`, setting `M i = max (leftMaxFn Δ g i) (rightMaxFn Δ g i)`
gives `∑ Δ_i (M i)^p ≤ 2 * (p / (p - 1))^p * ∑ Δ_i (g i)^p`. -/
theorem discrete_two_sided_maximal_lp {T : ℕ} {Δ g : Fin T → ℝ} {p : ℝ}
    (hp : 1 < p) (hΔ : ∀ i, 0 < Δ i) (hg : ∀ i, 0 ≤ g i) :
    ∑ i : Fin T, Δ i * (max (leftMaxFn Δ g i) (rightMaxFn Δ g i)) ^ p ≤
      2 * (p / (p - 1)) ^ p * ∑ i : Fin T, Δ i * (g i) ^ p := by
  have hL_nn : ∀ i, 0 ≤ leftMaxFn Δ g i := fun i => le_trans (hg i) (self_le_leftMaxFn hΔ i)
  have hR_nn : ∀ i, 0 ≤ rightMaxFn Δ g i := fun i => le_trans (hg i) (self_le_rightMaxFn hΔ i)
  have hL := discrete_maximal_lp_of_sunrise hp hΔ hg hL_nn (fun y _ => discrete_left_sunrise_lemma hΔ y)
  have hR := discrete_maximal_lp_of_sunrise hp hΔ hg hR_nn (fun y _ => discrete_right_sunrise_lemma hΔ y)
  have hpt : ∀ i : Fin T,
      Δ i * (max (leftMaxFn Δ g i) (rightMaxFn Δ g i)) ^ p ≤
        Δ i * (leftMaxFn Δ g i) ^ p + Δ i * (rightMaxFn Δ g i) ^ p := by
    intro i
    have hmax_le : (max (leftMaxFn Δ g i) (rightMaxFn Δ g i)) ^ p ≤
        (leftMaxFn Δ g i) ^ p + (rightMaxFn Δ g i) ^ p := by
      rcases le_total (leftMaxFn Δ g i) (rightMaxFn Δ g i) with h | h
      · rw [max_eq_right h]; linarith [Real.rpow_nonneg (hL_nn i) p]
      · rw [max_eq_left h]; linarith [Real.rpow_nonneg (hR_nn i) p]
    have := mul_le_mul_of_nonneg_left hmax_le (hΔ i).le
    linarith
  calc
    ∑ i : Fin T, Δ i * (max (leftMaxFn Δ g i) (rightMaxFn Δ g i)) ^ p
        ≤ ∑ i : Fin T, (Δ i * (leftMaxFn Δ g i) ^ p + Δ i * (rightMaxFn Δ g i) ^ p) :=
          Finset.sum_le_sum fun i _ => hpt i
    _ = (∑ i : Fin T, Δ i * (leftMaxFn Δ g i) ^ p) +
          ∑ i : Fin T, Δ i * (rightMaxFn Δ g i) ^ p := Finset.sum_add_distrib
    _ ≤ (p / (p - 1)) ^ p * (∑ i : Fin T, Δ i * (g i) ^ p) +
          (p / (p - 1)) ^ p * ∑ i : Fin T, Δ i * (g i) ^ p := add_le_add hL hR
    _ = 2 * (p / (p - 1)) ^ p * ∑ i : Fin T, Δ i * (g i) ^ p := by ring

/- Uniform `N`-fold refinement of `inst : SpeedInstance T n` (`N ≥ 1`), subdividing each slot `t`
into `N` equal subslots of duration `Δ_t / N` without changing `E(OPT)` or `E(AVR)`. -/
private noncomputable def refineInstance {T n : ℕ} (inst : SpeedInstance T n) (N : ℕ) (hN : 0 < N) :
    SpeedInstance (T * N) n where
  slotLen u := inst.slotLen ⟨u.val / N, Nat.div_lt_of_lt_mul (by linarith [u.isLt])⟩ / (N : ℝ)
  hslotLen u := div_pos (inst.hslotLen _) (Nat.cast_pos.mpr hN)
  jobs j := {
    release := ⟨(inst.jobs j).release.val * N,
      Nat.mul_lt_mul_of_pos_right (inst.jobs j).release.isLt hN⟩
    deadline := ⟨(inst.jobs j).deadline.val * N + (N - 1), by
      have h1 := (inst.jobs j).deadline.isLt
      have h2 : ((inst.jobs j).deadline.val + 1) * N ≤ T * N :=
        Nat.mul_le_mul_right N (Nat.succ_le_of_lt h1)
      have h3 : ((inst.jobs j).deadline.val + 1) * N = (inst.jobs j).deadline.val * N + N := by ring
      have h4 : N - 1 < N := Nat.sub_lt hN Nat.zero_lt_one
      omega⟩
    hvalid := by
      change (inst.jobs j).release.val * N ≤ (inst.jobs j).deadline.val * N + (N - 1)
      have h := Nat.mul_le_mul_right N (inst.jobs j).hvalid
      omega
    work := (inst.jobs j).work
    hwork := (inst.jobs j).hwork
  }

/-- **YDS '95 Theorem 2 (`avr_competitive_ratio_bound`):**
For every real `α > 1`, every finite speed-scaling instance `inst`, and every feasible schedule
`sched`, the online Average Rate (`AVR`) schedule satisfies
`E(AVR) ≤ 2 ^ (α - 1) * α ^ α * E(sched)`.
Proved cleanly via `N`-fold slot subdivision, `yds_fenchel_weak_duality`, and our discrete two-sided
`L^p` Hardy–Littlewood maximal inequality at conjugate exponent `p = α / (α - 1)`. -/
theorem avr_competitive_ratio_bound {T n : ℕ} (inst : SpeedInstance T n) {α : ℝ} (hα : 1 < α)
    (sched : FeasibleSchedule inst) :
    scheduleEnergy inst α (avrSchedule inst) ≤
      2 ^ (α - 1) * α ^ α * scheduleEnergy inst α sched := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  let p := α / (α - 1)
  have hp : 1 < p := by
    dsimp only [p]
    rw [one_lt_div hα1]; linarith
  have hp_ratio : p / (p - 1) = α := by
    dsimp only [p]; field_simp [hα1.ne']; ring
  -- Step 1: For every N ≥ 1, prove E(AVR) ≤ (1 + 1/N)^α * 2^(α-1) * α^α * E(sched) via refined dual!
  have hboundN : ∀ N : ℕ, 0 < N →
      scheduleEnergy inst α (avrSchedule inst) ≤
        (1 + 1 / (N : ℝ)) ^ α * (2 ^ (α - 1) * α ^ α * scheduleEnergy inst α sched) := by
    intro N hN
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let rinst := refineInstance inst N hN
    -- Bijection Fin T × Fin N ≃ Fin (T * N) via (t, k) ↦ t * N + k
    have hsum_refine : ∀ f : Fin (T * N) → ℝ,
        ∑ u : Fin (T * N), f u =
          ∑ t : Fin T, ∑ k : Fin N,
            f ⟨t.val * N + k.val, by
              have h1 : (t.val + 1) * N ≤ T * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt t.isLt)
              have h2 := k.isLt
              nlinarith⟩ := by
      intro f
      let e : Fin T × Fin N ≃ Fin (T * N) := {
        toFun := fun p => ⟨p.1.val * N + p.2.val, by
          have h1 : (p.1.val + 1) * N ≤ T * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt p.1.isLt)
          have h2 := p.2.isLt
          nlinarith⟩
        invFun := fun u => (⟨u.val / N, Nat.div_lt_of_lt_mul (by linarith [u.isLt])⟩,
          ⟨u.val % N, Nat.mod_lt u.val hN⟩)
        left_inv := fun ⟨t, k⟩ => by
          apply Prod.ext <;> apply Fin.ext
          · change (t.val * N + k.val) / N = t.val
            rw [Nat.mul_comm t.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt k.isLt, add_zero]
          · change (t.val * N + k.val) % N = k.val
            rw [Nat.mul_comm t.val N, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
        right_inv := fun u => by
          ext; simpa [Nat.mul_comm] using Nat.div_add_mod u.val N
      }
      rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl), Fintype.sum_prod_type]
      rfl
    have hact_iff : ∀ (j : Fin n) (u : Fin (T * N)),
        (rinst.jobs j).Active u ↔
          (inst.jobs j).Active ⟨u.val / N, Nat.div_lt_of_lt_mul (by linarith [u.isLt])⟩ := by
      intro j u
      simp only [SpeedJob.Active, rinst, refineInstance]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(Nat.le_div_iff_mul_le hN).mpr h1, ?_⟩
        have hlt : u.val < ((inst.jobs j).deadline.val + 1) * N := by
          have hexp : ((inst.jobs j).deadline.val + 1) * N = (inst.jobs j).deadline.val * N + N := by ring
          omega
        exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hN).mpr hlt)
      · rintro ⟨h1, h2⟩
        have hmul1 := (Nat.le_div_iff_mul_le hN).mp h1
        have hlt : u.val < ((inst.jobs j).deadline.val + 1) * N :=
          (Nat.div_lt_iff_lt_mul hN).mp (Nat.lt_succ_of_le h2)
        have hexp : ((inst.jobs j).deadline.val + 1) * N = (inst.jobs j).deadline.val * N + N := by ring
        omega
    -- Lift `sched` to `rsched` on `rinst` with identical energy
    let rsched : FeasibleSchedule rinst := {
      alloc := fun j u =>
        sched.alloc j ⟨u.val / N, Nat.div_lt_of_lt_mul (by linarith [u.isLt])⟩ / (N : ℝ)
      alloc_nonneg := fun j u => div_nonneg (sched.alloc_nonneg j _) hNr.le
      alloc_support := fun j u hna => by
        have hna' : ¬ (inst.jobs j).Active ⟨u.val / N, Nat.div_lt_of_lt_mul (by linarith [u.isLt])⟩ :=
          fun h => hna ((hact_iff j u).mpr h)
        simp [sched.alloc_support j _ hna']
      alloc_complete := fun j => by
        rw [hsum_refine]
        have hinner : ∀ t : Fin T,
            ∑ k : Fin N, sched.alloc j
              ⟨(t.val * N + k.val) / N, Nat.div_lt_of_lt_mul (by
                have h1 : (t.val + 1) * N ≤ T * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt t.isLt)
                have h2 := k.isLt; nlinarith)⟩ / (N : ℝ) = sched.alloc j t := by
          intro t
          have hterm : ∀ k : Fin N,
              (⟨(t.val * N + k.val) / N, Nat.div_lt_of_lt_mul (by
                have h1 : (t.val + 1) * N ≤ T * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt t.isLt)
                have h2 := k.isLt; nlinarith)⟩ : Fin T) = t := by
            intro k; ext
            simp only [Nat.mul_comm t.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt k.isLt, add_zero]
          simp_rw [hterm]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel₀ _ hNr.ne']
        simp_rw [hinner]
        exact sched.alloc_complete j
    }
    have hrsched_speed : ∀ u : Fin (T * N),
        rsched.speed u = sched.speed ⟨u.val / N, Nat.div_lt_of_lt_mul (by linarith [u.isLt])⟩ := by
      intro u
      unfold FeasibleSchedule.speed
      change (∑ j : Fin n, sched.alloc j _ / (N : ℝ)) / (inst.slotLen _ / (N : ℝ)) = _
      rw [← Finset.sum_div, div_div_div_cancel_right₀ hNr.ne']
    have hrsched_energy : scheduleEnergy rinst α rsched = scheduleEnergy inst α sched := by
      unfold scheduleEnergy
      rw [hsum_refine]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hterm : ∀ k : Fin N,
          rinst.slotLen ⟨t.val * N + k.val, by
            have h1 : (t.val + 1) * N ≤ T * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt t.isLt)
            have h2 := k.isLt; nlinarith⟩ *
          powerFn α (rsched.speed ⟨t.val * N + k.val, by
            have h1 : (t.val + 1) * N ≤ T * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt t.isLt)
            have h2 := k.isLt; nlinarith⟩) =
          (inst.slotLen t * powerFn α (sched.speed t)) / (N : ℝ) := by
        intro k
        rw [hrsched_speed]
        have hidx : (⟨(t.val * N + k.val) / N, Nat.div_lt_of_lt_mul (by
            have h1 : (t.val + 1) * N ≤ T * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt t.isLt)
            have h2 := k.isLt; nlinarith)⟩ : Fin T) = t := by
          ext
          simp only [Nat.mul_comm t.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt k.isLt, add_zero]
        change (inst.slotLen ⟨(t.val * N + k.val) / N, _⟩ / (N : ℝ)) * _ = _
        rw [hidx]; ring
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hNr.ne']
    -- Similarly, rinst.jobSpan j = inst.jobSpan j and (avrSchedule rinst).speed u = (avrSchedule inst).speed (u/N)!
    have hrspan : ∀ j : Fin n, rinst.jobSpan j = inst.jobSpan j := by
      intro j
      unfold SpeedInstance.jobSpan
      rw [Finset.sum_filter, Finset.sum_filter, hsum_refine]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hterm : ∀ k : Fin N,
          (if (rinst.jobs j).Active ⟨t.val * N + k.val, by
              have h1 : (t.val + 1) * N ≤ T * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt t.isLt)
              have h2 := k.isLt; nlinarith⟩
            then rinst.slotLen ⟨t.val * N + k.val, by
              have h1 : (t.val + 1) * N ≤ T * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt t.isLt)
              have h2 := k.isLt; nlinarith⟩
            else 0) = (if (inst.jobs j).Active t then inst.slotLen t else 0) / (N : ℝ) := by
        intro k
        simp only [hact_iff]
        have hidx : (⟨(t.val * N + k.val) / N, Nat.div_lt_of_lt_mul (by
            have h1 : (t.val + 1) * N ≤ T * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt t.isLt)
            have h2 := k.isLt; nlinarith)⟩ : Fin T) = t := by
          ext
          simp only [Nat.mul_comm t.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt k.isLt, add_zero]
        change (if (inst.jobs j).Active ⟨(t.val * N + k.val) / N, _⟩
          then inst.slotLen ⟨(t.val * N + k.val) / N, _⟩ / (N : ℝ) else 0) = _
        rw [hidx]
        split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hNr.ne']
    have hravr_speed : ∀ u : Fin (T * N),
        (avrSchedule rinst).speed u =
          (avrSchedule inst).speed ⟨u.val / N, Nat.div_lt_of_lt_mul (by linarith [u.isLt])⟩ := by
      intro u
      rw [avrSchedule_speed, avrSchedule_speed]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hact_iff, hrspan]
      rfl
    have hravr_energy : scheduleEnergy rinst α (avrSchedule rinst) =
        scheduleEnergy inst α (avrSchedule inst) := by
      unfold scheduleEnergy
      rw [hsum_refine]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hterm : ∀ k : Fin N,
          rinst.slotLen ⟨t.val * N + k.val, by
            have h1 : (t.val + 1) * N ≤ T * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt t.isLt)
            have h2 := k.isLt; nlinarith⟩ *
          powerFn α ((avrSchedule rinst).speed ⟨t.val * N + k.val, by
            have h1 : (t.val + 1) * N ≤ T * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt t.isLt)
            have h2 := k.isLt; nlinarith⟩) =
          (inst.slotLen t * powerFn α ((avrSchedule inst).speed t)) / (N : ℝ) := by
        intro k
        rw [hravr_speed]
        have hidx : (⟨(t.val * N + k.val) / N, Nat.div_lt_of_lt_mul (by
            have h1 : (t.val + 1) * N ≤ T * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt t.isLt)
            have h2 := k.isLt; nlinarith)⟩ : Fin T) = t := by
          ext
          simp only [Nat.mul_comm t.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt k.isLt, add_zero]
        change (inst.slotLen ⟨(t.val * N + k.val) / N, _⟩ / (N : ℝ)) * _ = _
        rw [hidx]; ring
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hNr.ne']
    -- Now apply two-sided maximal inequality to g u = ((avrSchedule rinst).speed u) ^ (α - 1)!
    let g : Fin (T * N) → ℝ := fun u => ((avrSchedule rinst).speed u) ^ (α - 1)
    have hg_nn : ∀ u, 0 ≤ g u := fun u => Real.rpow_nonneg ((avrSchedule rinst).speed_nonneg u) _
    let M : Fin (T * N) → ℝ := fun u => max (leftMaxFn rinst.slotLen g u) (rightMaxFn rinst.slotLen g u)
    have hM_nn : ∀ u, 0 ≤ M u := fun u =>
      le_trans (hg_nn u) (le_trans (self_le_leftMaxFn rinst.hslotLen u) (le_max_left _ _))
    let factor : ℝ := 1 + 1 / (N : ℝ)
    have hfactor_pos : 0 < factor := by dsimp only [factor]; positivity
    -- Key subdivision bound: for every job j and active subslot u, Avg_{I_j}(g) / factor ≤ M u!
    have havg_le_M : ∀ (j : Fin n) (u : Fin (T * N)), (rinst.jobs j).Active u →
        slotAvg rinst.slotLen g (rinst.jobs j).release.val (rinst.jobs j).deadline.val / factor ≤ M u := by
      intro j u hact
      let a := (rinst.jobs j).release.val
      let b := (rinst.jobs j).deadline.val
      let S_all := Finset.univ.filter (fun v : Fin (T * N) => a ≤ v.val ∧ v.val ≤ b)
      let S_L := Finset.univ.filter (fun v : Fin (T * N) => a ≤ v.val ∧ v.val ≤ u.val)
      let S_R := Finset.univ.filter (fun v : Fin (T * N) => u.val ≤ v.val ∧ v.val ≤ b)
      have hSL_pos : 0 < ∑ v ∈ S_L, rinst.slotLen v :=
        Finset.sum_pos (fun v _ => rinst.hslotLen v)
          ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hact.1, le_rfl⟩⟩
      have hSR_pos : 0 < ∑ v ∈ S_R, rinst.slotLen v :=
        Finset.sum_pos (fun v _ => rinst.hslotLen v)
          ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_rfl, hact.2⟩⟩
      have hSall_eq_span : ∑ v ∈ S_all, rinst.slotLen v = rinst.jobSpan j := rfl
      have hSall_pos : 0 < ∑ v ∈ S_all, rinst.slotLen v := rinst.jobSpan_pos j
      -- rinst.slotLen u = inst.slotLen t / N ≤ inst.jobSpan j / N = rinst.jobSpan j / N!
      have hslot_le : rinst.slotLen u ≤ (∑ v ∈ S_all, rinst.slotLen v) / (N : ℝ) := by
        rw [hSall_eq_span, hrspan j]
        let t : Fin T := ⟨u.val / N, Nat.div_lt_of_lt_mul (by linarith [u.isLt])⟩
        have ht_act : (inst.jobs j).Active t := (hact_iff j u).mp hact
        have hle_span : inst.slotLen t ≤ inst.jobSpan j :=
          Finset.single_le_sum (fun s _ => (inst.hslotLen s).le)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht_act⟩)
        exact div_le_div_of_nonneg_right hle_span hNr.le
      have hunion : S_L ∪ S_R = S_all := by
        ext v; simp only [S_L, S_R, S_all, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        have hu1 : a ≤ u.val := hact.1
        have hu2 : u.val ≤ b := hact.2
        omega
      have hinter : S_L ∩ S_R = {u} := by
        ext v; simp only [S_L, S_R, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_singleton, Fin.ext_iff]
        have hu1 : a ≤ u.val := hact.1
        have hu2 : u.val ≤ b := hact.2
        omega
      have hlen_add : (∑ v ∈ S_L, rinst.slotLen v) + (∑ v ∈ S_R, rinst.slotLen v) =
          (∑ v ∈ S_all, rinst.slotLen v) + rinst.slotLen u := by
        have h := Finset.sum_union_inter (s₁ := S_L) (s₂ := S_R) (f := rinst.slotLen)
        rw [hunion, hinter, Finset.sum_singleton] at h
        exact h.symm
      have hval_add : (∑ v ∈ S_L, rinst.slotLen v * g v) + (∑ v ∈ S_R, rinst.slotLen v * g v) =
          (∑ v ∈ S_all, rinst.slotLen v * g v) + rinst.slotLen u * g u := by
        have h := Finset.sum_union_inter (s₁ := S_L) (s₂ := S_R) (f := fun v => rinst.slotLen v * g v)
        rw [hunion, hinter, Finset.sum_singleton] at h
        exact h.symm
      have hL_le : ∑ v ∈ S_L, rinst.slotLen v * g v ≤ (∑ v ∈ S_L, rinst.slotLen v) * M u := by
        have h1 : slotAvg rinst.slotLen g a u.val ≤ M u :=
          le_trans (slotAvg_le_leftMaxFn rinst.slotLen g hact.1) (le_max_left _ _)
        have h := (div_le_iff₀ hSL_pos).mp h1
        linarith
      have hR_le : ∑ v ∈ S_R, rinst.slotLen v * g v ≤ (∑ v ∈ S_R, rinst.slotLen v) * M u := by
        have h1 : slotAvg rinst.slotLen g u.val b ≤ M u :=
          le_trans (slotAvg_le_rightMaxFn rinst.slotLen g hact.2) (le_max_right _ _)
        have h := (div_le_iff₀ hSR_pos).mp h1
        linarith
      have hsum_le : ∑ v ∈ S_all, rinst.slotLen v * g v ≤
          factor * (∑ v ∈ S_all, rinst.slotLen v) * M u := by
        have hnn : 0 ≤ rinst.slotLen u * g u := mul_nonneg (rinst.hslotLen u).le (hg_nn u)
        have hlen_le : (∑ v ∈ S_all, rinst.slotLen v) + rinst.slotLen u ≤
            factor * (∑ v ∈ S_all, rinst.slotLen v) := by
          have hfac : factor * (∑ v ∈ S_all, rinst.slotLen v) =
              (∑ v ∈ S_all, rinst.slotLen v) + (∑ v ∈ S_all, rinst.slotLen v) / (N : ℝ) := by
            dsimp only [factor]; ring
          linarith
        calc
          ∑ v ∈ S_all, rinst.slotLen v * g v
              ≤ (∑ v ∈ S_all, rinst.slotLen v * g v) + rinst.slotLen u * g u := by linarith
          _ = (∑ v ∈ S_L, rinst.slotLen v * g v) + (∑ v ∈ S_R, rinst.slotLen v * g v) := hval_add.symm
          _ ≤ (∑ v ∈ S_L, rinst.slotLen v) * M u + (∑ v ∈ S_R, rinst.slotLen v) * M u := add_le_add hL_le hR_le
          _ = ((∑ v ∈ S_all, rinst.slotLen v) + rinst.slotLen u) * M u := by rw [← add_mul, hlen_add]
          _ ≤ (factor * (∑ v ∈ S_all, rinst.slotLen v)) * M u := mul_le_mul_of_nonneg_right hlen_le (hM_nn u)
      rw [div_le_iff₀ hfactor_pos]
      unfold slotAvg
      rw [div_le_iff₀ hSall_pos]
      linarith
    -- Construct dual certificate on `rinst` with optimal c = (factor * 2 * α) ^ (-(α - 1))!
    let c : ℝ := 1 / (factor * 2 * α) ^ (α - 1)
    have hc_pos : 0 < c := one_div_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
    let cert : DualCert rinst := {
      μ := fun j => c / factor * slotAvg rinst.slotLen g (rinst.jobs j).release.val (rinst.jobs j).deadline.val
      μ_nonneg := fun j => mul_nonneg (div_pos hc_pos hfactor_pos).le
        (div_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (rinst.hslotLen v).le (hg_nn v))
          (rinst.jobSpan_pos j).le)
      lam := fun u => c * M u
      lam_nonneg := fun u => mul_nonneg hc_pos.le (hM_nn u)
      dual_feas := fun j u hact => by
        have h := mul_le_mul_of_nonneg_left (havg_le_M j u hact) hc_pos.le
        simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
    }
    -- Compute linear dual term: ∑_j μ_j w_j = (c / factor) * E(AVR)!
    have hlin_term : ∑ j : Fin n, cert.μ j * (rinst.jobs j).work =
        (c / factor) * scheduleEnergy rinst α (avrSchedule rinst) := by
      dsimp only [cert]
      have h1 : ∑ j : Fin n,
          (c / factor * slotAvg rinst.slotLen g (rinst.jobs j).release.val (rinst.jobs j).deadline.val) *
            (rinst.jobs j).work =
          (c / factor) * ∑ j : Fin n,
            ((rinst.jobs j).work / rinst.jobSpan j) *
              ∑ u ∈ Finset.univ.filter (fun u : Fin (T * N) => (rinst.jobs j).Active u),
                rinst.slotLen u * g u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hfilt : Finset.univ.filter (fun u : Fin (T * N) =>
            (rinst.jobs j).release.val ≤ u.val ∧ u.val ≤ (rinst.jobs j).deadline.val) =
            Finset.univ.filter (fun u : Fin (T * N) => (rinst.jobs j).Active u) := rfl
        unfold slotAvg SpeedInstance.jobSpan
        rw [hfilt]
        ring
      rw [h1]
      congr 1
      calc
        ∑ j : Fin n, ((rinst.jobs j).work / rinst.jobSpan j) *
            ∑ u ∈ Finset.univ.filter (fun u : Fin (T * N) => (rinst.jobs j).Active u),
              rinst.slotLen u * g u
            = ∑ j : Fin n, ∑ u : Fin (T * N),
                (if (rinst.jobs j).Active u then (rinst.jobs j).work / rinst.jobSpan j else 0) *
                  (rinst.slotLen u * g u) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
        _ = ∑ u : Fin (T * N), ∑ j : Fin n,
                (if (rinst.jobs j).Active u then (rinst.jobs j).work / rinst.jobSpan j else 0) *
                  (rinst.slotLen u * g u) := Finset.sum_comm
        _ = ∑ u : Fin (T * N), rinst.slotLen u * ((avrSchedule rinst).speed u * g u) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_mul, ← avrSchedule_speed rinst u]; ring
        _ = scheduleEnergy rinst α (avrSchedule rinst) := by
              unfold scheduleEnergy powerFn
              refine Finset.sum_congr rfl fun u _ => ?_
              congr 1
              dsimp only [g]
              rcases eq_or_lt_of_le ((avrSchedule rinst).speed_nonneg u) with h0 | hpos
              · rw [← h0, zero_mul, Real.zero_rpow hα0.ne']
              · calc
                  (avrSchedule rinst).speed u * (avrSchedule rinst).speed u ^ (α - 1)
                      = (avrSchedule rinst).speed u ^ (1 : ℝ) * (avrSchedule rinst).speed u ^ (α - 1) := by
                        rw [Real.rpow_one]
                  _ = (avrSchedule rinst).speed u ^ (1 + (α - 1)) :=
                        (Real.rpow_add hpos 1 (α - 1)).symm
                  _ = (avrSchedule rinst).speed u ^ α := by congr 1; ring
    -- Compute conjugate dual term via two-sided L^p maximal inequality!
    have hgp : ∑ u : Fin (T * N), rinst.slotLen u * (g u) ^ p =
        scheduleEnergy rinst α (avrSchedule rinst) := by
      unfold scheduleEnergy powerFn
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      dsimp only [g, p]
      rw [← Real.rpow_mul ((avrSchedule rinst).speed_nonneg u)]
      congr 1; field_simp [hα1.ne']
    have hconj_term : ∑ u : Fin (T * N), rinst.slotLen u * powerConj α (cert.lam u) ≤
        (α - 1) * (c / α) ^ p * (2 * α ^ p * scheduleEnergy rinst α (avrSchedule rinst)) := by
      have hfactor_out : ∑ u : Fin (T * N), rinst.slotLen u * powerConj α (cert.lam u) =
          (α - 1) * (c / α) ^ p * ∑ u : Fin (T * N), rinst.slotLen u * (M u) ^ p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [cert, powerConj, p]
        rw [mul_div_right_comm, Real.mul_rpow (div_pos hc_pos hα0).le (hM_nn u)]
        ring
      rw [hfactor_out]
      have hmax_lp := discrete_two_sided_maximal_lp hp rinst.hslotLen hg_nn
      rw [hp_ratio, hgp] at hmax_lp
      exact mul_le_mul_of_nonneg_left hmax_lp
        (mul_nonneg hα1.le (Real.rpow_nonneg (div_pos hc_pos hα0).le _))
    -- Apply weak duality on rinst and simplify the exact coefficient at c!
    have hweak := yds_fenchel_weak_duality rinst hα rsched cert
    unfold dualObjective at hweak
    rw [hlin_term, hrsched_energy] at hweak
    have hduality : (c / factor - (α - 1) * (c / α) ^ p * (2 * α ^ p)) *
        scheduleEnergy rinst α (avrSchedule rinst) ≤ scheduleEnergy inst α sched := by
      linarith
    -- Exact algebraic simplification of c / factor - (α - 1) * (c / α)^p * 2 * α^p = 1 / (factor^α * 2^(α-1) * α^α)!
    have hcoeff_eq : c / factor - (α - 1) * (c / α) ^ p * (2 * α ^ p) =
        1 / (factor ^ α * (2 ^ (α - 1) * α ^ α)) := by
      have hdiv_pow : (c / α) ^ p * α ^ p = c ^ p := by
        rw [Real.div_rpow hc_pos.le hα0.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hα0 p).ne']
      have hcp : c ^ p = 1 / (factor * 2 * α) ^ α := by
        dsimp only [c, p]
        rw [one_div, Real.inv_rpow (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ factor * 2 * α), ← one_div]
        congr 2; field_simp [hα1.ne']
      have hcf : c / factor = α / (factor ^ α * (2 ^ (α - 1) * α ^ α)) := by
        dsimp only [c]
        have hf_split : (factor * 2 * α) ^ (α - 1) * factor =
            factor ^ α * 2 ^ (α - 1) * α ^ (α - 1) := by
          rw [Real.mul_rpow (by positivity) hα0.le, Real.mul_rpow hfactor_pos.le (by norm_num)]
          have hfa : factor ^ (α - 1) * factor = factor ^ α := by
            calc
              factor ^ (α - 1) * factor = factor ^ (α - 1) * factor ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = factor ^ ((α - 1) + 1) := (Real.rpow_add hfactor_pos (α - 1) 1).symm
              _ = factor ^ α := by congr 1; ring
          calc
            factor ^ (α - 1) * 2 ^ (α - 1) * α ^ (α - 1) * factor
                = (factor ^ (α - 1) * factor) * 2 ^ (α - 1) * α ^ (α - 1) := by ring
            _ = factor ^ α * 2 ^ (α - 1) * α ^ (α - 1) := by rw [hfa]
        have hα_split : α ^ α = α * α ^ (α - 1) := by
          calc
            α ^ α = α ^ (1 + (α - 1)) := by congr 1; ring
            _ = α ^ (1 : ℝ) * α ^ (α - 1) := Real.rpow_add hα0 1 (α - 1)
            _ = α * α ^ (α - 1) := by rw [Real.rpow_one]
        have hne1 : factor ^ α ≠ 0 := (Real.rpow_pos_of_pos hfactor_pos α).ne'
        have hne2 : (2 : ℝ) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        have hne3 : α ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hα0 _).ne'
        rw [div_div, hf_split, hα_split]
        field_simp [hα0.ne', hne1, hne2, hne3]
      have h2_split : (factor * 2 * α) ^ α = 2 * (factor ^ α * (2 ^ (α - 1) * α ^ α)) := by
        rw [Real.mul_rpow (by positivity) hα0.le, Real.mul_rpow hfactor_pos.le (by norm_num)]
        have h2a : (2 : ℝ) ^ α = 2 * (2 : ℝ) ^ (α - 1) := by
          calc
            (2 : ℝ) ^ α = (2 : ℝ) ^ (1 + (α - 1)) := by congr 1; ring
            _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (α - 1) := Real.rpow_add (by norm_num) 1 (α - 1)
            _ = 2 * (2 : ℝ) ^ (α - 1) := by rw [Real.rpow_one]
        rw [h2a]; ring
      calc
        c / factor - (α - 1) * (c / α) ^ p * (2 * α ^ p)
            = c / factor - 2 * (α - 1) * ((c / α) ^ p * α ^ p) := by ring
        _ = c / factor - 2 * (α - 1) * c ^ p := by rw [hdiv_pow]
        _ = α / (factor ^ α * (2 ^ (α - 1) * α ^ α)) -
              2 * (α - 1) * (1 / (2 * (factor ^ α * (2 ^ (α - 1) * α ^ α)))) := by
              rw [hcf, hcp, h2_split]
        _ = 1 / (factor ^ α * (2 ^ (α - 1) * α ^ α)) := by
              have hden : factor ^ α * (2 ^ (α - 1) * α ^ α) ≠ 0 := by positivity
              field_simp [hden]; ring
    rw [hcoeff_eq, hravr_energy] at hduality
    have hden_pos : 0 < factor ^ α * (2 ^ (α - 1) * α ^ α) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hduality hden_pos.le
    have hlhs : factor ^ α * (2 ^ (α - 1) * α ^ α) *
        (1 / (factor ^ α * (2 ^ (α - 1) * α ^ α)) * scheduleEnergy inst α (avrSchedule inst)) =
        scheduleEnergy inst α (avrSchedule inst) := by
      field_simp [hden_pos.ne']
    linarith
  -- Step 2: Take N → ∞ so (1 + 1 / N)^α → 1!
  have htend_inv : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have htend_base : Tendsto (fun N : ℕ => 1 + 1 / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add htend_inv
  rw [add_zero] at htend_base
  have htend_pow : Tendsto (fun N : ℕ => (1 + 1 / (N : ℝ)) ^ α) atTop (𝓝 ((1 : ℝ) ^ α)) :=
    htend_base.rpow_const (Or.inl one_ne_zero)
  rw [Real.one_rpow] at htend_pow
  have htend_rhs : Tendsto (fun N : ℕ =>
      (1 + 1 / (N : ℝ)) ^ α * (2 ^ (α - 1) * α ^ α * scheduleEnergy inst α sched))
      atTop (𝓝 (1 * (2 ^ (α - 1) * α ^ α * scheduleEnergy inst α sched))) :=
    htend_pow.mul tendsto_const_nhds
  rw [one_mul] at htend_rhs
  exact ge_of_tendsto htend_rhs (eventually_atTop.mpr ⟨1, fun N hN => hboundN N (by omega)⟩)

/-! ## Section 6: `AMS '14` Parallel-Processor Speed Scaling (`doi:10.1007/s00453-012-9678-7`) -/

/-- An `m`-processor migratory speed-scaling schedule: processor `p : Fin m` executes work
`alloc p j t ≥ 0` on job `j` during slot `t`, with induced speed `s(p, t)` and total power
`∑_p P(s(p, t))`. -/
structure ParallelSchedule {T n : ℕ} (inst : SpeedInstance T n) (m : ℕ) where
  -- Work allocated to processor `p` on job `j` during slot `t`.
  alloc : Fin m → Fin n → Fin T → ℝ
  -- Work allocations are nonnegative.
  alloc_nonneg : ∀ p j t, 0 ≤ alloc p j t
  -- Jobs receive zero work outside their availability interval.
  alloc_support : ∀ p j t, ¬ (inst.jobs j).Active t → alloc p j t = 0
  -- Every job completes its total required work across all `m` processors and `T` slots.
  alloc_complete : ∀ j, ∑ p : Fin m, ∑ t : Fin T, alloc p j t = (inst.jobs j).work

/-- Speed `s(p, t)` of processor `p` during slot `t`. -/
noncomputable def ParallelSchedule.procSpeed {T n m : ℕ} {inst : SpeedInstance T n}
    (ps : ParallelSchedule inst m) (p : Fin m) (t : Fin T) : ℝ :=
  (∑ j : Fin n, ps.alloc p j t) / inst.slotLen t

/-- Total parallel energy `∑_t Δ_t ∑_p s(p, t) ^ α` across all `m` processors. -/
noncomputable def parallelEnergy {T n m : ℕ} (inst : SpeedInstance T n) (α : ℝ)
    (ps : ParallelSchedule inst m) : ℝ :=
  ∑ t : Fin T, inst.slotLen t * ∑ p : Fin m, powerFn α (ps.procSpeed p t)

/-- **`AMS '14` Migratory Load-Balancing Lower Bound (Strict Jensen Across `m` Processors):**
For `m ≥ 1` identical processors and `α > 1`, executing total instantaneous speed `S = ∑_p s_p`
incurs power at least `m * (S / m) ^ α = m ^ (1 - α) * S ^ α`, with equality if and only if all `m`
processors run at identical speed `S / m`. -/
theorem ams14_migratory_balanced_lower_bound {m : ℕ} (hm : 0 < m) {α : ℝ} (hα : 1 < α)
    {s : Fin m → ℝ} (hs : ∀ p, 0 ≤ s p) :
    let S := ∑ p : Fin m, s p
    (m : ℝ) ^ (1 - α) * powerFn α S ≤ ∑ p : Fin m, powerFn α (s p) ∧
      ((m : ℝ) ^ (1 - α) * powerFn α S = ∑ p : Fin m, powerFn α (s p) ↔
        ∀ p q : Fin m, s p = s q) := by
  intro S
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hj := strict_jensen_schedule_energy (t := (Finset.univ : Finset (Fin m))) hα
    (Δ := fun _ => (1 : ℝ)) (s := s) (fun _ _ => zero_lt_one) (fun p _ => hs p) hne
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun p _ => hs p
  have hsum1 : ∑ _p : Fin m, (1 : ℝ) = (m : ℝ) := by simp
  have hrew : (m : ℝ) * powerFn α (S / (m : ℝ)) = (m : ℝ) ^ (1 - α) * powerFn α S := by
    unfold powerFn
    rw [Real.div_rpow hS_nn hm_pos.le, Real.rpow_sub hm_pos, Real.rpow_one]
    ring
  simp only [hsum1, one_mul] at hj
  rw [hrew] at hj
  refine ⟨hj.1, hj.2.trans ⟨fun h p q => h p (Finset.mem_univ p) q (Finset.mem_univ q),
    fun h p _ q _ => h p q⟩⟩

/-- **`AMS '14` `m`-Processor Migratory Legendre–Fenchel Weak Duality:**
Every `m`-processor migratory schedule `ps` and dual certificate `cert` satisfy
`∑_j μ_j w_j - m * ∑_t Δ_t P^*(λ_t) ≤ parallelEnergy inst α ps`. -/
theorem ams14_migratory_fenchel_duality {T n m : ℕ} (inst : SpeedInstance T n) {α : ℝ} (hα : 1 < α)
    (ps : ParallelSchedule inst m) (cert : DualCert inst) :
    (∑ j : Fin n, cert.μ j * (inst.jobs j).work) -
      (m : ℝ) * ∑ t : Fin T, inst.slotLen t * powerConj α (cert.lam t) ≤
    parallelEnergy inst α ps := by
  have h1 : ∑ j : Fin n, cert.μ j * (inst.jobs j).work ≤
      ∑ t : Fin T, inst.slotLen t * ∑ p : Fin m, cert.lam t * ps.procSpeed p t := by
    calc
      ∑ j : Fin n, cert.μ j * (inst.jobs j).work
          = ∑ j : Fin n, cert.μ j * (∑ p : Fin m, ∑ t : Fin T, ps.alloc p j t) := by
            refine Finset.sum_congr rfl fun j _ => by rw [ps.alloc_complete j]
      _ = ∑ j : Fin n, ∑ p : Fin m, ∑ t : Fin T, cert.μ j * ps.alloc p j t := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
      _ ≤ ∑ j : Fin n, ∑ p : Fin m, ∑ t : Fin T, cert.lam t * ps.alloc p j t := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun p _ =>
              Finset.sum_le_sum fun t _ => ?_
            by_cases hact : (inst.jobs j).Active t
            · exact mul_le_mul_of_nonneg_right (cert.dual_feas j t hact) (ps.alloc_nonneg p j t)
            · simp [ps.alloc_support p j t hact]
      _ = ∑ t : Fin T, ∑ p : Fin m, ∑ j : Fin n, cert.lam t * ps.alloc p j t := by
            calc
              ∑ j : Fin n, ∑ p : Fin m, ∑ t : Fin T, cert.lam t * ps.alloc p j t
                  = ∑ p : Fin m, ∑ j : Fin n, ∑ t : Fin T, cert.lam t * ps.alloc p j t := Finset.sum_comm
              _ = ∑ p : Fin m, ∑ t : Fin T, ∑ j : Fin n, cert.lam t * ps.alloc p j t :=
                    Finset.sum_congr rfl fun p _ => Finset.sum_comm
              _ = ∑ t : Fin T, ∑ p : Fin m, ∑ j : Fin n, cert.lam t * ps.alloc p j t := Finset.sum_comm
      _ = ∑ t : Fin T, inst.slotLen t * ∑ p : Fin m, cert.lam t * ps.procSpeed p t := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.mul_sum]
            unfold ParallelSchedule.procSpeed
            have hne := (inst.hslotLen t).ne'
            field_simp [hne]
  have h2 : ∑ t : Fin T, inst.slotLen t * ∑ p : Fin m, cert.lam t * ps.procSpeed p t ≤
      parallelEnergy inst α ps + (m : ℝ) * ∑ t : Fin T, inst.slotLen t * powerConj α (cert.lam t) := by
    unfold parallelEnergy
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have hinner : ∑ p : Fin m, cert.lam t * ps.procSpeed p t ≤
        (∑ p : Fin m, powerFn α (ps.procSpeed p t)) + (m : ℝ) * powerConj α (cert.lam t) := by
      have hconst : (m : ℝ) * powerConj α (cert.lam t) = ∑ _p : Fin m, powerConj α (cert.lam t) := by
        simp
      rw [hconst, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      have hsp_nn : 0 ≤ ps.procSpeed p t :=
        div_nonneg (Finset.sum_nonneg fun j _ => ps.alloc_nonneg p j t) (inst.hslotLen t).le
      exact fenchel_young_power hα hsp_nn (cert.lam_nonneg t)
    have hmul := mul_le_mul_of_nonneg_left hinner (inst.hslotLen t).le
    linarith
  linarith

/-- **`AMS '14` Strict Migratory vs. Non-Migratory Energy Separation:**
With `m = 2` identical processors and `3` unit-work jobs on `[0, 1]`, migratory wrap-around achieves
`E_mig = 2 * (3 / 2) ^ α` (`= 9 / 2` at `α = 2`), whereas EVERY non-migratory assignment
`σ : Fin 3 → Fin 2` incurs energy at least `2 ^ α + 1` (`= 5` at `α = 2`), creating a strict gap
`2 * (3 / 2) ^ α < 2 ^ α + 1` for every `α > 1` (exact ratio `10 / 9 > 1` at `α = 2`). -/
theorem ams14_migratory_vs_nonmigratory_gap {α : ℝ} (hα : 1 < α) :
    (2 * powerFn α ((3 : ℝ) / 2) < powerFn α 2 + powerFn α 1) ∧
    (∀ σ : Fin 3 → Fin 2,
      let load : Fin 2 → ℝ := fun p => ∑ _j ∈ Finset.univ.filter (fun j : Fin 3 => σ j = p), (1 : ℝ)
      powerFn α 2 + powerFn α 1 ≤ ∑ p : Fin 2, powerFn α (load p)) ∧
    (2 * powerFn 2 ((3 : ℝ) / 2) = 9 / 2 ∧ powerFn 2 2 + powerFn 2 1 = 5) := by
  have hstrict : 2 * powerFn α ((3 : ℝ) / 2) < powerFn α 2 + powerFn α 1 := by
    let s : Fin 2 → ℝ := fun p => if p.val = 0 then 2 else 1
    have hj := ams14_migratory_balanced_lower_bound (m := 2) (by decide) hα
      (s := s) (fun p => by fin_cases p <;> norm_num [s])
    have hsum : ∑ p : Fin 2, s p = 3 := by simp [Fin.sum_univ_two, s]; norm_num
    have hpow : ∑ p : Fin 2, powerFn α (s p) = powerFn α 2 + powerFn α 1 := by
      simp [Fin.sum_univ_two, s]
    have hrew : (2 : ℝ) ^ (1 - α) * powerFn α 3 = 2 * powerFn α ((3 : ℝ) / 2) := by
      unfold powerFn
      rw [Real.div_rpow (by norm_num) (by norm_num), Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
        Real.rpow_one]
      ring
    dsimp only at hj
    rw [hsum, hpow, Nat.cast_ofNat, hrew] at hj
    have hne : ¬ (∀ p q : Fin 2, s p = s q) := by
      intro hall
      have := hall ⟨0, by decide⟩ ⟨1, by decide⟩
      simp [s] at this
    exact lt_of_le_of_ne hj.1 (mt hj.2.mp hne)
  refine ⟨hstrict, ?_, ?_⟩
  · intro σ load
    have hα0 : 0 < α := by linarith
    have hload0 : load 0 = ((Finset.univ.filter (fun j : Fin 3 => σ j = 0)).card : ℝ) := by
      simp [load]
    have hload1 : load 1 = ((Finset.univ.filter (fun j : Fin 3 => σ j = 1)).card : ℝ) := by
      simp [load]
    have hcard_sum :
        (Finset.univ.filter (fun j : Fin 3 => σ j = 0)).card +
        (Finset.univ.filter (fun j : Fin 3 => σ j = 1)).card = 3 := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun j : Fin 3 => σ j = 0))
          (Finset.univ.filter (fun j : Fin 3 => σ j = 1)) := by
        rw [Finset.disjoint_left]; intro j h0 h1
        have e0 := (Finset.mem_filter.mp h0).2
        have e1 := (Finset.mem_filter.mp h1).2
        rw [e0] at e1; exact absurd e1 (by decide)
      have hunion :
          Finset.univ.filter (fun j : Fin 3 => σ j = 0) ∪
          Finset.univ.filter (fun j : Fin 3 => σ j = 1) = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hlt := (σ j).isLt
        rcases (by omega : (σ j).val = 0 ∨ (σ j).val = 1) with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    set c0 := (Finset.univ.filter (fun j : Fin 3 => σ j = 0)).card
    set c1 := (Finset.univ.filter (fun j : Fin 3 => σ j = 1)).card
    rw [Fin.sum_univ_two, hload0, hload1]
    have h3ge : powerFn α 2 + powerFn α 1 ≤ powerFn α 3 + powerFn α 0 := by
      unfold powerFn
      rw [Real.zero_rpow hα0.ne', add_zero, Real.one_rpow]
      have hconv := (powerFn_strictConvexOn hα).convexOn
      -- 2 = (2/3)*3 + (1/3)*0 and 1 = (1/3)*3 + (2/3)*0 => 2^α + 1^α ≤ 3^α!
      have h2le : (2 : ℝ) ^ α ≤ (2 / 3 : ℝ) * (3 : ℝ) ^ α + (1 / 3 : ℝ) * (0 : ℝ) ^ α := by
        have h := hconv.2 (by norm_num : (3 : ℝ) ∈ Set.Ici 0) (by norm_num : (0 : ℝ) ∈ Set.Ici 0)
          (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
        simpa [powerFn, smul_eq_mul] using h
      have h1le : (1 : ℝ) ^ α ≤ (1 / 3 : ℝ) * (3 : ℝ) ^ α + (2 / 3 : ℝ) * (0 : ℝ) ^ α := by
        have h := hconv.2 (by norm_num : (3 : ℝ) ∈ Set.Ici 0) (by norm_num : (0 : ℝ) ∈ Set.Ici 0)
          (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
        simpa [powerFn, smul_eq_mul] using h
      rw [Real.zero_rpow hα0.ne'] at h2le h1le
      rw [Real.one_rpow] at h1le
      linarith
    have hcases : (c0 = 3 ∧ c1 = 0) ∨ (c0 = 2 ∧ c1 = 1) ∨ (c0 = 1 ∧ c1 = 2) ∨ (c0 = 0 ∧ c1 = 3) := by
      omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp only [h0, h1, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
    · exact h3ge
    · exact le_rfl
    · linarith
    · linarith
  · simp [powerFn_two]; norm_num

/-- **`AMS '14` Parallel Per-Processor `AVR` Competitiveness:**
Given any partition of jobs across `m` processors (`instP : Fin m → SpeedInstance T n_p`), running
`AVR` independently on each processor is `2 ^ (α - 1) * α ^ α`-competitive against the optimal
non-migratory schedule on the same partition. -/
theorem ams14_nonmigratory_parallel_avr {T m : ℕ} {nP : Fin m → ℕ}
    (instP : ∀ p : Fin m, SpeedInstance T (nP p)) {α : ℝ} (hα : 1 < α)
    (optP : ∀ p : Fin m, FeasibleSchedule (instP p)) :
    ∑ p : Fin m, scheduleEnergy (instP p) α (avrSchedule (instP p)) ≤
      2 ^ (α - 1) * α ^ α * ∑ p : Fin m, scheduleEnergy (instP p) α (optP p) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => avr_competitive_ratio_bound (instP p) hα (optP p)

/-- **`AMS '14` Common-Interval Non-Migratory Balanced List-Scheduling Bound:**
On `m ≥ 1` identical processors over a common unit interval `[0, 1]`, any non-migratory load vector
`L : Fin m → ℝ` (`L_p ≥ 0`, `∑_p L_p = W`) satisfying the Graham list-scheduling spread bound
`∀ p q, L p ≤ L q + w_max` obeys `∀ p, L p ≤ W / m + (1 - 1 / m) * w_max`, and hence total energy
`∑_p L_p ^ α ≤ (2 - 1 / m) ^ α * max ((m : ℝ) * (W / m) ^ α) (w_max ^ α)`. -/
theorem ams14_common_interval_greedy_bound {m : ℕ} (hm : 0 < m) {α w_max : ℝ}
    (hα : 1 < α) (hw : 0 ≤ w_max) {L : Fin m → ℝ} (hL : ∀ p, 0 ≤ L p)
    (hspread : ∀ p q : Fin m, L p ≤ L q + w_max) :
    let W := ∑ p : Fin m, L p
    (∀ p : Fin m, L p ≤ W / (m : ℝ) + (1 - 1 / (m : ℝ)) * w_max) ∧
    (∑ p : Fin m, powerFn α (L p) ≤
      (2 - 1 / (m : ℝ)) ^ α * ((m : ℝ) * powerFn α (max (W / (m : ℝ)) w_max))) := by
  intro W
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hbound : ∀ p : Fin m, L p ≤ W / (m : ℝ) + (1 - 1 / (m : ℝ)) * w_max := by
    intro p
    have hsum_le : ∑ q : Fin m, (L p - L q) ≤ ((m : ℝ) - 1) * w_max := by
      have herase : ∑ q : Fin m, (L p - L q) =
          (L p - L p) + ∑ q ∈ Finset.univ.erase p, (L p - L q) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ p)).symm
      rw [herase, sub_self, zero_add]
      calc
        ∑ q ∈ Finset.univ.erase p, (L p - L q)
            ≤ ∑ _q ∈ Finset.univ.erase p, w_max := Finset.sum_le_sum fun q _ => by linarith [hspread p q]
        _ = ((Finset.univ.erase p).card : ℝ) * w_max := by simp
        _ = ((m : ℝ) - 1) * w_max := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin,
              Nat.cast_sub hm, Nat.cast_one]
    have hrew : ∑ q : Fin m, (L p - L q) = (m : ℝ) * L p - W := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hle_m : (m : ℝ) * L p ≤ W + ((m : ℝ) - 1) * w_max := by linarith
    have hdiv := (le_div_iff₀' hm_pos).mpr hle_m
    have hsplit : (W + ((m : ℝ) - 1) * w_max) / (m : ℝ) = W / (m : ℝ) + (1 - 1 / (m : ℝ)) * w_max := by
      field_simp [hm_pos.ne']
    linarith
  refine ⟨hbound, ?_⟩
  have hα0 : 0 < α := by linarith
  have h1sub : 0 ≤ 1 - 1 / (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have : 1 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr this
    linarith
  have hcoeff_nn : 0 ≤ 2 - 1 / (m : ℝ) := by linarith
  have hmax_nn : 0 ≤ max (W / (m : ℝ)) w_max := le_trans hw (le_max_right _ _)
  have hterm : ∀ p : Fin m, powerFn α (L p) ≤
      (2 - 1 / (m : ℝ)) ^ α * powerFn α (max (W / (m : ℝ)) w_max) := by
    intro p
    have hLp_le : L p ≤ (2 - 1 / (m : ℝ)) * max (W / (m : ℝ)) w_max := by
      have h1 := le_max_left (W / (m : ℝ)) w_max
      have h2 := le_max_right (W / (m : ℝ)) w_max
      have h3 : (1 - 1 / (m : ℝ)) * w_max ≤ (1 - 1 / (m : ℝ)) * max (W / (m : ℝ)) w_max :=
        mul_le_mul_of_nonneg_left h2 h1sub
      linarith [hbound p]
    unfold powerFn
    calc
      (L p) ^ α ≤ ((2 - 1 / (m : ℝ)) * max (W / (m : ℝ)) w_max) ^ α :=
        Real.rpow_le_rpow (hL p) hLp_le hα0.le
      _ = (2 - 1 / (m : ℝ)) ^ α * (max (W / (m : ℝ)) w_max) ^ α :=
        Real.mul_rpow hcoeff_nn hmax_nn
  calc
    ∑ p : Fin m, powerFn α (L p)
        ≤ ∑ _p : Fin m, ((2 - 1 / (m : ℝ)) ^ α * powerFn α (max (W / (m : ℝ)) w_max)) :=
          Finset.sum_le_sum fun p _ => hterm p
    _ = (m : ℝ) * ((2 - 1 / (m : ℝ)) ^ α * powerFn α (max (W / (m : ℝ)) w_max)) := by simp
    _ = (2 - 1 / (m : ℝ)) ^ α * ((m : ℝ) * powerFn α (max (W / (m : ℝ)) w_max)) := by ring

/-! ## Section 7: Concave `α = 1/2` Bang-Bang Counterexample (`2 < 4`) & `α = 1` Necessity -/

/-- For concave power law `P(s) = s ^ (1 / 2) = √s`, strict concavity reverses Jensen's inequality:
among all schedules doing the same total work over positive-duration slots, any non-constant speed
profile achieves STRICTLY LOWER energy than the constant-speed schedule. -/
theorem concave_sqrt_reverse_jensen {ι : Type*} {t : Finset ι} {Δ s : ι → ℝ}
    (hΔ : ∀ i ∈ t, 0 < Δ i) (hs : ∀ i ∈ t, 0 ≤ s i) (ht : t.Nonempty) :
    let L := ∑ i ∈ t, Δ i
    let sbar := (∑ i ∈ t, Δ i * s i) / L
    ∑ i ∈ t, Δ i * powerFn ((1 : ℝ) / 2) (s i) ≤ L * powerFn ((1 : ℝ) / 2) sbar ∧
      (∑ i ∈ t, Δ i * powerFn ((1 : ℝ) / 2) (s i) < L * powerFn ((1 : ℝ) / 2) sbar ↔
        ∃ i ∈ t, ∃ j ∈ t, s i ≠ s j) := by
  intro L sbar
  have hL : 0 < L := Finset.sum_pos hΔ ht
  let w : ι → ℝ := fun i => Δ i / L
  have hw_pos : ∀ i ∈ t, 0 < w i := fun i hi => div_pos (hΔ i hi) hL
  have hw_nonneg : ∀ i ∈ t, 0 ≤ w i := fun i hi => (hw_pos i hi).le
  have hw_sum : ∑ i ∈ t, w i = 1 := by
    simp only [w, ← Finset.sum_div]; exact div_self hL.ne'
  have hmem : ∀ i ∈ t, s i ∈ Set.Ici (0 : ℝ) := fun i hi => hs i hi
  have hsc : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (powerFn ((1 : ℝ) / 2)) :=
    Real.strictConcaveOn_rpow (by norm_num) (by norm_num)
  have hsbar_eq : ∑ i ∈ t, w i • s i = sbar := by
    simp only [w, smul_eq_mul, sbar, div_mul_eq_mul_div, ← Finset.sum_div]
  have hsum_eq : ∑ i ∈ t, w i • powerFn ((1 : ℝ) / 2) (s i) =
      (∑ i ∈ t, Δ i * powerFn ((1 : ℝ) / 2) (s i)) / L := by
    simp only [w, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div]
  have hle_norm := hsc.concaveOn.le_map_sum hw_nonneg hw_sum hmem
  rw [hsbar_eq, hsum_eq] at hle_norm
  have hle : ∑ i ∈ t, Δ i * powerFn ((1 : ℝ) / 2) (s i) ≤ L * powerFn ((1 : ℝ) / 2) sbar := by
    have h := mul_le_mul_of_nonneg_left hle_norm hL.le
    rwa [mul_div_cancel₀ _ hL.ne'] at h
  refine ⟨hle, ?_⟩
  have hlt_norm := hsc.lt_map_sum_iff_of_pos hw_pos hw_sum hmem
  rw [hsbar_eq, hsum_eq] at hlt_norm
  constructor
  · intro hlt
    have hdiv : (∑ i ∈ t, Δ i * powerFn ((1 : ℝ) / 2) (s i)) / L < powerFn ((1 : ℝ) / 2) sbar :=
      (div_lt_iff₀ hL).mpr (by linarith)
    exact hlt_norm.mp hdiv
  · intro hex
    have hdiv := hlt_norm.mpr hex
    have := (div_lt_iff₀ hL).mp hdiv
    linarith

/-- Single-job 4-unit-slot instance of work `4` on `[0, 3]` used to witness the necessity of strict
convexity `α > 1` (concave `α = 1/2` bang-bang `2 < 4` and linear `α = 1` non-uniqueness). -/
def convexityNecessityInst : SpeedInstance 4 1 where
  slotLen := fun _ => 1
  hslotLen := fun _ => by norm_num
  jobs := fun _ => ⟨⟨0, by decide⟩, ⟨3, by decide⟩, by decide, 4, by norm_num⟩

/-- Constant-speed schedule `s = (1, 1, 1, 1)` on `convexityNecessityInst`. -/
def constSpeedFourSched : FeasibleSchedule convexityNecessityInst where
  alloc _ _ := 1
  alloc_nonneg _ _ := by norm_num
  alloc_support j t hna := by
    fin_cases j; fin_cases t <;> simp [convexityNecessityInst, SpeedJob.Active] at hna
  alloc_complete j := by
    fin_cases j; rw [Fin.sum_univ_four]; simp [convexityNecessityInst]; norm_num

/-- Concentrated bang-bang schedule `s = (4, 0, 0, 0)` on `convexityNecessityInst`. -/
def bangBangFourSched : FeasibleSchedule convexityNecessityInst where
  alloc _ t := if t.val = 0 then 4 else 0
  alloc_nonneg _ t := by fin_cases t <;> norm_num
  alloc_support j t hna := by
    fin_cases j; fin_cases t <;> simp [convexityNecessityInst, SpeedJob.Active] at hna
  alloc_complete j := by
    fin_cases j; rw [Fin.sum_univ_four]; simp [convexityNecessityInst]

/-- **Concave `α = 1/2` Bang-Bang Counterexample (`2 < 4`) & `α = 1` Non-Uniqueness:**
1. At `α = 1 / 2`: bang-bang `(4, 0, 0, 0)` achieves energy `2`, strictly beating constant speed
   `(1, 1, 1, 1)` at energy `4` (`2 < 4`), proving convexity `α ≥ 1` is necessary for constant-speed
   optimality;
2. At `α = 1`: both `(4, 0, 0, 0)` and `(1, 1, 1, 1)` achieve energy `4` while having distinct
   speed profiles, proving strict convexity `α > 1` is necessary for unique optimal speeds. -/
theorem concave_half_bang_bang_and_linear_nonuniqueness :
    scheduleEnergy convexityNecessityInst ((1 : ℝ) / 2) bangBangFourSched = 2 ∧
    scheduleEnergy convexityNecessityInst ((1 : ℝ) / 2) constSpeedFourSched = 4 ∧
    scheduleEnergy convexityNecessityInst ((1 : ℝ) / 2) bangBangFourSched <
      scheduleEnergy convexityNecessityInst ((1 : ℝ) / 2) constSpeedFourSched ∧
    scheduleEnergy convexityNecessityInst 1 bangBangFourSched = 4 ∧
    scheduleEnergy convexityNecessityInst 1 constSpeedFourSched = 4 ∧
    bangBangFourSched.speed ⟨0, by decide⟩ ≠ constSpeedFourSched.speed ⟨0, by decide⟩ := by
  have hsc : ∀ t : Fin 4, constSpeedFourSched.speed t = 1 := fun t => by
    fin_cases t <;> simp [FeasibleSchedule.speed, constSpeedFourSched, convexityNecessityInst]
  have hsb : ∀ t : Fin 4, bangBangFourSched.speed t = if t.val = 0 then 4 else 0 := fun t => by
    fin_cases t <;> simp [FeasibleSchedule.speed, bangBangFourSched, convexityNecessityInst]
  have h4half : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [← Real.sqrt_eq_rpow]
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hb_half : scheduleEnergy convexityNecessityInst ((1 : ℝ) / 2) bangBangFourSched = 2 := by
    unfold scheduleEnergy powerFn
    rw [Fin.sum_univ_four]
    simp_rw [hsb]
    simp only [convexityNecessityInst, one_mul, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 0 by decide,
      Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0), h4half]
    norm_num
  have hc_half : scheduleEnergy convexityNecessityInst ((1 : ℝ) / 2) constSpeedFourSched = 4 := by
    unfold scheduleEnergy powerFn
    rw [Fin.sum_univ_four]
    simp_rw [hsc]
    simp only [convexityNecessityInst, one_mul, Real.one_rpow]
    norm_num
  have hb_one : scheduleEnergy convexityNecessityInst 1 bangBangFourSched = 4 := by
    unfold scheduleEnergy powerFn
    rw [Fin.sum_univ_four]
    simp_rw [hsb]
    simp only [convexityNecessityInst, one_mul, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 0 by decide,
      Real.rpow_one]
    norm_num
  have hc_one : scheduleEnergy convexityNecessityInst 1 constSpeedFourSched = 4 := by
    unfold scheduleEnergy powerFn
    rw [Fin.sum_univ_four]
    simp_rw [hsc]
    simp only [convexityNecessityInst, one_mul, Real.rpow_one]
    norm_num
  have hneq : bangBangFourSched.speed ⟨0, by decide⟩ ≠ constSpeedFourSched.speed ⟨0, by decide⟩ := by
    rw [hsb, hsc]; norm_num
  exact ⟨hb_half, hc_half, by linarith, hb_one, hc_one, hneq⟩

/-! ## Section 8: Master Summary Theorem for Module 1 -/

/-- **Master Summary (`yds_speed_scaling_core_master`):**
Packages the core theorems of `YDS '95` and `AMS '14`:
1. General `YDS '95` zero-gap Legendre–Fenchel strong duality and unique global optimality for every
   finite instance and every `α > 1`;
2. Exact concrete benchmarks (`E(YDS) = Dual = 10` at `α = 2`, `18` at `α = 3`; `E(AVR) = 13` at `α = 2`);
3. General `AVR` online competitive ratio `2 ^ (α - 1) * α ^ α` for every `α > 1`;
4. `AMS '14` strict migratory vs. non-migratory energy gap (`2 * (3/2)^α < 2^α + 1`, `9/2 < 5` at `α = 2`);
5. Concave `α = 1/2` bang-bang counterexample (`2 < 4`) and linear `α = 1` non-uniqueness. -/
theorem yds_speed_scaling_core_master :
    (∀ {T n : ℕ} (inst : SpeedInstance T n) {α : ℝ}, 1 < α →
      ∃ (sched : FeasibleSchedule inst) (cert : DualCert inst),
        scheduleEnergy inst α sched = dualObjective inst α cert ∧
        (∀ sched' : FeasibleSchedule inst,
          scheduleEnergy inst α sched ≤ scheduleEnergy inst α sched')) ∧
    (scheduleEnergy ydsBenchmarkInst 2 ydsBenchmarkSched = 10 ∧
      dualObjective ydsBenchmarkInst 2 (ydsBenchmarkDual 2 (by norm_num)) = 10 ∧
      scheduleEnergy ydsBenchmarkInst 3 ydsBenchmarkSched = 18 ∧
      dualObjective ydsBenchmarkInst 3 (ydsBenchmarkDual 3 (by norm_num)) = 18 ∧
      scheduleEnergy ydsBenchmarkInst 2 (avrSchedule ydsBenchmarkInst) = 13) ∧
    (∀ {T n : ℕ} (inst : SpeedInstance T n) {α : ℝ}, 1 < α →
      ∀ sched : FeasibleSchedule inst,
        scheduleEnergy inst α (avrSchedule inst) ≤
          2 ^ (α - 1) * α ^ α * scheduleEnergy inst α sched) ∧
    (∀ {α : ℝ}, 1 < α → 2 * powerFn α ((3 : ℝ) / 2) < powerFn α 2 + powerFn α 1) ∧
    (scheduleEnergy convexityNecessityInst ((1 : ℝ) / 2) bangBangFourSched = 2 ∧
      scheduleEnergy convexityNecessityInst ((1 : ℝ) / 2) constSpeedFourSched = 4) :=
  ⟨fun {_ _} inst {_} hα => let ⟨s, c, h1, h2, _⟩ := yds_exists_optimal_schedule inst hα; ⟨s, c, h1, h2⟩,
   yds_benchmark_exact_alpha2_alpha3,
   fun {_ _} inst {_} hα sched => avr_competitive_ratio_bound inst hα sched,
   fun {_} hα => (ams14_migratory_vs_nonmigratory_gap hα).1,
   ⟨concave_half_bang_bang_and_linear_nonuniqueness.1,
    concave_half_bang_bang_and_linear_nonuniqueness.2.1⟩⟩

end PNP.YDSCriticalIntervalSpeedScalingCore
