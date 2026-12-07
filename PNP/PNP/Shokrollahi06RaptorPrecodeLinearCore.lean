/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Luby02SolitonFountainRippleCore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Raptor Codes: Constant-Degree LT Codes, Precode Necessity, and Linear-Time Accounting

This module formalizes the density-evolution core of Raptor codes following Amin Shokrollahi
(*"Raptor codes"*, *IEEE Transactions on Information Theory* 52(6):2551–2567, 2006,
`doi:10.1109/TIT.2006.874390`). A Raptor code first encodes `k` input symbols with a high-rate
erasure-correcting *precode* into `n` intermediate symbols and then applies an LT code
(`PNP.Luby02SolitonFountainRippleCore`, Luby, `doi:10.1109/SFCS.2002.1181950`) whose average
output degree is a *constant*. Belief propagation on the LT part recovers all but a small constant
fraction of the intermediate symbols; the precode recovers the rest.

1. **LT belief propagation and the necessity of a precode (`Section 1`).** `ltDEMap`, `ltDEIter`
   (`y ↦ exp (-c · Ω'(1 - y))`); the residual floor `lt_bp_residual`
   (`y_n ≥ exp (-c · Ω'(1)) > 0` at every round) and `lt_fixed_point_ge_residual`;
   `lt_full_recovery_needs_log_degree` (`Ω'(1) ≥ ln k / c`); and the finite-length and asymptotic
   coverage statements `uncovered_fraction_bounds` and `uncovered_fraction_limit`.
2. **Shokrollahi's output distribution (`Section 2`).** `raptorMu`, `raptorCoeff`, normalisation
   `raptorCoeff_sum`, the derivative `raptorDeriv` with `raptorDeriv_eq_formal`, the average
   degree `raptorDeriv_one`, and `raptor_avg_degree_le` (`Ω_D'(1) ≤ 2 + ln D`).
3. **Progress inequality (`Section 3`).** `log_series_tail_le`, `neg_log_le_partial_add_pow`, and
   `raptor_progress`: `exp (-(1 + ε / 2) · Ω_D'(x)) < 1 - x` on `[0, 1 - δ]` with
   `δ = (ε / 4) / (1 + ε)` and `D + 1 ≥ 4 (1 + ε) / ε`.
4. **Behaviour of the inner code (`Section 4`).** `raptorIter`; `raptor_inner_reaches_delta` (the
   unrecovered fraction drops below `δ`); `raptor_bp_alone_insufficient` (it never drops below
   `exp (-(1 + ε / 2) (2 + ln D)) > 0`); `raptor_residual_full_overhead` (the floor
   `exp (-(1 + ε) · Ω_D'(1))` at overhead `1 + ε`).
5. **Precodes and two-stage decoding (`Section 5`).** `HasMinDist`, `erasure_unique_decoding`,
   `raptor_two_stage_unique`, and the complete toy Raptor code `parityCode4`, `raptorToySyms`,
   `raptor_toy_witness`.
6. **Rate, overhead, and linear time (`Section 6`).** `raptor_overhead_accounting`
   (`(1 + ε / 2) · k / R = (1 + ε) k` for `R = (1 + ε / 2) / (1 + ε)`), `raptor_edges_linear`, and
   `raptor_beats_lt` (against the `(c / 2) k ln k` LT lower bound).
7. **Concrete parameters (`Section 7`).** `harmonic_24` and `raptor_witness_eps_fifth`
   (`ε = 1 / 5`, `D = 24`, `4.40 < Ω_D'(1) < 4.41`, residual above `1 / 150` at overhead
   `1 + ε / 2` and above `1 / 240` at overhead `1 + ε`).
8. **Parameter choice and summary (`Section 8`).** `raptorD` (`D = ⌈4 (1 + ε) / ε⌉`),
   `raptorD_spec`, `raptor_constant_degree` (`Ω_D'(1) ≤ 2 + ln (5 + 4 / ε)`), and
   `raptor_code_theorem`.

## Honest Scope Boundary

The recursion `y ↦ exp (-c · Ω'(1 - y))` is the asymptotic `and-or` tree description of belief
propagation; the node laws behind it are proved in `PNP.LMSS01PeelingDensityEvolutionCore`.
Finite-length concentration (Shokrollahi's `e^{-c n}` error probability) and the construction of
linear-time precodes of rate `(1 + ε / 2) / (1 + ε)` are not formalized: the precode enters through
its minimum distance (`HasMinDist`), and the analysis of the inner code is carried out at the level
of density evolution.
-/

set_option autoImplicit false

namespace PNP.Shokrollahi06RaptorPrecodeLinearCore

open Finset Filter
open scoped BigOperators Topology
open PNP.Luby02SolitonFountainRippleCore

/-! ## Section 1: Belief Propagation on LT Codes and the Necessity of a Precode -/

/-- **Density evolution of belief-propagation decoding of an LT code.** With output degree
generating function `Ω` and reception overhead `c = n / k`, an input symbol has asymptotically
Poisson degree with mean `c · Ω'(1)`, and the `and-or` tree analysis gives the recursion
`y ↦ exp (-c · Ω'(1 - y))` for the fraction `y` of unrecovered input symbols. The argument `dΩ`
is the derivative `Ω'`. -/
noncomputable def ltDEMap (c : ℝ) (dΩ : ℝ → ℝ) (y : ℝ) : ℝ := Real.exp (-(c * dΩ (1 - y)))

/-- The belief-propagation trajectory started from `y₀ = 1` (nothing recovered). -/
noncomputable def ltDEIter (c : ℝ) (dΩ : ℝ → ℝ) (n : ℕ) : ℝ := (ltDEMap c dΩ)^[n] 1

/-- The trajectory follows the density-evolution recursion. -/
theorem ltDEIter_succ (c : ℝ) (dΩ : ℝ → ℝ) (n : ℕ) :
    ltDEIter c dΩ (n + 1) = ltDEMap c dΩ (ltDEIter c dΩ n) :=
  Function.iterate_succ_apply' _ _ _

/-- The unrecovered fraction after a belief-propagation round is always positive. -/
theorem ltDEMap_pos (c : ℝ) (dΩ : ℝ → ℝ) (y : ℝ) : 0 < ltDEMap c dΩ y := Real.exp_pos _

/-- The unrecovered fraction is at most `1` when `Ω' ≥ 0` on `[0, 1]`. -/
theorem ltDEMap_le_one {c : ℝ} (hc : 0 ≤ c) {dΩ : ℝ → ℝ}
    (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ dΩ x) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ltDEMap c dΩ y ≤ 1 := by
  unfold ltDEMap
  rw [Real.exp_le_one_iff]
  have h := hnn (1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  nlinarith

/-- **Residual floor of one round:** since `Ω'` is monotone on `[0, 1]`, a round of belief
propagation leaves at least an `exp (-c · Ω'(1))` fraction unrecovered. -/
theorem ltDEMap_ge_residual {c : ℝ} (hc : 0 ≤ c) {dΩ : ℝ → ℝ}
    (hmono : MonotoneOn dΩ (Set.Icc 0 1)) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (-(c * dΩ 1)) ≤ ltDEMap c dΩ y := by
  unfold ltDEMap
  apply Real.exp_le_exp.mpr
  have h1 : dΩ (1 - y) ≤ dΩ 1 :=
    hmono ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨zero_le_one, le_refl 1⟩ (by linarith [hy.1])
  nlinarith

/-- The trajectory stays in `[0, 1]`. -/
theorem ltDEIter_mem {c : ℝ} (hc : 0 ≤ c) {dΩ : ℝ → ℝ}
    (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ dΩ x) (n : ℕ) : ltDEIter c dΩ n ∈ Set.Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact ⟨zero_le_one, le_refl 1⟩
  | succ n ih =>
    rw [ltDEIter_succ]
    exact ⟨(ltDEMap_pos _ _ _).le, ltDEMap_le_one hc hnn ih⟩

/-- **Necessity of an outer precode:** belief propagation on an LT code whose output distribution
has average degree `Ω'(1)` never drives the unrecovered fraction below the positive constant
`exp (-c · Ω'(1))`, at any round. A constant-average-degree LT code therefore always leaves a
constant fraction of the input symbols unrecovered. -/
theorem lt_bp_residual {c : ℝ} (hc : 0 ≤ c) {dΩ : ℝ → ℝ} (hmono : MonotoneOn dΩ (Set.Icc 0 1))
    (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ dΩ x) (n : ℕ) :
    0 < Real.exp (-(c * dΩ 1)) ∧ Real.exp (-(c * dΩ 1)) ≤ ltDEIter c dΩ (n + 1) := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [ltDEIter_succ]
  exact ltDEMap_ge_residual hc hmono (ltDEIter_mem hc hnn n)

/-- Every fixed point of LT belief propagation in `[0, 1]` is at least `exp (-c · Ω'(1))`. -/
theorem lt_fixed_point_ge_residual {c : ℝ} (hc : 0 ≤ c) {dΩ : ℝ → ℝ}
    (hmono : MonotoneOn dΩ (Set.Icc 0 1)) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hfix : ltDEMap c dΩ y = y) : Real.exp (-(c * dΩ 1)) ≤ y := by
  rw [← hfix]
  exact ltDEMap_ge_residual hc hmono hy

/-- **LT codes need logarithmic degree:** if the residual `exp (-c · a)` of an LT code with
average output degree `a` is at most `1 / k` (less than one unrecovered input symbol), then
`a ≥ ln k / c`. -/
theorem lt_full_recovery_needs_log_degree (k : ℕ) (hk : 1 ≤ k) {c a : ℝ} (hc : 0 < c)
    (hres : Real.exp (-(c * a)) ≤ 1 / (k : ℝ)) : Real.log (k : ℝ) / c ≤ a := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h := Real.log_le_log (Real.exp_pos _) hres
  rw [Real.log_exp, one_div, Real.log_inv] at h
  rw [div_le_iff₀ hc]
  linarith

/-- **Finite-length coverage bounds:** with `n` output symbols of average degree `a ≤ k / 2`, the
probability `(1 - a / k) ^ n` that a fixed input symbol is uncovered satisfies
`exp (-2 a n / k) ≤ (1 - a / k) ^ n ≤ exp (-a n / k)`. -/
theorem uncovered_fraction_bounds (k n : ℕ) (a : ℝ) (hk : 1 ≤ k) (ha0 : 0 ≤ a)
    (ha : 2 * a ≤ (k : ℝ)) :
    Real.exp (-(2 * a * (n : ℝ) / (k : ℝ))) ≤ (1 - a / (k : ℝ)) ^ n ∧
    (1 - a / (k : ℝ)) ^ n ≤ Real.exp (-(a * (n : ℝ) / (k : ℝ))) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hx0 : 0 ≤ a / (k : ℝ) := div_nonneg ha0 hk0.le
  have hx1 : a / (k : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hk0]
    linarith
  constructor
  · have h := pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le_one_sub _ hx0 hx1) n
    rw [← Real.exp_nat_mul] at h
    have he : (n : ℝ) * -(2 * (a / (k : ℝ))) = -(2 * a * (n : ℝ) / (k : ℝ)) := by ring
    rwa [he] at h
  · have h := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg (a / (k : ℝ))) n
    rw [← Real.exp_nat_mul] at h
    have he : (n : ℝ) * -(a / (k : ℝ)) = -(a * (n : ℝ) / (k : ℝ)) := by ring
    rwa [he] at h

/-- **Asymptotic uncovered fraction:** with `n = m · k` output symbols of constant average degree
`a`, the probability that a fixed input symbol is uncovered tends to `exp (-m · a) > 0` as
`k → ∞`. Constant degree therefore leaves a constant fraction of the inputs uncovered. -/
theorem uncovered_fraction_limit (a : ℝ) (m : ℕ) :
    Tendsto (fun k : ℕ => (1 - a / (k : ℝ)) ^ (m * k)) atTop (𝓝 (Real.exp (-((m : ℝ) * a)))) := by
  have h := (Real.tendsto_one_add_div_pow_exp (-a)).pow m
  have he : Real.exp (-((m : ℝ) * a)) = Real.exp (-a) ^ m := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he]
  refine h.congr (fun k => ?_)
  rw [← pow_mul, mul_comm k m]
  congr 1
  ring

/-! ## Section 2: Shokrollahi's Output Distribution `Ω_D` -/

/-- Shokrollahi's parameter `μ = ε / 2 + (ε / 2)²`. -/
noncomputable def raptorMu (ε : ℝ) : ℝ := ε / 2 + (ε / 2) ^ 2

/-- `μ ≥ 0` for `ε ≥ 0`. -/
theorem raptorMu_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ raptorMu ε := by
  unfold raptorMu
  positivity

/-- **Shokrollahi's Raptor output distribution**
`Ω_D(x) = (μ x + x²/(1·2) + x³/(2·3) + ⋯ + x^D/((D-1)·D) + x^(D+1)/D) / (μ + 1)`:
`raptorCoeff ε D d` is the probability of output degree `d`. -/
noncomputable def raptorCoeff (ε : ℝ) (D d : ℕ) : ℝ :=
  if d = 1 then raptorMu ε / (raptorMu ε + 1)
  else if 2 ≤ d ∧ d ≤ D then 1 / (((d : ℝ) - 1) * (d : ℝ) * (raptorMu ε + 1))
  else if d = D + 1 then 1 / ((D : ℝ) * (raptorMu ε + 1))
  else 0

/-- The Raptor output distribution is non-negative. -/
theorem raptorCoeff_nonneg {ε : ℝ} (hε : 0 ≤ ε) (D d : ℕ) : 0 ≤ raptorCoeff ε D d := by
  have hμ := raptorMu_nonneg hε
  unfold raptorCoeff
  split_ifs with h1 h2 h3
  · positivity
  · have hd : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h2.1
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    positivity
  · positivity
  · exact le_refl 0

/-- Telescoping sum `∑_{d=2}^{D} 1 / ((d - 1) d) = 1 - 1 / D` for `D ≥ 1`. -/
theorem sum_inv_pred_mul (D : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Icc 2 D, (1 : ℝ) / (((d : ℝ) - 1) * (d : ℝ)) = 1 - 1 / (D : ℝ) := by
  induction D, hD using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring

/-- **Normalisation:** `Ω_D(1) = 1`, i.e. the Raptor output distribution sums to `1`. -/
theorem raptorCoeff_sum {ε : ℝ} (hε : 0 ≤ ε) (D : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Icc 1 (D + 1), raptorCoeff ε D d = 1 := by
  have hμ := raptorMu_nonneg hε
  have hμ1 : raptorMu ε + 1 ≠ 0 := by linarith
  have hD0 : (D : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  rw [sum_Icc_succ_top (by omega), ← sum_Ioc_add_eq_sum_Icc hD]
  have hIoc : Ioc 1 D = Icc 2 D := by
    ext d
    simp only [mem_Ioc, mem_Icc]
    omega
  have hmid : ∀ d ∈ Icc 2 D, raptorCoeff ε D d =
      (1 / (raptorMu ε + 1)) * ((1 : ℝ) / (((d : ℝ) - 1) * (d : ℝ))) := by
    intro d hd
    obtain ⟨h2, hdD⟩ := mem_Icc.mp hd
    have h1 : ¬ d = 1 := by omega
    have h3 : 2 ≤ d ∧ d ≤ D := ⟨h2, hdD⟩
    simp only [raptorCoeff, h1, h3, and_self, ↓reduceIte]
    rw [one_div, one_div, one_div, ← mul_inv]
    ring_nf
  have hone : raptorCoeff ε D 1 = raptorMu ε / (raptorMu ε + 1) := by
    simp only [raptorCoeff, ↓reduceIte]
  have htop : raptorCoeff ε D (D + 1) = 1 / ((D : ℝ) * (raptorMu ε + 1)) := by
    have h1 : ¬ D + 1 = 1 := by omega
    have h3 : ¬ (2 ≤ D + 1 ∧ D + 1 ≤ D) := by omega
    simp only [raptorCoeff, h1, h3, ↓reduceIte]
  rw [hIoc, sum_congr rfl hmid, ← mul_sum, sum_inv_pred_mul D hD, hone, htop]
  field_simp
  ring

/-- **Derivative of the Raptor output distribution** in closed form:
`Ω_D'(x) = (μ + ∑_{d=1}^{D} x^d / d + x^D) / (μ + 1)`. Its value at `x = 1` is the average output
degree. -/
noncomputable def raptorDeriv (ε : ℝ) (D : ℕ) (x : ℝ) : ℝ :=
  (raptorMu ε + ∑ i ∈ range D, x ^ (i + 1) / ((i : ℝ) + 1) + x ^ D) / (raptorMu ε + 1)

/-- Reindexing `∑_{d=2}^{m+1} x^(d-1) / (d - 1) = ∑_{i=0}^{m-1} x^(i+1) / (i + 1)`. -/
theorem sum_pow_div_pred_reindex (m : ℕ) (x : ℝ) :
    ∑ d ∈ Icc 2 (m + 1), x ^ (d - 1) / ((d : ℝ) - 1) =
      ∑ i ∈ range m, x ^ (i + 1) / ((i : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]
    congr 1
    have e : n + 1 + 1 - 1 = n + 1 := by omega
    rw [e]
    push_cast
    congr 1
    ring

/-- **`raptorDeriv` is the formal derivative of `Ω_D`:**
`∑_{d=1}^{D+1} d · Ω_d · x^(d-1) = (μ + ∑_{d=1}^{D} x^d / d + x^D) / (μ + 1)`. -/
theorem raptorDeriv_eq_formal {ε : ℝ} (hε : 0 ≤ ε) (D : ℕ) (hD : 1 ≤ D) (x : ℝ) :
    ∑ d ∈ Icc 1 (D + 1), (d : ℝ) * raptorCoeff ε D d * x ^ (d - 1) = raptorDeriv ε D x := by
  have hμ := raptorMu_nonneg hε
  have hμ1 : raptorMu ε + 1 ≠ 0 := by linarith
  obtain ⟨m, rfl⟩ : ∃ m, D = m + 1 := ⟨D - 1, by omega⟩
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [sum_Icc_succ_top (by omega), ← sum_Ioc_add_eq_sum_Icc (by omega : 1 ≤ m + 1)]
  have hIoc : Ioc 1 (m + 1) = Icc 2 (m + 1) := by
    ext d
    simp only [mem_Ioc, mem_Icc]
    omega
  have hmid : ∀ d ∈ Icc 2 (m + 1), (d : ℝ) * raptorCoeff ε (m + 1) d * x ^ (d - 1) =
      (1 / (raptorMu ε + 1)) * (x ^ (d - 1) / ((d : ℝ) - 1)) := by
    intro d hd
    obtain ⟨h2, hdD⟩ := mem_Icc.mp hd
    have h1 : ¬ d = 1 := by omega
    have h3 : 2 ≤ d ∧ d ≤ m + 1 := ⟨h2, hdD⟩
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h2
    have hd0 : (d : ℝ) ≠ 0 := by linarith
    have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
    simp only [raptorCoeff, h1, h3, and_self, ↓reduceIte]
    field_simp
  have hone : raptorCoeff ε (m + 1) 1 = raptorMu ε / (raptorMu ε + 1) := by
    simp only [raptorCoeff, ↓reduceIte]
  have htop : raptorCoeff ε (m + 1) (m + 1 + 1) = 1 / (((m + 1 : ℕ) : ℝ) * (raptorMu ε + 1)) := by
    have h1 : ¬ m + 1 + 1 = 1 := by omega
    have h3 : ¬ (2 ≤ m + 1 + 1 ∧ m + 1 + 1 ≤ m + 1) := by omega
    simp only [raptorCoeff, h1, h3, ↓reduceIte]
  rw [hIoc, sum_congr rfl hmid, ← mul_sum, sum_pow_div_pred_reindex, hone, htop]
  unfold raptorDeriv
  rw [sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.cast_one]
  push_cast
  field_simp
  ring

/-- **Average output degree:** `Ω_D'(1) = (μ + H_D + 1) / (μ + 1)`. -/
theorem raptorDeriv_one (ε : ℝ) (D : ℕ) :
    raptorDeriv ε D 1 = (raptorMu ε + ((harmonic D : ℚ) : ℝ) + 1) / (raptorMu ε + 1) := by
  unfold raptorDeriv
  rw [harmonic_cast_eq]
  simp only [one_pow]

/-- **Constant average degree `O(log (1 / ε))`:** `Ω_D'(1) ≤ H_D + 1 ≤ 2 + ln D`, independently of
the number `k` of input symbols. For `D = ⌈4 (1 + ε) / ε⌉` this is `O(log (1 / ε))`. -/
theorem raptor_avg_degree_le {ε : ℝ} (hε : 0 ≤ ε) (D : ℕ) :
    raptorDeriv ε D 1 ≤ 2 + Real.log (D : ℝ) := by
  have hμ := raptorMu_nonneg hε
  have hH := harmonic_nonneg' D
  have hlog := harmonic_le_one_add_log D
  rw [raptorDeriv_one, div_le_iff₀ (by linarith)]
  nlinarith

/-- `Ω_D'` is non-negative on `x ≥ 0`. -/
theorem raptorDeriv_nonneg {ε : ℝ} (hε : 0 ≤ ε) (D : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ raptorDeriv ε D x := by
  have hμ := raptorMu_nonneg hε
  unfold raptorDeriv
  have hs : 0 ≤ ∑ i ∈ range D, x ^ (i + 1) / ((i : ℝ) + 1) :=
    sum_nonneg (fun i _ => by positivity)
  positivity

/-- `Ω_D'` is monotone on `[0, 1]`. -/
theorem raptorDeriv_monotoneOn {ε : ℝ} (hε : 0 ≤ ε) (D : ℕ) :
    MonotoneOn (raptorDeriv ε D) (Set.Icc 0 1) := by
  have hμ := raptorMu_nonneg hε
  intro x hx y _ hxy
  unfold raptorDeriv
  apply div_le_div_of_nonneg_right _ (by linarith)
  have hs : ∑ i ∈ range D, x ^ (i + 1) / ((i : ℝ) + 1) ≤
      ∑ i ∈ range D, y ^ (i + 1) / ((i : ℝ) + 1) :=
    sum_le_sum (fun i _ =>
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hxy _) (by positivity))
  have hp : x ^ D ≤ y ^ D := pow_le_pow_left₀ hx.1 hxy D
  linarith

/-- `Ω_D'` is continuous. -/
theorem raptorDeriv_continuous (ε : ℝ) (D : ℕ) : Continuous (raptorDeriv ε D) := by
  unfold raptorDeriv
  fun_prop

/-! ## Section 3: Shokrollahi's Progress Inequality -/

/-- **Tail of the logarithm series:** for `0 ≤ x < 1`,
`-ln (1 - x) - ∑_{d=1}^{D} x^d / d ≤ x^(D+1) / ((D + 1) (1 - x))`. -/
theorem log_series_tail_le (D : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    -Real.log (1 - x) - ∑ i ∈ range D, x ^ (i + 1) / ((i : ℝ) + 1) ≤
      x ^ (D + 1) / (((D : ℝ) + 1) * (1 - x)) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by
    rw [abs_of_nonneg h0]
    exact h1)
  have htail := (hasSum_nat_add_iff' D).mpr hs
  have hgeo : HasSum (fun n : ℕ => x ^ (D + 1) / ((D : ℝ) + 1) * x ^ n)
      (x ^ (D + 1) / ((D : ℝ) + 1) * (1 - x)⁻¹) :=
    (hasSum_geometric_of_lt_one h0 h1).mul_left _
  have hle := hasSum_le (fun n => ?_) htail hgeo
  · have hx1 : (0 : ℝ) < 1 - x := by linarith
    have hD1 : (0 : ℝ) < (D : ℝ) + 1 := by positivity
    calc -Real.log (1 - x) - ∑ i ∈ range D, x ^ (i + 1) / ((i : ℝ) + 1)
        ≤ x ^ (D + 1) / ((D : ℝ) + 1) * (1 - x)⁻¹ := hle
      _ = x ^ (D + 1) / (((D : ℝ) + 1) * (1 - x)) := by
          field_simp
  · have hden : ((D : ℝ) + 1) ≤ ((n + D : ℕ) : ℝ) + 1 := by
      push_cast
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
    calc x ^ (n + D + 1) / (((n + D : ℕ) : ℝ) + 1)
        ≤ x ^ (n + D + 1) / ((D : ℝ) + 1) :=
          div_le_div_of_nonneg_left (pow_nonneg h0 _) (by positivity) hden
      _ = x ^ (D + 1) / ((D : ℝ) + 1) * x ^ n := by ring

/-- **Truncated series plus one correction term dominates the logarithm:** if `(D + 1) δ ≥ 1`
and `0 ≤ x ≤ 1 - δ`, then `-ln (1 - x) ≤ ∑_{d=1}^{D} x^d / d + x^D`. This is why the distribution
`Ω_D` carries the extra mass `x^(D+1) / D`. -/
theorem neg_log_le_partial_add_pow (D : ℕ) {x δ : ℝ} (hδ : 0 < δ) (hD : 1 ≤ ((D : ℝ) + 1) * δ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 - δ) :
    -Real.log (1 - x) ≤ ∑ i ∈ range D, x ^ (i + 1) / ((i : ℝ) + 1) + x ^ D := by
  have hlt : x < 1 := by linarith
  have htail := log_series_tail_le D hx0 hlt
  have hD1 : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hden : (1 : ℝ) ≤ ((D : ℝ) + 1) * (1 - x) := by nlinarith
  have hpow : 0 ≤ x ^ D := pow_nonneg hx0 D
  have hbound : x ^ (D + 1) / (((D : ℝ) + 1) * (1 - x)) ≤ x ^ D := by
    rw [div_le_iff₀ (by linarith), pow_succ]
    nlinarith
  linarith

/-- **Shokrollahi's progress inequality (analytic core of the inner-code analysis):** let `ε > 0`,
`δ = (ε / 4) / (1 + ε)`, and `D + 1 ≥ 4 (1 + ε) / ε = 1 / δ`. Then for every `x ∈ [0, 1 - δ]`,
`exp (-(1 + ε / 2) · Ω_D'(x)) < 1 - x`. Hence belief propagation on `(1 + ε / 2) n` output
symbols makes strict progress as long as more than a `δ` fraction of the `n` intermediate symbols
is unrecovered. -/
theorem raptor_progress {ε : ℝ} (hε : 0 < ε) (D : ℕ) (hD : 4 * (1 + ε) / ε ≤ (D : ℝ) + 1) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 - ε / (4 * (1 + ε))) :
    Real.exp (-((1 + ε / 2) * raptorDeriv ε D x)) < 1 - x := by
  have hδ : 0 < ε / (4 * (1 + ε)) := by positivity
  have hDδ : 1 ≤ ((D : ℝ) + 1) * (ε / (4 * (1 + ε))) := by
    have h := mul_le_mul_of_nonneg_right hD hδ.le
    have he : 4 * (1 + ε) / ε * (ε / (4 * (1 + ε))) = 1 := by
      field_simp
    linarith
  have hB := neg_log_le_partial_add_pow D hδ hDδ hx0 hx1
  have h1x : 0 < 1 - x := by linarith
  have hL0 : 0 ≤ -Real.log (1 - x) := by
    have := Real.log_nonpos h1x.le (by linarith)
    linarith
  have hLle : -Real.log (1 - x) ≤ 3 + 1 / ε := by
    have h1 : Real.log (ε / (4 * (1 + ε))) ≤ Real.log (1 - x) := Real.log_le_log hδ (by linarith)
    have h2 : -Real.log (ε / (4 * (1 + ε))) = Real.log 4 + Real.log (1 + 1 / ε) := by
      have he : (ε / (4 * (1 + ε)))⁻¹ = 4 * (1 + 1 / ε) := by
        field_simp
        ring
      rw [← Real.log_inv, he, Real.log_mul (by norm_num) (by positivity)]
    have h3 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    have h4 : Real.log (1 + 1 / ε) ≤ 1 / ε := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ε by positivity)
      linarith
    linarith
  have hμ : raptorMu ε = ε / 2 * (1 + ε / 2) := by
    unfold raptorMu
    ring
  have hμ0 : 0 < raptorMu ε := by
    rw [hμ]
    positivity
  have hkey : -Real.log (1 - x) < (1 + ε / 2) * raptorDeriv ε D x := by
    have hlow : (raptorMu ε + -Real.log (1 - x)) / (raptorMu ε + 1) ≤ raptorDeriv ε D x := by
      unfold raptorDeriv
      apply div_le_div_of_nonneg_right _ (by linarith)
      linarith
    have hstrict : -Real.log (1 - x) <
        (1 + ε / 2) * ((raptorMu ε + -Real.log (1 - x)) / (raptorMu ε + 1)) := by
      rw [← mul_div_assoc, lt_div_iff₀ (by linarith)]
      have hεL : ε / 2 * -Real.log (1 - x) ≤ ε / 2 * (3 + 1 / ε) :=
        mul_le_mul_of_nonneg_left hLle (by positivity)
      have he : ε / 2 * (3 + 1 / ε) = 3 * ε / 2 + 1 / 2 := by
        field_simp
      rw [hμ]
      nlinarith [sq_nonneg (ε - 1), mul_nonneg hε.le hL0]
    exact lt_of_lt_of_le hstrict (mul_le_mul_of_nonneg_left hlow (by positivity))
  calc Real.exp (-((1 + ε / 2) * raptorDeriv ε D x))
      < Real.exp (Real.log (1 - x)) := Real.exp_lt_exp.mpr (by linarith)
    _ = 1 - x := Real.exp_log h1x

/-! ## Section 4: The Inner LT Code Reaches the Precode's Erasure Budget, but Never Zero -/

/-- The belief-propagation trajectory of the Raptor inner LT code: overhead `1 + ε / 2` relative
to the intermediate block, output distribution `Ω_D`, started from `y₀ = 1`. -/
noncomputable def raptorIter (ε : ℝ) (D : ℕ) (n : ℕ) : ℝ :=
  ltDEIter (1 + ε / 2) (raptorDeriv ε D) n

/-- **The inner LT code recovers all but a `δ` fraction:** for `ε > 0`, `δ = (ε / 4) / (1 + ε)`,
and `D + 1 ≥ 4 (1 + ε) / ε`, the unrecovered fraction of intermediate symbols drops below `δ`
after finitely many belief-propagation rounds. -/
theorem raptor_inner_reaches_delta {ε : ℝ} (hε : 0 < ε) (D : ℕ)
    (hD : 4 * (1 + ε) / ε ≤ (D : ℝ) + 1) : ∃ n, raptorIter ε D n < ε / (4 * (1 + ε)) := by
  have hδ : 0 < ε / (4 * (1 + ε)) := by positivity
  have hδ1 : ε / (4 * (1 + ε)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hc : (0 : ℝ) ≤ 1 + ε / 2 := by positivity
  have hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ raptorDeriv ε D x :=
    fun x hx => raptorDeriv_nonneg hε.le D hx.1
  have hprog : ∀ y ∈ Set.Icc (ε / (4 * (1 + ε))) 1,
      ltDEMap (1 + ε / 2) (raptorDeriv ε D) y < y := by
    intro y hy
    have h := raptor_progress hε D hD (x := 1 - y) (by linarith [hy.2]) (by linarith [hy.1])
    have he : 1 - (1 - y) = y := by ring
    rw [he] at h
    exact h
  have hcont : Continuous (fun y : ℝ => y - ltDEMap (1 + ε / 2) (raptorDeriv ε D) y) := by
    unfold ltDEMap
    have := raptorDeriv_continuous ε D
    fun_prop
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_Icc : IsCompact (Set.Icc (ε / (4 * (1 + ε))) 1)).exists_isMinOn
    (Set.nonempty_Icc.mpr hδ1) hcont.continuousOn
  have hη : 0 < y₀ - ltDEMap (1 + ε / 2) (raptorDeriv ε D) y₀ := by linarith [hprog y₀ hy₀]
  by_contra hall
  push Not at hall
  have hdec : ∀ n : ℕ, raptorIter ε D n ≤
      1 - (n : ℝ) * (y₀ - ltDEMap (1 + ε / 2) (raptorDeriv ε D) y₀) := by
    intro n
    induction n with
    | zero =>
      simp [raptorIter, ltDEIter]
    | succ n ih =>
      have hmem : raptorIter ε D n ∈ Set.Icc (ε / (4 * (1 + ε))) 1 :=
        ⟨hall n, (ltDEIter_mem hc hnn n).2⟩
      have hstep : y₀ - ltDEMap (1 + ε / 2) (raptorDeriv ε D) y₀ ≤
          raptorIter ε D n - ltDEMap (1 + ε / 2) (raptorDeriv ε D) (raptorIter ε D n) :=
        hmin hmem
      have hsucc : raptorIter ε D (n + 1) =
          ltDEMap (1 + ε / 2) (raptorDeriv ε D) (raptorIter ε D n) := ltDEIter_succ _ _ n
      rw [hsucc]
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (y₀ - ltDEMap (1 + ε / 2) (raptorDeriv ε D) y₀))
  have hn' : 1 < (n : ℝ) * (y₀ - ltDEMap (1 + ε / 2) (raptorDeriv ε D) y₀) := by
    rwa [div_lt_iff₀ hη] at hn
  linarith [hdec n, hall n]

/-- **Belief propagation alone never finishes:** at every round the inner LT code leaves at least
the positive fraction `exp (-(1 + ε / 2) (2 + ln D))` of the intermediate symbols unrecovered.
This residual depends only on `ε` (through `D`), not on the block length, so the outer precode is
necessary. -/
theorem raptor_bp_alone_insufficient {ε : ℝ} (hε : 0 ≤ ε) (D : ℕ) (n : ℕ) :
    0 < Real.exp (-((1 + ε / 2) * (2 + Real.log (D : ℝ)))) ∧
    Real.exp (-((1 + ε / 2) * (2 + Real.log (D : ℝ)))) ≤ raptorIter ε D (n + 1) := by
  have hc : (0 : ℝ) ≤ 1 + ε / 2 := by positivity
  have hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ raptorDeriv ε D x :=
    fun x hx => raptorDeriv_nonneg hε D hx.1
  refine ⟨Real.exp_pos _, ?_⟩
  have h := (lt_bp_residual hc (raptorDeriv_monotoneOn hε D) hnn n).2
  refine le_trans (Real.exp_le_exp.mpr ?_) h
  have hdeg := raptor_avg_degree_le hε D
  nlinarith

/-- **Residual at the full overhead `1 + ε`:** even if all `(1 + ε) n` output symbols were fed to
belief propagation on the LT code alone, at least an `exp (-(1 + ε) · Ω_D'(1)) > 0` fraction of the
symbols would stay unrecovered at every round. -/
theorem raptor_residual_full_overhead {ε : ℝ} (hε : 0 ≤ ε) (D n : ℕ) :
    0 < Real.exp (-((1 + ε) * raptorDeriv ε D 1)) ∧
    Real.exp (-((1 + ε) * raptorDeriv ε D 1)) ≤ ltDEIter (1 + ε) (raptorDeriv ε D) (n + 1) :=
  lt_bp_residual (by positivity) (raptorDeriv_monotoneOn hε D)
    (fun x hx => raptorDeriv_nonneg hε D hx.1) n

/-! ## Section 5: Erasure-Correcting Precodes and Two-Stage Decoding -/

/-- A block code `C` has **minimum distance at least `d`** when distinct codewords differ in at
least `d` coordinates. -/
def HasMinDist {n : ℕ} {α : Type*} [DecidableEq α] (C : Set (Fin n → α)) (d : ℕ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y

/-- **Erasure correction below the minimum distance:** two codewords of a code with minimum
distance at least `d` that agree outside an erasure set of fewer than `d` coordinates are
equal. -/
theorem erasure_unique_decoding {n : ℕ} {α : Type*} [DecidableEq α] (C : Set (Fin n → α)) (d : ℕ)
    (hC : HasMinDist C d) (E : Finset (Fin n)) (hE : E.card < d) {x y : Fin n → α} (hx : x ∈ C)
    (hy : y ∈ C) (hagree : ∀ i, i ∉ E → x i = y i) : x = y := by
  by_contra hne
  have h1 := hC x hx y hy hne
  have h2 : hammingDist x y ≤ E.card := by
    unfold hammingDist
    apply card_le_card
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    by_contra hiE
    exact hi (hagree i hiE)
  omega

/-- **Two-stage Raptor decoding:** let the intermediate block be a codeword of a precode with
minimum distance at least `d`, and let the inner LT peeling decoder recover all but fewer than `d`
intermediate symbols. Then the received encoding determines the intermediate block uniquely,
even when the inner LT code alone is not uniquely decodable. -/
theorem raptor_two_stage_unique {n : ℕ} (C : Set (Fin n → ZMod 2)) (d : ℕ) (hC : HasMinDist C d)
    (syms : List (Finset (Fin n))) (r : ℕ) (hE : (univ \ peel syms r).card < d)
    {x y : Fin n → ZMod 2} (hx : x ∈ C) (hy : y ∈ C) (henc : ltEncode syms x = ltEncode syms y) :
    x = y := by
  apply erasure_unique_decoding C d hC (univ \ peel syms r) hE hx hy
  intro i hi
  have hmem : i ∈ peel syms r := by
    by_contra hnot
    exact hi (mem_sdiff.mpr ⟨mem_univ i, hnot⟩)
  exact peel_sound syms x y henc r i hmem

/-- The single-parity-check precode on four intermediate symbols. -/
def parityCode4 : Set (Fin 4 → ZMod 2) := {x | x 0 + x 1 + x 2 + x 3 = 0}

/-- The single-parity-check code has minimum distance `2`, so it corrects one erasure. -/
theorem parityCode4_minDist : HasMinDist parityCode4 2 := by
  have h : ∀ x y : Fin 4 → ZMod 2, x 0 + x 1 + x 2 + x 3 = 0 → y 0 + y 1 + y 2 + y 3 = 0 →
      x ≠ y → 2 ≤ hammingDist x y := by decide +kernel
  intro x hx y hy hne
  exact h x y hx hy hne

/-- A toy inner LT code on four intermediate symbols that never covers symbol `3`. -/
def raptorToySyms : List (Finset (Fin 4)) := [{0}, {0, 1}, {1, 2}]

/-- **A complete toy Raptor code:** the inner LT code `raptorToySyms` recovers intermediate
symbols `0, 1, 2` by peeling and leaves symbol `3` uncovered, so it is *not* uniquely decodable
on its own; restricted to codewords of the single-parity-check precode, the same encoding is
uniquely decodable. -/
theorem raptor_toy_witness :
    peel raptorToySyms 4 = {0, 1, 2} ∧
    ¬ Function.Injective (ltEncode raptorToySyms) ∧
    (∀ x ∈ parityCode4, ∀ y ∈ parityCode4,
      ltEncode raptorToySyms x = ltEncode raptorToySyms y → x = y) := by
  have hpeel : peel raptorToySyms 4 = {0, 1, 2} := by decide
  refine ⟨hpeel, ?_, ?_⟩
  · apply ltEncode_not_injective_of_uncovered raptorToySyms 3
    unfold Covered
    decide
  · intro x hx y hy henc
    apply raptor_two_stage_unique parityCode4 2 parityCode4_minDist raptorToySyms 4 _ hx hy henc
    rw [hpeel]
    decide

/-! ## Section 6: Rate, Overhead, and Linear-Time Accounting -/

/-- **Overhead accounting:** with precode rate `R = (1 + ε / 2) / (1 + ε)`, collecting
`(1 + ε / 2) · n` output symbols for an intermediate block of length `n = k / R` amounts to
`(1 + ε) · k` output symbols, and the precode has to correct a `δ = (1 - R) / 2 =
(ε / 4) / (1 + ε)` fraction of erasures. -/
theorem raptor_overhead_accounting {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    (1 + ε / 2) * (k / ((1 + ε / 2) / (1 + ε))) = (1 + ε) * k ∧
    (1 - (1 + ε / 2) / (1 + ε)) / 2 = ε / (4 * (1 + ε)) := by
  constructor
  · field_simp
  · field_simp
    ring

/-- **Linear-time encoding and decoding:** the inner LT code of a Raptor code with overhead
`1 + ε` has at most `(1 + ε) (2 + ln D) · k` edges for `k` input symbols: linear in `k` with a
constant `O(log (1 / ε))`. -/
theorem raptor_edges_linear {ε : ℝ} (hε : 0 ≤ ε) (D : ℕ) (k : ℝ) (hk : 0 ≤ k) :
    (1 + ε) * k * raptorDeriv ε D 1 ≤ (1 + ε) * (2 + Real.log (D : ℝ)) * k := by
  have h := raptor_avg_degree_le hε D
  have h2 : 0 ≤ (1 + ε) * k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h h2]

/-- **Raptor codes beat every LT code for large blocks:** an LT code whose coverage failure
probability is at most `k ^ (-c)` needs at least `(c / 2) · k · ln k` edges
(`lt_coverage_edge_lower_bound`), whereas the Raptor inner code uses at most
`(1 + ε) (2 + ln D) · k`. As soon as `ln k > (2 / c) (1 + ε) (2 + ln D)`, the Raptor edge count is
strictly smaller. -/
theorem raptor_beats_lt {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 < c) (D k : ℕ) (hk : 1 ≤ k)
    (hlarge : 2 / c * ((1 + ε) * (2 + Real.log (D : ℝ))) < Real.log (k : ℝ)) :
    (1 + ε) * (k : ℝ) * raptorDeriv ε D 1 < c / 2 * (k : ℝ) * Real.log (k : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 := raptor_edges_linear hε D (k : ℝ) hk0.le
  have h2 : (1 + ε) * (2 + Real.log (D : ℝ)) < c / 2 * Real.log (k : ℝ) := by
    have h := mul_lt_mul_of_pos_left hlarge (show (0 : ℝ) < c / 2 by positivity)
    have he : c / 2 * (2 / c * ((1 + ε) * (2 + Real.log (D : ℝ)))) =
        (1 + ε) * (2 + Real.log (D : ℝ)) := by
      field_simp
    linarith
  have h3 := mul_lt_mul_of_pos_right h2 hk0
  linarith

/-! ## Section 7: A Concrete Raptor Parameter Set -/

/-- The harmonic number `H_24` as an exact rational. -/
theorem harmonic_24 : harmonic 24 = 1347822955 / 356948592 := by
  norm_num [harmonic, Finset.sum_range_succ]

/-- **Concrete witness at `ε = 1 / 5`, `D = 24`:**
1. `D + 1 = 25 ≥ 4 (1 + ε) / ε = 24`, so the progress inequality applies with `δ = 1 / 24`;
2. the average output degree satisfies `4.40 < Ω_D'(1) < 4.41`, independently of `k`;
3. belief propagation alone leaves more than a `1 / 150` fraction unrecovered at overhead
   `1 + ε / 2`, `exp (-(1 + ε / 2) · Ω_D'(1)) > 1 / 150`, and more than a `1 / 240` fraction even
   at the full overhead `1 + ε`, `exp (-(1 + ε) · Ω_D'(1)) > 1 / 240`. -/
theorem raptor_witness_eps_fifth :
    (4 * (1 + (1 / 5 : ℝ)) / (1 / 5) ≤ ((24 : ℕ) : ℝ) + 1 ∧ (1 / 5 : ℝ) / (4 * (1 + 1 / 5)) = 1 / 24) ∧
    ((22 / 5 : ℝ) < raptorDeriv (1 / 5) 24 1 ∧ raptorDeriv (1 / 5) 24 1 < 441 / 100) ∧
    (1 / 150 : ℝ) < Real.exp (-((1 + (1 / 5 : ℝ) / 2) * raptorDeriv (1 / 5) 24 1)) ∧
    (1 / 240 : ℝ) < Real.exp (-((1 + (1 / 5 : ℝ)) * raptorDeriv (1 / 5) 24 1)) := by
  have hval : raptorDeriv (1 / 5) 24 1 = (11 / 100 + 1347822955 / 356948592 + 1) / (11 / 100 + 1) := by
    rw [raptorDeriv_one, harmonic_24]
    unfold raptorMu
    norm_num
  have hlt : raptorDeriv (1 / 5) 24 1 < 441 / 100 := by
    rw [hval]
    norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by rw [hval]; norm_num, hlt⟩, ?_, ?_⟩
  · have he5 : Real.exp 5 < 150 := by
      have h := Real.exp_one_lt_d9
      have h5 : Real.exp 1 ^ 5 < (2.7182818286 : ℝ) ^ 5 :=
        pow_lt_pow_left₀ h (Real.exp_pos 1).le (by norm_num)
      rw [Real.exp_one_pow] at h5
      have hnum : (2.7182818286 : ℝ) ^ 5 < 150 := by norm_num
      exact_mod_cast h5.trans hnum
    have hexp : Real.exp (-5) ≤
        Real.exp (-((1 + (1 / 5 : ℝ) / 2) * raptorDeriv (1 / 5) 24 1)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have h150 : (1 / 150 : ℝ) < Real.exp (-5) := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (Real.exp_pos 5) he5
    linarith
  · have he6 : Real.exp 6 < 404 := by
      have h := Real.exp_one_lt_d9
      have h6 : Real.exp 1 ^ 6 < (2.7182818286 : ℝ) ^ 6 :=
        pow_lt_pow_left₀ h (Real.exp_pos 1).le (by norm_num)
      rw [Real.exp_one_pow] at h6
      have hnum : (2.7182818286 : ℝ) ^ 6 < 404 := by norm_num
      exact_mod_cast h6.trans hnum
    have h404 : (1 / 404 : ℝ) < Real.exp (-6) := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (Real.exp_pos 6) he6
    have hshift : Real.exp (-6) * Real.exp (177 / 250) ≤
        Real.exp (-((1 + (1 / 5 : ℝ)) * raptorDeriv (1 / 5) 24 1)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hlin : (427 / 250 : ℝ) ≤ Real.exp (177 / 250) := by
      have h := Real.add_one_le_exp (177 / 250 : ℝ)
      linarith
    have hpos : (0 : ℝ) < Real.exp (-6) := Real.exp_pos _
    nlinarith

/-! ## Section 8: Shokrollahi's Parameter Choice and the Raptor Code Theorem -/

/-- Shokrollahi's maximum-degree parameter `D = ⌈4 (1 + ε) / ε⌉`. -/
noncomputable def raptorD (ε : ℝ) : ℕ := Nat.ceil (4 * (1 + ε) / ε)

/-- The parameter `D = ⌈4 (1 + ε) / ε⌉` satisfies the hypothesis of the progress inequality and
is `O(1 / ε)`: `4 (1 + ε) / ε ≤ D + 1` and `4 < D ≤ 5 + 4 / ε`. -/
theorem raptorD_spec {ε : ℝ} (hε : 0 < ε) :
    4 * (1 + ε) / ε ≤ (raptorD ε : ℝ) + 1 ∧ (4 : ℝ) < (raptorD ε : ℝ) ∧
    (raptorD ε : ℝ) ≤ 5 + 4 / ε := by
  have h1 := Nat.le_ceil (4 * (1 + ε) / ε)
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ 4 * (1 + ε) / ε by positivity)
  have he : 4 * (1 + ε) / ε = 4 + 4 / ε := by
    field_simp
    ring
  have hpos : 0 < 4 / ε := by positivity
  unfold raptorD
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Constant average degree `O(log (1 / ε))`:** with `D = ⌈4 (1 + ε) / ε⌉` the average output
degree of the Raptor inner code is at most `2 + ln (5 + 4 / ε)`, for every block length. -/
theorem raptor_constant_degree {ε : ℝ} (hε : 0 < ε) :
    raptorDeriv ε (raptorD ε) 1 ≤ 2 + Real.log (5 + 4 / ε) := by
  have hspec := raptorD_spec hε
  have h := raptor_avg_degree_le hε.le (raptorD ε)
  have hlog : Real.log (raptorD ε : ℝ) ≤ Real.log (5 + 4 / ε) :=
    Real.log_le_log (by linarith [hspec.2.1]) hspec.2.2
  linarith

/-- **The Raptor code theorem (density-evolution form):** for every `ε > 0`, with
`D = ⌈4 (1 + ε) / ε⌉`, `δ = (ε / 4) / (1 + ε)`, and a precode of rate `R = (1 + ε / 2) / (1 + ε)`:
1. the inner LT code has constant average degree at most `2 + ln (5 + 4 / ε)`;
2. belief propagation on `(1 + ε / 2) n` output symbols recovers all but a `δ` fraction of the
   `n` intermediate symbols;
3. belief propagation alone never recovers everything: the unrecovered fraction stays above the
   positive constant `exp (-(1 + ε / 2) (2 + ln D))`, so a precode correcting a `δ` fraction of
   erasures is necessary and sufficient;
4. the total reception overhead is exactly `1 + ε`: `(1 + ε / 2) · (k / R) = (1 + ε) k`, with
   `δ = (1 - R) / 2`. -/
theorem raptor_code_theorem {ε : ℝ} (hε : 0 < ε) :
    raptorDeriv ε (raptorD ε) 1 ≤ 2 + Real.log (5 + 4 / ε) ∧
    (∃ n, raptorIter ε (raptorD ε) n < ε / (4 * (1 + ε))) ∧
    (∀ n, 0 < Real.exp (-((1 + ε / 2) * (2 + Real.log (raptorD ε : ℝ)))) ∧
      Real.exp (-((1 + ε / 2) * (2 + Real.log (raptorD ε : ℝ)))) ≤ raptorIter ε (raptorD ε) (n + 1)) ∧
    ((∀ k : ℝ, (1 + ε / 2) * (k / ((1 + ε / 2) / (1 + ε))) = (1 + ε) * k) ∧
      (1 - (1 + ε / 2) / (1 + ε)) / 2 = ε / (4 * (1 + ε))) :=
  ⟨raptor_constant_degree hε,
   raptor_inner_reaches_delta hε (raptorD ε) (raptorD_spec hε).1,
   fun n => raptor_bp_alone_insufficient hε.le (raptorD ε) n,
   fun k => (raptor_overhead_accounting hε k).1, (raptor_overhead_accounting hε 0).2⟩

end PNP.Shokrollahi06RaptorPrecodeLinearCore
