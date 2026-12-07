/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.UpperLower.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Sample-Path Conservation (`Brumelle '71`, `Heyman–Stidham '80`) & `Denning–Buzen '78`

This module formalizes continuous-time sample-path conservation laws (`H = λ G`), remaining work
in system (`Brumelle '71`), and operational queueing-network bottleneck laws (`Denning–Buzen '78`),
together with continuous-time context for `Little '61` and `Stidham '74`:

1. **Continuous-Time `Heyman–Stidham '80` (`H = λ G`) & `Stidham '74` Boundary Traps (`Section 1`):**
   - Daniel P. Heyman and Shaler Stidham Jr. (1980), *"The Relation between Customer and Time
     Averages in Queues"*, *Operations Research* 28(4):983–994, `doi:10.1287/opre.28.4.983`:
     formalizes continuous-time arrival streams `a : ℕ → ℝ`, nonnegative integrable cost densities
     `f_k : ℝ → ℝ` supported on càdlàg windows `[a_k, a_k + w_k)`, finite-horizon Lebesgue-integral
     bracketing, and the continuous time-average theorem
     `(1 / T) ∫ t in 0..T, H(t) dt → λ G` (`heyman_stidham80_continuous_H_eq_lambda_G`).
   - Shaler Stidham Jr. (1974), *"A Last Word on `L = λ W`"*, *Operations Research* 22(2):417–421,
     `doi:10.1287/opre.22.2.417`, and John D. C. Little (1961), *"A Proof for the Queuing Formula:
     `L = λ W`"*, *Operations Research* 9(3):383–387, `doi:10.1287/opre.9.3.383`: proves continuous
     `L = λ W` (`stidham74_continuous_L_eq_lambda_W`), shows `λ > 0` plus Cesàro `W_k` convergence
     forces `w_k / a_k → 0` (`stidham74_positive_rate_forces_wk_div_ak_zero`), and constructs explicit
     continuous-time `w_k / a_k ↛ 0` counterexamples breaking `L = λ W` (`λ = 0` tiling `[1, ∞)`)
     and `H = λ G` (`λ = 1, G = 1`, `H_bar = 1/3 ≠ 1`).
2. **Continuous-Time `Brumelle '71` Remaining Work in System (`Section 2`):**
   - Shelby L. Brumelle (1971), *"On the relation between customer and time averages in queues"*,
     *Journal of Applied Probability* 8(3):508–520, `doi:10.2307/3212174`: models remaining
     **work in system** `V(t)` (both queue work `s_k` on `[a_k, a_k + w_q,k)` and remaining in-service
     work `(a_k + w_q,k + s_k) - t` on `[a_k + w_q,k, a_k + w_q,k + s_k)`), proving exact customer
     Lebesgue integral `∫ sysWork_k = s_k w_q,k + s_k^2 / 2`, the continuous work-in-system limit
     `(1 / T) ∫_0^T V(t) dt → λ E[S W_q + S^2 / 2]`, equality with `G/G/1` virtual waiting time,
     strict separation from queue-only work in `G/G/c` (`c ≥ 2`), and the concrete covariance
     separation **`E[V] = 23/16 ≠ naive 2` via `λ Cov(S, W_q) = -9/16`** verified both algebraically
     and as a genuine continuous-time Lebesgue-integral sample-path limit.
3. **`Denning–Buzen '78` Operational Laws & Interactive Bottlenecks (`Section 3`):**
   - Peter J. Denning and Jeffrey P. Buzen (1978), *"The Operational Analysis of Queueing Network
     Models"*, *ACM Computing Surveys* 10(3):225–261, `doi:10.1145/356733.356735`: proves the
     Utilization Law (`U_i = X_i S_i = X_0 D_i`), Forced Flow Law (`X_i = V_i X_0`), Interactive
     Response Time Law (`R = N / X_0 - Z`), asymptotic bottleneck bounds
     (`X_0 ≤ min (1 / D_max) (N / (D_total + Z))`, `R ≥ max D_total (N D_max - Z)`),
     non-flow-balance perturbation bounds (`|A_i - C_i| ≤ Δ`), and an explicit crossover witness.

## Prior-Art Credits & Deductions

- Strictly credits and builds strictly beyond:
  * `https://github.com/facebookresearch/atlas-lean` (commit
    `0be3f06b649648a28a6336b08ddb3fc4f9d17dcd`): `MathlibExt/Probability/LittlesLaw.lean` (which
    already discharges `WantedExt/Probability/LittlesLawWanted.lean`) and
    `Domains/OperationsResearch/Queueing/OperationalQuantities.lean` (finite-interval operational ratio
    definitions only, without forced-flow, interactive `R = N / X_0 - Z`, or bottleneck bounds);
  * `https://github.com/google-deepmind/formal-papers` (commit
    `d081ab71d92aad862e8210b75907fd7dde874dd7`): `PaperLib/Probability/Queueing/LittlesLaw.lean`
    and `PaperLib/Probability/Queueing/SamplePathLittle.lean` (discrete `ℕ → ℕ` `H = λ G` only,
    without continuous-time Lebesgue integrals, `Brumelle '71` system-work decomposition, or
    `Denning–Buzen '78` interactive operational laws).
-/

set_option autoImplicit false

namespace PNP.BrumelleHeymanStidhamAndOperationalCore

open scoped BigOperators Topology
open Filter MeasureTheory intervalIntegral

/-! ## Section 1: Continuous-Time `Heyman–Stidham '80` (`H = λ G`) & `Stidham '74` Traps -/

section HeymanStidhamAndStidham

/-- A continuous-time arrival stream `a : ℕ → ℝ` starting at nonnegative time `a 0 ≥ 0`,
monotonically ordered, and diverging to `+∞` so every bounded horizon `[0, T]` sees finitely
many arrivals. -/
structure ContArrivalStream where
  -- Arrival timestamp `a k : ℝ` of the `k`-th customer (`0`-indexed).
  a : ℕ → ℝ
  -- Arrivals begin at or after time `0`.
  nonneg_zero : 0 ≤ a 0
  -- Arrival timestamps are nondecreasing.
  mono : Monotone a
  -- Arrival timestamps diverge to `+∞`.
  tendsto_atTop : Tendsto a atTop atTop

/-- Every arrival timestamp in a `ContArrivalStream` is nonnegative. -/
lemma ContArrivalStream.nonneg (S : ContArrivalStream) (k : ℕ) : 0 ≤ S.a k :=
  S.nonneg_zero.trans (S.mono (Nat.zero_le k))

/-- Number of arrivals up to time `T : ℝ` in `S`, defined via `Set.ncard` on `{k | S.a k ≤ T}`. -/
noncomputable def arrCount (S : ContArrivalStream) (T : ℝ) : ℕ :=
  {k : ℕ | S.a k ≤ T}.ncard

/-- The arrival prefix `{k | S.a k ≤ T}` coincides with `Set.Iio (arrCount S T)`. -/
lemma arrSet_eq_Iio (S : ContArrivalStream) (T : ℝ) :
    {k : ℕ | S.a k ≤ T} = Set.Iio (arrCount S T) := by
  have hLower : IsLowerSet {k : ℕ | S.a k ≤ T} :=
    fun _ _ hjk hk => (S.mono hjk).trans hk
  rcases hLower.eq_univ_or_Iio with hAll | ⟨n, hn⟩
  · obtain ⟨j, hj⟩ := eventually_atTop.mp (S.tendsto_atTop.eventually (eventually_gt_atTop T))
    have hj' : j ∈ {k : ℕ | S.a k ≤ T} := by rw [hAll]; exact Set.mem_univ j
    exact ((hj j le_rfl).not_ge hj').elim
  · have heq : Set.Iio n = (Finset.range n : Set ℕ) := by ext k; simp
    have hcard : arrCount S T = n := by
      simp only [arrCount, hn, heq, Set.ncard_coe_finset, Finset.card_range]
    rw [hcard, hn]

/-- Customer `k` arrives by time `T` iff `k < arrCount S T`. -/
lemma arr_le_iff_lt_arrCount (S : ContArrivalStream) (T : ℝ) (k : ℕ) :
    S.a k ≤ T ↔ k < arrCount S T := by
  have hmem : k ∈ {j : ℕ | S.a j ≤ T} ↔ k ∈ Set.Iio (arrCount S T) := by
    rw [arrSet_eq_Iio S T]
  simpa using hmem

/-- If `arrCount S T ≤ k`, then customer `k` arrives strictly after time `T`. -/
lemma lt_arr_of_arrCount_le (S : ContArrivalStream) (T : ℝ) {k : ℕ}
    (hk : arrCount S T ≤ k) : T < S.a k := by
  by_contra hle
  push Not at hle
  have hlt := (arr_le_iff_lt_arrCount S T k).mp hle
  omega

/-- For any `t < S.a k`, at most `k` arrivals can occur by time `t`. -/
lemma arrCount_le_of_lt_arr (S : ContArrivalStream) {t : ℝ} {k : ℕ} (ht : t < S.a k) :
    arrCount S t ≤ k := by
  by_contra hlt
  push Not at hlt
  have hle := (arr_le_iff_lt_arrCount S t k).mpr hlt
  linarith

/-- The arrival counting process `arrCount S` is monotone in `T`. -/
lemma arrCount_mono (S : ContArrivalStream) : Monotone (arrCount S) := by
  intro T₁ T₂ hT
  by_contra hlt
  push Not at hlt
  rcases Nat.eq_zero_or_pos (arrCount S T₁) with h0 | hpos
  · omega
  · have hmem : arrCount S T₁ - 1 < arrCount S T₁ := by omega
    have ha : S.a (arrCount S T₁ - 1) ≤ T₁ :=
      (arr_le_iff_lt_arrCount S T₁ _).mpr hmem
    have ha2 : S.a (arrCount S T₁ - 1) ≤ T₂ := ha.trans hT
    have hlt2 := (arr_le_iff_lt_arrCount S T₂ _).mp ha2
    omega

/-- The arrival count diverges to `+∞` as `T → +∞`. -/
lemma tendsto_arrCount_atTop (S : ContArrivalStream) :
    Tendsto (arrCount S) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun _ _ => Nat.zero_le _⟩
  · refine ⟨S.a (n - 1), fun T hT => ?_⟩
    have hlt := (arr_le_iff_lt_arrCount S T (n - 1)).mp hT
    omega

/-- **Stidham '74 Rate Duality (`tendsto_arr_div_nat_of_rate`):**
If `arrCount S T / T → r` with `r > 0`, then `S.a k / (k + 1) → r⁻¹`. -/
theorem tendsto_arr_div_nat_of_rate (S : ContArrivalStream) {r : ℝ} (hr : 0 < r)
    (hRate : Tendsto (fun T : ℝ => (arrCount S T : ℝ) / T) atTop (𝓝 r)) :
    Tendsto (fun k : ℕ => S.a k / ((k : ℝ) + 1)) atTop (𝓝 r⁻¹) := by
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  have hinv_upper :
      Tendsto (fun k : ℕ => ((arrCount S (S.a k) : ℝ) / S.a k)⁻¹) atTop (𝓝 r⁻¹) :=
    (hRate.comp S.tendsto_atTop).inv₀ hr.ne'
  have hsub_top : Tendsto (fun k : ℕ => S.a k - 1) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (-1 : ℝ) S.tendsto_atTop
  have hinv_lower :
      Tendsto (fun k : ℕ => ((arrCount S (S.a k - 1) : ℝ) / (S.a k - 1))⁻¹) atTop (𝓝 r⁻¹) :=
    (hRate.comp hsub_top).inv₀ hr.ne'
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁a, hK₁a⟩ := Metric.tendsto_atTop.mp hinv_upper (ε / 2) (by positivity)
  obtain ⟨K₁b, hK₁b⟩ := Filter.eventually_atTop.mp (S.tendsto_atTop.eventually_gt_atTop (1 : ℝ))
  obtain ⟨K₂a, hK₂a⟩ := Metric.tendsto_atTop.mp hinv_lower (ε / 2) (by positivity)
  obtain ⟨K₂b, hK₂b⟩ := Filter.eventually_atTop.mp
    ((hRate.comp hsub_top) (Ioi_mem_nhds (by linarith : r / 2 < r)))
  obtain ⟨K₃, hK₃⟩ := Filter.eventually_atTop.mp
    ((eventually_gt_atTop (0 : ℕ)).and
      ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (𝓝 0))
          (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 2))))
  refine ⟨max (max (max K₁a K₁b) (max K₂a K₂b)) K₃, fun k hk => ?_⟩
  have hk1a : K₁a ≤ k :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hk))
  have hk1b : K₁b ≤ k :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hk))
  have hk2a : K₂a ≤ k :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hk))
  have hk2b : K₂b ≤ k :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hk))
  have hk3 : K₃ ≤ k := (le_max_right _ _).trans hk
  have hak1 : 1 < S.a k := hK₁b k hk1b
  have hak_pos : 0 < S.a k := by linarith
  have hakm1_pos : 0 < S.a k - 1 := by linarith
  have hk_pos_nat : 0 < k := (hK₃ k hk3).1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
  -- Lower bound via `k + 1 ≤ arrCount S (S.a k)`:
  have hle_cnt : (k : ℝ) + 1 ≤ (arrCount S (S.a k) : ℝ) := by
    exact_mod_cast (arr_le_iff_lt_arrCount S (S.a k) k).mp le_rfl
  have hcnt_pos : (0 : ℝ) < (arrCount S (S.a k) : ℝ) := by linarith
  have h_lower_le : ((arrCount S (S.a k) : ℝ) / S.a k)⁻¹ ≤ S.a k / ((k : ℝ) + 1) := by
    rw [inv_div]
    exact div_le_div_of_nonneg_left hak_pos.le (by positivity) hle_cnt
  have hdist1 : |((arrCount S (S.a k) : ℝ) / S.a k)⁻¹ - r⁻¹| < ε / 2 := by
    simpa [Real.dist_eq] using hK₁a k hk1a
  have h_lower : r⁻¹ - ε < S.a k / ((k : ℝ) + 1) := by
    linarith [(abs_lt.mp hdist1).1]
  -- Upper bound via `arrCount S (S.a k - 1) ≤ k`:
  have hcnt_le_k : (arrCount S (S.a k - 1) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast arrCount_le_of_lt_arr S (by linarith : S.a k - 1 < S.a k)
  have hrate_pos : 0 < (arrCount S (S.a k - 1) : ℝ) / (S.a k - 1) := by
    have hgt := hK₂b k hk2b
    rw [Function.comp_apply, Set.mem_Ioi] at hgt
    linarith
  have hcnt_sub_pos : (0 : ℝ) < (arrCount S (S.a k - 1) : ℝ) := by
    by_contra hle
    push Not at hle
    have h0 : (arrCount S (S.a k - 1) : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, zero_div] at hrate_pos
    exact lt_irrefl _ hrate_pos
  have h_upper_le : (S.a k - 1) / (k : ℝ) ≤ ((arrCount S (S.a k - 1) : ℝ) / (S.a k - 1))⁻¹ := by
    rw [inv_div]
    exact div_le_div_of_nonneg_left hakm1_pos.le hcnt_sub_pos hcnt_le_k
  have hdist2 : |((arrCount S (S.a k - 1) : ℝ) / (S.a k - 1))⁻¹ - r⁻¹| < ε / 2 := by
    simpa [Real.dist_eq] using hK₂a k hk2a
  have hsplit_le : S.a k / ((k : ℝ) + 1) ≤ (S.a k - 1) / (k : ℝ) + 1 / (k : ℝ) := by
    have hdiv1 : S.a k / ((k : ℝ) + 1) ≤ S.a k / (k : ℝ) :=
      div_le_div_of_nonneg_left hak_pos.le hk_pos (by linarith)
    have hsub_eq : S.a k / (k : ℝ) = (S.a k - 1) / (k : ℝ) + 1 / (k : ℝ) := by
      field_simp [hk_pos.ne']
      ring
    linarith
  have h_one_div : (1 : ℝ) / (k : ℝ) < ε / 2 := by
    have h := (hK₃ k hk3).2
    rwa [Set.mem_Iio] at h
  have h_upper : S.a k / ((k : ℝ) + 1) < r⁻¹ + ε := by
    linarith [(abs_lt.mp hdist2).2]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Continuous-time customer cost-rate process `f k t : ℝ` driven by arrival stream `S` and
nonnegative customer window durations `w : ℕ → ℝ`, with càdlàg support `[S.a k, S.a k + w k)`. -/
structure ContCostProcess (S : ContArrivalStream) where
  -- Duration / window length `w k ≥ 0` over which customer `k` incurs cost.
  w : ℕ → ℝ
  -- Window lengths are nonnegative.
  w_nonneg : ∀ k, 0 ≤ w k
  -- Cost-rate density `f k t` incurred by customer `k` at time `t : ℝ`.
  f : ℕ → ℝ → ℝ
  -- Cost-rate densities are nonnegative.
  f_nonneg : ∀ k t, 0 ≤ f k t
  -- Customer `k` incurs zero cost outside `[S.a k, S.a k + w k)`.
  f_supp : ∀ k t, t ∉ Set.Ico (S.a k) (S.a k + w k) → f k t = 0
  -- Each customer's cost-rate density is Lebesgue-integrable over `ℝ`.
  f_integrable : ∀ k, Integrable (f k)

/-- Total cost incurred by customer `k`: `G_k = ∫ t, f k t ∂volume`. -/
noncomputable def custCost {S : ContArrivalStream} (P : ContCostProcess S) (k : ℕ) : ℝ :=
  ∫ t, P.f k t

/-- Total system cost rate at time `t`: `H(t) = ∑' k, f k t`. -/
noncomputable def sysCostRate {S : ContArrivalStream} (P : ContCostProcess S) (t : ℝ) : ℝ :=
  ∑' k : ℕ, P.f k t

/-- Every customer cost `custCost P k` is nonnegative. -/
lemma custCost_nonneg {S : ContArrivalStream} (P : ContCostProcess S) (k : ℕ) :
    0 ≤ custCost P k :=
  integral_nonneg (P.f_nonneg k)

/-- The instantaneous system cost rate `sysCostRate P t` is nonnegative. -/
lemma sysCostRate_nonneg {S : ContArrivalStream} (P : ContCostProcess S) (t : ℝ) :
    0 ≤ sysCostRate P t :=
  tsum_nonneg fun k => P.f_nonneg k t

/-- On `[0, T]`, only customers `k < arrCount S T` can contribute nonzero cost at time `t`, so the
infinite series `sysCostRate P t` reduces identically to a finite sum. -/
theorem sysCostRate_eq_finset_sum_on_Icc {S : ContArrivalStream} (P : ContCostProcess S)
    {T : ℝ} {t : ℝ} (ht : t ≤ T) :
    sysCostRate P t = ∑ k ∈ Finset.range (arrCount S T), P.f k t := by
  unfold sysCostRate
  refine tsum_eq_sum fun k hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  have hgt : T < S.a k := lt_arr_of_arrCount_le S T hk
  exact P.f_supp k t (fun hmem => by linarith [hmem.1])

/-- **Continuous-Time Finite-Horizon Integral Bracketing (`heyman_stidham80_finite_horizon_bracket`):**
For any `T ≥ 0` and any finite prefix `s ⊆ Finset.range (arrCount S T)` whose customers all finish
by `T` (`S.a k + P.w k ≤ T`), the continuous time integral of `sysCostRate P` over `0..T` is
sandwiched between the completed-subset cost sum and the arrived-customer cost sum. -/
theorem heyman_stidham80_finite_horizon_bracket {S : ContArrivalStream} (P : ContCostProcess S)
    {T : ℝ} (hT : 0 ≤ T) (s : Finset ℕ)
    (hs_arr : ∀ k ∈ s, k < arrCount S T)
    (hs_done : ∀ k ∈ s, S.a k + P.w k ≤ T) :
    ∑ k ∈ s, custCost P k ≤ ∫ t in (0 : ℝ)..T, sysCostRate P t ∧
      ∫ t in (0 : ℝ)..T, sysCostRate P t ≤ ∑ k ∈ Finset.range (arrCount S T), custCost P k := by
  let N := arrCount S T
  have hf_intOn : ∀ k : ℕ, IntervalIntegrable (P.f k) volume 0 T :=
    fun k => (P.f_integrable k).intervalIntegrable
  have hsum_int :
      ∫ t in (0 : ℝ)..T, sysCostRate P t =
        ∑ k ∈ Finset.range N, ∫ t in (0 : ℝ)..T, P.f k t := by
    have hcongr :
        Set.EqOn (sysCostRate P) (fun t => ∑ k ∈ Finset.range N, P.f k t) (Set.uIcc 0 T) := by
      intro t ht
      rw [Set.uIcc_of_le hT] at ht
      exact sysCostRate_eq_finset_sum_on_Icc P ht.2
    rw [intervalIntegral.integral_congr hcongr]
    exact intervalIntegral.integral_finsetSum fun k _ => hf_intOn k
  have hle_full : ∀ k : ℕ, ∫ t in (0 : ℝ)..T, P.f k t ≤ custCost P k := by
    intro k
    rw [intervalIntegral.integral_of_le hT]
    exact setIntegral_le_integral (P.f_integrable k) (ae_of_all _ (P.f_nonneg k))
  have heq_done : ∀ k ∈ s, ∫ t in (0 : ℝ)..T, P.f k t = custCost P k := by
    intro k hk
    have ha0 : 0 ≤ S.a k := S.nonneg k
    have hdone : S.a k + P.w k ≤ T := hs_done k hk
    have hsub : Set.Ico (S.a k) (S.a k + P.w k) ⊆ Set.Ico 0 T :=
      Set.Ico_subset_Ico ha0 hdone
    have hsupp_ae : Set.EqOn (P.f k) (Set.indicator (Set.Ico 0 T) (P.f k)) Set.univ := by
      intro t _
      by_cases ht : t ∈ Set.Ico (S.a k) (S.a k + P.w k)
      · simp [Set.indicator_of_mem (hsub ht)]
      · rw [P.f_supp k t ht]
        by_cases ht2 : t ∈ Set.Ico 0 T
        · simp [Set.indicator_of_mem ht2, P.f_supp k t ht]
        · simp [Set.indicator_of_notMem ht2]
    have hint_ico : ∫ t in Set.Ico 0 T, P.f k t = custCost P k := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ico]
      unfold custCost
      refine integral_congr_ae (ae_of_all _ fun t => (hsupp_ae (Set.mem_univ t)).symm)
    rw [intervalIntegral.integral_of_le hT, ← setIntegral_congr_set Ico_ae_eq_Ioc]
    exact hint_ico
  rw [hsum_int]
  refine ⟨?_, ?_⟩
  · have hsub_s : s ⊆ Finset.range N := fun k hk => Finset.mem_range.mpr (hs_arr k hk)
    calc ∑ k ∈ s, custCost P k
        = ∑ k ∈ s, ∫ t in (0 : ℝ)..T, P.f k t :=
          Finset.sum_congr rfl fun k hk => (heq_done k hk).symm
      _ ≤ ∑ k ∈ Finset.range N, ∫ t in (0 : ℝ)..T, P.f k t :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_s fun k _ _ =>
            intervalIntegral.integral_nonneg hT fun t _ => P.f_nonneg k t
  · exact Finset.sum_le_sum fun k _ => hle_full k

private lemma tendsto_floor_mul_const_ratio {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => (⌊T / c⌋₊ : ℝ) / T) atTop (𝓝 c⁻¹) := by
  have h1 : Tendsto (fun T : ℝ => c⁻¹ - (1 : ℝ) / T) atTop (𝓝 c⁻¹) := by
    have hd : Tendsto (fun T : ℝ => (1 : ℝ) / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := c⁻¹)).sub hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hfl := (Nat.sub_one_lt_floor (T / c)).le
    have hdiv := div_le_div_of_nonneg_right hfl hT.le
    rwa [show (T / c - 1) / T = c⁻¹ - 1 / T by field_simp [hT.ne']] at hdiv
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hfl := Nat.floor_le (a := T / c) (div_nonneg hT.le hc.le)
    have hdiv := div_le_div_of_nonneg_right hfl hT.le
    rwa [show (T / c) / T = c⁻¹ by field_simp [hT.ne']] at hdiv

/-- **Continuous-Time `Heyman–Stidham '80` Conservation Theorem (`heyman_stidham80_continuous_H_eq_lambda_G`):**
Let `S` be a continuous-time arrival stream with arrival rate `arrCount S T / T → r` (`0 ≤ r`),
and let `P` be a continuous-time `ContCostProcess S` whose per-customer cumulative cost satisfies
`(1 / n) ∑_{k < n} custCost P k → G`. If either `r = 0` or `P.w k / S.a k → 0` (the Heyman–Stidham
boundary condition), then the continuous time-average system cost rate satisfies:
`(1 / T) ∫ t in 0..T, sysCostRate P t → r * G`. -/
theorem heyman_stidham80_continuous_H_eq_lambda_G {S : ContArrivalStream} (P : ContCostProcess S)
    {r G : ℝ} (hr0 : 0 ≤ r)
    (hRate : Tendsto (fun T : ℝ => (arrCount S T : ℝ) / T) atTop (𝓝 r))
    (hCost : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, custCost P k) / (n : ℝ)) atTop (𝓝 G))
    (hBoundary : r = 0 ∨ Tendsto (fun k : ℕ => P.w k / S.a k) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, sysCostRate P t) atTop (𝓝 (r * G)) := by
  have hU :
      Tendsto (fun T : ℝ => (∑ k ∈ Finset.range (arrCount S T), custCost P k) / T)
        atTop (𝓝 (r * G)) := by
    have hcomp := hCost.comp (tendsto_arrCount_atTop S)
    have hprod := hRate.mul hcomp
    refine hprod.congr' ?_
    filter_upwards [(tendsto_arrCount_atTop S).eventually_gt_atTop 0,
      eventually_gt_atTop (0 : ℝ)] with T hcnt hT
    have hcnt_ne : (arrCount S T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcnt.ne'
    dsimp only [Function.comp_def]
    field_simp [hcnt_ne, hT.ne']
  have hUpper : ∀ᶠ T : ℝ in atTop,
      (1 / T) * ∫ t in (0 : ℝ)..T, sysCostRate P t ≤
        (∑ k ∈ Finset.range (arrCount S T), custCost P k) / T := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hbr := heyman_stidham80_finite_horizon_bracket P hT ∅ (fun _ h => by simp at h)
      (fun _ h => by simp at h)
    rw [one_div_mul_eq_div]
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · simp
    · exact div_le_div_of_nonneg_right hbr.2 hTpos.le
  rcases hBoundary with rfl | hwin
  · rw [zero_mul] at hU ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ hUpper
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact mul_nonneg (one_div_nonneg.mpr hT)
      (intervalIntegral.integral_nonneg hT fun t _ => sysCostRate_nonneg P t)
  · have hG0 : 0 ≤ G := ge_of_tendsto' hCost fun n =>
      div_nonneg (Finset.sum_nonneg fun k _ => custCost_nonneg P k) (Nat.cast_nonneg n)
    have hrG0 : 0 ≤ r * G := mul_nonneg hr0 hG0
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / (2 * (r * G + 1))
    have hδ : 0 < δ := by positivity
    have h1δ : 0 < 1 + δ := by positivity
    obtain ⟨N₁a, hN₁a⟩ := Metric.tendsto_atTop.mp hwin δ hδ
    obtain ⟨N₁b, hN₁b⟩ := Filter.eventually_atTop.mp (S.tendsto_atTop.eventually_gt_atTop (0 : ℝ))
    let N₁ := max N₁a N₁b
    let C : ℝ := ∑ k ∈ Finset.range N₁, custCost P k
    let m : ℝ → ℝ := fun T => T / (1 + δ)
    have hm_top : Tendsto m atTop atTop :=
      Tendsto.atTop_div_const h1δ tendsto_id
    have hL_lim :
        Tendsto (fun T : ℝ =>
            (1 + δ)⁻¹ * ((∑ k ∈ Finset.range (arrCount S (m T)), custCost P k) / m T) - C / T)
          atTop (𝓝 ((1 + δ)⁻¹ * (r * G) - 0)) :=
      ((tendsto_const_nhds.mul (hU.comp hm_top)).sub (tendsto_const_nhds.div_atTop tendsto_id))
    rw [sub_zero] at hL_lim
    have hgap : r * G - ε / 2 < (1 + δ)⁻¹ * (r * G) := by
      have hdiff : r * G - (1 + δ)⁻¹ * (r * G) = δ * (r * G) / (1 + δ) := by
        field_simp [h1δ.ne']
        ring
      have hδ_eval : δ * (r * G + 1) = ε / 2 := by
        dsimp [δ]
        field_simp [show r * G + 1 ≠ 0 by positivity]
      have h1 : δ * (r * G) / (1 + δ) ≤ δ * (r * G) :=
        div_le_self (by positivity) (by linarith)
      have h2 : δ * (r * G) < δ * (r * G + 1) :=
        mul_lt_mul_of_pos_left (by linarith) hδ
      linarith
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
      ((hL_lim.eventually (eventually_gt_nhds hgap)).and
        ((hU.eventually (eventually_lt_nhds (by linarith : r * G < r * G + ε / 2))).and
          ((hm_top.eventually_ge_atTop (0 : ℝ)).and
            ((eventually_gt_atTop (0 : ℝ)).and hUpper))))
    refine ⟨T₀, fun T hT => ?_⟩
    obtain ⟨hlow_T, hhigh_T, hm0_T, hT_pos, hUp_T⟩ := hT₀ T hT
    let s : Finset ℕ := Finset.range (arrCount S (m T)) \ Finset.range N₁
    have hm_le_T : m T ≤ T := div_le_self hT_pos.le (by linarith)
    have hs_arr : ∀ k ∈ s, k < arrCount S T := fun k hk => by
      have hk_m := Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1
      exact lt_of_lt_of_le hk_m (arrCount_mono S hm_le_T)
    have hs_done : ∀ k ∈ s, S.a k + P.w k ≤ T := fun k hk => by
      have hmem := Finset.mem_sdiff.mp hk
      have hk_m : k < arrCount S (m T) := Finset.mem_range.mp hmem.1
      have hk_N : N₁ ≤ k := not_lt.mp (Finset.mem_range.not.mp hmem.2)
      have hak_le : S.a k ≤ m T := (arr_le_iff_lt_arrCount S (m T) k).mpr hk_m
      have hak_pos : 0 < S.a k := hN₁b k ((le_max_right _ _).trans hk_N)
      have hw_lt : |P.w k / S.a k - 0| < δ := hN₁a k ((le_max_left _ _).trans hk_N)
      have hw_le : P.w k ≤ δ * S.a k := by
        have hw0 : 0 ≤ P.w k / S.a k := div_nonneg (P.w_nonneg k) hak_pos.le
        rw [sub_zero, abs_of_nonneg hw0] at hw_lt
        exact (div_lt_iff₀ hak_pos).mp hw_lt |>.le
      calc S.a k + P.w k ≤ (1 + δ) * S.a k := by linarith
        _ ≤ (1 + δ) * m T := mul_le_mul_of_nonneg_left hak_le h1δ.le
        _ = T := by dsimp [m]; field_simp [h1δ.ne']
    have hbr := heyman_stidham80_finite_horizon_bracket P hT_pos.le s hs_arr hs_done
    have hs_sum :
        (∑ k ∈ Finset.range (arrCount S (m T)), custCost P k) - C ≤ ∑ k ∈ s, custCost P k := by
      have h1 :
          ∑ k ∈ Finset.range (arrCount S (m T)), custCost P k ≤
            ∑ k ∈ s, custCost P k + C := by
        have hsub : Finset.range (arrCount S (m T)) ⊆ s ∪ Finset.range N₁ := by
          intro k hk
          by_cases hkN : k ∈ Finset.range N₁
          · exact Finset.mem_union_right _ hkN
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hk, hkN⟩)
        have hun := Finset.sum_union_inter (s₁ := s) (s₂ := Finset.range N₁) (f := custCost P)
        have hinter_nn : 0 ≤ ∑ k ∈ s ∩ Finset.range N₁, custCost P k :=
          Finset.sum_nonneg fun k _ => custCost_nonneg P k
        have hsub_le : ∑ k ∈ Finset.range (arrCount S (m T)), custCost P k ≤
            ∑ k ∈ s ∪ Finset.range N₁, custCost P k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => custCost_nonneg P k
        linarith
      linarith
    have hlow_eq :
        ((∑ k ∈ Finset.range (arrCount S (m T)), custCost P k) - C) / T =
          (1 + δ)⁻¹ * ((∑ k ∈ Finset.range (arrCount S (m T)), custCost P k) / m T) - C / T := by
      have hm_ne : m T ≠ 0 := by
        dsimp [m]
        exact div_ne_zero hT_pos.ne' h1δ.ne'
      dsimp [m]
      field_simp [hT_pos.ne', h1δ.ne']
    have h_lower_div :
        (1 + δ)⁻¹ * ((∑ k ∈ Finset.range (arrCount S (m T)), custCost P k) / m T) - C / T ≤
          (1 / T) * ∫ t in (0 : ℝ)..T, sysCostRate P t := by
      rw [← hlow_eq, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (hs_sum.trans hbr.1) hT_pos.le
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- Continuous-time queue length process `L(t) = ∑' k, 1_{[S.a k, S.a k + w k)}(t)` as a special
case of `ContCostProcess` with unit density `1` on `[S.a k, S.a k + w k)`. -/
noncomputable def queueLengthProcess (S : ContArrivalStream) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) :
    ContCostProcess S where
  w := w
  w_nonneg := hw
  f := fun k => Set.indicator (Set.Ico (S.a k) (S.a k + w k)) (fun _ => (1 : ℝ))
  f_nonneg := fun k t => Set.indicator_nonneg (fun _ _ => zero_le_one) t
  f_supp := fun k t ht => Set.indicator_of_notMem ht _
  f_integrable := fun k => (integrableOn_const (by simp [Real.volume_Ico])).integrable_indicator
    measurableSet_Ico

/-- The customer cost in `queueLengthProcess` equals the customer sojourn duration `w k`. -/
lemma custCost_queueLengthProcess (S : ContArrivalStream) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (k : ℕ) : custCost (queueLengthProcess S w hw) k = w k := by
  unfold custCost queueLengthProcess
  simp only
  rw [MeasureTheory.integral_indicator measurableSet_Ico, setIntegral_const, Measure.real_def,
    Real.volume_Ico, ENNReal.toReal_ofReal (by linarith [hw k]), smul_eq_mul, mul_one,
    add_sub_cancel_left]

private lemma tendsto_sojourn_div_succ {w : ℕ → ℝ} {W : ℝ}
    (hW : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, w k) / (n : ℝ)) atTop (𝓝 W)) :
    Tendsto (fun k : ℕ => w k / ((k : ℝ) + 1)) atTop (𝓝 0) := by
  let S : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, w k
  have hShift : Tendsto (fun n : ℕ => S (n + 1) / ((n : ℝ) + 1)) atTop (𝓝 W) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      hW.comp (tendsto_add_atTop_nat 1)
  have hRatio : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (1 : ℝ)
  have hDiff :
      Tendsto (fun n : ℕ => S (n + 1) / ((n : ℝ) + 1) - (S n / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) + 1)))
        atTop (𝓝 0) := by
    simpa only [mul_one, sub_self] using hShift.sub (hW.mul hRatio)
  refine hDiff.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [div_mul_div_cancel₀ hne]
  simp only [S, Finset.sum_range_succ, add_sub_cancel_left, ← sub_div]

/-- **Stidham '74 Positive-Rate Boundary Convergence (`stidham74_positive_rate_forces_wk_div_ak_zero`):**
Whenever `0 < r` and the Cesàro sojourn average converges to `W`, the Stidham boundary ratio
`w k / S.a k` converges to `0` automatically. -/
theorem stidham74_positive_rate_forces_wk_div_ak_zero (S : ContArrivalStream) {w : ℕ → ℝ}
    {r W : ℝ} (hr : 0 < r)
    (hRate : Tendsto (fun T : ℝ => (arrCount S T : ℝ) / T) atTop (𝓝 r))
    (hW : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, w k) / (n : ℝ)) atTop (𝓝 W)) :
    Tendsto (fun k : ℕ => w k / S.a k) atTop (𝓝 0) := by
  have h1 := tendsto_sojourn_div_succ hW
  have h2 := (tendsto_arr_div_nat_of_rate S hr hRate).inv₀ (inv_ne_zero hr.ne')
  rw [inv_inv] at h2
  have hprod := h1.mul h2
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [S.tendsto_atTop.eventually_gt_atTop 0] with k hak
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [inv_div]
  field_simp [hk1, hak.ne']

/-- **Continuous-Time `Stidham '74` (`L = λ W`) & `Little '61` Corollary (`stidham74_continuous_L_eq_lambda_W`):**
If `arrCount S T / T → r` (`0 ≤ r`), `(1 / n) ∑_{k < n} w k → W`, and either `r = 0` with `w_k / a_k → 0`
or `r > 0` (which automatically forces `w_k / a_k → 0`), then the continuous time-average queue
length `(1 / T) ∫ t in 0..T, L(t) dt → r * W`. -/
theorem stidham74_continuous_L_eq_lambda_W (S : ContArrivalStream) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    {r W : ℝ} (hr0 : 0 ≤ r)
    (hRate : Tendsto (fun T : ℝ => (arrCount S T : ℝ) / T) atTop (𝓝 r))
    (hW : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, w k) / (n : ℝ)) atTop (𝓝 W))
    (hZeroGuard : r = 0 → Tendsto (fun k : ℕ => w k / S.a k) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, sysCostRate (queueLengthProcess S w hw) t)
      atTop (𝓝 (r * W)) := by
  have hCost : Tendsto
      (fun n : ℕ => (∑ k ∈ Finset.range n, custCost (queueLengthProcess S w hw) k) / (n : ℝ))
      atTop (𝓝 W) := by
    simpa [custCost_queueLengthProcess] using hW
  have hB : r = 0 ∨ Tendsto (fun k : ℕ => (queueLengthProcess S w hw).w k / S.a k) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le hr0 with rfl | hrpos
    · exact Or.inl rfl
    · exact Or.inr (stidham74_positive_rate_forces_wk_div_ak_zero S hrpos hRate hW)
  -- For `r = 0`, Heyman–Stidham already yields `0` directly without needing `w_k / a_k → 0`:
  exact heyman_stidham80_continuous_H_eq_lambda_G (queueLengthProcess S w hw) hr0 hRate hCost hB

/-- **Little '61 Stationary Sample-Path Corollary (`little61_stationary_L_eq_lambda_W`):**
Under positive arrival rate `r > 0` and finite mean sojourn `W`, continuous time-average occupancy
converges to `r * W`. -/
theorem little61_stationary_L_eq_lambda_W (S : ContArrivalStream) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    {r W : ℝ} (hr : 0 < r)
    (hRate : Tendsto (fun T : ℝ => (arrCount S T : ℝ) / T) atTop (𝓝 r))
    (hW : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, w k) / (n : ℝ)) atTop (𝓝 W)) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, sysCostRate (queueLengthProcess S w hw) t)
      atTop (𝓝 (r * W)) :=
  stidham74_continuous_L_eq_lambda_W S w hw hr.le hRate hW (fun h0 => absurd h0 hr.ne')

/-- **Continuous-Time `Stidham '74` & `Heyman–Stidham '80` `w_k / a_k` Boundary Trap
(`stidham74_wk_over_ak_boundary_trap`):**
1. **Continuous `L = λ W` failure at `r = 0` when `w_k / a_k = 1`:** With arrivals `a_k = 2^k` and
   sojourn `w_k = 2^k`, intervals `[2^k, 2^{k+1})` tile `[1, ∞)` so `L(t) = 1` on `[1, ∞)`, yielding
   `(1 / T) ∫_0^T L(t) dt → 1` despite `arrCount / T → 0` (`W_bar` diverges and `w_k / a_k = 1 ↛ 0`).
2. **Continuous `H = λ G` failure at `r = 1, G = 1` when `w_k / a_k = 2`:** With `a_k = k + 1`,
   `w_k = 2 (k + 1)`, and `f_k = 1_{[3k + 2, 3k + 3)}`, we have `λ = 1`, `G_k = 1` (`G = 1`), yet
   `w_k / a_k = 2 ↛ 0` and `(1 / T) ∫_0^T H(t) dt → 1 / 3 ≠ 1 = λ G`. -/
theorem stidham74_wk_over_ak_boundary_trap :
    -- Part 1: Continuous `L = λ W` tiling `[1, ∞)` at `λ = 0` (`w_k / a_k = 1`):
    (let S₀ : ContArrivalStream :=
      { a := fun k => (2 : ℝ) ^ k
        nonneg_zero := by norm_num
        mono := fun _ _ h => pow_le_pow_right₀ (by norm_num) h
        tendsto_atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num) }
     let w₀ : ℕ → ℝ := fun k => (2 : ℝ) ^ k
     let hw₀ : ∀ k, 0 ≤ w₀ k := fun _ => by positivity
     (∀ k, w₀ k / S₀.a k = 1) ∧
     Tendsto (fun T : ℝ => (arrCount S₀ T : ℝ) / T) atTop (𝓝 0) ∧
     Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, sysCostRate (queueLengthProcess S₀ w₀ hw₀) t)
       atTop (𝓝 1)) ∧
    -- Part 2: Continuous `H = λ G` with `λ = 1`, `G = 1`, `w_k / a_k = 2`, yet `H_bar → 1 / 3 ≠ 1`:
    (let S₁ : ContArrivalStream :=
      { a := fun k => (k : ℝ) + 1
        nonneg_zero := by norm_num
        mono := fun _ _ h => by dsimp; exact_mod_cast Nat.add_le_add_right h 1
        tendsto_atTop := by
          simpa using Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop }
     let P₁ : ContCostProcess S₁ :=
      { w := fun k => 2 * ((k : ℝ) + 1)
        w_nonneg := fun _ => by positivity
        f := fun k => Set.indicator (Set.Ico (3 * ((k : ℝ) + 1) - 1) (3 * ((k : ℝ) + 1))) (fun _ => 1)
        f_nonneg := fun _ t => Set.indicator_nonneg (fun _ _ => zero_le_one) t
        f_supp := fun k t ht => by
          refine Set.indicator_of_notMem (fun hmem => ht ?_) _
          have h1 : (k : ℝ) + 1 ≤ 3 * ((k : ℝ) + 1) - 1 := by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
          have h2 : 3 * ((k : ℝ) + 1) ≤ (k : ℝ) + 1 + 2 * ((k : ℝ) + 1) := by ring_nf; rfl
          exact ⟨h1.trans hmem.1, hmem.2.trans_le h2⟩
        f_integrable := fun k =>
          (integrableOn_const (by simp [Real.volume_Ico])).integrable_indicator measurableSet_Ico }
     (∀ k, P₁.w k / S₁.a k = 2) ∧
     Tendsto (fun T : ℝ => (arrCount S₁ T : ℝ) / T) atTop (𝓝 1) ∧
     Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, custCost P₁ k) / (n : ℝ)) atTop (𝓝 1) ∧
     Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, sysCostRate P₁ t) atTop (𝓝 (1 / 3)) ∧
     (1 / 3 : ℝ) ≠ 1 * 1) := by
  refine ⟨?_, ?_⟩
  · -- Part 1:
    let S₀ : ContArrivalStream :=
      { a := fun k => (2 : ℝ) ^ k
        nonneg_zero := by norm_num
        mono := fun _ _ h => pow_le_pow_right₀ (by norm_num) h
        tendsto_atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num) }
    let w₀ : ℕ → ℝ := fun k => (2 : ℝ) ^ k
    have hw₀ : ∀ k, 0 ≤ w₀ k := fun _ => by positivity
    refine ⟨fun k => div_self (by positivity), ?_, ?_⟩
    · -- `arrCount S₀ T ≤ Nat.log 2 ⌊T⌋₊ + 1` -> `/ T → 0`:
      have hcnt_le : ∀ {T : ℝ}, 1 ≤ T → (arrCount S₀ T : ℝ) ≤ (Nat.log 2 ⌊T⌋₊ : ℝ) + 1 := by
        intro T hT
        have hlt_pow : T < (2 : ℝ) ^ (Nat.log 2 ⌊T⌋₊ + 1) := by
          have h1 : ⌊T⌋₊ < 2 ^ (Nat.log 2 ⌊T⌋₊ + 1) :=
            Nat.lt_pow_succ_log_self (by norm_num) ⌊T⌋₊
          have h2 : T < ((⌊T⌋₊ : ℝ) + 1) := Nat.lt_floor_add_one T
          have h3 : ((⌊T⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (Nat.log 2 ⌊T⌋₊ + 1) : ℕ) : ℝ) := by
            exact_mod_cast h1
          push_cast at h3
          linarith
        exact_mod_cast arrCount_le_of_lt_arr S₀ (k := Nat.log 2 ⌊T⌋₊ + 1) hlt_pow
      have hlog_div :
          Tendsto (fun T : ℝ => ((Nat.log 2 ⌊T⌋₊ : ℝ) + 1) / T) atTop (𝓝 0) := by
        -- Coarse polynomial bound `Nat.log 2 n ≤ Nat.sqrt n`? Even simpler: `k ≤ 2^k` implies `log 2 n ≤ ...`
        -- Actually `n + 1 ≤ 2^n` is crude; better: for `m = Nat.log 2 ⌊T⌋₊`, `(m : ℝ)^2 ≤ 2^(m+4)`!
        have hsq : ∀ m : ℕ, (m : ℝ) ^ 2 ≤ (16 : ℝ) * (2 : ℝ) ^ m := by
          intro m
          induction m with
          | zero => norm_num
          | succ m ih =>
            rcases Nat.lt_or_ge m 4 with hm4 | hm4
            · interval_cases m <;> norm_num
            · have hm2 : (m + 1 : ℝ) ^ 2 ≤ 2 * (m : ℝ) ^ 2 := by
                have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
                nlinarith
              calc ((m + 1 : ℕ) : ℝ) ^ 2 = ((m : ℝ) + 1) ^ 2 := by push_cast; ring
                _ ≤ 2 * (m : ℝ) ^ 2 := hm2
                _ ≤ 2 * (16 * (2 : ℝ) ^ m) := by linarith
                _ = 16 * (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
        have hbound : ∀ᶠ T : ℝ in atTop,
            ((Nat.log 2 ⌊T⌋₊ : ℝ) + 1) / T ≤ 4 / Real.sqrt T + 1 / T := by
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
          have h2m_le : (2 : ℝ) ^ (Nat.log 2 ⌊T⌋₊) ≤ T := by
            have hn0 : ⌊T⌋₊ ≠ 0 := Nat.ne_of_gt (Nat.floor_pos.mpr hT)
            have hle_nat : 2 ^ Nat.log 2 ⌊T⌋₊ ≤ ⌊T⌋₊ := Nat.pow_log_le_self 2 hn0
            exact (by exact_mod_cast hle_nat : (2 : ℝ) ^ Nat.log 2 ⌊T⌋₊ ≤ (⌊T⌋₊ : ℝ)).trans
              (Nat.floor_le (by linarith))
          have hlog_le : (Nat.log 2 ⌊T⌋₊ : ℝ) ≤ 4 * Real.sqrt T := by
            have hsq1 : (Nat.log 2 ⌊T⌋₊ : ℝ) ^ 2 ≤ 16 * T := by
              calc (Nat.log 2 ⌊T⌋₊ : ℝ) ^ 2 ≤ 16 * (2 : ℝ) ^ Nat.log 2 ⌊T⌋₊ := hsq _
                _ ≤ 16 * T := by linarith
            have hrhs : (4 * Real.sqrt T) ^ 2 = 16 * T := by
              rw [mul_pow, Real.sq_sqrt (by linarith)]
              norm_num
            nlinarith [Real.sqrt_nonneg T]
          have hTpos : 0 < T := by linarith
          have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
          have hdiv1 : (Nat.log 2 ⌊T⌋₊ : ℝ) / T ≤ 4 / Real.sqrt T := by
            rw [div_le_div_iff₀ hTpos hsqrt_pos]
            calc (Nat.log 2 ⌊T⌋₊ : ℝ) * Real.sqrt T ≤ (4 * Real.sqrt T) * Real.sqrt T :=
                  mul_le_mul_of_nonneg_right hlog_le hsqrt_pos.le
              _ = 4 * (Real.sqrt T * Real.sqrt T) := by ring
              _ = 4 * T := by rw [Real.mul_self_sqrt hTpos.le]
          rw [add_div]
          linarith
        have hlim_rhs : Tendsto (fun T : ℝ => 4 / Real.sqrt T + 1 / T) atTop (𝓝 (0 + 0)) :=
          (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_id)).add
            (tendsto_const_nhds.div_atTop tendsto_id)
        rw [add_zero] at hlim_rhs
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ hbound
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
          positivity
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_div ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
        positivity
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
        exact div_le_div_of_nonneg_right (hcnt_le hT) (by linarith)
    · -- On `[1, ∞)`, `[2^k, 2^{k+1})` are disjoint and cover `[1, ∞)` -> `sysCostRate = 1` on `[1, ∞)`!
      have hrate_eq_one : ∀ t : ℝ, 1 ≤ t →
          sysCostRate (queueLengthProcess S₀ w₀ hw₀) t = 1 := by
        intro t ht
        have hdisj : ∀ k j : ℕ, k ≠ j →
            ¬ (t ∈ Set.Ico (S₀.a k) (S₀.a k + w₀ k) ∧ t ∈ Set.Ico (S₀.a j) (S₀.a j + w₀ j)) := by
          intro k j hne ⟨hk, hj⟩
          rcases lt_or_gt_of_ne hne with hkj | hjk
          · have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hkj
            have hk2 : t < (2 : ℝ) ^ (k + 1) := by
              have := hk.2
              dsimp [S₀, w₀] at this
              linarith [show (2 : ℝ) ^ k + (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) by rw [pow_succ]; ring]
            have hj1 : (2 : ℝ) ^ j ≤ t := hj.1
            linarith
          · have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hjk
            have hj2 : t < (2 : ℝ) ^ (j + 1) := by
              have := hj.2
              dsimp [S₀, w₀] at this
              linarith [show (2 : ℝ) ^ j + (2 : ℝ) ^ j = (2 : ℝ) ^ (j + 1) by rw [pow_succ]; ring]
            have hk1 : (2 : ℝ) ^ k ≤ t := hk.1
            linarith
        have hex : ∃ k : ℕ, t ∈ Set.Ico (S₀.a k) (S₀.a k + w₀ k) := by
          refine ⟨Nat.log 2 ⌊t⌋₊, ?_, ?_⟩
          · have hn0 : ⌊t⌋₊ ≠ 0 := Nat.ne_of_gt (Nat.floor_pos.mpr ht)
            have hle_nat : 2 ^ Nat.log 2 ⌊t⌋₊ ≤ ⌊t⌋₊ := Nat.pow_log_le_self 2 hn0
            exact (by exact_mod_cast hle_nat : (2 : ℝ) ^ Nat.log 2 ⌊t⌋₊ ≤ (⌊t⌋₊ : ℝ)).trans
              (Nat.floor_le (by linarith))
          · have h1 : ⌊t⌋₊ < 2 ^ (Nat.log 2 ⌊t⌋₊ + 1) :=
              Nat.lt_pow_succ_log_self (by norm_num) ⌊t⌋₊
            have h2 : t < ((⌊t⌋₊ : ℝ) + 1) := Nat.lt_floor_add_one t
            have h3 : ((⌊t⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (Nat.log 2 ⌊t⌋₊ + 1) : ℕ) : ℝ) := by
              exact_mod_cast h1
            push_cast at h3
            dsimp [S₀, w₀]
            linarith [show (2 : ℝ) ^ (Nat.log 2 ⌊t⌋₊) + (2 : ℝ) ^ (Nat.log 2 ⌊t⌋₊) =
              (2 : ℝ) ^ (Nat.log 2 ⌊t⌋₊ + 1) by rw [pow_succ]; ring]
        obtain ⟨k₀, hk₀⟩ := hex
        unfold sysCostRate queueLengthProcess
        simp only
        rw [tsum_eq_single k₀]
        · exact Set.indicator_of_mem hk₀ (fun _ => (1 : ℝ))
        · intro k hk
          exact Set.indicator_of_notMem (fun hmem => hdisj k k₀ hk ⟨hmem, hk₀⟩) _
      have hint_ge : ∀ {T : ℝ}, 1 ≤ T → T - 1 ≤
          ∫ t in (0 : ℝ)..T, sysCostRate (queueLengthProcess S₀ w₀ hw₀) t := by
        intro T hT
        have h_int : IntervalIntegrable (sysCostRate (queueLengthProcess S₀ w₀ hw₀)) volume 0 T := by
          have hcongr : Set.EqOn (sysCostRate (queueLengthProcess S₀ w₀ hw₀))
              (fun t => ∑ k ∈ Finset.range (arrCount S₀ T),
                (queueLengthProcess S₀ w₀ hw₀).f k t) (Set.uIcc 0 T) := by
            intro t ht
            rw [Set.uIcc_of_le (by linarith)] at ht
            exact sysCostRate_eq_finset_sum_on_Icc (queueLengthProcess S₀ w₀ hw₀) ht.2
          have hsum_int_able :
              IntervalIntegrable (∑ k ∈ Finset.range (arrCount S₀ T),
                (queueLengthProcess S₀ w₀ hw₀).f k) volume 0 T :=
            IntervalIntegrable.sum (Finset.range (arrCount S₀ T)) fun k _ =>
              ((queueLengthProcess S₀ w₀ hw₀).f_integrable k).intervalIntegrable
          exact hsum_int_able.congr fun t ht => by
            simpa only [Finset.sum_apply] using (hcongr (Set.uIoc_subset_uIcc ht)).symm
        have h_int01 : IntervalIntegrable (sysCostRate (queueLengthProcess S₀ w₀ hw₀)) volume 0 1 :=
          h_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨zero_le_one, hT⟩)))
        have h_int1T : IntervalIntegrable (sysCostRate (queueLengthProcess S₀ w₀ hw₀)) volume 1 T :=
          h_int.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨zero_le_one, hT⟩)))
        rw [← intervalIntegral.integral_add_adjacent_intervals h_int01 h_int1T]
        have h01 : 0 ≤ ∫ t in (0 : ℝ)..1, sysCostRate (queueLengthProcess S₀ w₀ hw₀) t :=
          intervalIntegral.integral_nonneg (by norm_num) fun t _ => sysCostRate_nonneg _ t
        have h1T : ∫ t in (1 : ℝ)..T, sysCostRate (queueLengthProcess S₀ w₀ hw₀) t = T - 1 := by
          have hcongr : Set.EqOn (sysCostRate (queueLengthProcess S₀ w₀ hw₀)) (fun _ => (1 : ℝ))
              (Set.uIcc 1 T) := by
            intro t ht
            rw [Set.uIcc_of_le hT] at ht
            exact hrate_eq_one t ht.1
          rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
            smul_eq_mul, mul_one]
        linarith
      have hint_le : ∀ {T : ℝ}, 1 ≤ T →
          ∫ t in (0 : ℝ)..T, sysCostRate (queueLengthProcess S₀ w₀ hw₀) t ≤ T := by
        intro T hT
        have hrate_le_one : ∀ t : ℝ,
            sysCostRate (queueLengthProcess S₀ w₀ hw₀) t ≤ 1 := by
          intro t
          by_cases hex : ∃ k : ℕ, t ∈ Set.Ico (S₀.a k) (S₀.a k + w₀ k)
          · obtain ⟨k₀, hk₀⟩ := hex
            unfold sysCostRate queueLengthProcess
            simp only
            rw [tsum_eq_single k₀]
            · simp [Set.indicator_of_mem hk₀]
            · intro k hk
              apply Set.indicator_of_notMem
              intro hmem
              rcases lt_or_gt_of_ne hk with hlt | hgt
              · have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ k₀ := pow_le_pow_right₀ (by norm_num) hlt
                have := hmem.2
                dsimp [S₀, w₀] at this hk₀
                linarith [show (2 : ℝ) ^ k + (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) by
                  rw [pow_succ]; ring, hk₀.1]
              · have hpow : (2 : ℝ) ^ (k₀ + 1) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hgt
                have := hk₀.2
                dsimp [S₀, w₀] at this hmem
                linarith [show (2 : ℝ) ^ k₀ + (2 : ℝ) ^ k₀ = (2 : ℝ) ^ (k₀ + 1) by
                  rw [pow_succ]; ring, hmem.1]
          · push Not at hex
            have h0 : sysCostRate (queueLengthProcess S₀ w₀ hw₀) t = 0 := by
              unfold sysCostRate queueLengthProcess
              have hfun : (fun k : ℕ =>
                  (Set.Ico (S₀.a k) (S₀.a k + w₀ k)).indicator (fun _ => (1 : ℝ)) t) =
                  fun _ => 0 := funext fun k => Set.indicator_of_notMem (hex k) _
              simp [hfun]
            linarith
        have h_int : IntervalIntegrable (sysCostRate (queueLengthProcess S₀ w₀ hw₀)) volume 0 T := by
          have hcongr : Set.EqOn (sysCostRate (queueLengthProcess S₀ w₀ hw₀))
              (fun t => ∑ k ∈ Finset.range (arrCount S₀ T),
                (queueLengthProcess S₀ w₀ hw₀).f k t) (Set.uIcc 0 T) := by
            intro t ht
            rw [Set.uIcc_of_le (by linarith)] at ht
            exact sysCostRate_eq_finset_sum_on_Icc (queueLengthProcess S₀ w₀ hw₀) ht.2
          have hsum_int_able :
              IntervalIntegrable (∑ k ∈ Finset.range (arrCount S₀ T),
                (queueLengthProcess S₀ w₀ hw₀).f k) volume 0 T :=
            IntervalIntegrable.sum (Finset.range (arrCount S₀ T)) fun k _ =>
              ((queueLengthProcess S₀ w₀ hw₀).f_integrable k).intervalIntegrable
          exact hsum_int_able.congr fun t ht => by
            simpa only [Finset.sum_apply] using (hcongr (Set.uIoc_subset_uIcc ht)).symm
        calc ∫ t in (0 : ℝ)..T, sysCostRate (queueLengthProcess S₀ w₀ hw₀) t
            ≤ ∫ _t in (0 : ℝ)..T, (1 : ℝ) :=
              intervalIntegral.integral_mono_on (by linarith) h_int intervalIntegrable_const
                fun t _ => hrate_le_one t
          _ = T := by simp
      have hlow_lim : Tendsto (fun T : ℝ => 1 - (1 : ℝ) / T) atTop (𝓝 1) := by
        have hd : Tendsto (fun T : ℝ => (1 : ℝ) / T) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hd
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
        have hTpos : 0 < T := by linarith
        have h1 : (T - 1) / T = 1 - 1 / T := by field_simp [hTpos.ne']
        rw [one_div_mul_eq_div, ← h1]
        exact div_le_div_of_nonneg_right (hint_ge hT) hTpos.le
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
        have hTpos : 0 < T := by linarith
        rw [one_div_mul_eq_div]
        exact (div_le_one hTpos).mpr (hint_le hT)
  · -- Part 2:
    let S₁ : ContArrivalStream :=
      { a := fun k => (k : ℝ) + 1
        nonneg_zero := by norm_num
        mono := fun _ _ h => by dsimp; gcongr
        tendsto_atTop := by
          simpa using Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop }
    let P₁ : ContCostProcess S₁ :=
      { w := fun k => 2 * ((k : ℝ) + 1)
        w_nonneg := fun _ => by positivity
        f := fun k => Set.indicator (Set.Ico (3 * ((k : ℝ) + 1) - 1) (3 * ((k : ℝ) + 1))) (fun _ => 1)
        f_nonneg := fun _ t => Set.indicator_nonneg (fun _ _ => zero_le_one) t
        f_supp := fun k t ht => by
          refine Set.indicator_of_notMem (fun hmem => ht ?_) _
          have h1 : (k : ℝ) + 1 ≤ 3 * ((k : ℝ) + 1) - 1 := by
            linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
          have h2 : 3 * ((k : ℝ) + 1) ≤ (k : ℝ) + 1 + 2 * ((k : ℝ) + 1) := by ring_nf; rfl
          exact ⟨h1.trans hmem.1, hmem.2.trans_le h2⟩
        f_integrable := fun k =>
          (integrableOn_const (by simp [Real.volume_Ico])).integrable_indicator measurableSet_Ico }
    refine ⟨fun k => ?_, ?_, ?_, ?_, by norm_num⟩
    · dsimp [P₁, S₁]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1]
    · -- `arrCount S₁ T = ⌊T⌋₊` for `T ≥ 0` -> `/ T → 1`:
      have hcnt_eq : ∀ {T : ℝ}, 0 ≤ T → arrCount S₁ T = ⌊T⌋₊ := by
        intro T hT
        have heq : {k : ℕ | S₁.a k ≤ T} = Finset.range ⌊T⌋₊ := by
          ext k
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, S₁]
          constructor
          · intro hk
            have hk_nat : k + 1 ≤ ⌊T⌋₊ := (Nat.le_floor_iff hT).mpr (by push_cast; exact hk)
            omega
          · intro hk
            have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast hk
            push_cast at hk1
            linarith [Nat.floor_le hT]
        rw [arrCount, heq, Set.ncard_coe_finset, Finset.card_range]
      have hlim := tendsto_floor_mul_const_ratio one_pos
      rw [inv_one] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have hcnt : arrCount S₁ T = ⌊T⌋₊ := hcnt_eq hT
      dsimp only [S₁] at hcnt ⊢
      rw [hcnt, div_one]
    · have hG1 : ∀ k, custCost P₁ k = 1 := fun k => by
        unfold custCost
        dsimp [P₁]
        rw [MeasureTheory.integral_indicator measurableSet_Ico, setIntegral_const, Measure.real_def,
          Real.volume_Ico, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]
        ring
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Finset.sum_congr rfl (fun k _ => hG1 k), Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, div_self hn0]
    · -- Intervals `[3k + 2, 3k + 3)` give `⌊T / 3⌋₊ ≤ ∫_0^T H ≤ ⌊T / 3⌋₊ + 1`:
      have hG1 : ∀ k, custCost P₁ k = 1 := fun k => by
        unfold custCost
        dsimp [P₁]
        rw [MeasureTheory.integral_indicator measurableSet_Ico, setIntegral_const, Measure.real_def,
          Real.volume_Ico, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]
        ring
      have hbr_P₁ : ∀ {T : ℝ}, 0 ≤ T →
          (⌊T / 3⌋₊ : ℝ) ≤ ∫ t in (0 : ℝ)..T, sysCostRate P₁ t ∧
            ∫ t in (0 : ℝ)..T, sysCostRate P₁ t ≤ (⌊T / 3⌋₊ : ℝ) + 1 := by
        intro T hT
        let M := ⌊T / 3⌋₊
        have hM_le : (M : ℝ) ≤ T / 3 := Nat.floor_le (by positivity)
        have hT_lt : T / 3 < (M : ℝ) + 1 := Nat.lt_floor_add_one (T / 3)
        have hf_intOn : ∀ k : ℕ, IntervalIntegrable (P₁.f k) volume 0 T :=
          fun k => (P₁.f_integrable k).intervalIntegrable
        let N := arrCount S₁ T
        have hcongr :
            Set.EqOn (sysCostRate P₁) (fun t => ∑ k ∈ Finset.range N, P₁.f k t) (Set.uIcc 0 T) := by
          intro t ht
          rw [Set.uIcc_of_le hT] at ht
          exact sysCostRate_eq_finset_sum_on_Icc P₁ ht.2
        have hsum_int :
            ∫ t in (0 : ℝ)..T, sysCostRate P₁ t = ∑ k ∈ Finset.range N, ∫ t in (0 : ℝ)..T, P₁.f k t := by
          rw [intervalIntegral.integral_congr hcongr]
          exact intervalIntegral.integral_finsetSum fun k _ => hf_intOn k
        have hM_le_N : M ≤ N := by
          by_contra hlt
          push Not at hlt
          have hk : N < M := hlt
          have h1 : (N : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hk
          have h2 : S₁.a N ≤ T := by dsimp [S₁]; linarith
          have := (arr_le_iff_lt_arrCount S₁ T N).mp h2
          omega
        have h_eq1 : ∀ k ∈ Finset.range M, ∫ t in (0 : ℝ)..T, P₁.f k t = 1 := by
          intro k hk
          rw [Finset.mem_range] at hk
          have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
          push_cast at hk1
          have hsub : Set.Ico (3 * ((k : ℝ) + 1) - 1) (3 * ((k : ℝ) + 1)) ⊆ Set.Ico 0 T :=
            Set.Ico_subset_Ico (by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]) (by linarith)
          rw [intervalIntegral.integral_of_le hT, ← setIntegral_congr_set Ico_ae_eq_Ioc]
          have hcon : ∫ t in Set.Ico 0 T, P₁.f k t = custCost P₁ k := by
            rw [← MeasureTheory.integral_indicator measurableSet_Ico]
            unfold custCost
            refine integral_congr_ae (ae_of_all _ fun t => ?_)
            dsimp [P₁]
            by_cases ht : t ∈ Set.Ico (3 * ((k : ℝ) + 1) - 1) (3 * ((k : ℝ) + 1))
            · simp [Set.indicator_of_mem ht, Set.indicator_of_mem (hsub ht)]
            · simp [Set.indicator_of_notMem ht]
          rw [hcon, hG1 k]
        have h_zero : ∀ k, M + 1 ≤ k → ∫ t in (0 : ℝ)..T, P₁.f k t = 0 := by
          intro k hk
          have hk1 : (M : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
          have hcon : Set.EqOn (P₁.f k) (fun _ => (0 : ℝ)) (Set.uIcc 0 T) := by
            intro t ht
            rw [Set.uIcc_of_le hT] at ht
            dsimp [P₁]
            apply Set.indicator_of_notMem
            intro hmem
            linarith [hmem.1, ht.2, hT_lt, hk1]
          rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_zero]
        have hM_le_1 : ∫ t in (0 : ℝ)..T, P₁.f M t ≤ 1 := by
          rw [intervalIntegral.integral_of_le hT]
          have hle : ∫ t in Set.Ioc 0 T, P₁.f M t ≤ ∫ t, P₁.f M t :=
            setIntegral_le_integral (P₁.f_integrable M) (ae_of_all _ (P₁.f_nonneg M))
          have hc : ∫ t, P₁.f M t = custCost P₁ M := rfl
          linarith [hG1 M]
        have h_nn : ∀ k, 0 ≤ ∫ t in (0 : ℝ)..T, P₁.f k t := fun k =>
          intervalIntegral.integral_nonneg hT fun t _ => P₁.f_nonneg k t
        rw [hsum_int]
        refine ⟨?_, ?_⟩
        · calc (M : ℝ) = ∑ _k ∈ Finset.range M, (1 : ℝ) := by simp
            _ = ∑ k ∈ Finset.range M, ∫ t in (0 : ℝ)..T, P₁.f k t :=
              Finset.sum_congr rfl fun k hk => (h_eq1 k hk).symm
            _ ≤ ∑ k ∈ Finset.range N, ∫ t in (0 : ℝ)..T, P₁.f k t :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM_le_N)
                fun k _ _ => h_nn k
        · calc ∑ k ∈ Finset.range N, ∫ t in (0 : ℝ)..T, P₁.f k t
              ≤ ∑ k ∈ Finset.range (max N (M + 1)), ∫ t in (0 : ℝ)..T, P₁.f k t :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
                  fun k _ _ => h_nn k
            _ = ∑ k ∈ Finset.range (M + 1), ∫ t in (0 : ℝ)..T, P₁.f k t := by
                rw [← Finset.sum_subset (Finset.range_mono (le_max_right _ _))]
                intro k hk hkn
                rw [Finset.mem_range] at hkn
                exact h_zero k (not_lt.mp hkn)
            _ = (∑ k ∈ Finset.range M, ∫ t in (0 : ℝ)..T, P₁.f k t) +
                  ∫ t in (0 : ℝ)..T, P₁.f M t := Finset.sum_range_succ _ _
            _ = (M : ℝ) + ∫ t in (0 : ℝ)..T, P₁.f M t := by
                rw [Finset.sum_congr rfl h_eq1]; simp
            _ ≤ (M : ℝ) + 1 := by linarith
      have hlow : Tendsto (fun T : ℝ => (⌊T / 3⌋₊ : ℝ) / T) atTop (𝓝 (1 / 3)) := by
        simpa [one_div] using tendsto_floor_mul_const_ratio (by norm_num : (0 : ℝ) < 3)
      have hhigh : Tendsto (fun T : ℝ => ((⌊T / 3⌋₊ : ℝ) + 1) / T) atTop (𝓝 (1 / 3)) := by
        have h := hlow.add (tendsto_const_nhds.div_atTop tendsto_id :
          Tendsto (fun T : ℝ => (1 : ℝ) / T) atTop (𝓝 0))
        rw [add_zero] at h
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        field_simp [hT.ne']
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (hbr_P₁ hT.le).1 hT.le
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (hbr_P₁ hT.le).2 hT.le

end HeymanStidhamAndStidham

/-! ## Section 2: Continuous-Time `Brumelle '71` Remaining Work in System (`V(t)`) -/

section BrumelleWorkInSystem

/-- Remaining **work in system** contributed by customer `k` at time `t : ℝ` (Brumelle '71):
- `s k` while waiting in queue on `[a k, a k + wq k)`;
- remaining service `(a k + wq k + s k) - t` while in service on `[a k + wq k, a k + wq k + s k)`;
- `0` outside `[a k, a k + wq k + s k)`. -/
noncomputable def sysWorkDensity (a wq s : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  if a k ≤ t ∧ t < a k + wq k then s k
  else if a k + wq k ≤ t ∧ t < a k + wq k + s k then (a k + wq k + s k) - t
  else 0

/-- Remaining **queue-only work** contributed by customer `k` at time `t : ℝ` (`s k` on
`[a k, a k + wq k)` only, omitting remaining work of customers currently in service). -/
noncomputable def queueWorkDensity (a wq s : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  if a k ≤ t ∧ t < a k + wq k then s k else 0

/-- Remaining **in-service work** contributed by customer `k` at time `t : ℝ`
(`(a k + wq k + s k) - t` on `[a k + wq k, a k + wq k + s k)`). -/
noncomputable def inServiceWorkDensity (a wq s : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  if a k + wq k ≤ t ∧ t < a k + wq k + s k then (a k + wq k + s k) - t else 0

/-- Exact pointwise work-in-system decomposition:
`sysWorkDensity = queueWorkDensity + inServiceWorkDensity`. -/
theorem sysWorkDensity_eq_queue_add_inService (a wq s : ℕ → ℝ) (_hwq : ∀ k, 0 ≤ wq k)
    (k : ℕ) (t : ℝ) :
    sysWorkDensity a wq s k t = queueWorkDensity a wq s k t + inServiceWorkDensity a wq s k t := by
  unfold sysWorkDensity queueWorkDensity inServiceWorkDensity
  by_cases hq : a k ≤ t ∧ t < a k + wq k
  · have hnot : ¬ (a k + wq k ≤ t ∧ t < a k + wq k + s k) := fun h => by linarith [hq.2, h.1]
    simp [hq, hnot]
  · simp [hq]

/-- Remaining system work density `sysWorkDensity` is nonnegative when service times `s k ≥ 0`. -/
lemma sysWorkDensity_nonneg (a wq s : ℕ → ℝ) (hs : ∀ k, 0 ≤ s k) (k : ℕ) (t : ℝ) :
    0 ≤ sysWorkDensity a wq s k t := by
  unfold sysWorkDensity
  split_ifs with h1 h2
  · exact hs k
  · linarith [h2.2]
  · norm_num

/-- Customer `k`'s remaining system work vanishes outside `[a k, a k + wq k + s k)`. -/
lemma sysWorkDensity_supp (a wq s : ℕ → ℝ) (hwq : ∀ k, 0 ≤ wq k) (hs : ∀ k, 0 ≤ s k)
    (k : ℕ) (t : ℝ) (ht : t ∉ Set.Ico (a k) (a k + (wq k + s k))) :
    sysWorkDensity a wq s k t = 0 := by
  unfold sysWorkDensity
  have hnot1 : ¬ (a k ≤ t ∧ t < a k + wq k) := fun h =>
    ht ⟨h.1, by linarith [h.2, hs k]⟩
  have hnot2 : ¬ (a k + wq k ≤ t ∧ t < a k + wq k + s k) := fun h =>
    ht ⟨by linarith [h.1, hwq k], by linarith [h.2]⟩
  simp [hnot1, hnot2]

/-- Each customer's queue-only work density is Lebesgue-integrable. -/
lemma integrable_queueWorkDensity (a wq s : ℕ → ℝ) (k : ℕ) :
    Integrable (queueWorkDensity a wq s k) := by
  have heq : queueWorkDensity a wq s k =
      Set.indicator (Set.Ico (a k) (a k + wq k)) (fun _ => s k) := by
    ext t
    unfold queueWorkDensity
    by_cases h : a k ≤ t ∧ t < a k + wq k <;> simp [Set.mem_Ico, h]
  rw [heq]
  exact (integrableOn_const (by simp [Real.volume_Ico])).integrable_indicator measurableSet_Ico

/-- Each customer's remaining in-service work density is Lebesgue-integrable. -/
lemma integrable_inServiceWorkDensity (a wq s : ℕ → ℝ) (k : ℕ) :
    Integrable (inServiceWorkDensity a wq s k) := by
  let c := a k + wq k
  let d := a k + wq k + s k
  have heq : inServiceWorkDensity a wq s k =
      Set.indicator (Set.Ico c d) (fun t => d - t) := by
    ext t
    unfold inServiceWorkDensity
    by_cases h : c ≤ t ∧ t < d <;> simp [c, d, Set.mem_Ico, h]
  rw [heq]
  have hcont : ContinuousOn (fun t : ℝ => d - t) (Set.Icc c d) :=
    (continuous_const.sub continuous_id).continuousOn
  exact (hcont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).integrable_indicator
    measurableSet_Ico

/-- Exact Lebesgue integral of queue-only work density: `∫ t, queueWorkDensity = s_k * w_{q,k}`. -/
theorem integral_queueWorkDensity (a wq s : ℕ → ℝ) (hwq : ∀ k, 0 ≤ wq k) (k : ℕ) :
    ∫ t, queueWorkDensity a wq s k t = s k * wq k := by
  have heq : queueWorkDensity a wq s k =
      Set.indicator (Set.Ico (a k) (a k + wq k)) (fun _ => s k) := by
    ext t
    unfold queueWorkDensity
    by_cases h : a k ≤ t ∧ t < a k + wq k <;> simp [Set.mem_Ico, h]
  rw [heq, MeasureTheory.integral_indicator measurableSet_Ico, setIntegral_const, Measure.real_def,
    Real.volume_Ico, ENNReal.toReal_ofReal (by linarith [hwq k]), smul_eq_mul]
  ring

/-- Exact Lebesgue integral of remaining in-service work density:
`∫ t, inServiceWorkDensity = s_k^2 / 2`. -/
theorem integral_inServiceWorkDensity (a wq s : ℕ → ℝ) (hs : ∀ k, 0 ≤ s k) (k : ℕ) :
    ∫ t, inServiceWorkDensity a wq s k t = (s k) ^ 2 / 2 := by
  let c := a k + wq k
  let d := a k + wq k + s k
  have hcd : c ≤ d := by dsimp [c, d]; linarith [hs k]
  have heq : inServiceWorkDensity a wq s k =
      Set.indicator (Set.Ico c d) (fun t => d - t) := by
    ext t
    unfold inServiceWorkDensity
    by_cases h : c ≤ t ∧ t < d <;> simp [c, d, Set.mem_Ico, h]
  rw [heq, MeasureTheory.integral_indicator measurableSet_Ico, setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hcd]
  let F : ℝ → ℝ := fun t => -((d - t) ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.uIcc c d, HasDerivAt F (d - t) t := fun t _ => by
    have hinner : HasDerivAt (fun x : ℝ => d - x) (-1) t := by
      rw [show (-1 : ℝ) = 0 - 1 by norm_num]
      exact (hasDerivAt_const t d).sub (hasDerivAt_id t)
    have hneg := ((hinner.pow 2).div_const (2 : ℝ)).neg
    convert hneg using 1
    ring
  have hint : IntervalIntegrable (fun t => d - t) volume c d :=
    (continuous_const.sub continuous_id).intervalIntegrable c d
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F, c, d]
  ring

/-- **Brumelle '71 Per-Customer System Work Integral (`integral_sysWorkDensity`):**
`∫ t, sysWorkDensity a wq s k t = s_k * w_{q,k} + s_k^2 / 2`. -/
theorem integral_sysWorkDensity (a wq s : ℕ → ℝ) (hwq : ∀ k, 0 ≤ wq k) (hs : ∀ k, 0 ≤ s k)
    (k : ℕ) :
    ∫ t, sysWorkDensity a wq s k t = s k * wq k + (s k) ^ 2 / 2 := by
  have heq : sysWorkDensity a wq s k =
      fun t => queueWorkDensity a wq s k t + inServiceWorkDensity a wq s k t := by
    ext t
    exact sysWorkDensity_eq_queue_add_inService a wq s hwq k t
  rw [heq, integral_add (integrable_queueWorkDensity a wq s k) (integrable_inServiceWorkDensity a wq s k),
    integral_queueWorkDensity a wq s hwq k, integral_inServiceWorkDensity a wq s hs k]

/-- Construct the `ContCostProcess` corresponding to Brumelle '71 remaining work in system. -/
noncomputable def sysWorkProcess (S : ContArrivalStream) (wq s : ℕ → ℝ)
    (hwq : ∀ k, 0 ≤ wq k) (hs : ∀ k, 0 ≤ s k) : ContCostProcess S where
  w := fun k => wq k + s k
  w_nonneg := fun k => add_nonneg (hwq k) (hs k)
  f := sysWorkDensity S.a wq s
  f_nonneg := sysWorkDensity_nonneg S.a wq s hs
  f_supp := sysWorkDensity_supp S.a wq s hwq hs
  f_integrable := fun k => by
    have heq : sysWorkDensity S.a wq s k =
        fun t => queueWorkDensity S.a wq s k t + inServiceWorkDensity S.a wq s k t := by
      ext t
      exact sysWorkDensity_eq_queue_add_inService S.a wq s hwq k t
    rw [heq]
    exact (integrable_queueWorkDensity S.a wq s k).add (integrable_inServiceWorkDensity S.a wq s k)

/-- **Continuous-Time `Brumelle '71` Theorem (`brumelle71_continuous_work_in_system_limit`):**
If `arrCount S T / T → r` (`0 ≤ r`), `(1 / n) ∑_{k < n} (s_k w_{q,k} + s_k^2 / 2) → M_V`, and
`(w_{q,k} + s_k) / a_k → 0` (whenever `r > 0`), then the continuous time-average remaining work in
system satisfies:
`(1 / T) ∫ t in 0..T, ∑' k, sysWorkDensity S.a wq s k t → r * M_V`. -/
theorem brumelle71_continuous_work_in_system_limit (S : ContArrivalStream) (wq s : ℕ → ℝ)
    (hwq : ∀ k, 0 ≤ wq k) (hs : ∀ k, 0 ≤ s k) {r M_V : ℝ} (hr0 : 0 ≤ r)
    (hRate : Tendsto (fun T : ℝ => (arrCount S T : ℝ) / T) atTop (𝓝 r))
    (hMoment : Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n, (s k * wq k + (s k) ^ 2 / 2)) / (n : ℝ)) atTop (𝓝 M_V))
    (hBoundary : r = 0 ∨ Tendsto (fun k : ℕ => (wq k + s k) / S.a k) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, ∑' k : ℕ, sysWorkDensity S.a wq s k t)
      atTop (𝓝 (r * M_V)) := by
  have hCost : Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n, custCost (sysWorkProcess S wq s hwq hs) k) / (n : ℝ))
      atTop (𝓝 M_V) := by
    refine hMoment.congr fun n => ?_
    congr 1
    exact Finset.sum_congr rfl fun k _ => (integral_sysWorkDensity S.a wq s hwq hs k).symm
  exact heyman_stidham80_continuous_H_eq_lambda_G (sysWorkProcess S wq s hwq hs) hr0 hRate hCost
    hBoundary

/-- **Brumelle '71 Covariance Decomposition Identity (`brumelle71_covariance_decomposition`):**
For any finite probability distribution `p` (`∑ i, p i = 1`) and any `(S, W_q)`,
`λ E[S W_q + S^2 / 2] = λ (E[S] E[W_q] + E[S^2] / 2) + λ Cov(S, W_q)`. -/
theorem brumelle71_covariance_decomposition {ι : Type*} [Fintype ι] (p : ι → ℚ)
    (hp_sum : ∑ i, p i = 1) (S Wq : ι → ℚ) (lam : ℚ) :
    let ES := ∑ i, p i * S i
    let EWq := ∑ i, p i * Wq i
    let ES2 := ∑ i, p i * (S i) ^ 2
    let cov := ∑ i, p i * (S i - ES) * (Wq i - EWq)
    let EV := lam * ∑ i, p i * (S i * Wq i + (S i) ^ 2 / 2)
    let EV_naive := lam * (ES * EWq + ES2 / 2)
    cov = (∑ i, p i * S i * Wq i) - ES * EWq ∧
      EV = EV_naive + lam * cov := by
  intro ES EWq ES2 cov EV EV_naive
  have hcov : cov = (∑ i, p i * S i * Wq i) - ES * EWq := by
    dsimp [cov]
    have hexp : ∀ i : ι, p i * (S i - ES) * (Wq i - EWq) =
        p i * S i * Wq i - EWq * (p i * S i) - ES * (p i * Wq i) + (ES * EWq) * p i := by
      intro i; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ i, p i * S i * Wq i) - EWq * ES - ES * EWq + (ES * EWq) * (∑ i, p i) = _
    rw [hp_sum]
    ring
  refine ⟨hcov, ?_⟩
  rw [hcov]
  dsimp [EV, EV_naive, ES2]
  have hsplit : ∑ i, p i * (S i * Wq i + (S i) ^ 2 / 2) =
      (∑ i, p i * S i * Wq i) + (∑ i, p i * (S i) ^ 2) / 2 := by
    have hpt : ∀ i : ι, p i * (S i * Wq i + (S i) ^ 2 / 2) =
        p i * S i * Wq i + (p i * (S i) ^ 2) / 2 := fun i => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [hsplit]
  ring

/-- `G/G/1` FCFS Lindley waiting-time specification (`wq 0 = 0` and
`wq (k + 1) = max 0 (wq k + s k - (a (k + 1) - a k))`). -/
def IsGG1Lindley (a wq s : ℕ → ℝ) : Prop :=
  wq 0 = 0 ∧ ∀ k : ℕ, wq (k + 1) = max 0 (wq k + s k - (a (k + 1) - a k))

/-- Customer `k`'s departure time `a k + wq k + s k`. -/
def departTime (a wq s : ℕ → ℝ) (k : ℕ) : ℝ := a k + wq k + s k

/-- Virtual waiting time at time `t ≥ 0` in a `G/G/1` queue: remaining time until the last arrival
at or before `t` finishes service (or `0` if empty). -/
noncomputable def gg1VirtualWait (S : ContArrivalStream) (wq s : ℕ → ℝ) (t : ℝ) : ℝ :=
  if _h : arrCount S t = 0 then 0
  else max 0 (departTime S.a wq s (arrCount S t - 1) - t)

/-- Departure times are monotone under the `G/G/1` FCFS Lindley recurrence. -/
lemma departTime_mono_of_gg1 (S : ContArrivalStream) {wq s : ℕ → ℝ}
    (hgg1 : IsGG1Lindley S.a wq s) (hs : ∀ k, 0 ≤ s k) :
    Monotone (departTime S.a wq s) := by
  refine monotone_nat_of_le_succ fun k => ?_
  have hlin := hgg1.2 k
  have hle : wq k + s k - (S.a (k + 1) - S.a k) ≤ wq (k + 1) := by
    rw [hlin]
    exact le_max_right _ _
  have hs1 := hs (k + 1)
  unfold departTime
  linarith

/-- **Brumelle '71 `G/G/1` Virtual Waiting Time Identity (`brumelle71_gg1_virtual_wait_eq_system_work`):**
In any `G/G/1` FCFS queue starting empty (`wq 0 = 0`), at EVERY time `t ≥ 0`, the total remaining
work in system `∑' k, sysWorkDensity S.a wq s k t` equals the exact `G/G/1` virtual waiting time
`gg1VirtualWait S wq s t`. -/
theorem brumelle71_gg1_virtual_wait_eq_system_work (S : ContArrivalStream) {wq s : ℕ → ℝ}
    (hgg1 : IsGG1Lindley S.a wq s) (hs : ∀ k, 0 ≤ s k) {t : ℝ} (_ht : 0 ≤ t) :
    (∑' k : ℕ, sysWorkDensity S.a wq s k t) = gg1VirtualWait S wq s t := by
  let N := arrCount S t
  have hfin : (∑' k : ℕ, sysWorkDensity S.a wq s k t) =
      ∑ k ∈ Finset.range N, sysWorkDensity S.a wq s k t := by
    refine tsum_eq_sum fun k hk => ?_
    rw [Finset.mem_range, not_lt] at hk
    have hgt := lt_arr_of_arrCount_le S t hk
    have hwq_nn : ∀ j, 0 ≤ wq j := fun j => by
      cases j with
      | zero => rw [hgg1.1]
      | succ m => rw [hgg1.2]; exact le_max_left _ _
    exact sysWorkDensity_supp S.a wq s hwq_nn hs k t (fun hmem => by linarith [hmem.1])
  rw [hfin]
  unfold gg1VirtualWait
  by_cases hN0 : N = 0
  · have hN0' : arrCount S t = 0 := hN0
    dsimp only [N]
    simp [hN0']
  · have hN0' : arrCount S t ≠ 0 := hN0
    rw [dite_eq_right_of_eq_false (eq_false hN0')]
    let m := N - 1
    have hm_lt : m < N := Nat.sub_lt (Nat.pos_of_ne_zero hN0) Nat.zero_lt_one
    have hN_eq : N = m + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hN0)).symm
    have hdep_mono := departTime_mono_of_gg1 S hgg1 hs
    by_cases hdone : departTime S.a wq s m ≤ t
    · have hzero_all : ∀ k ∈ Finset.range N, sysWorkDensity S.a wq s k t = 0 := fun k hk => by
        have hk_le : k ≤ m := by rw [Finset.mem_range] at hk; omega
        have hk_dep : departTime S.a wq s k ≤ t := (hdep_mono hk_le).trans hdone
        unfold departTime at hk_dep
        unfold sysWorkDensity
        split_ifs with h1 h2
        · linarith [h1.2, hs k]
        · linarith [h2.2]
        · rfl
      rw [Finset.sum_eq_zero hzero_all, max_eq_left (by linarith)]
    · push Not at hdone
      have hex : ∃ j : ℕ, j < N ∧ t < departTime S.a wq s j := ⟨m, hm_lt, hdone⟩
      let j := Nat.find hex
      have hj_spec : j < N ∧ t < departTime S.a wq s j := Nat.find_spec hex
      have hj_le_m : j ≤ m := by omega
      have hj_min : ∀ k < j, departTime S.a wq s k ≤ t := fun k hk => by
        by_contra hlt
        push Not at hlt
        have hfind := Nat.find_min hex hk
        exact hfind ⟨hk.trans hj_spec.1, hlt⟩
      have h_before : ∀ k ∈ Finset.range j, sysWorkDensity S.a wq s k t = 0 := fun k hk => by
        rw [Finset.mem_range] at hk
        have hk_dep := hj_min k hk
        unfold departTime at hk_dep
        unfold sysWorkDensity
        split_ifs with h1 h2
        · linarith [h1.2, hs k]
        · linarith [h2.2]
        · rfl
      have haj_le : S.a j ≤ t := (arr_le_iff_lt_arrCount S t j).mpr hj_spec.1
      have hj_start : S.a j + wq j ≤ t := by
        rcases Nat.eq_zero_or_pos j with hj0 | hjpos
        · rw [hj0, hgg1.1, add_zero]
          rwa [hj0] at haj_le
        · let j' := j - 1
          have hj_eq : j = j' + 1 := (Nat.sub_add_cancel hjpos).symm
          have hdep_prev : departTime S.a wq s j' ≤ t := hj_min j' (by omega)
          have hlin := hgg1.2 j'
          rw [hj_eq, hlin]
          have hmax : S.a (j' + 1) + max 0 (wq j' + s j' - (S.a (j' + 1) - S.a j')) =
              max (S.a (j' + 1)) (departTime S.a wq s j') := by
            unfold departTime
            rcases le_total 0 (wq j' + s j' - (S.a (j' + 1) - S.a j')) with h | h
            · rw [max_eq_right h, max_eq_right (by linarith)]
              ring
            · rw [max_eq_left h, max_eq_left (by linarith)]
              ring
          rw [hmax]
          rw [hj_eq] at haj_le
          exact max_le haj_le hdep_prev
      have hj_val : sysWorkDensity S.a wq s j t = departTime S.a wq s j - t := by
        unfold sysWorkDensity
        have hnot1 : ¬ (S.a j ≤ t ∧ t < S.a j + wq j) := fun h => by linarith [h.2, hj_start]
        have h2 : S.a j + wq j ≤ t ∧ t < S.a j + wq j + s j :=
          ⟨hj_start, by simpa [departTime] using hj_spec.2⟩
        simp [hnot1, h2, departTime]
      have h_after : ∀ k, j < k → k < N →
          sysWorkDensity S.a wq s k t = departTime S.a wq s k - departTime S.a wq s (k - 1) := by
        intro k hjk hkN
        have hak_le : S.a k ≤ t := (arr_le_iff_lt_arrCount S t k).mpr hkN
        have hkm1_pos : 1 ≤ k := by omega
        have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hkm1_pos).symm
        have hprev_dep : t < departTime S.a wq s (k - 1) :=
          lt_of_lt_of_le hj_spec.2 (hdep_mono (by omega))
        have hlin := hgg1.2 (k - 1)
        rw [← hk_eq] at hlin
        have hstart_eq : S.a k + wq k = departTime S.a wq s (k - 1) := by
          rw [hlin]
          unfold departTime at hprev_dep ⊢
          have hpos : 0 < wq (k - 1) + s (k - 1) - (S.a k - S.a (k - 1)) := by linarith
          rw [max_eq_right hpos.le]
          ring
        have h1 : S.a k ≤ t ∧ t < S.a k + wq k := ⟨hak_le, by rw [hstart_eq]; exact hprev_dep⟩
        have hsys : sysWorkDensity S.a wq s k t = s k := by
          unfold sysWorkDensity
          simp [h1]
        have hdiff : departTime S.a wq s k - departTime S.a wq s (k - 1) = s k := by
          unfold departTime at hstart_eq ⊢
          linarith
        rw [hsys, hdiff]
      -- Telescope over `k ∈ [j, m]`:
      have hsplit1 : Finset.range N = Finset.range j ∪ Finset.Ico j N := by
        ext k
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      have hdisj1 : Disjoint (Finset.range j) (Finset.Ico j N) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rw [Finset.mem_range] at hk1
        rw [Finset.mem_Ico] at hk2
        omega
      rw [hsplit1, Finset.sum_union hdisj1, Finset.sum_eq_zero h_before, zero_add]
      have hIco : Finset.Ico j N = insert j (Finset.Ico (j + 1) N) := by
        ext k
        simp only [Finset.mem_insert, Finset.mem_Ico]
        omega
      have hj_not : j ∉ Finset.Ico (j + 1) N := by simp
      rw [hIco, Finset.sum_insert hj_not, hj_val]
      have htele :
          ∑ k ∈ Finset.Ico (j + 1) N, sysWorkDensity S.a wq s k t =
            departTime S.a wq s m - departTime S.a wq s j := by
        have hcon :
            ∑ k ∈ Finset.Ico (j + 1) N, sysWorkDensity S.a wq s k t =
              ∑ k ∈ Finset.Ico (j + 1) N, (departTime S.a wq s k - departTime S.a wq s (k - 1)) :=
          Finset.sum_congr rfl fun k hk =>
            h_after k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
        rw [hcon]
        have hlen : ∀ b : ℕ, j < b →
            ∑ k ∈ Finset.Ico (j + 1) b, (departTime S.a wq s k - departTime S.a wq s (k - 1)) =
              departTime S.a wq s (b - 1) - departTime S.a wq s j := by
          intro b hb
          induction b with
          | zero => omega
          | succ b ih =>
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb) with hjb | hjb
            · have hb_eq : b = j := by omega
              subst hb_eq
              simp
            · have hIco_succ : Finset.Ico (j + 1) (b + 1) =
                  insert b (Finset.Ico (j + 1) b) := by
                ext k
                simp only [Finset.mem_insert, Finset.mem_Ico]
                omega
              have hb_not : b ∉ Finset.Ico (j + 1) b := by simp
              rw [hIco_succ, Finset.sum_insert hb_not, ih (by omega)]
              have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel (by omega)
              simp only [Nat.add_sub_cancel]
              ring
        exact hlen N hj_spec.1
      rw [htele, max_eq_right (by linarith : 0 ≤ departTime S.a wq s m - t)]
      ring

/-- **Brumelle '71 `G/G/c` (`c ≥ 2`) System-Work vs. Queue-Only-Work Separation
(`brumelle71_ggc_system_vs_queue_work_separation`):**
For a `2`-server system with deterministic arrivals `a_k = k`, zero queue wait `w_q = 0`, and unit
service times `s_k = 1`, the queue-only work is identically `0` (`E[V_q] = 0`), whereas the remaining
*work in system* `V(t)` averages to `1 / 2 > 0` (`E[V] = λ E[S W_q + S^2 / 2] = 1 / 2`). -/
theorem brumelle71_ggc_system_vs_queue_work_separation :
    let S : ContArrivalStream :=
      { a := fun k => (k : ℝ)
        nonneg_zero := by norm_num
        mono := fun _ _ h => Nat.cast_le.mpr h
        tendsto_atTop := tendsto_natCast_atTop_atTop }
    let wq : ℕ → ℝ := fun _ => 0
    let s : ℕ → ℝ := fun _ => 1
    (∀ k t, queueWorkDensity S.a wq s k t = 0) ∧
    (∀ k, ∫ t, queueWorkDensity S.a wq s k t = 0) ∧
    Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, ∑' k : ℕ, sysWorkDensity S.a wq s k t)
      atTop (𝓝 (1 / 2)) ∧
    (0 : ℝ) < 1 / 2 := by
  intro S wq s
  have hwq : ∀ k, 0 ≤ wq k := fun _ => le_rfl
  have hs : ∀ k, 0 ≤ s k := fun _ => zero_le_one
  refine ⟨fun k t => ?_, fun k => ?_, ?_, by norm_num⟩
  · unfold queueWorkDensity
    simp [wq]
  · rw [integral_queueWorkDensity S.a wq s hwq k]
    dsimp [s, wq]
    norm_num
  · have hcnt_eq : ∀ {T : ℝ}, 0 ≤ T → arrCount S T = ⌊T⌋₊ + 1 := by
      intro T hT
      have heq : {k : ℕ | S.a k ≤ T} = Finset.range (⌊T⌋₊ + 1) := by
        ext k
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, S]
        exact (Nat.le_floor_iff hT).symm.trans Nat.lt_succ_iff.symm
      rw [arrCount, heq, Set.ncard_coe_finset, Finset.card_range]
    have hRate : Tendsto (fun T : ℝ => (arrCount S T : ℝ) / T) atTop (𝓝 1) := by
      have h1 := (tendsto_floor_mul_const_ratio one_pos).add
        (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun T : ℝ => (1 : ℝ) / T) atTop (𝓝 0))
      rw [inv_one, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hcnt : arrCount S T = ⌊T⌋₊ + 1 := hcnt_eq hT.le
      dsimp only [S] at hcnt ⊢
      rw [hcnt, div_one]
      push_cast
      field_simp [hT.ne']
    have hMom : Tendsto (fun n : ℕ =>
        (∑ k ∈ Finset.range n, (s k * wq k + (s k) ^ 2 / 2)) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [s, wq, hn0]
    have hB : Tendsto (fun k : ℕ => (wq k + s k) / S.a k) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with k _
      simp [S, wq, s]
    simpa using brumelle71_continuous_work_in_system_limit S wq s hwq hs zero_le_one hRate hMom
      (Or.inr hB)

/-- **Concrete `Brumelle '71` Covariance-Correction Witness (`E[V] = 23 / 16 ≠ naive 2`):**
On a periodic arrival stream `a_k = k` (`λ = 1`) with alternating `(S, W_q)` pairs:
- even arrivals `k = 2m`: `(S, W_q) = (1 / 2, 3 / 2)` (`S W_q + S^2 / 2 = 7 / 8`),
- odd arrivals `k = 2m + 1`: `(S, W_q) = (2, 0)` (`S W_q + S^2 / 2 = 2`),
we verify BOTH:
1. Exact rational probability decomposition: `E[S] = 5 / 4`, `E[W_q] = 3 / 4`, `E[S^2] / 2 = 17 / 16`,
   naive independence value `λ (E[S] E[W_q] + E[S^2] / 2) = 2`, covariance penalty
   `λ Cov(S, W_q) = -9 / 16`, and exact work in system `E[V] = 23 / 16 = 2 - 9 / 16 ≠ 2`;
2. Genuine continuous-time Lebesgue-integral sample-path convergence:
   `(1 / T) ∫ t in 0..T, ∑' k, sysWorkDensity S.a wq s k t → 23 / 16`. -/
theorem brumelle71_exact_23_16_covariance_witness :
    let p : Fin 2 → ℚ := fun _ => 1 / 2
    let S_q : Fin 2 → ℚ := ![1 / 2, 2]
    let W_q : Fin 2 → ℚ := ![3 / 2, 0]
    let ES : ℚ := ∑ i, p i * S_q i
    let EWq : ℚ := ∑ i, p i * W_q i
    let ES2 : ℚ := ∑ i, p i * (S_q i) ^ 2
    let lamCov : ℚ := 1 * ∑ i, p i * (S_q i - ES) * (W_q i - EWq)
    let EV_naive : ℚ := 1 * (ES * EWq + ES2 / 2)
    let EV : ℚ := 1 * ∑ i, p i * (S_q i * W_q i + (S_q i) ^ 2 / 2)
    (ES = 5 / 4 ∧ EWq = 3 / 4 ∧ ES2 / 2 = 17 / 16 ∧
      EV_naive = 2 ∧ lamCov = -(9 / 16) ∧ EV = 23 / 16 ∧ EV = EV_naive + lamCov ∧ EV ≠ 2) ∧
    (let S : ContArrivalStream :=
      { a := fun k => (k : ℝ)
        nonneg_zero := by norm_num
        mono := fun _ _ h => Nat.cast_le.mpr h
        tendsto_atTop := tendsto_natCast_atTop_atTop }
     let wq : ℕ → ℝ := fun k => if k % 2 = 0 then 3 / 2 else 0
     let s : ℕ → ℝ := fun k => if k % 2 = 0 then 1 / 2 else 2
     Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, ∑' k : ℕ, sysWorkDensity S.a wq s k t)
       atTop (𝓝 (23 / 16))) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · let S : ContArrivalStream :=
      { a := fun k => (k : ℝ)
        nonneg_zero := by norm_num
        mono := fun _ _ h => Nat.cast_le.mpr h
        tendsto_atTop := tendsto_natCast_atTop_atTop }
    let wq : ℕ → ℝ := fun k => if k % 2 = 0 then 3 / 2 else 0
    let s : ℕ → ℝ := fun k => if k % 2 = 0 then 1 / 2 else 2
    have hwq : ∀ k, 0 ≤ wq k := fun k => by dsimp [wq]; split_ifs <;> norm_num
    have hs : ∀ k, 0 ≤ s k := fun k => by dsimp [s]; split_ifs <;> norm_num
    have hcnt_eq : ∀ {T : ℝ}, 0 ≤ T → arrCount S T = ⌊T⌋₊ + 1 := by
      intro T hT
      have heq : {k : ℕ | S.a k ≤ T} = Finset.range (⌊T⌋₊ + 1) := by
        ext k
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, S]
        exact (Nat.le_floor_iff hT).symm.trans Nat.lt_succ_iff.symm
      rw [arrCount, heq, Set.ncard_coe_finset, Finset.card_range]
    have hRate : Tendsto (fun T : ℝ => (arrCount S T : ℝ) / T) atTop (𝓝 1) := by
      have h1 := (tendsto_floor_mul_const_ratio one_pos).add
        (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun T : ℝ => (1 : ℝ) / T) atTop (𝓝 0))
      rw [inv_one, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hcnt : arrCount S T = ⌊T⌋₊ + 1 := hcnt_eq hT.le
      dsimp only [S] at hcnt ⊢
      rw [hcnt, div_one]
      push_cast
      field_simp [hT.ne']
    let c : ℕ → ℝ := fun k => s k * wq k + (s k) ^ 2 / 2
    have hpair : ∀ m : ℕ, c (2 * m) + c (2 * m + 1) = 23 / 8 := fun m => by
      have h0 : (2 * m) % 2 = 0 := by omega
      dsimp [c, s, wq]
      simp [h0]
      norm_num
    have hsum_even : ∀ m : ℕ, ∑ k ∈ Finset.range (2 * m), c k = (m : ℝ) * (23 / 8) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
          ih, add_assoc, hpair m]
        push_cast
        ring
    have hsum_bound : ∀ n : ℕ,
        ((n / 2 : ℕ) : ℝ) * (23 / 8) ≤ ∑ k ∈ Finset.range n, c k ∧
          ∑ k ∈ Finset.range n, c k ≤ ((n / 2 : ℕ) : ℝ) * (23 / 8) + 2 := by
      intro n
      have hc_nn : ∀ k, 0 ≤ c k := fun k => by
        dsimp [c, s, wq]
        split_ifs <;> norm_num
      have hc_le2 : ∀ k, c k ≤ 2 := fun k => by
        dsimp [c, s, wq]
        split_ifs <;> norm_num
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hdiv : (2 * m) / 2 = m := by omega
        rw [hdiv, hsum_even m]
        exact ⟨le_rfl, by linarith⟩
      · have hdiv : (2 * m + 1) / 2 = m := by omega
        rw [hdiv, Finset.sum_range_succ, hsum_even m]
        exact ⟨by linarith [hc_nn (2 * m)], by linarith [hc_le2 (2 * m)]⟩
    have hhalf : Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
      have hlow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
            Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hnat : n - 1 ≤ 2 * (n / 2) := by omega
        have hr : (n : ℝ) - 2 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
          have : ((n - 1 : ℕ) : ℝ) ≤ (2 * (n / 2) : ℕ) := by exact_mod_cast hnat
          rw [Nat.cast_sub hn, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at this
          linarith
        have : (1 / 2 : ℝ) - 1 / (n : ℝ) = ((n : ℝ) - 2) / (2 * (n : ℝ)) := by
          field_simp [hn0.ne']
        rw [this]
        have hdiv := div_le_div_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
        rwa [show 2 * ((n / 2 : ℕ) : ℝ) / (2 * (n : ℝ)) = ((n / 2 : ℕ) : ℝ) / (n : ℝ) by
          field_simp [hn0.ne']] at hdiv
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hr : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
        have hdiv := div_le_div_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
        simpa [show 2 * ((n / 2 : ℕ) : ℝ) / (2 * (n : ℝ)) = ((n / 2 : ℕ) : ℝ) / (n : ℝ) by
          field_simp [hn0.ne'], show (n : ℝ) / (2 * (n : ℝ)) = 1 / 2 by field_simp [hn0.ne']] using hdiv
    have hlow_c : Tendsto (fun n : ℕ => (((n / 2 : ℕ) : ℝ) * (23 / 8)) / (n : ℝ))
        atTop (𝓝 ((1 / 2) * (23 / 8))) := by
      simpa only [mul_div_right_comm] using hhalf.mul_const (23 / 8 : ℝ)
    have hhigh_c : Tendsto (fun n : ℕ => (((n / 2 : ℕ) : ℝ) * (23 / 8) + 2) / (n : ℝ))
        atTop (𝓝 ((1 / 2) * (23 / 8))) := by
      have h := hlow_c.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ)) atTop (𝓝 0))
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    have hMom : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, c k) / (n : ℝ))
        atTop (𝓝 (23 / 16)) := by
      have h23 : (1 / 2 : ℝ) * (23 / 8) = 23 / 16 := by norm_num
      rw [h23] at hlow_c hhigh_c
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_c hhigh_c ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        exact div_le_div_of_nonneg_right (hsum_bound n).1 (Nat.cast_nonneg n)
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        exact div_le_div_of_nonneg_right (hsum_bound n).2 (Nat.cast_nonneg n)
    have hB : Tendsto (fun k : ℕ => (wq k + s k) / S.a k) atTop (𝓝 0) := by
      have h2_top : Tendsto (fun k : ℕ => (2 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2_top ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k _
        exact div_nonneg (add_nonneg (hwq k) (hs k)) (Nat.cast_nonneg k)
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hle2 : wq k + s k ≤ 2 := by dsimp [wq, s]; split_ifs <;> norm_num
        exact div_le_div_of_nonneg_right hle2 hkpos.le
    have hgoal := brumelle71_continuous_work_in_system_limit S wq s hwq hs zero_le_one hRate hMom
      (Or.inr hB)
    dsimp only [S, wq, s] at hgoal
    convert hgoal using 5
    norm_num

end BrumelleWorkInSystem

/-! ## Section 3: `Denning–Buzen '78` Operational Laws & Interactive Bottlenecks -/

section DenningBuzenOperationalLaws

/-- Finite-horizon operational observation of an interactive `K`-device queueing system over
duration `T > 0` (`Denning–Buzen '78`), recording job arrivals/completions at every device `i`,
system-level completions `C_0`, busy times `B_i`, terminal count `N`, think time `Z`, and
interactive response time `R`. -/
structure OperationalNetwork (K : ℕ) where
  -- Observation duration `T > 0`.
  duration : ℝ
  -- Observation duration is strictly positive.
  duration_pos : 0 < duration
  -- Number of interactive terminals / multiprogramming level `N > 0`.
  terminals : ℝ
  -- Terminal count is strictly positive.
  terminals_pos : 0 < terminals
  -- System-level job completions `C_0 > 0`.
  sysCompletions : ℝ
  -- System completions are strictly positive.
  sysCompletions_pos : 0 < sysCompletions
  -- Device arrival counts `A_i ≥ 0`.
  devArrivals : Fin K → ℝ
  -- Device completion counts `C_i ≥ 0`.
  devCompletions : Fin K → ℝ
  -- Device completion counts are nonnegative.
  devCompletions_nonneg : ∀ i, 0 ≤ devCompletions i
  -- Device busy times `B_i ∈ [0, T]`.
  busyTime : Fin K → ℝ
  -- Device busy time is nonnegative.
  busyTime_nonneg : ∀ i, 0 ≤ busyTime i
  -- Device busy time cannot exceed observation duration `T`.
  busyTime_le_duration : ∀ i, busyTime i ≤ duration
  -- Mean user think time `Z ≥ 0`.
  thinkTime : ℝ
  -- Think time is nonnegative.
  thinkTime_nonneg : 0 ≤ thinkTime
  -- Observed system interactive response time `R ≥ 0`.
  responseTime : ℝ
  -- Response time is nonnegative.
  responseTime_nonneg : 0 ≤ responseTime

/-- System throughput `X_0 = C_0 / T`. -/
noncomputable def opSystemThroughput {K : ℕ} (O : OperationalNetwork K) : ℝ :=
  O.sysCompletions / O.duration

/-- Device throughput `X_i = C_i / T`. -/
noncomputable def opDeviceThroughput {K : ℕ} (O : OperationalNetwork K) (i : Fin K) : ℝ :=
  O.devCompletions i / O.duration

/-- Device utilization `U_i = B_i / T`. -/
noncomputable def opUtilization {K : ℕ} (O : OperationalNetwork K) (i : Fin K) : ℝ :=
  O.busyTime i / O.duration

/-- Mean device service time per completion `S_i = B_i / C_i` (when `C_i > 0`). -/
noncomputable def opServiceTime {K : ℕ} (O : OperationalNetwork K) (i : Fin K) : ℝ :=
  O.busyTime i / O.devCompletions i

/-- Visit ratio `V_i = C_i / C_0`. -/
noncomputable def opVisitRatio {K : ℕ} (O : OperationalNetwork K) (i : Fin K) : ℝ :=
  O.devCompletions i / O.sysCompletions

/-- Device service demand per system completion `D_i = B_i / C_0`. -/
noncomputable def opServiceDemand {K : ℕ} (O : OperationalNetwork K) (i : Fin K) : ℝ :=
  O.busyTime i / O.sysCompletions

/-- Total system service demand `D = ∑_i D_i`. -/
noncomputable def opTotalDemand {K : ℕ} (O : OperationalNetwork K) : ℝ :=
  ∑ i : Fin K, opServiceDemand O i

/-- Flow-balance condition `A_i = C_i` across every device and the interactive terminal loop
`N = X_0 * (R + Z)`. -/
def HasExactFlowBalance {K : ℕ} (O : OperationalNetwork K) : Prop :=
  (∀ i, O.devArrivals i = O.devCompletions i) ∧
  O.terminals = opSystemThroughput O * (O.responseTime + O.thinkTime)

/-- System throughput `opSystemThroughput O` is strictly positive. -/
lemma opSystemThroughput_pos {K : ℕ} (O : OperationalNetwork K) : 0 < opSystemThroughput O :=
  div_pos O.sysCompletions_pos O.duration_pos

/-- Device service demand `opServiceDemand O i` is nonnegative. -/
lemma opServiceDemand_nonneg {K : ℕ} (O : OperationalNetwork K) (i : Fin K) :
    0 ≤ opServiceDemand O i :=
  div_nonneg (O.busyTime_nonneg i) O.sysCompletions_pos.le

/-- Device utilization `opUtilization O i` never exceeds `1`. -/
lemma opUtilization_le_one {K : ℕ} (O : OperationalNetwork K) (i : Fin K) :
    opUtilization O i ≤ 1 :=
  (div_le_one O.duration_pos).mpr (O.busyTime_le_duration i)

/-- **Denning–Buzen '78 Utilization & Forced-Flow Laws (`denning_buzen78_utilization_and_forced_flow`):**
- Forced Flow Law: `X_i = V_i * X_0`.
- Utilization Law: `U_i = X_0 * D_i`, and whenever `C_i > 0`, `U_i = X_i * S_i` and `D_i = V_i * S_i`. -/
theorem denning_buzen78_utilization_and_forced_flow {K : ℕ} (O : OperationalNetwork K) (i : Fin K) :
    opDeviceThroughput O i = opVisitRatio O i * opSystemThroughput O ∧
    opUtilization O i = opSystemThroughput O * opServiceDemand O i ∧
    (0 < O.devCompletions i →
      opUtilization O i = opDeviceThroughput O i * opServiceTime O i ∧
      opServiceDemand O i = opVisitRatio O i * opServiceTime O i) := by
  have hT : O.duration ≠ 0 := O.duration_pos.ne'
  have hC0 : O.sysCompletions ≠ 0 := O.sysCompletions_pos.ne'
  refine ⟨?_, ?_, fun hCi => ?_⟩
  · unfold opDeviceThroughput opVisitRatio opSystemThroughput
    field_simp [hT, hC0]
  · unfold opUtilization opSystemThroughput opServiceDemand
    field_simp [hT, hC0]
  · refine ⟨?_, ?_⟩
    · unfold opUtilization opDeviceThroughput opServiceTime
      field_simp [hT, hCi.ne']
    · unfold opServiceDemand opVisitRatio opServiceTime
      field_simp [hC0, hCi.ne']

/-- **Denning–Buzen '78 Interactive Response Time Law (`denning_buzen78_interactive_response_law`):**
Under terminal-loop Little conservation `N = X_0 * (R + Z)`, the interactive response time satisfies
`R = N / X_0 - Z`. -/
theorem denning_buzen78_interactive_response_law {K : ℕ} (O : OperationalNetwork K)
    (hLoop : O.terminals = opSystemThroughput O * (O.responseTime + O.thinkTime)) :
    O.responseTime = O.terminals / opSystemThroughput O - O.thinkTime := by
  have hX : opSystemThroughput O ≠ 0 := (opSystemThroughput_pos O).ne'
  have hdiv : O.terminals / opSystemThroughput O = O.responseTime + O.thinkTime := by
    rw [hLoop, mul_div_cancel_left₀ _ hX]
  linarith

/-- **Denning–Buzen '78 Asymptotic Interactive Bottleneck Bounds
(`denning_buzen78_interactive_bottleneck_bounds`):**
Whenever interactive response time covers at least the total system service demand (`D ≤ R`) and
utilization is bounded (`U_i ≤ 1`), for any bottleneck device `i_star : Fin K` with demand
`Dmax = D_{i_star} > 0`:
1. `X_0 ≤ 1 / Dmax` (saturation ceiling);
2. `X_0 ≤ N / (D_total + Z)` (light-load linear bound);
3. `R ≥ max (D_total) (N * Dmax - Z)` (interactive response-time lower envelope). -/
theorem denning_buzen78_interactive_bottleneck_bounds {K : ℕ} (O : OperationalNetwork K)
    (hFlow : HasExactFlowBalance O) (hResp : opTotalDemand O ≤ O.responseTime)
    (i_star : Fin K) (hDmax_pos : 0 < opServiceDemand O i_star) :
    let Dmax := opServiceDemand O i_star
    opSystemThroughput O ≤ 1 / Dmax ∧
    opSystemThroughput O ≤ O.terminals / (opTotalDemand O + O.thinkTime) ∧
    max (opTotalDemand O) (O.terminals * Dmax - O.thinkTime) ≤ O.responseTime := by
  intro Dmax
  have hX_pos : 0 < opSystemThroughput O := opSystemThroughput_pos O
  have hDmax_le_tot : Dmax ≤ opTotalDemand O :=
    Finset.single_le_sum (fun j _ => opServiceDemand_nonneg O j) (Finset.mem_univ i_star)
  have hDZ_pos : 0 < opTotalDemand O + O.thinkTime := by
    linarith [O.thinkTime_nonneg]
  have hUtil := (denning_buzen78_utilization_and_forced_flow O i_star).2.1
  have hU_le1 : opSystemThroughput O * Dmax ≤ 1 := by
    rw [← hUtil]
    exact opUtilization_le_one O i_star
  have hX_sat : opSystemThroughput O ≤ 1 / Dmax := (le_div_iff₀ hDmax_pos).mpr hU_le1
  have hLoop := hFlow.2
  have hX_light : opSystemThroughput O ≤ O.terminals / (opTotalDemand O + O.thinkTime) := by
    rw [le_div_iff₀ hDZ_pos, hLoop]
    exact mul_le_mul_of_nonneg_left (by linarith) hX_pos.le
  have hR_eq : O.responseTime = O.terminals / opSystemThroughput O - O.thinkTime :=
    denning_buzen78_interactive_response_law O hLoop
  have hR_sat : O.terminals * Dmax - O.thinkTime ≤ O.responseTime := by
    rw [hR_eq]
    have hdiv : O.terminals * Dmax ≤ O.terminals / opSystemThroughput O := by
      have hinv : Dmax ≤ (opSystemThroughput O)⁻¹ := by
        calc Dmax = 1 * Dmax := (one_mul _).symm
          _ ≤ (opSystemThroughput O)⁻¹ * (opSystemThroughput O * Dmax) := by
              rw [← mul_assoc, inv_mul_cancel₀ hX_pos.ne', one_mul]
          _ ≤ (opSystemThroughput O)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hU_le1 (inv_nonneg.mpr hX_pos.le)
          _ = (opSystemThroughput O)⁻¹ := mul_one _
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv O.terminals_pos.le
    linarith
  exact ⟨hX_sat, hX_light, max_le hResp hR_sat⟩

/-- **Denning–Buzen '78 Non-Flow-Balance Perturbation Bound
(`denning_buzen78_nonflow_balance_perturbation`):**
When exact flow balance `A_i = C_i` fails by boundary backlog `|A_i - C_i| ≤ Δ`, the device arrival
throughput `A_i / T` differs from the forced-flow prediction `V_i * X_0` by at most `Δ / T`. -/
theorem denning_buzen78_nonflow_balance_perturbation {K : ℕ} (O : OperationalNetwork K)
    (i : Fin K) {Δ : ℝ} (hΔ : |O.devArrivals i - O.devCompletions i| ≤ Δ) :
    |O.devArrivals i / O.duration - opVisitRatio O i * opSystemThroughput O| ≤ Δ / O.duration := by
  have hff := (denning_buzen78_utilization_and_forced_flow O i).1
  rw [← hff]
  unfold opDeviceThroughput
  rw [← sub_div, abs_div, abs_of_pos O.duration_pos]
  exact div_le_div_of_nonneg_right hΔ O.duration_pos.le

/-- **Denning–Buzen '78 Interactive Saturation Crossover Witness
(`denning_buzen78_bottleneck_crossover_witness`):**
In a `2`-device interactive system with service demands `D = [2, 1]` (`D_total = 3`, bottleneck
`D_max = 2`) and user think time `Z = 1`, the saturation knee is `N* = (D_total + Z) / D_max = 2`:
- At light load `N = 1 < N*`, the total-demand bound `3` dominates `N D_max - Z = 1` (`1 < 3`);
- At heavy load `N = 5 > N*` (with observed `X_0 = 1/2`), `R = N / X_0 - Z = 9`, and the
  bottleneck asymptote `N D_max - Z = 9` strictly dominates `D_total = 3` (`3 < 9`). -/
theorem denning_buzen78_bottleneck_crossover_witness :
    let D : Fin 2 → ℝ := ![2, 1]
    let Dtot : ℝ := ∑ i : Fin 2, D i
    let Dmax : ℝ := D 0
    let Z : ℝ := 1
    let Nstar : ℝ := (Dtot + Z) / Dmax
    let O_heavy : OperationalNetwork 2 :=
      { duration := 10
        duration_pos := by norm_num
        terminals := 5
        terminals_pos := by norm_num
        sysCompletions := 5
        sysCompletions_pos := by norm_num
        devArrivals := ![10, 5]
        devCompletions := ![10, 5]
        devCompletions_nonneg := fun i => by fin_cases i <;> norm_num
        busyTime := ![10, 5]
        busyTime_nonneg := fun i => by fin_cases i <;> norm_num
        busyTime_le_duration := fun i => by fin_cases i <;> norm_num
        thinkTime := 1
        thinkTime_nonneg := by norm_num
        responseTime := 9
        responseTime_nonneg := by norm_num }
    Dtot = 3 ∧ Dmax = 2 ∧ Nstar = 2 ∧
    (1 : ℝ) * Dmax - Z < Dtot ∧
    Dtot < (5 : ℝ) * Dmax - Z ∧
    HasExactFlowBalance O_heavy ∧
    opTotalDemand O_heavy = 3 ∧
    opSystemThroughput O_heavy = 1 / 2 ∧
    O_heavy.responseTime = O_heavy.terminals / opSystemThroughput O_heavy - O_heavy.thinkTime ∧
    max (opTotalDemand O_heavy)
      (O_heavy.terminals * opServiceDemand O_heavy 0 - O_heavy.thinkTime) = 9 := by
  intro D Dtot Dmax Z Nstar O_heavy
  have hDtot : Dtot = 3 := by
    dsimp [Dtot, D]
    rw [Fin.sum_univ_two]
    norm_num
  have hDmax : Dmax = 2 := rfl
  have hNstar : Nstar = 2 := by dsimp [Nstar]; rw [hDtot, hDmax]; norm_num
  have hFlow : HasExactFlowBalance O_heavy := by
    refine ⟨fun i => by fin_cases i <;> rfl, ?_⟩
    unfold opSystemThroughput
    dsimp [O_heavy]
    norm_num
  have hTot : opTotalDemand O_heavy = 3 := by
    unfold opTotalDemand opServiceDemand
    rw [Fin.sum_univ_two]
    dsimp [O_heavy]
    norm_num
  have hX0 : opSystemThroughput O_heavy = 1 / 2 := by
    unfold opSystemThroughput
    dsimp [O_heavy]
    norm_num
  have hD0 : opServiceDemand O_heavy 0 = 2 := by
    unfold opServiceDemand
    dsimp [O_heavy]
    norm_num
  refine ⟨hDtot, hDmax, hNstar, ?_, ?_, hFlow, hTot, hX0, ?_, ?_⟩
  · linarith
  · linarith
  · rw [hX0]
    dsimp [O_heavy]
    norm_num
  · rw [hTot, hD0]
    dsimp [O_heavy]
    norm_num

end DenningBuzenOperationalLaws

end PNP.BrumelleHeymanStidhamAndOperationalCore
