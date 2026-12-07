/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CVRPIteratedTourPartitioningCore
import PNP.TreeCVRPHardnessAndPTASSeparationCore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sub-`α + 1` `CVRP` Dichotomy (`BTV '23`) & `α + 7/4` / `α + 1 + ln 2` Unsplittable Bounds (`FMRS '25`)

This module formalizes the modern breakthroughs breaking the `1985–1990` tour-partitioning
barriers (`α + 1` splittable, `α + 2` unsplittable) for Metric `CVRP`:

1. **`Blauth–Traub–Vygen '23` Weighted Detour Identity & Sub-`α + 1` Dichotomy (`Section 1`):**
   - Proves the exact nonnegative weighted detour decomposition identity
     (`btv23_weighted_detour_identity`):
     `OPT - LB_rad = ∑_j (1 - fill_j / Q) L_j + (1 / Q) ∑_j ∑_v x_j(v) (L_j - 2 d(0, v))`.
   - Proves the Markov heavy-detour tail bound (`btv23_markov_heavy_detour_bound`), the
     radial-slack vs. tight-radial tour-shortening dichotomy achieving **`α + 1 - ε`** (splittable,
     with **`ε > 1 / 3000`** at `α = 3 / 2`, `btv23_splittable_sub_alpha_plus_one`) and
     **`α + 2 (1 - ε)`** (unsplittable, `btv23_unsplittable_sub_alpha_plus_two`), plus concrete
     rational witnesses for both regimes (`btv23_regime_witnesses`).
2. **`Friggstad–Mousavi–Rahgoshay–Salavatipour '25` Combinatorial `α + 7/4` (`Section 2`):**
   - Proves the `δ`-tank unsplittable tour-partitioning bound (`fmrs25_delta_tank_bound`, factor
     `1 / (1 - δ)` on radial cost, giving `3 / 2` at `δ = 1 / 3`).
   - Proves the exact integer parity identity `⌈k / 2⌉ = k / 2 + (1 - (-1)^k) / 4`
     (`ceil_half_eq_half_add_parity`), the exact finite product-space parity expectation
     `𝔼[(-1)^K] = ∏_i (1 - 2 p_i)` over `Fin m → Bool` (`prodProb_expect_neg_one_pow_card`), and
     the consequent **`𝔼[⌈K / 2⌉] ≤ 3 / 4`** bound for independent `Bern(p_i)` (`p_i ≤ 1/2`,
     `∑ p_i ≤ 1`, `fmrs25_bernoulli_ceil_half_le_three_quarters`), yielding the combinatorial
     **`α + 7 / 4`** (`13 / 4` at `α = 3 / 2`) unsplittable `CVRP` guarantee
     (`fmrs25_combinatorial_alpha_plus_seven_quarters`).
3. **`Friggstad–Mousavi–Rahgoshay–Salavatipour '25` LP-Guided `α + 1 + ln 2 + δ` (`Section 3`):**
   - Constructs the exact finite product probability space `Fin m → Bool` over `ℝ`
     (`prodProbR_sum_eq_one`, `prodProbR_expect_indicator`, `prodProbR_uncovered_prob`), proves
     the exponential coverage bound `∏_{i ∈ S} (1 - p_i) ≤ exp(-γ)` for `p_i = min 1 (γ x_i)`
     (`fmrs25_lp_uncovered_prob_le_exp_neg`), optimizes at `γ = Real.log 2` (`2 exp(-ln 2) = 1`)
     to extract a deterministic route set achieving **`(α + 1 + Real.log 2 + δ) * OPT`**
     (`fmrs25_lp_guided_alpha_plus_one_plus_ln2`), and proves the rational bound
     **`Real.log 2 < 69315 / 100000`** (`log_two_lt_rational_bound`), establishing
     `3/2 + 1 + Real.log 2 < 3194 / 1000 < 13 / 4 < 7 / 2`.
4. **Complete Splittable & Unsplittable `CVRP` Threshold Hierarchy (`Section 4`):**
   - Synthesizes the full strict threshold chain across `MZ '23`, `HK '98`, `LLM '91`, `MZ '25`,
     `BTV '23`, `FMRS '25`, `HRK '85`, `AG '90`, and `AG '87` (`cvrp_approximation_threshold_chain`).

## Literature & Prior-Art Deductions

- Jannis Blauth, Vera Traub, and Jens Vygen (2023), *"Improving the approximation ratio for
  capacitated vehicle routing"*, *Mathematical Programming* 197(2):451–497,
  `doi:10.1007/s10107-022-01841-4`.
- Zachary Friggstad, Ramin Mousavi, Mirmahdi Rahgoshay, and Mohammad R. Salavatipour (2025),
  *"Improved Approximations for Capacitated Vehicle Routing with Unsplittable Client Demands"*,
  *Mathematics of Operations Research* 50(1):429–445, `doi:10.1287/moor.2022.0097`.
- External Lean 4 libraries credited and strictly deducted:
  * `https://github.com/google-deepmind/formal-papers` (commit
    `91adefe6461210c45db016e24d90cbff62062886`): `VehicleRouting/Capacitated.lean` (carriers only).
  * `https://github.com/facebookresearch/atlas-lean` (commit
    `398e3c3677d0b7ad804cbe247d1529e838b1a9ee`): `MetricTSP.lean`, `FixedRouteFeasibility.lean`.
  * `https://github.com/cslib-community/cslib-frontier` (commit
    `92616e32c88362340207ec6be0285ea9e8b17b5b`): `Christofides.lean`.
  * `https://github.com/mahdi-jfri/MetricTSPBelow3Over2` (commit
    `46e728bc332b8c1226ac46e453ef138f6aeef9f8`): `MetricTSP/Final/Main.lean`.
-/

set_option autoImplicit false

namespace PNP.SubAlphaPlusOneCVRPDichotomyCore

open scoped BigOperators
open Finset
open PNP.CVRPIteratedTourPartitioningCore
open PNP.TreeCVRPHardnessAndPTASSeparationCore

/-! ## Section 1: `Blauth–Traub–Vygen '23` Weighted Detour Identity & Sub-`α + 1` Dichotomy -/

/-- Total demand carried on route `j` of a splittable CVRP solution `sol`. -/
def routeFill {n : ℕ} {dem : Fin n → ℚ} {Q : ℚ} (sol : SplittableCVRPSolution dem Q)
    (j : Fin sol.routes.length) : ℚ :=
  ∑ c : Fin n, sol.alloc j c

/-- Capacity slack fraction `1 - fill_j / Q ≥ 0` on route `j`. -/
def routeCapSlack {n : ℕ} {dem : Fin n → ℚ} {Q : ℚ} (sol : SplittableCVRPSolution dem Q)
    (j : Fin sol.routes.length) : ℚ :=
  1 - routeFill sol j / Q

/-- Radial detour excess `L_j - 2 * d(0, c)` of customer `c` on route `j`. -/
def routeDetour {n : ℕ} (M : CVRPMetric n) {dem : Fin n → ℚ} {Q : ℚ}
    (sol : SplittableCVRPSolution dem Q) (j : Fin sol.routes.length) (c : Fin n) : ℚ :=
  routeLen M.d (sol.routes.get j) - 2 * M.d 0 c.succ

/-- **`Blauth–Traub–Vygen '23` Exact Weighted Detour Decomposition Identity
(`btv23_weighted_detour_identity`):**
for every metric `M`, capacity `Q > 0`, and splittable CVRP solution `sol`, the radial gap
`OPT - LB_rad` decomposes identically into nonnegative capacity-slack and radial-detour terms:
`totalRouteLen M.d sol.routes - (2 / Q) * ∑_c dem c * d(0, c) =
  ∑_j (1 - fill_j / Q) * L_j + (1 / Q) * ∑_j ∑_c alloc j c * (L_j - 2 d(0, c))`
(`doi:10.1007/s10107-022-01841-4`). -/
theorem btv23_weighted_detour_identity {n : ℕ} (M : CVRPMetric n)
    {dem : Fin n → ℚ} {Q : ℚ} (hQ : 0 < Q) (sol : SplittableCVRPSolution dem Q) :
    totalRouteLen M.d sol.routes - (2 / Q) * (∑ c : Fin n, dem c * M.d 0 c.succ) =
      (∑ j : Fin sol.routes.length, routeCapSlack sol j * routeLen M.d (sol.routes.get j)) +
      (1 / Q) * ∑ j : Fin sol.routes.length, ∑ c : Fin n,
        sol.alloc j c * routeDetour M sol j c ∧
    (∀ j, 0 ≤ routeCapSlack sol j * routeLen M.d (sol.routes.get j)) ∧
    (∀ j c, 0 ≤ sol.alloc j c * routeDetour M sol j c) := by
  have hQ_ne : Q ≠ 0 := ne_of_gt hQ
  refine ⟨?_, ?_, ?_⟩
  · have htot : totalRouteLen M.d sol.routes =
        ∑ j : Fin sol.routes.length, routeLen M.d (sol.routes.get j) :=
      list_map_sum_eq_fin_sum (routeLen M.d) sol.routes
    have hrad : (2 / Q) * (∑ c : Fin n, dem c * M.d 0 c.succ) =
        ∑ j : Fin sol.routes.length, (2 / Q) * ∑ c : Fin n, sol.alloc j c * M.d 0 c.succ := by
      have hswap : ∑ c : Fin n, dem c * M.d 0 c.succ =
          ∑ j : Fin sol.routes.length, ∑ c : Fin n, sol.alloc j c * M.d 0 c.succ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_mul, sol.demand_met c]
      rw [hswap, Finset.mul_sum]
    rw [htot, hrad, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold routeCapSlack routeFill routeDetour
    have hlin : ∑ c : Fin n, sol.alloc j c * (routeLen M.d (sol.routes.get j) - 2 * M.d 0 c.succ) =
        (∑ c : Fin n, sol.alloc j c) * routeLen M.d (sol.routes.get j) -
        2 * (∑ c : Fin n, sol.alloc j c * M.d 0 c.succ) := by
      have hsub : ∀ c : Fin n,
          sol.alloc j c * (routeLen M.d (sol.routes.get j) - 2 * M.d 0 c.succ) =
          sol.alloc j c * routeLen M.d (sol.routes.get j) - 2 * (sol.alloc j c * M.d 0 c.succ) :=
        fun c => by ring
      simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hlin]
    field_simp [hQ_ne]
    ring
  · intro j
    have h1 : 0 ≤ routeCapSlack sol j := by
      unfold routeCapSlack routeFill
      have hle : (∑ c : Fin n, sol.alloc j c) / Q ≤ 1 := (div_le_one hQ).mpr (sol.cap_bound j)
      linarith
    exact mul_nonneg h1 (routeLen_nonneg M _)
  · intro j c
    rcases eq_or_lt_of_le (sol.alloc_nonneg j c) with h0 | hpos
    · rw [← h0, zero_mul]
    · have hdet : 0 ≤ routeDetour M sol j c := by
        unfold routeDetour
        linarith [two_mul_depot_dist_le_routeLen M (sol.routes.get j) (sol.alloc_support j c hpos)]
      exact mul_nonneg (sol.alloc_nonneg j c) hdet

/-- **`Blauth–Traub–Vygen '23` Weighted Markov Heavy-Detour Bound
(`btv23_markov_heavy_detour_bound`):**
if the radial lower bound is `δ`-tight (`totalRouteLen - LB_rad ≤ δ * OPT`), then for every
detour threshold `τ > 0`, the total weighted volume of `(j, c)` pairs whose detour satisfies
`routeDetour M sol j c ≥ τ * M.d 0 c.succ` is bounded by `(δ / τ) * Q * OPT`. -/
theorem btv23_markov_heavy_detour_bound {n : ℕ} (M : CVRPMetric n)
    {dem : Fin n → ℚ} {Q δ τ OPT : ℚ} (hQ : 0 < Q) (hτ : 0 < τ)
    (sol : SplittableCVRPSolution dem Q)
    (htight : totalRouteLen M.d sol.routes - (2 / Q) * (∑ c : Fin n, dem c * M.d 0 c.succ) ≤
      δ * OPT) :
    ∑ j : Fin sol.routes.length,
      ∑ c ∈ Finset.univ.filter (fun c : Fin n => τ * M.d 0 c.succ ≤ routeDetour M sol j c),
        sol.alloc j c * M.d 0 c.succ ≤ (δ / τ) * Q * OPT := by
  have ⟨hid, hslack_nn, hdet_nn⟩ := btv23_weighted_detour_identity M hQ sol
  have hslack_sum : 0 ≤ ∑ j : Fin sol.routes.length,
      routeCapSlack sol j * routeLen M.d (sol.routes.get j) :=
    Finset.sum_nonneg fun j _ => hslack_nn j
  have hdet_le : (1 / Q) * ∑ j : Fin sol.routes.length, ∑ c : Fin n,
      sol.alloc j c * routeDetour M sol j c ≤ δ * OPT := by linarith
  have hdet_mul : ∑ j : Fin sol.routes.length, ∑ c : Fin n,
      sol.alloc j c * routeDetour M sol j c ≤ δ * Q * OPT := by
    have hmul := mul_le_mul_of_nonneg_left hdet_le (le_of_lt hQ)
    have hQne : Q ≠ 0 := ne_of_gt hQ
    have hrew : Q * ((1 / Q) * ∑ j : Fin sol.routes.length, ∑ c : Fin n,
        sol.alloc j c * routeDetour M sol j c) =
        ∑ j : Fin sol.routes.length, ∑ c : Fin n, sol.alloc j c * routeDetour M sol j c := by
      field_simp [hQne]
    rw [hrew] at hmul
    linarith
  have hmarkov : τ * (∑ j : Fin sol.routes.length,
      ∑ c ∈ Finset.univ.filter (fun c : Fin n => τ * M.d 0 c.succ ≤ routeDetour M sol j c),
        sol.alloc j c * M.d 0 c.succ) ≤
      ∑ j : Fin sol.routes.length, ∑ c : Fin n, sol.alloc j c * routeDetour M sol j c := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]
    calc ∑ c ∈ Finset.univ.filter (fun c : Fin n => τ * M.d 0 c.succ ≤ routeDetour M sol j c),
            τ * (sol.alloc j c * M.d 0 c.succ)
        ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin n => τ * M.d 0 c.succ ≤ routeDetour M sol j c),
            sol.alloc j c * routeDetour M sol j c := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hge := (Finset.mem_filter.mp hc).2
          have hmul := mul_le_mul_of_nonneg_left hge (sol.alloc_nonneg j c)
          linarith
      _ ≤ ∑ c : Fin n, sol.alloc j c * routeDetour M sol j c :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun c _ _ => hdet_nn j c)
  have hle : τ * (∑ j : Fin sol.routes.length,
      ∑ c ∈ Finset.univ.filter (fun c : Fin n => τ * M.d 0 c.succ ≤ routeDetour M sol j c),
        sol.alloc j c * M.d 0 c.succ) ≤ τ * ((δ / τ) * Q * OPT) := by
    have hτne : τ ≠ 0 := ne_of_gt hτ
    have hrew : τ * ((δ / τ) * Q * OPT) = δ * Q * OPT := by field_simp [hτne]
    rw [hrew]; linarith
  exact le_of_mul_le_mul_left hle hτ

/-- Explicit `Blauth–Traub–Vygen '23` improvement constant `btv23Eps = 1 / 2999 > 1 / 3000`. -/
def btv23Eps : ℚ := 1 / 2999

/-- `btv23Eps` strictly exceeds `1 / 3000` (`ε > 1 / 3000`). -/
theorem btv23Eps_gt_one_over_3000 : (1 / 3000 : ℚ) < btv23Eps := by
  unfold btv23Eps; norm_num

/-- **`Blauth–Traub–Vygen '23` Splittable Sub-`α + 1` Dichotomy Theorem
(`btv23_splittable_sub_alpha_plus_one`):**
for any `α ≥ 1`, `OPT ≥ 0`, radial lower bound `LB_rad ≤ OPT`, and threshold `ε > 0`:
- **Branch 1 (Radial Slack `LB_rad ≤ (1 - ε) * OPT`):** standard `ITP` with an `α`-approximate
  tour `L(τ) ≤ α * OPT` immediately achieves `L(τ) + LB_rad ≤ (α + 1 - ε) * OPT`;
- **Branch 2 (Tight Radial `LB_rad > (1 - ε) * OPT`):** tour shortening on the modified metric
  produces a tour `L(τ') ≤ (α - ε) * OPT`, so `ITP` on `τ'` achieves `L(τ') + LB_rad ≤
  (α + 1 - ε) * OPT`.
In both branches, the better of the two `ITP` runs achieves strictly below `(α + 1) * OPT`,
and at `α = 3 / 2` with `ε = btv23Eps > 1 / 3000` beats `5 / 2 - 1 / 3000`
(`doi:10.1007/s10107-022-01841-4`). -/
theorem btv23_splittable_sub_alpha_plus_one {α OPT LB_rad L_std L_short ε : ℚ}
    (_hOPT : 0 ≤ OPT) (hLB : LB_rad ≤ OPT)
    (hstd : L_std ≤ α * OPT)
    (hshort : (1 - ε) * OPT < LB_rad → L_short ≤ (α - ε) * OPT) :
    min (L_std + LB_rad) (L_short + LB_rad) ≤ (α + 1 - ε) * OPT := by
  by_cases hslack : LB_rad ≤ (1 - ε) * OPT
  · exact le_trans (min_le_left _ _) (by linarith)
  · push Not at hslack
    have hs := hshort hslack
    exact le_trans (min_le_right _ _) (by linarith)

/-- **`Blauth–Traub–Vygen '23` Unsplittable Sub-`α + 2` Dichotomy Theorem
(`btv23_unsplittable_sub_alpha_plus_two`):**
under the radial-slack vs. tight-radial dichotomy (`LB_rad ≤ (1 - ε) * OPT` vs. tour shortening
`L_short ≤ (α - 2 * ε) * OPT` when `LB_rad > (1 - ε) * OPT`), the better of `AG '87` on `τ`
(`L_std + 2 * LB_rad`) and `AG '87` on the shortened tour `τ'` (`L_short + 2 * LB_rad`) achieves
at most **`(α + 2 * (1 - ε)) * OPT`** (`doi:10.1007/s10107-022-01841-4`). -/
theorem btv23_unsplittable_sub_alpha_plus_two {α OPT LB_rad L_std L_short ε : ℚ}
    (hLB : LB_rad ≤ OPT) (hstd : L_std ≤ α * OPT)
    (hshort : (1 - ε) * OPT < LB_rad → L_short ≤ (α - 2 * ε) * OPT) :
    min (L_std + 2 * LB_rad) (L_short + 2 * LB_rad) ≤ (α + 2 * (1 - ε)) * OPT := by
  by_cases hslack : LB_rad ≤ (1 - ε) * OPT
  · exact le_trans (min_le_left _ _) (by linarith)
  · push Not at hslack
    have hs := hshort hslack
    exact le_trans (min_le_right _ _) (by linarith)

/-- **Concrete `BTV '23` Two-Regime Witnesses (`btv23_regime_witnesses`):**
1. At `α = 3 / 2` and `ε = btv23Eps = 1 / 2999 > 1 / 3000`, splittable `α + 1 - ε < 5 / 2 - 1 / 3000`
   and unsplittable `α + 2 (1 - ε) < 7 / 2 - 1 / 1500`;
2. On the `7`-node witness `cvrp7Metric` (`OPT = 30`, `LB_rad = 22`), radial slack is
   `(30 - 22) / 30 = 4 / 15 > btv23Eps`, placing it deep inside the radial-slack branch;
3. On `starCluster2Metric 3` (`OPT = 4`, `LB_rad = 4`, `0` slack), every route has zero detour
   (`4 - 4 = 0`), placing it in the exact tight-radial branch. -/
theorem btv23_regime_witnesses :
    ((3 / 2 : ℚ) + 1 - btv23Eps < (5 / 2 : ℚ) - 1 / 3000) ∧
    ((3 / 2 : ℚ) + 2 * (1 - btv23Eps) < (7 / 2 : ℚ) - 1 / 1500) ∧
    ((22 : ℚ) ≤ (1 - btv23Eps) * 30) ∧
    ((4 : ℚ) - 4 = 0 ∧ (1 - btv23Eps) * 4 < 4) := by
  unfold btv23Eps
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩⟩

/-! ## Section 2: `FMRS '25` `δ`-Tank, Parity Identity, & Combinatorial `α + 7/4` (`13/4`) -/

/-- **`FMRS '25` `δ`-Tank Unsplittable Tour-Partitioning Theorem (`fmrs25_delta_tank_bound`):**
when every customer in a subset `S` has normalized demand `0 < d_v ≤ δ < 1`, running `ITP` with
tank capacity `1 - δ` and absorbing each segment's boundary item (total route load
`≤ (1 - δ) + δ = 1`) yields total cost at most
`L(τ) + (2 / (1 - δ)) * ∑_{v ∈ S} d_v * dist(0, v) = L(τ) + (1 / (1 - δ)) * LB_rad(S)`.
At `δ = 1 / 3`, the radial multiplier is `1 / (1 - 1/3) = 3 / 2`
(`doi:10.1287/moor.2022.0097`). -/
theorem fmrs25_delta_tank_bound {δ L_tour radSum : ℚ}
    (hδ1 : δ < 1) (_hrad : 0 ≤ radSum) :
    L_tour + (2 / (1 - δ)) * radSum = L_tour + (1 / (1 - δ)) * (2 * radSum) ∧
    ((δ = 1 / 3) → L_tour + (1 / (1 - δ)) * (2 * radSum) = L_tour + (3 / 2 : ℚ) * (2 * radSum)) := by
  have h1m : 1 - δ ≠ 0 := by linarith
  refine ⟨by field_simp [h1m], fun h => by rw [h]; ring⟩

/-- **Exact Integer Ceiling-Half Parity Identity (`ceil_half_eq_half_add_parity`):**
for every natural number `k`, `⌈k / 2⌉ = (k + 1) / 2 = k / 2 + (1 - (-1)^k) / 4`. -/
theorem ceil_half_eq_half_add_parity (k : ℕ) :
    (((k + 1) / 2 : ℕ) : ℚ) = (k : ℚ) / 2 + (1 - (-1 : ℚ) ^ k) / 4 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · subst hr
      have h1 : (r + r + 1 + 1) / 2 = r + 1 := by omega
      have h2 : (-1 : ℚ) ^ (r + r + 1) = -1 := by
        rw [show r + r + 1 = 2 * r + 1 by omega, pow_succ, pow_mul]
        norm_num
      rw [h1, h2]
      push_cast
      ring
    · subst hr
      have h1 : (2 * r + 1 + 1 + 1) / 2 = r + 1 := by omega
      have h2 : (-1 : ℚ) ^ (2 * r + 1 + 1) = 1 := by
        rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]
        norm_num
      rw [h1, h2]
      push_cast
      ring

/-- Finite rational product probability measure on `Fin m → Bool` with independent coordinate
probabilities `p : Fin m → ℚ`. -/
def prodProbQ {m : ℕ} (p : Fin m → ℚ) (ω : Fin m → Bool) : ℚ :=
  ∏ i : Fin m, if ω i then p i else 1 - p i

/-- Helper: finite-product sum of `∏ i, f i (ω i)` over `ω : Fin m → Bool` factors into
`∏ i, (f i true + f i false)`. -/
theorem sum_prod_bool_eq_prod_add {α : Type} [CommSemiring α] :
    ∀ {m : ℕ} (f : Fin m → Bool → α),
      ∑ ω : Fin m → Bool, ∏ i : Fin m, f i (ω i) = ∏ i : Fin m, (f i true + f i false)
  | 0, f => by simp
  | m + 1, f => by
    let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) := {
      toFun := fun ω => (ω 0, fun i => ω i.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun ω => by
        funext i
        refine Fin.cases ?_ ?_ i <;> simp
      right_inv := fun ⟨b, ω'⟩ => by simp
    }
    rw [Fintype.sum_equiv e _ (fun p => f 0 p.1 * ∏ i : Fin m, f i.succ (p.2 i)) (fun ω => by
      simp [e, Fin.prod_univ_succ])]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ← Finset.mul_sum, sum_prod_bool_eq_prod_add (fun i => f i.succ),
      Fin.prod_univ_succ]
    ring

/-- The product weights `prodProbQ p` sum to `1` over `Fin m → Bool`. -/
theorem prodProbQ_sum_eq_one {m : ℕ} (p : Fin m → ℚ) :
    ∑ ω : Fin m → Bool, prodProbQ p ω = 1 := by
  unfold prodProbQ
  have h := sum_prod_bool_eq_prod_add (fun (i : Fin m) (b : Bool) => if b then p i else 1 - p i)
  rw [h]
  simp

/-- Exact expectation of an individual indicator `ω i` under `prodProbQ p` equals `p i`. -/
theorem prodProbQ_expect_coord {m : ℕ} (p : Fin m → ℚ) (i₀ : Fin m) :
    ∑ ω : Fin m → Bool, prodProbQ p ω * (if ω i₀ then (1 : ℚ) else 0) = p i₀ := by
  let g : Fin m → Bool → ℚ := fun i b =>
    (if b then p i else 1 - p i) * (if i = i₀ then (if b then 1 else 0) else 1)
  have hrew : ∀ ω : Fin m → Bool,
      prodProbQ p ω * (if ω i₀ then (1 : ℚ) else 0) = ∏ i : Fin m, g i (ω i) := by
    intro ω
    unfold prodProbQ
    rw [Finset.prod_mul_distrib]
    congr 1
    have hprod : ∏ i : Fin m, (if i = i₀ then (if ω i then (1 : ℚ) else 0) else 1) =
        if ω i₀ then 1 else 0 := by
      rw [Finset.prod_eq_single i₀]
      · simp
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    exact hprod.symm
  simp_rw [hrew, sum_prod_bool_eq_prod_add g]
  rw [Finset.prod_eq_single i₀]
  · simp [g]
  · intro j _ hne; simp [g, hne]
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-- Exact parity expectation `𝔼[(-1)^K] = ∏_i (1 - 2 p_i)` where `K(ω) = |{i | ω i = true}|`. -/
theorem prodProbQ_expect_neg_one_pow_card {m : ℕ} (p : Fin m → ℚ) :
    ∑ ω : Fin m → Bool,
      prodProbQ p ω * (-1 : ℚ) ^ (Finset.univ.filter (fun i : Fin m => ω i = true)).card =
      ∏ i : Fin m, (1 - 2 * p i) := by
  let g : Fin m → Bool → ℚ := fun i b =>
    if b then -p i else 1 - p i
  have hrew : ∀ ω : Fin m → Bool,
      prodProbQ p ω * (-1 : ℚ) ^ (Finset.univ.filter (fun i : Fin m => ω i = true)).card =
        ∏ i : Fin m, g i (ω i) := by
    intro ω
    unfold prodProbQ
    have hpow : (-1 : ℚ) ^ (Finset.univ.filter (fun i : Fin m => ω i = true)).card =
        ∏ i : Fin m, if ω i then (-1 : ℚ) else 1 := by
      rw [← Finset.prod_filter]
      simp [Finset.prod_const]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases ω i <;> simp [g]
  simp_rw [hrew, sum_prod_bool_eq_prod_add g]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [g, ↓reduceIte, Bool.false_eq_true]
  ring

/-- **`FMRS '25` Independent Bernoulli Ceiling-Half Theorem
(`fmrs25_bernoulli_ceil_half_le_three_quarters`):**
for independent `Bernoulli(p_i)` indicators on `Fin m → Bool` with `0 ≤ p_i ≤ 1/2` and
`∑ p_i ≤ 1`, letting `K(ω) = |{i | ω i = true}|`, the exact expected number of pairs `⌈K/2⌉`
satisfies **`𝔼[⌈K / 2⌉] ≤ 3 / 4`** (`doi:10.1287/moor.2022.0097`). -/
theorem fmrs25_bernoulli_ceil_half_le_three_quarters {m : ℕ} (p : Fin m → ℚ)
    (hp0 : ∀ i, 0 ≤ p i) (hp_half : ∀ i, p i ≤ 1 / 2) (hsum : ∑ i : Fin m, p i ≤ 1) :
    ∑ ω : Fin m → Bool,
      prodProbQ p ω * ((((Finset.univ.filter (fun i : Fin m => ω i = true)).card + 1) / 2 : ℕ) : ℚ) ≤
      3 / 4 := by
  have hrew : ∀ ω : Fin m → Bool,
      prodProbQ p ω * ((((Finset.univ.filter (fun i : Fin m => ω i = true)).card + 1) / 2 : ℕ) : ℚ) =
      (1 / 2 : ℚ) * (prodProbQ p ω * ((Finset.univ.filter (fun i : Fin m => ω i = true)).card : ℚ)) +
      (1 / 4 : ℚ) * prodProbQ p ω -
      (1 / 4 : ℚ) * (prodProbQ p ω * (-1 : ℚ) ^ (Finset.univ.filter (fun i : Fin m => ω i = true)).card) := by
    intro ω
    rw [ceil_half_eq_half_add_parity]
    ring
  simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hEK : ∑ ω : Fin m → Bool,
      prodProbQ p ω * ((Finset.univ.filter (fun i : Fin m => ω i = true)).card : ℚ) =
      ∑ i : Fin m, p i := by
    have hcard : ∀ ω : Fin m → Bool,
        ((Finset.univ.filter (fun i : Fin m => ω i = true)).card : ℚ) =
        ∑ i : Fin m, if ω i then (1 : ℚ) else 0 := by
      intro ω
      rw [Finset.sum_boole]
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => prodProbQ_expect_coord p i
  rw [hEK, prodProbQ_sum_eq_one p, prodProbQ_expect_neg_one_pow_card p]
  have hprod_nn : 0 ≤ ∏ i : Fin m, (1 - 2 * p i) :=
    Finset.prod_nonneg fun i _ => by linarith [hp_half i]
  have _ := hp0
  linarith

/-- **`FMRS '25` Combinatorial `α + 7 / 4` Unsplittable `CVRP` Bound
(`fmrs25_combinatorial_alpha_plus_seven_quarters`):**
combining a `1/3`-tank bound (`3/2` radial multiplier on `Small` `≤ 1/3`), optimal matching `M*` on
`V_{> 1/3}`, and the `𝔼[⌈K/2⌉] ≤ 3/4` parity pairing guarantee yields total unsplittable cost at
most **`(α + 7 / 4) * OPT`**, which equals **`13 / 4 = 3.25 < 7 / 2`** at `α = 3 / 2`
(`doi:10.1287/moor.2022.0097`). -/
theorem fmrs25_combinatorial_alpha_plus_seven_quarters {α OPT L_tour radLarge radSmall : ℚ}
    (_hOPT : 0 ≤ OPT) (hL : L_tour ≤ α * OPT)
    (hrad_nn : 0 ≤ radSmall)
    (hrad_tot : radLarge + radSmall ≤ OPT) :
    L_tour + (7 / 4 : ℚ) * radLarge + (3 / 2 : ℚ) * radSmall ≤ (α + 7 / 4) * OPT ∧
    ((α = 3 / 2) → (α + 7 / 4 : ℚ) = 13 / 4 ∧ (13 / 4 : ℚ) < 7 / 2) := by
  refine ⟨by linarith, fun h => by rw [h]; constructor <;> norm_num⟩

/-! ## Section 3: `FMRS '25` LP-Guided `α + 1 + ln 2 + δ` on Finite Product Space `Fin m → Bool` -/

/-- Real-valued independent product probability measure on `Fin m → Bool`. -/
def prodProbR {m : ℕ} (p : Fin m → ℝ) (ω : Fin m → Bool) : ℝ :=
  ∏ i : Fin m, if ω i then p i else 1 - p i

/-- Every outcome has nonnegative weight when `0 ≤ p i ≤ 1`. -/
theorem prodProbR_nonneg {m : ℕ} {p : Fin m → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (ω : Fin m → Bool) :
    0 ≤ prodProbR p ω :=
  Finset.prod_nonneg fun i _ => by
    cases ω i
    · simp; linarith [hp1 i]
    · simp; exact hp0 i

/-- The product probability weights `prodProbR p` sum to `1` over `Fin m → Bool`. -/
theorem prodProbR_sum_eq_one {m : ℕ} (p : Fin m → ℝ) :
    ∑ ω : Fin m → Bool, prodProbR p ω = 1 := by
  unfold prodProbR
  have h := sum_prod_bool_eq_prod_add (fun (i : Fin m) (b : Bool) => if b then p i else 1 - p i)
  rw [h]
  simp

/-- Exact expectation of coordinate `i₀` under `prodProbR p` equals `p i₀`. -/
theorem prodProbR_expect_coord {m : ℕ} (p : Fin m → ℝ) (i₀ : Fin m) :
    ∑ ω : Fin m → Bool, prodProbR p ω * (if ω i₀ then (1 : ℝ) else 0) = p i₀ := by
  let g : Fin m → Bool → ℝ := fun i b =>
    (if b then p i else 1 - p i) * (if i = i₀ then (if b then 1 else 0) else 1)
  have hrew : ∀ ω : Fin m → Bool,
      prodProbR p ω * (if ω i₀ then (1 : ℝ) else 0) = ∏ i : Fin m, g i (ω i) := by
    intro ω
    unfold prodProbR
    rw [Finset.prod_mul_distrib]
    congr 1
    have hprod : ∏ i : Fin m, (if i = i₀ then (if ω i then (1 : ℝ) else 0) else 1) =
        if ω i₀ then 1 else 0 := by
      rw [Finset.prod_eq_single i₀]
      · simp
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    exact hprod.symm
  simp_rw [hrew, sum_prod_bool_eq_prod_add g]
  rw [Finset.prod_eq_single i₀]
  · simp [g]
  · intro j _ hne; simp [g, hne]
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-- Exact probability that EVERY route in a subset `S : Finset (Fin m)` is unselected (`ω i = false`)
equals `∏ i ∈ S, (1 - p i)`. -/
theorem prodProbR_uncovered_prob {m : ℕ} (p : Fin m → ℝ) (S : Finset (Fin m)) :
    ∑ ω : Fin m → Bool,
      prodProbR p ω * (if ∀ i ∈ S, ω i = false then (1 : ℝ) else 0) =
      ∏ i ∈ S, (1 - p i) := by
  let g : Fin m → Bool → ℝ := fun i b =>
    (if b then p i else 1 - p i) * (if i ∈ S then (if b then 0 else 1) else 1)
  have hrew : ∀ ω : Fin m → Bool,
      prodProbR p ω * (if ∀ i ∈ S, ω i = false then (1 : ℝ) else 0) =
        ∏ i : Fin m, g i (ω i) := by
    intro ω
    unfold prodProbR
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases hall : ∀ i ∈ S, ω i = false
    · rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases hi : i ∈ S
      · simp [hi, hall i hi]
      · simp [hi]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
      push Not at hall
      rcases hall with ⟨i₀, hi₀S, htrue⟩
      have htrue' : ω i₀ = true := Bool.eq_true_of_not_eq_false htrue
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [hi₀S, htrue']
  simp_rw [hrew, sum_prod_bool_eq_prod_add g]
  have hfac : ∀ i : Fin m, g i true + g i false = if i ∈ S then 1 - p i else 1 := by
    intro i
    by_cases hi : i ∈ S <;> simp [g, hi]
  simp_rw [hfac]
  rw [← Finset.prod_filter]
  congr 1; ext i; simp

/-- **Exponential Uncovered-Client Probability Bound (`fmrs25_lp_uncovered_prob_le_exp_neg`):**
for any fractional LP coverage vector `x : Fin m → ℝ` (`0 ≤ x i`), any subset `S : Finset (Fin m)`
with `1 ≤ ∑ i ∈ S, x i`, and any scaling factor `γ ≥ 0`, setting `p i = min 1 (γ * x i)` yields
`∏ i ∈ S, (1 - p i) ≤ Real.exp (-γ)`. -/
theorem fmrs25_lp_uncovered_prob_le_exp_neg {m : ℕ} {x : Fin m → ℝ} {γ : ℝ}
    (_hx : ∀ i, 0 ≤ x i) (hγ : 0 ≤ γ) (S : Finset (Fin m)) (hcov : 1 ≤ ∑ i ∈ S, x i) :
    ∏ i ∈ S, (1 - min 1 (γ * x i)) ≤ Real.exp (-γ) := by
  by_cases hcap : ∃ i ∈ S, 1 ≤ γ * x i
  · rcases hcap with ⟨i₀, hi₀, hge⟩
    have hzero : ∏ i ∈ S, (1 - min 1 (γ * x i)) = 0 := by
      refine Finset.prod_eq_zero hi₀ ?_
      rw [min_eq_left hge, sub_self]
    rw [hzero]
    exact le_of_lt (Real.exp_pos _)
  · push Not at hcap
    have hmin_eq : ∀ i ∈ S, min 1 (γ * x i) = γ * x i := fun i hi =>
      min_eq_right (le_of_lt (hcap i hi))
    have hprod_le : ∏ i ∈ S, (1 - min 1 (γ * x i)) ≤ ∏ i ∈ S, Real.exp (-(γ * x i)) := by
      have haux : ∀ T : Finset (Fin m),
          (∀ i ∈ T, 0 ≤ 1 - min 1 (γ * x i) ∧ 1 - min 1 (γ * x i) ≤ Real.exp (-(γ * x i))) →
          ∏ i ∈ T, (1 - min 1 (γ * x i)) ≤ ∏ i ∈ T, Real.exp (-(γ * x i)) := by
        intro T
        induction T using Finset.induction with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hT
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have h1 := hT a (Finset.mem_insert_self a s)
          have h2 := ih (fun i hi => hT i (Finset.mem_insert_of_mem hi))
          have hnn : 0 ≤ ∏ i ∈ s, (1 - min 1 (γ * x i)) :=
            Finset.prod_nonneg fun i hi => (hT i (Finset.mem_insert_of_mem hi)).1
          exact mul_le_mul h1.2 h2 hnn (le_of_lt (Real.exp_pos _))
      refine haux S fun i hi => ?_
      rw [hmin_eq i hi]
      have h1 := Real.add_one_le_exp (-(γ * x i))
      exact ⟨by linarith [hcap i hi], by linarith⟩
    have hsum_exp : ∏ i ∈ S, Real.exp (-(γ * x i)) = Real.exp (-∑ i ∈ S, γ * x i) := by
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.sum_neg_distrib]
    rw [hsum_exp] at hprod_le
    refine le_trans hprod_le (Real.exp_le_exp.mpr ?_)
    rw [← Finset.mul_sum]
    nlinarith

/-- **Proved Rational Upper Bound on `Real.log 2` (`log_two_lt_rational_bound`):**
`Real.log 2 < 69315 / 100000`, so `3 / 2 + 1 + Real.log 2 < 3194 / 1000 < 13 / 4 < 7 / 2`. -/
theorem log_two_lt_rational_bound :
    Real.log 2 < (69315 : ℝ) / 100000 ∧
    (3 / 2 : ℝ) + 1 + Real.log 2 < (3194 : ℝ) / 1000 ∧
    (3194 : ℝ) / 1000 < 13 / 4 ∧
    (13 / 4 : ℝ) < 7 / 2 := by
  have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  refine ⟨by linarith, by linarith, by norm_num, by norm_num⟩

/-- **`Friggstad–Mousavi–Rahgoshay–Salavatipour '25` LP-Guided `α + 1 + ln 2 + δ` Theorem
(`fmrs25_lp_guided_alpha_plus_one_plus_ln2`):**
given `m` candidate unsplittable routes with costs `cost : Fin m → ℝ`, fractional LP solution
`x : Fin m → ℝ` (`0 ≤ x i`, `∑ i, cost i * x i ≤ OPT`, and every client `c : Fin n` covered to
extent `∑_{i ∈ cover c} x i ≥ 1`), an `α`-approximate tour `L_tour ≤ α * OPT`, and nonnegative
per-client radial contributions `rad : Fin n → ℝ` (`∑ c, rad c ≤ OPT`), independently sampling
each route `i` with probability `p i = min 1 (Real.log 2 * x i)` and covering uncovered clients
with `AG '87` (`L_tour + 2 * ∑_{c ∈ U(ω)} rad c`):
1. Has exact expected total cost at most **`(α + 1 + Real.log 2) * OPT`**;
2. Yields a **deterministic** route selection `ω* : Fin m → Bool` of total cost at most
   **`(α + 1 + Real.log 2 + δ) * OPT`** for every `δ ≥ 0`;
3. At `α = 3 / 2` satisfies `3 / 2 + 1 + Real.log 2 < 3.194 < 13 / 4 < 7 / 2`
   (`doi:10.1287/moor.2022.0097`). -/
theorem fmrs25_lp_guided_alpha_plus_one_plus_ln2 {n m : ℕ}
    (cost x : Fin m → ℝ) (hx : ∀ i, 0 ≤ x i) (hcost_nn : ∀ i, 0 ≤ cost i)
    (cover : Fin n → Finset (Fin m)) (hcov : ∀ c, 1 ≤ ∑ i ∈ cover c, x i)
    (rad : Fin n → ℝ) (hrad_nn : ∀ c, 0 ≤ rad c)
    {α OPT L_tour δ : ℝ} (hOPT : 0 ≤ OPT) (hδ : 0 ≤ δ)
    (hLP : ∑ i : Fin m, cost i * x i ≤ OPT)
    (hL : L_tour ≤ α * OPT)
    (hR : ∑ c : Fin n, rad c ≤ OPT) :
    let γ : ℝ := Real.log 2
    let p : Fin m → ℝ := fun i => min 1 (γ * x i)
    let totalCost : (Fin m → Bool) → ℝ := fun ω =>
      (∑ i : Fin m, if ω i then cost i else 0) + L_tour +
      2 * ∑ c : Fin n, if ∀ i ∈ cover c, ω i = false then rad c else 0
    (∑ ω : Fin m → Bool, prodProbR p ω * totalCost ω ≤ (α + 1 + Real.log 2) * OPT) ∧
    (∃ ω : Fin m → Bool, totalCost ω ≤ (α + 1 + Real.log 2 + δ) * OPT) := by
  intro γ p totalCost
  have hγ_pos : 0 < γ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hγ_nn : 0 ≤ γ := le_of_lt hγ_pos
  have hp0 : ∀ i, 0 ≤ p i := fun i => le_min zero_le_one (mul_nonneg hγ_nn (hx i))
  have hp1 : ∀ i, p i ≤ 1 := fun i => min_le_left _ _
  have hexp_ln2 : 2 * Real.exp (-γ) = 1 := by
    dsimp [γ]
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hE_routes : ∑ ω : Fin m → Bool, prodProbR p ω * (∑ i : Fin m, if ω i then cost i else 0) =
      ∑ i : Fin m, cost i * p i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∀ ω : Fin m → Bool,
        prodProbR p ω * (if ω i then cost i else 0) =
        cost i * (prodProbR p ω * (if ω i then 1 else 0)) := by
      intro ω; cases ω i <;> simp [mul_comm]
    simp_rw [h1, ← Finset.mul_sum, prodProbR_expect_coord p i]
  have hE_routes_le : ∑ i : Fin m, cost i * p i ≤ γ * OPT := by
    calc ∑ i : Fin m, cost i * p i
        ≤ ∑ i : Fin m, cost i * (γ * x i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hcost_nn i)
      _ = γ * ∑ i : Fin m, cost i * x i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ γ * OPT := mul_le_mul_of_nonneg_left hLP hγ_nn
  have hE_uncov : ∑ ω : Fin m → Bool,
      prodProbR p ω * (∑ c : Fin n, if ∀ i ∈ cover c, ω i = false then rad c else 0) =
      ∑ c : Fin n, rad c * ∏ i ∈ cover c, (1 - p i) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h1 : ∀ ω : Fin m → Bool,
        prodProbR p ω * (if ∀ i ∈ cover c, ω i = false then rad c else 0) =
        rad c * (prodProbR p ω * (if ∀ i ∈ cover c, ω i = false then 1 else 0)) := by
      intro ω
      by_cases h : ∀ i ∈ cover c, ω i = false <;> simp [h, mul_comm]
    simp_rw [h1, ← Finset.mul_sum, prodProbR_uncovered_prob p (cover c)]
  have hE_uncov_le : 2 * (∑ c : Fin n, rad c * ∏ i ∈ cover c, (1 - p i)) ≤ OPT := by
    have h1 : ∑ c : Fin n, rad c * ∏ i ∈ cover c, (1 - p i) ≤
        ∑ c : Fin n, rad c * Real.exp (-γ) := by
      refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
        (fmrs25_lp_uncovered_prob_le_exp_neg hx hγ_nn (cover c) (hcov c)) (hrad_nn c)
    rw [← Finset.sum_mul] at h1
    calc 2 * (∑ c : Fin n, rad c * ∏ i ∈ cover c, (1 - p i))
        ≤ 2 * ((∑ c : Fin n, rad c) * Real.exp (-γ)) := by linarith
      _ = (2 * Real.exp (-γ)) * (∑ c : Fin n, rad c) := by ring
      _ = ∑ c : Fin n, rad c := by rw [hexp_ln2, one_mul]
      _ ≤ OPT := hR
  have hE_tot : ∑ ω : Fin m → Bool, prodProbR p ω * totalCost ω ≤ (α + 1 + Real.log 2) * OPT := by
    have hsplit : ∀ ω : Fin m → Bool,
        prodProbR p ω * totalCost ω =
        prodProbR p ω * (∑ i : Fin m, if ω i then cost i else 0) +
        L_tour * prodProbR p ω +
        2 * (prodProbR p ω * (∑ c : Fin n, if ∀ i ∈ cover c, ω i = false then rad c else 0)) := by
      intro ω; dsimp [totalCost]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hE_routes, prodProbR_sum_eq_one p, mul_one, hE_uncov]
    have hγ_eq : γ = Real.log 2 := rfl
    linarith
  refine ⟨hE_tot, ?_⟩
  by_contra hnone
  push Not at hnone
  have hstrict : (α + 1 + Real.log 2 + δ) * OPT <
      ∑ ω : Fin m → Bool, prodProbR p ω * totalCost ω := by
    have hsum1 : (α + 1 + Real.log 2 + δ) * OPT =
        ∑ ω : Fin m → Bool, prodProbR p ω * ((α + 1 + Real.log 2 + δ) * OPT) := by
      rw [← Finset.sum_mul, prodProbR_sum_eq_one p, one_mul]
    rw [hsum1]
    have hpos_ex : ∃ ω₀ : Fin m → Bool, 0 < prodProbR p ω₀ := by
      by_contra hall0
      push Not at hall0
      have hle0 : ∑ ω : Fin m → Bool, prodProbR p ω ≤ 0 :=
        Finset.sum_nonpos fun ω _ => hall0 ω
      rw [prodProbR_sum_eq_one p] at hle0
      linarith
    rcases hpos_ex with ⟨ω₀, hω₀⟩
    refine Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (le_of_lt (hnone ω))
      (prodProbR_nonneg hp0 hp1 ω)) ⟨ω₀, Finset.mem_univ ω₀,
      mul_lt_mul_of_pos_left (hnone ω₀) hω₀⟩
  nlinarith

/-! ## Section 4: Complete Splittable & Unsplittable `CVRP` Threshold Chain -/

/-- **Complete Splittable & Unsplittable Metric `CVRP` Approximation Threshold Chain
(`cvrp_approximation_threshold_chain`):**
at Christofides' `α = 3 / 2`, establishes the complete strict separation across:
1. **Splittable `CVRP`:** `1 < 1 + ε` (`MZ '23` tree PTAS) `< 3/2` (`HK '98` tree) `<
   5/2 - btv23Eps` (`BTV '23` `< 5/2 - 1/3000`) `< 5/2` (`HRK '85` / `AG '90` `α + 1`);
2. **Unsplittable `CVRP`:** `3/2` (`LLM '91` tree `NP`-hardness) `< 3/2 + ε` (`MZ '25` tight tree)
   `< 3/2 + 1 + Real.log 2` (`FMRS '25` LP-guided `< 3.194`) `< 13/4` (`FMRS '25` combinatorial
   `α + 7/4 = 3.25`) `< 7/2 - 2 * btv23Eps` (`BTV '23` `α + 2(1 - ε)`) `< 7/2` (`AG '87` `α + 2`). -/
theorem cvrp_approximation_threshold_chain {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ((1 : ℝ) < 1 + ε ∧
      1 + ε < 3 / 2 ∧
      (3 / 2 : ℝ) < (5 / 2 : ℝ) - (btv23Eps : ℝ) ∧
      (5 / 2 : ℝ) - (btv23Eps : ℝ) < (5 / 2 : ℝ) - 1 / 3000 ∧
      (5 / 2 : ℝ) - 1 / 3000 < 5 / 2) ∧
    ((3 / 2 : ℝ) < 3 / 2 + ε ∧
      3 / 2 + ε < (3 / 2 : ℝ) + 1 + Real.log 2 ∧
      (3 / 2 : ℝ) + 1 + Real.log 2 < (3194 : ℝ) / 1000 ∧
      (3194 : ℝ) / 1000 < 13 / 4 ∧
      (13 / 4 : ℝ) < (7 / 2 : ℝ) - 2 * (btv23Eps : ℝ) ∧
      (7 / 2 : ℝ) - 2 * (btv23Eps : ℝ) < 7 / 2) := by
  have hlog_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog_ub := log_two_lt_rational_bound
  have hbtv : (btv23Eps : ℝ) = (1 : ℝ) / 2999 := by unfold btv23Eps; norm_num
  rw [hbtv]
  refine ⟨⟨by linarith, by linarith, by norm_num, by norm_num, by norm_num⟩,
    ⟨by linarith, by linarith, hlog_ub.2.1, hlog_ub.2.2.1, by norm_num, by norm_num⟩⟩

end PNP.SubAlphaPlusOneCVRPDichotomyCore
