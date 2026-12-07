/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MNLHyperplaneSwapAndCardFailureCore
import PNP.MNLTotallyUnimodularLPAndKnapsackHardnessCore
import PNP.MNLBanditEpochUCBAndMinimaxLowerCore
import PNP.TotalUnimodularityCharacterizationsCore
import PNP.CombinatorialAndLinearBanditLowerCore
import PNP.GrigorievKnapsackSoSLowerBound
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Constrained MNL Choice, Polyhedral Integrality Dichotomy, and `MNL-Bandit` Minimax Frontier Atlas

This **zero-direct-`Mathlib.*`** synthesis atlas unifies our three core modules
(`MNLHyperplaneSwapAndCardFailureCore`, `MNLTotallyUnimodularLPAndKnapsackHardnessCore`, and
`MNLBanditEpochUCBAndMinimaxLowerCore`) across all six peer-reviewed publications and bridges them
directly to live `PNP` polyhedral, knapsack-SoS, sequential-bandit, and complexity-barrier
theories:

1. **Cardinality-Constrained MNL Tractability vs. Revenue-Ordered Failure (`Section 1`):**
   - Synthesizes `Rusmevichientong–Shen–Shmoys '10` (`doi:10.1287/opre.1100.0866`): strict failure
     of revenue-ordered (`RO`) assortments under `|S| ≤ K` (`R({1, 3}) = 40 / 7 > 58 / 11`, gap
     `34 / 77`), exact `O(N^2)` pairwise line-intersection swap-trajectory parameterization
     (`≤ N (N + 1) / 2 + 1` candidates containing a global optimum), and dynamic `O(N^2 log^2 T)`
     explore-then-commit learning sharpened by `Sauré–Zeevi '13` (`doi:10.1287/msom.2013.0429`) to
     `O(N log T)` gap-dependent regret.
   - Connects cardinality constraints directly to `Sumida et al. '21` totally unimodular (`TU`)
     Charnes–Cooper LP integrality by proving that the single-row cardinality constraint
     `∑ x_i ≤ K` is a network-like `TU` matrix (`cardConstraintMatrix_isTotallyUnimodular`) whose
     Charnes–Cooper LP vertices are binary with `0` integrality gap (`card_mnl_cc_lp_zero_gap`).

2. **Polyhedral Tractability (`TU` `0`-Gap) vs. Single-Knapsack `NP`-Hardness & `FPTAS`
   (`Section 2`):**
   - Contrasts `Sumida–Gallego–Rusmevichientong–Topaloglu–Davis '21` (`doi:10.1287/mnsc.2020.3657`,
     exact Charnes–Cooper bijection, `0`-gap binary vertex integrality for every totally unimodular
     constraint matrix via live `TotalUnimodularityCharacterizationsCore`, and Revenue–Utility
     Pareto integrality) against `Désir–Goyal–Zhang '22` (`doi:10.1287/opre.2021.2142`):
     single-knapsack `2-Partition` `NP`-hardness (even under uniform revenues `r_i = 1`), exact
     `5 / 6` LP integrality gap (`15 / 2 > 20 / 3`, ratio `8 / 9`, asymptotically approaching
     `1 / 2`), tight `1 / 2`-approximation LP rounding, and genuine computable profit-scaled DP
     `FPTAS`.
   - Bridges single-knapsack MNL hardness and LP gaps to live
     `PNP.TotalUnimodularityCharacterizationsCore` (`hoffman_kruskal_integral_vertices`,
     `isTotallyUnimodular_of_networkLike`, `bipartiteIncidence_isTotallyUnimodular`) and
     `PNP.GrigorievKnapsackSoSLowerBound` (`grigoriev_knapsack_half_linear_sos_degree_lb`).

3. **`MNL-Bandit` Tight `Θ̃(√(N T))` Minimax Frontier (`Section 3`):**
   - Synthesizes `Agrawal–Avadhanula–Goyal–Zeevi '19` (`doi:10.1287/opre.2018.1832`: exact
     geometric-epoch unbiased estimator `𝔼[n_i] = v_i / v_0`, variance `(v_i / v_0)(1 + v_i / v_0)`,
     optimism monotonicity, epoch-length denominator cancellation, `Õ(√(N T))` upper bound, and
     weaker `Ω(√(N T / K))` disjoint-block lower bound) with `Chen–Wang '18`
     (`doi:10.1016/j.orl.2018.08.006`: tight `K`-independent **`Ω(√(N T))`** minimax lower bound
     for `K ≤ N / 4`, improving `AAGZ '19`'s lower bound by `√K`, plus the mandatory `K = N`
     zero-regret boundary guard), directly reusing live `PNP.CombinatorialAndLinearBanditLowerCore`
     (`adaTreeKL_eq_adaStepKLSum`, `adaHitCount_pinsker_transport`, and the combinatorial
     semi-bandit and full-bandit & linear-bandit lower-bound hierarchy).

4. **Complexity-Barrier & Relativization Fences (`Section 4`), Unified Peano-Free Atlas
   (`Section 5`), & Strictly Isolated Peano-Conditional Capstone (`Section 6`):**
   - Explicitly fences both (a) polyhedral / dynamic-programming tractability boundaries (`TU` LP
     vs. single-knapsack `2-Partition` `NP`-hardness & `Grigoriev` knapsack SoS degree bounds) and
     (b) black-box statistical / oracle-query bandit lower bounds (`MNL-Bandit` `Ω(√(N T))`,
     combinatorial semi-bandit and full-bandit, linear bandit) off from unrelativized Boolean circuit or
     proof-complexity separations via `AlgebrizationBarrier`, `NaturalProofsBarrier`, and
     `PichVTC0AndVNC1Unprovability`.
   - `constrained_mnl_choice_and_bandit_atlas` packages every Peano-free theorem across all four
     modules; `constrained_mnl_grand_barrier_peano_capstone` is the **sole** declaration across all
     four modules assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## External Lean 4 Prior-Art Attribution

- We explicitly credit and deduct https://github.com/google-deepmind/formal-papers (`@91adefe6`,
  `PaperLib/Optimization/Combinatorial/MultinomialLogit.lean`), which covers unconstrained
  revenue-ordered `MNL` optimality (`Talluri–van Ryzin '04`), submodular-order assortments
  (`Udwani '23`), and the `Topaloglu '13` prefix polyhedron.
- We explicitly credit and deduct https://github.com/nikhgarg/EconCSLib
  (`SeshadriUgander2020IIATesting/*`), which covers Independence of Irrelevant Alternatives (`IIA`)
  statistical testing.

## Verified Peer-Reviewed Literature (`6` Crossref DOIs, `0` Preprints)

- Paat Rusmevichientong, Zuo-Jun Max Shen, and David B. Shmoys (2010), *"Dynamic Assortment
  Optimization with a Multinomial Logit Choice Model and Capacity Constraint"*, *Operations
  Research* 58(6):1666–1680, `doi:10.1287/opre.1100.0866`.
- Denis Sauré and Assaf Zeevi (2013), *"Optimal Dynamic Assortment Planning with Demand Learning"*,
  *Manufacturing & Service Operations Management* 15(3):387–404, `doi:10.1287/msom.2013.0429`.
- Mika Sumida, Guillermo Gallego, Paat Rusmevichientong, Huseyin Topaloglu, and James Davis
  (2021), *"Revenue-Utility Tradeoff in Assortment Optimization Under the Multinomial Logit Model
  with Totally Unimodular Constraints"*, *Management Science* 67(5):2845–2869,
  `doi:10.1287/mnsc.2020.3657`.
- Antoine Désir, Vineet Goyal, and Jiawei Zhang (2022), *"Technical Note—Capacitated Assortment
  Optimization: Hardness and Approximation"*, *Operations Research* 70(2):893–904,
  `doi:10.1287/opre.2021.2142`.
- Shipra Agrawal, Vashist Avadhanula, Vineet Goyal, and Assaf Zeevi (2019), *"MNL-Bandit: A Dynamic
  Learning Approach to Assortment Selection"*, *Operations Research* 67(5):1453–1485,
  `doi:10.1287/opre.2018.1832`.
- Xi Chen and Yining Wang (2018), *"A note on a tight lower bound for capacitated MNL-bandit
  assortment selection models"*, *Operations Research Letters* 46(5):534–537,
  `doi:10.1016/j.orl.2018.08.006`.
-/

set_option autoImplicit false

namespace PNP.ConstrainedMNLChoiceAndBanditSynthesisAtlas

open PNP.MNLHyperplaneSwapAndCardFailureCore
open PNP.MNLTotallyUnimodularLPAndKnapsackHardnessCore
open PNP.MNLBanditEpochUCBAndMinimaxLowerCore
open PNP.TotalUnimodularityCharacterizationsCore
open PNP.CombinatorialAndLinearBanditLowerCore

/-! ## Section 1: Unifying Cardinality-Constrained MNL (`RSS '10`) with TU-LP Integrality (`Sumida '21`) -/

/-- Single-row cardinality constraint matrix `A = [1, 1, ..., 1] : Matrix (Fin 1) (Fin N) ℤ`,
realized directly as the 1-group specialization of `groupCapacityMatrix`. -/
def cardConstraintMatrix (N : Nat) : Matrix (Fin 1) (Fin N) ℤ :=
  groupCapacityMatrix (fun _ : Fin N => (0 : Fin 1))

/-- The cardinality constraint matrix `[1, ..., 1]` is totally unimodular (immediate from
`groupCapacityMatrix_isTotallyUnimodular` and live `TotalUnimodularityCharacterizationsCore`). -/
theorem cardConstraintMatrix_isTotallyUnimodular (N : Nat) :
    (cardConstraintMatrix N).IsTotallyUnimodular :=
  groupCapacityMatrix_isTotallyUnimodular (fun _ : Fin N => (0 : Fin 1))

/-- **Cross-Module Unification (`card_mnl_cc_lp_zero_gap`):**
despite breaking unconstrained revenue-ordered optimality (`rss10_card_ro_failure_witness`),
cardinality-constrained MNL (`|S| ≤ K`) admits BOTH:
1. `Rusmevichientong–Shen–Shmoys '10`'s exact `O(N^2)` pairwise line-intersection swap trajectory
   (`rss10_static_card_mnl_exact_trajectory`), AND
2. `Sumida et al. '21`'s `0`-gap totally unimodular Charnes–Cooper LP integrality: every basic
   feasible solution `(y0, y)` of the cardinality-constrained Charnes–Cooper LP corresponds to an
   exact binary assortment `S` with `|S| ≤ K` and identical revenue! -/
theorem card_mnl_cc_lp_zero_gap {N : Nat} (K : Nat) (r v : Fin N → ℚ) {v0 : ℚ}
    (hv0 : 0 < v0) (hv : ∀ i, 0 < v i) {y0 : ℚ} {y : Fin N → ℚ}
    (hbasic : IsCCBasicSolution (cardConstraintMatrix N) (fun _ => (K : ℤ)) v v0 y0 y) :
    let x := ccInverse v y0 y
    (∀ i, x i = 0 ∨ x i = 1) ∧
    ∃ S : Finset (Fin N),
      FeasibleBoxTU (cardConstraintMatrix N) (fun _ => (K : ℤ)) (indVec S) ∧
      mnlRatRevenue r v v0 (indVec S) = Finset.univ.sum (fun i => r i * y i) :=
  sumida21_cc_basic_solution_is_binary (cardConstraintMatrix_isTotallyUnimodular N)
    (fun _ => (K : ℤ)) r v hv0 hv hbasic

/-- **Pillar 1 Bundle — Cardinality-Constrained MNL & Dynamic Learning (`pillar1_card_mnl_and_learning`):**
unifies `RSS '10` revenue-ordered failure (`40 / 7 > 58 / 11`, gap `34 / 77`), `O(N^2)` swap
trajectory, `RSS '10` `O(N^2 log^2 T)` vs. `Sauré–Zeevi '13` `O(N log T)` sharpening, and the
cardinality TU-LP integrality bridge (`card_mnl_cc_lp_zero_gap`). -/
theorem pillar1_card_mnl_and_learning :
    (type_of% @rss10_card_opt_iff_topK_lines) ∧
    (type_of% rss10_card_ro_failure_witness) ∧
    (type_of% @rss10_static_card_mnl_exact_trajectory) ∧
    (type_of% rss10_witness_swap_trajectory) ∧
    (type_of% @mnlRevenue_lipschitz_in_weights) ∧
    (type_of% @mnl_etc_suboptimal_eliminated) ∧
    (type_of% @rss10_dynamic_etc_regret_bound) ∧
    (type_of% @saure_zeevi13_dynamic_regret_bound) ∧
    (type_of% @saure_zeevi13_dominates_rss10) ∧
    (type_of% @card_mnl_cc_lp_zero_gap) :=
  ⟨@rss10_card_opt_iff_topK_lines,
   rss10_card_ro_failure_witness,
   @rss10_static_card_mnl_exact_trajectory,
   rss10_witness_swap_trajectory,
   @mnlRevenue_lipschitz_in_weights,
   @mnl_etc_suboptimal_eliminated,
   @rss10_dynamic_etc_regret_bound,
   @saure_zeevi13_dynamic_regret_bound,
   @saure_zeevi13_dominates_rss10,
   @card_mnl_cc_lp_zero_gap⟩

/-! ## Section 2: TU-LP Integrality vs. Single-Knapsack `NP`-Hardness, `FPTAS`, & Knapsack `SoS` Bridge -/

/-- **Pillar 2 & Live Polyhedral/SoS Bridge (`pillar2_tu_lp_vs_knapsack_hardness_and_sos`):**
contrasts `Sumida et al. '21` totally unimodular Charnes–Cooper `0`-gap integrality (bridging
live `TotalUnimodularityCharacterizationsCore` Hoffman–Kruskal, network-like, and bipartite
incidence theorems) against `Désir–Goyal–Zhang '22` single-knapsack `2-Partition` `NP`-hardness,
exact `5 / 6` LP integrality gap (`15 / 2 > 20 / 3`), asymptotic `1 / 2` gap & tight `1 / 2`
rounding, and computable profit-scaled `FPTAS`, alongside live `GrigorievKnapsackSoSLowerBound`'s
linear `Ω(n)` SoS degree lower bound for knapsack refutations. -/
theorem pillar2_tu_lp_vs_knapsack_hardness_and_sos :
    (type_of% @sumida21_charnes_cooper_bijection) ∧
    (type_of% @sumida21_cc_basic_solution_is_binary) ∧
    (type_of% @sumida21_fractional_le_max_vertex) ∧
    (type_of% @groupCapacityMatrix_isTotallyUnimodular) ∧
    (type_of% @sumida21_revenue_utility_pareto_zero_gap) ∧
    (type_of% @dgz22_two_partition_to_knapsack_mnl_hardness) ∧
    (type_of% dgz22_two_partition_yes_no_witness) ∧
    (type_of% dgz22_knapsack_lp_gap_witness) ∧
    (type_of% @dgz22_knapsack_lp_gap_approaches_half) ∧
    (type_of% @dgz22_basic_lp_half_approx) ∧
    (type_of% @dgz22_knapsack_mnl_fptas) ∧
    (type_of% @PNP.TotalUnimodularityCharacterizationsCore.hoffman_kruskal_integral_vertices) ∧
    (type_of% @PNP.TotalUnimodularityCharacterizationsCore.isTotallyUnimodular_of_networkLike) ∧
    (type_of% @PNP.TotalUnimodularityCharacterizationsCore.bipartiteIncidence_isTotallyUnimodular) ∧
    (type_of% @PNP.GrigorievKnapsackSoSLowerBound.grigoriev_knapsack_half_linear_sos_degree_lb) :=
  ⟨@sumida21_charnes_cooper_bijection,
   @sumida21_cc_basic_solution_is_binary,
   @sumida21_fractional_le_max_vertex,
   @groupCapacityMatrix_isTotallyUnimodular,
   @sumida21_revenue_utility_pareto_zero_gap,
   @dgz22_two_partition_to_knapsack_mnl_hardness,
   dgz22_two_partition_yes_no_witness,
   dgz22_knapsack_lp_gap_witness,
   @dgz22_knapsack_lp_gap_approaches_half,
   @dgz22_basic_lp_half_approx,
   @dgz22_knapsack_mnl_fptas,
   @PNP.TotalUnimodularityCharacterizationsCore.hoffman_kruskal_integral_vertices,
   @PNP.TotalUnimodularityCharacterizationsCore.isTotallyUnimodular_of_networkLike,
   @PNP.TotalUnimodularityCharacterizationsCore.bipartiteIncidence_isTotallyUnimodular,
   @PNP.GrigorievKnapsackSoSLowerBound.grigoriev_knapsack_half_linear_sos_degree_lb⟩

/-! ## Section 3: `MNL-Bandit` Tight `Θ̃(√(N T))` Minimax Frontier & Combinatorial Bandit Bridge -/

/-- **Pillar 3 & Live Sequential-Bandit Bridge (`pillar3_mnl_bandit_minimax_and_comb_bridge`):**
unifies `AAGZ '19` geometric-epoch unbiased estimation (`𝔼[n_i] = v_i / v_0`), optimism
monotonicity, epoch-length denominator cancellation, and `Õ(√(N T))` UCB upper bound with
`Chen–Wang '18`'s tight `K`-independent `Ω(√(N T))` minimax lower bound (`K ≤ N / 4`), the `√K`
sharpening over `AAGZ '19`'s `Ω(√(N T / K))` lower bound, the mandatory `K = N` zero-regret guard,
and live `CombinatorialAndLinearBanditLowerCore`'s KL chain rule, predicate Pinsker–KL transport,
combinatorial semi-bandit (`Θ(√(m d T))`), full-bandit (`Ω(m^{3/2} √(d T))`), and linear-bandit
(`Ω(d √T)`) minimax lower-bound hierarchy. -/
theorem pillar3_mnl_bandit_minimax_and_comb_bridge :
    (type_of% @aagz19_thinning_conditional_prob_invariant) ∧
    (type_of% @aagz19_epoch_count_expectation) ∧
    (type_of% @aagz19_epoch_count_variance) ∧
    (type_of% @aagz19_epoch_length_expectation) ∧
    (type_of% @aagz19_optimism_monotonicity) ∧
    (type_of% @aagz19_epoch_regret_to_ucb_gap) ∧
    (type_of% @aagz19_mnl_bandit_sqrt_NT_upper_bound) ∧
    (type_of% @chen_wang18_mnl_bandit_k_independent_lb) ∧
    (type_of% @aagz19_disjoint_block_sqrt_NT_div_K_lb) ∧
    (type_of% @mnl_bandit_K_eq_N_zero_regret_guard) ∧
    (type_of% @PNP.CombinatorialAndLinearBanditLowerCore.adaTreeKL_eq_adaStepKLSum) ∧
    (type_of% @PNP.CombinatorialAndLinearBanditLowerCore.adaHitCount_pinsker_transport) ∧
    (type_of% @PNP.CombinatorialAndLinearBanditLowerCore.audibert_bubeck_lugosi14_semi_bandit_lower_bound) ∧
    (type_of% @PNP.CombinatorialAndLinearBanditLowerCore.cohen_hazan_koren17_full_bandit_lower_bound) ∧
    (type_of% @PNP.CombinatorialAndLinearBanditLowerCore.rusmevichientong_tsitsiklis10_linear_bandit_lb) :=
  ⟨@aagz19_thinning_conditional_prob_invariant,
   @aagz19_epoch_count_expectation,
   @aagz19_epoch_count_variance,
   @aagz19_epoch_length_expectation,
   @aagz19_optimism_monotonicity,
   @aagz19_epoch_regret_to_ucb_gap,
   @aagz19_mnl_bandit_sqrt_NT_upper_bound,
   @chen_wang18_mnl_bandit_k_independent_lb,
   @aagz19_disjoint_block_sqrt_NT_div_K_lb,
   @mnl_bandit_K_eq_N_zero_regret_guard,
   @PNP.CombinatorialAndLinearBanditLowerCore.adaTreeKL_eq_adaStepKLSum,
   @PNP.CombinatorialAndLinearBanditLowerCore.adaHitCount_pinsker_transport,
   @PNP.CombinatorialAndLinearBanditLowerCore.audibert_bubeck_lugosi14_semi_bandit_lower_bound,
   @PNP.CombinatorialAndLinearBanditLowerCore.cohen_hazan_koren17_full_bandit_lower_bound,
   @PNP.CombinatorialAndLinearBanditLowerCore.rusmevichientong_tsitsiklis10_linear_bandit_lb⟩

/-! ## Section 4: Complexity-Barrier & Relativization Fences and Certified Witness Bundle -/

/-- **Classical Complexity-Barrier & Relativization Fence (`bridge_complexity_barriers_fence`):**
explicitly fences BOTH:
1. Polyhedral / LP-relaxation and dynamic-programming complexity boundaries (`TU` `0`-gap integrality
   vs. single-knapsack `2-Partition` `NP`-hardness, `5 / 6` LP integrality gap, and `Grigoriev`
   knapsack SoS degree bounds), AND
2. Black-box statistical / oracle-query sequential learning lower bounds (`Chen–Wang '18`
   `Ω(√(N T))` `MNL-Bandit` lower bound and live combinatorial/linear bandit lower bounds)
off from unrelativized Boolean circuit or proof-complexity separations via:
- `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` and
  `algebrization_prevents_p_eq_np_and_p_neq_np`;
- `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`; and
- `PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`. -/
theorem bridge_complexity_barriers_fence :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
      [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩

/-- **Complete Constructive Witness Bundle (`witness_constrained_mnl_and_bandit_bundle`):**
collects every certified finite rational and arithmetic witness across all three core modules:
1. `RSS '10` cardinality `RO` failure (`40 / 7 > 58 / 11`, gap `34 / 77`) and swap crossing `71 / 12`;
2. `RSS '10` `O(N^2 log^2 T)` vs. `Sauré–Zeevi '13` `O(N log T)` sharpening (`40,000` vs. `200`, `200×`);
3. `DGZ '22` `2-Partition → Knapsack MNL` `YES`/`NO` witnesses and `5 / 6` LP integrality gap
   (`15 / 2 > 20 / 3`, ratio `8 / 9`); and
4. `AAGZ '19` / `Chen–Wang '18` geometric-epoch moments (`3 / 4`, `21 / 16`) and `√K` tightening
   (`4×` at `K = 16`, `(5 / 243)^2 * (3 / 4) > 1 / 64^2`). -/
theorem witness_constrained_mnl_and_bandit_bundle :
    (type_of% rss10_card_ro_failure_witness) ∧
    (type_of% rss10_witness_swap_trajectory) ∧
    (type_of% witness_rss10_vs_sz13_regret_separation) ∧
    (type_of% dgz22_two_partition_yes_no_witness) ∧
    (type_of% dgz22_knapsack_lp_gap_witness) ∧
    (type_of% witness_mnl_bandit_moments_and_sqrtK_rat) :=
  ⟨rss10_card_ro_failure_witness,
   rss10_witness_swap_trajectory,
   witness_rss10_vs_sz13_regret_separation,
   dgz22_two_partition_yes_no_witness,
   dgz22_knapsack_lp_gap_witness,
   witness_mnl_bandit_moments_and_sqrtK_rat⟩

/-! ## Section 5: Unified Peano-Free Constrained MNL & `MNL-Bandit` Atlas -/

/-- **Master Peano-Free Constrained MNL & `MNL-Bandit` Synthesis Atlas
(`constrained_mnl_choice_and_bandit_atlas`):**
packages every Peano-free theorem across all four modules (`MNLHyperplaneSwapAndCardFailureCore`,
`MNLTotallyUnimodularLPAndKnapsackHardnessCore`, `MNLBanditEpochUCBAndMinimaxLowerCore`, and
`ConstrainedMNLChoiceAndBanditSynthesisAtlas`) into a single unconditional Peano-free theorem. -/
theorem constrained_mnl_choice_and_bandit_atlas :
    (type_of% pillar1_card_mnl_and_learning) ∧
    (type_of% pillar2_tu_lp_vs_knapsack_hardness_and_sos) ∧
    (type_of% pillar3_mnl_bandit_minimax_and_comb_bridge) ∧
    (type_of% bridge_complexity_barriers_fence) ∧
    (type_of% witness_constrained_mnl_and_bandit_bundle) :=
  ⟨pillar1_card_mnl_and_learning,
   pillar2_tu_lp_vs_knapsack_hardness_and_sos,
   pillar3_mnl_bandit_minimax_and_comb_bridge,
   bridge_complexity_barriers_fence,
   witness_constrained_mnl_and_bandit_bundle⟩

/-! ## Section 6: Strictly Isolated Peano-Conditional Grand Barrier Capstone -/

/-- **Strictly Isolated Peano-Conditional Grand Barrier Capstone
(`constrained_mnl_grand_barrier_peano_capstone`):**
the **sole** declaration across all four modules (`MNLHyperplaneSwapAndCardFailureCore`,
`MNLTotallyUnimodularLPAndKnapsackHardnessCore`, `MNLBanditEpochUCBAndMinimaxLowerCore`, and
`ConstrainedMNLChoiceAndBanditSynthesisAtlas`) assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. It pairs the complete Peano-free
constrained-MNL and `MNL-Bandit` atlas (`constrained_mnl_choice_and_bandit_atlas`) with
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. Unrelativized `P` versus `NP`
remains completely open and is not claimed. -/
theorem constrained_mnl_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
    (type_of% constrained_mnl_choice_and_bandit_atlas) :=
  let hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hc.1, hc.2.1⟩,
   ⟨hb.1.1.1, hb.2.2.1.2.2⟩,
   constrained_mnl_choice_and_bandit_atlas⟩

end PNP.ConstrainedMNLChoiceAndBanditSynthesisAtlas
