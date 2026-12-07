/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CVRPIteratedTourPartitioningCore
import PNP.TreeCVRPHardnessAndPTASSeparationCore
import PNP.SubAlphaPlusOneCVRPDichotomyCore
import PNP.SubThreeHalvesAtspAndSubtourLPAtlas
import PNP.HeldKarpSubtourGapAndTJoinCore
import PNP.EuclideanTSPPTASArora98Atlas
import PNP.SublinearMSTAndMetricEstimationTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Capacitated Vehicle Routing (`CVRP`) Approximation, Tree Hardness, & Barrier Atlas

This zero-direct-Mathlib atlas module synthesizes the three-module Capacitated Vehicle Routing
Problem (`CVRP`) development (`CVRPIteratedTourPartitioningCore`,
`TreeCVRPHardnessAndPTASSeparationCore`, and `SubAlphaPlusOneCVRPDichotomyCore`) and bridges it
into eight live routing, geometric-PTAS, sublinear-MST, bounded-arithmetic, and complexity-barrier
modules in this repository:

1. **Iterated Tour Partitioning, Radial & TSP Lower Bounds, & Bounded-Capacity `CVRP`
   (`cvrp_itp_core_synthesis`):**
   - `Dantzig–Ramser '59` (`doi:10.1287/mnsc.6.1.80`) & `Haimovich–Rinnooy Kan '85`
     (`doi:10.1287/moor.10.4.527`): splittable and unit radial lower bounds
     `(2 / Q) ∑ dem(v) d(0, v) ≤ OPT`, `OPT_TSP ≤ OPT_CVRP`, customer-only cycle shortcutting
     `L(τ_C) ≤ OPT_TSP`, and exact `Q`-shift cyclic `ITP` averaging
     `Avg_ITP = (1 - 1 / Q) L(τ_C) + (2 / Q) ∑ d(0, v) ≤ (1 + (1 - 1 / Q) α) OPT`.
   - `Altinkemer–Gavish '90` (`doi:10.1287/trsc.24.4.294`) arbitrary-demand splittable
     `1 + (1 - 1 / Q) α`, `Altinkemer–Gavish '87` (`doi:10.1016/0167-6377(87)90012-5`)
     bounded-capacity unsplittable `(1 - 2 / Q) α + 2 = α + 2 - 2 α / Q` (`2` at `α = 3/2, Q = 2`
     vs. asymptotic `7 / 2`), and `Bompadre–Dror–Orlin '06` (`doi:10.1016/j.disopt.2006.04.002`)
     radial-internal slack and `Ω(1 / Q³)` improvement.
   - Exact `7`-node shortest-path metric witness (`Q = 3`, `OPT_CVRP = 30`, `RadialLB = 22 ≤ 30`,
     `OPT_TSP = 21 ≤ 30`, `L(τ_C) = 12`, `Avg_ITP = 30`, `L_int = 8`) vs. the `4`-node non-metric
     counterexample (`OPT_TSP / OPT_CVRP = 101 / 3`).
2. **Tree-`CVRP` Strong `NP`-Completeness, `WantedExt` Discharges, & Splittable vs. Unsplittable
   `PTAS` Separation (`tree_cvrp_hardness_and_ptas_synthesis`):**
   - Exact polynomial-size strong `NP`-completeness reductions `3-SAT ≤_p 3-PARTITION ≤_p CVRP`
     and `3-SAT ≤_p 3-PARTITION ≤_p TCVRP` (with computable certificate verification and proved
     `SimpleGraph.IsTree`), discharging both open `atlas-lean` `CVRPWanted` and
     `CapacitatedVehicleRoutingTreesWanted` specifications.
   - `Labbé–Laporte–Mercure '91` (`doi:10.1287/opre.39.4.616`) `PARTITION ≤_p TCVRP` broom-tree
     reduction with exact `3 / 2` gap and `6`-node broom witness (`Q = 9`: `w_yes = [3,4,5,6] ->
     40` vs. unsplittable `w_no = [3,5,5,5] -> 60`, splittable `40`, exact `60 / 40 = 3 / 2` gap).
   - `Hamaguchi–Katoh '98` (`doi:10.1007/3-540-49381-6_42`) `3 / 2` splittable tree bound,
     `Mathieu–Zhou '23` (`doi:10.1145/3575799`) `(1 + ε)` splittable `PTAS` vs. `Mathieu–Zhou '25`
     (`doi:10.1007/s10107-024-02094-z`) tight `(3 / 2 + ε)` unsplittable `Tree-CVRP`, and
     `Jayaprakash–Salavatipour '23` (`doi:10.1145/3582500`) balanced tree-centroid theorem and
     bounded-treewidth `QPTAS`.
3. **Breaking `α + 1` & `α + 2`: `BTV '23` Dichotomy & `FMRS '25` Unsplittable Bounds
   (`sub_alpha_plus_one_cvrp_synthesis`):**
   - `Blauth–Traub–Vygen '23` (`doi:10.1007/s10107-022-01841-4`): exact nonnegative weighted detour
     identity, Markov heavy-detour bound, and radial-slack vs. tight-radial dichotomy achieving
     `α + 1 - ε` (`ε > 1 / 3000` at `α = 3 / 2`) and unsplittable `α + 2 (1 - ε)`.
   - `Friggstad–Mousavi–Rahgoshay–Salavatipour '25` (`doi:10.1287/moor.2022.0097`): combinatorial
     `α + 7 / 4` (`13 / 4` at `α = 3 / 2` via `δ`-tank and exact Bernoulli parity `𝔼[⌈K/2⌉] ≤ 3/4`)
     and LP-guided `α + 1 + ln 2 + δ` (`< 3.194 + δ < 7 / 2` via `Real.log 2 < 69315 / 100000`).
4. **Cross-Trunk Bridges & Single Isolated `Peano`-Consistency Capstone (`Sections 2–4`):**
   - Connects directly to `PNP.SubThreeHalvesAtspAndSubtourLPAtlas`,
     `PNP.HeldKarpSubtourGapAndTJoinCore`, `PNP.EuclideanTSPPTASArora98Atlas`,
     `PNP.SublinearMSTAndMetricEstimationTheorem`, `PNP.AlgebrizationBarrier`,
     `PNP.NaturalProofsBarrier`, `PNP.PichVTC0AndVNC1Unprovability`, and `PNP.GrandBarrierSynthesis`,
     isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
     final capstone `capacitated_vehicle_routing_grand_barrier_peano_capstone`.

## Prior-Art Credit & Scope Deductions

- All `12` `CVRP` papers cited above carry verified Crossref DOIs; zero `TSP`/`ATSP` DOIs from
  companion routing atlases are duplicated here.
- External Lean 4 formalizations strictly deducted and credited:
  * `https://github.com/google-deepmind/formal-papers` (commit
    `91adefe6461210c45db016e24d90cbff62062886`): `VehicleRouting/Capacitated.lean`,
    `VehicleRouting.lean`, and `RouteNeighborhoods.lean` (data-structure carriers and empty-route
    invariances only).
  * `https://github.com/facebookresearch/atlas-lean` (commit
    `398e3c3677d0b7ad804cbe247d1529e838b1a9ee`): `MetricTSP.lean`, `FixedRouteFeasibility.lean`,
    and the discharged open specifications `WantedExt/Complexity/NPComplete/CVRPWanted.lean` and
    `WantedExt/Complexity/NPComplete/CapacitatedVehicleRoutingTreesWanted.lean`.
  * `https://github.com/cslib-community/cslib-frontier` (commit
    `92616e32c88362340207ec6be0285ea9e8b17b5b`): `Christofides.lean`.
  * `https://github.com/mahdi-jfri/MetricTSPBelow3Over2` (commit
    `46e728bc332b8c1226ac46e453ef138f6aeef9f8`): `MetricTSP/Final/Main.lean`.
-/

set_option autoImplicit false

namespace PNP.CapacitatedVehicleRoutingAtlas

open PNP.CVRPIteratedTourPartitioningCore
open PNP.TreeCVRPHardnessAndPTASSeparationCore
open PNP.SubAlphaPlusOneCVRPDichotomyCore

/-! ## Section 1: Unified Three-Module `CVRP` Core Synthesis Packages -/

/-- **Pillar 1 — Iterated Tour Partitioning, Radial & TSP Lower Bounds, & Bounded-Capacity `CVRP`
(`cvrp_itp_core_synthesis`):**
unifies `Dantzig–Ramser '59`, `Haimovich–Rinnooy Kan '85`, `Altinkemer–Gavish '87/'90`,
`Bompadre–Dror–Orlin '06`, the exact `7`-node shortest-path witness (`Q = 3`, `OPT = 30`), and the
`4`-node non-metric `101 / 3` triangle-inequality necessity counterexample. -/
theorem cvrp_itp_core_synthesis :
    (type_of% @hrk85_radial_lower_bound_splittable) ∧
    (type_of% @hrk85_opt_tsp_le_cvrp) ∧
    (type_of% @customerCycle_le_fullTour) ∧
    (type_of% @hrk85_exact_q_shift_cyclic_average) ∧
    (type_of% @hrk85_cyclic_itp_approx_bound) ∧
    (type_of% @ag90_splittable_itp_approx_bound) ∧
    (type_of% @ag87_unsplittable_bounded_capacity_approx) ∧
    (type_of% ag87_q2_exact_two_vs_asymptotic) ∧
    (type_of% @bdo06_radial_internal_slack_lb) ∧
    (type_of% @bdo06_cubic_slack_dichotomy) ∧
    (type_of% bdo06_star_cluster_shift_slack_witness) ∧
    (type_of% cvrp7_complete_witness) ∧
    (type_of% nonMetric4_tsp_over_cvrp_counterexample) :=
  ⟨@hrk85_radial_lower_bound_splittable,
   @hrk85_opt_tsp_le_cvrp,
   @customerCycle_le_fullTour,
   @hrk85_exact_q_shift_cyclic_average,
   @hrk85_cyclic_itp_approx_bound,
   @ag90_splittable_itp_approx_bound,
   @ag87_unsplittable_bounded_capacity_approx,
   ag87_q2_exact_two_vs_asymptotic,
   @bdo06_radial_internal_slack_lb,
   @bdo06_cubic_slack_dichotomy,
   bdo06_star_cluster_shift_slack_witness,
   cvrp7_complete_witness,
   nonMetric4_tsp_over_cvrp_counterexample⟩

/-- **Pillar 2 — Tree-`CVRP` Strong `NP`-Completeness, `WantedExt` Discharges, & `PTAS`/`QPTAS`
Separation (`tree_cvrp_hardness_and_ptas_synthesis`):**
unifies `CVRPWanted` and `CapacitatedVehicleRoutingTreesWanted` discharges (`verifyCVRP_iff`,
`sat3_reduces_to_cvrp`, `sat3_reduces_to_tcvrp`), `Labbé–Laporte–Mercure '91` (`PARTITION ≤_p TCVRP`
and the `6`-node `3/2` broom witness), `Hamaguchi–Katoh '98`, `Mathieu–Zhou '23/'25`, and
`Jayaprakash–Salavatipour '23` balanced tree centroid & bounded-treewidth `QPTAS`. -/
theorem tree_cvrp_hardness_and_ptas_synthesis :
    (type_of% @verifyCVRP_iff) ∧
    (type_of% @sat3_reduces_to_cvrp) ∧
    (type_of% @broomGraph_isTree) ∧
    (type_of% @broom_walk_crosses_stem_ge_two) ∧
    (type_of% @llm91_partition_reduces_to_tcvrp) ∧
    (type_of% @sat3_reduces_to_tcvrp) ∧
    (type_of% llm91_six_node_broom_three_halves_witness) ∧
    (type_of% @hk98_tree_edge_lower_bound) ∧
    (type_of% @hk98_splittable_tree_three_halves) ∧
    (type_of% @mz23_demand_rounding_cost_bound) ∧
    (type_of% @mz23_splittable_ptas_dp_bound) ∧
    (type_of% @mz25_three_tier_packing_bound) ∧
    (type_of% @mz23_vs_mz25_separation) ∧
    (type_of% @tree_exists_balanced_centroid) ∧
    (type_of% @js23_centroid_depth_le_log) ∧
    (type_of% @js23_bounded_treewidth_qptas_bound) :=
  ⟨@verifyCVRP_iff,
   @sat3_reduces_to_cvrp,
   @broomGraph_isTree,
   @broom_walk_crosses_stem_ge_two,
   @llm91_partition_reduces_to_tcvrp,
   @sat3_reduces_to_tcvrp,
   llm91_six_node_broom_three_halves_witness,
   @hk98_tree_edge_lower_bound,
   @hk98_splittable_tree_three_halves,
   @mz23_demand_rounding_cost_bound,
   @mz23_splittable_ptas_dp_bound,
   @mz25_three_tier_packing_bound,
   @mz23_vs_mz25_separation,
   @tree_exists_balanced_centroid,
   @js23_centroid_depth_le_log,
   @js23_bounded_treewidth_qptas_bound⟩

/-- **Pillar 3 — Breaking `α + 1` & `α + 2`: `BTV '23` Dichotomy & `FMRS '25` Unsplittable Bounds
(`sub_alpha_plus_one_cvrp_synthesis`):**
unifies the weighted detour decomposition, Markov heavy-detour bound, `BTV '23` sub-`α + 1`
(`ε > 1/3000` at `α = 3/2`) and sub-`α + 2` dichotomies, `FMRS '25` `δ`-tank, independent
Bernoulli parity `𝔼[⌈K/2⌉] ≤ 3/4`, combinatorial `α + 7/4` (`13/4`), LP-guided `α + 1 + ln 2 + δ`
(`< 3.194 + δ < 7/2`), and the complete splittable/unsplittable threshold chain. -/
theorem sub_alpha_plus_one_cvrp_synthesis :
    (type_of% @btv23_weighted_detour_identity) ∧
    (type_of% @btv23_markov_heavy_detour_bound) ∧
    (type_of% btv23Eps_gt_one_over_3000) ∧
    (type_of% @btv23_splittable_sub_alpha_plus_one) ∧
    (type_of% @btv23_unsplittable_sub_alpha_plus_two) ∧
    (type_of% btv23_regime_witnesses) ∧
    (type_of% @fmrs25_delta_tank_bound) ∧
    (type_of% @ceil_half_eq_half_add_parity) ∧
    (type_of% @fmrs25_bernoulli_ceil_half_le_three_quarters) ∧
    (type_of% @fmrs25_combinatorial_alpha_plus_seven_quarters) ∧
    (type_of% @fmrs25_lp_uncovered_prob_le_exp_neg) ∧
    (type_of% log_two_lt_rational_bound) ∧
    (type_of% @fmrs25_lp_guided_alpha_plus_one_plus_ln2) ∧
    (type_of% @cvrp_approximation_threshold_chain) :=
  ⟨@btv23_weighted_detour_identity,
   @btv23_markov_heavy_detour_bound,
   btv23Eps_gt_one_over_3000,
   @btv23_splittable_sub_alpha_plus_one,
   @btv23_unsplittable_sub_alpha_plus_two,
   btv23_regime_witnesses,
   @fmrs25_delta_tank_bound,
   @ceil_half_eq_half_add_parity,
   @fmrs25_bernoulli_ceil_half_le_three_quarters,
   @fmrs25_combinatorial_alpha_plus_seven_quarters,
   @fmrs25_lp_uncovered_prob_le_exp_neg,
   log_two_lt_rational_bound,
   @fmrs25_lp_guided_alpha_plus_one_plus_ln2,
   @cvrp_approximation_threshold_chain⟩

/-! ## Section 2: Cross-Trunk Bridges (`TSP`/`ATSP`, Euclidean `PTAS`, Sublinear `MST`, & Barriers) -/

/-- **Bridge 1 — Metric `TSP`/`ATSP` Subtour-LP & Non-Metric Necessity Contrast
(`cvrp_bridge_sub_three_halves_tsp_and_subtour_lp`):**
pairs the `CVRP` tour-partitioning (`α + 1`, `α + 1 - ε`, `α + 7/4`, `α + 1 + ln 2`) and
non-metric `OPT_TSP / OPT_CVRP = 101 / 3` counterexample with
`PNP.SubThreeHalvesAtspAndSubtourLPAtlas` (`sub_three_halves_atsp_and_subtour_lp_unconditional_atlas`,
`sat3_reduces_to_atsp_and_sym_metric_tsp`) and `PNP.HeldKarpSubtourGapAndTJoinCore`
(`gk_heldKarp_gap_approaches_four_thirds`, `g2_nonMetric_necessity_counterexample`), directly
supplying sub-`3/2` Metric `TSP` (`α = 3/2 - ε₀`) as the black-box tour oracle for `CVRP`. -/
theorem cvrp_bridge_sub_three_halves_tsp_and_subtour_lp :
    (type_of% PNP.SubThreeHalvesAtspAndSubtourLPAtlas.sub_three_halves_atsp_and_subtour_lp_unconditional_atlas) ∧
    (type_of% @PNP.SubThreeHalvesAtspAndSubtourLPAtlas.sat3_reduces_to_atsp_and_sym_metric_tsp) ∧
    (type_of% @PNP.HeldKarpSubtourGapAndTJoinCore.gk_heldKarp_gap_approaches_four_thirds) ∧
    (type_of% PNP.HeldKarpSubtourGapAndTJoinCore.g2_nonMetric_necessity_counterexample) ∧
    (type_of% nonMetric4_tsp_over_cvrp_counterexample) ∧
    (type_of% @sat3_reduces_to_cvrp) ∧
    (type_of% @sat3_reduces_to_tcvrp) :=
  ⟨PNP.SubThreeHalvesAtspAndSubtourLPAtlas.sub_three_halves_atsp_and_subtour_lp_unconditional_atlas,
   @PNP.SubThreeHalvesAtspAndSubtourLPAtlas.sat3_reduces_to_atsp_and_sym_metric_tsp,
   @PNP.HeldKarpSubtourGapAndTJoinCore.gk_heldKarp_gap_approaches_four_thirds,
   PNP.HeldKarpSubtourGapAndTJoinCore.g2_nonMetric_necessity_counterexample,
   nonMetric4_tsp_over_cvrp_counterexample,
   @sat3_reduces_to_cvrp,
   @sat3_reduces_to_tcvrp⟩

/-- **Bridge 2 — Planar Euclidean `PTAS` & Sublinear `MST` Regime Contrast
(`cvrp_bridge_euclidean_ptas_and_sublinear_mst`):**
contrasts geometric and structural tractability (`EuclideanTSPPTASArora98Atlas` planar `(1 + ε)`
`TSP` `PTAS`, `MZ '23` splittable Tree-`CVRP` `(1 + ε)` `PTAS`, `JS '23` bounded-treewidth
`QPTAS`, and `SublinearMSTAndMetricEstimationTheorem` sublinear `MST` weight estimation) against
the sharp `3 / 2` unsplittable Tree-`CVRP` `NP`-hardness barrier (`LLM '91` / `MZ '25`). -/
theorem cvrp_bridge_euclidean_ptas_and_sublinear_mst :
    Nonempty PNP.EuclideanTSPPTASArora98Atlas.EuclideanTSPPTASArora98AtlasPackage ∧
    (type_of% PNP.SublinearMSTAndMetricEstimationTheorem.sublinear_mst_and_metric_estimation_theorem) ∧
    (type_of% @mz23_splittable_ptas_dp_bound) ∧
    (type_of% @js23_bounded_treewidth_qptas_bound) ∧
    (type_of% llm91_six_node_broom_three_halves_witness) :=
  ⟨⟨PNP.EuclideanTSPPTASArora98Atlas.euclidean_tsp_ptas_arora98_grand_atlas⟩,
   PNP.SublinearMSTAndMetricEstimationTheorem.sublinear_mst_and_metric_estimation_theorem,
   @mz23_splittable_ptas_dp_bound,
   @js23_bounded_treewidth_qptas_bound,
   llm91_six_node_broom_three_halves_witness⟩

/-- **Bridge 3 — Relativization, Algebrization, Natural Proofs, & Bounded-Arithmetic Barriers
(`cvrp_bridge_classical_and_bounded_arith_barriers`):**
connects the strong `NP`-completeness reductions (`3-SAT ≤_p CVRP`, `3-SAT ≤_p TCVRP`) and `3/2`
unsplittable hardness gap to the repository's unconditional complexity-barrier infrastructure
(`AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, and the
Peano-free `GrandBarrierSynthesis` seven-way `¬ InP satWord` equivalence and constructive
separations), noting honestly that `P ≠ NP` remains open. -/
theorem cvrp_bridge_classical_and_bounded_arith_barriers :
    (type_of% PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence) ∧
    (type_of% PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 3: Master Peano-Free Unconditional `CVRP` Grand Atlas -/

/-- **Master Peano-Free Capacitated Vehicle Routing Atlas
(`capacitated_vehicle_routing_unconditional_atlas`):**
unites all three core `CVRP` modules and all three cross-trunk bridges into a single unconditional
theorem **without** any Peano-arithmetic consistency hypothesis. -/
theorem capacitated_vehicle_routing_unconditional_atlas :
    (type_of% cvrp_itp_core_synthesis) ∧
    (type_of% tree_cvrp_hardness_and_ptas_synthesis) ∧
    (type_of% sub_alpha_plus_one_cvrp_synthesis) ∧
    (type_of% cvrp_bridge_sub_three_halves_tsp_and_subtour_lp) ∧
    (type_of% cvrp_bridge_euclidean_ptas_and_sublinear_mst) ∧
    (type_of% cvrp_bridge_classical_and_bounded_arith_barriers) :=
  ⟨cvrp_itp_core_synthesis,
   tree_cvrp_hardness_and_ptas_synthesis,
   sub_alpha_plus_one_cvrp_synthesis,
   cvrp_bridge_sub_three_halves_tsp_and_subtour_lp,
   cvrp_bridge_euclidean_ptas_and_sublinear_mst,
   cvrp_bridge_classical_and_bounded_arith_barriers⟩

/-! ## Section 4: Single Isolated `Peano`-Consistency Grand Barrier Capstone -/

/-- **Single Isolated `Peano`-Consistency Grand Barrier Capstone
(`capacitated_vehicle_routing_grand_barrier_peano_capstone`):**
the **SOLE** declaration across this four-module `CVRP` formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
`capacitated_vehicle_routing_unconditional_atlas` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. Unrelativized `P vs NP`
remains open and is not claimed. -/
theorem capacitated_vehicle_routing_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% capacitated_vehicle_routing_unconditional_atlas) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨capacitated_vehicle_routing_unconditional_atlas,
    ⟨hbar.1.1.1, hbar.1.1.2.2.2.2.2.2⟩⟩

end PNP.CapacitatedVehicleRoutingAtlas
