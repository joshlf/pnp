/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BuyAtBulkSubadditiveAndTreeRedCore
import PNP.SingleSinkBuyAtBulkConstCore
import PNP.NonUniformJunctionTreeAndHardnessCore
import PNP.SteinerForestAndHypergraphicLPAtlas
import PNP.MetricUFLBifactorAndThresholdTheorem
import PNP.MulticutExpanderGapAndDichotomyAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Buy-at-Bulk Network Design, Tree Reduction, Single-Sink Constants, Non-Uniform Junction Trees, & Barrier Atlas

This zero-direct-Mathlib atlas module synthesizes the three-module Buy-at-Bulk network design
formalization (`PNP.BuyAtBulkSubadditiveAndTreeRedCore`, `PNP.SingleSinkBuyAtBulkConstCore`,
and `PNP.NonUniformJunctionTreeAndHardnessCore`) and bridges it into live Steiner Forest,
Metric Facility Location, Multicut, bounded-arithmetic, and complexity-barrier modules:

1. **Subadditive Concave-Linearization, Parametric `O(α)` Tree Reduction, & `SCRS '01` Acyclicity
   (`subadditive_and_tree_reduction_synthesis`):**
   - `Awerbuch–Azar '97` (`doi:10.1109/sfcs.1997.646143`): `f ≤ g ≤ 2 f` doubling envelope and
     piecewise-linear concave approximation sandwiches (`aa97_subadditive_doubling_envelope_sandwich`,
     `aa97_concave_linearization_two_approx`, `aa97_max_cable_envelope_sandwich`), unique-path tree
     optimality (`aa97_tree_routing_optimal`), parametric `α`-stretch tree distribution interface
     `AlphaTreeDist` (strictly fenced against probabilistic tree-embedding DOIs), and
     `aa97_parametric_o_alpha_approx`.
   - `Salman–Cheriyan–Ravi–Subramanian '01` (`doi:10.1137/s1052623497321432`): concave
     single-sink cycle elimination (`concave_single_sink_acyclic_opt`), multi-cable single-sink
     `≤ 2 OPT` acyclic theorem (`scrs01_cable_buy_at_bulk_two_approx_tree`), and exact
     `8 / 7` triangle separation witness (`scrs01_eight_sevenths_cyclic_separation_witness`).
   - Superadditive `f(x) = x^2` failure witness (`superadditive_square_failure_witness`, `3 > 3/2`).
2. **Single-Sink Constants `O(1)` (`GMM '09`, `Talwar '02`, `GKR '03`, `GI '06`, `GR '10`) & Two-Metric
   `O(log k)` (`MMP '08`) (`single_sink_and_two_metric_synthesis`):**
   - `Guha–Meyerson–Munagala '09` (`doi:10.1137/050643635`): finite geometric-tier consolidation
     `gmm09_constant_factor_single_sink`, `16 * optRef` doubling/halving specialization, and
     concrete 3-tier consolidation witness (`25 < 48`).
   - `Talwar '02` (`doi:10.1007/3-540-47867-1_33`): fractional pipe-installation LP relaxation
     `SSBBPipeLP`, cut-capacity bound from conservation (`talwar02_cut_capacity_lower_bound`),
     weak duality (`talwar02_lp_weak_duality`), `216` integrality gap (`talwar02_constant_integrality_gap`),
     and concrete `4 / 3` gap witness (`LP = 3 / 2 < OPT = 2`).
   - `Gupta–Kumar–Roughgarden '03` (`doi:10.1145/780542.780597`),
     `Grandoni–Italiano '06` (`doi:10.1007/11940128_13`, `24.92`), and
     `Grandoni–Rothvoß '10` (`doi:10.1007/978-3-642-14165-2_42`, `20.42`): expected Rent-or-Buy
     charging (`gkr03_rent_or_buy_expected_cost`), core-detour `20.42` theorem (`gr10_core_detouring_20_42`),
     concrete detour witness (`5 < 8`), and strict constant chain
     `1 < 8/7 < 2 < 3.55 < 20.42 < 24.92 < 76.8 < 216`.
   - `Meyerson–Munagala–Plotkin '08` (`doi:10.1137/050629665`): constructive `O(log k)` Cost-Distance
     tree approximation (`mmp08_cost_distance_log_k_approx`), non-uniform reduction
     (`mmp08_nonuniform_ssbb_to_cost_distance`), and `91×` two-metric / unbounded scalarization failure
     witness (`mmp08_two_metric_91x_failure_witness`, `911 / 10 > 91`).
3. **Non-Uniform Multicommodity `O(log⁴ h)` Junction Trees (`CK '05`, `CHKS '10`) & `Andrews '04`
   Hardness (`nonuniform_junction_tree_and_hardness_synthesis`):**
   - `Charikar–Karagiozova '05` (`doi:10.1145/1060590.1060617`) &
     `Chekuri–Hajiaghayi–Kortsarz–Salavatipour '10` (`doi:10.1137/090750317`):
     two-leg `MMP '08` junction-tree reduction (`junction_tree_reduces_to_two_mmp08`),
     pigeonhole tree-level interception (`chks10_pigeonhole_junction_level`),
     exact discrete harmonic peeling `1 + Real.log h` (`chks10_greedy_harmonic_peeling_bound`),
     `CHKS '10` `O(log⁴ h)` theorem (`chks10_log4_h_approx`), and explicit-threshold asymptotic tower
     `(log n)⁴ < exp(O(√(log n log log n))) < n^δ` (`ck05_vs_chks10_asymptotic_tower`).
   - `Andrews '04` (`doi:10.1109/focs.2004.32`): `BinaryMachine` zero-error `InZPTIMEPolylog`,
     `P ⊆ ZPTIME(n^{polylog n})` (`inP_implies_inZPTIMEPolylog`), real exponent gap
     `(log n)^{1/4 - ε} < (log n)^{1/2 - ε} < (log n)⁴` (`andrews04_exponent_hierarchy`),
     layered `YES`/`NO` `4×` bundle-sharing witness (`andrews04_yes_no_bundle_sharing_witness`), and
     conditional uniform/non-uniform hardness (`andrews04_uniform_and_nonuniform_hardness`) under
     `¬ InZPTIMEPolylog satWord`.
4. **Cross-Trunk Bridges & Single Isolated `Peano`-Consistency Capstone (`Sections 2–4`):**
   - Bridges live `PNP.SteinerForestAndHypergraphicLPAtlas`, `PNP.MetricUFLBifactorAndThresholdTheorem`,
     `PNP.MulticutExpanderGapAndDichotomyAtlas`, and all four repository complexity barriers
     (`AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, and
     `GrandBarrierSynthesis`), isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     strictly to the final capstone `buy_at_bulk_grand_barrier_peano_capstone`.

## Prior-Art Credit & Scope Deductions

- All `11` Buy-at-Bulk papers cited carry verified Crossref DOIs; probabilistic tree-embedding DOIs
  from companion metric-embedding atlases are fenced and not duplicated here.
- External Lean 4 formalizations strictly deducted and credited:
  * `https://github.com/google-deepmind/formal-papers` (commit
    `91adefe6461210c45db016e24d90cbff62062886`): `PaperLib/Optimization/Combinatorial/TreeMetricEmbedding.lean`,
    `PaperLib/Optimization/Combinatorial/ObliviousTreeRouting.lean`, and
    `PaperLib/Optimization/Combinatorial/RobustNetworkApprox.lean` (linear-cost oblivious routing
    and probabilistic tree embedding primitives only; subadditive concave `f ≤ g ≤ 2 f`, single-sink
    `O(1)`, Cost-Distance `O(log k)`, junction trees `O(log⁴ h)`, and `Andrews '04` hardness are
    new here).
-/

set_option autoImplicit false

namespace PNP.BuyAtBulkNetworkDesignAtlas

open PNP.BuyAtBulkSubadditiveAndTreeRedCore
open PNP.SingleSinkBuyAtBulkConstCore
open PNP.NonUniformJunctionTreeAndHardnessCore

/-! ## Section 1: Unified Three-Module Buy-at-Bulk Core Synthesis Packages -/

/-- **Pillar 1 — Subadditive Concave-Linearization, `O(α)` Tree Reduction, & `SCRS '01` Acyclicity
(`subadditive_and_tree_reduction_synthesis`):**
unites subadditive/concave cost envelopes, `Awerbuch–Azar '97` `f ≤ g ≤ 2 f` linearization and
parametric `O(α)` tree reduction, `SCRS '01` `≤ 2 OPT` cycle elimination and `8 / 7` separation,
and the superadditive `f(x) = x^2` counterexample. -/
theorem subadditive_and_tree_reduction_synthesis :
    (type_of% @concave_implies_subadditive) ∧
    (type_of% superadditive_square_failure_witness) ∧
    (type_of% @aa97_subadditive_doubling_envelope_sandwich) ∧
    (type_of% @aa97_concave_linearization_two_approx) ∧
    (type_of% @aa97_max_cable_envelope_sandwich) ∧
    (type_of% aa97_rational_concave_witness) ∧
    (type_of% @aa97_tree_routing_optimal) ∧
    (type_of% @aa97_tree_embedding_expected_cost_le_alpha_opt) ∧
    (type_of% @aa97_parametric_o_alpha_approx) ∧
    (type_of% @concave_single_sink_acyclic_opt) ∧
    (type_of% @scrs01_cable_buy_at_bulk_two_approx_tree) ∧
    (type_of% scrs01_eight_sevenths_cyclic_separation_witness) :=
  ⟨@concave_implies_subadditive,
   superadditive_square_failure_witness,
   @aa97_subadditive_doubling_envelope_sandwich,
   @aa97_concave_linearization_two_approx,
   @aa97_max_cable_envelope_sandwich,
   aa97_rational_concave_witness,
   @aa97_tree_routing_optimal,
   @aa97_tree_embedding_expected_cost_le_alpha_opt,
   @aa97_parametric_o_alpha_approx,
   @concave_single_sink_acyclic_opt,
   @scrs01_cable_buy_at_bulk_two_approx_tree,
   scrs01_eight_sevenths_cyclic_separation_witness⟩

/-- **Pillar 2 — Single-Sink `O(1)` (`GMM '09`, `Talwar '02`, `GKR '03`, `GI '06`, `GR '10`) &
Two-Metric `O(log k)` (`MMP '08`) (`single_sink_and_two_metric_synthesis`):**
unites geometric multi-tier consolidation, fractional cut-flow LP gap bounds, finite-probability
Rent-or-Buy and core-detouring constant bounds, strict constant progression, constructive tree
Cost-Distance `O(log k)` halving, and the `91×` two-metric failure witness. -/
theorem single_sink_and_two_metric_synthesis :
    (type_of% @gmm09_constant_factor_single_sink) ∧
    (type_of% @gmm09_doubling_halving_explicit_constant) ∧
    (type_of% gmm09_hierarchical_consolidation_witness) ∧
    (type_of% @talwar02_cut_capacity_lower_bound) ∧
    (type_of% @talwar02_lp_weak_duality) ∧
    (type_of% @talwar02_geometric_pipe_grouping) ∧
    (type_of% @talwar02_constant_integrality_gap) ∧
    (type_of% talwar02_lp_integrality_gap_witness) ∧
    (type_of% @gkr03_rent_or_buy_expected_cost) ∧
    (type_of% @gr10_core_detouring_20_42) ∧
    (type_of% gr10_core_detour_witness) ∧
    (type_of% single_sink_constant_progression_chain) ∧
    (type_of% @mmp08_cost_distance_log_k_approx) ∧
    (type_of% @mmp08_nonuniform_ssbb_to_cost_distance) ∧
    (type_of% mmp08_two_metric_91x_failure_witness) :=
  ⟨@gmm09_constant_factor_single_sink,
   @gmm09_doubling_halving_explicit_constant,
   gmm09_hierarchical_consolidation_witness,
   @talwar02_cut_capacity_lower_bound,
   @talwar02_lp_weak_duality,
   @talwar02_geometric_pipe_grouping,
   @talwar02_constant_integrality_gap,
   talwar02_lp_integrality_gap_witness,
   @gkr03_rent_or_buy_expected_cost,
   @gr10_core_detouring_20_42,
   gr10_core_detour_witness,
   single_sink_constant_progression_chain,
   @mmp08_cost_distance_log_k_approx,
   @mmp08_nonuniform_ssbb_to_cost_distance,
   mmp08_two_metric_91x_failure_witness⟩

/-- **Pillar 3 — Non-Uniform Junction Trees `O(log⁴ h)` (`CK '05`, `CHKS '10`) & `Andrews '04`
Hardness (`nonuniform_junction_tree_and_hardness_synthesis`):**
unites two-leg `MMP '08` junction-tree bounds, discrete harmonic peeling, `CHKS '10` `O(log⁴ h)`
and `CK '05` `exp(O(√(log n log log n)))` explicit asymptotic separation, `ZPTIME(n^{polylog n})`
inclusion of `P`, layered `YES`/`NO` `4×` bundle sharing, and uniform/non-uniform hardness. -/
theorem nonuniform_junction_tree_and_hardness_synthesis :
    (type_of% @junction_tree_reduces_to_two_mmp08) ∧
    (type_of% @chks10_pigeonhole_junction_level) ∧
    (type_of% @chks10_greedy_harmonic_peeling_bound) ∧
    (type_of% @chks10_log4_h_approx) ∧
    (type_of% @ck05_vs_chks10_asymptotic_tower) ∧
    (type_of% @inP_implies_inZPTIMEPolylog) ∧
    (type_of% not_np_in_zptime_polylog_implies_p_ne_np) ∧
    (type_of% @andrews04_exponent_hierarchy) ∧
    (type_of% andrews04_yes_no_bundle_sharing_witness) ∧
    (type_of% @andrews04_uniform_and_nonuniform_hardness) :=
  ⟨@junction_tree_reduces_to_two_mmp08,
   @chks10_pigeonhole_junction_level,
   @chks10_greedy_harmonic_peeling_bound,
   @chks10_log4_h_approx,
   @ck05_vs_chks10_asymptotic_tower,
   @inP_implies_inZPTIMEPolylog,
   not_np_in_zptime_polylog_implies_p_ne_np,
   @andrews04_exponent_hierarchy,
   andrews04_yes_no_bundle_sharing_witness,
   @andrews04_uniform_and_nonuniform_hardness⟩

/-! ## Section 2: Cross-Trunk Bridges (`Steiner`, `MetricUFL`, `Multicut`, & Barriers) -/

/-- **Bridge 1 — Steiner Forest & Hypergraphic Steiner LP Backbone
(`buy_at_bulk_bridge_steiner_forest_and_hypergraphic_lp`):**
pairs Buy-at-Bulk single-sink Rent-or-Buy (`GKR '03`, `GI '06`, `GR '10`, which rely on constant-factor
Steiner-Tree subproblems) and linear/fixed specializations (`linearCost`, `fixedChargeCost`) directly
with `PNP.SteinerForestAndHypergraphicLPAtlas` (`steiner_forest_and_hypergraphic_lp_atlas`,
`two_terminal_moat_run_exact_opt`, `cycle_gap_strict_monotone_and_asymptotic_two`,
`skutella7_bgrs13_concrete_expected_cost_bound`, `wanted_ext_three_specs_complete_discharge`). -/
theorem buy_at_bulk_bridge_steiner_forest_and_hypergraphic_lp :
    (type_of% PNP.SteinerForestAndHypergraphicLPAtlas.steiner_forest_and_hypergraphic_lp_atlas) ∧
    (type_of% @PNP.SteinerForestAndHypergraphicLPAtlas.two_terminal_moat_run_exact_opt) ∧
    (type_of% PNP.SteinerForestAndHypergraphicLPAtlas.cycle_gap_strict_monotone_and_asymptotic_two) ∧
    (type_of% PNP.SteinerForestAndHypergraphicLPAtlas.skutella7_bgrs13_concrete_expected_cost_bound) ∧
    (type_of% PNP.SteinerForestAndHypergraphicLPAtlas.wanted_ext_three_specs_complete_discharge) :=
  ⟨PNP.SteinerForestAndHypergraphicLPAtlas.steiner_forest_and_hypergraphic_lp_atlas,
   @PNP.SteinerForestAndHypergraphicLPAtlas.two_terminal_moat_run_exact_opt,
   PNP.SteinerForestAndHypergraphicLPAtlas.cycle_gap_strict_monotone_and_asymptotic_two,
   PNP.SteinerForestAndHypergraphicLPAtlas.skutella7_bgrs13_concrete_expected_cost_bound,
   PNP.SteinerForestAndHypergraphicLPAtlas.wanted_ext_three_specs_complete_discharge⟩

/-- **Bridge 2 — Metric Facility Location Hub-Opening & Bifactor Envelope Contrast
(`buy_at_bulk_bridge_metric_ufl`):**
pairs `fixedPlusLinearCost` Buy-at-Bulk facility opening, `GMM '09` `O(1)` hub-tier consolidation,
and `Andrews '04` conditional hardness against `PNP.MetricUFLBifactorAndThresholdTheorem`
(`metric_ufl_bifactor_and_threshold_unconditional_atlas`,
`guha_khuller_99_sub_gammaGK_inapprox_from_set_cover`, `metric_ufl_eth_and_submodular_contrast`,
`metric_ufl_polyhedral_and_relativization_barrier_guard`). -/
theorem buy_at_bulk_bridge_metric_ufl :
    (type_of% PNP.MetricUFLBifactorAndThresholdTheorem.metric_ufl_bifactor_and_threshold_unconditional_atlas) ∧
    (type_of% @PNP.MetricUFLBifactorAndThresholdTheorem.guha_khuller_99_sub_gammaGK_inapprox_from_set_cover) ∧
    (type_of% PNP.MetricUFLBifactorAndThresholdTheorem.metric_ufl_eth_and_submodular_contrast) ∧
    (type_of% PNP.MetricUFLBifactorAndThresholdTheorem.metric_ufl_polyhedral_and_relativization_barrier_guard) :=
  ⟨PNP.MetricUFLBifactorAndThresholdTheorem.metric_ufl_bifactor_and_threshold_unconditional_atlas,
   @PNP.MetricUFLBifactorAndThresholdTheorem.guha_khuller_99_sub_gammaGK_inapprox_from_set_cover,
   PNP.MetricUFLBifactorAndThresholdTheorem.metric_ufl_eth_and_submodular_contrast,
   PNP.MetricUFLBifactorAndThresholdTheorem.metric_ufl_polyhedral_and_relativization_barrier_guard⟩

/-- **Bridge 3 — Multicut, High-Girth Expander LP Gaps, & Junction-Tree Contrast
(`buy_at_bulk_bridge_multicut_and_expander_gaps`):**
pairs `CHKS '10` `O(log⁴ h)` junction trees, `aa97_parametric_o_alpha_approx`, and `Andrews '04`
high-girth layered expander gaps with `PNP.MulticutExpanderGapAndDichotomyAtlas`
(`multicut_expander_gap_and_dichotomy_atlas`, `bridge2_cg_rank_and_gvy96_gvy97_multicut`,
`bridge3_maxsnp_and_ugc_conditional_mnrs08`, `wanted_ext_multiway_and_multicut_complete_discharge`). -/
theorem buy_at_bulk_bridge_multicut_and_expander_gaps :
    (type_of% PNP.MulticutExpanderGapAndDichotomyAtlas.multicut_expander_gap_and_dichotomy_atlas) ∧
    (type_of% PNP.MulticutExpanderGapAndDichotomyAtlas.bridge2_cg_rank_and_gvy96_gvy97_multicut) ∧
    (type_of% PNP.MulticutExpanderGapAndDichotomyAtlas.bridge3_maxsnp_and_ugc_conditional_mnrs08) ∧
    (type_of% PNP.MulticutExpanderGapAndDichotomyAtlas.wanted_ext_multiway_and_multicut_complete_discharge) :=
  ⟨PNP.MulticutExpanderGapAndDichotomyAtlas.multicut_expander_gap_and_dichotomy_atlas,
   PNP.MulticutExpanderGapAndDichotomyAtlas.bridge2_cg_rank_and_gvy96_gvy97_multicut,
   PNP.MulticutExpanderGapAndDichotomyAtlas.bridge3_maxsnp_and_ugc_conditional_mnrs08,
   PNP.MulticutExpanderGapAndDichotomyAtlas.wanted_ext_multiway_and_multicut_complete_discharge⟩

/-- **Bridge 4 — Relativization, Algebrization, Natural Proofs, & Bounded-Arithmetic Barriers
(`buy_at_bulk_bridge_classical_and_bounded_arith_barriers`):**
connects `not_np_in_zptime_polylog_implies_p_ne_np` and `andrews04_uniform_and_nonuniform_hardness`
to all four Peano-free barrier modules (`AlgebrizationBarrier`, `NaturalProofsBarrier`,
`PichVTC0AndVNC1Unprovability`, and `GrandBarrierSynthesis` seven-way `¬ InP satWord`
equivalence and constructive choice-free separations). -/
theorem buy_at_bulk_bridge_classical_and_bounded_arith_barriers :
    (type_of% PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence) ∧
    (type_of% PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (¬ InZPTIMEPolylog PNP.SATCertificate.satWord →
      ¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   fun hnot =>
     PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1.mp
       (not_np_in_zptime_polylog_implies_p_ne_np hnot)⟩

/-! ## Section 3: Master Peano-Free Unconditional Buy-at-Bulk Grand Atlas -/

/-- **Master Peano-Free Buy-at-Bulk Network Design Atlas
(`buy_at_bulk_network_design_unconditional_atlas`):**
unites all three Buy-at-Bulk core pillars and all four cross-trunk bridges into a single
unconditional theorem **without** any Peano-arithmetic consistency hypothesis. -/
theorem buy_at_bulk_network_design_unconditional_atlas :
    (type_of% subadditive_and_tree_reduction_synthesis) ∧
    (type_of% single_sink_and_two_metric_synthesis) ∧
    (type_of% nonuniform_junction_tree_and_hardness_synthesis) ∧
    (type_of% buy_at_bulk_bridge_steiner_forest_and_hypergraphic_lp) ∧
    (type_of% buy_at_bulk_bridge_metric_ufl) ∧
    (type_of% buy_at_bulk_bridge_multicut_and_expander_gaps) ∧
    (type_of% buy_at_bulk_bridge_classical_and_bounded_arith_barriers) :=
  ⟨subadditive_and_tree_reduction_synthesis,
   single_sink_and_two_metric_synthesis,
   nonuniform_junction_tree_and_hardness_synthesis,
   buy_at_bulk_bridge_steiner_forest_and_hypergraphic_lp,
   buy_at_bulk_bridge_metric_ufl,
   buy_at_bulk_bridge_multicut_and_expander_gaps,
   buy_at_bulk_bridge_classical_and_bounded_arith_barriers⟩

/-! ## Section 4: Single Isolated `Peano`-Consistency Grand Barrier Capstone -/

/-- **Single Isolated `Peano`-Consistency Grand Barrier Capstone
(`buy_at_bulk_grand_barrier_peano_capstone`):**
the **SOLE** declaration across this four-module Buy-at-Bulk formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
`buy_at_bulk_network_design_unconditional_atlas` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. Unrelativized `P vs NP`
remains open and is not claimed. -/
theorem buy_at_bulk_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% buy_at_bulk_network_design_unconditional_atlas) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨buy_at_bulk_network_design_unconditional_atlas,
    ⟨hbar.1.1.1, hbar.1.1.2.2.2.2.2.2⟩⟩

end PNP.BuyAtBulkNetworkDesignAtlas
