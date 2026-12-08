/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Karger00GMW24TwoRespectingCutCore
import PNP.BCIK23OnakParys06TreeSearchCore
import PNP.TreeContractionTwoRespectingBridgeCore
import PNP.TreeContractionAndRakeCompressCore
import PNP.BussTreeContractionFormulaEval
import PNP.DHMTW14SharpETHSparsificationTutteCore
import PNP.KRV09CutMatchingExpanderDecompCore
import PNP.KKM13XorGraphSketchConnectivityCore
import PNP.DynamicConnectivitySketchCellProbeAtlas
import PNP.SATTimeSpaceTradeoff
import PNP.EasyWitnessWilliamsBridge
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Master Atlas: Tree Packing, `2`-Respecting Cuts, Tree Search & Barrier Synthesis

This zero-direct-Mathlib synthesis module integrates our three new cores:

- `PNP.Karger00GMW24TwoRespectingCutCore` (`CutsRespectingSpanningTreeWanted` discharge with
  `|F| ∈ {1, 2}`-guarded Conjunct 3 and `P_7` falsification at `|F| = 3`, Karger `'00`
  `(1 - 3ε)/(2(1 - ε))` tree packing & MWU convergence, `GMW '24` boughs & SMAWK, `MN '20`,
  `HRW '20`),
- `PNP.BCIK23OnakParys06TreeSearchCore` (`SearchTreesOnTreesWanted` discharge + Catalan `C_n`
  enumeration, `BCIK '23` `O(log log n)` Steiner–Tango on centroid trees, `Onak–Parys '06`
  edge-query/edge-ranking equivalence, `Schäffer '89` `2 < d` separation), and
- `PNP.TreeContractionTwoRespectingBridgeCore` (cross-domain bridges to `3/4`-`RAKE`/`COMPRESS`,
  Tutte `2`-thickening `thickenGraph G 2`, `KRV '09` submodularity/expanders, and dynamic
  connectivity `𝔽₂` sketching, plus formal deductions/extensions of all 7 prior-art codebases),

with live `pnp` modules and all four Peano-free classical complexity barriers, culminating in a
single strictly isolated `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` capstone
while leaving unrelativized `P` versus `NP` completely neutral and open.
-/

set_option autoImplicit false

namespace PNP.TreePackingTwoRespectingAndTreeSearchAtlas

open PNP.Karger00GMW24TwoRespectingCutCore
open PNP.BCIK23OnakParys06TreeSearchCore
open PNP.TreeContractionTwoRespectingBridgeCore

/-! ## Section 1: Discharged Specifications, Near-Linear Min-Cut & Tree Search (Peano-Free) -/

/-- **Unified Open-Specification Discharge Atlas (Peano-Free):**
packages both directly discharged `WantedExt` specifications together with their exact structural
guards and sharpness witnesses:
1. `CutsRespectingSpanningTreeWanted` (`L43-L79`): `treeCut_characterization` (`|F| ∈ {1, 2}`),
   `exists_minimumTwoRespectingCutWeight`, `minimumTwoRespectingCutWeight_eq_globalMin_of_twoRespects`,
   `p7_all_three_edge_subsets_falsify_conjunct3`, and `k13_three_edge_conjunct3_holds`.
2. `SearchTreesOnTreesWanted` (`L158`): `SearchTreesOnTrees.searchTreesOnTrees`,
   `SearchTreesOnTrees.path_tree_card_eq_catalan`, `static_search_proof`, `rotation_exists_proof`,
   `path_equiv_proof`, `path_root_proof`, `path_child_proof`, and `path_serves_proof`. -/
theorem wanted_discharges_and_sharpness_atlas :
    (type_of% @treeCut_characterization) ∧
    (type_of% @exists_minimumTwoRespectingCutWeight) ∧
    (type_of% @minimumTwoRespectingCutWeight_eq_globalMin_of_twoRespects) ∧
    (type_of% @p7_all_three_edge_subsets_falsify_conjunct3) ∧
    (type_of% @k13_three_edge_conjunct3_holds) ∧
    Nonempty SearchTreesOnTrees.Specification ∧
    (type_of% @SearchTreesOnTrees.path_tree_card_eq_catalan) ∧
    (type_of% @SearchTreesOnTrees.static_search_proof) ∧
    (type_of% @SearchTreesOnTrees.rotation_exists_proof) ∧
    Nonempty (type_of% @SearchTreesOnTrees.path_equiv_proof) ∧
    (type_of% @SearchTreesOnTrees.path_root_proof) ∧
    (type_of% @SearchTreesOnTrees.path_child_proof) ∧
    (type_of% @SearchTreesOnTrees.path_serves_proof) :=
  ⟨@treeCut_characterization,
   @exists_minimumTwoRespectingCutWeight,
   @minimumTwoRespectingCutWeight_eq_globalMin_of_twoRespects,
   @p7_all_three_edge_subsets_falsify_conjunct3,
   k13_three_edge_conjunct3_holds,
   ⟨SearchTreesOnTrees.searchTreesOnTrees⟩,
   @SearchTreesOnTrees.path_tree_card_eq_catalan,
   @SearchTreesOnTrees.static_search_proof,
   @SearchTreesOnTrees.rotation_exists_proof,
   ⟨@SearchTreesOnTrees.path_equiv_proof⟩,
   @SearchTreesOnTrees.path_root_proof,
   @SearchTreesOnTrees.path_child_proof,
   @SearchTreesOnTrees.path_serves_proof⟩

/-- **Karger `'00`, `GMW '24`, `MN '20`, and `HRW '20` Min-Cut Engine (Peano-Free):**
unifies tree-packing cut sums, the `(1 - 3ε)/(2(1 - ε))` `2`-respecting threshold (`ε < 1/3`),
`(1 + δ)`-near-min-cut extensions, `ε = 1/3` triangular-prism sharpness, MWU convergence,
Monge cut submodularity, bough Monge identities, `O(r + c)` SMAWK, bough halving,
orthogonal cut-query matrix entry recovery, and local flow-vs-sparse-cut duality. -/
theorem karger00_gmw24_mn20_hrw20_atlas :
    (type_of% @karger00_fractional_packing_cut_sum) ∧
    (type_of% @karger00_two_respecting_fraction_bound) ∧
    (type_of% @karger00_approx_mincut_two_respecting) ∧
    (type_of% @karger00_eps_one_third_sharpness) ∧
    (type_of% @karger00_mwu_packing_step) ∧
    (type_of% @karger00_mwu_packing_iter) ∧
    (type_of% @karger00_mwu_packing_convergence) ∧
    (type_of% @cut_submodular_identity) ∧
    (type_of% @gmw24_unrelated_bough_monge_identity) ∧
    (type_of% @gmw24_ancestor_bough_monge_identity) ∧
    (type_of% @smawkSolve_spec) ∧
    (type_of% @gmw24_bough_compression_halving) ∧
    (type_of% @gmw24_bough_levels_le_log2) ∧
    (type_of% @mn20_cut_query_identity) ∧
    (type_of% @mn20_submatrix_entry_from_cut_queries) ∧
    (type_of% @hrw20_local_flow_sparse_cut_duality) :=
  ⟨@karger00_fractional_packing_cut_sum,
   @karger00_two_respecting_fraction_bound,
   @karger00_approx_mincut_two_respecting,
   karger00_eps_one_third_sharpness,
   @karger00_mwu_packing_step,
   @karger00_mwu_packing_iter,
   @karger00_mwu_packing_convergence,
   @cut_submodular_identity,
   @gmw24_unrelated_bough_monge_identity,
   @gmw24_ancestor_bough_monge_identity,
   @smawkSolve_spec,
   @gmw24_bough_compression_halving,
   @gmw24_bough_levels_le_log2,
   @mn20_cut_query_identity,
   @mn20_submatrix_entry_from_cut_queries,
   @hrw20_local_flow_sparse_cut_duality⟩

/-- **`BCIK '23`, `Onak–Parys '06`, and `Schäffer '89` Tree-Search Atlas (Peano-Free):**
unifies tree centroids, `⌊log₂ n⌋ + 1`-depth balanced search trees, static request cost bounds,
`O(log log n)` Steiner–Tango preferred-path switch bounds, edge-query/edge-ranking equivalence,
greedy visible-rank optimality, and the `2 < d` vertex-rank vs. edge-rank star separation. -/
theorem bcik23_op06_schaffer89_atlas :
    (type_of% @exists_tree_centroid) ∧
    (type_of% @exists_centroid_searchTree_depth) ∧
    (type_of% @static_centroid_cost_le) ∧
    (type_of% @bcik23_steiner_tango_competitive) ∧
    (type_of% @onakParys06_edgeQuery_iff_edgeRanking) ∧
    (type_of% @onakParys06_greedy_visible_rank_optimal) ∧
    (type_of% @schaffer89_star_vertex_rank_le_two) ∧
    (type_of% @schaffer89_star_edge_rank_ge_d) ∧
    (type_of% @schaffer89_bcik23_op06_separation) :=
  ⟨@exists_tree_centroid,
   @exists_centroid_searchTree_depth,
   @static_centroid_cost_le,
   @bcik23_steiner_tango_competitive,
   @onakParys06_edgeQuery_iff_edgeRanking,
   @onakParys06_greedy_visible_rank_optimal,
   @schaffer89_star_vertex_rank_le_two,
   @schaffer89_star_edge_rank_ge_d,
   @schaffer89_bcik23_op06_separation⟩

/-! ## Section 2: Live `pnp` Infrastructure & 7-Repo Deductions (Peano-Free) -/

/-- **Live `pnp` Contraction, Tutte, Expander, and Sketching Bridge (Peano-Free):**
directly imports and packages live theorems across `TreeContractionAndRakeCompressCore`,
`BussTreeContractionFormulaEval`, `DHMTW14SharpETHSparsificationTutteCore`,
`KRV09CutMatchingExpanderDecompCore`, `KKM13XorGraphSketchConnectivityCore`, and
`DynamicConnectivitySketchCellProbeAtlas`. -/
theorem live_pnp_contraction_tutte_krv_sketch_atlas :
    (type_of% @PNP.TreeContraction.rakeCompress_size_shrink) ∧
    (type_of% @PNP.TreeContraction.rakeCompress_terminates_log) ∧
    (type_of% @PNP.TreeContraction.rakeCompressTotalWork_le) ∧
    (type_of% @PNP.BussTreeContractionEval.evalByTreeContraction_rounds_le_log) ∧
    (type_of% @PNP.BussTreeContractionEval.evalByTreeContraction_work_le_linear) ∧
    (type_of% @PNP.BussTreeContractionEval.caterpillar_eval_log_rounds) ∧
    (type_of% @PNP.BussTreeContractionEval.bfvp_in_nc1_via_tree_contraction) ∧
    (type_of% @PNP.BussTreeContractionEval.treeContraction_agrees_with_buss87_and_spira) ∧
    (type_of% @PNP.DHMTW14SharpETHSparsificationTutteCore.tutte_kThicken) ∧
    (type_of% @PNP.DHMTW14SharpETHSparsificationTutteCore.not_countSubExpDivLog_perm01_of_sharpETH) ∧
    (type_of% @PNP.KRV09CutMatchingExpanderDecompCore.FlowGraph.boundary_submodular) ∧
    (type_of% @PNP.KRV09CutMatchingExpanderDecompCore.krv_cut_or_expander_dichotomy) ∧
    (type_of% @PNP.KRV09CutMatchingExpanderDecompCore.exists_expander_decomposition) ∧
    (type_of% @PNP.KKM13XorGraphSketchConnectivityCore.sum_incVec_eq_boundary) ∧
    (type_of% @PNP.KKM13XorGraphSketchConnectivityCore.xor_incVec_zero_iff_component_union) ∧
    (type_of% @PNP.KKM13XorGraphSketchConnectivityCore.boruvka_halving) ∧
    (type_of% @PNP.DynamicConnectivitySketchCellProbeAtlas.bridge_forest_certifies_xor_test) ∧
    (type_of% @PNP.DynamicConnectivitySketchCellProbeAtlas.bridge_turnstile_linear_sketching) ∧
    (type_of% @PNP.DynamicConnectivitySketchCellProbeAtlas.bridge_gf2_linearity_fence) ∧
    (type_of% @PNP.DynamicConnectivitySketchCellProbeAtlas.dynamic_connectivity_sketch_cell_probe_atlas) :=
  ⟨@PNP.TreeContraction.rakeCompress_size_shrink,
   @PNP.TreeContraction.rakeCompress_terminates_log,
   @PNP.TreeContraction.rakeCompressTotalWork_le,
   @PNP.BussTreeContractionEval.evalByTreeContraction_rounds_le_log,
   @PNP.BussTreeContractionEval.evalByTreeContraction_work_le_linear,
   @PNP.BussTreeContractionEval.caterpillar_eval_log_rounds,
   @PNP.BussTreeContractionEval.bfvp_in_nc1_via_tree_contraction,
   @PNP.BussTreeContractionEval.treeContraction_agrees_with_buss87_and_spira,
   @PNP.DHMTW14SharpETHSparsificationTutteCore.tutte_kThicken,
   @PNP.DHMTW14SharpETHSparsificationTutteCore.not_countSubExpDivLog_perm01_of_sharpETH,
   @PNP.KRV09CutMatchingExpanderDecompCore.FlowGraph.boundary_submodular,
   @PNP.KRV09CutMatchingExpanderDecompCore.krv_cut_or_expander_dichotomy,
   @PNP.KRV09CutMatchingExpanderDecompCore.exists_expander_decomposition,
   @PNP.KKM13XorGraphSketchConnectivityCore.sum_incVec_eq_boundary,
   @PNP.KKM13XorGraphSketchConnectivityCore.xor_incVec_zero_iff_component_union,
   @PNP.KKM13XorGraphSketchConnectivityCore.boruvka_halving,
   @PNP.DynamicConnectivitySketchCellProbeAtlas.bridge_forest_certifies_xor_test,
   @PNP.DynamicConnectivitySketchCellProbeAtlas.bridge_turnstile_linear_sketching,
   @PNP.DynamicConnectivitySketchCellProbeAtlas.bridge_gf2_linearity_fence,
   PNP.DynamicConnectivitySketchCellProbeAtlas.dynamic_connectivity_sketch_cell_probe_atlas⟩

/-- **Cross-Domain Bridge & 7-Repo Prior-Art Deduction Atlas (Peano-Free):**
aggregates the four cross-domain unifications and all seven formal deduction-and-extension
theorems from `PNP.TreeContractionTwoRespectingBridgeCore`. -/
theorem cross_domain_and_seven_repo_deduction_atlas :
    (type_of% @contraction_halving_implies_three_quarters) ∧
    (type_of% @contraction_rounds_le_three_centroid_depths) ∧
    (type_of% @tree_contraction_gmw24_bcik23_unification) ∧
    (type_of% @tutte_doubleEdges_thickening) ∧
    (type_of% @tutte_doubleEdges_karger_invariance) ∧
    (type_of% @weightedToFlowGraph_cut_eq_betweenWeight) ∧
    (type_of% @weightedToFlowGraph_boundary_eq_cutSetVal) ∧
    (type_of% @monge_submodular_iff_krv_boundary_submodular) ∧
    (type_of% @gmw24_hrw20_krv09_cut_expander_bridge) ∧
    (type_of% @cut_query_vs_xor_sketch_bridge) ∧
    (type_of% @sketch_boruvka_edge_query_bridge) ∧
    (type_of% @deduct_formal_papers_tree_packing_and_extension) ∧
    (type_of% @deduct_cslib_frontier_karger_fastcut_and_packing) ∧
    (type_of% @deduct_atlas_lean_karger_and_wanted_discharge) ∧
    (type_of% @deduct_tcslib_karger_mincut_and_extension) ∧
    (type_of% @deduct_jtraverso_nash_williams_and_extension) ∧
    (type_of% @deduct_metric_tsp_near_min_cuts_and_extension) ∧
    (type_of% @deduct_min_cost_flow_link_cut_and_extension) :=
  ⟨@contraction_halving_implies_three_quarters,
   @contraction_rounds_le_three_centroid_depths,
   tree_contraction_gmw24_bcik23_unification,
   @tutte_doubleEdges_thickening,
   @tutte_doubleEdges_karger_invariance,
   @weightedToFlowGraph_cut_eq_betweenWeight,
   @weightedToFlowGraph_boundary_eq_cutSetVal,
   @monge_submodular_iff_krv_boundary_submodular,
   gmw24_hrw20_krv09_cut_expander_bridge,
   @cut_query_vs_xor_sketch_bridge,
   sketch_boruvka_edge_query_bridge,
   deduct_formal_papers_tree_packing_and_extension,
   deduct_cslib_frontier_karger_fastcut_and_packing,
   deduct_atlas_lean_karger_and_wanted_discharge,
   deduct_tcslib_karger_mincut_and_extension,
   @deduct_jtraverso_nash_williams_and_extension,
   @deduct_metric_tsp_near_min_cuts_and_extension,
   deduct_min_cost_flow_link_cut_and_extension⟩

/-! ## Section 3: All Four Complexity Barriers (Peano-Free) -/

/-- **Complete Peano-Free Four-Barrier Fence & Constructive Separation Synthesis:**
fences all combinatorial, algorithmic, sketching, and tree-search results of this suite against
every classical `P` vs `NP` barrier **without** assuming `[FFL.Entailment.Consistent Peano]`:
1. **Relativization & Algebrization:** `algebrization_prevents_p_eq_np_and_p_neq_np`,
   `three_barriers_p_vs_np_synthesis`.
2. **Natural Proofs:** `razborov_rudich_natural_proofs_barrier`,
   `firstHardTable_useful_yet_anti_large`, `compileTableauWord_non_extensional`.
3. **Bounded Arithmetic Unprovability:** `v0_cannot_prove_witnessed_lb_unconditional`,
   `vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf`,
   `vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf`, `v0_vtc0_vnc1_unconditional_witnessing_contrast`.
4. **SAT Time-Space & Williams Indirect Diagonalization:** `compileTableauWord_quartic_lower_bound`,
   `indirect_diag_ceiling_barrier`, `indirect_diag_barrier_model`,
   `williams_faster_sat_implies_circuit_lower_bound`, `active_var_vs_input_arity_frontier`,
   together with `DynamicConnectivitySketchCellProbeAtlas.bridge_classical_barriers` and
   `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`. -/
theorem four_classical_barriers_peano_free_fence :
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large) ∧
    (type_of% @PNP.NaturalProofsBarrier.compileTableauWord_non_extensional) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_cannot_prove_witnessed_lb_unconditional) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound) ∧
    (type_of% @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier) ∧
    (type_of% @PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model) ∧
    (type_of% @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound) ∧
    (type_of% @PNP.EasyWitnessWilliamsBridge.active_var_vs_input_arity_frontier) ∧
    (type_of% @PNP.DynamicConnectivitySketchCellProbeAtlas.bridge_classical_barriers) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   PNP.NaturalProofsBarrier.compileTableauWord_non_extensional,
   @PNP.PichVTC0AndVNC1Unprovability.v0_cannot_prove_witnessed_lb_unconditional,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound,
   @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model,
   @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound,
   @PNP.EasyWitnessWilliamsBridge.active_var_vs_input_arity_frontier,
   PNP.DynamicConnectivitySketchCellProbeAtlas.bridge_classical_barriers,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 4: Master Peano-Free Atlas & Isolated Peano-Conditional Capstone -/

/-- **Unified Peano-Free Master Atlas (`treePacking_twoRespecting_treeSearch_peano_free_atlas`):**
combines the open `WantedExt` discharges (`CutsRespectingSpanningTreeWanted`,
`SearchTreesOnTreesWanted`), Karger `'00` / `GMW '24` / `MN '20` / `HRW '20` min-cut machinery,
`BCIK '23` / `Onak–Parys '06` / `Schäffer '89` tree search, all live `pnp` tree-contraction /
Tutte-thickening / `KRV '09` / dynamic-sketch modules, all 7 prior-art codebase deductions, and
all 4 Peano-free classical barriers. -/
theorem treePacking_twoRespecting_treeSearch_peano_free_atlas :
    (type_of% @wanted_discharges_and_sharpness_atlas) ∧
    (type_of% @karger00_gmw24_mn20_hrw20_atlas) ∧
    (type_of% @bcik23_op06_schaffer89_atlas) ∧
    (type_of% @live_pnp_contraction_tutte_krv_sketch_atlas) ∧
    (type_of% @cross_domain_and_seven_repo_deduction_atlas) ∧
    (type_of% @four_classical_barriers_peano_free_fence) :=
  ⟨wanted_discharges_and_sharpness_atlas,
   karger00_gmw24_mn20_hrw20_atlas,
   bcik23_op06_schaffer89_atlas,
   live_pnp_contraction_tutte_krv_sketch_atlas,
   cross_domain_and_seven_repo_deduction_atlas,
   four_classical_barriers_peano_free_fence⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone:**
the **sole** declaration across all four modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`treePacking_twoRespecting_treeSearch_peano_free_atlas`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` while keeping
unrelativized `P` versus `NP` completely neutral and open. -/
theorem treePacking_twoRespecting_and_treeSearch_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @treePacking_twoRespecting_treeSearch_peano_free_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨treePacking_twoRespecting_treeSearch_peano_free_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.TreePackingTwoRespectingAndTreeSearchAtlas
