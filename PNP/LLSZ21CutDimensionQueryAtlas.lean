/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LLSZ21LaminarUncrossingCutDimCore
import PNP.LLSZ21NearMinCutPhaseTransitionCore
import PNP.LLSZ21TreeFlowAndMergeTightnessCore
import PNP.LLSZ21DirectUnionAndSeparationCore
import PNP.LLSZ21SepMergeAndCounterexampleCore
import PNP.LLSZ21ApproxCutDimLinearQueryTheorem
import PNP.ConicalJuntaAndNonnegRankCore
import PNP.BB19DirectSumQueryAndCommCore
import PNP.AsadpourNazerzadehSubmodularMatroidGapTheorem
import PNP.ClockedAlternationCore
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# LLSZ '21 Synthesis Atlas: Extremal Cut Dimension, Near-Mincut Phase Transition, & Linear-Query Bounds

This zero-Mathlib synthesis atlas completes our zero-black-box formalization of Troy Lee, Tongyang
Li, Miklos Santha, and Shengyu Zhang, *On the Cut Dimension of a Graph*, *36th Computational
Complexity Conference (CCC 2021)*, LIPIcs Vol. 200, Art. 15, pp. 15:1–15:35
(`https://doi.org/10.4230/LIPIcs.CCC.2021.15`; arXiv:2011.05085,
`https://doi.org/10.48550/arXiv.2011.05085`), together with the inlined repaired Rubinstein–Schramm–
Weinberg `ITCS 2018` edge-cover lemma (`https://doi.org/10.4230/LIPIcs.ITCS.2018.39`), uniting all
six core/theorem modules with the live query-complexity, submodular-optimization, conic-duality,
and complexity-barrier corpus:

1. **Comparative Query, Conic-Duality, & Submodular Bridges (`Section 1`):**
   - `llsz21_vs_conical_farkas_duality_bridge`: unites the homogeneous Farkas lower bound
     (`farkas_row_approx_of_trace`, `theorem13_linQuery_ge_approxCutDim`,
     `corollary15_linQuery_ge_cutDim`) with `ConicalJuntaAndNonnegRankCore`'s Fourier–Motzkin
     Farkas cone dichotomy (`farkas_cone_dichotomy`, `farkas_system_dichotomy`), nonnegative rank
     (`matrix_rank_le_nonnegRank`), and approximate conical junta duality.
   - `llsz21_vs_bb19_direct_sum_query_bridge`: contrasts `LLSZ '21`'s linear/cut-query lower bound
     `D_lin(MINCUT_n) ≥ 2n - 2` on `K₄^{⊕k}` (`directUnion` additivity `Claim 7` and `Theorem 3`)
     against `BB '19`'s tight query and communication direct-sum theorems
     (`corollary3_bb19_tight_query_direct_sum`, `corollary4_bb19_comm_direct_sum`).
   - `llsz21_vs_submodular_optimization_bridge`: couples `LLSZ '21`'s symmetric submodular function
     minimization lower bound (`cutWeight_isSymSubmod`, `solvesMinCutValue_of_solvesSymSFM`,
     `theorem3_linear_cut_sfm_query_lower_bound`) with `Asadpour–Nazerzadeh`'s monotone submodular
     matroid adaptivity gap (`an16_submodular_matroid_adaptivity_gap`, `an16_e_div_e_sub_one_tight`,
     `an16_29_24_adaptivity_gap_witness`).
2. **Kernel `decide` Checkpoints & Complete Structural Pillar Audit (`Section 2`):**
   - `llsz21_decide_arithmetic_witnesses`: pure kernel-checked `decide` verification of extremal
     cut-dimension arithmetic (`2n - 3 < 2n - 2`), `K₄^{⊕k}` parameters (`n = 3k + 1`, `6k = 2n - 2`),
     `RSW '18` constants (`65`, `495`), `Section 6.4` counterexample drop (`11 < 7 + 7 - 1 = 13`),
     and `25`-vertex hub-plus-cliques witness (`18 > 7`).
   - `llsz21_all_structural_pillars_audit`: bundles every major theorem, repaired lemma, and
     sharpness/counterexample witness across all six LLSZ '21 modules.
3. **Peano-Free Master Package, Clocked Type-0 Bridge, & Four-Barrier Fence (`Section 3`):**
   - `llsz21_clocked_type0_and_four_barriers_peano_free`, `LLSZ21CutDimensionQueryPackage`, and
     `llsz21_peano_free_master_atlas` over standard Lean foundations with zero Peano assumptions.
4. **Strictly Isolated Peano-Consistent Grand Barrier Capstone (`Section 4`):**
   - `llsz21_peano_consistent_grand_barrier_capstone` is the **sole** declaration across all seven
     LLSZ '21 modules carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## References

- Troy Lee, Tongyang Li, Miklos Santha, and Shengyu Zhang (2021), *On the Cut Dimension of a
  Graph*, *36th CCC*, LIPIcs Vol. 200, Art. 15, pp. 15:1–15:35,
  `https://doi.org/10.4230/LIPIcs.CCC.2021.15`; arXiv:2011.05085,
  `https://doi.org/10.48550/arXiv.2011.05085`.
- Aviad Rubinstein, Tselil Schramm, and S. Matthew Weinberg (2018), *Computing Exact Minimum Cuts
  Without Knowing the Graph*, *9th ITCS*, LIPIcs Vol. 94, Art. 39, pp. 39:1–39:16,
  `https://doi.org/10.4230/LIPIcs.ITCS.2018.39`.
-/

set_option autoImplicit false

namespace PNP.LLSZ21CutDimensionQueryAtlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

open PNP.LLSZ21LaminarUncrossingCutDimCore
open PNP.LLSZ21NearMinCutPhaseTransitionCore
open PNP.LLSZ21TreeFlowAndMergeTightnessCore
open PNP.LLSZ21DirectUnionAndSeparationCore
open PNP.LLSZ21SepMergeAndCounterexampleCore
open PNP.LLSZ21ApproxCutDimLinearQueryTheorem
open PNP.ConicalJuntaAndNonnegRankCore
  (farkas_system_dichotomy farkas_cone_dichotomy dual_witness_blocks_approx_conicalDeg
   matrix_rank_le_nonnegRank conicalJunta_lift_nonnegRank)
open PNP.BB19DirectSumQueryAndCommCore
  (corollary3_bb19_tight_query_direct_sum corollary4_bb19_comm_direct_sum)
open PNP.AsadpourNazerzadehSubmodularMatroidGapTheorem
  (an16_submodular_matroid_adaptivity_gap an16_e_div_e_sub_one_tight
   an16_29_24_adaptivity_gap_witness)

/-! ## Section 1: Comparative Conic-Duality, Direct-Sum Query, & Submodular Bridges -/

section ComparativeBridges

/-- **Homogeneous Farkas & Conic-Duality Query Bridge (`llsz21_vs_conical_farkas_duality_bridge`):**
connects `LLSZ '21`'s one-sided `ℓ₁`-approximate cut dimension lower bound
(`farkas_row_approx_of_trace`, `theorem13_linQuery_ge_approxCutDim`, `lemma14_cutDim_le_approxCutDim`,
`corollary15_linQuery_ge_cutDim`) directly to `ConicalJuntaAndNonnegRankCore`'s finite-dimensional
Farkas cone separation (`farkas_cone_dichotomy`, `farkas_system_dichotomy`), nonnegative rank, and
dual witness lower bounds. -/
theorem llsz21_vs_conical_farkas_duality_bridge :
    (type_of% @farkas_system_dichotomy) ∧
    (type_of% @farkas_cone_dichotomy) ∧
    (type_of% @dual_witness_blocks_approx_conicalDeg) ∧
    (type_of% @matrix_rank_le_nonnegRank) ∧
    (type_of% @conicalJunta_lift_nonnegRank) ∧
    (type_of% @farkas_row_approx_of_trace) ∧
    (type_of% @theorem13_linQuery_ge_approxCutDim) ∧
    (type_of% @lemma14_cutDim_le_approxCutDim) ∧
    (type_of% @corollary15_linQuery_ge_cutDim) :=
  ⟨@farkas_system_dichotomy,
   @farkas_cone_dichotomy,
   @dual_witness_blocks_approx_conicalDeg,
   @matrix_rank_le_nonnegRank,
   @conicalJunta_lift_nonnegRank,
   @farkas_row_approx_of_trace,
   @theorem13_linQuery_ge_approxCutDim,
   @lemma14_cutDim_le_approxCutDim,
   @corollary15_linQuery_ge_cutDim⟩

/-- **Direct-Sum Query & Graph Direct-Union Bridge (`llsz21_vs_bb19_direct_sum_query_bridge`):**
pairs `LLSZ '21`'s vertex-fused direct union additivity (`claim7_directUnion_cutDim`) and `K₄^{⊕k}`
linear/cut-query lower bound (`theorem3_k4DirectUnion_approxCutDim`,
`theorem3_linear_cut_sfm_query_lower_bound`) with `BB '19`'s tight randomized query and
communication direct-sum theorems. -/
theorem llsz21_vs_bb19_direct_sum_query_bridge :
    (type_of% @claim7_directUnion_cutDim) ∧
    (type_of% @claim39_k4_approxCutDim_eq_six) ∧
    (type_of% @theorem3_k4DirectUnion_approxCutDim) ∧
    (type_of% @theorem3_linear_cut_sfm_query_lower_bound) ∧
    (type_of% @solvesMinCutValue_of_solvesArgMinCut) ∧
    (type_of% @corollary3_bb19_tight_query_direct_sum) ∧
    (type_of% @corollary4_bb19_comm_direct_sum) :=
  ⟨@claim7_directUnion_cutDim,
   @claim39_k4_approxCutDim_eq_six,
   @theorem3_k4DirectUnion_approxCutDim,
   @theorem3_linear_cut_sfm_query_lower_bound,
   @solvesMinCutValue_of_solvesArgMinCut,
   @corollary3_bb19_tight_query_direct_sum,
   @corollary4_bb19_comm_direct_sum⟩

/-- **Symmetric Submodular Minimization vs. Submodular Matroid Adaptivity Bridge
(`llsz21_vs_submodular_optimization_bridge`):**
contrasts `LLSZ '21`'s `2n - 2` adaptive evaluation-query lower bound for symmetric submodular
function minimization (`cutWeight_isSymSubmod`, `solvesMinCutValue_of_solvesSymSFM`,
`theorem3_linear_cut_sfm_query_lower_bound`) with `Asadpour–Nazerzadeh`'s `e / (e - 1)` adaptivity
gap for monotone submodular maximization over a matroid. -/
theorem llsz21_vs_submodular_optimization_bridge :
    (type_of% @prop45_dkl_quadrangle_identity) ∧
    (type_of% @cutWeight_isSymSubmod) ∧
    (type_of% @solvesMinCutValue_of_solvesSymSFM) ∧
    (type_of% @theorem3_linear_cut_sfm_query_lower_bound) ∧
    (type_of% @an16_submodular_matroid_adaptivity_gap) ∧
    (type_of% @an16_e_div_e_sub_one_tight) ∧
    (type_of% @an16_29_24_adaptivity_gap_witness) :=
  ⟨@prop45_dkl_quadrangle_identity,
   @cutWeight_isSymSubmod,
   @solvesMinCutValue_of_solvesSymSFM,
   @theorem3_linear_cut_sfm_query_lower_bound,
   @an16_submodular_matroid_adaptivity_gap,
   @an16_e_div_e_sub_one_tight,
   @an16_29_24_adaptivity_gap_witness⟩

end ComparativeBridges

/-! ## Section 2: Kernel `decide` Checkpoints & Complete Structural Pillar Audit -/

section KernelCheckpointsAndAudit

/-- **Kernel `decide` Arithmetic Checkpoints (`llsz21_decide_arithmetic_witnesses`):**
pure kernel-checked arithmetic identities certifying the extremal gap (`2n - 3 < 2n - 2`),
`K₄^{⊕k}` edge/vertex counts (`6k = 2(3k + 1) - 2`), `Section 6.4` connectedness drop
(`11 < 7 + 7 - 1 = 13`), `25`-vertex hub-plus-cliques degree gap (`18 > 7`), and quadratic
weighted near-mincut blowup (`C(6, 2) = 15 > 9 = 2·6 - 3`). -/
theorem llsz21_decide_arithmetic_witnesses :
    (2 * 4 - 3 = 5 ∧ 2 * 4 - 2 = 6 ∧ 5 < 6) ∧
    (6 * 1 = 2 * (3 * 1 + 1) - 2 ∧ 6 * 5 = 2 * (3 * 5 + 1) - 2) ∧
    (11 < 7 + 7 - 1 ∧ 7 + 7 - 1 = 13) ∧
    (18 > 7 ∧ 25 = 1 + 3 * 8) ∧
    (Nat.choose 6 2 = 15 ∧ 2 * 6 - 3 = 9 ∧ 9 < 15) := by
  decide

/-- **Complete Structural Pillar Audit (`llsz21_all_structural_pillars_audit`):**
bundles every canonical theorem, repaired lemma, and sharpness/counterexample witness across all
six LLSZ '21 core and theorem modules. -/
theorem llsz21_all_structural_pillars_audit :
    -- Module 1A: Laminar uncrossing, Jain's spanning lemma, and Theorem 1 (`cdim ≤ 2n - 3`).
    (type_of% @claim4_beach_proper_complementFree_laminar) ∧
    (type_of% @claim5_crossing_mincuts_inter_union) ∧
    (type_of% @prop45_dkl_quadrangle_identity) ∧
    (type_of% @lemma16a_proper_laminar_card_le) ∧
    (type_of% @lemma16b_proper_complementFree_laminar_card_le) ∧
    (type_of% @remark17_saturators_n6) ∧
    (type_of% @corollary18_crossFree_beach_card_le) ∧
    (type_of% @lemma46_jain_overlap_strict_subset) ∧
    (type_of% @lemma19_jain_maximal_crossFree_spans) ∧
    (type_of% @theorem1_cutDim_le) ∧
    -- Module 1B: Repaired RSW '18 Lemma 8, Theorem 41, sharpness at `α = 2`, Lemma 43, Theorem 44.
    (type_of% @lemma42_rsw18_repaired_edge_cover) ∧
    (type_of% @rsw18_hub_degree_counterexample) ∧
    (type_of% @theorem41_simple_nearMinCutDim_linear) ∧
    (type_of% @theorem41_sharpness_complete_alpha2) ∧
    (type_of% @lemma43_cycle_mincuts_span_complete) ∧
    (type_of% @theorem44_weighted_nearMinCutDim_quadratic) ∧
    -- Module 2A: Hasse tree representation, repaired Lemma 26, Lemma 27/29, Theorems 30, 31, 2.
    (type_of% @prop23_hasse_faithful_tree_rep) ∧
    (type_of% @lemma24_maximal_crossFree_tree_structure) ∧
    (type_of% @corollary25_maximal_crossFree_card_eq) ∧
    (type_of% @lemma26_repaired_arborescence_path_sum_zero) ∧
    (type_of% @lemma27_complete_crossFree_linearIndependent) ∧
    (type_of% @lemma29_maximal_crossFree_uniform_weight_is_minCut) ∧
    (type_of% @theorem30_complete_minCuts_crossFree) ∧
    (type_of% @theorem31_tree_flow_realizes_maximal_crossFree) ∧
    (type_of% @theorem2_extremal_cutDim_tight) ∧
    -- Module 2B & 2C: Claims 7–8, Lemmas 33–35, Theorem 36, Section 6.4 counterexample.
    (type_of% @claim7_directUnion_cutDim) ∧
    (type_of% @claim8_sep_mer_inverse) ∧
    (type_of% @lemma33_cycle_cutDim) ∧
    (type_of% @lemma34_sep_half_cutDim) ∧
    (type_of% @lemma35_sep_cutDim_bound_and_connected_eq) ∧
    (type_of% @theorem36_inductive_merge_tightness) ∧
    (type_of% @sec64_nonconnected_cut_counterexample) ∧
    -- Module 3: Homogeneous Farkas Theorem 13, Lemma 14, Cor 15, Fact 38, Lemma 40, Claim 39, Thm 3.
    (type_of% @farkas_row_approx_of_trace) ∧
    (type_of% @theorem13_linQuery_ge_approxCutDim) ∧
    (type_of% @lemma14_cutDim_le_approxCutDim) ∧
    (type_of% @corollary15_linQuery_ge_cutDim) ∧
    (type_of% @fact38_strict_diag_dom_row_lt_max) ∧
    (type_of% @lemma40_perturbed_block_full_col_rank) ∧
    (type_of% @lemma40_partner_property_necessary) ∧
    (type_of% @k4_mincut_block_elimination_identity) ∧
    (type_of% @claim39_k4_approxCutDim_eq_six) ∧
    (type_of% @theorem3_k4DirectUnion_approxCutDim) ∧
    (type_of% @theorem3_linear_cut_sfm_query_lower_bound) :=
  ⟨@claim4_beach_proper_complementFree_laminar,
   @claim5_crossing_mincuts_inter_union,
   @prop45_dkl_quadrangle_identity,
   @lemma16a_proper_laminar_card_le,
   @lemma16b_proper_complementFree_laminar_card_le,
   @remark17_saturators_n6,
   @corollary18_crossFree_beach_card_le,
   @lemma46_jain_overlap_strict_subset,
   @lemma19_jain_maximal_crossFree_spans,
   @theorem1_cutDim_le,
   @lemma42_rsw18_repaired_edge_cover,
   @rsw18_hub_degree_counterexample,
   @theorem41_simple_nearMinCutDim_linear,
   @theorem41_sharpness_complete_alpha2,
   @lemma43_cycle_mincuts_span_complete,
   @theorem44_weighted_nearMinCutDim_quadratic,
   @prop23_hasse_faithful_tree_rep,
   @lemma24_maximal_crossFree_tree_structure,
   @corollary25_maximal_crossFree_card_eq,
   @lemma26_repaired_arborescence_path_sum_zero,
   @lemma27_complete_crossFree_linearIndependent,
   @lemma29_maximal_crossFree_uniform_weight_is_minCut,
   @theorem30_complete_minCuts_crossFree,
   @theorem31_tree_flow_realizes_maximal_crossFree,
   @theorem2_extremal_cutDim_tight,
   @claim7_directUnion_cutDim,
   @claim8_sep_mer_inverse,
   @lemma33_cycle_cutDim,
   @lemma34_sep_half_cutDim,
   @lemma35_sep_cutDim_bound_and_connected_eq,
   @theorem36_inductive_merge_tightness,
   @sec64_nonconnected_cut_counterexample,
   @farkas_row_approx_of_trace,
   @theorem13_linQuery_ge_approxCutDim,
   @lemma14_cutDim_le_approxCutDim,
   @corollary15_linQuery_ge_cutDim,
   @fact38_strict_diag_dom_row_lt_max,
   @lemma40_perturbed_block_full_col_rank,
   @lemma40_partner_property_necessary,
   @k4_mincut_block_elimination_identity,
   @claim39_k4_approxCutDim_eq_six,
   @theorem3_k4DirectUnion_approxCutDim,
   @theorem3_linear_cut_sfm_query_lower_bound⟩

end KernelCheckpointsAndAudit

/-! ## Section 3: Peano-Free Master Package, Clocked Type-0 Bridge, & Four-Barrier Fence -/

section PeanoFreeAtlas

/-- **Peano-Free Clocked Type-0 & Four-Barrier Fence
(`llsz21_clocked_type0_and_four_barriers_peano_free`):**
couples the clocked `BinaryMachine` polynomial-time equivalence (`corePolyTimeFn_iff_bmPolyTimeFn`),
relativization and algebrization barriers, Razborov–Rudich natural proofs barrier, Pich
`VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumptions. -/
theorem llsz21_clocked_type0_and_four_barriers_peano_free :
    (type_of% @PNP.ClockedAlternationCore.bmBoundedRun_eq_boundedRun) ∧
    (type_of% @PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn) ∧
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨@PNP.ClockedAlternationCore.bmBoundedRun_eq_boundedRun,
   @PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- Master **LLSZ '21 Cut Dimension, Near-Mincut Phase Transition, & Linear-Query Complexity**
package uniting all core theorems across the six core/theorem modules, comparative bridges, kernel
`decide` checkpoints, and the Peano-free four-barrier fence. -/
structure LLSZ21CutDimensionQueryPackage : Prop where
  -- Module 1A: Laminar uncrossing, Jain's spanning lemma, and Theorem 1.
  claim4Laminar : type_of% @claim4_beach_proper_complementFree_laminar
  claim5Uncrossing : type_of% @claim5_crossing_mincuts_inter_union
  prop45Quadrangle : type_of% @prop45_dkl_quadrangle_identity
  lemma16aBound : type_of% @lemma16a_proper_laminar_card_le
  lemma16bBound : type_of% @lemma16b_proper_complementFree_laminar_card_le
  remark17Saturators : type_of% @remark17_saturators_n6
  corollary18Bound : type_of% @corollary18_crossFree_beach_card_le
  lemma46JainOverlap : type_of% @lemma46_jain_overlap_strict_subset
  lemma19JainSpan : type_of% @lemma19_jain_maximal_crossFree_spans
  theorem1CutDimLe : type_of% @theorem1_cutDim_le
  -- Module 1B: Simple vs. weighted near-mincut phase transition.
  lemma42RepairedRSW : type_of% @lemma42_rsw18_repaired_edge_cover
  rsw18HubCounterexample : type_of% @rsw18_hub_degree_counterexample
  theorem41SimpleLinear : type_of% @theorem41_simple_nearMinCutDim_linear
  theorem41SharpAlpha2 : type_of% @theorem41_sharpness_complete_alpha2
  lemma43CycleSpan : type_of% @lemma43_cycle_mincuts_span_complete
  theorem44WeightedQuadratic : type_of% @theorem44_weighted_nearMinCutDim_quadratic
  -- Module 2A: Tree flow construction & Theorem 2 tightness.
  prop23HasseTree : type_of% @prop23_hasse_faithful_tree_rep
  lemma24TreeStruct : type_of% @lemma24_maximal_crossFree_tree_structure
  corollary25CardEq : type_of% @corollary25_maximal_crossFree_card_eq
  lemma26RepairedPathZero : type_of% @lemma26_repaired_arborescence_path_sum_zero
  lemma27CompleteLinIndep : type_of% @lemma27_complete_crossFree_linearIndependent
  lemma29UniformMinCut : type_of% @lemma29_maximal_crossFree_uniform_weight_is_minCut
  theorem30CompleteCrossFree : type_of% @theorem30_complete_minCuts_crossFree
  theorem31TreeFlowRealizes : type_of% @theorem31_tree_flow_realizes_maximal_crossFree
  theorem2ExtremalTight : type_of% @theorem2_extremal_cutDim_tight
  -- Module 2B & 2C: Direct union, separation, merge tightness, & Section 6.4 counterexample.
  claim7DirectUnion : type_of% @claim7_directUnion_cutDim
  claim8SepMerInverse : type_of% @claim8_sep_mer_inverse
  lemma33CycleCutDim : type_of% @lemma33_cycle_cutDim
  lemma34SepHalfCutDim : type_of% @lemma34_sep_half_cutDim
  lemma35SepBoundConnectedEq : type_of% @lemma35_sep_cutDim_bound_and_connected_eq
  theorem36InductiveMerge : type_of% @theorem36_inductive_merge_tightness
  sec64NonConnectedCounterex : type_of% @sec64_nonconnected_cut_counterexample
  -- Module 3: Homogeneous Farkas, `ℓ₁`-approx cut dimension, `Lemma 40`, & `Theorem 3`.
  farkasRowApprox : type_of% @farkas_row_approx_of_trace
  theorem13LinQueryLb : type_of% @theorem13_linQuery_ge_approxCutDim
  lemma14CutDimLeApprox : type_of% @lemma14_cutDim_le_approxCutDim
  corollary15LinQueryCutDim : type_of% @corollary15_linQuery_ge_cutDim
  fact38DiagDom : type_of% @fact38_strict_diag_dom_row_lt_max
  lemma40BlockFullRank : type_of% @lemma40_perturbed_block_full_col_rank
  lemma40PartnerNecessary : type_of% @lemma40_partner_property_necessary
  k4BlockElimIdentity : type_of% @k4_mincut_block_elimination_identity
  claim39K4ApproxDim : type_of% @claim39_k4_approxCutDim_eq_six
  theorem3K4DirectUnionApprox : type_of% @theorem3_k4DirectUnion_approxCutDim
  theorem3LinearCutSfmLb : type_of% @theorem3_linear_cut_sfm_query_lower_bound
  -- Module 4: Comparative bridges, kernel checkpoints, pillar audit, Peano-free fence.
  conicalFarkasBridge : type_of% @llsz21_vs_conical_farkas_duality_bridge
  bb19DirectSumBridge : type_of% @llsz21_vs_bb19_direct_sum_query_bridge
  submodularOptBridge : type_of% @llsz21_vs_submodular_optimization_bridge
  decideCheckpoints : type_of% @llsz21_decide_arithmetic_witnesses
  allPillarsAudit : type_of% @llsz21_all_structural_pillars_audit
  clockedFourBarriersPeanoFree : type_of% @llsz21_clocked_type0_and_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`llsz21_peano_free_master_atlas`):**
verified inhabitant of `LLSZ21CutDimensionQueryPackage` over standard Lean foundations with zero
Peano consistency assumptions. -/
theorem llsz21_peano_free_master_atlas : LLSZ21CutDimensionQueryPackage where
  claim4Laminar := @claim4_beach_proper_complementFree_laminar
  claim5Uncrossing := @claim5_crossing_mincuts_inter_union
  prop45Quadrangle := @prop45_dkl_quadrangle_identity
  lemma16aBound := @lemma16a_proper_laminar_card_le
  lemma16bBound := @lemma16b_proper_complementFree_laminar_card_le
  remark17Saturators := remark17_saturators_n6
  corollary18Bound := @corollary18_crossFree_beach_card_le
  lemma46JainOverlap := @lemma46_jain_overlap_strict_subset
  lemma19JainSpan := @lemma19_jain_maximal_crossFree_spans
  theorem1CutDimLe := @theorem1_cutDim_le
  lemma42RepairedRSW := @lemma42_rsw18_repaired_edge_cover
  rsw18HubCounterexample := rsw18_hub_degree_counterexample
  theorem41SimpleLinear := @theorem41_simple_nearMinCutDim_linear
  theorem41SharpAlpha2 := @theorem41_sharpness_complete_alpha2
  lemma43CycleSpan := @lemma43_cycle_mincuts_span_complete
  theorem44WeightedQuadratic := @theorem44_weighted_nearMinCutDim_quadratic
  prop23HasseTree := @prop23_hasse_faithful_tree_rep
  lemma24TreeStruct := @lemma24_maximal_crossFree_tree_structure
  corollary25CardEq := @corollary25_maximal_crossFree_card_eq
  lemma26RepairedPathZero := @lemma26_repaired_arborescence_path_sum_zero
  lemma27CompleteLinIndep := @lemma27_complete_crossFree_linearIndependent
  lemma29UniformMinCut := @lemma29_maximal_crossFree_uniform_weight_is_minCut
  theorem30CompleteCrossFree := @theorem30_complete_minCuts_crossFree
  theorem31TreeFlowRealizes := @theorem31_tree_flow_realizes_maximal_crossFree
  theorem2ExtremalTight := @theorem2_extremal_cutDim_tight
  claim7DirectUnion := @claim7_directUnion_cutDim
  claim8SepMerInverse := @claim8_sep_mer_inverse
  lemma33CycleCutDim := @lemma33_cycle_cutDim
  lemma34SepHalfCutDim := @lemma34_sep_half_cutDim
  lemma35SepBoundConnectedEq := @lemma35_sep_cutDim_bound_and_connected_eq
  theorem36InductiveMerge := @theorem36_inductive_merge_tightness
  sec64NonConnectedCounterex := sec64_nonconnected_cut_counterexample
  farkasRowApprox := @farkas_row_approx_of_trace
  theorem13LinQueryLb := @theorem13_linQuery_ge_approxCutDim
  lemma14CutDimLeApprox := @lemma14_cutDim_le_approxCutDim
  corollary15LinQueryCutDim := @corollary15_linQuery_ge_cutDim
  fact38DiagDom := @fact38_strict_diag_dom_row_lt_max
  lemma40BlockFullRank := @lemma40_perturbed_block_full_col_rank
  lemma40PartnerNecessary := @lemma40_partner_property_necessary
  k4BlockElimIdentity := @k4_mincut_block_elimination_identity
  claim39K4ApproxDim := @claim39_k4_approxCutDim_eq_six
  theorem3K4DirectUnionApprox := @theorem3_k4DirectUnion_approxCutDim
  theorem3LinearCutSfmLb := @theorem3_linear_cut_sfm_query_lower_bound
  conicalFarkasBridge := llsz21_vs_conical_farkas_duality_bridge
  bb19DirectSumBridge := llsz21_vs_bb19_direct_sum_query_bridge
  submodularOptBridge := llsz21_vs_submodular_optimization_bridge
  decideCheckpoints := llsz21_decide_arithmetic_witnesses
  allPillarsAudit := llsz21_all_structural_pillars_audit
  clockedFourBarriersPeanoFree := llsz21_clocked_type0_and_four_barriers_peano_free

end PeanoFreeAtlas

/-! ## Section 4: Strictly Isolated Peano-Consistent Grand Barrier Capstone -/

/-- **Strictly Isolated Peano Capstone (`llsz21_peano_consistent_grand_barrier_capstone`):**
the **sole** declaration across all seven LLSZ '21 modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem llsz21_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    LLSZ21CutDimensionQueryPackage ∧
      (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨llsz21_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.LLSZ21CutDimensionQueryAtlas
