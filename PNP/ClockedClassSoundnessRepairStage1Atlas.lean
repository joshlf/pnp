/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ClockedClassRefutationAndKernelCore
import PNP.ClockedNTimeHierarchyCore
import PNP.ClockedMW18CW19CLW20HierarchyRepair
import PNP.ClockedFortune79RepairCore
import PNP.ClockedPathSumTapeATMCore
import PNP.ClockedFortune79AndPSPACEPolyRepair
import PNP.UniformRefutersUnconditionalIS12Atlas

/-!
# Clocked Complexity-Class Soundness Repair Atlas (Hierarchy, Sparse Hardness, & `PSPACE/poly`)

This zero-Mathlib capstone atlas synthesizes the clean-room clocked soundness repairs across
nondeterministic time-hierarchy lower-bound systems, sparse/co-sparse/tally `NP`/`coNP`-hardness
collapse, and polynomial-space advice de-Merlinization, fenced cleanly against the four classical
`P` vs. `NP` barriers with Peano consistency strictly isolated in one final grand capstone:

1. **Unclocked Collapse Refutations & Anti-Collapse Witnesses
   (`PNP.ClockedClassRefutationAndKernelCore`, `PNP.ClockedNTimeHierarchyCore`):**
   - Formally refutes every vacuous unclocked witness predicate:
     `mw18_unclocked_inNTIME_collapses_all`, `mw18_unclocked_inNP_collapses_all`,
     `mw18_unclocked_inNQP_collapses_all`, `mw18_unclocked_inNEXP_collapses_all`,
     `mw18_nTimeHierarchyGap_isEmpty`, `mw18_algorithmicLBSystem_isEmpty`,
     `cw19_pcppLBSystem_isEmpty`, `cw19_sumApproxLBSystem_isEmpty`,
     `clw20_unclocked_inENP_collapses_all`, `clw20_unclocked_pnpMxWitness_collapses_all`,
     `fortune79_unclocked_polyManyOneRed_collapses`,
     `fortune79_every_nonconstant_lang_is_np_hard_and_conp_hard`,
     `fortune79_every_world_collapses_to_p_eq_np`, `ad_unclocked_inPSPACEPoly_collapses_all`,
     and `gjs76_unclocked_npVerifier_collapses_all`.
   - Proves constructive inhabitedness and anti-collapse witnesses for the clocked replacements:
     `clocked_ntime_hierarchy_gap_inhabited`, `clocked_ntime_hierarchy_gap_exp_inhabited`,
     `clocked_ntime_hierarchy_gap_poly_to_quasipoly`, `clocked_ntime_hierarchy_gap_const_to_quasipoly`,
     `exists_not_inClockedNEXP`, `exists_not_inClockedENP`, `exists_not_inBM_NP_and_P`,
     `exists_not_inBM_P`, `shannon_advice_entropy_pigeonhole`, `exists_not_inClockedPSPACEPoly`,
     `bmClockedFortune79World_non_collapsed`, and `exists_not_clockedPolyManyOneReduces_to_singletonNil`.

2. **Re-Anchored Nondeterministic Hierarchy & Circuit Lower-Bound Theorems
   (`PNP.ClockedMW18CW19CLW20HierarchyRepair`):**
   - **Murray–Williams (*STOC* 2018, `doi:10.1145/3188745.3188910`; *SICOMP* 2020,
     `doi:10.1137/18m1195887`):** `clocked_mw18_easy_witness_lemma_general`,
     `clocked_mw18_easy_witness_lemma_np`, `clocked_mw18_easy_witness_lemma_nqp`,
     `clocked_mw18_nontrivial_capp_plus_ewl_implies_nqp_lb`,
     `clocked_mw18_nqp_not_in_quasipoly_class`, `clocked_mw18_nqp_not_in_acc0_from_poly_method`,
     `clocked_mw18_nqp_not_in_acc0_thr_from_poly_method`, and
     `clocked_strict_quasipoly_hierarchy_chain`.
   - **Chen–Williams (*CCC* 2019, `doi:10.4230/LIPIcs.CCC.2019.19`):**
     `clocked_cw19_two_query_pcpp_to_lower_bound`, `clocked_cw19_ntime_not_in_sum_acc0_thr`, and
     `clocked_cw19_depth2_threshold_relu_inapproximability`.
   - **Chen–Lyu–Williams (*FOCS* 2020, `doi:10.1109/focs46700.2020.00009`):**
     `clocked_clw20_thm1_12_ae_sublinear_ntime_hierarchy`,
     `clocked_clw20_thm1_1_gap_unsat_implies_ae_lb`,
     `clocked_clw20_thm1_2_enp_ae_avg_case_lb`, `clocked_clw20_cor1_3_enp_ae_acc0_thr_inapprox`,
     `clocked_clw20_thm1_5_pnp_ae_rigid_matrices`, `clocked_clw20_thm1_7_enp_ae_prob_deg_lb`,
     `clocked_clw20_thm1_8_f2_deg_correlation_lb`, and `clocked_clw20_thm1_9_enp_ae_prg_acc0`.

3. **Re-Anchored Fortune '79 Sparse-Hardness Collapse & `GJS76` `NP`-Completeness
   (`PNP.ClockedFortune79RepairCore`):**
   - **Fortune (*SICOMP* 1979, `doi:10.1137/0208034`):** non-collapsed `bmClockedFortune79World`
     on `(InBM_P, InBM_NP, InBM_coNP)`, `satWordCNF_clocked_np_complete`,
     `clocked_fortune79_unsat_sparse_implies_cert`,
     `clocked_fortune79_sparse_conp_hard_implies_p_eq_np`,
     `clocked_fortune79_cosparse_np_hard_implies_p_eq_np`,
     `clocked_fortune79_tally_np_or_conp_hard_implies_p_eq_np`, and
     `bm_fortune79_sparse_conp_hard_implies_p_eq_np`.
   - **Garey–Johnson–Stockmeyer (1976):** `clockedGJS76NPVerifier_implies_inBM_NP` and
     `gjs76_clocked_inBM_NP_and_reductions`.

4. **Exact-Integer Path-Sum `TapeATM` & Re-Anchored `InClockedPSPACEPoly` De-Merlinization
   (`PNP.ClockedPathSumTapeATMCore`, `PNP.ClockedFortune79AndPSPACEPolyRepair`):**
   - Uniform deterministic polynomial-space `pathSumTapeATM` (`evalRegJob_inClockedPSPACEPoly`)
     and exact-integer Feynman path-integral compilation without floating-point approximation.
   - **Aaronson (*ToC* 2005, `doi:10.4086/toc.2005.v001a001`; *CCC* 2006,
     `doi:10.1109/ccc.2006.36`) and Aaronson–Drucker (*SICOMP* 2014,
     `doi:10.1137/110856939`):** `clocked_ppPoly_subset_pspacePoly`,
     `clocked_bqpQPoly_subset_pspacePoly`, `clocked_qmaPoly_subset_pspacePoly`,
     `clocked_yqpStarPoly_subset_pspacePoly`, `pspace_subset_inClockedPSPACEPoly`,
     `clocked_aaronson06_qma_qpoly_deMerlinization_theorem`, and
     `clocked_fortune79_gjs76_pspacePoly_repair_summary`.
-/

set_option autoImplicit false

namespace PNP.ClockedClassSoundnessRepairStage1Atlas

/-! ## Section 1: Formal Refutations of Unclocked Definitions & Anti-Collapse Witnesses -/

/-- **Unclocked Collapse & Emptiness Refutation Atlas (`unclocked_collapse_refutations_atlas`):**
Collects every formal proof that the unclocked complexity-class, hierarchy-gap, reduction, and
advice-verifier predicates collapse to all languages or are uninhabited. -/
theorem unclocked_collapse_refutations_atlas :
    (type_of% @PNP.ClockedClassRefutationAndKernelCore.mw18_unclocked_inNTIME_collapses_all) ∧
    (type_of% @PNP.ClockedClassRefutationAndKernelCore.mw18_unclocked_inNP_collapses_all) ∧
    (type_of% @PNP.ClockedClassRefutationAndKernelCore.mw18_unclocked_inNQP_collapses_all) ∧
    (type_of% @PNP.ClockedClassRefutationAndKernelCore.mw18_unclocked_inNEXP_collapses_all) ∧
    (type_of% @PNP.ClockedClassRefutationAndKernelCore.mw18_nTimeHierarchyGap_isEmpty) ∧
    (type_of% @PNP.ClockedClassRefutationAndKernelCore.mw18_algorithmicLBSystem_isEmpty) ∧
    (type_of% @PNP.ClockedClassRefutationAndKernelCore.cw19_pcppLBSystem_isEmpty) ∧
    (type_of% @PNP.ClockedClassRefutationAndKernelCore.cw19_sumApproxLBSystem_isEmpty) ∧
    (type_of% @PNP.ClockedClassRefutationAndKernelCore.clw20_unclocked_inENP_collapses_all) ∧
    (type_of% @PNP.ClockedClassRefutationAndKernelCore.clw20_unclocked_pnpMxWitness_collapses_all) ∧
    (type_of% @PNP.ClockedClassRefutationAndKernelCore.fortune79_unclocked_polyManyOneRed_collapses) ∧
    (type_of% @PNP.ClockedClassRefutationAndKernelCore.fortune79_every_nonconstant_lang_is_np_hard_and_conp_hard) ∧
    (type_of% @PNP.ClockedClassRefutationAndKernelCore.fortune79_every_world_collapses_to_p_eq_np) ∧
    (type_of% @PNP.ClockedClassRefutationAndKernelCore.ad_unclocked_inPSPACEPoly_collapses_all) ∧
    (type_of% @PNP.ClockedFortune79RepairCore.gjs76_unclocked_npVerifier_collapses_all) :=
  ⟨@PNP.ClockedClassRefutationAndKernelCore.mw18_unclocked_inNTIME_collapses_all,
   @PNP.ClockedClassRefutationAndKernelCore.mw18_unclocked_inNP_collapses_all,
   @PNP.ClockedClassRefutationAndKernelCore.mw18_unclocked_inNQP_collapses_all,
   @PNP.ClockedClassRefutationAndKernelCore.mw18_unclocked_inNEXP_collapses_all,
   @PNP.ClockedClassRefutationAndKernelCore.mw18_nTimeHierarchyGap_isEmpty,
   @PNP.ClockedClassRefutationAndKernelCore.mw18_algorithmicLBSystem_isEmpty,
   @PNP.ClockedClassRefutationAndKernelCore.cw19_pcppLBSystem_isEmpty,
   @PNP.ClockedClassRefutationAndKernelCore.cw19_sumApproxLBSystem_isEmpty,
   @PNP.ClockedClassRefutationAndKernelCore.clw20_unclocked_inENP_collapses_all,
   @PNP.ClockedClassRefutationAndKernelCore.clw20_unclocked_pnpMxWitness_collapses_all,
   @PNP.ClockedClassRefutationAndKernelCore.fortune79_unclocked_polyManyOneRed_collapses,
   @PNP.ClockedClassRefutationAndKernelCore.fortune79_every_nonconstant_lang_is_np_hard_and_conp_hard,
   @PNP.ClockedClassRefutationAndKernelCore.fortune79_every_world_collapses_to_p_eq_np,
   @PNP.ClockedClassRefutationAndKernelCore.ad_unclocked_inPSPACEPoly_collapses_all,
   @PNP.ClockedFortune79RepairCore.gjs76_unclocked_npVerifier_collapses_all⟩

/-- **Inhabitedness & Anti-Collapse Witnesses Atlas (`clocked_inhabited_and_anticollapse_atlas`):**
Certifies that every repaired clocked class, nondeterministic time-hierarchy gap, reduction
preorder, and `InClockedPSPACEPoly` class is genuinely inhabited and strictly non-collapsing
(via Cantor diagonalization, Zak/Cook padding, and Shannon advice-entropy pigeonhole). -/
theorem clocked_inhabited_and_anticollapse_atlas :
    (type_of% @PNP.ClockedNTimeHierarchyCore.clocked_ntime_hierarchy_gap_inhabited) ∧
    (type_of% @PNP.ClockedNTimeHierarchyCore.clocked_ntime_hierarchy_gap_exp_inhabited) ∧
    (type_of% @PNP.ClockedNTimeHierarchyCore.clocked_ntime_hierarchy_gap_poly_to_quasipoly) ∧
    (type_of% @PNP.ClockedNTimeHierarchyCore.clocked_ntime_hierarchy_gap_const_to_quasipoly) ∧
    (type_of% @PNP.ClockedClassRefutationAndKernelCore.exists_not_inClockedNEXP) ∧
    (type_of% @PNP.ClockedClassRefutationAndKernelCore.exists_not_inClockedENP) ∧
    (type_of% @PNP.ClockedClassRefutationAndKernelCore.exists_not_inBM_NP_and_P) ∧
    (type_of% @PNP.ClockedClassRefutationAndKernelCore.exists_not_inBM_P) ∧
    (type_of% @PNP.ClockedClassRefutationAndKernelCore.lengthLang_inClockedPSPACEPoly) ∧
    (type_of% @PNP.ClockedClassRefutationAndKernelCore.shannon_advice_entropy_pigeonhole) ∧
    (type_of% @PNP.ClockedClassRefutationAndKernelCore.exists_not_inClockedPSPACEPoly) ∧
    (type_of% @PNP.ClockedFortune79RepairCore.bmClockedFortune79World_non_collapsed) ∧
    (type_of% @PNP.ClockedFortune79RepairCore.exists_not_clockedPolyManyOneReduces_to_singletonNil) :=
  ⟨@PNP.ClockedNTimeHierarchyCore.clocked_ntime_hierarchy_gap_inhabited,
   @PNP.ClockedNTimeHierarchyCore.clocked_ntime_hierarchy_gap_exp_inhabited,
   @PNP.ClockedNTimeHierarchyCore.clocked_ntime_hierarchy_gap_poly_to_quasipoly,
   @PNP.ClockedNTimeHierarchyCore.clocked_ntime_hierarchy_gap_const_to_quasipoly,
   PNP.ClockedClassRefutationAndKernelCore.exists_not_inClockedNEXP,
   PNP.ClockedClassRefutationAndKernelCore.exists_not_inClockedENP,
   PNP.ClockedClassRefutationAndKernelCore.exists_not_inBM_NP_and_P,
   PNP.ClockedClassRefutationAndKernelCore.exists_not_inBM_P,
   @PNP.ClockedClassRefutationAndKernelCore.lengthLang_inClockedPSPACEPoly,
   @PNP.ClockedClassRefutationAndKernelCore.shannon_advice_entropy_pigeonhole,
   PNP.ClockedClassRefutationAndKernelCore.exists_not_inClockedPSPACEPoly,
   PNP.ClockedFortune79RepairCore.bmClockedFortune79World_non_collapsed,
   PNP.ClockedFortune79RepairCore.exists_not_clockedPolyManyOneReduces_to_singletonNil⟩

/-! ## Section 2: Re-Anchored `MW18`, `CW19`, and `CLW20` Hierarchy & Lower-Bound Theorems -/

/-- **Clocked Murray–Williams (*STOC* 2018 / *SICOMP* 2020), Chen–Williams (*CCC* 2019), and
Chen–Lyu–Williams (*FOCS* 2020) Atlas (`clocked_mw18_cw19_clw20_repair_atlas`):**
Exports all re-anchored clocked nondeterministic easy-witness, `NQP ⊄ ACC⁰[m] ∘ THR`,
depth-2 threshold/ReLU inapproximability, almost-everywhere `E^NP` circuit lower bounds,
almost-everywhere `P^NP` matrix rigidity, and `E^NP` probabilistic-degree / PRG theorems
(`doi:10.1145/3188745.3188910`, `doi:10.1137/18m1195887`, `doi:10.4230/LIPIcs.CCC.2019.19`,
`doi:10.1109/focs46700.2020.00009`). -/
theorem clocked_mw18_cw19_clw20_repair_atlas :
    (type_of% @PNP.ClockedMW18CW19CLW20HierarchyRepair.afsLang_poly_inClockedNP) ∧
    (type_of% @PNP.ClockedMW18CW19CLW20HierarchyRepair.afsLang_exp_inClockedNEXP) ∧
    (type_of% @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_clw20_thm1_12_ae_sublinear_ntime_hierarchy) ∧
    (type_of% @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_mw18_easy_witness_lemma_general) ∧
    (type_of% @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_mw18_easy_witness_lemma_np) ∧
    (type_of% @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_mw18_easy_witness_lemma_nqp) ∧
    (type_of% @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_mw18_nontrivial_capp_plus_ewl_implies_nqp_lb) ∧
    (type_of% @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_mw18_nqp_not_in_quasipoly_class) ∧
    (type_of% @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_mw18_nqp_not_in_acc0_from_poly_method) ∧
    (type_of% @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_mw18_nqp_not_in_acc0_thr_from_poly_method) ∧
    (type_of% @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_strict_quasipoly_hierarchy_chain) ∧
    (type_of% @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_cw19_two_query_pcpp_to_lower_bound) ∧
    (type_of% @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_cw19_ntime_not_in_sum_acc0_thr) ∧
    (type_of% @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_cw19_depth2_threshold_relu_inapproximability) ∧
    (type_of% @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_clw20_thm1_1_gap_unsat_implies_ae_lb) ∧
    (type_of% @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_clw20_thm1_2_enp_ae_avg_case_lb) ∧
    (type_of% @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_clw20_cor1_3_enp_ae_acc0_thr_inapprox) ∧
    (type_of% @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_clw20_thm1_5_pnp_ae_rigid_matrices) ∧
    (type_of% @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_clw20_thm1_7_enp_ae_prob_deg_lb) ∧
    (type_of% @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_clw20_thm1_8_f2_deg_correlation_lb) ∧
    (type_of% @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_clw20_thm1_9_enp_ae_prg_acc0) :=
  ⟨@PNP.ClockedMW18CW19CLW20HierarchyRepair.afsLang_poly_inClockedNP,
   @PNP.ClockedMW18CW19CLW20HierarchyRepair.afsLang_exp_inClockedNEXP,
   @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_clw20_thm1_12_ae_sublinear_ntime_hierarchy,
   @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_mw18_easy_witness_lemma_general,
   @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_mw18_easy_witness_lemma_np,
   @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_mw18_easy_witness_lemma_nqp,
   @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_mw18_nontrivial_capp_plus_ewl_implies_nqp_lb,
   @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_mw18_nqp_not_in_quasipoly_class,
   @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_mw18_nqp_not_in_acc0_from_poly_method,
   @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_mw18_nqp_not_in_acc0_thr_from_poly_method,
   @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_strict_quasipoly_hierarchy_chain,
   @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_cw19_two_query_pcpp_to_lower_bound,
   @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_cw19_ntime_not_in_sum_acc0_thr,
   @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_cw19_depth2_threshold_relu_inapproximability,
   @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_clw20_thm1_1_gap_unsat_implies_ae_lb,
   @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_clw20_thm1_2_enp_ae_avg_case_lb,
   @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_clw20_cor1_3_enp_ae_acc0_thr_inapprox,
   @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_clw20_thm1_5_pnp_ae_rigid_matrices,
   @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_clw20_thm1_7_enp_ae_prob_deg_lb,
   @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_clw20_thm1_8_f2_deg_correlation_lb,
   @PNP.ClockedMW18CW19CLW20HierarchyRepair.clocked_clw20_thm1_9_enp_ae_prg_acc0⟩

/-! ## Section 3: Re-Anchored Fortune '79, `GJS76`, & `InClockedPSPACEPoly` De-Merlinization -/

/-- **Clocked Fortune '79, `GJS76`, Path-Sum `TapeATM`, & `InClockedPSPACEPoly` Atlas
(`clocked_fortune79_gjs76_pspacePoly_atlas`):**
Exports the re-anchored Fortune '79 (`doi:10.1137/0208034`) sparse/co-sparse/tally hardness
theorems, `GJS76` clocked `InBM_NP` repair, deterministic `pathSumTapeATM` compiler
(`PNP.ClockedPathSumTapeATMCore`), and exact-integer Feynman `InClockedPSPACEPoly` inclusions
for `PP/poly`, `BQP/qpoly`, `QMA/poly`, `YQP*/poly`, and `PSPACE`
(`doi:10.4086/toc.2005.v001a001`, `doi:10.1109/ccc.2006.36`, `doi:10.1137/110856939`). -/
theorem clocked_fortune79_gjs76_pspacePoly_atlas :
    (type_of% @PNP.ClockedFortune79RepairCore.satWordCNF_clocked_np_complete) ∧
    (type_of% @PNP.ClockedFortune79RepairCore.clocked_fortune79_unsat_sparse_implies_cert) ∧
    (type_of% @PNP.ClockedFortune79RepairCore.clocked_fortune79_sparse_conp_hard_implies_p_eq_np) ∧
    (type_of% @PNP.ClockedFortune79RepairCore.clocked_fortune79_cosparse_np_hard_implies_p_eq_np) ∧
    (type_of% @PNP.ClockedFortune79RepairCore.clocked_fortune79_tally_np_or_conp_hard_implies_p_eq_np) ∧
    (type_of% @PNP.ClockedFortune79RepairCore.bm_fortune79_sparse_conp_hard_implies_p_eq_np) ∧
    (type_of% @PNP.ClockedFortune79RepairCore.clockedGJS76NPVerifier_implies_inBM_NP) ∧
    (type_of% @PNP.ClockedFortune79RepairCore.gjs76_clocked_inBM_NP_and_reductions) ∧
    (type_of% @PNP.ClockedPathSumTapeATMCore.pathSumTapeATM_isDet) ∧
    (type_of% @PNP.ClockedPathSumTapeATMCore.evalRegJob_inClockedPSPACEPoly) ∧
    (type_of% @PNP.ClockedClassRefutationAndKernelCore.pspace_subset_inClockedPSPACEPoly) ∧
    (type_of% @PNP.ClockedFortune79AndPSPACEPolyRepair.clocked_ppPoly_subset_pspacePoly) ∧
    (type_of% @PNP.ClockedFortune79AndPSPACEPolyRepair.clocked_bqpQPoly_subset_pspacePoly) ∧
    (type_of% @PNP.ClockedFortune79AndPSPACEPolyRepair.clocked_qmaPoly_subset_pspacePoly) ∧
    (type_of% @PNP.ClockedFortune79AndPSPACEPolyRepair.clocked_yqpStarPoly_subset_pspacePoly) ∧
    (type_of% @PNP.ClockedFortune79AndPSPACEPolyRepair.clocked_aaronson06_qma_qpoly_deMerlinization_theorem) ∧
    (type_of% @PNP.ClockedFortune79AndPSPACEPolyRepair.clocked_fortune79_gjs76_pspacePoly_repair_summary) :=
  ⟨@PNP.ClockedFortune79RepairCore.satWordCNF_clocked_np_complete,
   @PNP.ClockedFortune79RepairCore.clocked_fortune79_unsat_sparse_implies_cert,
   @PNP.ClockedFortune79RepairCore.clocked_fortune79_sparse_conp_hard_implies_p_eq_np,
   @PNP.ClockedFortune79RepairCore.clocked_fortune79_cosparse_np_hard_implies_p_eq_np,
   @PNP.ClockedFortune79RepairCore.clocked_fortune79_tally_np_or_conp_hard_implies_p_eq_np,
   @PNP.ClockedFortune79RepairCore.bm_fortune79_sparse_conp_hard_implies_p_eq_np,
   @PNP.ClockedFortune79RepairCore.clockedGJS76NPVerifier_implies_inBM_NP,
   PNP.ClockedFortune79RepairCore.gjs76_clocked_inBM_NP_and_reductions,
   PNP.ClockedPathSumTapeATMCore.pathSumTapeATM_isDet,
   @PNP.ClockedPathSumTapeATMCore.evalRegJob_inClockedPSPACEPoly,
   @PNP.ClockedClassRefutationAndKernelCore.pspace_subset_inClockedPSPACEPoly,
   @PNP.ClockedFortune79AndPSPACEPolyRepair.clocked_ppPoly_subset_pspacePoly,
   @PNP.ClockedFortune79AndPSPACEPolyRepair.clocked_bqpQPoly_subset_pspacePoly,
   @PNP.ClockedFortune79AndPSPACEPolyRepair.clocked_qmaPoly_subset_pspacePoly,
   @PNP.ClockedFortune79AndPSPACEPolyRepair.clocked_yqpStarPoly_subset_pspacePoly,
   PNP.ClockedFortune79AndPSPACEPolyRepair.clocked_aaronson06_qma_qpoly_deMerlinization_theorem,
   PNP.ClockedFortune79AndPSPACEPolyRepair.clocked_fortune79_gjs76_pspacePoly_repair_summary⟩

/-! ## Section 4: Master Peano-Free Atlas & Strictly Isolated Peano-Conditional Grand Capstone -/

/-- **Unified Peano-Free Clocked Complexity-Class Soundness Repair Atlas
(`clocked_class_soundness_repair_stage1_peano_free_atlas`):**
Combines all formal unclocked collapse refutations, inhabited/anti-collapse witnesses, re-anchored
`MW18`/`CW19`/`CLW20` hierarchy and circuit lower-bound theorems, re-anchored Fortune '79 and
`GJS76` theorems, exact-integer Feynman `InClockedPSPACEPoly` inclusions, and the Peano-free
classical four-barrier fence (`PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence`)
with zero Peano consistency assumptions. -/
theorem clocked_class_soundness_repair_stage1_peano_free_atlas :
    (type_of% @unclocked_collapse_refutations_atlas) ∧
    (type_of% @clocked_inhabited_and_anticollapse_atlas) ∧
    (type_of% @clocked_mw18_cw19_clw20_repair_atlas) ∧
    (type_of% @clocked_fortune79_gjs76_pspacePoly_atlas) ∧
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence) :=
  ⟨unclocked_collapse_refutations_atlas,
   clocked_inhabited_and_anticollapse_atlas,
   clocked_mw18_cw19_clw20_repair_atlas,
   clocked_fortune79_gjs76_pspacePoly_atlas,
   PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone
(`clocked_class_soundness_repair_stage1_grand_capstone`):**
The **sole** declaration across all seven modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`clocked_class_soundness_repair_stage1_peano_free_atlas`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` while keeping unrelativized
`P` versus `NP` completely neutral. -/
theorem clocked_class_soundness_repair_stage1_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @clocked_class_soundness_repair_stage1_peano_free_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨clocked_class_soundness_repair_stage1_peano_free_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.ClockedClassSoundnessRepairStage1Atlas
