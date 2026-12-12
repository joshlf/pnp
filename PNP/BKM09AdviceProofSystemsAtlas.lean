/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BKM09AdviceAndSparseOracleProofCore
import PNP.BKM09OptimalAdviceAndNICCharTheorem
import PNP.BKM09TautAdviceCollapseAndConjTheorem
import PNP.OptimalProofSystems
import PNP.ProofSystemsWithAdviceCore
import PNP.CookKrajicekKPTAdviceCollapse
import PNP.BooleanHierarchyPHChangKadin96Atlas
import PNP.TFNPProofComplexityGrandAtlas
import PNP.Book74TallyNPvsEAndSharpnessTheorem
import PNP.Cai01S2PInZPPNPAndKarpLiptonTheorem
import PNP.FK96InstanceAndKolmogorovModelCore
import PNP.HeytingFPBinaryBridge
import PNP.HL25DecisionTreeAndSmallBiasBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
/-!
# Atlas: Proof Systems that Take Advice (`BKM09`)

Unified pure-`PNP.*` (`0` `import Mathlib.*`) capstone for Olaf Beyersdorff, Johannes Köbler, and
Sebastian Müller, *"Proof Systems that Take Advice"*, *Inf. Comput.* **209**(3):320–336, 2011
(`doi:10.1016/j.ic.2010.11.006`; *TAMC/LATA '09* `doi:10.1007/978-3-642-00982-2_14`; *CSR/SAT '09*
`doi:10.1007/978-3-642-02777-2_8`; *ECCC* `TR09-092`):
1. `BKM09AdviceProofSystemsPackage` & `bkm09_advice_proof_systems_atlas` covering `Defs 1–2`, `Prop 3`,
   `Thm 4`, `Prop 5`, `Cors 6–7`, `Thms 8–10`, `Thms 15–20`, `Cors 16, 21, 23`, `Thm 22`, `BH`/`CK96`
   `(2^(k+1)-1)` chains, `Prop 25`, `DisjNP`/`DisjCoNP`/`TFNP`, `Real.log`-free `Thm 26`, unconditional
   `PS/log` `∧`-non-closure, and `[BKM09-E1..E5b]` repairs/refutations.
2. Live literature bridges (`OptimalProofSystems`, `ProofSystemsWithAdviceCore`, `CookKrajicekKPTAdvice`,
   `CK96.Atlas`, `TFNPGrandAtlas`, `Book74`, `Cai01`, `FK96`).
3. Constructive `Type 0` clocked `BinaryMachine` witnesses (`HeytingFPBinaryBridge`), kernel-checked
   `decide` witnesses (`[BKM09-E1, E2, E4b, E5, E5b]` + `k = 1, 2` `BH` chains), Peano-free 4-barriers,
   and isolated Peano-consistent capstone.
-/
set_option autoImplicit false
namespace PNP.BKM09AdviceProofSystemsAtlas
open PNP.BKM09AdviceAndSparseOracleProofCore hiding Word
open PNP.BKM09OptimalAdviceAndNICCharTheorem hiding Word
open PNP.BKM09TautAdviceCollapseAndConjTheorem
/-! ## Section 1: Unified `BKM09` Package & Atlas Capstone -/
/-- Complete zero-black-box formalized package of Beyersdorff–Köbler–Müller (`Inf. Comput. 2011` /
`ECCC TR09-092`), uniting proof-length advice (`pps/k`, `p-pps/k`), `PromiseP/k` & `PromiseNP/k`,
repaired `Prop 3` & `Thm 4` (`PS/log ↔ PS^A` for `A ∈ SPARSE ∩ NP`), `Prop 5` & `Cors 6–7`, optimal
`PS/1` (`Thm 8`) & `p`-optimal `p-PS/poly` (`Thm 9`), repaired `Thm 10` & `NE = coNE` (`[BKM09-E3]`),
`NIC[log, poly]` characterizations & strict hierarchies (`Thms 15–19`, `Prop 13`, `Cors 16, 21`),
`TAUT` advice collapses (`Thm 20`, `Thm 22`, `Cor 23`, `BH`/`CK96`, `Prop 25`), `DisjNP`/`DisjCoNP`/
`TFNP`, `Real.log`-free `Thm 26`, and unconditional + `Book74` `PS/log` `∧`-non-closure. -/
structure BKM09AdviceProofSystemsPackage : Prop where
  canonical_promiseP_and_promiseNP_char :
    type_of% @bkm09_canonical_promiseP_and_promiseNP_characterization
  e1_prop3_monotonicity_and_empty_refutation :
    type_of% @bkm09_e1_prop3_monotonicity_and_empty_lang_refutation
  prop3_selector_to_input_pequiv : type_of% @bkm09_prop3_selector_to_input_advice_pequiv
  e2_thm4_unguarded_length_unsound : type_of% @bkm09_e2_thm4_unguarded_length_unsound
  guarded_census_set_eq_field : type_of% @bkm09_guarded_census_set_eq
  thm4_1_ps_log_by_sparse_np_oracle : type_of% @bkm09_thm4_1_ps_log_simulated_by_sparse_np_oracle
  thm4_2_sparse_np_oracle_by_ps_log : type_of% @bkm09_thm4_2_sparse_np_oracle_simulated_by_ps_log
  thm4_ps_log_iff_sparse_np_oracle : type_of% @bkm09_thm4_ps_log_iff_sparse_np_oracle
  cor5_simple_census_advice : type_of% @bkm09_cor5_simple_census_advice
  prop5_and_cors6_7_conp : type_of% @bkm09_prop5_and_cors6_7_conp_ps1_and_pslog
  thm17_output_advice_iff_np : type_of% @bkm09_thm17_output_advice_iff_inNPWithAdvice
  thm8_optimal_ps1 : type_of% @bkm09_thm8_optimal_ps1
  cor9_optimal_sparse_np_oracle_ps : type_of% @bkm09_cor9_optimal_sparse_np_oracle_ps
  thm9_p_optimal_in_ps_poly : type_of% @bkm09_thm9_p_optimal_in_ps_poly
  e3_NE_eq_coNE_iff_tally : type_of% @bkm09_e3_NE_eq_coNE_iff_tally_coNP_subset_NP
  kp89_tally_coNP_implies_optimal_ps0 : type_of% @bkm09_kp89_tally_coNP_in_NP_implies_optimal_ps0
  thm10_repaired_advice_elim : type_of% @bkm09_thm10_repaired_advice_elim_implies_optimal_ps0
  e4b_cubic_dominance_witness : type_of% @bkm09_e4b_cubic_dominance_witness
  e4b_exists_pow_le_two_pow : type_of% @bkm09_e4b_exists_pow_le_two_pow
  thm15_1_not_nic_log_subset_np_poly_fixed : type_of% @bkm09_thm15_1_not_nic_log_subset_np_poly_fixed
  thm15_2_not_p_lin_subset_nic_log : type_of% @bkm09_thm15_2_not_p_lin_subset_nic_log
  thm18_ps_poly_input_iff_output : type_of% @bkm09_thm18_ps_poly_input_iff_output
  thm19_ps1_iff_pslog_iff_nic_log_poly : type_of% @bkm09_thm19_ps1_iff_pslog_iff_nic_log_poly
  prop13_np_log_nic_np_poly : type_of% @bkm09_prop13_np_log_subset_nic_subset_np_poly
  cor16_and_cor21_strict_hierarchy : type_of% @bkm09_cor16_and_cor21_strict_hierarchy
  yap_quantifier_swap : type_of% @bkm09_yap_quantifier_swap
  thm20_taut_ps_poly_collapse : type_of% @bkm09_thm20_taut_ps_poly_collapse_sigma3_and_s2p
  thm22_conp_nic_log_iff_np_log : type_of% @bkm09_thm22_conp_nic_log_iff_np_log
  cor23_taut_ps_log_input_iff_output : type_of% @bkm09_cor23_taut_ps_log_input_iff_output
  e4_const_advice_conp_in_bh_chain : type_of% @bkm09_e4_const_advice_conp_in_bh_chain
  e4_ck96_bh_and_ph_log_query_bridge : type_of% @bkm09_e4_ck96_bh_and_ph_log_query_bridge
  prop25_conditional_bcf03_collapse : type_of% @bkm09_prop25_conditional_bcf03_collapse
  tfnp_advice_disjCoNP_np_inter_conp : type_of% @bkm09_tfnp_advice_implies_disjCoNP_and_np_inter_conp
  tfnp_grand_atlas_bridge : type_of% @bkm09_tfnp_grand_atlas_bridge
  e5_nat_exp_half_bound : type_of% @bkm09_e5_nat_exp_half_bound
  thm26_greedy_covering : type_of% @bkm09_thm26_greedy_covering
  e5b_linear_pairProof_vs_cantor_blowup : type_of% @bkm09_e5b_linear_pairProof_vs_cantor_blowup
  thm26_subexp_polylog_to_poly_output : type_of% @bkm09_thm26_subexp_polylog_to_poly_output_advice
  thm26_sqrt_exp_corollary : type_of% @bkm09_thm26_sqrt_exp_corollary
  thm26_unconditional_and_nonclosure : type_of% @bkm09_thm26_unconditional_ps_log_and_nonclosure
  book74_ne_inter_cone_closure_bridge : type_of% @bkm09_book74_ne_inter_cone_ne_e_and_closure_bridge
/-- Master witness of `BKM09AdviceProofSystemsPackage` using standard Lean axioms only. -/
theorem bkm09_advice_proof_systems_atlas : BKM09AdviceProofSystemsPackage :=
  ⟨@bkm09_canonical_promiseP_and_promiseNP_characterization,
   @bkm09_e1_prop3_monotonicity_and_empty_lang_refutation, @bkm09_prop3_selector_to_input_advice_pequiv,
   @bkm09_e2_thm4_unguarded_length_unsound, @bkm09_guarded_census_set_eq,
   @bkm09_thm4_1_ps_log_simulated_by_sparse_np_oracle, @bkm09_thm4_2_sparse_np_oracle_simulated_by_ps_log,
   @bkm09_thm4_ps_log_iff_sparse_np_oracle, @bkm09_cor5_simple_census_advice,
   @bkm09_prop5_and_cors6_7_conp_ps1_and_pslog, @bkm09_thm17_output_advice_iff_inNPWithAdvice,
   @bkm09_thm8_optimal_ps1, @bkm09_cor9_optimal_sparse_np_oracle_ps, @bkm09_thm9_p_optimal_in_ps_poly,
   @bkm09_e3_NE_eq_coNE_iff_tally_coNP_subset_NP, @bkm09_kp89_tally_coNP_in_NP_implies_optimal_ps0,
   @bkm09_thm10_repaired_advice_elim_implies_optimal_ps0, @bkm09_e4b_cubic_dominance_witness,
   @bkm09_e4b_exists_pow_le_two_pow, @bkm09_thm15_1_not_nic_log_subset_np_poly_fixed,
   @bkm09_thm15_2_not_p_lin_subset_nic_log, @bkm09_thm18_ps_poly_input_iff_output,
   @bkm09_thm19_ps1_iff_pslog_iff_nic_log_poly, @bkm09_prop13_np_log_subset_nic_subset_np_poly,
   @bkm09_cor16_and_cor21_strict_hierarchy, @bkm09_yap_quantifier_swap,
   @bkm09_thm20_taut_ps_poly_collapse_sigma3_and_s2p, @bkm09_thm22_conp_nic_log_iff_np_log,
   @bkm09_cor23_taut_ps_log_input_iff_output, @bkm09_e4_const_advice_conp_in_bh_chain,
   @bkm09_e4_ck96_bh_and_ph_log_query_bridge, @bkm09_prop25_conditional_bcf03_collapse,
   @bkm09_tfnp_advice_implies_disjCoNP_and_np_inter_conp, @bkm09_tfnp_grand_atlas_bridge,
   @bkm09_e5_nat_exp_half_bound, @bkm09_thm26_greedy_covering, @bkm09_e5b_linear_pairProof_vs_cantor_blowup,
   @bkm09_thm26_subexp_polylog_to_poly_output_advice, @bkm09_thm26_sqrt_exp_corollary,
   @bkm09_thm26_unconditional_ps_log_and_nonclosure, @bkm09_book74_ne_inter_cone_ne_e_and_closure_bridge⟩
/-! ## Section 2: Literature Bridges (`OptimalProofSystems`, `ProofSystemsWithAdvice`, `CK96`, `TFNP`, `Book74`) -/
/-- **`OptimalProofSystems` & `ProofSystemsWithAdviceCore` & `CookKrajicekKPTAdvice` Bridge:**
Unites Cook–Reckhow / Krajíček–Pudlák optimal proof systems (`OptimalProofSystems`), output-advice
`AdviceProofSystemFor` & `complexity_inclusion_chain` (`ProofSystemsWithAdviceCore`), and KPT
witnessing advice collapses (`CookKrajicekKPTAdviceCollapse`) with `BKM09` proof-length advice. -/
theorem bkm09_optimal_and_advice_proof_systems_bridge :
    type_of% @PNP.OptimalProofSystems.inNP_unSatWord_iff_polyBounded_proofSystem ∧
    type_of% @PNP.OptimalProofSystems.optimal_proofSystem_implies_coNP_Q4 ∧
    type_of% @PNP.OptimalProofSystems.pOptimal_proofSystem_implies_coNP_Q4 ∧
    type_of% @PNP.ProofSystemsWithAdvice.inNPWithAdvice_iff_exists_polyBounded_adviceProofSystemFor ∧
    type_of% @PNP.ProofSystemsWithAdvice.complexity_inclusion_chain ∧
    type_of% @PNP.CookKrajicekKPTAdvice.logRound_kpt_implies_log_advice_collapse ∧
    type_of% @bkm09_thm4_ps_log_iff_sparse_np_oracle ∧ type_of% @bkm09_thm8_optimal_ps1 ∧
    type_of% @bkm09_thm9_p_optimal_in_ps_poly ∧
    type_of% @bkm09_thm10_repaired_advice_elim_implies_optimal_ps0 ∧
    type_of% @bkm09_thm19_ps1_iff_pslog_iff_nic_log_poly :=
  ⟨@PNP.OptimalProofSystems.inNP_unSatWord_iff_polyBounded_proofSystem,
   @PNP.OptimalProofSystems.optimal_proofSystem_implies_coNP_Q4,
   @PNP.OptimalProofSystems.pOptimal_proofSystem_implies_coNP_Q4,
   @PNP.ProofSystemsWithAdvice.inNPWithAdvice_iff_exists_polyBounded_adviceProofSystemFor,
   @PNP.ProofSystemsWithAdvice.complexity_inclusion_chain,
   @PNP.CookKrajicekKPTAdvice.logRound_kpt_implies_log_advice_collapse,
   @bkm09_thm4_ps_log_iff_sparse_np_oracle, @bkm09_thm8_optimal_ps1, @bkm09_thm9_p_optimal_in_ps_poly,
   @bkm09_thm10_repaired_advice_elim_implies_optimal_ps0, @bkm09_thm19_ps1_iff_pslog_iff_nic_log_poly⟩
/-- **`CK96`, `TFNPGrandAtlas`, `Book74`, `Cai01`, & `FK96` Structural Collapse Bridge:**
Wires Chang–Kadin `BH`/`PH` collapses (`CK96.Atlas`), `TFNP` pentagram (`TFNPGrandAtlas`), Book's
tally `E = NE` theorem (`Book74`), Cai's `S_2^P ⊆ ZPP^{NP}` (`Cai01`), and Fortnow–Kum (`FK96`)
directly to `BKM09` `Thms 20–26` and `∧`-non-closure. -/
theorem bkm09_ck96_tfnp_book74_cai01_bridge :
    type_of% @PNP.CK96.Atlas.ck96_master_atlas_theorem ∧
    type_of% @PNP.TFNPGrandAtlas.tfnp_pentagram_and_proof_complexity_grand_atlas ∧
    type_of% @PNP.Book74.book74_E_eq_NE_iff_no_tally_in_NP_diff_P ∧
    type_of% @PNP.Cai01S2PInZPPNPAndKarpLiptonTheorem.cai2001_karp_lipton_to_s2p_and_zppnp ∧
    type_of% @PNP.FK96InstanceAndKolmogorovModelCore.fk96_const_ic_iff_inP ∧
    type_of% @bkm09_thm20_taut_ps_poly_collapse_sigma3_and_s2p ∧
    type_of% @bkm09_e4_const_advice_conp_in_bh_chain ∧
    type_of% @bkm09_e4_ck96_bh_and_ph_log_query_bridge ∧
    type_of% @bkm09_tfnp_advice_implies_disjCoNP_and_np_inter_conp ∧
    type_of% @bkm09_thm26_subexp_polylog_to_poly_output_advice ∧
    type_of% @bkm09_book74_ne_inter_cone_ne_e_and_closure_bridge :=
  ⟨@PNP.CK96.Atlas.ck96_master_atlas_theorem,
   @PNP.TFNPGrandAtlas.tfnp_pentagram_and_proof_complexity_grand_atlas,
   @PNP.Book74.book74_E_eq_NE_iff_no_tally_in_NP_diff_P,
   @PNP.Cai01S2PInZPPNPAndKarpLiptonTheorem.cai2001_karp_lipton_to_s2p_and_zppnp,
   @PNP.FK96InstanceAndKolmogorovModelCore.fk96_const_ic_iff_inP,
   @bkm09_thm20_taut_ps_poly_collapse_sigma3_and_s2p, @bkm09_e4_const_advice_conp_in_bh_chain,
   @bkm09_e4_ck96_bh_and_ph_log_query_bridge, @bkm09_tfnp_advice_implies_disjCoNP_and_np_inter_conp,
   @bkm09_thm26_subexp_polylog_to_poly_output_advice, @bkm09_book74_ne_inter_cone_ne_e_and_closure_bridge⟩
/-! ## Section 3: `Type 0` Clocked `BinaryMachine` & `decide` Witnesses + Peano-Free Barriers -/
/-- Kernel-checked `decide` witnesses for `[BKM09-E1, E2, E4b, E5, E5b]` and explicit `k = 1, 2`
`BH` chain levels (`2^(1+1) - 1 = 3` (`BH_3`) and `2^(2+1) - 1 = 7` (`BH_7`)). -/
theorem bkm09_type0_and_decide_witnesses_exact :
    (sqPair 2 0 = 9 ∧ 2 + 0 ≤ sqPair 2 0 ∧ sqPair4 0 0 0 0 = 41) ∧
    (let VA : List Bool → List Bool → Bool := fun a _ => (a == [false]) || (a == [true, true, true, true])
     unguardedCensusCheck VA 1 [([true, true, true, true], [])] = true ∧
       guardedCensusCheck VA 3 1 [([true, true, true, true], [])] = false) ∧
    (100 ^ 3 < 2 ^ 100 ∧ 2 * (4 - 1) ^ 4 ≤ 4 ^ 4 ∧
      cantorPair 10 1000 = 511555 ∧ 500000 < cantorPair 10 1000) ∧
    (2 ^ (1 + 1) - 1 = 3 ∧ 2 ^ (2 + 1) - 1 = 7 ∧
      Nat.clog 2 (3 + 1) = 2 ∧ Nat.clog 2 (7 + 1) = 3) ∧
    type_of% @bkm09_e1_prop3_monotonicity_and_empty_lang_refutation ∧
    type_of% @bkm09_e2_thm4_unguarded_length_unsound ∧
    type_of% @bkm09_e3_NE_eq_coNE_iff_tally_coNP_subset_NP ∧
    type_of% @bkm09_e4_const_advice_conp_in_bh_chain ∧
    type_of% @bkm09_e4b_cubic_dominance_witness ∧
    type_of% @bkm09_e5_nat_exp_half_bound ∧
    type_of% @bkm09_e5b_linear_pairProof_vs_cantor_blowup :=
  ⟨by decide, by decide, by decide, by decide,
   @bkm09_e1_prop3_monotonicity_and_empty_lang_refutation, @bkm09_e2_thm4_unguarded_length_unsound,
   @bkm09_e3_NE_eq_coNE_iff_tally_coNP_subset_NP, @bkm09_e4_const_advice_conp_in_bh_chain,
   @bkm09_e4b_cubic_dominance_witness, @bkm09_e5_nat_exp_half_bound,
   @bkm09_e5b_linear_pairProof_vs_cantor_blowup⟩
/-- Constructive `Type 0` clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` membership for
the core `BKM09` encoding gadgets (`sqPairUnary`, `sqUnpairUnary`, `sqPair4Unary`, `sqUnpair4Unary`,
`kLogWord 2`, `decodeIdxWord`) via `HeytingFPBinaryBridge` (pure `BinaryMachine`). -/
theorem bkm09_type0_clocked_bm_witnesses :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn sqPairUnary ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn sqPairUnary ∧
      PNP.HeytingRefutationLattice.PolyTimeFn sqPairUnary) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn sqUnpairUnary ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn sqUnpairUnary ∧
      PNP.HeytingRefutationLattice.PolyTimeFn sqUnpairUnary) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn sqPair4Unary ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn sqPair4Unary ∧
      PNP.HeytingRefutationLattice.PolyTimeFn sqPair4Unary) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn sqUnpair4Unary ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn sqUnpair4Unary ∧
      PNP.HeytingRefutationLattice.PolyTimeFn sqUnpair4Unary) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (kLogWord 2) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (kLogWord 2) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (kLogWord 2)) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn decodeIdxWord ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn decodeIdxWord ∧
      PNP.HeytingRefutationLattice.PolyTimeFn decodeIdxWord) :=
  ⟨⟨core_sqPairUnary, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp core_sqPairUnary,
     core_sqPairUnary.toPolyTimeFn⟩,
   ⟨core_sqUnpairUnary,
     (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp core_sqUnpairUnary,
     core_sqUnpairUnary.toPolyTimeFn⟩,
   ⟨core_sqPair4Unary,
     (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp core_sqPair4Unary,
     core_sqPair4Unary.toPolyTimeFn⟩,
   ⟨core_sqUnpair4Unary,
     (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp core_sqUnpair4Unary,
     core_sqUnpair4Unary.toPolyTimeFn⟩,
   ⟨core_kLogWord 2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_kLogWord 2),
     (core_kLogWord 2).toPolyTimeFn⟩,
   ⟨core_decodeIdxWord,
     (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp core_decodeIdxWord,
     core_decodeIdxWord.toPolyTimeFn⟩⟩
/-- **Unconditional `BKM09` + Literature Bridges + `Type 0` + Peano-Free 4-Barriers:**
Combines `BKM09AdviceProofSystemsPackage`, both literature bridges, `Type 0` clocked `BinaryMachine`
gadgets and `decide` witnesses, `HeytingFPBinaryBridge`, `AlgebrizationBarrier`, `NaturalProofsBarrier`,
`PichVTC0AndVNC1Unprovability`, `HL25DecisionTreeAndSmallBiasBarrier`, and choice-free constructive
separations without assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem bkm09_type0_and_peano_free_barriers_bridge :
    BKM09AdviceProofSystemsPackage ∧ type_of% @bkm09_optimal_and_advice_proof_systems_bridge ∧
    type_of% @bkm09_ck96_tfnp_book74_cai01_bridge ∧ type_of% @bkm09_type0_and_decide_witnesses_exact ∧
    type_of% @bkm09_type0_clocked_bm_witnesses ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨bkm09_advice_proof_systems_atlas, bkm09_optimal_and_advice_proof_systems_bridge,
   bkm09_ck96_tfnp_book74_cai01_bridge, bkm09_type0_and_decide_witnesses_exact,
   bkm09_type0_clocked_bm_witnesses, @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩
/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/
/-- **Isolated Peano-Consistent Capstone (`bkm09_grand_barrier_and_escape_capstone`):**
The **sole** theorem in the Beyersdorff–Köbler–Müller (`BKM09`) formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting `BKM09AdviceProofSystemsPackage`
and all Peano-free bridges with `hl25_grand_barrier_synthesis` and `four_barrier_and_escape_route_synthesis`. -/
theorem bkm09_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    BKM09AdviceProofSystemsPackage ∧ type_of% @bkm09_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨bkm09_advice_proof_systems_atlas, bkm09_type0_and_peano_free_barriers_bridge,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩
end PNP.BKM09AdviceProofSystemsAtlas
