/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ClockedStage2eRefutationsAndCatalyticCore
import PNP.ClockedFMST25LossyCompressionRepair
import PNP.ClockedFMST25HammingBlockRepair
import PNP.ClockedGW02AndGGR13DerandRepair
import PNP.ClockedBerman80Chan16KRRRepair
import PNP.UniformRefutersUnconditionalIS12Atlas
import PNP.GrandBarrierSynthesis

/-!
# Clocked Complexity-Class Soundness Repair Atlas (Stage 2e: Catalytic, Derand, `STA`, `Max-CSP`, `MIP^{NS}`)

This zero-Mathlib capstone atlas consolidates the clean-room additive clocked soundness repairs
across the six Stage 2e complexity-class carriers, fenced cleanly against the four classical
`P` vs. `NP` barriers with `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
strictly isolated in the sole final capstone theorem:

1. **Unconditional Collapse Refutations of Legacy Unclocked Carriers (`Section 1`):**
   - **Catalytic (`BKLS16` / `KMPS25` / `FMST25` / `DalLago`):**
     `refute_bkls16_and_kmps25_six_classes_collapse`, `refute_fmst25_three_classes_collapse`,
     `fmst25_s1_sharp_obstruction`, `refute_dallago_inCatLogspace_collapse`, and
     `refute_dallago_openProblem_L_eq_CL`.
   - **Derandomization (`GW02` / `GGR13`):** `gw02_and_ggr13_legacy_refutations_summary`.
   - **`STA`, `Max-CSP`, and `MIP^{NS}` (`Berman80` / `Chan16` / `KRR`):**
     `berman80_legacy_inSTA_Pres_refuted`, `chan16_legacy_gapReduction_refuted`, and
     `krr_legacy_inMIPNS_refuted`, united in `stage2e_all_six_legacy_carrier_refutations`.

2. **Uniform Clocked Anti-Collapse, Blindness, & Layer A vs. Layer B Boundaries (`Section 2`):**
   - **Catalytic & Zero-Error Probabilistic (`ClockedInCPrL` / `ClockedInZPP` / `ClockedCatTM`):**
     `exists_not_in_clocked_cprl_and_zpp`, `clocked_cat_sublinear_blindness`, and
     `clocked_cat_t0_cannot_decide_parity`.
   - **`GW02` & `GGR13`:** Shannon slice separation + Cantor diagonalization
     `clocked_gw02_shannon_and_cantor_anti_collapse` and `clocked_ggr13_anti_collapse`.
   - **`Berman80` Layer A vs. Layer B:** Layer A depth-`0` blindness (`uniformHoistedSTA_d0_blind`)
     and explicit depth-`1` structural collapse (`uniformHoistedSTA_d1_collapse`), paired with
     Layer B (`ClockedTapeSTA_Pres`) input-head blindness at both `t = 0` and `t = 1`
     (`clockedTapeSTA_pres_t0_and_t1_blind`) plus universal Cantor anti-collapse
     (`clockedTapeSTA_anti_collapse`, `clockedTapeSTA_pres_anti_collapse`).
   - **`Chan16` & `KRR`:** `clocked_chan16_anti_collapse` (`s < c`) and `clocked_krr_anti_collapse`
     (`s < c`).

3. **Re-Anchored Clocked Theorems (`Section 3`):**
   - **Catalytic Hierarchy, Gill `CNL ⊆ CPrL`, Pyne Reversible Restoration, & `KMPS25`:**
     `clocked_l_subset_cl`, `clocked_cl_subset_cul`, `clocked_cul_subset_cnl`,
     `clocked_cnl_subset_cprl`, `clocked_cprl_compl_closed`, `clocked_cnl_subset_cnl_graph`,
     `clocked_kmps25_collapse_of_engine`, `clocked_pyne_revert_restores_cat_tape`, and
     `pyneRevToggleWitness_reversible_and_decides`.
   - **`FMST25` Vandermonde Lossless & Hamming-Block Lossy Catalytic Compression:**
     `clocked_fmst25_lcspace_subset_cspace`, `clocked_fmst25_const_lossy_cl_equiv`,
     `clocked_fmst25_hamming_block_compression`, `clocked_fmst25_hamming_plus_vandermonde_lossless`,
     and `clocked_fmst25_const_block_hamming_roundtrip`.
   - **`GW02` & `GGR13` Derandomization:**
     `clocked_gw02_adv_to_heur_p_from_short_seed_extractor`,
     `clocked_gw02_bpp_to_heur_p_from_short_seed_extractor`,
     `clocked_gw02_lhlExt_explicit_seed_accounting`, `clocked_ggr13_psbpp_eq_fp_iff_prbpp_eq_prp`,
     `clocked_capp_decides_promise_bpp`, `clocked_hasPolyCAPP_implies_prbpp_eq_prp`, and
     `clocked_hasPolyCAPP_implies_psbpp_eq_fp`.
   - **`Berman80`, `Chan16`, & `KRR`:** `uniformHoistedSTA_presburger_2exp`,
     `clockedTapeSTA_const`, `clocked_chan16_hadamard_two_k`,
     `clocked_gap_soundness_ge_density`, `clocked_c1_collapse`,
     `clocked_chan16_head_lang_inhabited`, `clocked_krr_lp_variables_le_exp`,
     `clocked_krr_bmP_in_mipns`, `chshClockedFamily_game_eq`,
     `clocked_krr_chsh_polytope_separation`, and `clocked_krr_one_round_requires_subexp_pir`.

4. **Master Peano-Free Atlas & Strictly Isolated Peano Capstone (`Section 4`):**
   - `stage2e_peano_free_master_atlas` unites Sections 1–3 with the Peano-free classical
     four-barrier fence (`PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence`)
     and the Peano-free uniform refuters atlas.
   - `stage2e_peano_consistent_capstone` isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to itself.
-/

set_option autoImplicit false

namespace PNP.ClockedClassSoundnessRepairStage2eAtlas

/-! ## Section 1: Formal Refutations of All Six Legacy Unclocked Carriers -/

/-- **Stage 2e Legacy Refutation Atlas (`stage2e_all_six_legacy_refutations`):**
Consolidates the unconditional collapse and refutation theorems showing that every legacy unclocked
Stage 2e predicate across catalytic logspace (`BKLS16`, `KMPS25`, `FMST25`, `DalLago`),
derandomization (`GW02`, `GGR13`), Presburger alternating time (`Berman80`), gap reductions
(`Chan16`, including non-approximatively-resistant `AND₂`), and no-signaling multi-prover games
(`KRR`) collapses trivially without input-driven computational clocks. -/
theorem stage2e_all_six_legacy_refutations :
    (type_of% @PNP.ClockedStage2eRefutationsAndCatalyticCore.stage2e_all_six_legacy_carrier_refutations) ∧
    (type_of% @PNP.ClockedStage2eRefutationsAndCatalyticCore.refute_bkls16_and_kmps25_six_classes_collapse) ∧
    (type_of% @PNP.ClockedStage2eRefutationsAndCatalyticCore.refute_fmst25_three_classes_collapse) ∧
    (type_of% @PNP.ClockedStage2eRefutationsAndCatalyticCore.fmst25_s1_sharp_obstruction) ∧
    (type_of% @PNP.ClockedStage2eRefutationsAndCatalyticCore.refute_dallago_inCatLogspace_collapse) ∧
    (type_of% @PNP.ClockedStage2eRefutationsAndCatalyticCore.refute_dallago_openProblem_L_eq_CL) ∧
    (type_of% @PNP.ClockedGW02AndGGR13DerandRepair.gw02_and_ggr13_legacy_refutations_summary) ∧
    (type_of% @PNP.ClockedBerman80Chan16KRRRepair.berman80_legacy_inSTA_Pres_refuted) ∧
    (type_of% @PNP.ClockedBerman80Chan16KRRRepair.chan16_legacy_gapReduction_refuted) ∧
    (type_of% @PNP.ClockedBerman80Chan16KRRRepair.krr_legacy_inMIPNS_refuted) :=
  ⟨PNP.ClockedStage2eRefutationsAndCatalyticCore.stage2e_all_six_legacy_carrier_refutations,
   @PNP.ClockedStage2eRefutationsAndCatalyticCore.refute_bkls16_and_kmps25_six_classes_collapse,
   @PNP.ClockedStage2eRefutationsAndCatalyticCore.refute_fmst25_three_classes_collapse,
   PNP.ClockedStage2eRefutationsAndCatalyticCore.fmst25_s1_sharp_obstruction,
   @PNP.ClockedStage2eRefutationsAndCatalyticCore.refute_dallago_inCatLogspace_collapse,
   PNP.ClockedStage2eRefutationsAndCatalyticCore.refute_dallago_openProblem_L_eq_CL,
   PNP.ClockedGW02AndGGR13DerandRepair.gw02_and_ggr13_legacy_refutations_summary,
   PNP.ClockedBerman80Chan16KRRRepair.berman80_legacy_inSTA_Pres_refuted,
   PNP.ClockedBerman80Chan16KRRRepair.chan16_legacy_gapReduction_refuted,
   @PNP.ClockedBerman80Chan16KRRRepair.krr_legacy_inMIPNS_refuted⟩

/-! ## Section 2: Uniform Clocked Anti-Collapse & Blindness Witnesses -/

/-- **Stage 2e Anti-Collapse & Blindness Atlas (`stage2e_all_six_clocked_anti_collapse`):**
Collects the constructive Cantor diagonal, Shannon counting, sublinear input-head blindness, and
Berman Layer A vs. Layer B (`d = 1` structural collapse vs. `t ≤ 1` finite-state `TapeATM`
blindness) proofs across every repaired Stage 2e model. -/
theorem stage2e_all_six_clocked_anti_collapse :
    (type_of% @PNP.ClockedStage2eRefutationsAndCatalyticCore.exists_not_in_clocked_cprl_and_zpp) ∧
    (type_of% @PNP.ClockedStage2eRefutationsAndCatalyticCore.clocked_cat_sublinear_blindness) ∧
    (type_of% @PNP.ClockedStage2eRefutationsAndCatalyticCore.clocked_cat_t0_cannot_decide_parity) ∧
    (type_of% @PNP.ClockedGW02AndGGR13DerandRepair.clocked_gw02_shannon_and_cantor_anti_collapse) ∧
    (type_of% @PNP.ClockedGW02AndGGR13DerandRepair.clocked_ggr13_anti_collapse) ∧
    (type_of% @PNP.ClockedBerman80Chan16KRRRepair.uniformHoistedSTA_d0_blind) ∧
    (type_of% @PNP.ClockedBerman80Chan16KRRRepair.uniformHoistedSTA_d1_collapse) ∧
    (type_of% @PNP.ClockedBerman80Chan16KRRRepair.clockedTapeSTA_pres_t0_and_t1_blind) ∧
    (type_of% @PNP.ClockedBerman80Chan16KRRRepair.clockedTapeSTA_anti_collapse) ∧
    (type_of% @PNP.ClockedBerman80Chan16KRRRepair.clockedTapeSTA_pres_anti_collapse) ∧
    (type_of% @PNP.ClockedBerman80Chan16KRRRepair.clocked_chan16_anti_collapse) ∧
    (type_of% @PNP.ClockedBerman80Chan16KRRRepair.clocked_krr_anti_collapse) :=
  ⟨PNP.ClockedStage2eRefutationsAndCatalyticCore.exists_not_in_clocked_cprl_and_zpp,
   @PNP.ClockedStage2eRefutationsAndCatalyticCore.clocked_cat_sublinear_blindness,
   @PNP.ClockedStage2eRefutationsAndCatalyticCore.clocked_cat_t0_cannot_decide_parity,
   PNP.ClockedGW02AndGGR13DerandRepair.clocked_gw02_shannon_and_cantor_anti_collapse,
   PNP.ClockedGW02AndGGR13DerandRepair.clocked_ggr13_anti_collapse,
   PNP.ClockedBerman80Chan16KRRRepair.uniformHoistedSTA_d0_blind,
   PNP.ClockedBerman80Chan16KRRRepair.uniformHoistedSTA_d1_collapse,
   PNP.ClockedBerman80Chan16KRRRepair.clockedTapeSTA_pres_t0_and_t1_blind,
   @PNP.ClockedBerman80Chan16KRRRepair.clockedTapeSTA_anti_collapse,
   @PNP.ClockedBerman80Chan16KRRRepair.clockedTapeSTA_pres_anti_collapse,
   @PNP.ClockedBerman80Chan16KRRRepair.clocked_chan16_anti_collapse,
   @PNP.ClockedBerman80Chan16KRRRepair.clocked_krr_anti_collapse⟩

/-! ## Section 3: All Re-Anchored Stage 2e Clocked Theorems -/

/-- **Stage 2e Re-Anchored Catalytic Theorems (`stage2e_catalytic_reanchored_theorems`):**
Exports the repaired clocked deterministic-to-probabilistic catalytic hierarchy
(`L ⊆ CL ⊆ CUL ⊆ CNL ⊆ CPrL`, `CPrL = coCPrL`, `CNL ⊆ CNL_Graph`), Pyne locally-reversible
restoration, `KMPS '25` engine equivalence, `FMST '25` Vandermonde lossless recovery, and
`FMST '25` Hamming-block lossy catalytic compression round-trips. -/
theorem stage2e_catalytic_reanchored_theorems :
    (type_of% @PNP.ClockedStage2eRefutationsAndCatalyticCore.clocked_l_subset_cl) ∧
    (type_of% @PNP.ClockedStage2eRefutationsAndCatalyticCore.clocked_cl_subset_cul) ∧
    (type_of% @PNP.ClockedStage2eRefutationsAndCatalyticCore.clocked_cul_subset_cnl) ∧
    (type_of% @PNP.ClockedStage2eRefutationsAndCatalyticCore.clocked_cnl_subset_cprl) ∧
    (type_of% @PNP.ClockedStage2eRefutationsAndCatalyticCore.clocked_cprl_compl_closed) ∧
    (type_of% @PNP.ClockedStage2eRefutationsAndCatalyticCore.clocked_cnl_subset_cnl_graph) ∧
    (type_of% @PNP.ClockedStage2eRefutationsAndCatalyticCore.clocked_kmps25_collapse_of_engine) ∧
    (type_of% @PNP.ClockedStage2eRefutationsAndCatalyticCore.clocked_pyne_revert_restores_cat_tape) ∧
    (type_of% @PNP.ClockedStage2eRefutationsAndCatalyticCore.pyneRevToggleWitness_reversible_and_decides) ∧
    (type_of% @PNP.ClockedFMST25LossyCompressionRepair.clocked_fmst25_lcspace_subset_cspace) ∧
    (type_of% @PNP.ClockedFMST25LossyCompressionRepair.clocked_fmst25_const_lossy_cl_equiv) ∧
    (type_of% @PNP.ClockedFMST25HammingBlockRepair.clocked_fmst25_hamming_block_compression) ∧
    (type_of% @PNP.ClockedFMST25HammingBlockRepair.clocked_fmst25_hamming_plus_vandermonde_lossless) ∧
    (type_of% @PNP.ClockedFMST25HammingBlockRepair.clocked_fmst25_const_block_hamming_roundtrip) :=
  ⟨@PNP.ClockedStage2eRefutationsAndCatalyticCore.clocked_l_subset_cl,
   @PNP.ClockedStage2eRefutationsAndCatalyticCore.clocked_cl_subset_cul,
   @PNP.ClockedStage2eRefutationsAndCatalyticCore.clocked_cul_subset_cnl,
   @PNP.ClockedStage2eRefutationsAndCatalyticCore.clocked_cnl_subset_cprl,
   @PNP.ClockedStage2eRefutationsAndCatalyticCore.clocked_cprl_compl_closed,
   @PNP.ClockedStage2eRefutationsAndCatalyticCore.clocked_cnl_subset_cnl_graph,
   @PNP.ClockedStage2eRefutationsAndCatalyticCore.clocked_kmps25_collapse_of_engine,
   @PNP.ClockedStage2eRefutationsAndCatalyticCore.clocked_pyne_revert_restores_cat_tape,
   @PNP.ClockedStage2eRefutationsAndCatalyticCore.pyneRevToggleWitness_reversible_and_decides,
   @PNP.ClockedFMST25LossyCompressionRepair.clocked_fmst25_lcspace_subset_cspace,
   @PNP.ClockedFMST25LossyCompressionRepair.clocked_fmst25_const_lossy_cl_equiv,
   @PNP.ClockedFMST25HammingBlockRepair.clocked_fmst25_hamming_block_compression,
   @PNP.ClockedFMST25HammingBlockRepair.clocked_fmst25_hamming_plus_vandermonde_lossless,
   @PNP.ClockedFMST25HammingBlockRepair.clocked_fmst25_const_block_hamming_roundtrip⟩

/-- **Stage 2e Re-Anchored Derandomization, `STA`, `Max-CSP`, & `MIP^{NS}` Theorems
(`stage2e_derand_sta_maxcsp_mipns_reanchored`):**
Exports the repaired clocked theorems for `GW '02` (Goldreich–Wigderson short-seed extractor
derandomization + explicit `2 ^ (n + 2 * m)` `lhlExt` accounting), `GGR '13`
(`ClockedPsBPPEqFP ↔ ClockedPromiseBPPCollapsedToP` + `HasClockedPolyCAPP` implications),
`Berman '80` doubly-exponential Presburger alternating bound + constant-language `ClockedTapeSTA`,
`Chan '16` Hadamard `2k / 2^k + ε`, soundness density bound, `c = 1` collapse, & head-language
witness, and `KRR '14` LP variable bound, `BMDecidableInP ⊆ ClockedInMIPNS`, concrete
`2 × 2` CHSH polytope separation (`3/4 < 17/20 < 1`), and 1-round PIR guard. -/
theorem stage2e_derand_sta_maxcsp_mipns_reanchored :
    (type_of% @PNP.ClockedGW02AndGGR13DerandRepair.clocked_gw02_adv_to_heur_p_from_short_seed_extractor) ∧
    (type_of% @PNP.ClockedGW02AndGGR13DerandRepair.clocked_gw02_bpp_to_heur_p_from_short_seed_extractor) ∧
    (type_of% @PNP.ClockedGW02AndGGR13DerandRepair.clocked_gw02_lhlExt_explicit_seed_accounting) ∧
    (type_of% @PNP.ClockedGW02AndGGR13DerandRepair.clocked_ggr13_psbpp_eq_fp_iff_prbpp_eq_prp) ∧
    (type_of% @PNP.ClockedGW02AndGGR13DerandRepair.clocked_capp_decides_promise_bpp) ∧
    (type_of% @PNP.ClockedGW02AndGGR13DerandRepair.clocked_hasPolyCAPP_implies_prbpp_eq_prp) ∧
    (type_of% @PNP.ClockedGW02AndGGR13DerandRepair.clocked_hasPolyCAPP_implies_psbpp_eq_fp) ∧
    (type_of% @PNP.ClockedBerman80Chan16KRRRepair.uniformHoistedSTA_presburger_2exp) ∧
    (type_of% @PNP.ClockedBerman80Chan16KRRRepair.clockedTapeSTA_const) ∧
    (type_of% @PNP.ClockedBerman80Chan16KRRRepair.clocked_chan16_hadamard_two_k) ∧
    (type_of% @PNP.ClockedBerman80Chan16KRRRepair.clocked_gap_soundness_ge_density) ∧
    (type_of% @PNP.ClockedBerman80Chan16KRRRepair.clocked_c1_collapse) ∧
    (type_of% @PNP.ClockedBerman80Chan16KRRRepair.clocked_chan16_head_lang_inhabited) ∧
    (type_of% @PNP.ClockedBerman80Chan16KRRRepair.clocked_krr_lp_variables_le_exp) ∧
    (type_of% @PNP.ClockedBerman80Chan16KRRRepair.clocked_krr_bmP_in_mipns) ∧
    (type_of% @PNP.ClockedBerman80Chan16KRRRepair.chshClockedFamily_game_eq) ∧
    (type_of% @PNP.ClockedBerman80Chan16KRRRepair.clocked_krr_chsh_polytope_separation) ∧
    (type_of% @PNP.ClockedBerman80Chan16KRRRepair.clocked_krr_one_round_requires_subexp_pir) :=
  ⟨@PNP.ClockedGW02AndGGR13DerandRepair.clocked_gw02_adv_to_heur_p_from_short_seed_extractor,
   @PNP.ClockedGW02AndGGR13DerandRepair.clocked_gw02_bpp_to_heur_p_from_short_seed_extractor,
   @PNP.ClockedGW02AndGGR13DerandRepair.clocked_gw02_lhlExt_explicit_seed_accounting,
   PNP.ClockedGW02AndGGR13DerandRepair.clocked_ggr13_psbpp_eq_fp_iff_prbpp_eq_prp,
   @PNP.ClockedGW02AndGGR13DerandRepair.clocked_capp_decides_promise_bpp,
   @PNP.ClockedGW02AndGGR13DerandRepair.clocked_hasPolyCAPP_implies_prbpp_eq_prp,
   @PNP.ClockedGW02AndGGR13DerandRepair.clocked_hasPolyCAPP_implies_psbpp_eq_fp,
   PNP.ClockedBerman80Chan16KRRRepair.uniformHoistedSTA_presburger_2exp,
   @PNP.ClockedBerman80Chan16KRRRepair.clockedTapeSTA_const,
   @PNP.ClockedBerman80Chan16KRRRepair.clocked_chan16_hadamard_two_k,
   @PNP.ClockedBerman80Chan16KRRRepair.clocked_gap_soundness_ge_density,
   @PNP.ClockedBerman80Chan16KRRRepair.clocked_c1_collapse,
   @PNP.ClockedBerman80Chan16KRRRepair.clocked_chan16_head_lang_inhabited,
   @PNP.ClockedBerman80Chan16KRRRepair.clocked_krr_lp_variables_le_exp,
   @PNP.ClockedBerman80Chan16KRRRepair.clocked_krr_bmP_in_mipns,
   @PNP.ClockedBerman80Chan16KRRRepair.chshClockedFamily_game_eq,
   @PNP.ClockedBerman80Chan16KRRRepair.clocked_krr_chsh_polytope_separation,
   @PNP.ClockedBerman80Chan16KRRRepair.clocked_krr_one_round_requires_subexp_pir⟩

/-- **Combined Stage 2e Re-Anchored Theorems (`stage2e_all_six_reanchored_theorems`):**
Unites every repaired clocked theorem across all six Stage 2e models (catalytic logspace +
`FMST '25` Vandermonde & Hamming-block, `GW '02`, `GGR '13`, `Berman '80`, `Chan '16`, and
`KRR '14`) with zero Peano consistency hypotheses. -/
theorem stage2e_all_six_reanchored_theorems :
    (type_of% @stage2e_catalytic_reanchored_theorems) ∧
    (type_of% @stage2e_derand_sta_maxcsp_mipns_reanchored) :=
  ⟨stage2e_catalytic_reanchored_theorems,
   stage2e_derand_sta_maxcsp_mipns_reanchored⟩

/-! ## Section 4: Master Peano-Free Atlas & Strictly Isolated Peano-Conditional Capstone -/

/-- **Unified Peano-Free Stage 2e Soundness-Repair Atlas (`stage2e_peano_free_master_atlas`):**
Pairs all Stage 2e unclocked refutations, clocked anti-collapse / blindness theorems, and
re-anchored clocked theorems with the Peano-free four-barrier fence
(`PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence`) and the Peano-free
uniform refuters atlas (`uniform_refuters_unconditional_is12_peano_free_atlas`), introducing zero
Peano consistency assumptions. -/
theorem stage2e_peano_free_master_atlas :
    (type_of% @stage2e_all_six_legacy_refutations) ∧
    (type_of% @stage2e_all_six_clocked_anti_collapse) ∧
    (type_of% @stage2e_all_six_reanchored_theorems) ∧
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence) ∧
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_peano_free_atlas) :=
  ⟨stage2e_all_six_legacy_refutations,
   stage2e_all_six_clocked_anti_collapse,
   stage2e_all_six_reanchored_theorems,
   PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence,
   PNP.UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_peano_free_atlas⟩

/-- **Strictly Isolated Peano-Conditional Stage 2e Grand Capstone
(`stage2e_peano_consistent_capstone`):**
The **sole** declaration across all six Stage 2e modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`stage2e_peano_free_master_atlas`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`,
`PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, keeping all unrelativized
separations completely neutral. -/
theorem stage2e_peano_consistent_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @stage2e_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨stage2e_peano_free_master_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.ClockedClassSoundnessRepairStage2eAtlas
