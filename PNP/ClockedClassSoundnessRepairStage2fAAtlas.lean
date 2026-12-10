/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ClockedGameInductionAndAlgebrizationIPRepairCore
import PNP.ClockedCook74SpaceTimeTMRepairCore
import PNP.ClockedCook74PathSystemsCompletenessCore
import PNP.ClockedCook74ReductionCore
import PNP.ClockedHeller86AndCatalyticSiblingsRepairCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Clocked Complexity-Class Soundness Repair Atlas (`GI_k` – `AlgIP` – `Cook '74` – `Heller '86` – `CNL` / `CL`)

This zero-Mathlib synthesis atlas consolidates the clean-room additive clocked soundness repairs
across five classical complexity interfaces, bridges them to Peano-free classical complexity
barriers, and isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
the sole final capstone theorem (`clocked_class_soundness_stage2fa_atlas_synthesis`):

1. **Legacy Unclocked Collapse Ledger (`Section 1`,
   `stage2fa_legacy_collapse_refutations_atlas`):**
   - **Game Induction & Algebraic Interactive Proofs:**
     `refute_gameInduction_inBM_PSPACE_universal`,
     `refute_gameInduction_inBM_FPSPACE_Search_universal`,
     `refute_inAlgIP_and_inSymIP_universal`, and
     `refute_naive_hoisted_and_unclocked_dim_inAlgIP`.
   - **Cook (`1974`) Space-Time `P`, `L`, `SC`, & Log-Space Reducibility:**
     `refute_cook74_inP_SpaceTime_universal`, `refute_cook74_tally_inL_and_inSC`,
     `refute_cook74_hLinP_and_hSCinP_false`, and `refute_cook74_logSpaceRed_tally_collapse`.
   - **Heller (`1986`), Uniform `CNL`, & Deterministic Catalytic Logspace:**
     `refute_heller86_emptyOracle_all_computable`,
     `refute_heller86_emptyOracle_computable_bool`,
     `refute_heller86_emptyOracle_contains_diagExpLang`,
     `refute_goodPair_uniformInCNL_contains_inBM_P`, and
     `refute_dallago_inCatLogspace_and_openProblem`.

2. **Clocked `Type 0` Soundness Repairs & Anti-Collapses (`Section 2`):**
   - **Game Induction & Algebraic Interactive Proofs
     (`stage2fa_clocked_game_induction_and_ip_atlas`):**
     Pinned-initial deterministic `ClockedInBM_PSPACE` and `ClockedInBM_FPSPACE_Search` (`cB = 0`
     blindness, Cantor anti-collapse, and `clocked_giK_strictly_below_pspace_oracle`,
     Skelley–Thapen, `https://doi.org/10.1112/plms/pdq044`), paired with `x`-free
     `AlgRoundProver` / `canonicalAlgTranscriptWork` / `clockedDim` repairs `ClockedInAlgIP` and
     `ClockedInSymIP` (`c = 0` blindness, Cantor anti-collapse, and
     `clocked_sumcheck_algOracleMachine_algebrizes`, Aaronson–Wigderson,
     `https://doi.org/10.1145/1490270.1490272`).
   - **Cook (`1974`) Clocked `SpaceTimeTM` & `SOLVABLE PATH SYSTEMS`
     (`stage2fa_clocked_cook74_atlas`, `https://doi.org/10.1016/s0022-0000(74)80046-2`):**
     Unconditional `ClockedInL ⊆ ClockedInSC ⊆ ClockedInP_SpaceTime`, tally & `T = 0`
     anti-collapse (`clocked_cook74_anti_collapse`), `clocked_solvablePathSystems_in_P_SpaceTime`,
     explicit bit-sliced `O(log n)`-work-space transducer `stToPathSystem_logSpaceRed`,
     `clocked_cook74_path_systems_p_complete`, `P = L` / `P = SC` iff characterizations, and
     `cook74_marking_pebble_barrier_vs_logspace_preserved`.
   - **Heller (`1986`) & Catalytic Siblings (`stage2fa_clocked_heller86_and_catalytic_atlas`):**
     Step-charged `OracleTapeMachine` collapse `BPP^A = Σ₂^{P,A} = Π₂^{P,A} = EXP^A = NEXP^A`
     versus `P^A, NP^A, co-NP^A ≠ BPP^A` (`clocked_heller86_oracle_bpp_eq_nexp`, Heller `1986`,
     `https://doi.org/10.1016/s0019-9958(86)80012-2`), empty-oracle `P ⊊ EXP` and all-9 Cantor
     anti-collapse, `LocalClockedInCNL` (`t = 0` blindness, `LocalClockedInCNL ⊆ InCNL ⊆ InZPP`,
     Cantor anti-collapse, `clockedUniformGoodPairPRG_iff_legacy`), and deterministic catalytic
     logspace `ClockedInCatLogspace` (`L ⊆ CL`, `t = 0` blindness, Cantor anti-collapse, and
     `clocked_dallago_open_frontiers_preserved`, Dal Lago–Schöpp `2015`,
     `https://doi.org/10.1016/j.ic.2015.04.006`).

3. **Peano-Free Classical Barrier Anchors & Master Atlas (`Section 3`,
   `stage2fa_peano_free_barrier_anchors_atlas`, `stage2fa_peano_free_master_atlas`):**
   Unites `AlgebrizationBarrier` (`three_barriers_p_vs_np_synthesis`,
   `algebrization_prevents_p_eq_np_and_p_neq_np`), `NaturalProofsBarrier`
   (`razborov_rudich_natural_proofs_barrier`, `firstHardTable_useful_yet_anti_large`),
   `PichVTC0AndVNC1Unprovability` (`v0_vtc0_vnc1_unconditional_witnessing_contrast` and
   conditional `VTC⁰` / `VNC¹` PRF & KPT unprovability barriers), and
   `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence` with zero Peano consistency
   assumptions.

4. **Strictly Isolated Peano-Conditional Capstone (`Section 4`,
   `clocked_class_soundness_stage2fa_atlas_synthesis`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the sole
   final theorem uniting `stage2fa_peano_free_master_atlas`,
   `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`,
   `AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`, and
   `NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger`.

## Scope Boundary

Every separation, collapse, and equivalence packaged here is either a refutation of an unclocked
definition, a clocked anti-collapse / completeness result, a relativized or algebraic oracle
separation, or a conditional proof-theoretic barrier. Unrelativized `P` vs. `NP`, `P` vs. `L`,
`P` vs. `SC`, and `L` vs. `CL` remain open.
-/

set_option autoImplicit false

namespace PNP.ClockedClassSoundnessRepairStage2fAAtlas

/-! ## Section 1: Legacy Unclocked Collapse Ledger -/

/-- **Legacy Unclocked Collapse Refutations (`stage2fa_legacy_collapse_refutations_atlas`):**
Packages all formal refutations of legacy unclocked complexity predicates across game induction
(`InBM_PSPACE`, `InBM_FPSPACE_Search`), algebraic interactive proofs (`InAlgIP`, `InSymIP`,
`NaiveHoistedInAlgIP`, `NaiveUnclockedDimInAlgIP`), Cook (`1974`) space-time / logspace / SC /
reducibility (`InP_SpaceTime`, `InL`, `InSC`, `LogSpaceRed`), Heller (`1986`) (`InPA emptyOracle`),
uniform catalytic `CNL` (`UniformInCNL`), and Dal Lago–Schöpp catalytic logspace (`InCatLogspace`,
`¬ OpenProblem_L_eq_CL`). -/
theorem stage2fa_legacy_collapse_refutations_atlas :
    (type_of% @PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.refute_gameInduction_inBM_PSPACE_universal) ∧
    (type_of%
      @PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.refute_gameInduction_inBM_FPSPACE_Search_universal) ∧
    (type_of% @PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.refute_inAlgIP_and_inSymIP_universal) ∧
    (type_of% @PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.refute_naive_hoisted_and_unclocked_dim_inAlgIP) ∧
    (type_of% @PNP.ClockedCook74SpaceTimeTMRepairCore.refute_cook74_inP_SpaceTime_universal) ∧
    (type_of% @PNP.ClockedCook74SpaceTimeTMRepairCore.refute_cook74_tally_inL_and_inSC) ∧
    (type_of% @PNP.ClockedCook74SpaceTimeTMRepairCore.refute_cook74_hLinP_and_hSCinP_false) ∧
    (type_of% @PNP.ClockedCook74SpaceTimeTMRepairCore.refute_cook74_logSpaceRed_tally_collapse) ∧
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.refute_heller86_emptyOracle_all_computable) ∧
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.refute_heller86_emptyOracle_computable_bool) ∧
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.refute_heller86_emptyOracle_contains_diagExpLang) ∧
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.refute_goodPair_uniformInCNL_contains_inBM_P) ∧
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.refute_dallago_inCatLogspace_and_openProblem) :=
  ⟨PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.refute_gameInduction_inBM_PSPACE_universal,
   @PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.refute_gameInduction_inBM_FPSPACE_Search_universal,
   PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.refute_inAlgIP_and_inSymIP_universal,
   PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.refute_naive_hoisted_and_unclocked_dim_inAlgIP,
   PNP.ClockedCook74SpaceTimeTMRepairCore.refute_cook74_inP_SpaceTime_universal,
   PNP.ClockedCook74SpaceTimeTMRepairCore.refute_cook74_tally_inL_and_inSC,
   PNP.ClockedCook74SpaceTimeTMRepairCore.refute_cook74_hLinP_and_hSCinP_false,
   PNP.ClockedCook74SpaceTimeTMRepairCore.refute_cook74_logSpaceRed_tally_collapse,
   PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.refute_heller86_emptyOracle_all_computable,
   PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.refute_heller86_emptyOracle_computable_bool,
   PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.refute_heller86_emptyOracle_contains_diagExpLang,
   @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.refute_goodPair_uniformInCNL_contains_inBM_P,
   PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.refute_dallago_inCatLogspace_and_openProblem⟩

/-! ## Section 2: Clocked Complexity-Class Soundness Repairs & Anti-Collapses -/

/-- **Clocked Game-Induction & Algebraic Interactive Proofs Atlas
(`stage2fa_clocked_game_induction_and_ip_atlas`):**
Exports the `Type 0` pinned-initial `ClockedInBM_PSPACE` and `ClockedInBM_FPSPACE_Search`
repairs (`cB = 0` blindness, Cantor anti-collapse, `PV₁` search inclusion, `GI_k` inclusions, and
Skelley–Thapen all-`k` sub-`PSPACE` oracle separation, `https://doi.org/10.1112/plms/pdq044`),
together with `ClockedInAlgIP` / `ClockedInSymIP` (`c = 0` blindness, Cantor anti-collapse, and
Aaronson–Wigderson Sumcheck algebrization, `https://doi.org/10.1145/1490270.1490272`). -/
theorem stage2fa_clocked_game_induction_and_ip_atlas :
    (type_of% @PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clockedInBM_PSPACE_subset_legacy) ∧
    (type_of% @PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clockedInBM_FPSPACE_subset_legacy) ∧
    (type_of% @PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clockedInBM_PSPACE_no_cB_zero) ∧
    (type_of% @PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clockedInBM_PSPACE_cantor_anti_collapse) ∧
    (type_of% @PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clocked_pv1SearchProblem_in_bm_fpspace) ∧
    (type_of% @PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clocked_giK_in_bm_fpspace) ∧
    (type_of% @PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clocked_giK_solutionBit_in_bm_pspace) ∧
    (type_of% @PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clocked_giK_strictly_below_pspace_oracle) ∧
    (type_of% @PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clockedInAlgIP_subset_legacy) ∧
    (type_of% @PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clockedInAlgIP_no_c_zero) ∧
    (type_of% @PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clockedInAlgIP_cantor_anti_collapse) ∧
    (type_of% @PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clocked_sumcheck_algOracleMachine_algebrizes) :=
  ⟨@PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clockedInBM_PSPACE_subset_legacy,
   @PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clockedInBM_FPSPACE_subset_legacy,
   PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clockedInBM_PSPACE_no_cB_zero,
   PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clockedInBM_PSPACE_cantor_anti_collapse,
   @PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clocked_pv1SearchProblem_in_bm_fpspace,
   @PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clocked_giK_in_bm_fpspace,
   @PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clocked_giK_solutionBit_in_bm_pspace,
   PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clocked_giK_strictly_below_pspace_oracle,
   @PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clockedInAlgIP_subset_legacy,
   PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clockedInAlgIP_no_c_zero,
   PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clockedInAlgIP_cantor_anti_collapse,
   PNP.ClockedGameInductionAndAlgebrizationIPRepairCore.clocked_sumcheck_algOracleMachine_algebrizes⟩

/-- **Clocked Cook (`1974`) `SpaceTimeTM` & `SOLVABLE PATH SYSTEMS` Atlas
(`stage2fa_clocked_cook74_atlas`, `https://doi.org/10.1016/s0022-0000(74)80046-2`):**
Exports the uniform `ClockedInL ⊆ ClockedInSC ⊆ ClockedInP_SpaceTime` inclusions, tally and
`T = 0` anti-collapse, `clocked_solvablePathSystems_in_P_SpaceTime`, log-space reduction closure
laws, the bit-sliced `O(log n)`-work-space transducer `stToPathSystem_logSpaceRed`,
`clocked_cook74_path_systems_p_complete`, the `P = L` / `P = SC` iff collapse characterizations,
and the preserved `Ω(√n)` marking-pebble lower bound and open-status synthesis. -/
theorem stage2fa_clocked_cook74_atlas :
    (type_of% @PNP.ClockedCook74SpaceTimeTMRepairCore.clocked_inL_subset_inSC_subset_inP_SpaceTime) ∧
    (type_of% @PNP.ClockedCook74SpaceTimeTMRepairCore.clocked_cook74_anti_collapse) ∧
    (type_of% @PNP.ClockedCook74PathSystemsCompletenessCore.clocked_solvablePathSystems_in_P_SpaceTime) ∧
    (type_of% @PNP.ClockedCook74ReductionCore.clocked_logSpaceRed_closed_L) ∧
    (type_of% @PNP.ClockedCook74ReductionCore.clocked_logSpaceRed_closed_SC) ∧
    (type_of% @PNP.ClockedCook74ReductionCore.clocked_logSpaceRed_closed_P_SpaceTime) ∧
    (type_of% @PNP.ClockedCook74ReductionCore.stToPathSystem_logSpaceRed) ∧
    (type_of% @PNP.ClockedCook74ReductionCore.clocked_cook74_path_systems_p_complete) ∧
    (type_of% @PNP.ClockedCook74ReductionCore.clocked_cook74_path_systems_in_logspace_iff_p_eq_l) ∧
    (type_of% @PNP.ClockedCook74ReductionCore.clocked_cook74_path_systems_in_sc_iff_p_eq_sc) ∧
    (type_of% @PNP.ClockedCook74ReductionCore.cook74_marking_pebble_barrier_vs_logspace_preserved) :=
  ⟨PNP.ClockedCook74SpaceTimeTMRepairCore.clocked_inL_subset_inSC_subset_inP_SpaceTime,
   PNP.ClockedCook74SpaceTimeTMRepairCore.clocked_cook74_anti_collapse,
   PNP.ClockedCook74PathSystemsCompletenessCore.clocked_solvablePathSystems_in_P_SpaceTime,
   @PNP.ClockedCook74ReductionCore.clocked_logSpaceRed_closed_L,
   @PNP.ClockedCook74ReductionCore.clocked_logSpaceRed_closed_SC,
   @PNP.ClockedCook74ReductionCore.clocked_logSpaceRed_closed_P_SpaceTime,
   @PNP.ClockedCook74ReductionCore.stToPathSystem_logSpaceRed,
   PNP.ClockedCook74ReductionCore.clocked_cook74_path_systems_p_complete,
   PNP.ClockedCook74ReductionCore.clocked_cook74_path_systems_in_logspace_iff_p_eq_l,
   PNP.ClockedCook74ReductionCore.clocked_cook74_path_systems_in_sc_iff_p_eq_sc,
   PNP.ClockedCook74ReductionCore.cook74_marking_pebble_barrier_vs_logspace_preserved⟩

/-- **Clocked Heller (`1986`), Uniform `CNL`, & Catalytic Logspace Atlas
(`stage2fa_clocked_heller86_and_catalytic_atlas`):**
Exports the step-charged `OracleTapeMachine` Heller (`1986`) repairs (`P ⊊ EXP` empty oracle,
all-9 Cantor anti-collapse, and `clocked_heller86_oracle_bpp_eq_nexp` relativized collapse &
`P^A, NP^A, co-NP^A ≠ BPP^A` separation, `https://doi.org/10.1016/s0019-9958(86)80012-2`),
the `LocalClockedCatNDTM` / `LocalClockedInCNL` uniform `CNL` repair (`t = 0` blindness,
`LocalClockedInCNL ⊆ InCNL ⊆ InZPP`, Cantor anti-collapse, and `clockedUniformGoodPairPRG_iff_legacy`),
and the `LocalClockedCatDTM` / `ClockedInCatLogspace` deterministic catalytic logspace repair
(`InBM_L ⊆ ClockedInCatLogspace ⊆ InCatLogspace`, `t = 0` blindness, Cantor anti-collapse,
`ClockedOpenProblem_L_eq_CL`, and `clocked_dallago_open_frontiers_preserved`,
`https://doi.org/10.1016/j.ic.2015.04.006`). -/
theorem stage2fa_clocked_heller86_and_catalytic_atlas :
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clockedHellerInPA_emptyOracle_subset_inBM_P) ∧
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clocked_heller86_p_strictly_subset_exp_emptyOracle) ∧
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clocked_heller86_all9_cantor_anti_collapse) ∧
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clockedHellerOracle_majLang_in_bpp) ∧
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clockedHellerOracle_majLang_not_in_np) ∧
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clockedHellerOracle_majLang_not_in_conp) ∧
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clockedHellerOracle_nexp_subset_bpp) ∧
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clocked_heller86_oracle_bpp_eq_nexp) ∧
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.localClockedInCNL_subset_inCNL) ∧
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.localClockedInCNL_subset_inZPP) ∧
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.localClockedCatNDTM_t0_blindness) ∧
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.localClockedInCNL_cantor_anti_collapse) ∧
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clockedUniformGoodPairPRG_iff_legacy) ∧
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.inBM_L_subset_clockedInCatLogspace) ∧
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clockedInCatLogspace_subset_legacy) ∧
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.localClockedCatDTM_t0_blindness) ∧
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clockedInCatLogspace_cantor_anti_collapse) ∧
    (PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.ClockedOpenProblem_L_eq_CL ∨
      ¬ PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.ClockedOpenProblem_L_eq_CL) ∧
    (type_of% @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clocked_dallago_open_frontiers_preserved) :=
  ⟨@PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clockedHellerInPA_emptyOracle_subset_inBM_P,
   PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clocked_heller86_p_strictly_subset_exp_emptyOracle,
   PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clocked_heller86_all9_cantor_anti_collapse,
   PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clockedHellerOracle_majLang_in_bpp,
   PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clockedHellerOracle_majLang_not_in_np,
   PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clockedHellerOracle_majLang_not_in_conp,
   @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clockedHellerOracle_nexp_subset_bpp,
   PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clocked_heller86_oracle_bpp_eq_nexp,
   @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.localClockedInCNL_subset_inCNL,
   @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.localClockedInCNL_subset_inZPP,
   @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.localClockedCatNDTM_t0_blindness,
   PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.localClockedInCNL_cantor_anti_collapse,
   PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clockedUniformGoodPairPRG_iff_legacy,
   @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.inBM_L_subset_clockedInCatLogspace,
   @PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clockedInCatLogspace_subset_legacy,
   PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.localClockedCatDTM_t0_blindness,
   PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clockedInCatLogspace_cantor_anti_collapse,
   PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clocked_dallago_open_frontiers_preserved.2.2.2.2.1,
   PNP.ClockedHeller86AndCatalyticSiblingsRepairCore.clocked_dallago_open_frontiers_preserved⟩

/-! ## Section 3: Peano-Free Classical Barrier Anchors & Master Atlas -/

/-- **Peano-Free Classical Barrier Anchors (`stage2fa_peano_free_barrier_anchors_atlas`):**
Exports Baker–Gill–Solovay relativization, Razborov–Rudich natural proofs and anti-large evasion
(`firstHardTable_useful_yet_anti_large`), Aaronson–Wigderson algebrization
(`three_barriers_p_vs_np_synthesis`, `algebrization_prevents_p_eq_np_and_p_neq_np`),
Krajíček–Pich `V⁰` / `VTC⁰` / `VNC¹` witnessing and unprovability contrasts, and the
seven-way `¬ InP satWord` equivalence (`seven_way_not_inP_satWord_equivalence`) with zero Peano
consistency hypotheses. -/
theorem stage2fa_peano_free_barrier_anchors_atlas :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence⟩

/-- **Unified Peano-Free Master Atlas (`stage2fa_peano_free_master_atlas`):**
Combines all legacy refutations (`stage2fa_legacy_collapse_refutations_atlas`), clocked repairs
(`stage2fa_clocked_game_induction_and_ip_atlas`, `stage2fa_clocked_cook74_atlas`,
`stage2fa_clocked_heller86_and_catalytic_atlas`), and Peano-free classical barriers
(`stage2fa_peano_free_barrier_anchors_atlas`) with zero Peano consistency hypotheses. -/
theorem stage2fa_peano_free_master_atlas :
    (type_of% @stage2fa_legacy_collapse_refutations_atlas) ∧
    (type_of% @stage2fa_clocked_game_induction_and_ip_atlas) ∧
    (type_of% @stage2fa_clocked_cook74_atlas) ∧
    (type_of% @stage2fa_clocked_heller86_and_catalytic_atlas) ∧
    (type_of% @stage2fa_peano_free_barrier_anchors_atlas) :=
  ⟨stage2fa_legacy_collapse_refutations_atlas,
   stage2fa_clocked_game_induction_and_ip_atlas,
   stage2fa_clocked_cook74_atlas,
   stage2fa_clocked_heller86_and_catalytic_atlas,
   stage2fa_peano_free_barrier_anchors_atlas⟩

/-! ## Section 4: Strictly Isolated Peano-Conditional Capstone -/

/-- **Strictly Isolated Peano-Conditional Synthesis Capstone
(`clocked_class_soundness_stage2fa_atlas_synthesis`):**
The **sole** declaration in this module assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting
`stage2fa_peano_free_master_atlas` with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`,
`AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`, and
`NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger`. -/
theorem clocked_class_soundness_stage2fa_atlas_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @stage2fa_peano_free_master_atlas) ∧
    (type_of% PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) ∧
    (type_of% PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample) ∧
    (type_of% PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger) :=
  ⟨stage2fa_peano_free_master_atlas,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis,
   PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample,
   PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger⟩

end PNP.ClockedClassSoundnessRepairStage2fAAtlas
