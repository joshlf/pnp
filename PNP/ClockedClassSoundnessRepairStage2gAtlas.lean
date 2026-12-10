/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ClockedLee02CFGParsingAndBMMRepairCore
import PNP.ClockedAllender87PPrintableAndPRGRepairCore
import PNP.ClockedWilliamsPolyMethodAndONPRepairCore
import PNP.UniformOMCollapse
import PNP.WilliamsBinaryInstantiation
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
import PNP.Incompleteness

/-!
# Clocked Complexity-Class Soundness Repair Synthesis (`Stage 2g` Atlas)

This zero-Mathlib synthesis atlas unites the clocked gate-charged, `BinaryMachine`-clocked, and
uniform oblivious complexity repairs across four unclocked soundness gaps, together with Peano-free
classical barrier anchors and one strictly isolated Peano-conditional capstone:

1. **Legacy Unclocked Collapse Ledger (`Section 1`, `legacy_collapse_ledger_atlas`):**
   - **Lee (`2002`) CFG Parsing and Boolean Matrix Multiplication:**
     `lee02_legacy_hasPolyGrammarSubcubicCFGCParser_vacuous`,
     `lee02_legacy_hasSubcubicCFGCParser_vacuous`, `lee02_legacy_hasSubcubicBMM_vacuous`, and
     `lee02_legacy_equivalence_vacuous_collapse` (`https://doi.org/10.1145/505241.505242`,
     `https://doi.org/10.3115/976909.979619`).
   - **Allender (`1987`) `P`-Printability, `PRG`s, and `K^t` Complexity:**
     `allender87_legacy_arbitrary_sparse_oracle_isPPrintable`,
     `allender87_legacy_all_polySparse_collapse`, `allender87_legacy_pprinter_decoupled_steps`,
     `allender87_legacy_prgFamily_timeBound_zero`, `allender87_legacy_decompressor_time_zero`, and
     `allender87_legacy_universal_zero_time_decompressor`
     (`https://doi.org/10.1145/28395.28412`).
   - **Williams (`2014`) Polynomial Method & Unclocked Promise-Oracle Collapse:**
     `williams14_legacy_admitsPolynomialBatchSAT_vacuous`,
     `williams14_legacy_fasterThanBruteForceSAT_zero_cert`,
     `williams14_legacy_complexity_system_uninhabitable` (`https://doi.org/10.1145/2591796.2591811`),
     and `ultimateKL_unclocked_promise_oracle_rel_collapse`.

2. **Clocked Soundness Repairs & Anti-Collapses (`Section 2`, `clocked_soundness_repairs_atlas`):**
   - Gate-charged straight-line `ClockedBMMSolver` / `ClockedCFGCParser`, constructive
     `cykClockedCFGCParser_nonempty`, `naiveSchoolbookBMMSolver_violates_299_over_100`,
     `clocked_lee02_cfg_to_bmm_subcubic`, and all three Lee (`2002`) / Valiant (`1975`)
     (`https://doi.org/10.1016/s0022-0000(75)80046-8`) / Fischer–Meyer (`1971`)
     (`https://doi.org/10.1109/swat.1971.4`) caller bridges.
   - `BinaryMachine`-clocked `ClockedPPrinter`, `ClockedBoundedIndexDecoder`, `ClockedPRGFamily`,
     `ClockedDecompressor`, finite-pigeonhole and Cantor diagonal anti-collapse
     (`exists_polySparse_not_clockedPPrintable`), `evenLengthOnesTally` constructive witness,
     re-anchored `clocked_pPrintable_iff_sparse_and_compressible`, `clocked_pPrintable_subset_kt_log`,
     and all Allender (`1987`) PRG consequences (`clocked_allender87_prg_*`).
   - Physical `ClockedBatchSATAlgo`, zero-budget falsification (`clockedBatchSAT_zero_budget_falsified`),
     parameter-free concrete `WilliamsBinaryInstantiation` `NEXP` and `ACC^0[p^e]` bridges, all four
     Williams (`2014`) / Murray–Williams (`2018`/`2020`, `https://doi.org/10.1145/3188745.3188910`,
     `https://doi.org/10.1137/18m1195887`) / Fredman (`1976`) / Chan–Williams (`2016`) adapters, and
     uniform clocked `OM` lattice synthesis & anti-collapse (`clocked_bm_om_lattice_anti_collapse`,
     Kannan `1982`, `https://doi.org/10.1016/s0019-9958(82)90382-5`).

3. **Peano-Free Classical Barrier Anchors & Master Atlas (`Section 3`,
   `peano_free_barrier_anchors_atlas`, `stage2g_peano_free_master_atlas`):**
   Bundles relativization, Razborov–Rudich natural proofs (`firstHardTable_useful_yet_anti_large`),
   Aaronson–Wigderson algebrization (`three_barriers_p_vs_np_synthesis`), and Krajíček–Pich `V⁰`,
   `VTC⁰`, `VNC¹` unprovability contrasts with zero Peano consistency hypotheses.

4. **Strictly Isolated Peano-Conditional Capstone (`Section 4`, `stage2g_soundness_repair_capstone`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final
   capstone combining `stage2g_peano_free_master_atlas`,
   `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, and
   `Incompleteness.classical_existence_without_certified_instance`.
-/

set_option autoImplicit false

namespace PNP.ClockedClassSoundnessRepairStage2gAtlas

/-! ## Section 1: Legacy Unclocked Collapse Ledger -/

/-- **Legacy Unclocked Collapse Ledger (`legacy_collapse_ledger_atlas`):**
Packages all formal refutations and vacuous triviality witnesses across unclocked Lee (`2002`)
`CFGCParser`/`BMMSolver`, unclocked Allender (`1987`) `PPrinter`/`BoundedIndexDecoder`/`PRGFamily`/
`Decompressor`, unclocked Williams (`2014`) `AdmitsPolynomialBatchSAT`/`WilliamsComplexitySystem`,
and unclocked relational promise-oracle collapse. -/
theorem legacy_collapse_ledger_atlas :
    (type_of% @PNP.ClockedLee02CFGParsingAndBMMRepairCore.lee02_legacy_hasPolyGrammarSubcubicCFGCParser_vacuous) ∧
    (type_of% @PNP.ClockedLee02CFGParsingAndBMMRepairCore.lee02_legacy_hasSubcubicCFGCParser_vacuous) ∧
    (type_of% @PNP.ClockedLee02CFGParsingAndBMMRepairCore.lee02_legacy_hasSubcubicBMM_vacuous) ∧
    (type_of% @PNP.ClockedLee02CFGParsingAndBMMRepairCore.lee02_legacy_equivalence_vacuous_collapse) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.allender87_legacy_arbitrary_sparse_oracle_isPPrintable) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.allender87_legacy_all_polySparse_collapse) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.allender87_legacy_pprinter_decoupled_steps) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.allender87_legacy_prgFamily_timeBound_zero) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.allender87_legacy_decompressor_time_zero) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.allender87_legacy_universal_zero_time_decompressor) ∧
    (∀ D_bound : ℕ → ℕ,
      Nonempty (PNP.WilliamsPolynomialMethod.AdmitsPolynomialBatchSAT D_bound id (fun _ => 0))) ∧
    (∀ D_bound : ℕ → ℕ,
      Nonempty (PNP.EasyWitnessWilliamsBridge.FasterThanBruteForceSAT D_bound
        (fun n => 0 + (n - id n + 1) * 2 ^ (n - id n)))) ∧
    (type_of% @PNP.ClockedWilliamsPolyMethodAndONPRepairCore.williams14_legacy_complexity_system_uninhabitable) ∧
    (type_of% @PNP.ClockedWilliamsPolyMethodAndONPRepairCore.ultimateKL_unclocked_promise_oracle_rel_collapse) :=
  ⟨PNP.ClockedLee02CFGParsingAndBMMRepairCore.lee02_legacy_hasPolyGrammarSubcubicCFGCParser_vacuous,
   PNP.ClockedLee02CFGParsingAndBMMRepairCore.lee02_legacy_hasSubcubicCFGCParser_vacuous,
   PNP.ClockedLee02CFGParsingAndBMMRepairCore.lee02_legacy_hasSubcubicBMM_vacuous,
   PNP.ClockedLee02CFGParsingAndBMMRepairCore.lee02_legacy_equivalence_vacuous_collapse,
   PNP.ClockedAllender87PPrintableAndPRGRepairCore.allender87_legacy_arbitrary_sparse_oracle_isPPrintable,
   PNP.ClockedAllender87PPrintableAndPRGRepairCore.allender87_legacy_all_polySparse_collapse,
   PNP.ClockedAllender87PPrintableAndPRGRepairCore.allender87_legacy_pprinter_decoupled_steps,
   PNP.ClockedAllender87PPrintableAndPRGRepairCore.allender87_legacy_prgFamily_timeBound_zero,
   PNP.ClockedAllender87PPrintableAndPRGRepairCore.allender87_legacy_decompressor_time_zero,
   PNP.ClockedAllender87PPrintableAndPRGRepairCore.allender87_legacy_universal_zero_time_decompressor,
   fun D_bound =>
     ⟨PNP.ClockedWilliamsPolyMethodAndONPRepairCore.williams14_legacy_admitsPolynomialBatchSAT_vacuous
        D_bound⟩,
   fun D_bound =>
     ⟨PNP.ClockedWilliamsPolyMethodAndONPRepairCore.williams14_legacy_fasterThanBruteForceSAT_zero_cert
        D_bound⟩,
   PNP.ClockedWilliamsPolyMethodAndONPRepairCore.williams14_legacy_complexity_system_uninhabitable,
   PNP.ClockedWilliamsPolyMethodAndONPRepairCore.ultimateKL_unclocked_promise_oracle_rel_collapse⟩

/-! ## Section 2: Clocked Complexity-Class Soundness Repairs & Anti-Collapses -/

/-- **Clocked Lee (`2002`) CFG Parsing & `BMM` Atlas (`clocked_lee02_repair_atlas`):**
Exports the gate-charged `ClockedBMMSolver`/`ClockedCFGCParser` non-vacuity and anti-collapse
bounds, `HasClockedSubcubicCFGCParser → HasClockedSubcubicBMM`, and all three Lee (`2002`) /
Valiant (`1975`) / `ABW15` / Hyperclique caller bridges. -/
theorem clocked_lee02_repair_atlas :
    (Nonempty PNP.ClockedLee02CFGParsingAndBMMRepairCore.ClockedBMMSolver) ∧
    (type_of% @PNP.ClockedLee02CFGParsingAndBMMRepairCore.cykClockedCFGCParser_nonempty) ∧
    (type_of% @PNP.ClockedLee02CFGParsingAndBMMRepairCore.clockedBMMSolver_gateCount_ge_input_size) ∧
    (type_of% @PNP.ClockedLee02CFGParsingAndBMMRepairCore.hasClockedSubcubicBMM_iff_fm71_hasSubcubicBmmCirc) ∧
    (type_of% @PNP.ClockedLee02CFGParsingAndBMMRepairCore.naiveSchoolbookBMMSolver_gateCount_ge_cube) ∧
    (type_of% @PNP.ClockedLee02CFGParsingAndBMMRepairCore.naiveSchoolbookBMMSolver_violates_subcubic) ∧
    (type_of% @PNP.ClockedLee02CFGParsingAndBMMRepairCore.naiveSchoolbookBMMSolver_violates_299_over_100) ∧
    (type_of% @PNP.ClockedLee02CFGParsingAndBMMRepairCore.clocked_lee02_cfg_to_bmm_exp) ∧
    (type_of% @PNP.ClockedLee02CFGParsingAndBMMRepairCore.clocked_lee02_cfg_to_bmm_subcubic) ∧
    (type_of% @PNP.ClockedLee02CFGParsingAndBMMRepairCore.clocked_lee02_cfg_to_fm71_subcubic_bmm_and_tc) ∧
    (type_of% @PNP.ClockedLee02CFGParsingAndBMMRepairCore.clocked_abw15_kclique_to_cfg_and_lee02_bridge) ∧
    (type_of% @PNP.ClockedLee02CFGParsingAndBMMRepairCore.clocked_hyperclique_cfg_bmm_bridge) ∧
    (type_of% @PNP.ClockedLee02CFGParsingAndBMMRepairCore.clocked_valiant75_lee02_atlas_bridge) :=
  ⟨⟨PNP.ClockedLee02CFGParsingAndBMMRepairCore.naiveSchoolbookBMMSolver⟩,
   PNP.ClockedLee02CFGParsingAndBMMRepairCore.cykClockedCFGCParser_nonempty,
   @PNP.ClockedLee02CFGParsingAndBMMRepairCore.clockedBMMSolver_gateCount_ge_input_size,
   PNP.ClockedLee02CFGParsingAndBMMRepairCore.hasClockedSubcubicBMM_iff_fm71_hasSubcubicBmmCirc,
   @PNP.ClockedLee02CFGParsingAndBMMRepairCore.naiveSchoolbookBMMSolver_gateCount_ge_cube,
   @PNP.ClockedLee02CFGParsingAndBMMRepairCore.naiveSchoolbookBMMSolver_violates_subcubic,
   PNP.ClockedLee02CFGParsingAndBMMRepairCore.naiveSchoolbookBMMSolver_violates_299_over_100,
   @PNP.ClockedLee02CFGParsingAndBMMRepairCore.clocked_lee02_cfg_to_bmm_exp,
   PNP.ClockedLee02CFGParsingAndBMMRepairCore.clocked_lee02_cfg_to_bmm_subcubic,
   PNP.ClockedLee02CFGParsingAndBMMRepairCore.clocked_lee02_cfg_to_fm71_subcubic_bmm_and_tc,
   PNP.ClockedLee02CFGParsingAndBMMRepairCore.clocked_abw15_kclique_to_cfg_and_lee02_bridge,
   PNP.ClockedLee02CFGParsingAndBMMRepairCore.clocked_hyperclique_cfg_bmm_bridge,
   PNP.ClockedLee02CFGParsingAndBMMRepairCore.clocked_valiant75_lee02_atlas_bridge⟩

/-- **Clocked Allender (`1987`) `P`-Printability, `K^t`, & `PRG` Atlas (`clocked_allender87_repair_atlas`):**
Exports the `BinaryMachine`-clocked `P`-printable equivalence, `K^t` compression bound, Cantor
diagonal & finite-pigeonhole anti-collapse (`exists_polySparse_not_clockedPPrintable`), concrete
4-state `evenLengthOnesTally` witness, all five re-anchored Allender (`1987`) theorems, and all six
`PRGConsequencesAllender87Atlas` bridges. -/
theorem clocked_allender87_repair_atlas :
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_pPrintable_implies_legacy) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_indexCompressible_implies_legacy) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clockedPPrinter_finite_pigeonhole_singleton_miss) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.exists_polySparse_not_clockedPPrintable) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clockedPPrinter_zero_steps_empty) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clockedPRGFamily_zero_time_const) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clockedDecompressor_zero_time_singleton) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.evenLengthOnesTally_isClockedPPrintable) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.evenLengthOnesTally_isSparseAndClockedCompressible) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_pPrintable_subset_kt_log) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_pPrintable_iff_sparse_and_compressible) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_allender87_prg_misses_easy_sparse) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_allender87_prg_incompressible_complement) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_allender87_prg_implies_not_in_ppoly) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_allender87_log_seed_bpp_in_p) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_allender87_subpoly_seed_bpp_in_subexp) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_allender87_prg_avoids_compiled_dfa_sparse_set) ∧
    (type_of%
      @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_allender87_compiled_dfa_distinguishes_prg_range) ∧
    (type_of%
  @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_allender87_prg_peano_proof_hitting_and_sparse_avoidance
    ) ∧
    (type_of%
      @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_allender87_prg_derand_and_cks_aptime_pspace_bridge) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_allender87_prg_derand_qbf_passes_local_test) ∧
    (type_of% @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_allender87_prg_avoids_sparse_qbf_slice) :=
  ⟨@PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_pPrintable_implies_legacy,
   @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_indexCompressible_implies_legacy,
   @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clockedPPrinter_finite_pigeonhole_singleton_miss,
   PNP.ClockedAllender87PPrintableAndPRGRepairCore.exists_polySparse_not_clockedPPrintable,
   @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clockedPPrinter_zero_steps_empty,
   @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clockedPRGFamily_zero_time_const,
   @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clockedDecompressor_zero_time_singleton,
   PNP.ClockedAllender87PPrintableAndPRGRepairCore.evenLengthOnesTally_isClockedPPrintable,
   PNP.ClockedAllender87PPrintableAndPRGRepairCore.evenLengthOnesTally_isSparseAndClockedCompressible,
   @PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_pPrintable_subset_kt_log,
   PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_pPrintable_iff_sparse_and_compressible,
   PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_allender87_prg_misses_easy_sparse,
   PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_allender87_prg_incompressible_complement,
   PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_allender87_prg_implies_not_in_ppoly,
   PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_allender87_log_seed_bpp_in_p,
   PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_allender87_subpoly_seed_bpp_in_subexp,
   PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_allender87_prg_avoids_compiled_dfa_sparse_set,
   PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_allender87_compiled_dfa_distinguishes_prg_range,
   PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_allender87_prg_peano_proof_hitting_and_sparse_avoidance,
   PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_allender87_prg_derand_and_cks_aptime_pspace_bridge,
   PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_allender87_prg_derand_qbf_passes_local_test,
   PNP.ClockedAllender87PPrintableAndPRGRepairCore.clocked_allender87_prg_avoids_sparse_qbf_slice⟩

/-- **Clocked Williams (`2014`) Polynomial Method & Uniform `OM` Lattice Atlas
(`clocked_williams_and_om_repair_atlas`):**
Exports `ClockedBatchSATAlgo` zero-budget anti-collapse, concrete `WilliamsBinaryInstantiation`
`NEXP` / `ACC^0[p^e]` bridges, all four caller bridge adapters (`Fredman76`, `Williams16`, `MW18`,
`SubcubicAPSP`), `UniformOMCollapse` synthesis & constructive finite-window dichotomy, and
anti-collapse separations across all seven uniform clocked input-oblivious classes. -/
theorem clocked_williams_and_om_repair_atlas :
    (type_of% @PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clockedBatchSAT_zero_budget_falsified) ∧
    (type_of% @PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clockedBatchSAT_positive_budget) ∧
    (type_of% @PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_williams14_batch_nexp_bridge) ∧
    (type_of% @PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_williams_diagLang_not_in_bm_ntime_witness) ∧
    (type_of% @PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_mw18_acc0_to_nexp_lower_bound) ∧
    (type_of% @PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_mw18_symPlus_nexp_not_in_acc0) ∧
    (type_of% @PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_williams14_chan16_apsp_bridge) ∧
    (type_of% @PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_williams16_maseth_batch_bridge) ∧
    (type_of% @PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_mw18_poly_method_and_capp_bridge) ∧
    (type_of% @PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_subcubic_apsp_poly_method_bridge) ∧
    (type_of% @PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_uniform_bm_om_synthesis) ∧
    (type_of% @PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_uniform_bm_om_window_dichotomy) ∧
    (type_of% @PNP.ClockedWilliamsPolyMethodAndONPRepairCore.diagonalHardLang_not_inBM_ONP_prONP) ∧
    (type_of% @PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_bm_onp_pronp_anti_collapse) ∧
    (type_of% @PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_bm_om_lattice_anti_collapse) :=
  ⟨@PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clockedBatchSAT_zero_budget_falsified,
   @PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clockedBatchSAT_positive_budget,
   @PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_williams14_batch_nexp_bridge,
   PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_williams_diagLang_not_in_bm_ntime_witness,
   PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_mw18_acc0_to_nexp_lower_bound,
   PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_mw18_symPlus_nexp_not_in_acc0,
   PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_williams14_chan16_apsp_bridge,
   PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_williams16_maseth_batch_bridge,
   PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_mw18_poly_method_and_capp_bridge,
   PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_subcubic_apsp_poly_method_bridge,
   PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_uniform_bm_om_synthesis,
   PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_uniform_bm_om_window_dichotomy,
   PNP.ClockedWilliamsPolyMethodAndONPRepairCore.diagonalHardLang_not_inBM_ONP_prONP,
   PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_bm_onp_pronp_anti_collapse,
   PNP.ClockedWilliamsPolyMethodAndONPRepairCore.clocked_bm_om_lattice_anti_collapse⟩

/-! ## Section 3: Peano-Free Classical Barrier Anchors & Master Atlas -/

/-- **Peano-Free Classical Barrier Anchors (`peano_free_barrier_anchors_atlas`):**
Exports relativization, natural-proofs (`firstHardTable_useful_yet_anti_large`),
Aaronson–Wigderson bidirectional algebrization (`three_barriers_p_vs_np_synthesis`,
`algebrization_prevents_p_eq_np_and_p_neq_np`), and Krajíček–Pich `V⁰` / `VTC⁰` / `VNC¹`
unprovability contrasts with zero Peano consistency hypotheses. -/
theorem peano_free_barrier_anchors_atlas :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant⟩

/-- **Unified Peano-Free Master Atlas (`stage2g_peano_free_master_atlas`):**
Combines `legacy_collapse_ledger_atlas`, `clocked_lee02_repair_atlas`,
`clocked_allender87_repair_atlas`, `clocked_williams_and_om_repair_atlas`, and
`peano_free_barrier_anchors_atlas` with zero Peano consistency hypotheses. -/
theorem stage2g_peano_free_master_atlas :
    (type_of% @legacy_collapse_ledger_atlas) ∧
    (type_of% @clocked_lee02_repair_atlas) ∧
    (type_of% @clocked_allender87_repair_atlas) ∧
    (type_of% @clocked_williams_and_om_repair_atlas) ∧
    (type_of% @peano_free_barrier_anchors_atlas) :=
  ⟨legacy_collapse_ledger_atlas,
   clocked_lee02_repair_atlas,
   clocked_allender87_repair_atlas,
   clocked_williams_and_om_repair_atlas,
   peano_free_barrier_anchors_atlas⟩

/-! ## Section 4: Strictly Isolated Peano-Conditional Capstone -/

/-- **Strictly Isolated Peano-Conditional Soundness Repair Capstone
(`stage2g_soundness_repair_capstone`):**
The **sole** declaration in this module assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting
`stage2g_peano_free_master_atlas` with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`Incompleteness.classical_existence_without_certified_instance`. -/
theorem stage2g_soundness_repair_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @stage2g_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) ∧
    (type_of% @PNP.Incompleteness.classical_existence_without_certified_instance) :=
  ⟨stage2g_peano_free_master_atlas,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis,
   PNP.Incompleteness.classical_existence_without_certified_instance⟩

end PNP.ClockedClassSoundnessRepairStage2gAtlas
