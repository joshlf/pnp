/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ClockedKST92GapPBasisBase
import PNP.ClockedKST92GapPBasisAndRefutationRepairCore
import PNP.ClockedParallelKtAndSNARGRepairCore
import PNP.ClockedBGH90AndPichCountingRepairCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
import PNP.Incompleteness

/-!
# Clocked Complexity-Class Soundness Repair Synthesis (`Stage 2h` Atlas)

This zero-Mathlib synthesis atlas unites the `BinaryMachine`-clocked and bounded-state soundness
repairs across `KST92`, `ParallelKt` / `SNARG` (`[P2-P1-ERRATUM-ENC]`), `BGH90` (`[P2-BGH90-STATE]`),
`Pich` / `AKPS` (`[P2-P1-WITLEN]`), and `Fu–Li–Liu` (`[W74-FLL23-UNEXPLOITED]`), together with
Peano-free classical barrier anchors and one strictly isolated Peano-conditional capstone:

1. **Legacy Unclocked Collapse Ledger (`Section 1`, `stage2h_legacy_collapse_ledger_atlas`):**
   - **Köbler–Schöning–Torán (`1992`, `https://doi.org/10.1007/bf01200427`):**
     `kst92_poly_oracle_elim_vacuous_collapse`, `kst92_gapPBasis_universal_collapse`,
     `kst92_combinatorialGapPBasis_collapses_all`, and `kst92_unclocked_classes_collapse_all`.
   - **`ParallelKt` / Weak-Proof Barrier & `[P2-P1-ERRATUM-ENC]`:**
     `parallelKt_legacy_refutationVerifier_unclocked_oracle`,
     `parallelKt_legacy_boundedProofLang_zero_collapse`, `parallelKt_legacy_argBound_dead_overlong`,
     `parallelKt_legacy_trivial_snarg_always_sound`, `encodeNatPF` prefix/length theorems, and
     `parallelKt_erratum_generatorSuccinctArg_bound_violated`
     (`https://doi.org/10.2307/2273702`, `https://doi.org/10.2307/2274765`,
     `https://doi.org/10.1016/0168-0072(91)90043-L`, `https://doi.org/10.1006/jcss.1997.1494`).
   - **`BGH90` (`1990`/`1992`), `Pich` (`2014`/`2015`, `arXiv:2312.08163`) / `AKPS` (`2024`,
     `arXiv:2405.02232`), & `Fu–Li–Liu` (`2023`):**
     `bgh90_legacy_inPSpaceCounting_collapses_length_langs`,
     `bgh90_legacy_inPSpaceCounting_uncountable_inj`,
     `bgh90_legacy_polyOracleProg_exponential_state_growth`,
     `pich_legacy_countingVerifier_collapses_polyBitBounded`,
     `pich_legacy_sharpPInFPPoly_unconditionally_false`, `pich_legacy_iefSumCheckCompiler_vacuous`,
     `qbf_encodeWord_parametric_degeneracy`, and `fll23_legacy_npHardnessReduction_oracle_collapse`
     (`https://doi.org/10.1007/3-540-52282-4_31`, `https://doi.org/10.1016/0304-3975(92)90084-s`,
     `https://doi.org/10.1016/j.apal.2014.08.004`, `https://doi.org/10.1145/3564246.3585229`).

2. **Clocked Soundness Repairs, Barriers, & Master Atlas (`Section 1` cont.):**
   - `clocked_kst92_repair_atlas`: `CorePolyTimeFn` primitives (`M1a`), `bmClockedGapPBasis`
     diagonal anti-collapses, `SPP`/`LWPP` lowness, and graph-isomorphism `GA ∈ SPP`, `GI ∈ LWPP`.
   - `clocked_parallelKt_and_snarg_repair_atlas`: `ClockedRefutationVerifier`, length-enforced
     `ClockedSuccinctRefutationArgument`, `StackBlock 13 2` compiled `clockedGeneratorSuccinctArg`,
     Type 0 `clocked_succinct_argument_iff_unprovable_lb`, and `not_constant_time_unSatWord`.
   - `clocked_bgh90_pich_fll23_repair_atlas`: `ClockedBoundedStateOracleProg` (`[P2-BGH90-STATE]`),
     `ClockedInPSpaceCounting` + all six counting-class inclusions + anti-collapse,
     `ClockedPolyWitLen` + `ClockedCountingVerifier` (`[P2-P1-WITLEN]`), concrete `#SAT`
     inhabitant `satClockedCountingVerifier`, countable diagonal anti-collapse, and clocked
     `ClockedFuLiLiuNPHardnessReduction` (`clocked_fll23_solver_transfers_to_inBM_P`).
   - `peano_free_barrier_anchors_atlas` and `stage2h_peano_free_master_atlas`: four classical
     barrier families (`AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`)
     combined with all `Stage 2h` modules with zero Peano consistency hypotheses.

3. **Strictly Isolated Peano-Conditional Capstone (`Section 2`, `stage2h_soundness_repair_capstone`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the sole
   final capstone combining `stage2h_peano_free_master_atlas`,
   `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, and
   `Incompleteness.classical_existence_without_certified_instance`.
-/

set_option autoImplicit false

namespace PNP.ClockedClassSoundnessRepairStage2hAtlas

/-! ## Section 1: Peano-Free Refutations, Clocked Repairs, & Classical Barrier Anchors -/

/-- **Stage 2h Legacy Unclocked Collapse Ledger (`stage2h_legacy_collapse_ledger_atlas`):**
Packages all formal refutations across unclocked `KST92` `GapPBasis`, unclocked `ParallelKt` /
`SNARG` + `[P2-P1-ERRATUM-ENC]`, unclocked `BGH90` `InPSpaceCounting` + uncapped `PolyOracleProg`,
unclocked `Pich` `CountingVerifier` / `SharpPInFPPoly` / `PSPACEInPPoly` degeneracy, and unclocked
`Fu–Li–Liu` `FuLiLiuNPHardnessReduction`. -/
theorem stage2h_legacy_collapse_ledger_atlas :
    (type_of%
      @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.kst92_poly_oracle_elim_vacuous_collapse) ∧
    (type_of%
      @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.kst92_gapPBasis_universal_collapse) ∧
    (type_of%
      @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.kst92_combinatorialGapPBasis_collapses_all) ∧
    (type_of%
      @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.kst92_unclocked_classes_collapse_all) ∧
    (type_of%
      @PNP.ClockedParallelKtAndSNARGRepairCore.parallelKt_legacy_refutationVerifier_unclocked_oracle)
      ∧
    (type_of%
      @PNP.ClockedParallelKtAndSNARGRepairCore.parallelKt_legacy_boundedProofLang_zero_collapse) ∧
    (type_of% @PNP.ClockedParallelKtAndSNARGRepairCore.parallelKt_legacy_argBound_dead_overlong) ∧
    (type_of% @PNP.ClockedParallelKtAndSNARGRepairCore.parallelKt_legacy_trivial_snarg_always_sound) ∧
    (type_of% @PNP.ClockedParallelKtAndSNARGRepairCore.encodeNatPF_self_delimiting) ∧
    (type_of% @PNP.ClockedParallelKtAndSNARGRepairCore.encodeNatPF_injective) ∧
    (type_of% @PNP.ClockedParallelKtAndSNARGRepairCore.encodeNatPF_length_odd) ∧
    (type_of% @PNP.ClockedParallelKtAndSNARGRepairCore.encodeNatPF_unbounded_length) ∧
    (type_of% @PNP.ClockedParallelKtAndSNARGRepairCore.encodeNatPF_len_le_one_eq_false) ∧
    (type_of% @PNP.ClockedParallelKtAndSNARGRepairCore.encodeNatPF_len_gt_one_pair) ∧
    (type_of% @PNP.ClockedParallelKtAndSNARGRepairCore.encodeNatPF_small_exceeds_four) ∧
    (type_of%
      @PNP.ClockedParallelKtAndSNARGRepairCore.parallelKt_erratum_generatorSuccinctArg_bound_violated)
      ∧
    (type_of%
      @PNP.ClockedBGH90AndPichCountingRepairCore.bgh90_legacy_inPSpaceCounting_collapses_length_langs)
      ∧
    (type_of%
      @PNP.ClockedBGH90AndPichCountingRepairCore.bgh90_legacy_inPSpaceCounting_uncountable_inj) ∧
    (type_of%
      @PNP.ClockedBGH90AndPichCountingRepairCore.bgh90_legacy_polyOracleProg_exponential_state_growth)
      ∧
    (type_of% @PNP.ClockedBGH90AndPichCountingRepairCore.bgh90_legacy_polyOracleProg_exceeds_exp) ∧
    (type_of%
      @PNP.ClockedBGH90AndPichCountingRepairCore.pich_legacy_countingVerifier_collapses_polyBitBounded)
      ∧
    (type_of%
      @PNP.ClockedBGH90AndPichCountingRepairCore.pich_legacy_sharpPInFPPoly_unconditionally_false) ∧
    (type_of% @PNP.ClockedBGH90AndPichCountingRepairCore.pich_legacy_iefSumCheckCompiler_vacuous) ∧
    (type_of% @PNP.ClockedBGH90AndPichCountingRepairCore.qbf_encodeWord_parametric_degeneracy) ∧
    (type_of%
      @PNP.ClockedBGH90AndPichCountingRepairCore.fll23_legacy_npHardnessReduction_oracle_collapse) :=
  ⟨@PNP.ClockedKST92GapPBasisAndRefutationRepairCore.kst92_poly_oracle_elim_vacuous_collapse,
   @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.kst92_gapPBasis_universal_collapse,
   @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.kst92_combinatorialGapPBasis_collapses_all,
   @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.kst92_unclocked_classes_collapse_all,
   @PNP.ClockedParallelKtAndSNARGRepairCore.parallelKt_legacy_refutationVerifier_unclocked_oracle,
   @PNP.ClockedParallelKtAndSNARGRepairCore.parallelKt_legacy_boundedProofLang_zero_collapse,
   @PNP.ClockedParallelKtAndSNARGRepairCore.parallelKt_legacy_argBound_dead_overlong,
   @PNP.ClockedParallelKtAndSNARGRepairCore.parallelKt_legacy_trivial_snarg_always_sound,
   @PNP.ClockedParallelKtAndSNARGRepairCore.encodeNatPF_self_delimiting,
   @PNP.ClockedParallelKtAndSNARGRepairCore.encodeNatPF_injective,
   @PNP.ClockedParallelKtAndSNARGRepairCore.encodeNatPF_length_odd,
   @PNP.ClockedParallelKtAndSNARGRepairCore.encodeNatPF_unbounded_length,
   @PNP.ClockedParallelKtAndSNARGRepairCore.encodeNatPF_len_le_one_eq_false,
   @PNP.ClockedParallelKtAndSNARGRepairCore.encodeNatPF_len_gt_one_pair,
   @PNP.ClockedParallelKtAndSNARGRepairCore.encodeNatPF_small_exceeds_four,
   @PNP.ClockedParallelKtAndSNARGRepairCore.parallelKt_erratum_generatorSuccinctArg_bound_violated,
   @PNP.ClockedBGH90AndPichCountingRepairCore.bgh90_legacy_inPSpaceCounting_collapses_length_langs,
   @PNP.ClockedBGH90AndPichCountingRepairCore.bgh90_legacy_inPSpaceCounting_uncountable_inj,
   @PNP.ClockedBGH90AndPichCountingRepairCore.bgh90_legacy_polyOracleProg_exponential_state_growth,
   @PNP.ClockedBGH90AndPichCountingRepairCore.bgh90_legacy_polyOracleProg_exceeds_exp,
   @PNP.ClockedBGH90AndPichCountingRepairCore.pich_legacy_countingVerifier_collapses_polyBitBounded,
   @PNP.ClockedBGH90AndPichCountingRepairCore.pich_legacy_sharpPInFPPoly_unconditionally_false,
   @PNP.ClockedBGH90AndPichCountingRepairCore.pich_legacy_iefSumCheckCompiler_vacuous,
   @PNP.ClockedBGH90AndPichCountingRepairCore.qbf_encodeWord_parametric_degeneracy,
   @PNP.ClockedBGH90AndPichCountingRepairCore.fll23_legacy_npHardnessReduction_oracle_collapse⟩

/-- **Clocked `KST92` (`GapPBasis`, `SPP`/`LWPP` Lowness, & Graph Isomorphism) Atlas
(`clocked_kst92_repair_atlas`):**
Exports the foundational `CorePolyTimeFn` primitives (`M1a`) together with all clocked
anti-collapses, `SPP`/`LWPP` lowness theorems, `InDetP' ⊆ InPP'`, and graph-isomorphism
complexity classifications (`GA ∈ SPP`, `GI ∈ LWPP`) from `M1b`. -/
theorem clocked_kst92_repair_atlas :
    (type_of% @PNP.ClockedKST92GapPBasisBase.dropU_eq_drop) ∧
    (type_of% @PNP.ClockedKST92GapPBasisBase.takeU_eq_take) ∧
    (type_of% @PNP.ClockedKST92GapPBasisBase.forAllRange_eq_true_iff) ∧
    (type_of% @PNP.ClockedKST92GapPBasisBase.bitsToNat_natToBin) ∧
    (type_of% @PNP.ClockedKST92GapPBasisBase.trimBin_eq_natToBin) ∧
    (type_of% @PNP.ClockedKST92GapPBasisBase.core_unaryDivModU) ∧
    (type_of% @PNP.ClockedKST92GapPBasisBase.core_unarySqrtW) ∧
    (type_of%
      @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.kst92_bmClockedGapPBasis_classes_anti_collapse)
      ∧
    (type_of%
      @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.kst92_bmClockedGapPBasis_not_collapse) ∧
    (type_of%
      @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.kst92_bmClockedGapPBasis_target_not_collapse)
      ∧
    (type_of% @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.kst92_bmPolyOracle_not_collapse) ∧
    (type_of%
      @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.kst92_bmClockedGapPBasis_oracle_not_collapse)
      ∧
    (type_of%
      @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.clocked_kst92_gapPOracle_scaled_in_gapP) ∧
    (type_of% @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.clocked_kst92_SPP_low_for_GapP) ∧
    (type_of%
      @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.clocked_kst92_LWPP_low_for_PP_and_CEqP) ∧
    (type_of%
      @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.clocked_kst92_SPP_low_for_SPP_and_ParityP)
      ∧
    (type_of% @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.clocked_kst92_inDetP_subset_inPP) ∧
    (type_of% @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.bmKSTGraphBasis) ∧
    (type_of% @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.clocked_kst92_ga_and_coga_in_SPP) ∧
    (type_of% @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.clocked_kst92_gi_in_LWPP) ∧
    (type_of% @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.clocked_kst92_graph_lowness_synthesis)
      :=
  ⟨@PNP.ClockedKST92GapPBasisBase.dropU_eq_drop,
   @PNP.ClockedKST92GapPBasisBase.takeU_eq_take,
   @PNP.ClockedKST92GapPBasisBase.forAllRange_eq_true_iff,
   @PNP.ClockedKST92GapPBasisBase.bitsToNat_natToBin,
   @PNP.ClockedKST92GapPBasisBase.trimBin_eq_natToBin,
   @PNP.ClockedKST92GapPBasisBase.core_unaryDivModU,
   @PNP.ClockedKST92GapPBasisBase.core_unarySqrtW,
   @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.kst92_bmClockedGapPBasis_classes_anti_collapse,
   @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.kst92_bmClockedGapPBasis_not_collapse,
   @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.kst92_bmClockedGapPBasis_target_not_collapse,
   @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.kst92_bmPolyOracle_not_collapse,
   @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.kst92_bmClockedGapPBasis_oracle_not_collapse,
   @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.clocked_kst92_gapPOracle_scaled_in_gapP,
   @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.clocked_kst92_SPP_low_for_GapP,
   @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.clocked_kst92_LWPP_low_for_PP_and_CEqP,
   @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.clocked_kst92_SPP_low_for_SPP_and_ParityP,
   @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.clocked_kst92_inDetP_subset_inPP,
   @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.bmKSTGraphBasis,
   @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.clocked_kst92_ga_and_coga_in_SPP,
   @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.clocked_kst92_gi_in_LWPP,
   @PNP.ClockedKST92GapPBasisAndRefutationRepairCore.clocked_kst92_graph_lowness_synthesis⟩

/-- **Clocked `ParallelKt` & `SNARG` Repair Atlas (`clocked_parallelKt_and_snarg_repair_atlas`):**
Exports length-enforced `ClockedRefutationVerifier`, `ClockedSuccinctRefutationArgument`,
`StackBlock 13 2` compiled `clockedGeneratorSuccinctArg`, `Type 0` succinct-argument equivalences,
unconditional constant-time `unSatWord` impossibility, and two-layer anti-collapse (`M2`). -/
theorem clocked_parallelKt_and_snarg_repair_atlas :
    (type_of%
      @PNP.ClockedParallelKtAndSNARGRepairCore.boundedProofLangClocked_polyBounded_iff_inNP_unSatWord)
      ∧
    (type_of%
      @PNP.ClockedParallelKtAndSNARGRepairCore.boundedProofLangClocked_polyBounded_imp_inNP) ∧
    (type_of% @PNP.ClockedParallelKtAndSNARGRepairCore.ClockedSuccinctRefutationArgument.verify_len_le)
      ∧
    (type_of% @PNP.ClockedParallelKtAndSNARGRepairCore.ClockedSuccinctRefutationArgument.sound) ∧
    (type_of%
      @PNP.ClockedParallelKtAndSNARGRepairCore.ClockedSuccinctRefutationArgument.verify_rejects_overlong)
      ∧
    (type_of% @PNP.ClockedParallelKtAndSNARGRepairCore.clockedGeneratorSuccinctArg_verify_eq) ∧
    (type_of%
      @PNP.ClockedParallelKtAndSNARGRepairCore.clockedGeneratorSuccinctArg_complete_and_succinct) ∧
    (type_of% @PNP.ClockedParallelKtAndSNARGRepairCore.clockedGeneratorSuccinctArg_has_reduction) ∧
    (type_of%
      @PNP.ClockedParallelKtAndSNARGRepairCore.clocked_unprovability_of_lb_yields_sound_argument) ∧
    (type_of%
      @PNP.ClockedParallelKtAndSNARGRepairCore.breaking_clocked_succinct_arguments_yields_provable_lb)
      ∧
    (type_of% @PNP.ClockedParallelKtAndSNARGRepairCore.clocked_succinct_argument_iff_unprovable_lb) ∧
    (type_of%
      @PNP.ClockedParallelKtAndSNARGRepairCore.clocked_succinct_argument_iff_unprovable_lb_unrestricted)
      ∧
    (type_of%
      @PNP.ClockedParallelKtAndSNARGRepairCore.exists_clocked_succinct_argument_iff_unprovable_of_inP)
      ∧
    (type_of% @PNP.ClockedParallelKtAndSNARGRepairCore.not_constant_time_unSatWord) ∧
    (type_of% @PNP.ClockedParallelKtAndSNARGRepairCore.parallelKt_and_snarg_two_layer_anti_collapse) :=
  ⟨@PNP.ClockedParallelKtAndSNARGRepairCore.boundedProofLangClocked_polyBounded_iff_inNP_unSatWord,
   @PNP.ClockedParallelKtAndSNARGRepairCore.boundedProofLangClocked_polyBounded_imp_inNP,
   @PNP.ClockedParallelKtAndSNARGRepairCore.ClockedSuccinctRefutationArgument.verify_len_le,
   @PNP.ClockedParallelKtAndSNARGRepairCore.ClockedSuccinctRefutationArgument.sound,
   @PNP.ClockedParallelKtAndSNARGRepairCore.ClockedSuccinctRefutationArgument.verify_rejects_overlong,
   @PNP.ClockedParallelKtAndSNARGRepairCore.clockedGeneratorSuccinctArg_verify_eq,
   @PNP.ClockedParallelKtAndSNARGRepairCore.clockedGeneratorSuccinctArg_complete_and_succinct,
   @PNP.ClockedParallelKtAndSNARGRepairCore.clockedGeneratorSuccinctArg_has_reduction,
   @PNP.ClockedParallelKtAndSNARGRepairCore.clocked_unprovability_of_lb_yields_sound_argument,
   @PNP.ClockedParallelKtAndSNARGRepairCore.breaking_clocked_succinct_arguments_yields_provable_lb,
   @PNP.ClockedParallelKtAndSNARGRepairCore.clocked_succinct_argument_iff_unprovable_lb,
   @PNP.ClockedParallelKtAndSNARGRepairCore.clocked_succinct_argument_iff_unprovable_lb_unrestricted,
   @PNP.ClockedParallelKtAndSNARGRepairCore.exists_clocked_succinct_argument_iff_unprovable_of_inP,
   @PNP.ClockedParallelKtAndSNARGRepairCore.not_constant_time_unSatWord,
   @PNP.ClockedParallelKtAndSNARGRepairCore.parallelKt_and_snarg_two_layer_anti_collapse⟩

/-- **Clocked `BGH90`, `Pich` / `AKPS`, & `Fu–Li–Liu` Repair Atlas
(`clocked_bgh90_pich_fll23_repair_atlas`):**
Exports bounded-state oracle invariants (`[P2-BGH90-STATE]`), `ClockedInPSpaceCounting` inclusions
and anti-collapse, `[P2-P1-WITLEN]` clocked `#P` verifiers with concrete `#SAT` inhabitedness and
anti-collapse, clocked `Fu–Li–Liu` NP-hardness transfer, and `stage2h_bgh90_pich_fll23_synthesis`. -/
theorem clocked_bgh90_pich_fll23_repair_atlas :
    (type_of%
      @PNP.ClockedBGH90AndPichCountingRepairCore.ClockedBoundedStateOracleProg.runLoop_len_le) ∧
    (type_of%
      @PNP.ClockedBGH90AndPichCountingRepairCore.ClockedBoundedStateOracleProg.invariant_from_init) ∧
    (type_of% @PNP.ClockedBGH90AndPichCountingRepairCore.clockedInPSpaceCounting_implies_legacy) ∧
    (type_of% @PNP.ClockedBGH90AndPichCountingRepairCore.inModKP_subset_clockedInPSpaceCounting) ∧
    (type_of% @PNP.ClockedBGH90AndPichCountingRepairCore.inPP_subset_clockedInPSpaceCounting) ∧
    (type_of% @PNP.ClockedBGH90AndPichCountingRepairCore.clocked_bgh90_counting_classes_in_pspace) ∧
    (type_of% @PNP.ClockedBGH90AndPichCountingRepairCore.exists_not_clockedInPSpaceCounting) ∧
    (type_of%
      @PNP.ClockedBGH90AndPichCountingRepairCore.clocked_ief_superpoly_lb_implies_sharpP_not_in_fppoly)
      ∧
    (type_of%
      @PNP.ClockedBGH90AndPichCountingRepairCore.satClockedCountingVerifier_pos_iff_satWord) ∧
    (type_of% @PNP.ClockedBGH90AndPichCountingRepairCore.exists_not_clockedCountingVerifier) ∧
    (type_of%
      @PNP.ClockedBGH90AndPichCountingRepairCore.clocked_fll23_hardness_two_order_certificate_iff) ∧
    (type_of% @PNP.ClockedBGH90AndPichCountingRepairCore.clocked_fll23_solver_transfers_to_inBM_P)
      ∧
    (type_of% @PNP.ClockedBGH90AndPichCountingRepairCore.stage2h_bgh90_pich_fll23_synthesis) :=
  ⟨@PNP.ClockedBGH90AndPichCountingRepairCore.ClockedBoundedStateOracleProg.runLoop_len_le,
   @PNP.ClockedBGH90AndPichCountingRepairCore.ClockedBoundedStateOracleProg.invariant_from_init,
   @PNP.ClockedBGH90AndPichCountingRepairCore.clockedInPSpaceCounting_implies_legacy,
   @PNP.ClockedBGH90AndPichCountingRepairCore.inModKP_subset_clockedInPSpaceCounting,
   @PNP.ClockedBGH90AndPichCountingRepairCore.inPP_subset_clockedInPSpaceCounting,
   @PNP.ClockedBGH90AndPichCountingRepairCore.clocked_bgh90_counting_classes_in_pspace,
   @PNP.ClockedBGH90AndPichCountingRepairCore.exists_not_clockedInPSpaceCounting,
   @PNP.ClockedBGH90AndPichCountingRepairCore.clocked_ief_superpoly_lb_implies_sharpP_not_in_fppoly,
   @PNP.ClockedBGH90AndPichCountingRepairCore.satClockedCountingVerifier_pos_iff_satWord,
   @PNP.ClockedBGH90AndPichCountingRepairCore.exists_not_clockedCountingVerifier,
   @PNP.ClockedBGH90AndPichCountingRepairCore.clocked_fll23_hardness_two_order_certificate_iff,
   @PNP.ClockedBGH90AndPichCountingRepairCore.clocked_fll23_solver_transfers_to_inBM_P,
   @PNP.ClockedBGH90AndPichCountingRepairCore.stage2h_bgh90_pich_fll23_synthesis⟩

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
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant⟩

/-- **Unified Peano-Free Master Atlas (`stage2h_peano_free_master_atlas`):**
Combines `stage2h_legacy_collapse_ledger_atlas`, `clocked_kst92_repair_atlas`,
`clocked_parallelKt_and_snarg_repair_atlas`, `clocked_bgh90_pich_fll23_repair_atlas`, and
`peano_free_barrier_anchors_atlas` with zero Peano consistency hypotheses. -/
theorem stage2h_peano_free_master_atlas :
    (type_of% @stage2h_legacy_collapse_ledger_atlas) ∧
    (type_of% @clocked_kst92_repair_atlas) ∧
    (type_of% @clocked_parallelKt_and_snarg_repair_atlas) ∧
    (type_of% @clocked_bgh90_pich_fll23_repair_atlas) ∧
    (type_of% @peano_free_barrier_anchors_atlas) :=
  ⟨stage2h_legacy_collapse_ledger_atlas,
   clocked_kst92_repair_atlas,
   clocked_parallelKt_and_snarg_repair_atlas,
   clocked_bgh90_pich_fll23_repair_atlas,
   peano_free_barrier_anchors_atlas⟩

/-! ## Section 2: Strictly Isolated Peano-Conditional Capstone -/

/-- **Strictly Isolated Peano-Conditional Soundness Repair Capstone
(`stage2h_soundness_repair_capstone`):**
The **sole** declaration in this module assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting
`stage2h_peano_free_master_atlas` with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`Incompleteness.classical_existence_without_certified_instance`. -/
theorem stage2h_soundness_repair_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @stage2h_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) ∧
    (type_of% @PNP.Incompleteness.classical_existence_without_certified_instance) :=
  ⟨stage2h_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis,
   @PNP.Incompleteness.classical_existence_without_certified_instance⟩

end PNP.ClockedClassSoundnessRepairStage2hAtlas
