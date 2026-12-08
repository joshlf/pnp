/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ParallelCryptoAndKTComplexityCore
import PNP.KTParallelOneWayFunctionTheorem
import PNP.MetaComplexityRelativizationOracleCore
import PNP.ParallelKtAndWeakProofBarrier
import PNP.AHK17OracleCircuitAndMCSPCore
import PNP.UniversalMachineNKt
import PNP.HiraharaNonBlackBoxGapKt
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Parallel Cryptography, `KT`-Complexity, and Relativization Barriers for Meta-Complexity

This atlas unifies the four-module formalization of two foundational papers by Hanlin Ren and
Rahul Santhanam on meta-complexity, parallel cryptography, and relativization barriers, verified in
Lean 4 against only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Hanlin Ren and Rahul Santhanam, *"Hardness of `KT` Characterizes Parallel Cryptography"*,
   *CCC 2021*, LIPIcs 200, pp. 35:1–35:58, `doi:10.4230/LIPIcs.CCC.2021.35`.
2. Hanlin Ren and Rahul Santhanam, *"A Relativization Perspective on Meta-Complexity"*,
   *STACS 2022*, LIPIcs 219, pp. 54:1–54:13, `doi:10.4230/LIPIcs.STACS.2022.54`.

## Architecture

1. `PNP.ParallelCryptoAndKTComplexityCore`:
   - `CMD`, `DCMD`, and `PCMD` over `ZMod 2`: exact `L * M(x) * R(v)` randomization bijection
     (`cmdRandomize_bijective_fiber`, `cmd_balanced`), explicit `5`-local `PCMD` preimage bijection
     (`pcmd_correct`, `pcmd_five_local`, `pcmd_uniform_preimage_bijection`, `dcmd_balanced`), and
     concrete `n = 2, 3` witnesses (`cmd_dcmd_concrete_n2`, `cmd_concrete_n3`).
   - Exact algebraic `⊕L`-completeness of `CMD`: strictly upper-triangular parity DAG path count
     (`parityDAG_pathCount_eq_cmdEval`) and clocked parity branching programs
     (`clockedParityBP_eq_cmdEval`).
   - Random-access `KT` vs. Levin `Kt` complexity (`RAMUniversalMachine`, `HasKTBound`,
     `HasLevinKtBound`, `HasNC1KtBound`, `HasLogSpaceKtBound`, `k_counting_bound`,
     `kt_counting_bound`, `kt_typical_time_bound`, `kt_vs_levin_kt_exponential_gap`).
2. `PNP.KTParallelOneWayFunctionTheorem`:
   - `PCMD` block lifting from `⊕L` to `DLOGTIME`-uniform `NC⁰₅`: exact pushforward uniformity
     (`pcmdBlock_uniform_pushforward`), exact distinguisher preservation
     (`pcmdBlock_distinguisher_exact_reduction`), exact Shannon entropy fiber identity
     (`shannonEntropy_fiber_product`, `pcmdBlock_shannon_entropy_exact`), and exact OWF inversion
     reduction (`pcmdBlock_owf_inverter_reduction`).
   - Search-`KT` to weak OWF (`ktWeakOWF_almost_dominates_uniform`,
     `search_kt_hard_implies_ktWeakOWF_hard`), conditional entropy-preserving PRG to `GapKT`
     distinguisher (`good_set_prob_lower_bound`, `kt_approx_uniform_accept_prob`,
     `kt_approx_prg_accept_prob`, `dlogtime_condEPPRG_kt_distinguisher_gap`), and the complete 8-way
     parallel-cryptography ↔ `KT` equivalence (`rs21_eight_way_parallel_crypto_kt_equivalence`,
     `parallelCryptoEightWayContext_nonvacuous`).
   - Zero-error average-case (`AvgZPP`) one-sided mapping reductions
     (`oneSidedMapping_preserves_avgZPP`, `pcmd_one_sided_reduction_theorem`,
     `rs21_zero_error_meta_complexity_robustness`), `MCSP` exponential OWF domination
     (`mcsp_stack_program_owf_domination`), and Levin `Kt` typical-time bound
     (`levin_kt_typical_time_bound`).
3. `PNP.MetaComplexityRelativizationOracleCore`:
   - Iterated `MCSP` (`itrMCSP`), Footnote 2 exact padding invariance
     (`hasOracleCircuit_dupTT_iff`), query-length locality (`hasOracleCircuit_oracle_agree_lt`),
     low-size prefix invariance (`itrOracle_agree_lt_of_base_agree`,
     `itrMCSP_determined_by_prefix`), planting monotonicity (`itrMCSP_planted_true`), and
     diagonalization stage extension with `2^{n/2}` vs. `2^{n/4}` gap
     (`itrMCSP_diagonalization_stage_extension`, `mcsp_half_vs_quarter_threshold_gap`).
   - Intermediate-tape `Kt̃` `(2 + o(1))`-approximation sandwich (`ktTilde_two_approx_levin_kt`),
     exact stage-by-stage fixed-point oracle (`ktStage_sim_eq_fixedPoint`,
     `ktTilde_eq_fixedPointOracle`), and `Cheat` oracle `EXP = ZPP` empty-slot probability
     (`cheat_oracle_zpp_hit_probability`).
   - Verification oracle `V_f` succinctness (`verifOracle_embedded_succinct`), heavy-query bound
     (`heavy_query_card_bound`, following Wee *TCC 2006*, `doi:10.1007/11681878_22`), auxiliary-input
     OWF inversion (`vf_oracle_inverts_aux_owf`), and natural-proofs collapse
     (`vf_oracle_no_natural_proofs`, `vf_oracle_useful_density_collapse`).
   - Robust `GapMINKT` oracle barriers: `k`-flip and `1`-flip midpoint hiding
     (`gapminkt_multi_flip_consistent_oracle`, `gapminkt_single_flip_consistent_oracle`),
     `coNP`-Turing reduction barrier (`robust_conp_turing_gapminkt_barrier`), and robust
     verification-oracle circuit compression bounds (`robust_ppoly_gapminkt_func_barrier`,
     `robust_ppoly_gapminkt_perm_barrier`).
4. `PNP.RenSanthanamMetaComplexityBarrierAtlas` (this module):
   - Zero direct `import Mathlib.*` lines.
   - Packages the complete theorem suite into `RenSanthanamMetaComplexityPackage`, proves concrete
     cross-module bridges (`ren_santhanam_mcsp_padding_and_shannon_bridge`,
     `ren_santhanam_cmd_mcsp_concrete_instantiation`), bridges to
     `PNP.ParallelKtAndWeakProofBarrier`, `PNP.AHK17OracleCircuitAndMCSPCore`
     (`doi:10.1007/s00037-016-0124-0`), `PNP.UniversalMachineNKt`, `PNP.HiraharaNonBlackBoxGapKt`,
     and the four Peano-free complexity barriers (`ren_santhanam_published_bridges`), and isolates
     the sole `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` dependency in the
     standalone capstone `ren_santhanam_meta_complexity_peano_capstone`.
-/

set_option autoImplicit false

namespace PNP.RenSanthanamMetaComplexityBarrierAtlas

open PNP.ParallelCryptoAndKTComplexityCore
open PNP.KTParallelOneWayFunctionTheorem
open PNP.MetaComplexityRelativizationOracleCore

/-- Master theorem bundle for Hanlin Ren and Rahul Santhanam's parallel cryptography ↔ `KT`
characterization (*CCC 2021*, `doi:10.4230/LIPIcs.CCC.2021.35`) and relativization barriers for
meta-complexity (*STACS 2022*, `doi:10.4230/LIPIcs.STACS.2022.54`). -/
structure RenSanthanamMetaComplexityPackage : Prop where
  -- M1 Section 1: `CMD`, `DCMD`, and `5`-local `PCMD` bijections & balancedness.
  cmd_balanced_thm : type_of% @cmd_balanced
  cmd_randomize_bijection : type_of% @cmdRandomize_bijective_fiber
  pcmd_correct_thm : type_of% @pcmd_correct
  pcmd_five_local_thm : type_of% @pcmd_five_local
  pcmd_preimage_bijection : type_of% @pcmd_uniform_preimage_bijection
  dcmd_balanced_thm : type_of% @dcmd_balanced
  cmd_dcmd_n2_witness : type_of% @cmd_dcmd_concrete_n2
  cmd_n3_witness : type_of% @cmd_concrete_n3
  -- M1 Section 2: `⊕L`-completeness of `CMD` via parity DAGs and clocked parity BPs.
  parity_dag_cmd_eq : type_of% @parityDAG_pathCount_eq_cmdEval
  clocked_bp_cmd_eq : type_of% @clockedParityBP_eq_cmdEval
  -- M1 Section 3: Random-access `KT` vs. Levin `Kt` counting and typical-time bounds.
  k_counting : type_of% @k_counting_bound
  kt_counting : type_of% @kt_counting_bound
  kt_typical_time : type_of% @kt_typical_time_bound
  kt_levin_gap : type_of% @kt_vs_levin_kt_exponential_gap
  -- M2 Section 1: `PCMD` block lifting (`⊕L` -> `DLOGTIME`-uniform `NC⁰₅`).
  shannon_fiber_product : type_of% @shannonEntropy_fiber_product.{0, 0, 0, 0}
  pcmd_block_uniform : type_of% @pcmdBlock_uniform_pushforward
  pcmd_block_distinguisher : type_of% @pcmdBlock_distinguisher_exact_reduction.{0}
  pcmd_block_shannon_entropy : type_of% @pcmdBlock_shannon_entropy_exact.{0}
  pcmd_block_owf_inverter : type_of% @pcmdBlock_owf_inverter_reduction.{0}
  -- M2 Sections 2–4: Search-`KT` weak OWF, `GapKT` distinguisher, & 8-way equivalence.
  kt_weak_owf_domination : type_of% @ktWeakOWF_almost_dominates_uniform
  search_kt_weak_owf : type_of% @search_kt_hard_implies_ktWeakOWF_hard.{0}
  good_set_prob_bound : type_of% @good_set_prob_lower_bound.{0, 0}
  kt_approx_uniform_prob : type_of% @kt_approx_uniform_accept_prob.{0}
  kt_approx_prg_prob : type_of% @kt_approx_prg_accept_prob.{0, 0}
  dlogtime_prg_kt_gap : type_of% @dlogtime_condEPPRG_kt_distinguisher_gap.{0, 0}
  eight_way_equivalence : type_of% @rs21_eight_way_parallel_crypto_kt_equivalence
  eight_way_nonvacuous : type_of% @parallelCryptoEightWayContext_nonvacuous
  -- M2 Section 5: Zero-error `AvgZPP` robustness, `MCSP` exp-OWF, & Levin `Kt` typical time.
  one_sided_avg_zpp : type_of% @oneSidedMapping_preserves_avgZPP.{0, 0, 0, 0}
  pcmd_one_sided_red : type_of% @pcmd_one_sided_reduction_theorem
  zero_error_robustness : type_of% @rs21_zero_error_meta_complexity_robustness
  mcsp_exp_owf_dom : type_of% @mcsp_stack_program_owf_domination
  levin_kt_typical_time : type_of% @levin_kt_typical_time_bound
  -- M3 Section 1: `itrMCSP`, Footnote 2 padding, prefix invariance, & `MCSP` non-robustness.
  dup_tt_padding_iff : type_of% @hasOracleCircuit_dupTT_iff
  oracle_circuit_agree_lt : type_of% @hasOracleCircuit_oracle_agree_lt
  itr_oracle_agree_lt : type_of% @itrOracle_agree_lt_of_base_agree
  itr_mcsp_prefix_invariance : type_of% @itrMCSP_determined_by_prefix
  itr_mcsp_planting : type_of% @itrMCSP_planted_true
  itr_mcsp_diag_stage : type_of% @itrMCSP_diagonalization_stage_extension
  mcsp_half_quarter_gap : type_of% @mcsp_half_vs_quarter_threshold_gap
  -- M3 Section 2: Intermediate-tape `Kt̃` fixed point & `EXP = ZPP` `Cheat` oracle.
  kt_tilde_two_approx : type_of% @ktTilde_two_approx_levin_kt
  kt_stage_sim_fixed_point : type_of% @ktStage_sim_eq_fixedPoint
  kt_tilde_fixed_point : type_of% @ktTilde_eq_fixedPointOracle
  cheat_oracle_zpp_hit : type_of% @cheat_oracle_zpp_hit_probability
  -- M3 Section 3: Verification oracle `V_f` (no aux-input OWFs, no natural proofs).
  vf_embedded_succinct : type_of% @verifOracle_embedded_succinct
  vf_heavy_query_card : type_of% @heavy_query_card_bound.{0, 0}
  vf_inverts_aux_owf : type_of% @vf_oracle_inverts_aux_owf.{0, 0}
  vf_no_natural_proofs : type_of% @vf_oracle_no_natural_proofs
  vf_useful_density_collapse : type_of% @vf_oracle_useful_density_collapse
  -- M3 Section 4: Robust `GapMINKT` oracle barriers (`coNP`-Turing & `P/poly`).
  gapminkt_multi_flip_hide : type_of% @gapminkt_multi_flip_consistent_oracle
  gapminkt_single_flip_hide : type_of% @gapminkt_single_flip_consistent_oracle
  robust_conp_turing_barrier : type_of% @robust_conp_turing_gapminkt_barrier.{0}
  robust_ppoly_func_barrier : type_of% @robust_ppoly_gapminkt_func_barrier
  robust_ppoly_perm_barrier : type_of% @robust_ppoly_gapminkt_perm_barrier

/-- **Grand Atlas:** Every theorem in `RenSanthanamMetaComplexityPackage` holds unconditionally
against only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem ren_santhanam_meta_complexity_grand_atlas : RenSanthanamMetaComplexityPackage where
  cmd_balanced_thm := @cmd_balanced
  cmd_randomize_bijection := @cmdRandomize_bijective_fiber
  pcmd_correct_thm := @pcmd_correct
  pcmd_five_local_thm := @pcmd_five_local
  pcmd_preimage_bijection := @pcmd_uniform_preimage_bijection
  dcmd_balanced_thm := @dcmd_balanced
  cmd_dcmd_n2_witness := @cmd_dcmd_concrete_n2
  cmd_n3_witness := @cmd_concrete_n3
  parity_dag_cmd_eq := @parityDAG_pathCount_eq_cmdEval
  clocked_bp_cmd_eq := @clockedParityBP_eq_cmdEval
  k_counting := @k_counting_bound
  kt_counting := @kt_counting_bound
  kt_typical_time := @kt_typical_time_bound
  kt_levin_gap := @kt_vs_levin_kt_exponential_gap
  shannon_fiber_product := @shannonEntropy_fiber_product.{0, 0, 0, 0}
  pcmd_block_uniform := @pcmdBlock_uniform_pushforward
  pcmd_block_distinguisher := @pcmdBlock_distinguisher_exact_reduction.{0}
  pcmd_block_shannon_entropy := @pcmdBlock_shannon_entropy_exact.{0}
  pcmd_block_owf_inverter := @pcmdBlock_owf_inverter_reduction.{0}
  kt_weak_owf_domination := @ktWeakOWF_almost_dominates_uniform
  search_kt_weak_owf := @search_kt_hard_implies_ktWeakOWF_hard.{0}
  good_set_prob_bound := @good_set_prob_lower_bound.{0, 0}
  kt_approx_uniform_prob := @kt_approx_uniform_accept_prob.{0}
  kt_approx_prg_prob := @kt_approx_prg_accept_prob.{0, 0}
  dlogtime_prg_kt_gap := @dlogtime_condEPPRG_kt_distinguisher_gap.{0, 0}
  eight_way_equivalence := @rs21_eight_way_parallel_crypto_kt_equivalence
  eight_way_nonvacuous := @parallelCryptoEightWayContext_nonvacuous
  one_sided_avg_zpp := @oneSidedMapping_preserves_avgZPP.{0, 0, 0, 0}
  pcmd_one_sided_red := @pcmd_one_sided_reduction_theorem
  zero_error_robustness := @rs21_zero_error_meta_complexity_robustness
  mcsp_exp_owf_dom := @mcsp_stack_program_owf_domination
  levin_kt_typical_time := @levin_kt_typical_time_bound
  dup_tt_padding_iff := @hasOracleCircuit_dupTT_iff
  oracle_circuit_agree_lt := @hasOracleCircuit_oracle_agree_lt
  itr_oracle_agree_lt := @itrOracle_agree_lt_of_base_agree
  itr_mcsp_prefix_invariance := @itrMCSP_determined_by_prefix
  itr_mcsp_planting := @itrMCSP_planted_true
  itr_mcsp_diag_stage := @itrMCSP_diagonalization_stage_extension
  mcsp_half_quarter_gap := @mcsp_half_vs_quarter_threshold_gap
  kt_tilde_two_approx := @ktTilde_two_approx_levin_kt
  kt_stage_sim_fixed_point := @ktStage_sim_eq_fixedPoint
  kt_tilde_fixed_point := @ktTilde_eq_fixedPointOracle
  cheat_oracle_zpp_hit := @cheat_oracle_zpp_hit_probability
  vf_embedded_succinct := @verifOracle_embedded_succinct
  vf_heavy_query_card := @heavy_query_card_bound.{0, 0}
  vf_inverts_aux_owf := @vf_oracle_inverts_aux_owf.{0, 0}
  vf_no_natural_proofs := @vf_oracle_no_natural_proofs
  vf_useful_density_collapse := @vf_oracle_useful_density_collapse
  gapminkt_multi_flip_hide := @gapminkt_multi_flip_consistent_oracle
  gapminkt_single_flip_hide := @gapminkt_single_flip_consistent_oracle
  robust_conp_turing_barrier := @robust_conp_turing_gapminkt_barrier.{0}
  robust_ppoly_func_barrier := @robust_ppoly_gapminkt_func_barrier
  robust_ppoly_perm_barrier := @robust_ppoly_gapminkt_perm_barrier

/-- **Cross-Module Padding and Shannon Bridge:** Combines Footnote 2 exact padding invariance
(`hasOracleCircuit_dupTT_iff`) with the oracle Shannon lower bound
(`mcsp_half_vs_quarter_threshold_gap`, via `PNP.AHK17OracleCircuitAndMCSPCore`): for every oracle
`A` and every `m ≥ 16`, there exists an `m`-variable Boolean function `f` whose duplicated
`(2 * m)`-variable truth table `dupTT m f` escapes all `A`-oracle circuits of size `≤ 2 ^ (m / 4)`,
strictly below the `2 ^ (m / 2)` threshold. -/
theorem ren_santhanam_mcsp_padding_and_shannon_bridge
    (A : PNP.AHK17OracleCircuitAndMCSPCore.Oracle) (m : Nat) (hm : 16 ≤ m) :
    2 ^ (m / 4) < 2 ^ (m / 2) ∧
    ∃ f : (Fin m → Bool) → Bool,
      ¬ PNP.AHK17OracleCircuitAndMCSPCore.HasOracleCircuit A m f (2 ^ (m / 4)) ∧
      ¬ PNP.AHK17OracleCircuitAndMCSPCore.HasOracleCircuit A (2 * m) (dupTT m f) (2 ^ (m / 4)) := by
  obtain ⟨hlt, T, hTlen, hno⟩ := mcsp_half_vs_quarter_threshold_gap A m hm
  refine ⟨hlt, PNP.AHK17OracleCircuitAndMCSPCore.decodeTT m T, ?_, ?_⟩
  · intro hc
    exact hno ⟨hTlen, hc⟩
  · intro hc2
    exact hno ⟨hTlen, (hasOracleCircuit_dupTT_iff A m (2 ^ (m / 4)) _).mp hc2⟩

/-- **Concrete Cross-Module Instantiation:** Exhibits concrete balanced `CMD`/`DCMD` witnesses at
`n = 2, 3`, non-vacuity of the 8-way parallel-cryptography ↔ `KT` context, and an explicit
`m = 16` threshold separation (`16 < 256`) with a hard duplicated truth table for any oracle `A`. -/
theorem ren_santhanam_cmd_mcsp_concrete_instantiation
    (A : PNP.AHK17OracleCircuitAndMCSPCore.Oracle) :
    ((Finset.univ.filter (fun x : UpperIdx 2 → ZMod 2 => cmdEval 2 x = 1)).card = 4 ∧
      (Finset.univ.filter (fun y : UpperIdx 2 → Fin (2 ^ 2) → ZMod 2 => dcmdEval 2 y = 1)).card =
        2048 ∧
      (Finset.univ.filter (fun x : UpperIdx 3 → ZMod 2 => cmdEval 3 x = 1)).card = 32) ∧
    ((∃ ctx : ParallelCryptoEightWayContext, ctx.oplusLOWF ∧ ctx.approxKTHard) ∧
      (∃ ctx : ParallelCryptoEightWayContext, ¬ ctx.oplusLOWF ∧ ¬ ctx.approxKTHard)) ∧
    (∃ f : (Fin 16 → Bool) → Bool,
      ¬ PNP.AHK17OracleCircuitAndMCSPCore.HasOracleCircuit A 32 (dupTT 16 f) 16) := by
  obtain ⟨_, f, _, hno⟩ := ren_santhanam_mcsp_padding_and_shannon_bridge A 16 (Nat.le_refl 16)
  refine ⟨⟨cmd_dcmd_concrete_n2.1, cmd_dcmd_concrete_n2.2, cmd_concrete_n3.1⟩,
    parallelCryptoEightWayContext_nonvacuous, ⟨f, hno⟩⟩

/-- **Published Cross-Module & Peano-Free Complexity Barrier Bridges:** Connects
`RenSanthanamMetaComplexityPackage` with circuit-class parallel Kolmogorov complexity and
natural-proof equivalences (`PNP.ParallelKtAndWeakProofBarrier`), oracle `MCSP` Shannon bounds
(`PNP.AHK17OracleCircuitAndMCSPCore`), universal-machine `bmKt` incompressibility
(`PNP.UniversalMachineNKt`), non-black-box `GapKt` average-case solvers
(`PNP.HiraharaNonBlackBoxGapKt`), and the four Peano-free complexity-theoretic barriers
(relativization and algebrization, Razborov–Rudich natural proofs, `VTC⁰` circuit lower-bound
unprovability, and the `V⁰`/`VTC⁰`/`VNC¹` witnessing contrast). -/
theorem ren_santhanam_published_bridges :
    RenSanthanamMetaComplexityPackage ∧
    type_of% @PNP.ParallelKtAndWeakProofBarrier.natural_property_iff_kp_gap_approximator ∧
    type_of% @PNP.ParallelKtAndWeakProofBarrier.k12_parallel_kt_and_weak_proof_barrier_synthesis ∧
    type_of% @PNP.AHK17OracleCircuitAndMCSPCore.ahk17_oracle_shannon_lower_bound ∧
    type_of% @PNP.UniversalMachineNKt.exists_bmKt_incompressible_word ∧
    type_of% @PNP.HiraharaNonBlackBoxGapKt.inAvgP_bmKt_implies_gapBMKtSolver ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast :=
  ⟨ren_santhanam_meta_complexity_grand_atlas,
    @PNP.ParallelKtAndWeakProofBarrier.natural_property_iff_kp_gap_approximator,
    @PNP.ParallelKtAndWeakProofBarrier.k12_parallel_kt_and_weak_proof_barrier_synthesis,
    @PNP.AHK17OracleCircuitAndMCSPCore.ahk17_oracle_shannon_lower_bound,
    @PNP.UniversalMachineNKt.exists_bmKt_incompressible_word,
    @PNP.HiraharaNonBlackBoxGapKt.inAvgP_bmKt_implies_gapBMKtSolver,
    @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
    @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
    @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast⟩

/-- **Standalone Peano-Consistent Capstone:** Isolates the sole
`FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano` dependency outside
`RenSanthanamMetaComplexityPackage`, connecting the Ren–Santhanam meta-complexity suite with the
four-barrier and escape-route synthesis (`PNP.GrandBarrierSynthesis`) and the non-extensional
three-barrier counterexample (`PNP.AlgebrizationBarrier`). -/
theorem ren_santhanam_meta_complexity_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    RenSanthanamMetaComplexityPackage ∧
      type_of% PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis ∧
      type_of% PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample :=
  ⟨ren_santhanam_meta_complexity_grand_atlas,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample⟩

end PNP.RenSanthanamMetaComplexityBarrierAtlas
