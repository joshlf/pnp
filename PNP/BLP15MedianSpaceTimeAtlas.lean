/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BLP15RoundElimCorrelatedSamplingCore
import PNP.BLP15MedianBitCommLowerBoundCore
import PNP.BLP15ObliviousMedianTradeoffTheorem
import PNP.BFPRT73MedianOfMediansCore
import PNP.Dinur23RandomQueryBPLowerBounds
import PNP.UniformRefutersUnconditionalIS12Atlas
import PNP.GrandBarrierSynthesis

/-!
# Grand Atlas: BLP15 Oblivious Median Time–Space Trade-Offs, NROBP Separation, & ROBP Lower Bounds

This zero-direct-Mathlib synthesis module integrates the complete BLP15 formalization
(Paul Beame, Vincent Liew, and Mihai Pătraşcu, *Finding the Median (Obliviously) with Bounded
Space*, *ICALP 2015*, LNCS 9134, `https://doi.org/10.1007/978-3-662-47672-7_9`,
`https://arxiv.org/abs/1505.00090`, Section 4.4) with the repository's round-elimination,
branching-program, linear-time selection, and barrier synthesis infrastructure:

1. **Correlated Sampling & Multi-Round Elimination (`PNP.BLP15RoundElimCorrelatedSamplingCore`):**
   - `RoundCommProtocol` and public-coin `RandRoundCommProtocol` with exact Yao minimax
     (`roundComm_yao_minimax`);
   - Discrete Pinsker–KL mutual-information bound (`proposition11_pinsker_cond_tv_sq_le`),
     Holenstein-style dartboard correlated-sampling coupling (`dartSampler_coupling_expect_le`)
     with strict-slack witness (`dartboard_strict_slack_example`), and Appendix A chain-rule
     average-TV bound (`appendixA_mw_info_chain`, `appendixA_expected_tv_le_sqrt`);
   - Full Alice-first and Bob-first `Lemma 1` round elimination (`lemma1_round_elim_alice`,
     `lemma1_round_elim_bob`).

2. **Core–Shell Communication Lower Bound (`PNP.BLP15MedianBitCommLowerBoundCore`):**
   - Exact order-statistic and `MedianBit(n)` semantics (`orderStatVal_eq_iff`, `medianBit_perm`,
     `medianVal_core_shell`), hypergeometric prefix concentration (`hypergeom_prefix_tail_le`),
     binomial middle-ratio cutoff (`choose_middle_ratio_blp15_cutoff`), and random-partition
     niceness (`prob_random_partition_nice_ge`);
   - Alice-first and Bob-first core–shell message elimination (`lemma3_coreShell_alice`,
     `lemma3_coreShell_bob`) and `Theorem 2` deterministic, exact-distinct, public-coin randomized,
     and double-logarithmic round lower bounds (`theorem2_det_tower_bound`,
     `theorem2_exact_distinct_tower_bound`, `theorem2_rand_tower_bound`,
     `theorem2_double_log_bound`).

3. **Oblivious BP Trade-Offs, `O(n^4)` NROBP, & Non-Oblivious ROBP Lower Bound
   (`PNP.BLP15ObliviousMedianTradeoffTheorem`):**
   - `ObliviousDPBP` with faithful bridges to `PNP.Ajtai05BooleanBPCore.BoolBP`
     (`toAjtaiBoolBP_eval`) and `PNP.YZ24NOERandomizedOBPCore.ObliviousMultiOutBP`
     (`toYZ24ObliviousBP_eval`), plus the exact `T ≥ n` time floor (`obliviousDPBP_time_ge_n`);
   - `Proposition 4` segment coloring (`proposition4_segment_coloring`) and `Lemma 5` even-`N`
     reduction (`lemma5EvenN_spec`, `lemma5_bp_to_roundComm`) with the explicit `(n, k) = (14, 1)`
     odd-ceiling refutation (`lemma5_printedN_odd_refutation_14_1`);
   - `Theorem 6` exponential-tower and real-power space lower bounds
     (`theorem6_oblivious_bp_tower_bound`, `theorem6_size_lower_bound`) and `Corollary 7`
     `T = Ω(n log log_S n)` and super-polynomial fixed-pass lower bounds
     (`corollary7_time_loglog_bound`, `corollary7_superpoly_of_fixed_k`);
   - `Lemma 8` explicit saturated `O(n^4)` NROBP and co-NROBP (`medianBitNROBP_spec`) valid on
     all inputs including duplicates, plus the all-ones counterexample
     (`lemma8_literal_bound_refutation_all_ones`);
   - `Lemma 9` path-union non-oblivious ROBP compiler (`lemma9_nonoblivious_to_oblivious`) with the
     4-node path-intersection collision witness (`lemma9_path_intersection_refutation`), yielding
     `Corollary 10` (`corollary10_nonoblivious_robp_exp_lb`, `2^{n^{Ω(1)}}`);
   - Clocked `Type 0` `InBM_P` verifiers (`lemma5EvenCheckW_in_BM_P`, `lemma5EvenCheckW_iff`,
     `lemma8SatStepCheckW_in_BM_P`, `lemma8SatStepCheckW_iff`).

4. **Cross-Paper Integration & Isolated Peano Capstone:**
   - Unites BLP15 with `MNSW98` (`mnsw_round_elimination_joint_prefix_alice`,
     `mnsw_round_elimination_joint_block_bob`), `RandomizedQueryAndCommCore`
     (`detComm_dist_rectPartition_err`), `YZ24` (`noe_randomized_upper_bound`,
     `noe_randomized_upper_bound_square`), `BFPRT73` (`bfprtTree_depth_le`,
     `bfprtTree_selectsKth`, `bfprt_abstract_linear_contraction`), `Dinur23`
     (`dinur23_classical_and_bounded_arith_barriers`), and `four_barriers_peano_free_fence`,
     culminating in a single isolated `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     capstone declaration.

## Scope & Citations

- **Primary source:** P. Beame, V. Liew, and M. Pătraşcu, *Finding the Median (Obliviously) with
  Bounded Space*, ICALP 2015, LNCS 9134, `https://doi.org/10.1007/978-3-662-47672-7_9`,
  `https://arxiv.org/abs/1505.00090`.
- **Related sources:** P. B. Miltersen, N. Nisan, S. Safra, and A. Wigderson (*JCSS* 1998,
  `https://doi.org/10.1006/jcss.1998.1577`); M. Blum, R. W. Floyd, V. Pratt, R. L. Rivest, and
  R. E. Tarjan (*JCSS* 1973, `https://doi.org/10.1016/s0022-0000(73)80033-9`); T. Holenstein
  (*Theory of Computing* 2009).
- **Scope fence:** All lower and upper bounds in this atlas pertain strictly to the formalized
  communication, branching-program, comparison-tree, and clocked `BinaryMachine` models.
  Unrelativized `P` versus `NP` and classical `PA`/`S¹₂` circuit-lower-bound provability remain
  completely open and neutral.
-/

set_option autoImplicit false

namespace PNP.BLP15MedianSpaceTimeAtlas

open PNP.BLP15RoundElimCorrelatedSamplingCore
  (roundComm_yao_minimax proposition11_pinsker_cond_tv_sq_le dartSampler_coupling_expect_le
    dartboard_strict_slack_example appendixA_mw_info_chain appendixA_expected_tv_le_sqrt
    lemma1_round_elim_alice lemma1_round_elim_bob)
open PNP.BLP15MedianBitCommLowerBoundCore
  (orderStatVal orderStatVal_eq_iff orderStatVal_perm medianVal medianBit medianBit_perm
    medianVal_core_shell hypergeom_prefix_tail_le choose_middle_ratio_blp15_cutoff
    prob_random_partition_nice_ge lemma3_coreShell_alice lemma3_coreShell_bob
    theorem2_det_tower_bound theorem2_exact_distinct_tower_bound theorem2_rand_tower_bound
    theorem2_double_log_bound)
open PNP.BLP15ObliviousMedianTradeoffTheorem
  (toAjtaiBoolBP_eval toYZ24ObliviousBP_eval obliviousDPBP_time_ge_n
    lemma5_printedN_odd_refutation_14_1 lemma5EvenN_spec proposition4_segment_coloring
    lemma5_bp_to_roundComm theorem6_oblivious_bp_tower_bound theorem6_size_lower_bound
    corollary7_time_loglog_bound corollary7_superpoly_of_fixed_k
    lemma8_literal_bound_refutation_all_ones medianBitNROBP_spec
    lemma9_path_intersection_refutation lemma9_nonoblivious_to_oblivious
    corollary10_nonoblivious_robp_exp_lb lemma5EvenCheckW_in_BM_P lemma5EvenCheckW_iff
    lemma8SatStepCheckW_in_BM_P lemma8SatStepCheckW_iff)
open PNP.MNSW98RoundEliminationCore
  (mnsw_round_elimination_joint_prefix_alice mnsw_round_elimination_joint_block_bob)
open PNP.RandomizedQueryAndCommCore (detComm_dist_rectPartition_err)
open PNP.YZ24NOERandomizedOBPCore
  (noe_randomized_upper_bound noe_randomized_upper_bound_square)
open PNP.BFPRT73MedianOfMediansCore
  (bfprtTree_depth_le bfprtTree_selectsKth bfprt_abstract_linear_contraction)
open PNP.Dinur23RandomQueryBPLowerBounds (dinur23_classical_and_bounded_arith_barriers)
open PNP.UniformRefutersUnconditionalIS12Atlas (four_barriers_peano_free_fence)

/-! ## Section 1: Executable `decide` Sanity Witnesses & Edge-Case Refutations -/

/-- Exact kernel `decide` witness verifying `medianVal` and `medianBit` on concrete length-4 inputs
`[0, 2, 4, 6]` (median `2`, bit `false`) and `[0, 3, 5, 6]` (median `3`, bit `true`). -/
theorem medianBit_concrete_n4_witness :
    let x0 : Fin 4 → Fin 8 := ![⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩]
    let x1 : Fin 4 → Fin 8 := ![⟨0, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]
    medianVal 4 x0 = 2 ∧ medianBit 4 x0 = false ∧
    medianVal 4 x1 = 3 ∧ medianBit 4 x1 = true := by
  decide

/-- Re-exported strict-slack dartboard correlated-sampling witness showing why BLP15's dartboard
coupling gives `1 - 1 / (1 + TV) = 2 / 3 < 1 = 2 * TV` on disjoint supports. -/
theorem blp15_dartboard_slack_witness : type_of% @dartboard_strict_slack_example :=
  dartboard_strict_slack_example

/-- Re-exported `(n, k) = (14, 1)` refutation showing `blp15PrintedN 14 1 = 3` (odd) while the
repaired even bound satisfies `lemma5EvenN 14 1 = 4` (even). -/
theorem blp15_lemma5_odd_refutation_witness : type_of% @lemma5_printedN_odd_refutation_14_1 :=
  lemma5_printedN_odd_refutation_14_1

/-- Re-exported all-ones duplicate refutation (`n = 4`, `(1, 1, 1, 1)`) motivating the saturated
equality counter in `Lemma 8`. -/
theorem blp15_lemma8_all_ones_witness : type_of% @lemma8_literal_bound_refutation_all_ones :=
  lemma8_literal_bound_refutation_all_ones

/-- Re-exported 4-node path-intersection collision refutation motivating path-union `I_v` in
`Lemma 9`. -/
theorem blp15_lemma9_collision_witness : type_of% @lemma9_path_intersection_refutation :=
  lemma9_path_intersection_refutation

/-! ## Section 2: Unified Peano-Free BLP15 Median Time–Space Atlas -/

/-- **Unified Peano-Free BLP15 Median Space–Time Package:**
Bundles `Lemma 1`, `Theorem 2`, `Lemma 3`, `Proposition 4`, `Lemma 5`, `Theorem 6`, `Corollary 7`,
`Lemma 8`, `Lemma 9`, `Corollary 10`, `Ajtai05`/`YZ24` BP bridges, `Type 0` clocked `InBM_P`
verifiers, and cross-paper links to `MNSW98`, `RandomizedQueryAndCommCore`, `YZ24`, `BFPRT73`,
`Dinur23`, and the Peano-free classical four-barrier fence. -/
structure BLP15MedianSpaceTimePackage : Prop where
  -- Correlated sampling, Appendix A mutual-information chain rule, and Lemma 1 round elimination.
  yao_minimax : type_of% @roundComm_yao_minimax
  prop11_pinsker : type_of% @proposition11_pinsker_cond_tv_sq_le
  dartboard_coupling : type_of% @dartSampler_coupling_expect_le
  dartboard_strict_slack : type_of% @dartboard_strict_slack_example
  appendixA_info_chain : type_of% @appendixA_mw_info_chain
  appendixA_tv_sqrt : type_of% @appendixA_expected_tv_le_sqrt
  lemma1_alice : type_of% @lemma1_round_elim_alice
  lemma1_bob : type_of% @lemma1_round_elim_bob
  -- Core–shell combinatorics, Lemma 3 message elimination, and Theorem 2 communication lower bounds.
  order_stat_spec : type_of% @orderStatVal_eq_iff
  median_perm_invariance : type_of% @medianBit_perm
  median_core_shell_shift : type_of% @medianVal_core_shell
  hypergeom_concentration : type_of% @hypergeom_prefix_tail_le
  binomial_middle_cutoff : type_of% @choose_middle_ratio_blp15_cutoff
  random_partition_nice : type_of% @prob_random_partition_nice_ge
  lemma3_alice : type_of% @lemma3_coreShell_alice
  lemma3_bob : type_of% @lemma3_coreShell_bob
  theorem2_det_tower : type_of% @theorem2_det_tower_bound
  theorem2_exact_distinct : type_of% @theorem2_exact_distinct_tower_bound
  theorem2_rand_tower : type_of% @theorem2_rand_tower_bound
  theorem2_double_log : type_of% @theorem2_double_log_bound
  -- Oblivious BP bridges, T ≥ n floor, Proposition 4, Lemma 5, Theorem 6, and Corollary 7.
  ajtai_boolbp_bridge : type_of% @toAjtaiBoolBP_eval
  yz24_oblivbp_bridge : type_of% @toYZ24ObliviousBP_eval
  time_floor_ge_n : type_of% @obliviousDPBP_time_ge_n
  lemma5_odd_refutation : type_of% @lemma5_printedN_odd_refutation_14_1
  lemma5_even_n_spec : type_of% @lemma5EvenN_spec
  prop4_segment_coloring : type_of% @proposition4_segment_coloring
  lemma5_bp_reduction : type_of% @lemma5_bp_to_roundComm
  theorem6_tower : type_of% @theorem6_oblivious_bp_tower_bound
  theorem6_size_lb : type_of% @theorem6_size_lower_bound
  corollary7_loglog_time : type_of% @corollary7_time_loglog_bound
  corollary7_superpoly : type_of% @corollary7_superpoly_of_fixed_k
  -- Lemma 8 O(n^4) NROBP/co-NROBP, Lemma 9 ROBP compression, and Corollary 10 exponential LB.
  lemma8_all_ones_refutation : type_of% @lemma8_literal_bound_refutation_all_ones
  lemma8_nrobp_spec : type_of% @medianBitNROBP_spec
  lemma9_collision_refutation : type_of% @lemma9_path_intersection_refutation
  lemma9_robp_compiler : type_of% @lemma9_nonoblivious_to_oblivious
  corollary10_robp_exp_lb : type_of% @corollary10_nonoblivious_robp_exp_lb
  -- Clocked Type 0 InBM_P verifiers.
  clocked_lemma5_in_bm_p : type_of% @lemma5EvenCheckW_in_BM_P
  clocked_lemma5_iff : type_of% @lemma5EvenCheckW_iff
  clocked_lemma8_in_bm_p : type_of% @lemma8SatStepCheckW_in_BM_P
  clocked_lemma8_iff : type_of% @lemma8SatStepCheckW_iff
  -- Cross-paper integration (MNSW98, RandomizedQueryAndComm, YZ24, BFPRT73, Dinur23, 4 barriers).
  mnsw98_joint_alice : type_of% @mnsw_round_elimination_joint_prefix_alice
  mnsw98_joint_bob : type_of% @mnsw_round_elimination_joint_block_bob
  detcomm_rect_partition : type_of% @detComm_dist_rectPartition_err
  yz24_noe_ub : type_of% @noe_randomized_upper_bound
  yz24_noe_ub_square : type_of% @noe_randomized_upper_bound_square
  bfprt73_depth : type_of% @bfprtTree_depth_le
  bfprt73_selects : type_of% @bfprtTree_selectsKth
  bfprt73_contraction : type_of% @bfprt_abstract_linear_contraction
  dinur23_barriers : type_of% @dinur23_classical_and_bounded_arith_barriers
  classical_four_barriers : type_of% @four_barriers_peano_free_fence

/-- **Master Peano-Free BLP15 Theorem (`blp15_peano_free_master_atlas`):**
All components of `BLP15MedianSpaceTimePackage` hold unconditionally with zero direct Mathlib
imports and zero `Peano` consistency assumptions. -/
theorem blp15_peano_free_master_atlas : BLP15MedianSpaceTimePackage where
  yao_minimax := @roundComm_yao_minimax
  prop11_pinsker := @proposition11_pinsker_cond_tv_sq_le
  dartboard_coupling := @dartSampler_coupling_expect_le
  dartboard_strict_slack := dartboard_strict_slack_example
  appendixA_info_chain := @appendixA_mw_info_chain
  appendixA_tv_sqrt := @appendixA_expected_tv_le_sqrt
  lemma1_alice := @lemma1_round_elim_alice
  lemma1_bob := @lemma1_round_elim_bob
  order_stat_spec := @orderStatVal_eq_iff
  median_perm_invariance := @medianBit_perm
  median_core_shell_shift := @medianVal_core_shell
  hypergeom_concentration := @hypergeom_prefix_tail_le
  binomial_middle_cutoff := @choose_middle_ratio_blp15_cutoff
  random_partition_nice := @prob_random_partition_nice_ge
  lemma3_alice := @lemma3_coreShell_alice
  lemma3_bob := @lemma3_coreShell_bob
  theorem2_det_tower := @theorem2_det_tower_bound
  theorem2_exact_distinct := @theorem2_exact_distinct_tower_bound
  theorem2_rand_tower := @theorem2_rand_tower_bound
  theorem2_double_log := @theorem2_double_log_bound
  ajtai_boolbp_bridge := @toAjtaiBoolBP_eval
  yz24_oblivbp_bridge := @toYZ24ObliviousBP_eval
  time_floor_ge_n := @obliviousDPBP_time_ge_n
  lemma5_odd_refutation := lemma5_printedN_odd_refutation_14_1
  lemma5_even_n_spec := @lemma5EvenN_spec
  prop4_segment_coloring := @proposition4_segment_coloring
  lemma5_bp_reduction := @lemma5_bp_to_roundComm
  theorem6_tower := @theorem6_oblivious_bp_tower_bound
  theorem6_size_lb := @theorem6_size_lower_bound
  corollary7_loglog_time := @corollary7_time_loglog_bound
  corollary7_superpoly := @corollary7_superpoly_of_fixed_k
  lemma8_all_ones_refutation := lemma8_literal_bound_refutation_all_ones
  lemma8_nrobp_spec := @medianBitNROBP_spec
  lemma9_collision_refutation := lemma9_path_intersection_refutation
  lemma9_robp_compiler := @lemma9_nonoblivious_to_oblivious
  corollary10_robp_exp_lb := @corollary10_nonoblivious_robp_exp_lb
  clocked_lemma5_in_bm_p := lemma5EvenCheckW_in_BM_P
  clocked_lemma5_iff := @lemma5EvenCheckW_iff
  clocked_lemma8_in_bm_p := lemma8SatStepCheckW_in_BM_P
  clocked_lemma8_iff := @lemma8SatStepCheckW_iff
  mnsw98_joint_alice := @mnsw_round_elimination_joint_prefix_alice
  mnsw98_joint_bob := @mnsw_round_elimination_joint_block_bob
  detcomm_rect_partition := @detComm_dist_rectPartition_err
  yz24_noe_ub := @noe_randomized_upper_bound
  yz24_noe_ub_square := @noe_randomized_upper_bound_square
  bfprt73_depth := @bfprtTree_depth_le
  bfprt73_selects := @bfprtTree_selectsKth
  bfprt73_contraction := @bfprt_abstract_linear_contraction
  dinur23_barriers := dinur23_classical_and_bounded_arith_barriers
  classical_four_barriers := four_barriers_peano_free_fence

/-- **Branching-Program Separation Envelope (`blp15_median_separation_envelope`):**
Unites the deterministic oblivious `T = Ω(n log log_S n)` and super-polynomial fixed-pass lower
bounds (`Theorem 6` / `Corollary 7`), the explicit `O(n^4)` nondeterministic ROBP and co-NROBP
(`Lemma 8`, analogous to `P ≠ NP ∩ coNP` for constant-pass oblivious BPs), the `2^{n^{Ω(1)}}`
non-oblivious read-once lower bound (`Lemma 9` / `Corollary 10`), and BFPRT73's linear-depth
comparison selection tree (`O(n)` comparisons with unbounded space). -/
theorem blp15_median_separation_envelope :
    (type_of% @theorem6_size_lower_bound) ∧
    (type_of% @corollary7_time_loglog_bound) ∧
    (type_of% @corollary7_superpoly_of_fixed_k) ∧
    (type_of% @medianBitNROBP_spec) ∧
    (type_of% @corollary10_nonoblivious_robp_exp_lb) ∧
    (type_of% @bfprtTree_depth_le) ∧
    (type_of% @bfprtTree_selectsKth) :=
  ⟨@theorem6_size_lower_bound,
   @corollary7_time_loglog_bound,
   @corollary7_superpoly_of_fixed_k,
   @medianBitNROBP_spec,
   @corollary10_nonoblivious_robp_exp_lb,
   @bfprtTree_depth_le,
   @bfprtTree_selectsKth⟩

/-! ## Section 3: Strictly Isolated Peano-Conditional Grand Capstone -/

/-- **Strictly Isolated Peano-Conditional Grand Capstone:**
The **sole** declaration across all four BLP15 modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`blp15_peano_free_master_atlas`, `blp15_median_separation_envelope`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` while keeping unrelativized
`P` versus `NP` and classical `PA`/`S¹₂` circuit-lower-bound provability neutral. -/
theorem blp15_peano_consistent_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @blp15_peano_free_master_atlas) ∧
    (type_of% @blp15_median_separation_envelope) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨blp15_peano_free_master_atlas,
   blp15_median_separation_envelope,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.BLP15MedianSpaceTimeAtlas
