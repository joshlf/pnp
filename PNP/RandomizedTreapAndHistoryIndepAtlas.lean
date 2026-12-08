/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SeidelAragon96TreapLawAndDepthCore
import PNP.BlellochReidMiller98ParallelTreapCore
import PNP.NaorTeague01HistoryIndepAndUniqueRepCore
import PNP.DynamicMatchingVertexCoverAndEDCSAtlas
import PNP.TreeContractionAndRakeCompressCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Randomized Treaps, Parallel Joinable Sets, History Independence, Unique Representations, & Barrier Atlas

This zero-direct-Mathlib atlas module synthesizes the three randomized-treap and
history-independence modules (`PNP.SeidelAragon96TreapLawAndDepthCore`,
`PNP.BlellochReidMiller98ParallelTreapCore`, and
`PNP.NaorTeague01HistoryIndepAndUniqueRepCore`) and bridges them into dynamic matching
oblivious-vs-adaptive separations, logarithmic-round parallel tree contraction, and all
complexity-theoretic and bounded-arithmetic barrier results in the repository:

1. **Randomized Treaps, Exact Key-Tree Law, Expected Depth, & `< 2` Rotations (`Seidel & Aragon 1996`,
   `seidel_aragon96_treap_law_and_depth_synthesis`):**
   - `Seidel–Aragon '96` (`doi:10.1007/BF01940876`): explicit `insert`/`erase` invariant
     preservation (`Treap.Tree.valid_insert`, `Treap.Tree.valid_erase`), unique canonical treap
     key-tree characterization (`Treap.Tree.keyTree_eq_of_valid_memNode`,
     `Treap.Tree.fromList_eq_keyTree_of_valid_priorityOrder`), the exact Ancestor Lemma
     `Pr[i anc j] = 1 / (|i - j| + 1)` (`seidelAragon96_ancestor_lemma`), and the uniform-permutation
     expected edge depth (`uniformPermutation_expected_edgeDepth`) with `nodeDepth = edgeDepth + 1`
     (`nodeDepth_eq_edgeDepth_add_one`).
   - Explicit 0-based index `k.val` versus 1-based rank `r = k.val + 1` disambiguation
     (`zero_based_vs_one_based_treap_formulas`): edge depth `H_{k.val + 1} + H_{n - k.val} - 2`
     and expected rotations per update `2 - 1 / (k.val + 1) - 1 / (n - k.val) < 2`
     (`seidelAragon96_expected_rotations_lt_two`, `oblivious_updates_expected_rotations_lt`).
   - Full measure-theoretic pushforward from i.i.d. atomless continuous priorities to uniform
     insertion-order permutations (`ae_inj_of_iIndepFun_nullSingleton`, `measure_permCone_eq`),
     discharging `WantedExt/ComputerScience/TreapExpectedDepthWanted.lean` (`L59-L86`,
     `https://github.com/facebookresearch/atlas-lean`, commit `d2418389`) via
     `key_tree_law_and_expected_depth`, contrasted with an adaptive-adversary counterexample
     forcing `n - 1` depth and rotations (`adaptive_adversary_defeats_seidelAragon96`).
2. **Parallel Join-Based Treaps, `O(m log(n/m + 1))` Set Operations, & Finger Search
   (`Blelloch & Reid-Miller 1998`; `Blelloch, Ferizovic, & Sun 2016`,
   `blelloch_reid_miller98_parallel_treap_synthesis`):**
   - `Blelloch–Ferizovic–Sun '16` (`doi:10.1145/2935764.2935768`) `StronglyJoinableScheme`
     framework: rank and height bounds (`rpow_rank_div_le_leaves`, `rank_le_c_u_mul_logb`,
     `height_le_log_size`), `O(log n)` span `Join` and `Split` recurrences (`join_span_le_log`,
     `split_span_le_log`), and Jensen convex-sum / rank-bucket geometric-series proof closing
     the `O(m log(n/m + 1))` parallel set-operation work gap (`sum_log_one_add_le`,
     `stronglyJoinable_set_op_work_bound`, `parallelSetOp_sublinear_separation`).
   - `Blelloch–Reid-Miller '98` (`doi:10.1145/277651.277660`): verified join-based treap set
     algorithms `treapUnion`, `treapInter`, and `treapDiff` preserving membership and heap/BST
     validity (`TreapSet.memKey_treapUnion`, `TreapSet.valid_treapUnion`,
     `TreapSet.memKey_treapInter`, `TreapSet.valid_treapInter`, `TreapSet.memKey_treapDiff`,
     `TreapSet.valid_treapDiff`), plus `O(log d + 1)` expected treap finger search
     (`fingerSearch_expected_cost_le`).
3. **History Independence & Unique Representations (`Naor & Teague 2001`; `Hartline et al. 2005`;
   `Blelloch & Golovin 2007`; `Andersson & Ottmann 1995`; `Snyder 1977`; `Micciancio 1997`,
   `naor_teague01_history_indep_and_unique_rep_synthesis`):**
   - `Naor–Teague '01` (`doi:10.1145/380752.380844`), `Hartline–Hong–Mohr–Pentney–Rocke '05`
     (`doi:10.1007/s00453-004-1140-z`), and `Blelloch–Golovin '07` (`doi:10.1109/focs.2007.36`):
     `SeededDS.shi_implies_whi`, canonical-representation equivalence
     (`SeededDS.hhmpr05_shi_iff_canonical_seeded`), strict `WHI ≠ SHI` witness
     (`OnlineRandomizedDS.whi_not_implies_shi_witness`), uniquely represented `IT-SHI` treap
     theorem (`treap_canonical_of_same_keys`, `treap_is_shi`), and non-`WHI` deterministic BST
     witness (`bst_fromList_not_whi`).
   - Deterministic unique-representation lower bounds vs. treaps: `Andersson–Ottmann '95`
     (`doi:10.1137/s0097539792241102`) `Θ(n^{1/3})` lower bound and tight 3-level grid upper
     bound (`anderssonOttmann95_lower_bound`, `anderssonOttmann95_upper_bound_construction`);
     `Snyder '77` (`doi:10.1109/sfcs.1977.22`) unique BST `Ω(√n)` and balanced `Ω(n)` bounds
     (`snyder77_no_adjacent_nonunit_child`, `snyder77_bst_sqrt_lower_bound`,
     `snyder77_balanced_unique_bst_omega_n`); and `Micciancio '97` (*STOC '97*, pp. 456–464,
     `doi:10.1145/258533.258638`) oblivious-adversary snapshot property separating oblivious
     from adaptive adversaries (`shi_implies_oblivious_snapshot`,
     `micciancio97_oblivious_vs_adaptive_separation`).
4. **Cross-Trunk Bridges & Single Isolated `Peano`-Consistency Capstone (`Sections 2–4`):**
   - Bridges dynamic matching oblivious-vs-adaptive recourse separations
     (`PNP.DynamicMatchingVertexCoverAndEDCSAtlas`), logarithmic-round linear-work parallel tree
     contraction (`PNP.TreeContractionAndRakeCompressCore`), and all four repository complexity
     barriers (`AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, and
     `GrandBarrierSynthesis`), isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     strictly to `randomized_treap_grand_barrier_peano_capstone`.

## Prior-Art Credit & Scope Deductions

- External Lean 4 formalizations strictly deducted and credited:
  * `https://github.com/facebookresearch/atlas-lean` (commit
    `d24183892a69db8c643952f7d335601c241eb883`): deterministic `Treap.lean` (`insert`/`erase`
    invariants only) and `StronglyJoinable.lean` (noting the open `#L36-L38`
    `O(m log(n/m + 1))` work gap closed by Module 2); this formalization discharges the open
    expected-depth specification `WantedExt/ComputerScience/TreapExpectedDepthWanted.lean` (`L59-L86`).
  * `https://github.com/google-deepmind/formal-papers` (commit
    `91adefe6461210c45db016e24d90cbff62062886`): `DevroyeHeight.lean` (sequential random BST height
    bounds only; the pushforward key-tree law, Seidel–Aragon ancestor lemma, `< 2` expected
    rotations, parallel set operations, finger search, and history independence are new here).
- Scope boundaries: deterministic amortized self-adjusting search trees (splay/Tango trees) and
  amortized mergeable heaps (pairing and strict Fibonacci heaps) belong to separate amortized
  data-structure companions, while static `<O(n), O(1)>` lowest common ancestors and `±1`/succinct
  range-minimum-query structures belong to separate static range-query companions.
-/

namespace PNP.RandomizedTreapAndHistoryIndepAtlas

open PNP.SeidelAragon96 PNP.BlellochReidMiller98 PNP.NaorTeague01

/-! ## Section 1: Three Core Pillar Syntheses -/

/-- **Pillar 1 (`seidel_aragon96_treap_law_and_depth_synthesis`):**
bundles treap insertion/deletion validity, unique canonical key-tree characterization, the exact
Seidel–Aragon '96 Ancestor Lemma, expected depth `H_{k.val + 1} + H_{n - k.val} - 2` and `< 2`
rotations under oblivious updates, the full measure-theoretic pushforward discharging
`TreapExpectedDepthWanted`, and the adaptive-adversary linear-depth/rotation separation. -/
theorem seidel_aragon96_treap_law_and_depth_synthesis :
    (type_of% @Treap.Tree.valid_insert) ∧
    (type_of% @Treap.Tree.valid_erase) ∧
    (type_of% @Treap.Tree.keyTree_eq_of_valid_memNode) ∧
    (type_of% @Treap.Tree.fromList_eq_keyTree_of_valid_priorityOrder) ∧
    (type_of% @seidelAragon96_ancestor_lemma) ∧
    (type_of% @uniformPermutation_expected_edgeDepth) ∧
    (type_of% @nodeDepth_eq_edgeDepth_add_one) ∧
    (type_of% @seidelAragon96_expected_rotations_lt_two) ∧
    (type_of% @zero_based_vs_one_based_treap_formulas) ∧
    (type_of% @oblivious_updates_expected_rotations_lt) ∧
    (type_of% @ae_inj_of_iIndepFun_nullSingleton) ∧
    (type_of% @measure_permCone_eq) ∧
    (type_of% @key_tree_law_and_expected_depth) ∧
    (type_of% @adaptive_adversary_defeats_seidelAragon96) :=
  ⟨@Treap.Tree.valid_insert,
   @Treap.Tree.valid_erase,
   @Treap.Tree.keyTree_eq_of_valid_memNode,
   @Treap.Tree.fromList_eq_keyTree_of_valid_priorityOrder,
   @seidelAragon96_ancestor_lemma,
   @uniformPermutation_expected_edgeDepth,
   @nodeDepth_eq_edgeDepth_add_one,
   @seidelAragon96_expected_rotations_lt_two,
   @zero_based_vs_one_based_treap_formulas,
   @oblivious_updates_expected_rotations_lt,
   @ae_inj_of_iIndepFun_nullSingleton,
   @measure_permCone_eq,
   @key_tree_law_and_expected_depth,
   @adaptive_adversary_defeats_seidelAragon96⟩

/-- **Pillar 2 (`blelloch_reid_miller98_parallel_treap_synthesis`):**
bundles the `StronglyJoinableScheme` rank/height bounds, `O(log n)` join and split span recurrences,
the Jensen/rank-bucket `O(m log(n/m + 1))` parallel set-operation work theorem, verified treap
`union`/`inter`/`diff` algorithms, `O(log d + 1)` expected treap finger search, and sublinear
separation witnesses (`m log(n/m + 1) < m log n`). -/
theorem blelloch_reid_miller98_parallel_treap_synthesis :
    (type_of% @rpow_rank_div_le_leaves) ∧
    (type_of% @rank_le_c_u_mul_logb) ∧
    (type_of% @height_le_log_size) ∧
    (type_of% @join_span_le_log) ∧
    (type_of% @sum_log_one_add_le) ∧
    (type_of% @split_span_le_log) ∧
    (type_of% @stronglyJoinable_set_op_work_bound) ∧
    (type_of% @TreapSet.memKey_treapUnion) ∧
    (type_of% @TreapSet.valid_treapUnion) ∧
    (type_of% @TreapSet.memKey_treapInter) ∧
    (type_of% @TreapSet.valid_treapInter) ∧
    (type_of% @TreapSet.memKey_treapDiff) ∧
    (type_of% @TreapSet.valid_treapDiff) ∧
    (type_of% @fingerSearch_expected_cost_le) ∧
    (type_of% parallelSetOp_sublinear_separation) :=
  ⟨@rpow_rank_div_le_leaves,
   @rank_le_c_u_mul_logb,
   @height_le_log_size,
   @join_span_le_log,
   @sum_log_one_add_le,
   @split_span_le_log,
   @stronglyJoinable_set_op_work_bound,
   @TreapSet.memKey_treapUnion,
   @TreapSet.valid_treapUnion,
   @TreapSet.memKey_treapInter,
   @TreapSet.valid_treapInter,
   @TreapSet.memKey_treapDiff,
   @TreapSet.valid_treapDiff,
   @fingerSearch_expected_cost_le,
   parallelSetOp_sublinear_separation⟩

/-- **Pillar 3 (`naor_teague01_history_indep_and_unique_rep_synthesis`):**
bundles `SHI ⇒ WHI`, `HBMPR '05` canonical-state characterization of `SHI`, strict `WHI ≠ SHI`
separation, uniquely represented `IT-SHI` treaps vs. history-dependent BSTs, `Andersson–Ottmann '95`
`Θ(n^{1/3})` unique pointer-graph tight bounds, `Snyder '77` unique BST `Ω(√n)`/`Ω(n)` lower
bounds, and `Micciancio '97` oblivious-vs-adaptive history-independence separation. -/
theorem naor_teague01_history_indep_and_unique_rep_synthesis :
    (type_of% @SeededDS.shi_implies_whi) ∧
    (type_of% @SeededDS.hhmpr05_shi_iff_canonical_seeded) ∧
    (type_of% OnlineRandomizedDS.whi_not_implies_shi_witness) ∧
    (type_of% @treap_canonical_of_same_keys) ∧
    (type_of% @treap_is_shi) ∧
    (type_of% bst_fromList_not_whi) ∧
    (type_of% @anderssonOttmann95_lower_bound) ∧
    (type_of% anderssonOttmann95_upper_bound_construction) ∧
    (type_of% snyder77_no_adjacent_nonunit_child) ∧
    (type_of% @snyder77_bst_sqrt_lower_bound) ∧
    (type_of% snyder77_balanced_unique_bst_omega_n) ∧
    (type_of% @shi_implies_oblivious_snapshot) ∧
    (type_of% @micciancio97_oblivious_vs_adaptive_separation) :=
  ⟨@SeededDS.shi_implies_whi,
   @SeededDS.hhmpr05_shi_iff_canonical_seeded,
   OnlineRandomizedDS.whi_not_implies_shi_witness,
   @treap_canonical_of_same_keys,
   @treap_is_shi,
   bst_fromList_not_whi,
   @anderssonOttmann95_lower_bound,
   anderssonOttmann95_upper_bound_construction,
   snyder77_no_adjacent_nonunit_child,
   @snyder77_bst_sqrt_lower_bound,
   snyder77_balanced_unique_bst_omega_n,
   @shi_implies_oblivious_snapshot,
   @micciancio97_oblivious_vs_adaptive_separation⟩

/-! ## Section 2: Cross-Trunk Bridges & Classical / Bounded-Arithmetic Barriers -/

/-- **Bridge 1 — Oblivious vs. Adaptive Dynamic Separations
(`bridge_dynamic_matching_oblivious_vs_adaptive`):**
bridges the oblivious-vs-adaptive randomized treap and Micciancio '97 snapshot separations with
the live dynamic matching four-regime landscape (`Solomon '16`, `BHN '16/'17`, `EDCS`, `BKSW '23`,
`OuMv` chasm, and `Yannakakis–Gavril '80`). -/
theorem bridge_dynamic_matching_oblivious_vs_adaptive :
    (type_of% @oblivious_updates_expected_rotations_lt) ∧
    (type_of% @adaptive_adversary_defeats_seidelAragon96) ∧
    (type_of% @micciancio97_oblivious_vs_adaptive_separation) ∧
    (type_of% PNP.DynamicMatchingVertexCoverAndEDCSAtlas.dynamic_matching_four_regime_landscape) ∧
    (type_of% @PNP.DynamicMatchingVertexCoverAndEDCSAtlas.dynamic_exact_vs_approximate_matching_oumv_gap) ∧
    (Nonempty
      (type_of% PNP.DynamicMatchingVertexCoverAndEDCSAtlas.yannakakis_gavril80_min_maximal_matching_np_complete)) ∧
    (type_of% PNP.DynamicMatchingVertexCoverAndEDCSAtlas.dynamic_matching_atlas_barrier_synthesis) :=
  ⟨@oblivious_updates_expected_rotations_lt,
   @adaptive_adversary_defeats_seidelAragon96,
   @micciancio97_oblivious_vs_adaptive_separation,
   PNP.DynamicMatchingVertexCoverAndEDCSAtlas.dynamic_matching_four_regime_landscape,
   @PNP.DynamicMatchingVertexCoverAndEDCSAtlas.dynamic_exact_vs_approximate_matching_oumv_gap,
   ⟨PNP.DynamicMatchingVertexCoverAndEDCSAtlas.yannakakis_gavril80_min_maximal_matching_np_complete⟩,
   PNP.DynamicMatchingVertexCoverAndEDCSAtlas.dynamic_matching_atlas_barrier_synthesis⟩

/-- **Bridge 2 — Logarithmic-Span Parallel Tree Operations & Contraction
(`bridge_parallel_tree_contraction_work_span`):**
bridges the `O(log n)` split/join span recurrences and `O(m log(n/m + 1))` bulk set-operation
work theorem with logarithmic-round linear-work parallel rake/compress tree contraction
(`PNP.TreeContractionAndRakeCompressCore`). -/
theorem bridge_parallel_tree_contraction_work_span :
    (type_of% @join_span_le_log) ∧
    (type_of% @split_span_le_log) ∧
    (type_of% @stronglyJoinable_set_op_work_bound) ∧
    (type_of% parallelSetOp_sublinear_separation) ∧
    (type_of% @PNP.TreeContraction.rakeCompress_terminates_log) ∧
    (type_of% @PNP.TreeContraction.rakeCompressTotalWork_le) ∧
    (type_of% PNP.TreeContraction.size_ofBoolFormula) ∧
    (type_of% PNP.TreeContraction.eval_ofBoolFormula) ∧
    (type_of% PNP.TreeContraction.shape_ofBoolFormula_indep) :=
  ⟨@join_span_le_log,
   @split_span_le_log,
   @stronglyJoinable_set_op_work_bound,
   parallelSetOp_sublinear_separation,
   @PNP.TreeContraction.rakeCompress_terminates_log,
   @PNP.TreeContraction.rakeCompressTotalWork_le,
   PNP.TreeContraction.size_ofBoolFormula,
   PNP.TreeContraction.eval_ofBoolFormula,
   PNP.TreeContraction.shape_ofBoolFormula_indep⟩

/-- **Bridge 3 — Relativization, Algebrization, Natural Proofs, & Bounded-Arithmetic Barriers
(`bridge_classical_and_bounded_arith_barriers`):**
connects the randomized treap and history-independence formalization directly to all four
Peano-free barrier modules (`AlgebrizationBarrier`, `NaturalProofsBarrier`,
`PichVTC0AndVNC1Unprovability`, and `GrandBarrierSynthesis`). -/
theorem bridge_classical_and_bounded_arith_barriers :
    (type_of% PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence) ∧
    (type_of% PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 3: Master Peano-Free Unconditional Randomized-Treap & History-Independence Atlas -/

/-- **Master Peano-Free Randomized-Treap & History-Independence Atlas
(`randomized_treap_and_history_indep_unconditional_atlas`):**
unites all three core pillars and all three cross-trunk bridges into a single unconditional theorem
**without** any Peano-arithmetic consistency hypothesis. -/
theorem randomized_treap_and_history_indep_unconditional_atlas :
    (type_of% seidel_aragon96_treap_law_and_depth_synthesis) ∧
    (type_of% blelloch_reid_miller98_parallel_treap_synthesis) ∧
    (type_of% naor_teague01_history_indep_and_unique_rep_synthesis) ∧
    (type_of% bridge_dynamic_matching_oblivious_vs_adaptive) ∧
    (type_of% bridge_parallel_tree_contraction_work_span) ∧
    (type_of% bridge_classical_and_bounded_arith_barriers) :=
  ⟨seidel_aragon96_treap_law_and_depth_synthesis,
   blelloch_reid_miller98_parallel_treap_synthesis,
   naor_teague01_history_indep_and_unique_rep_synthesis,
   bridge_dynamic_matching_oblivious_vs_adaptive,
   bridge_parallel_tree_contraction_work_span,
   bridge_classical_and_bounded_arith_barriers⟩

/-! ## Section 4: Single Isolated `Peano`-Consistency Grand Barrier Capstone -/

/-- **Single Isolated `Peano`-Consistency Grand Barrier Capstone
(`randomized_treap_grand_barrier_peano_capstone`):**
the **SOLE** declaration across this four-module formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
`randomized_treap_and_history_indep_unconditional_atlas` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. Unrelativized `P vs NP`
remains open and is not claimed. -/
theorem randomized_treap_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% randomized_treap_and_history_indep_unconditional_atlas) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨randomized_treap_and_history_indep_unconditional_atlas,
    ⟨hbar.1.1.1, hbar.1.1.2.2.2.2.2.2⟩⟩

end PNP.RandomizedTreapAndHistoryIndepAtlas
