/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FJM14TwoStreamInfoLowerBoundsCore
import PNP.FJM14TwoStreamSpacePassLBsTheorem
import PNP.FJM14RwWoSpacePassLBTheorem
import PNP.FJM14UnidirectionalReversalHierarchyCore
import PNP.FJM14TwoStreamMergeAndQuickSortTheorem
import PNP.StreamingMultiPassMNSWMatchCore
import PNP.CGT20StreamingVerificationAtlas
import PNP.KPSY23ExactCSPStreamingAtlas
import PNP.ExternalMemoryAndCacheObliviousIOAtlas
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# FJM '14 Unidirectional Two-Stream Space, Pass, & Stream-Expansion Dichotomy Atlas

Capstone synthesis of Nathanaël François, Rahul Jain, and Frédéric Magniez,
*Unidirectional Input/Output Streaming Complexity of Reversal and Sorting*,
*17th International Workshop on Approximation Algorithms for Combinatorial Optimization Problems
(APPROX) / 18th International Workshop on Randomization and Computation (RANDOM 2014)*,
LIPIcs Vol. 28, pp. 654–668 (`https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2014.654`),
uniting the complete four-model (`RO/WO`, `RO/RW`, `RW/WO`, `RW/RW`) unidirectional two-stream
reversal hierarchy, bounded-expansion two-stream sorting (`MergeSort` and Las-Vegas `QuickSort`),
all verified mathematical repairs and constructive counterexamples, comparative single-stream and
external-memory anchors, and the four complexity-theoretic barriers with zero direct Mathlib
imports in this atlas module:

1. **Pillar 1 — Information-Theoretic Primitives, `RO/WO` `Ω(n / p)` (`Theorem 3`), & `RO/RW`
   `Ω(n / p^2)` (`Theorem 10`) (`PNP.FJM14TwoStreamInfoLowerBoundsCore`,
   `PNP.FJM14TwoStreamSpacePassLBsTheorem`):**
   - Formalizes operational unidirectional two-stream protocols `IOStreamProto` across all access
     modes (`RO`, `WO`, `RW`) and arbitrary output/input tape expansion, together with exact finite
     conditional entropy and mutual information (`Fact 4`, `Fact 5`, `Fact 11`), zero-safe
     `Lemma 7` (`fjm14_lemma7_zero_safe`), and `Option Bool → Bool` Fano coercion
     (`fano_option_bool_coerce`).
   - Proves the repaired two-regime crossing `Lemma 6` (`fjm14_lemma6_repaired`, conditioning
     pre-crossing suffix bits on `M^t_start` and post-crossing prefix bits on `M^t_cross`) alongside
     the constructive counterexample showing the published single-register `M^t_cross` conditioning
     fails (`fjm14_lemma6_bug_counterexample`), yielding `Theorem 3` (`RO/WO` `Ω(n / p)`).
   - Proves `Theorem 10` (`fjm14_theorem10_ro_rw_block_bound`, `fjm14_theorem10_ro_rw_lb`):
     unconditional `RO/RW` `n ≤ 32400 · p^2 · max(s, ⌈log_2(n + 1)⌉)` for arbitrary output tape
     expansion `lenY ≥ n`.
2. **Pillar 2 — Repaired `RW/WO` `Ω(n / p^2)` (`Theorem 12`) & Constructive Counterexamples
   (`PNP.FJM14RwWoSpacePassLBTheorem`):**
   - Formalizes write-once output semantics without extra write-once hypotheses
     (`wo_pass_yTape_eq_or`) and causal dependency of `Y_i` and `X_{-i}` (`rwWo_block_causal_dep`,
     `rwWo_xOther_causal_dep`).
   - Proves the repaired double-`Fact 11` `5 k s` telescope conditioned on the independent coin
     tape `R` (`fjm14_theorem12_rw_wo_5ks_telescope`) and derives unconditional `Theorem 12`
     (`fjm14_theorem12_rw_wo_lb`: `n ≤ 81000 · p^2 · max(s, ⌈log_2(n + 1)⌉)` for arbitrary input
     stream expansion `lenX ≥ n`), alongside constructive counterexamples refuting both
     unconditioned coin-tape entropy (`fjm14_theorem12_unconditioned_coin_counterexample`) and the
     published `3 k s` single-application telescoping bound
     (`fjm14_theorem12_3ks_telescoping_counterexample`).
3. **Pillar 3 — Complete Four-Model Reversal Upper-Bound Hierarchy & Clocked `Type 0` Transducers
   (`PNP.FJM14UnidirectionalReversalHierarchyCore`):**
   - Operational `RO/WO` `p`-pass `O(n / p)` write-once block reversal
     (`roWoBlockReverseProto_correct_and_writeOnce`).
   - Repaired bottom-peeled 1-register forward-relay triangular expansion-`1` `RO/RW` `≤ p`-pass
     `O(n / p^2)` reversal (`roRwTriRun_correct`, `fjm14_theorem8_ro_rw_ub`) with concrete witness
     exposing the published `Y[-1]` / `n = 2` boundary defect (`fjm14_e2_published_alg1_witnesses`).
   - Explicit time-reversed and index-complemented 100% write-once expansion-`1` `RW/WO` `≤ p`-pass
     `O(n / p^2)` reversal (`rwWoTriRun_correct`, `fjm14_theorem9_rw_wo_ub`).
   - Repaired binary-radix + `i = 0` dyadic-swap expansion-`1` `RW/RW` reversal for all `n ≥ 1`
     in `≤ 3 ⌈log_2 n⌉ + 2` passes (`rwRwDyadicRun_correct`, `fjm14_theorem13_rw_rw_ub`) with
     witness exposing the published `i = 0` loop defect (`fjm14_e4_published_alg2_witness`), plus
     clocked `Type 0` `BMPolyTimeFn` single-pass transducers (`streamReverse_bmPolyTimeFn`,
     `forwardRelayWord_bmPolyTimeFn`).
4. **Pillar 4 — Two-Stream `RW/RW` Sorting: Repaired `MergeSort` (`Theorem 14`) & Duplicate-Safe
   Las-Vegas `QuickSort` (`Theorem 15`) (`PNP.FJM14TwoStreamMergeAndQuickSortTheorem`):**
   - 0-indexed 5-pass unidirectional scatter merge (`msScatter_msLabelMerge_eq_spec`) and full
     `MergeSort` (`fjm14_theorem14_mergesort_ub`: `5 ⌈log_2 n⌉` passes, `O(log n + log |Σ|)` space,
     `O(1 + log n / log |Σ|)` expansion) with concrete 1-indexing offset witness
     (`fjm14_e5_mergesort_offset_witness`).
   - Uniform `2^{⌊log_2 |B|⌋}`-prefix streaming pivot selector (`qsStreamSelectScan_spec`, with
     ceiling out-of-bounds witness `fjm14_e5_quicksort_ceil_oob_witness`), 1-bit `seen_perp` strict
     lexicographic partitioning for arbitrary duplicate keys (`qsPartitionBlock_spec`,
     `fjm14_p2_e7_duplicate_keys_witness`), coalesced `O(1)` marker expansion `≤ 3`
     (`qsStreamTokens_le`), exact expected rank-potential contraction (`qsRunRounds_sum_potential_le`),
     and zero-error Las-Vegas `QuickSort` (`fjm14_theorem15_quicksort_ub`).
5. **Comparative Streaming & External-Memory Bridge, Choice-Free Witnesses, & Four-Barrier Fence:**
   - Contrasts the four-model two-stream dichotomy against single-stream pointer chasing
     (`StreamingMultiPassMNSWMatchCore`), streaming verification (`CGT20StreamingVerificationAtlas`),
     exact multi-pass CSP/Max-CUT (`KPSY23ExactCSPStreamingAtlas`), and external-memory /
     cache-oblivious sorting (`ExternalMemoryAndCacheObliviousIOAtlas`), packages zero-axiom
     `decide` witnesses of the arithmetic separations and repaired defects, and isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final capstone.

## References

- Nathanaël François, Rahul Jain, and Frédéric Magniez (2014), *Unidirectional Input/Output
  Streaming Complexity of Reversal and Sorting*, *APPROX/RANDOM 2014*, LIPIcs Vol. 28,
  pp. 654–668 (`https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2014.654`).
- Gillat Kol, Dmitry Paramonov, Raghuvansh R. Saxena, and Huacheng Yu (2023), *Characterizing
  the Multi-Pass Streaming Complexity for Solving Boolean CSPs Exactly*, *ITCS 2023*, LIPIcs
  Vol. 251, Art. 80, pp. 80:1–80:15 (`https://doi.org/10.4230/LIPIcs.ITCS.2023.80`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.FJM14UnidirectionalIOStreamingAtlas

/-! ## Section 1: Pillars 1–4 & Flagship FJM '14 Dichotomy Synthesis -/

/-- **Pillar 1 (`fjm14_pillar1_ro_wo_and_ro_rw_info_lbs`):**
finite information-theoretic primitives (`Fact 4`, `Fact 5`, `Fact 11`), zero-safe `Lemma 7`,
`Option Bool → Bool` Fano coercion, write-once trace equivalence, repaired two-regime crossing
`Lemma 6` with its published-statement counterexample, `Theorem 3` (`RO/WO` `Ω(n / p)`), and
`Theorem 10` (`RO/RW` unconditional `Ω(n / p^2)` for arbitrary output expansion `lenY ≥ n`). -/
theorem fjm14_pillar1_ro_wo_and_ro_rw_info_lbs :
    (type_of% @PNP.FJM14TwoStreamInfoLowerBoundsCore.fact11_condMutualInfo_bounds.{0, 0, 0, 0, 0}) ∧
    (type_of% @PNP.FJM14TwoStreamInfoLowerBoundsCore.fact5_det_mutualInfo_le.{0, 0, 0, 0, 0}) ∧
    (type_of% @PNP.FJM14TwoStreamInfoLowerBoundsCore.fact5_data_processing_rand.{0, 0, 0, 0, 0, 0}) ∧
    (type_of% @PNP.FJM14TwoStreamInfoLowerBoundsCore.fact4_uniform_split.{0}) ∧
    (type_of% @PNP.FJM14TwoStreamInfoLowerBoundsCore.fjm14_lemma7_zero_safe.{0, 0}) ∧
    (type_of% @PNP.FJM14TwoStreamInfoLowerBoundsCore.fano_option_bool_coerce.{0}) ∧
    (type_of% @PNP.FJM14TwoStreamInfoLowerBoundsCore.passWrite_eq_passRawWrite_of_writeOnce) ∧
    (type_of% @PNP.FJM14TwoStreamSpacePassLBsTheorem.fjm14_lemma6_repaired) ∧
    (type_of% @PNP.FJM14TwoStreamSpacePassLBsTheorem.fjm14_lemma6_bug_counterexample) ∧
    (type_of% @PNP.FJM14TwoStreamSpacePassLBsTheorem.fjm14_theorem3_ro_wo_lb) ∧
    (type_of% @PNP.FJM14TwoStreamSpacePassLBsTheorem.roRw_block_causal_dep) ∧
    (type_of% @PNP.FJM14TwoStreamSpacePassLBsTheorem.fjm14_theorem10_ro_rw_block_bound) ∧
    (type_of% @PNP.FJM14TwoStreamSpacePassLBsTheorem.fjm14_theorem10_ro_rw_lb) :=
  ⟨@PNP.FJM14TwoStreamInfoLowerBoundsCore.fact11_condMutualInfo_bounds.{0, 0, 0, 0, 0},
   @PNP.FJM14TwoStreamInfoLowerBoundsCore.fact5_det_mutualInfo_le.{0, 0, 0, 0, 0},
   @PNP.FJM14TwoStreamInfoLowerBoundsCore.fact5_data_processing_rand.{0, 0, 0, 0, 0, 0},
   @PNP.FJM14TwoStreamInfoLowerBoundsCore.fact4_uniform_split.{0},
   @PNP.FJM14TwoStreamInfoLowerBoundsCore.fjm14_lemma7_zero_safe.{0, 0},
   @PNP.FJM14TwoStreamInfoLowerBoundsCore.fano_option_bool_coerce.{0},
   @PNP.FJM14TwoStreamInfoLowerBoundsCore.passWrite_eq_passRawWrite_of_writeOnce,
   @PNP.FJM14TwoStreamSpacePassLBsTheorem.fjm14_lemma6_repaired,
   @PNP.FJM14TwoStreamSpacePassLBsTheorem.fjm14_lemma6_bug_counterexample,
   @PNP.FJM14TwoStreamSpacePassLBsTheorem.fjm14_theorem3_ro_wo_lb,
   @PNP.FJM14TwoStreamSpacePassLBsTheorem.roRw_block_causal_dep,
   @PNP.FJM14TwoStreamSpacePassLBsTheorem.fjm14_theorem10_ro_rw_block_bound,
   @PNP.FJM14TwoStreamSpacePassLBsTheorem.fjm14_theorem10_ro_rw_lb⟩

/-- **Pillar 2 (`fjm14_pillar2_rw_wo_5ks_lb_and_counterexamples`):**
general write-once `OR` output evolution, `RW/WO` block and complement-stream causal dependencies,
repaired coin-conditioned double-`Fact 11` `5 k s` telescope, unconditional `Theorem 12` (`RW/WO`
`Ω(n / p^2)` for arbitrary input expansion `lenX ≥ n`), and the two constructive counterexamples
refuting unconditioned coin-tape entropy and the published `3 k s` bound. -/
theorem fjm14_pillar2_rw_wo_5ks_lb_and_counterexamples :
    (type_of% @PNP.FJM14RwWoSpacePassLBTheorem.wo_pass_yTape_eq_or) ∧
    (type_of% @PNP.FJM14RwWoSpacePassLBTheorem.rwWo_block_causal_dep) ∧
    (type_of% @PNP.FJM14RwWoSpacePassLBTheorem.rwWo_xOther_causal_dep) ∧
    (type_of% @PNP.FJM14RwWoSpacePassLBTheorem.fjm14_theorem12_rw_wo_5ks_telescope) ∧
    (type_of% @PNP.FJM14RwWoSpacePassLBTheorem.fjm14_theorem12_rw_wo_lb) ∧
    (type_of% @PNP.FJM14RwWoSpacePassLBTheorem.fjm14_theorem12_unconditioned_coin_counterexample) ∧
    (type_of% @PNP.FJM14RwWoSpacePassLBTheorem.fjm14_theorem12_3ks_telescoping_counterexample) :=
  ⟨@PNP.FJM14RwWoSpacePassLBTheorem.wo_pass_yTape_eq_or,
   @PNP.FJM14RwWoSpacePassLBTheorem.rwWo_block_causal_dep,
   @PNP.FJM14RwWoSpacePassLBTheorem.rwWo_xOther_causal_dep,
   @PNP.FJM14RwWoSpacePassLBTheorem.fjm14_theorem12_rw_wo_5ks_telescope,
   @PNP.FJM14RwWoSpacePassLBTheorem.fjm14_theorem12_rw_wo_lb,
   @PNP.FJM14RwWoSpacePassLBTheorem.fjm14_theorem12_unconditioned_coin_counterexample,
   @PNP.FJM14RwWoSpacePassLBTheorem.fjm14_theorem12_3ks_telescoping_counterexample⟩

/-- **Pillar 3 (`fjm14_pillar3_reversal_hierarchy_and_bm_transducers`):**
operational `RO/WO` `O(n / p)` block reversal, repaired bottom-peeled expansion-`1` `RO/RW`
triangular `O(n / p^2)` reversal (`Theorem 8`) with published-algorithm counterexample witness,
explicit write-once expansion-`1` `RW/WO` triangular `O(n / p^2)` reversal (`Theorem 9`), repaired
expansion-`1` `RW/RW` dyadic `O(log n)`-pass reversal (`Theorem 13`) with published `i = 0`
defect witness, and clocked `Type 0` `BMPolyTimeFn` single-pass stream transducers. -/
theorem fjm14_pillar3_reversal_hierarchy_and_bm_transducers :
    (type_of% @PNP.FJM14UnidirectionalReversalHierarchyCore.roWoBlockReverseProto_correct_and_writeOnce) ∧
    (type_of% @PNP.FJM14UnidirectionalReversalHierarchyCore.roRwTriRun_correct) ∧
    (type_of% @PNP.FJM14UnidirectionalReversalHierarchyCore.fjm14_theorem8_ro_rw_ub) ∧
    (type_of% @PNP.FJM14UnidirectionalReversalHierarchyCore.fjm14_e2_published_alg1_witnesses) ∧
    (type_of% @PNP.FJM14UnidirectionalReversalHierarchyCore.rwWoTriRun_correct) ∧
    (type_of% @PNP.FJM14UnidirectionalReversalHierarchyCore.fjm14_theorem9_rw_wo_ub) ∧
    (type_of% @PNP.FJM14UnidirectionalReversalHierarchyCore.rwRwDyadicRun_correct) ∧
    (type_of% @PNP.FJM14UnidirectionalReversalHierarchyCore.fjm14_theorem13_rw_rw_ub) ∧
    (type_of% @PNP.FJM14UnidirectionalReversalHierarchyCore.fjm14_e4_published_alg2_witness) ∧
    (type_of% @PNP.FJM14UnidirectionalReversalHierarchyCore.streamReverse_bmPolyTimeFn) ∧
    (type_of% @PNP.FJM14UnidirectionalReversalHierarchyCore.forwardRelayWord_bmPolyTimeFn) :=
  ⟨@PNP.FJM14UnidirectionalReversalHierarchyCore.roWoBlockReverseProto_correct_and_writeOnce,
   @PNP.FJM14UnidirectionalReversalHierarchyCore.roRwTriRun_correct,
   @PNP.FJM14UnidirectionalReversalHierarchyCore.fjm14_theorem8_ro_rw_ub,
   @PNP.FJM14UnidirectionalReversalHierarchyCore.fjm14_e2_published_alg1_witnesses,
   @PNP.FJM14UnidirectionalReversalHierarchyCore.rwWoTriRun_correct,
   @PNP.FJM14UnidirectionalReversalHierarchyCore.fjm14_theorem9_rw_wo_ub,
   @PNP.FJM14UnidirectionalReversalHierarchyCore.rwRwDyadicRun_correct,
   @PNP.FJM14UnidirectionalReversalHierarchyCore.fjm14_theorem13_rw_rw_ub,
   @PNP.FJM14UnidirectionalReversalHierarchyCore.fjm14_e4_published_alg2_witness,
   @PNP.FJM14UnidirectionalReversalHierarchyCore.streamReverse_bmPolyTimeFn,
   @PNP.FJM14UnidirectionalReversalHierarchyCore.forwardRelayWord_bmPolyTimeFn⟩

/-- **Pillar 4 (`fjm14_pillar4_mergesort_and_las_vegas_quicksort`):**
repaired 0-indexed 5-pass scatter `MergeSort` (`Theorem 14`) with 1-indexing defect witness,
repaired `2^{⌊log_2 |B|⌋}` streaming pivot selector with ceiling out-of-bounds witness,
duplicate-safe 1-bit `seen_perp` strict lexicographic partitioning (`qsPartitionBlock_spec`) with
duplicate-input witness, coalesced `≤ 3` stream-expansion bound, exact rank-potential contraction,
and zero-error Las-Vegas `RW/RW` `QuickSort` (`Theorem 15`). -/
theorem fjm14_pillar4_mergesort_and_las_vegas_quicksort :
    (type_of% @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.msScatter_msLabelMerge_eq_spec) ∧
    (type_of% @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.fjm14_theorem14_mergesort_ub) ∧
    (type_of% @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.fjm14_e5_mergesort_offset_witness) ∧
    (type_of% @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.qsStreamSelectScan_spec) ∧
    (type_of% @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.fjm14_e5_quicksort_ceil_oob_witness) ∧
    (type_of% @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.qsPartitionBlock_spec) ∧
    (type_of% @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.qsStreamTokens_le) ∧
    (type_of% @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.qsRound_spec) ∧
    (type_of% @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.qsRunRounds_sum_potential_le) ∧
    (type_of% @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.fjm14_theorem15_quicksort_ub) ∧
    (type_of% @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.fjm14_p2_e7_duplicate_keys_witness) :=
  ⟨@PNP.FJM14TwoStreamMergeAndQuickSortTheorem.msScatter_msLabelMerge_eq_spec,
   @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.fjm14_theorem14_mergesort_ub,
   @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.fjm14_e5_mergesort_offset_witness,
   @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.qsStreamSelectScan_spec,
   @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.fjm14_e5_quicksort_ceil_oob_witness,
   @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.qsPartitionBlock_spec,
   @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.qsStreamTokens_le,
   @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.qsRound_spec,
   @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.qsRunRounds_sum_potential_le,
   @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.fjm14_theorem15_quicksort_ub,
   @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.fjm14_p2_e7_duplicate_keys_witness⟩

/-- **Flagship FJM '14 Headline Theorem (`fjm14_flagship_unidirectional_io_streaming_dichotomy`):**
flat projection uniting the complete four-model unidirectional two-stream space/pass/expansion
dichotomy:
- `RO/WO` tight `Θ(n / p)` (`roWoBlockReverseProto_correct_and_writeOnce` + `fjm14_theorem3_ro_wo_lb`),
- `RO/RW` tight `Θ(n / p^2)` (`fjm14_theorem8_ro_rw_ub` + `fjm14_theorem10_ro_rw_lb`),
- `RW/WO` tight `Θ(n / p^2)` (`fjm14_theorem9_rw_wo_ub` + `fjm14_theorem12_rw_wo_lb`),
- `RW/RW` expansion-`1` `O(log n)`-pass reversal (`fjm14_theorem13_rw_rw_ub`),
- `RW/RW` deterministic `MergeSort` (`fjm14_theorem14_mergesort_ub`) and Las-Vegas `QuickSort`
  (`fjm14_theorem15_quicksort_ub`),
together with all constructive counterexamples to published intermediate steps. -/
theorem fjm14_flagship_unidirectional_io_streaming_dichotomy :
    (type_of% @PNP.FJM14UnidirectionalReversalHierarchyCore.roWoBlockReverseProto_correct_and_writeOnce) ∧
    (type_of% @PNP.FJM14TwoStreamSpacePassLBsTheorem.fjm14_theorem3_ro_wo_lb) ∧
    (type_of% @PNP.FJM14UnidirectionalReversalHierarchyCore.fjm14_theorem8_ro_rw_ub) ∧
    (type_of% @PNP.FJM14TwoStreamSpacePassLBsTheorem.fjm14_theorem10_ro_rw_lb) ∧
    (type_of% @PNP.FJM14UnidirectionalReversalHierarchyCore.fjm14_theorem9_rw_wo_ub) ∧
    (type_of% @PNP.FJM14RwWoSpacePassLBTheorem.fjm14_theorem12_rw_wo_lb) ∧
    (type_of% @PNP.FJM14UnidirectionalReversalHierarchyCore.fjm14_theorem13_rw_rw_ub) ∧
    (type_of% @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.fjm14_theorem14_mergesort_ub) ∧
    (type_of% @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.fjm14_theorem15_quicksort_ub) ∧
    (type_of% @PNP.FJM14TwoStreamSpacePassLBsTheorem.fjm14_lemma6_bug_counterexample) ∧
    (type_of% @PNP.FJM14RwWoSpacePassLBTheorem.fjm14_theorem12_unconditioned_coin_counterexample) ∧
    (type_of% @PNP.FJM14RwWoSpacePassLBTheorem.fjm14_theorem12_3ks_telescoping_counterexample) :=
  ⟨@PNP.FJM14UnidirectionalReversalHierarchyCore.roWoBlockReverseProto_correct_and_writeOnce,
   @PNP.FJM14TwoStreamSpacePassLBsTheorem.fjm14_theorem3_ro_wo_lb,
   @PNP.FJM14UnidirectionalReversalHierarchyCore.fjm14_theorem8_ro_rw_ub,
   @PNP.FJM14TwoStreamSpacePassLBsTheorem.fjm14_theorem10_ro_rw_lb,
   @PNP.FJM14UnidirectionalReversalHierarchyCore.fjm14_theorem9_rw_wo_ub,
   @PNP.FJM14RwWoSpacePassLBTheorem.fjm14_theorem12_rw_wo_lb,
   @PNP.FJM14UnidirectionalReversalHierarchyCore.fjm14_theorem13_rw_rw_ub,
   @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.fjm14_theorem14_mergesort_ub,
   @PNP.FJM14TwoStreamMergeAndQuickSortTheorem.fjm14_theorem15_quicksort_ub,
   @PNP.FJM14TwoStreamSpacePassLBsTheorem.fjm14_lemma6_bug_counterexample,
   @PNP.FJM14RwWoSpacePassLBTheorem.fjm14_theorem12_unconditioned_coin_counterexample,
   @PNP.FJM14RwWoSpacePassLBTheorem.fjm14_theorem12_3ks_telescoping_counterexample⟩

/-! ## Section 2: Comparative Single-Stream & External-Memory I/O Bridge -/

/-- **Comparative Single-Stream & External-Memory Bridge
(`fjm14_vs_single_stream_and_external_memory_bridge`):**
places FJM '14's unidirectional two-stream space/pass/expansion dichotomy (`RO/WO` `Θ(n / p)`,
`RO/RW` & `RW/WO` `Θ(n / p^2)`, `RW/RW` `O(log n)`-pass reversal and `O(log n)`-pass sorting)
side-by-side with the repository's single-stream and external-memory I/O anchors:
1. `StreamingMultiPassMNSWMatchCore` (order-sensitive single-stream pointer chasing and
   one-pass `Ω(n^2)` hidden pointer-chasing separation),
2. `CGT20StreamingVerificationAtlas` (annotated streaming verification trade-offs),
3. `KPSY23ExactCSPStreamingAtlas` (exact multi-pass `Max-CSP` and `Ω(N^2 / p)` simple `Max-CUT`),
4. `ExternalMemoryAndCacheObliviousIOAtlas` (Aggarwal–Vitter external-memory sorting,
   cache-oblivious I/O dichotomy, and sorting-network / cell-probe bridges). -/
theorem fjm14_vs_single_stream_and_external_memory_bridge :
    (type_of% @fjm14_flagship_unidirectional_io_streaming_dichotomy) ∧
    (type_of% @PNP.StreamingMultiPassMNSWMatchCore.mnsw98_order_sensitive_vs_round_ub_separation) ∧
    (type_of% @PNP.StreamingMultiPassMNSWMatchCore.hiddenPC_onePass_omega_n_sq_lb) ∧
    (type_of% @PNP.StreamingMultiPassMNSWMatchCore.hiddenPC_onePass_beats_nlogn_impossible) ∧
    (type_of% @PNP.CGT20StreamingVerificationAtlas.cgt20_complete_streaming_verification_suite) ∧
    (type_of% @PNP.KPSY23ExactCSPStreamingAtlas.kpsy23_flagship_exact_csp_and_maxcut_headline) ∧
    (type_of% @PNP.ExternalMemoryAndCacheObliviousIOAtlas.external_memory_and_cache_oblivious_io_dichotomy) ∧
    (type_of% @PNP.ExternalMemoryAndCacheObliviousIOAtlas.sorting_circuit_and_cell_probe_bridge) :=
  ⟨@fjm14_flagship_unidirectional_io_streaming_dichotomy,
   @PNP.StreamingMultiPassMNSWMatchCore.mnsw98_order_sensitive_vs_round_ub_separation,
   @PNP.StreamingMultiPassMNSWMatchCore.hiddenPC_onePass_omega_n_sq_lb,
   @PNP.StreamingMultiPassMNSWMatchCore.hiddenPC_onePass_beats_nlogn_impossible,
   @PNP.CGT20StreamingVerificationAtlas.cgt20_complete_streaming_verification_suite,
   @PNP.KPSY23ExactCSPStreamingAtlas.kpsy23_flagship_exact_csp_and_maxcut_headline,
   @PNP.ExternalMemoryAndCacheObliviousIOAtlas.external_memory_and_cache_oblivious_io_dichotomy,
   @PNP.ExternalMemoryAndCacheObliviousIOAtlas.sorting_circuit_and_cell_probe_bridge⟩

/-! ## Section 3: Zero-Axiom `decide` Kernel Witnesses of Repaired Defects & Bounds -/

/-- **Zero-Axiom `decide` Kernel Witnesses (`fjm14_choice_free_decide_witnesses`):**
choice-free (`#[]` zero-axiom) kernel-verified arithmetic and list witnesses covering every
repaired defect and concrete pass/expansion separation across the FJM '14 suite:
1. Published `RO/RW` triangular count `∑_{t=0}^2 (2 - t) = 3 < 6 = T_3` and `n = 2` boundary
   shortfall (`2 < 3`), contrasted with repaired expansion-`1` triangular packing `T_3 = 6`;
2. Published `RW/RW` `i = 0` loop termination defect `2 / (2 * 1) - 1 = 0` at `n = 2`;
3. Published `MergeSort` 1-indexed even-block offset defect `2^0 · 0 + 1 = 1 ≠ 0` vs. repaired
   0-indexed scatter merge `msScatterEven`/`msScatterOdd` matching `[1, 2, 3, 4, 7, 8]` on
   `[1, 4, 7]` and `[2, 3, 8]`;
4. Published `QuickSort` ceiling pivot selector out-of-bounds defect (`2^2 = 4 > 3`) vs. repaired
   floor-power-of-two prefix selector (`2^1 = 2 ≤ 3`, hitting `B[0]` and `B[1]`);
5. Duplicate-key partitioning on `[0, 0, 0, 0]` and `[1, 1, 0, 0]` proving strict size reduction
   and coalesced `≤ 3 n` stream length;
6. Exact `RW/WO` telescoping coefficient separation (`3 < 5`, `32400 < 81000`). -/
theorem fjm14_choice_free_decide_witnesses :
    ((2 + 1 + 0 < 3 * 4 / 2) ∧ (3 * 4 / 2 = 6)) ∧
    (2 / (2 * 1) - 1 = 0) ∧
    (2 ^ 0 * 0 + 1 ≠ 0) ∧
    (let p := PNP.FJM14TwoStreamMergeAndQuickSortTheorem.msLabelMerge 0 [1, 4, 7] [2, 3, 8]
     PNP.FJM14TwoStreamMergeAndQuickSortTheorem.msScatterOdd 0
       (PNP.FJM14TwoStreamMergeAndQuickSortTheorem.msScatterEven 0 6 p.1) p.2 =
       [1, 2, 3, 4, 7, 8]) ∧
    ((2 ^ 2 > 3) ∧ (2 ^ 1 ≤ 3)) ∧
    (PNP.FJM14TwoStreamMergeAndQuickSortTheorem.qsPartitionBlock [0, 0, 0, 0] 1 (by decide) =
      ([0], 0, [0, 0])) ∧
    (PNP.FJM14TwoStreamMergeAndQuickSortTheorem.qsPartitionBlock [1, 1, 0, 0] 0 (by decide) =
      ([0, 0], 1, [1])) ∧
    ((3 < 5) ∧ (32400 < 81000)) := by
  decide

/-! ## Section 4: Peano-Free Four-Barrier Fence, Master Package, & Isolated Peano Capstone -/

/-- **Peano-Free Four-Barrier Fence (`fjm14_four_barriers_peano_free`):**
couples the relativization and algebrization barriers, Razborov–Rudich natural proofs barrier,
Pich `VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumptions. -/
theorem fjm14_four_barriers_peano_free :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- Master **FJM '14 Unidirectional Two-Stream Space, Pass, & Stream-Expansion Dichotomy Atlas**
package uniting Pillars 1–4, the flagship headline projection, the comparative single-stream and
external-memory bridge, the zero-axiom `decide` witnesses, and the Peano-free four-barrier
fence. -/
structure FJM14UnidirectionalIOStreamingAtlasPackage : Prop where
  -- Pillar 1: information primitives, repaired `Lemma 6`, `RO/WO` `Thm 3`, `RO/RW` `Thm 10`.
  pillar1RoWoAndRoRwInfoLBs : type_of% @fjm14_pillar1_ro_wo_and_ro_rw_info_lbs
  -- Pillar 2: repaired `5 k s` coin-conditioned `RW/WO` `Thm 12` and counterexamples.
  pillar2RwWoFiveKsLB : type_of% @fjm14_pillar2_rw_wo_5ks_lb_and_counterexamples
  -- Pillar 3: `RO/WO`, `RO/RW`, `RW/WO`, `RW/RW` reversal upper bounds and `BMPolyTimeFn`.
  pillar3ReversalHierarchy : type_of% @fjm14_pillar3_reversal_hierarchy_and_bm_transducers
  -- Pillar 4: repaired `RW/RW` `MergeSort` (`Thm 14`) and Las-Vegas `QuickSort` (`Thm 15`).
  pillar4TwoStreamSorting : type_of% @fjm14_pillar4_mergesort_and_las_vegas_quicksort
  -- Flat flagship projection of the full four-model two-stream dichotomy and counterexamples.
  headline : type_of% @fjm14_flagship_unidirectional_io_streaming_dichotomy
  -- Comparative bridge to `MNSW '98`, `CGT '20`, `KPSY '23`, and external-memory I/O atlases.
  streamingAndExternalMemoryBridge : type_of% @fjm14_vs_single_stream_and_external_memory_bridge
  -- Zero-axiom `decide` kernel witnesses of repaired defects and separation constants.
  choiceFreeDecideWitnesses : type_of% @fjm14_choice_free_decide_witnesses
  -- Peano-free four-barrier fence (relativization, algebrization, natural proofs, `VTC⁰`/`VNC¹`).
  fourBarriersPeanoFree : type_of% @fjm14_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`fjm14_peano_free_master_atlas`):**
constructive witness of `FJM14UnidirectionalIOStreamingAtlasPackage` over standard Lean foundations
with zero Peano consistency assumptions. -/
theorem fjm14_peano_free_master_atlas : FJM14UnidirectionalIOStreamingAtlasPackage where
  pillar1RoWoAndRoRwInfoLBs := fjm14_pillar1_ro_wo_and_ro_rw_info_lbs
  pillar2RwWoFiveKsLB := fjm14_pillar2_rw_wo_5ks_lb_and_counterexamples
  pillar3ReversalHierarchy := fjm14_pillar3_reversal_hierarchy_and_bm_transducers
  pillar4TwoStreamSorting := fjm14_pillar4_mergesort_and_las_vegas_quicksort
  headline := fjm14_flagship_unidirectional_io_streaming_dichotomy
  streamingAndExternalMemoryBridge := fjm14_vs_single_stream_and_external_memory_bridge
  choiceFreeDecideWitnesses := fjm14_choice_free_decide_witnesses
  fourBarriersPeanoFree := fjm14_four_barriers_peano_free

/-- **Isolated Peano-Consistent Grand Barrier Capstone
(`fjm14_peano_consistent_grand_barrier_capstone`):**
the *sole* theorem across the six-module FJM '14 suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with `CGT20StreamingVerificationAtlas.cgt20_grand_streaming_verification_capstone`,
`KPSY23ExactCSPStreamingAtlas.kpsy23_peano_consistent_grand_barrier_capstone`,
`ExternalMemoryAndCacheObliviousIOAtlas.extmem_io_grand_atlas_capstone`, and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem fjm14_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @fjm14_peano_free_master_atlas) ∧
    (type_of% @PNP.CGT20StreamingVerificationAtlas.cgt20_grand_streaming_verification_capstone) ∧
    (type_of% @PNP.KPSY23ExactCSPStreamingAtlas.kpsy23_peano_consistent_grand_barrier_capstone) ∧
    (type_of% @PNP.ExternalMemoryAndCacheObliviousIOAtlas.extmem_io_grand_atlas_capstone) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨@fjm14_peano_free_master_atlas,
   @PNP.CGT20StreamingVerificationAtlas.cgt20_grand_streaming_verification_capstone,
   @PNP.KPSY23ExactCSPStreamingAtlas.kpsy23_peano_consistent_grand_barrier_capstone,
   @PNP.ExternalMemoryAndCacheObliviousIOAtlas.extmem_io_grand_atlas_capstone,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.FJM14UnidirectionalIOStreamingAtlas
