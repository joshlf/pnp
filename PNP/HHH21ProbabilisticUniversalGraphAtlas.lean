/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GrandBarrierSynthesis
import PNP.HHH21DiscrepancyMatrixCore
import PNP.HHH21FourForestEQProtocolCore
import PNP.HHH21StableMatrixCounterexampleTheorem

/-!
# Probabilistic Universal Graph Conjecture Refutation Atlas (`HHH21`)

Zero-Mathlib capstone synthesis of Lianna Hambardzumyan, Hamed Hatami, and Pooya Hatami,
*"A counter-example to the probabilistic universal graph conjecture via randomized communication
complexity"* (`https://arxiv.org/abs/2111.10436`; *Discrete Applied Mathematics*,
`https://doi.org/10.1016/j.dam.2022.07.023`, Section 4.3), assembling:

1. **Pillar 1 — Discrepancy Lower Bounds, `NormProtocol` Counting, & Row-Zeroing IVT
   (`PNP.HHH21DiscrepancyMatrixCore`):**
   - `MatSeq`, hereditary closure `InClosure`, stability `IsStable`, and `randCCThird := R_{1/3}`.
   - Discrepancy lower bounds `randCCThird_discrepancy_mul_lb` and `randComm_discrepancy_log_lb`.
   - Normalized protocol tree counting `|NormProtocol n c| = 2^{(n + 2) 2^c - (n + 1)}` and
     pure-rational `(2 / 3, 3 / 2)` Markov amplification (`prop2_3_randCC_matrix_count_le`).
   - Row-zeroing discrete intermediate value theorem (`row_zeroing_discrete_ivt`).
2. **Pillar 2 — `4`-Forest Peeling, `GT₁₆` Exclusion, & `41`-Bit `ipBit` EQ Protocol
   (`PNP.HHH21FourForestEQProtocolCore`):**
   - Bipartite `4`-forest decomposition (`sparsePeelable_to_fourForests`), acyclicity, and exact
     edge bound `4 * (a + b - 1)`.
   - Exact `GT_k` edge count `k * (k + 1) / 2`, refuting `4`-forest coverage at `GT₁₆` (`136 > 124`)
     and `GT₁₅` (`120 > 116`) while highlighting `GT₁₄` (`105 ≤ 108`), giving
     `isStable_of_submatrix_sparse` without external `GT_k` lower bounds.
   - Disjoint star/isolated-vertex layer identifiers (`starLayer_id_eq_iff`) and the `41`-bit
     randomized `ipBit` EQ protocol (`sparsePeelable_hasRandCCCost_41`).
3. **Pillar 3 — `Theorem 3.1`, `Theorem 1.2`, `|cl(M)_n| ≤ 2^{O(n log n)}`, & Refutations
   (`PNP.HHH21StableMatrixCounterexampleTheorem`):**
   - Exact slice conditioning, two-sided MGF Chernoff discrepancy bound, `r ≤ n / 2` guard, and
     factorial-free `5`-ones-per-row/column union bound (`bad_disc_count_lt`, `bad_fiveOnes_count_lt`).
   - Main parameter theorem `hhh21_theorem_3_1`, main separation theorem `hhh21_theorem_1_2`
     (`probabilistic_universal_graph_conjecture_refuted`), and intermediate `o(log log n)` witness
     `hhh21_intermediate_gap_witness` (`hereditary_gap_conjecture_refuted`).
4. **Concrete `decide` Witnesses, Peano-Free Master Atlas, & Isolated Peano Capstone
   (`Sections 1–3`):**
   - Verifies exact numeric thresholds (`GT₁₆` / `GT₁₅` / `GT₁₄`, `8 * 5 + 1 = 41`, Markov
     amplification numerics, and `n ≥ 256` bounds) via `decide`.
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
     `hhh21_peano_consistent_grand_barrier_capstone`.

## References

- Lianna Hambardzumyan, Hamed Hatami, and Pooya Hatami (2022), *A counter-example to the
  probabilistic universal graph conjecture via randomized communication complexity*,
  *Discrete Applied Mathematics*, `https://doi.org/10.1016/j.dam.2022.07.023`;
  `https://arxiv.org/abs/2111.10436`.
- Nathaniel Harms, Sebastian Wild, and Viktor Zamaraev (2022), *Randomized communication and the
  implicit graph conjecture*, *54th ACM STOC*.
-/

set_option autoImplicit false

namespace PNP.HHH21ProbabilisticUniversalGraphAtlas

open PNP.HHH21DiscrepancyMatrixCore
open PNP.HHH21FourForestEQProtocolCore
open PNP.HHH21StableMatrixCounterexampleTheorem

/-! ## Section 1: Concrete `decide` Threshold & Protocol Witnesses -/

/-- Exact edge-count boundary separating `GT₁₄` (`105 ≤ 108`) from `GT₁₅` (`120 > 116`) and
`GT₁₆` (`136 > 124`) against `4`-forest bipartite edge ceilings. -/
theorem gt16_vs_fourForest_edge_witness :
    edgeCount (greaterThanMat 16) = 136 ∧ 4 * (16 + 16 - 1) = 124 ∧ 124 < 136 ∧
    edgeCount (greaterThanMat 15) = 120 ∧ 4 * (15 + 15 - 1) = 116 ∧ 116 < 120 ∧
    edgeCount (greaterThanMat 14) = 105 ∧ 4 * (14 + 14 - 1) = 108 ∧ 105 ≤ 108 := by
  rw [edgeCount_greaterThanMat 16, edgeCount_greaterThanMat 15, edgeCount_greaterThanMat 14]
  decide

/-- Concrete cost and error arithmetic for the `8`-layer `5`-bit `ipBit` protocol (`40 + 1 = 41`,
union error `8 / 32 = 1 / 4 ≤ 1 / 3`) and `4 × 4` Greater-Than sanity checks. -/
theorem eightLayer_fiveBit_ipBit_protocol_witness :
    8 * 5 + 1 = 41 ∧ 3 * 8 ≤ 2 ^ 5 ∧ 5 ≤ 2 ^ 30 ∧
    edgeCount (greaterThanMat 4) = 10 ∧
    greaterThanMat 4 ⟨1, by decide⟩ ⟨3, by decide⟩ = true ∧
    greaterThanMat 4 ⟨3, by decide⟩ ⟨1, by decide⟩ = false := by
  rw [edgeCount_greaterThanMat 4]
  decide

/-- Pure-rational Markov amplification, slice-conditioning polynomial threshold, and discrete IVT
minimum-cost boundaries verified by kernel `decide`. -/
theorem markov_mode_and_parameter_witness :
    2 * 17 ^ 13 < 18 ^ 13 ∧
    16 * 17 ^ 54 < 18 ^ 54 ∧
    6 * (19 ^ 2 + 1) < 2 ^ (5 * 19) ∧
    7 * 81 ≤ 2 ^ 10 ∧
    81 < 256 ∧
    max (0 + 1) 2 = 2 ∧
    max (1 + 1) 2 = 2 := by
  decide

/-! ## Section 2: Conjecture Refutations, Pillars, & Peano-Free Master Atlas -/

/-- Formalization of the **Probabilistic Universal Graph Conjecture** (`Conjecture 1.1` of `HHH21`,
from Harms, Wild, and Zamaraev): a Boolean matrix sequence `M : MatSeq` has `O(1)` randomized
communication complexity if and only if `M` is stable and `|cl(M)_n| ≤ 2^{O(n log n)}`. -/
def ProbabilisticUniversalGraphConjecture : Prop :=
  ∀ M : MatSeq,
    (∃ C : Nat, ∀ n : Nat, randCCThird (M n) ≤ C) ↔
      (IsStable M ∧ ∃ C : Nat, ∀ n ≥ 2, closureCard M n ≤ 2 ^ (C * n * Nat.log 2 n))

/-- **Refutation of Conjecture 1.1 (`Theorem 1.2`):**
The Probabilistic Universal Graph Conjecture is false, directly witnessed by `hhh21_theorem_1_2`. -/
theorem probabilistic_universal_graph_conjecture_refuted :
    ¬ ProbabilisticUniversalGraphConjecture := by
  intro hconj
  obtain ⟨M, hstab, _, _, hcl, hunb⟩ := hhh21_theorem_1_2
  exact hunb ((hconj M).mpr ⟨hstab, 2 ^ 49, hcl⟩)

/-- Formalization of the **Hereditary Randomized Communication Gap Conjecture** (`O(1)` vs.
`Ω(log log n)` on hereditary closures with stability and `2^{O(n log n)}` speed). -/
def HereditaryGapConjecture : Prop :=
  ∀ M : MatSeq, IsHereditary (fun F => InClosure M F) →
    IsStable M →
    (∃ C : Nat, ∀ n ≥ 2, closureCard M n ≤ 2 ^ (C * n * Nat.log 2 n)) →
    (∃ B : Nat, ∀ (n : Nat) (F : BoolMat n n), InClosure M F → randCCThird F ≤ B) ∨
    (∃ K N : Nat, 1 ≤ K ∧ ∀ n ≥ N, ∃ F : BoolMat n n,
      InClosure M F ∧ Nat.log 2 (Nat.log 2 n) ≤ K * randCCThird F)

/-- **Refutation of the `O(1)` vs. `Ω(log log n)` Gap Conjecture:**
Stable `2^{O(n log n)}`-speed hereditary matrix closures need neither satisfy `R(cl(M)) = O(1)` nor
`R(cl(M)_n) = Ω(log log n)`, witnessed by `hhh21_intermediate_gap_witness`. -/
theorem hereditary_gap_conjecture_refuted :
    ¬ HereditaryGapConjecture := by
  intro hgap
  obtain ⟨M, hstab, hcl, _, hnot_const, hnot_loglog⟩ := hhh21_intermediate_gap_witness
  rcases hgap M (inClosure_isHereditary M) hstab ⟨2 ^ 49, hcl⟩ with h1 | h2
  · exact hnot_const h1
  · exact hnot_loglog h2

/-- **Pillar 1 (`hhh21_pillar1_discrepancy_and_counting_core`):**
Bundles submatrix monotonicity of `R_{1/3}`, discrepancy lower bounds, exact `NormProtocol` counting,
Proposition 2.3 derandomization, and the row-zeroing discrete IVT. -/
theorem hhh21_pillar1_discrepancy_and_counting_core :
    (type_of% @inClosure_isHereditary) ∧
    (type_of% @mem_inClosure_self) ∧
    (type_of% @randCCThird_le_clog) ∧
    (type_of% @randCCThird_le_of_isSubmatrix) ∧
    (type_of% @randCCThird_zero_mat) ∧
    (type_of% @randCCThird_discrepancy_mul_lb) ∧
    (type_of% @lt_randCCThird_of_rectDisc_lt) ∧
    (type_of% @randComm_discrepancy_log_lb) ∧
    (type_of% @card_normProtocol_eq) ∧
    (type_of% @prop2_3_randCC_matrix_count_le) ∧
    (type_of% @zeroRow_randCCThird_step) ∧
    (type_of% @row_zeroing_discrete_ivt) :=
  ⟨@inClosure_isHereditary,
   @mem_inClosure_self,
   @randCCThird_le_clog,
   @randCCThird_le_of_isSubmatrix,
   @randCCThird_zero_mat,
   @randCCThird_discrepancy_mul_lb,
   @lt_randCCThird_of_rectDisc_lt,
   @randComm_discrepancy_log_lb,
   @card_normProtocol_eq,
   @prop2_3_randCC_matrix_count_le,
   @zeroRow_randCCThird_step,
   @row_zeroing_discrete_ivt⟩

/-- **Pillar 2 (`hhh21_pillar2_four_forest_eq_core`):**
Bundles bipartite forest acyclicity and edge bounds, inductive `4`-forest peeling, `GT₁₆`
exclusion, `isStable_of_submatrix_sparse`, isolated-vertex-safe star-layer IDs, and the `41`-bit
`ipBit` randomized EQ protocol for sparse-peelable matrices. -/
theorem hhh21_pillar2_four_forest_eq_core :
    (type_of% @isBipartiteForest_noCycle) ∧
    (type_of% @isBipartiteForest_edgeCount_le) ∧
    (type_of% @isSparsePeelable_of_le) ∧
    (type_of% @sparsePeelable_to_fourForests) ∧
    (type_of% @edgeCount_greaterThanMat) ∧
    (type_of% @gt16_not_fourForests) ∧
    (type_of% @gt15_not_fourForests) ∧
    (type_of% @gt14_edgeCount_le_fourForest_bound) ∧
    (type_of% @isStable_of_submatrix_sparse) ∧
    (type_of% @starLayer_id_eq_iff) ∧
    (type_of% @fourForests_hasRandCCCost_41) ∧
    (type_of% @sparsePeelable_hasRandCCCost_41) :=
  ⟨@isBipartiteForest_noCycle,
   @isBipartiteForest_edgeCount_le,
   @isSparsePeelable_of_le,
   @sparsePeelable_to_fourForests,
   @edgeCount_greaterThanMat,
   @gt16_not_fourForests,
   @gt15_not_fourForests,
   @gt14_edgeCount_le_fourForest_bound,
   @isStable_of_submatrix_sparse,
   @starLayer_id_eq_iff,
   @fourForests_hasRandCCCost_41,
   @sparsePeelable_hasRandCCCost_41⟩

/-- **Pillar 3 (`hhh21_pillar3_counterexample_and_refutations`):**
Bundles exact slice conditioning, two-sided MGF Chernoff tails, discrepancy and `5`-ones bad-event
bounds, `Theorem 3.1`, factorial-speed closure counting, `Theorem 1.2`, the intermediate growth
witness, and refutations of both conjectures. -/
theorem hhh21_pillar3_counterexample_and_refutations :
    (type_of% @slice_conditioning_bound) ∧
    (type_of% @bern_chernoff_rect_abs_tail) ∧
    (type_of% @rectDisc_lt_of_rectCount_dev_lt) ∧
    (type_of% @bad_disc_count_lt) ∧
    (type_of% @bad_fiveOnes_count_lt) ∧
    (type_of% @hhh21_existence_fixed_n) ∧
    (type_of% @closureCard_le_of_sqrt_submatrix_41) ∧
    (type_of% @hhh21_theorem_3_1) ∧
    (type_of% @hhh21_theorem_1_2) ∧
    (type_of% @hhh21_intermediate_gap_witness) ∧
    (type_of% @probabilistic_universal_graph_conjecture_refuted) ∧
    (type_of% @hereditary_gap_conjecture_refuted) :=
  ⟨@slice_conditioning_bound,
   @bern_chernoff_rect_abs_tail,
   @rectDisc_lt_of_rectCount_dev_lt,
   @bad_disc_count_lt,
   @bad_fiveOnes_count_lt,
   @hhh21_existence_fixed_n,
   @closureCard_le_of_sqrt_submatrix_41,
   @hhh21_theorem_3_1,
   @hhh21_theorem_1_2,
   @hhh21_intermediate_gap_witness,
   @probabilistic_universal_graph_conjecture_refuted,
   @hereditary_gap_conjecture_refuted⟩

/-- Master **Probabilistic Universal Graph Conjecture Refutation (`HHH21`) Atlas** package
uniting Pillars 1–3, concrete `decide` witnesses, and choice-free unconditional separations over
standard Lean foundations without Peano consistency hypotheses. -/
structure HHH21UniversalGraphAtlasPackage : Prop where
  -- Pillar 1: Discrepancy bounds, `NormProtocol` counting, `Prop. 2.3`, and row-zeroing IVT.
  pillar1DiscrepancyAndCounting : type_of% @hhh21_pillar1_discrepancy_and_counting_core
  -- Pillar 2: Bipartite `4`-forest peeling, `GT₁₆` exclusion, and `41`-bit `ipBit` EQ protocol.
  pillar2FourForestEQ : type_of% @hhh21_pillar2_four_forest_eq_core
  -- Pillar 3: `Theorem 3.1`, `Theorem 1.2`, intermediate gap witness, and conjecture refutations.
  pillar3CounterexampleAndRefutations : type_of% @hhh21_pillar3_counterexample_and_refutations
  -- Concrete edge-count boundary comparing `GT₁₄`, `GT₁₅`, and `GT₁₆` against `4`-forest bounds.
  gt16EdgeWitness : type_of% @gt16_vs_fourForest_edge_witness
  -- Concrete `41`-bit `ipBit` EQ protocol arithmetic and `4 × 4` `GT` checks.
  protocolWitness : type_of% @eightLayer_fiveBit_ipBit_protocol_witness
  -- Concrete Markov amplification and discrete IVT parameter checks.
  markovWitness : type_of% @markov_mode_and_parameter_witness
  -- Choice-free constructive separations from `GrandBarrierSynthesis`.
  choiceFreeSeparations :
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free

/-- **Peano-Free Master Atlas (`hhh21_peano_free_master_atlas`):**
Witness of `HHH21UniversalGraphAtlasPackage` proved cleanly under standard Lean foundations with
zero Peano consistency hypotheses. -/
theorem hhh21_peano_free_master_atlas : HHH21UniversalGraphAtlasPackage where
  pillar1DiscrepancyAndCounting := hhh21_pillar1_discrepancy_and_counting_core
  pillar2FourForestEQ := hhh21_pillar2_four_forest_eq_core
  pillar3CounterexampleAndRefutations := hhh21_pillar3_counterexample_and_refutations
  gt16EdgeWitness := gt16_vs_fourForest_edge_witness
  protocolWitness := eightLayer_fiveBit_ipBit_protocol_witness
  markovWitness := markov_mode_and_parameter_witness
  choiceFreeSeparations :=
    @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free

/-! ## Section 3: Strictly Isolated Peano-Consistent Grand Barrier Capstone -/

/-- **Isolated Peano-Consistent Grand Barrier Capstone (`hhh21_peano_consistent_grand_barrier_capstone`):**
The *sole* theorem across the `HHH21` four-module suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem hhh21_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @hhh21_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨@hhh21_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.HHH21ProbabilisticUniversalGraphAtlas
