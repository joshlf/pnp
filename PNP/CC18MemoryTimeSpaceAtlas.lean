/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CC18MultiOutputBPAndFind1Core
import PNP.CC18PairwiseEqualityAdversaryCore
import PNP.CC18MemoryTimeSpaceTradeoffTheorem
import PNP.BSSV03EmbeddedRectangleCore
import PNP.BSSV03SuperlinearTimeSpaceLBTheorem
import PNP.RandomizedBPTimeSpaceBSSV03Atlas
import PNP.Dinur23RandomQueryBPLowerBounds
import PNP.RandomizedQueryAndCommCore
import PNP.HeytingFPBinaryBridge
import PNP.HL25DecisionTreeAndSmallBiasBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
/-!
# Atlas: Multi-Output Branching-Program Time-Space Tradeoffs for `Memory` & `Find1` (`CC18`)

Unified pure `PNP.*` capstone for Amit Chakrabarti & Yining Chen, *"Time-Space Tradeoffs for the
Memory Game"*, Dartmouth CS `TR2018-860`, `arXiv:1712.01330v2` (`https://arxiv.org/abs/1712.01330`,
`https://doi.org/10.48550/arXiv.1712.01330`):
1. `MultiOutQBP.toSingleBitQBP` carrier bridge + `CC18MemoryTimeSpacePackage` &
   `cc18_memory_timespace_atlas` (`Thm 1` det/LV, `Thm 2` bipartite/general/Blind-Player + `Prop 1` +
   `ValQueryDT` `2n - 1` contrast + `K_6` witness, hypergeometric `Lem 4` + `n = 2` witness, repaired
   card-index `Lem 5`, read floor `n ≤ T`, & `Thm 3` det/LV across ALL `R ≥ n`).
2. Multi-output search (`ST = Ω(n²)`, `ST² = Ω(n³)`) vs single-bit decision BP & Yao minimax anchors
   (`BSSV03EmbeddedRectangleCore`, `BSSV03SuperlinearTimeSpaceLBTheorem`,
   `RandomizedBPTimeSpaceBSSV03Atlas`, `Dinur23RandomQueryBPLowerBounds`, `RandomizedQueryAndCommCore`).
3. Constructive `Type 0` clocked `BinaryMachine` deciders (`HeytingFPBinaryBridge`, pure `BM`),
   kernel-checked `decide` witnesses, Peano-free 4-barriers, and isolated Peano capstone.
-/
set_option autoImplicit false
namespace PNP.CC18MemoryTimeSpaceAtlas
open PNP.CC18MultiOutputBPAndFind1Core
open PNP.CC18MultiOutputBPAndFind1Core.StageDT
open PNP.CC18PairwiseEqualityAdversaryCore
open PNP.CC18MemoryTimeSpaceTradeoffTheorem

/-! ## Section 1: Multi-Output -> Single-Bit `QBP` Carrier Bridge & Unified `CC18` Package -/
/-- Project any multi-output branching program `P : MultiOutQBP N D Out St` and final acceptance map
`acc : St → Bool` onto a single-bit decision branching program `PNP.BSSV03.QBP N D St`. -/
def toSingleBitQBP {N : Nat} {D Out St : Type*} (P : MultiOutQBP N D Out St) (acc : St → Bool) :
    PNP.BSSV03.QBP N D St where
  start := P.start
  query := P.query
  next := P.next
  accept := acc
/-- `toSingleBitQBP` preserves the exact state trajectory `run` at every step `t`. -/
theorem toSingleBitQBP_run {N : Nat} {D Out St : Type*} (P : MultiOutQBP N D Out St) (acc : St → Bool)
    (x : Fin N → D) : ∀ t : Nat, (toSingleBitQBP P acc).run x t = P.run x t
  | 0 => rfl
  | t + 1 => by
      change P.next t ((toSingleBitQBP P acc).run x t) (x (P.query t ((toSingleBitQBP P acc).run x t))) =
        P.next (0 + t) (P.run x t) (x (P.query (0 + t) (P.run x t)))
      rw [toSingleBitQBP_run P acc x t, Nat.zero_add]
/-- `toSingleBitQBP` preserves the exact final output `eval T x = acc (P.run x T)`. -/
theorem toSingleBitQBP_eval {N : Nat} {D Out St : Type*} (P : MultiOutQBP N D Out St) (acc : St → Bool)
    (T : Nat) (x : Fin N → D) : (toSingleBitQBP P acc).eval T x = acc (P.run x T) :=
  congrArg acc (toSingleBitQBP_run P acc x T)
/-- `toSingleBitQBP` preserves the exact space bound `HasSpace S` (`|St| ≤ 2 ^ S`). -/
theorem toSingleBitQBP_hasSpace {N S : Nat} {D Out St : Type*} [Fintype St]
    (P : MultiOutQBP N D Out St) (_acc : St → Bool) :
    P.HasSpace S ↔ PNP.BSSV03.QBP.HasSpace (St := St) S := Iff.rfl
/-- Complete zero-black-box formalized package of Chakrabarti–Chen (`TR2018-860` /
`arXiv:1712.01330v2`), uniting `Find1` (`Theorem 1` deterministic & Las Vegas, dummy-card path padding,
rational falling-factorial tail, `[CC18-E1]` & `[CC18-E7]` refutations), Pairwise-Equality Comparison
Query Trees (`Theorem 2` bipartite & general `C(n, 2)` / `n(n - 1)`, `2n - 1` value-query contrast,
Blind-Player `Θ(n² log n)` `Theorem 2` & `Proposition 1`, `K_6` `n = 3` witness), and `Memory`
(`ValidMemoryInputs n R` across ALL `R ≥ n`, hypergeometric `Lemma 4` + `n = 2` `1/3` witness, repaired
card-index `Lemma 5` with zero `R - r` division + `[CC18-E2]` overlap zero, read floor `n ≤ T`, and
`Theorem 3` `S T² = Ω(n³)` deterministic & Las Vegas). -/
structure CC18MemoryTimeSpacePackage : Prop where
  outputsList_eq_flatMap_stages_field : type_of% @MultiOutQBP.outputsList_eq_flatMap_stages.{0, 0, 0}
  padStageDT_spec_field : type_of% @padStageDT_spec.{0, 0}
  uniform_noRepeat_word_dist_eq_field : type_of% @uniform_noRepeat_word_dist_eq.{0, 0}
  pad_hit_card_le_firstR_field : type_of% @pad_hit_card_le_firstR.{0, 0}
  e7_repeated_query_refutation : type_of% @cc18_e7_repeated_query_refutation
  t_pow_div_12_fact_lt_quarter_pow_field : type_of% @t_pow_div_12_fact_lt_quarter_pow
  find1_falling_factorial_tail : type_of% @cc18_find1_falling_factorial_tail
  e1_small_S_refutation : type_of% @cc18_e1_small_S_refutation
  find1_shallow_stage_unproductive : type_of% @cc18_find1_shallow_stage_unproductive.{0}
  orderedFind1_nine_tenths_time_lb_field : type_of% @orderedFind1_nine_tenths_time_lb.{0}
  thm1_orderedFind1_9_10 : type_of% @cc18_thm1_orderedFind1_9_10_timespace_lb.{0}
  thm1_find1_det : type_of% @cc18_thm1_find1_det_timespace_lb.{0}
  card_bipartiteMatchings_field : type_of% @PerfectMatching.card_bipartiteMatchings
  card_allMatchings_field : type_of% @PerfectMatching.card_allMatchings
  knowledgeGraph_one_extendable_field : type_of% @EqQueryDT.knowledgeGraph_one_extendable
  thm2_eqQuery_bipartite_lb : type_of% @EqQueryDT.cc18_thm2_eqQuery_bipartite_lb
  thm2_eqQuery_general_lb : type_of% @EqQueryDT.cc18_thm2_eqQuery_general_lb
  thm2_eqQuery_bipartite_ub : type_of% @EqQueryDT.cc18_thm2_eqQuery_bipartite_ub
  valQuery_ub : type_of% @ValQueryDT.cc18_valQuery_ub
  valQuery_lb : type_of% @ValQueryDT.cc18_valQuery_lb
  thm2_blind_player_lb : type_of% @BlindPlayerStrategy.cc18_thm2_blind_player_lb.{0}
  prop1_blind_player_ub : type_of% @BlindPlayerStrategy.cc18_prop1_blind_player_ub
  thm2_k6_n3_witness : type_of% @cc18_thm2_k6_n3_witness
  lasVegas_markov_yao_det_extraction_field : type_of% @LasVegasMultiOutQBP.lasVegas_markov_yao_det_extraction.{0, 0, 0}
  thm1_find1_las_vegas : type_of% @cc18_thm1_find1_las_vegas_timespace_lb.{0}
  card_decksOf_eq_field : type_of% @card_decksOf_eq
  card_validMemoryInputs_field : type_of% @card_validMemoryInputs
  card_image_add_matchedPairsIn_field : type_of% @card_image_add_matchedPairsIn
  memory_pair_hypergeometric_ub_field : type_of% @memory_pair_hypergeometric_ub
  lem4_memory_pair_tail : type_of% @cc18_lem4_memory_pair_tail.{0}
  lem4_tight_n2_witness : type_of% @cc18_lem4_tight_n2_witness
  card_goodPerm_mul_le_field : type_of% @card_goodPerm_mul_le
  card_fiber_claimed_pairs_mul_le_field : type_of% @card_fiber_claimed_pairs_mul_le.{0}
  e2_overlapping_pairs_zero : type_of% @cc18_e2_overlapping_pairs_zero
  lem5_shallow_stage_unproductive : type_of% @cc18_lem5_shallow_stage_unproductive
  memory_nine_tenths_time_lb_field : type_of% @memory_nine_tenths_time_lb.{0}
  thm3_memory_9_10 : type_of% @cc18_thm3_memory_9_10_timespace_lb.{0}
  thm3_memory_det : type_of% @cc18_thm3_memory_det_timespace_lb.{0}
  thm3_memory_las_vegas : type_of% @cc18_thm3_memory_las_vegas_timespace_lb.{0}
/-- Master witness of `CC18MemoryTimeSpacePackage` using standard Lean axioms only. -/
theorem cc18_memory_timespace_atlas : CC18MemoryTimeSpacePackage :=
  ⟨@MultiOutQBP.outputsList_eq_flatMap_stages.{0, 0, 0}, @padStageDT_spec.{0, 0},
   @uniform_noRepeat_word_dist_eq.{0, 0}, @pad_hit_card_le_firstR.{0, 0}, @cc18_e7_repeated_query_refutation,
   @t_pow_div_12_fact_lt_quarter_pow, @cc18_find1_falling_factorial_tail, @cc18_e1_small_S_refutation,
   @cc18_find1_shallow_stage_unproductive.{0}, @orderedFind1_nine_tenths_time_lb.{0},
   @cc18_thm1_orderedFind1_9_10_timespace_lb.{0}, @cc18_thm1_find1_det_timespace_lb.{0},
   @PerfectMatching.card_bipartiteMatchings, @PerfectMatching.card_allMatchings,
   @EqQueryDT.knowledgeGraph_one_extendable, @EqQueryDT.cc18_thm2_eqQuery_bipartite_lb,
   @EqQueryDT.cc18_thm2_eqQuery_general_lb, @EqQueryDT.cc18_thm2_eqQuery_bipartite_ub,
   @ValQueryDT.cc18_valQuery_ub, @ValQueryDT.cc18_valQuery_lb, @BlindPlayerStrategy.cc18_thm2_blind_player_lb.{0},
   @BlindPlayerStrategy.cc18_prop1_blind_player_ub, @cc18_thm2_k6_n3_witness,
   @LasVegasMultiOutQBP.lasVegas_markov_yao_det_extraction.{0, 0, 0}, @cc18_thm1_find1_las_vegas_timespace_lb.{0},
   @card_decksOf_eq, @card_validMemoryInputs, @card_image_add_matchedPairsIn, @memory_pair_hypergeometric_ub,
   @cc18_lem4_memory_pair_tail.{0}, @cc18_lem4_tight_n2_witness, @card_goodPerm_mul_le,
   @card_fiber_claimed_pairs_mul_le.{0}, @cc18_e2_overlapping_pairs_zero, @cc18_lem5_shallow_stage_unproductive,
   @memory_nine_tenths_time_lb.{0}, @cc18_thm3_memory_9_10_timespace_lb.{0},
   @cc18_thm3_memory_det_timespace_lb.{0}, @cc18_thm3_memory_las_vegas_timespace_lb.{0}⟩

/-! ## Section 2: Multi-Output Search vs Single-Bit Decision BP & Yao Minimax Contrast Bridge -/
/-- **Multi-Output Search vs Single-Bit Decision BP & Yao Minimax Bridge:**
Contrasts `CC18`'s multi-output search tradeoffs (`Find1` `ST = Ω(n²)`, `Memory` `ST² = Ω(n³)`,
Blind-Player `ST = Θ(n² log n)`, and `EqQueryDT` `C(n, 2)` vs `ValQueryDT` `2n - 1`) — coupled via
the exact `toSingleBitQBP` carrier projection — against the published single-bit decision branching
program lower bounds (`BSSV03` embedded-rectangle decomposition and quadratic-form `T > C n`
tradeoffs, `Dinur23` random-query BP `Majority` `Ω(n²)` tradeoffs) and `RandomizedQueryAndCommCore`'s
Yao minimax theorems (`finite_yao_minimax`, `minimax_randDT_iff_distDT`). -/
theorem cc18_singlebit_bp_and_yao_contrast_bridge :
    type_of% @toSingleBitQBP_run.{0, 0, 0} ∧ type_of% @toSingleBitQBP_eval.{0, 0, 0} ∧
    type_of% @toSingleBitQBP_hasSpace.{0, 0, 0} ∧ type_of% @cc18_thm1_find1_det_timespace_lb.{0} ∧
    type_of% @cc18_thm1_find1_las_vegas_timespace_lb.{0} ∧ type_of% @cc18_thm3_memory_det_timespace_lb.{0} ∧
    type_of% @cc18_thm3_memory_las_vegas_timespace_lb.{0} ∧
    type_of% @BlindPlayerStrategy.cc18_thm2_blind_player_lb.{0} ∧
    type_of% @BlindPlayerStrategy.cc18_prop1_blind_player_ub ∧
    type_of% @EqQueryDT.cc18_thm2_eqQuery_bipartite_lb ∧ type_of% @ValQueryDT.cc18_valQuery_ub ∧
    type_of% @PNP.BSSV03.bssv03_bp_embedded_rect_decomp.{0, 0} ∧
    type_of% @PNP.BSSV03.bssv03_balanced_quadratic_form_timespace_lb ∧
    type_of% @PNP.BSSV03.randomized_bp_timespace_bssv03_atlas ∧
    type_of% @PNP.Dinur23RandomQueryBPLowerBounds.thm2_rqbp_time_space_lb ∧
    type_of% @PNP.Dinur23RandomQueryBPLowerBounds.thm3_majority_time_space_lb ∧
    type_of% @PNP.RandomizedQueryAndCommCore.finite_yao_minimax ∧
    type_of% @PNP.RandomizedQueryAndCommCore.minimax_randDT_iff_distDT :=
  ⟨@toSingleBitQBP_run.{0, 0, 0}, @toSingleBitQBP_eval.{0, 0, 0}, @toSingleBitQBP_hasSpace.{0, 0, 0},
   @cc18_thm1_find1_det_timespace_lb.{0}, @cc18_thm1_find1_las_vegas_timespace_lb.{0},
   @cc18_thm3_memory_det_timespace_lb.{0}, @cc18_thm3_memory_las_vegas_timespace_lb.{0},
   @BlindPlayerStrategy.cc18_thm2_blind_player_lb.{0}, @BlindPlayerStrategy.cc18_prop1_blind_player_ub,
   @EqQueryDT.cc18_thm2_eqQuery_bipartite_lb, @ValQueryDT.cc18_valQuery_ub,
   @PNP.BSSV03.bssv03_bp_embedded_rect_decomp.{0, 0},
   @PNP.BSSV03.bssv03_balanced_quadratic_form_timespace_lb,
   @PNP.BSSV03.randomized_bp_timespace_bssv03_atlas,
   @PNP.Dinur23RandomQueryBPLowerBounds.thm2_rqbp_time_space_lb,
   @PNP.Dinur23RandomQueryBPLowerBounds.thm3_majority_time_space_lb,
   @PNP.RandomizedQueryAndCommCore.finite_yao_minimax,
   @PNP.RandomizedQueryAndCommCore.minimax_randDT_iff_distDT⟩

/-! ## Section 3: `Type 0` Clocked `BinaryMachine` & `decide` Witnesses + Peano-Free 4-Barriers -/
private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail
private theorem core_wordBitWindow (k : Nat) : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ _ ih => exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq fun _ => rfl
private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool := wordBitWindow k w == [true]
private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl
private def bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => leaf acc
  | r + 1 =>
      if wordBitBool idx w then bitTreeEval leaf (idx + 1) r (2 * acc + 1) w
      else bitTreeEval leaf (idx + 1) r (2 * acc) w
private theorem core_bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bitTreeEval leaf idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [leaf acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [bitTreeEval]; cases wordBitBool idx w <;> rfl
private def bitAt (acc shift : Nat) : Nat := (acc / 2 ^ shift) % 2
private def find1Hit4Leaf (acc : Nat) : Bool :=
  decide (bitAt acc 3 + bitAt acc 2 + bitAt acc 1 + bitAt acc 0 = 2)
private def validDeck4Leaf (acc : Nat) : Bool :=
  let c0 := 2 * bitAt acc 7 + bitAt acc 6
  let c1 := 2 * bitAt acc 5 + bitAt acc 4
  let c2 := 2 * bitAt acc 3 + bitAt acc 2
  let c3 := 2 * bitAt acc 1 + bitAt acc 0
  decide ((c0 = c1 ∧ c2 = c3 ∧ c0 ≠ c2) ∨ (c0 = c2 ∧ c1 = c3 ∧ c0 ≠ c1) ∨ (c0 = c3 ∧ c1 = c2 ∧ c0 ≠ c1))
/-- Constructive `Type 0` Boolean decider on `4`-bit words testing membership in the `WeightKInputs 4 2`
weight-`2` slice of `Find1` (`n = 4, k = 2`). -/
def cc18Find1Weight2Word (w : PNP.HeytingRefutationLattice.Word) : Bool := bitTreeEval find1Hit4Leaf 0 4 0 w
/-- Constructive `Type 0` Boolean decider on `8`-bit words `[c0_hi,c0_lo, ..., c3_hi,c3_lo]` testing
whether the `4` two-bit cards form a valid `n = 2, R = 4` `Memory` deck (`ValidMemoryInputs 2 4`). -/
def cc18ValidDeck4Word (w : PNP.HeytingRefutationLattice.Word) : Bool := bitTreeEval validDeck4Leaf 0 8 0 w
/-- Kernel-checked `decide` witnesses for `CC18` (`WeightKInputs 4 2` hits, valid vs overlapping/all-equal
`n = 2` Memory decks, `K_6` matching counts `(2·3-1)!! = 15` & `3! = 6`, `n = 2` hypergeometric ratio
`C(2, 1)(2)_2 / (4)_2 = 4 / 12 = 1 / 3`, and `[CC18-E1]`, `[CC18-E2]`, `[CC18-E7]` refutations). -/
theorem cc18_type0_and_decide_witnesses_exact :
    (cc18Find1Weight2Word [true, false, true, false] = true ∧
      cc18Find1Weight2Word [false, false, false, false] = false ∧
      cc18Find1Weight2Word [true, true, true, false] = false) ∧
    (cc18ValidDeck4Word [false, false, false, true, false, false, false, true] = true ∧
      cc18ValidDeck4Word [false, false, false, false, false, false, false, false] = false ∧
      cc18ValidDeck4Word [false, false, false, true, true, false, true, true] = false) ∧
    (doubleFact 3 = 15 ∧ Nat.factorial 3 = 6 ∧ Nat.choose 3 2 = 3 ∧ 2 * 3 - 1 = 5 ∧
      Nat.choose 2 1 * Nat.descFactorial 2 2 * 3 = Nat.descFactorial 4 2) ∧
    type_of% @cc18_e1_small_S_refutation ∧ type_of% @cc18_e7_repeated_query_refutation ∧
    type_of% @cc18_thm2_k6_n3_witness ∧ type_of% @cc18_lem4_tight_n2_witness ∧
    type_of% @cc18_e2_overlapping_pairs_zero :=
  ⟨by decide, by decide, by decide, @cc18_e1_small_S_refutation, @cc18_e7_repeated_query_refutation,
   @cc18_thm2_k6_n3_witness, @cc18_lem4_tight_n2_witness, @cc18_e2_overlapping_pairs_zero⟩
/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` membership for
`cc18Find1Weight2Word` and `cc18ValidDeck4Word` via `HeytingFPBinaryBridge` (pure `BM`). -/
theorem cc18_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [cc18Find1Weight2Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [cc18Find1Weight2Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [cc18Find1Weight2Word w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [cc18ValidDeck4Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [cc18ValidDeck4Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [cc18ValidDeck4Word w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [cc18Find1Weight2Word w]) :=
    core_bitTreeEval find1Hit4Leaf 0 4 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [cc18ValidDeck4Word w]) :=
    core_bitTreeEval validDeck4Leaf 0 8 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩
/-- **Unconditional `CC18` + Single-Bit BP/Yao Contrast + `Type 0` + Peano-Free 4-Barriers:**
Combines `CC18MemoryTimeSpacePackage`, `cc18_singlebit_bp_and_yao_contrast_bridge`, constructive
`Type 0` clocked `BinaryMachine` deciders and `decide` witnesses, `HeytingFPBinaryBridge`,
`AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`,
`HL25DecisionTreeAndSmallBiasBarrier`, and choice-free constructive separations without assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem cc18_type0_and_peano_free_barriers_bridge :
    CC18MemoryTimeSpacePackage ∧ type_of% @cc18_singlebit_bp_and_yao_contrast_bridge ∧
    type_of% @cc18_type0_and_decide_witnesses_exact ∧ type_of% @cc18_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨cc18_memory_timespace_atlas, cc18_singlebit_bp_and_yao_contrast_bridge,
   cc18_type0_and_decide_witnesses_exact, cc18_type0_words_clocked_polytime,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/
/-- **Isolated Peano-Consistent Capstone (`cc18_grand_barrier_and_escape_capstone`):**
The **sole** theorem in the Chakrabarti–Chen (`CC18`) formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting `CC18MemoryTimeSpacePackage`
and all Peano-free bridges with `hl25_grand_barrier_synthesis` and
`four_barrier_and_escape_route_synthesis`. -/
theorem cc18_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    CC18MemoryTimeSpacePackage ∧ type_of% @cc18_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨cc18_memory_timespace_atlas, cc18_type0_and_peano_free_barriers_bridge,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩
end PNP.CC18MemoryTimeSpaceAtlas
