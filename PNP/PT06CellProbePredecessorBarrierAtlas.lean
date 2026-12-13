/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PT06CellProbeDirectSumModelCore
import PNP.PT06CellProbeEliminationCore
import PNP.PT06OptimalPredecessorSpaceLBTheorem
import PNP.AsymmetricCommDataStructuresMNSW98Atlas
import PNP.BassilySmithShuffleSeparationCore
import PNP.HeytingFPBinaryBridge
import PNP.HL25DecisionTreeAndSmallBiasBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Optimal Static Predecessor Cell-Probe Space Lower Bounds & Complexity Barriers (`PT06`)

Unified `PNP.*`-only capstone (zero direct `Mathlib.*` imports, pure `BinaryMachine`) for Sections
2–3 of Mihai Pătraşcu and Mikkel Thorup,
*"Time-Space Trade-Offs for Predecessor Search"* (*STOC 2006*, pp. 232–240,
`doi:10.1145/1132516.1132551`; full version `arXiv:cs/0603043v1`,
`doi:10.48550/arXiv.cs/0603043`):

1. **`PT06CellProbePredecessorBarrierAtlasPackage` & `pt06_cell_probe_predecessor_grand_atlas`
   (Section 1):**
   unites the published-bits direct-sum model (`PubCellProbeDS`), query-prefix lifting (`f^{(h)}`),
   predecessor chunk/block reductions (`Lemmas 2–3`), zero-probe information-theoretic bound
   (`Lemma 4`), hitting-set bound (`Lemma 8` + floor refutations), exact `h`-factor telescope
   (`Lemma 9` + `h = 2, σ = 4` counterexample), exact `C = 128` Hoeffding–Chernoff union bound
   (`Lemmas 10–11`), prefix extraction (`Lemma 7`), central Cell-Probe Elimination (`Lemma 1` with
   `4 * h` factor), backward schedule (`Lemma 5` + Eq. `(3)` refutation), recursion bound
   (`Lemma 6` + guard refutations), exact power-of-2 schedule invariants, Polynomial/Larger/Smaller
   Universe optimal space-time lower bounds, uncolored `predDS_to_colorPredDS` transfer, and the
   constructive `O(1)` polynomial-space radix-trie separation (`radixTrieDS_computes_predFn`).
2. **Live Repository Bridges (Section 2):**
   connects `PT06` directly to `PNP.AsymmetricCommDataStructuresMNSW98Atlas`,
   `PNP.MNSW98AsymmetricCommCore`, `PNP.MNSW98RoundEliminationCore`,
   `PNP.MNSW98CellProbePredecessorTheorem`, `PNP.BassilySmithShuffleSeparationCore`, and
   `PNP.IK10MomentMethodChernoffCore`.
3. **Constructive `Type 0` Clocked `BinaryMachine`, `decide` Witnesses, & Peano-Free Barriers
   (Section 3):**
   clocked `CorePolyTimeFn` / `BMPolyTimeFn` / `PolyTimeFn` evaluator (`pt06Pred2ParityWord`) for
   a `6`-bit `2`-key predecessor parity prototype, kernel-checked `decide` witnesses, and all four
   Peano-free classical barriers.
4. **Isolated Peano-Consistent Grand Capstone (Section 4):**
   the sole theorem assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## Scope & Neutrality

- **Scope fence:** All unconditional time-space lower bounds proved here govern static cell-probe
  and asymmetric data structures for deterministic and randomized colored/uncolored predecessor
  search, together with the explicit polynomial-vs.-near-linear space separation (`radixTrieDS` vs.
  `pt06_poly_universe_optimal_lb`), surpassing two-party communication complexity limits. No
  unrelativized separation of `P` from `NP` or general circuit lower bound is asserted or implied.

## References

- Mihai Pătraşcu and Mikkel Thorup (2006), *Time-Space Trade-Offs for Predecessor Search*,
  *STOC 2006*, pp. 232–240, `doi:10.1145/1132516.1132551` (`doi:10.48550/arXiv.cs/0603043`).
- Peter Bro Miltersen, Noam Nisan, Shmuel Safra, and Avi Wigderson (1998), *On Data Structures
  and Asymmetric Communication Complexity*, *J. Comput. System Sci.* **57**(1):37–49,
  `doi:10.1006/jcss.1998.1577`.
- Paul Beame and Faith E. Fich (2002), *Optimal Bounds for the Predecessor Problem and Related
  Problems*, *J. Comput. System Sci.* **65**(1):38–72, `doi:10.1006/jcss.2002.1822`.
-/

set_option autoImplicit false

namespace PNP.PT06CellProbePredecessorBarrierAtlas

open PNP.PT06CellProbeDirectSumModelCore
open PNP.PT06CellProbeEliminationCore
open PNP.PT06OptimalPredecessorSpaceLBTheorem

/-! ## Section 1: Unified `PT06` Package & Grand Atlas -/

/-- Complete formalized package of Pătraşcu–Thorup (*STOC '06*, `§§2–3`), uniting `Lemmas 1–11`,
Eqs. `(2)–(3)`, Polynomial/Larger/Smaller Universe lower bounds, uncolored predecessor transfer,
explicit errata refutations and repairs, and the constructive `O(1)` polynomial-space radix trie
separation. -/
structure PT06CellProbePredecessorBarrierAtlasPackage : Prop where
  pubCellProbe_ofCellProbeDS_solves : type_of% @PubCellProbeDS.ofCellProbeDS_solves
  acceptProb_directSum_pushDist : type_of% @acceptProb_directSum_pushDist
  lemma2_packChunks : type_of% @pt06_lemma2_packChunks
  lemma3_packBlock : type_of% @pt06_lemma3_packBlock
  lemma4_zero_probe_lb : type_of% @pt06_lemma4_zero_probe_lb
  lemma8_hitting_set : type_of% @pt06_lemma8_hitting_set.{0}
  lemma8_no_floor_refutation_card1 : type_of% @lemma8_no_floor_refutation_card1
  lemma8_no_floor_refutation_card2 : type_of% @lemma8_no_floor_refutation_card2
  lemma9_telescope : type_of% @pt06_lemma9_telescope
  lemma9_wrong_hm1_telescope_counterexample :
    type_of% @lemma9_wrong_hm1_telescope_counterexample
  chernoff_union_bound_le : type_of% @pt06_chernoff_union_bound_le
  lemma10_eps_hoeffding : type_of% @pt06_lemma10_eps_hoeffding
  lemma11_delta_hoeffding : type_of% @pt06_lemma11_delta_hoeffding
  lemma7_exists_prefix : type_of% @pt06_lemma7_exists_prefix
  lemma1_cell_probe_elim : type_of% @pt06_lemma1_cell_probe_elim
  eq3_clog_equiv : type_of% @pt06_eq3_clog_equiv
  eq3_violation_counterexample : type_of% @pt06_eq3_violation_counterexample
  lemma5_backward_schedule : type_of% @pt06_lemma5_backward_schedule
  lemma5_cell_probe_lb : type_of% @pt06_lemma5_cell_probe_lb
  lemma6_recursion : type_of% @pt06_lemma6_recursion
  lemma6_guard_counterexamples : type_of% @pt06_lemma6_guard_counterexamples
  poly_schedule_specs : type_of% @pt06_poly_schedule_specs
  poly_universe_exact_pow2_lb : type_of% @pt06_poly_universe_exact_pow2_lb
  poly_universe_optimal_lb : type_of% @pt06_poly_universe_optimal_lb
  larger_universe_schedule_specs : type_of% @pt06_larger_universe_schedule_specs
  larger_universe_lb : type_of% @pt06_larger_universe_lb
  smaller_universe_lb : type_of% @pt06_smaller_universe_lb
  radixTrieDS_computes_predFn : type_of% @radixTrieDS_computes_predFn
  unconditional_poly_vs_nearlinear_separation :
    type_of% @pt06_unconditional_poly_vs_nearlinear_separation

/-- **Grand Atlas Theorem (`pt06_cell_probe_predecessor_grand_atlas`):**
Instantiates `PT06CellProbePredecessorBarrierAtlasPackage` purely from the three preceding kernel-checked
`PT06` modules (`PT06CellProbeDirectSumModelCore`, `PT06CellProbeEliminationCore`, and
`PT06OptimalPredecessorSpaceLBTheorem`). -/
theorem pt06_cell_probe_predecessor_grand_atlas :
    PT06CellProbePredecessorBarrierAtlasPackage where
  pubCellProbe_ofCellProbeDS_solves := @PubCellProbeDS.ofCellProbeDS_solves
  acceptProb_directSum_pushDist := @acceptProb_directSum_pushDist
  lemma2_packChunks := @pt06_lemma2_packChunks
  lemma3_packBlock := @pt06_lemma3_packBlock
  lemma4_zero_probe_lb := @pt06_lemma4_zero_probe_lb
  lemma8_hitting_set := @pt06_lemma8_hitting_set.{0}
  lemma8_no_floor_refutation_card1 := @lemma8_no_floor_refutation_card1
  lemma8_no_floor_refutation_card2 := @lemma8_no_floor_refutation_card2
  lemma9_telescope := @pt06_lemma9_telescope
  lemma9_wrong_hm1_telescope_counterexample := @lemma9_wrong_hm1_telescope_counterexample
  chernoff_union_bound_le := @pt06_chernoff_union_bound_le
  lemma10_eps_hoeffding := @pt06_lemma10_eps_hoeffding
  lemma11_delta_hoeffding := @pt06_lemma11_delta_hoeffding
  lemma7_exists_prefix := @pt06_lemma7_exists_prefix
  lemma1_cell_probe_elim := @pt06_lemma1_cell_probe_elim
  eq3_clog_equiv := @pt06_eq3_clog_equiv
  eq3_violation_counterexample := @pt06_eq3_violation_counterexample
  lemma5_backward_schedule := @pt06_lemma5_backward_schedule
  lemma5_cell_probe_lb := @pt06_lemma5_cell_probe_lb
  lemma6_recursion := @pt06_lemma6_recursion
  lemma6_guard_counterexamples := @pt06_lemma6_guard_counterexamples
  poly_schedule_specs := @pt06_poly_schedule_specs
  poly_universe_exact_pow2_lb := @pt06_poly_universe_exact_pow2_lb
  poly_universe_optimal_lb := @pt06_poly_universe_optimal_lb
  larger_universe_schedule_specs := @pt06_larger_universe_schedule_specs
  larger_universe_lb := @pt06_larger_universe_lb
  smaller_universe_lb := @pt06_smaller_universe_lb
  radixTrieDS_computes_predFn := @radixTrieDS_computes_predFn
  unconditional_poly_vs_nearlinear_separation :=
    @pt06_unconditional_poly_vs_nearlinear_separation

/-! ## Section 2: Live Bridges to `MNSW98`, Communication Lower Bounds, & Concentration Cores -/

/-- **Live Repository Bridges (`pt06_live_repository_bridges`):**
Directly connects `PT06` to the live `MNSW98` and concentration foundations:
1. `PNP.AsymmetricCommDataStructuresMNSW98Atlas` (`mnsw98_asymmetric_comm_data_structures_atlas`,
   `mnsw98_headline`);
2. `PNP.MNSW98AsymmetricCommCore` (`cellProbe_to_asymComm_det_eval`,
   `cellProbe_to_asymTotalDet_eval`);
3. `PNP.MNSW98RoundEliminationCore` (`pinsker_ineq`, `entropy_le_log_card`);
4. `PNP.MNSW98CellProbePredecessorTheorem` (`predDS_to_colorPredDS`,
   `predDS_to_colorPredDS_hasErrorLe`, `colorPredFn_packChunks`, `colorPredFn_packBlock`,
   `mnsw_predecessor_cell_probe_master_lb`, `mnsw_predecessor_loglogU_lb`,
   `mnsw_predecessor_logn_lb`, `mnsw_predecessor_word_ram_lb`);
5. `PNP.BassilySmithShuffleSeparationCore` (`hoeffding_prodSeq_le`) and
   `PNP.IK10MomentMethodChernoffCore` (`probEvent_or_le`, `expect_le_expect`, `markov_ineq`);
6. Headline `PT06` theorems bypassing communication complexity bounds at near-linear space. -/
theorem pt06_live_repository_bridges :
    type_of% @PNP.AsymmetricCommDataStructuresMNSW98Atlas.mnsw98_asymmetric_comm_data_structures_atlas ∧
    type_of% @PNP.AsymmetricCommDataStructuresMNSW98Atlas.mnsw98_headline ∧
    type_of% @PNP.MNSW98AsymmetricCommCore.cellProbe_to_asymComm_det_eval ∧
    type_of% @PNP.MNSW98AsymmetricCommCore.cellProbe_to_asymTotalDet_eval ∧
    type_of% @PNP.MNSW98RoundEliminationCore.pinsker_ineq ∧
    type_of% @PNP.MNSW98RoundEliminationCore.entropy_le_log_card ∧
    Nonempty (type_of% @PNP.MNSW98CellProbePredecessorTheorem.predDS_to_colorPredDS) ∧
    type_of% @PNP.MNSW98CellProbePredecessorTheorem.predDS_to_colorPredDS_hasErrorLe ∧
    type_of% @PNP.MNSW98CellProbePredecessorTheorem.colorPredFn_packChunks ∧
    type_of% @PNP.MNSW98CellProbePredecessorTheorem.colorPredFn_packBlock ∧
    type_of% @PNP.MNSW98CellProbePredecessorTheorem.mnsw_predecessor_cell_probe_master_lb ∧
    type_of% @PNP.MNSW98CellProbePredecessorTheorem.mnsw_predecessor_loglogU_lb ∧
    type_of% @PNP.MNSW98CellProbePredecessorTheorem.mnsw_predecessor_logn_lb ∧
    type_of% @PNP.MNSW98CellProbePredecessorTheorem.mnsw_predecessor_word_ram_lb ∧
    type_of% @PNP.BassilySmithShuffleSeparationCore.hoeffding_prodSeq_le ∧
    type_of% @PNP.IK10MomentMethodChernoffCore.probEvent_or_le ∧
    type_of% @PNP.IK10MomentMethodChernoffCore.expect_le_expect ∧
    type_of% @PNP.IK10MomentMethodChernoffCore.markov_ineq ∧
    type_of% @pt06_lemma1_cell_probe_elim ∧
    type_of% @pt06_lemma5_backward_schedule ∧
    type_of% @pt06_poly_universe_optimal_lb ∧
    type_of% @pt06_larger_universe_lb ∧
    type_of% @pt06_smaller_universe_lb ∧
    type_of% @pt06_unconditional_poly_vs_nearlinear_separation :=
  ⟨@PNP.AsymmetricCommDataStructuresMNSW98Atlas.mnsw98_asymmetric_comm_data_structures_atlas,
   @PNP.AsymmetricCommDataStructuresMNSW98Atlas.mnsw98_headline,
   @PNP.MNSW98AsymmetricCommCore.cellProbe_to_asymComm_det_eval,
   @PNP.MNSW98AsymmetricCommCore.cellProbe_to_asymTotalDet_eval,
   @PNP.MNSW98RoundEliminationCore.pinsker_ineq,
   @PNP.MNSW98RoundEliminationCore.entropy_le_log_card,
   ⟨@PNP.MNSW98CellProbePredecessorTheorem.predDS_to_colorPredDS⟩,
   @PNP.MNSW98CellProbePredecessorTheorem.predDS_to_colorPredDS_hasErrorLe,
   @PNP.MNSW98CellProbePredecessorTheorem.colorPredFn_packChunks,
   @PNP.MNSW98CellProbePredecessorTheorem.colorPredFn_packBlock,
   @PNP.MNSW98CellProbePredecessorTheorem.mnsw_predecessor_cell_probe_master_lb,
   @PNP.MNSW98CellProbePredecessorTheorem.mnsw_predecessor_loglogU_lb,
   @PNP.MNSW98CellProbePredecessorTheorem.mnsw_predecessor_logn_lb,
   @PNP.MNSW98CellProbePredecessorTheorem.mnsw_predecessor_word_ram_lb,
   @PNP.BassilySmithShuffleSeparationCore.hoeffding_prodSeq_le,
   @PNP.IK10MomentMethodChernoffCore.probEvent_or_le,
   @PNP.IK10MomentMethodChernoffCore.expect_le_expect,
   @PNP.IK10MomentMethodChernoffCore.markov_ineq,
   @pt06_lemma1_cell_probe_elim,
   @pt06_lemma5_backward_schedule,
   @pt06_poly_universe_optimal_lb,
   @pt06_larger_universe_lb,
   @pt06_smaller_universe_lb,
   @pt06_unconditional_poly_vs_nearlinear_separation⟩

/-! ## Section 3: `Type 0` Clocked `BinaryMachine`, `decide` Witnesses, & Peano-Free Barriers -/

private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

private theorem core_wordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ _ ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitWindow k w == [true]

private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

private def bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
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

private def pred2Leaf (acc : Nat) : Bool :=
  let y0 := acc / 16
  let y1 := (acc / 4) % 4
  let x := acc % 4
  let p0 := if y0 ≤ x then y0 else 0
  let p1 := if y1 ≤ x && p0 ≤ y1 then y1 else p0
  decide (p1 % 2 == 1)

/-- Constructive `Type 0` Boolean decider on `6`-bit words `[y₀₁, y₀₀, y₁₁, y₁₀, x₁, x₀]`
evaluating the LSB color parity of static predecessor `max {y ∈ {y₀, y₁} : y ≤ x}` over `Fin 4`
(the `n = 2, ℓ = 2` prototype of `predFn` / `colorPredFn`). -/
def pt06Pred2ParityWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval pred2Leaf 0 6 0 w

/-- Kernel-checked `decide` witnesses for `PT06`: concrete `Type 0` evaluations on
`pt06Pred2ParityWord`, exact integer checks certifying Eq. `(3)` (`4 ≤ 2^2` yet `5 > 2^2`),
`Lemma 9` (`h = 2, σ = 4`), `C = 128` (`128 * 16 = 2048`), power-of-2 schedule (`m_T = 1, T = 2`),
and all errata counterexamples. -/
theorem concrete_pt06_witnesses :
    (pt06Pred2ParityWord [false, true, true, true, true, false] = true ∧
      pt06Pred2ParityWord [false, true, true, false, true, false] = false ∧
      pt06Pred2ParityWord [true, false, true, true, false, true] = false ∧
      pt06Pred2ParityWord [false, true, false, false, true, true] = true) ∧
    (4 ≤ 2 ^ 2 ∧ ¬ (4 + 1 ≤ 2 ^ 2) ∧ Nat.clog 2 (4 + 1) = 3 ∧
      2 ^ 4 ≤ 2 ^ 2 * 4 ∧ 128 * 16 = 2048) ∧
    (schedN (2 ^ 1) (polyC 1 2) 2 = 2 ^ 16 ∧
      schedL 2 2 (polyC 1 2) 2 = 44 ∧ 44 ≤ 3 * 16) ∧
    type_of% @lemma8_no_floor_refutation_card1 ∧
    type_of% @lemma8_no_floor_refutation_card2 ∧
    type_of% @lemma9_wrong_hm1_telescope_counterexample ∧
    type_of% @pt06_eq3_violation_counterexample ∧
    type_of% @pt06_lemma6_guard_counterexamples :=
  ⟨by decide, by decide, by decide,
   @lemma8_no_floor_refutation_card1, @lemma8_no_floor_refutation_card2,
   @lemma9_wrong_hm1_telescope_counterexample, @pt06_eq3_violation_counterexample,
   @pt06_lemma6_guard_counterexamples⟩

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` membership for
`pt06Pred2ParityWord` via `HeytingFPBinaryBridge` (pure `BM`). -/
theorem pt06_type0_word_clocked_polytime :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [pt06Pred2ParityWord w]) ∧
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [pt06Pred2ParityWord w]) ∧
    PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [pt06Pred2ParityWord w]) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [pt06Pred2ParityWord w]) :=
    core_bitTreeEval pred2Leaf 0 6 0
  exact ⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩

/-- **Unconditional `PT06` + Live Bridges + `Type 0` + Peano-Free 4-Barriers:**
Combines `PT06CellProbePredecessorBarrierAtlasPackage`, `pt06_live_repository_bridges`,
`concrete_pt06_witnesses`, `pt06_type0_word_clocked_polytime`, `HeytingFPBinaryBridge`,
`AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`,
`HL25DecisionTreeAndSmallBiasBarrier`, and choice-free constructive separations without assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem pt06_type0_and_peano_free_barriers_bridge :
    PT06CellProbePredecessorBarrierAtlasPackage ∧
    type_of% @pt06_live_repository_bridges ∧
    type_of% @concrete_pt06_witnesses ∧
    type_of% @pt06_type0_word_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨pt06_cell_probe_predecessor_grand_atlas, pt06_live_repository_bridges,
   concrete_pt06_witnesses, pt06_type0_word_clocked_polytime,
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

/-- **Isolated Peano-Consistent Capstone (`pt06_grand_barrier_and_escape_capstone`):**
the **sole** theorem across the four `PT06` optimal predecessor cell-probe modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting
`PT06CellProbePredecessorBarrierAtlasPackage`, `pt06_type0_and_peano_free_barriers_bridge`,
`hl25_grand_barrier_synthesis`, and `four_barrier_and_escape_route_synthesis`. -/
theorem pt06_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    PT06CellProbePredecessorBarrierAtlasPackage ∧
    type_of% @pt06_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨pt06_cell_probe_predecessor_grand_atlas, pt06_type0_and_peano_free_barriers_bridge,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.PT06CellProbePredecessorBarrierAtlas
