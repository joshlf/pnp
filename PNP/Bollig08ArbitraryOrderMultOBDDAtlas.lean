/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Bollig08MultMSBInequalityCore
import PNP.Bollig08SeparatedPairFoolingCore
import PNP.Bollig08MultMSBOBDDLowerBoundTheorem
import PNP.Bryant86OBDDCore
import PNP.Bryant86CanonicityAndApplyCore
import PNP.Bryant86OrderingSeparationTheorem
import PNP.ROBDDCanonicityBryant86Atlas
import PNP.HeytingFPBinaryBridge
import PNP.HL25DecisionTreeAndSmallBiasBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Arbitrary-Order `OBDD` & `DFA` Complexity of Integer Multiplication's MSB (`Bollig08`)

Unified `PNP.*`-only capstone (zero direct `Mathlib.*` imports, pure `BinaryMachine`) for Beate Bollig,
*"On the OBDD complexity of the most significant bit of integer multiplication"*, *TAMC 2008*, LNCS
Vol. 4978, pp. 306–317 (`doi:10.1007/978-3-540-79228-4_27`) / *Theoretical Computer Science*
412(18):1686–1695, 2011 (`doi:10.1016/j.tcs.2010.12.043`) / *ECCC TR08-056*:
1. `Bollig08ArbitraryOrderMultOBDDPackage` and `bollig08_arbitrary_order_mult_obdd_atlas` uniting
   constant-multiplicand threshold collapse (`≤ 2 * n + 2` interleaved, `≤ n * (n + 1) / 2 + 2`
   arbitrary order), reciprocal division `Claims 1–2`, Sawitzki-improving `2 ^ (n / 4 - 1)`
   LSB-first lower bound, `Lemma 1`, Bryant shift-pigeonhole, Wegener squaring, repaired
   `Cases 2.1–2.2`, order-independent `2 ^ (bolligM n / 24 - 1)` `OBDD`/`ROBDD`/`DFA` lower bounds
   for all `n : Nat` (`Theorem 1`), and all manuscript-errata refutations `[BOLLIG08-E1..E6]`.
2. Live `Bryant86` / Wegener (`2000`) literature bridge explicitly closing the integer-multiplication
   `OBDD` scope boundary noted in `PNP.ROBDDCanonicityBryant86Atlas` (`doi:10.1109/tc.1986.1676819`).
3. Constructive `Type 0` clocked `BinaryMachine` deciders (`HeytingFPBinaryBridge`, `BMPolyTimeFn`),
   kernel-checked `decide` witnesses, Peano-free 4-barriers, and isolated Peano capstone.
-/

set_option autoImplicit false

namespace PNP.Bollig08ArbitraryOrderMultOBDDAtlas

open PNP.Bollig08MultMSBInequalityCore
open PNP.Bollig08SeparatedPairFoolingCore
open PNP.Bollig08MultMSBOBDDLowerBoundTheorem

/-! ## Section 1: Unified `Bollig08` Package & Atlas Capstone -/

/-- Complete zero-black-box formalized package of Bollig (`TAMC 2008` / `TCS 2011` / `ECCC TR08-056`),
uniting constant-multiplicand threshold collapse, reciprocal division bounds (`Claims 1–2`), the
analytic-number-theory-free `2 ^ (n / 4 - 1)` LSB-first lower bound, `Lemma 1`, Bryant's cross-half
shift-pigeonhole lemma, Wegener's squaring decomposition, repaired `Cases 2.1 & 2.2`, arbitrary-order
`OBDD`/`ROBDD`/`DFA` exponential lower bounds (`Theorem 1`), and `[BOLLIG08-E1..E6]` refutations. -/
structure Bollig08ArbitraryOrderMultOBDDPackage : Prop where
  mulMSB_eq_mulBit_field : type_of% @mulMSB_eq_mulBit
  mulMSB_swapXY_field : type_of% @mulMSB_swapXY
  mulMSB_mono_field : type_of% @mulMSB_mono
  mulMSB_liftEvenToOdd_field : type_of% @mulMSB_liftEvenToOdd
  mulMSB_const_left_eq_threshold_field : type_of% @mulMSB_const_left_eq_threshold
  threshFn_msb_robdd_size_le_field : type_of% @threshFn_msb_robdd_size_le
  mulMSB_const_left_interleaved_robdd_size_le_field :
    type_of% @mulMSB_const_left_interleaved_robdd_size_le
  mulMSB_const_left_arbitrary_order_robdd_size_le_field :
    type_of% @mulMSB_const_left_arbitrary_order_robdd_size_le
  bollig_reciprocal_threshold_iff_field : type_of% @bollig_reciprocal_threshold_iff
  claim1 : type_of% @bollig08_claim1
  claim2 : type_of% @bollig08_claim2
  e5_odd_n_refutation : type_of% @bollig08_e5_odd_n_refutation
  cubic_gap_gt_prev_sq : type_of% @bollig08_cubic_gap_gt_prev_sq
  lowOffset_strictMono : type_of% @bolligLowOffset_strictMono
  cofactors_embedding_le_field : type_of% @cofactors_embedding_le
  exists_induced_order_cofactors_le_field : type_of% @exists_induced_order_cofactors_le
  cofactors_ge_of_fooling_family_field : type_of% @cofactors_ge_of_fooling_family
  lsb_interleaved_cofactors : type_of% @bollig08_lsb_interleaved_cofactors
  sawitzki_lsb_interleaved_obdd_lb : type_of% @bollig08_sawitzki_lsb_interleaved_obdd_lb
  lemma1_cofactors_lb : type_of% @bollig08_lemma1_cofactors_lb
  lemma1_obdd_lb : type_of% @bollig08_lemma1_obdd_lb
  exists_balanced_w_cut_field : type_of% @exists_balanced_w_cut
  shiftPairs_bounds_field : type_of% @shiftPairs_bounds
  bryant_shift_pigeonhole_field : type_of% @bryant_shift_pigeonhole
  wegenerSquare_mulMSB_iff_field : type_of% @wegenerSquare_mulMSB_iff
  wegenerAssign_xy_field : type_of% @wegenerAssign_xy
  e1_d1_carry_collision_refutation : type_of% @bollig08_e1_d1_carry_collision_refutation
  case2_1_cofactors_lb : type_of% @bollig08_case2_1_cofactors_lb
  e2_e6_refutations : type_of% @bollig08_e2_e6_refutations
  case2_2_cofactors_lb : type_of% @bollig08_case2_2_cofactors_lb
  e4_minI_conflict_refutation : type_of% @bollig08_e4_minI_conflict_refutation
  bolligM_odd_eq_even_field : type_of% @bolligM_odd_eq_even
  even_cofactors_exp_lb : type_of% @bollig08_even_cofactors_exp_lb
  cofactors_exp_lb : type_of% @bollig08_cofactors_exp_lb
  mulMSB_obdd_exp_lb : type_of% @bollig08_mulMSB_obdd_exp_lb
  mulMSB_robdd_exp_lb : type_of% @bollig08_mulMSB_robdd_exp_lb
  mulMSB_dfa_exp_lb : type_of% @bollig08_mulMSB_dfa_exp_lb
  const_vs_two_input_dichotomy : type_of% @bollig08_const_vs_two_input_dichotomy
  concrete_small_n_witnesses : type_of% @bollig08_concrete_small_n_witnesses

/-- Master witness of `Bollig08ArbitraryOrderMultOBDDPackage` using standard Lean axioms only. -/
theorem bollig08_arbitrary_order_mult_obdd_atlas : Bollig08ArbitraryOrderMultOBDDPackage :=
  ⟨@mulMSB_eq_mulBit, @mulMSB_swapXY, @mulMSB_mono, @mulMSB_liftEvenToOdd,
   @mulMSB_const_left_eq_threshold, @threshFn_msb_robdd_size_le,
   @mulMSB_const_left_interleaved_robdd_size_le, @mulMSB_const_left_arbitrary_order_robdd_size_le,
   @bollig_reciprocal_threshold_iff, @bollig08_claim1, @bollig08_claim2,
   @bollig08_e5_odd_n_refutation, @bollig08_cubic_gap_gt_prev_sq, @bolligLowOffset_strictMono,
   @cofactors_embedding_le, @exists_induced_order_cofactors_le, @cofactors_ge_of_fooling_family,
   @bollig08_lsb_interleaved_cofactors, @bollig08_sawitzki_lsb_interleaved_obdd_lb,
   @bollig08_lemma1_cofactors_lb, @bollig08_lemma1_obdd_lb, @exists_balanced_w_cut,
   @shiftPairs_bounds, @bryant_shift_pigeonhole, @wegenerSquare_mulMSB_iff, @wegenerAssign_xy,
   @bollig08_e1_d1_carry_collision_refutation, @bollig08_case2_1_cofactors_lb,
   @bollig08_e2_e6_refutations, @bollig08_case2_2_cofactors_lb,
   @bollig08_e4_minI_conflict_refutation, @bolligM_odd_eq_even, @bollig08_even_cofactors_exp_lb,
   @bollig08_cofactors_exp_lb, @bollig08_mulMSB_obdd_exp_lb, @bollig08_mulMSB_robdd_exp_lb,
   @bollig08_mulMSB_dfa_exp_lb, @bollig08_const_vs_two_input_dichotomy,
   @bollig08_concrete_small_n_witnesses⟩

/-! ## Section 2: `Bryant86` / Wegener (`2000`) & `ROBDDCanonicityBryant86Atlas` Bridge -/

/-- **`Bryant86` / Wegener (`2000`) Integer-Multiplication `OBDD` Scope-Closure Bridge:**
Explicitly closes the integer-multiplication `OBDD` scope boundary recorded in
`PNP.ROBDDCanonicityBryant86Atlas`, uniting Bryant's (`1986`, `doi:10.1109/tc.1986.1676819`)
ROBDD canonicity, fooling-set lower-bound principle (`obdd_size_ge_fooling_set`), exponential
ordering separation (`innerProd`), order-independent `hwb` / `shiftedHWB` bounds, and Myhill–Nerode
DFA bridge (`dfa_state_count_ge_distinct_cofactors`, `bridge5_robdd_vs_general_circuits_synthesis`)
with Bollig's (`2008`) order-independent exponential `OBDD`/`ROBDD`/`DFA` lower bounds and
constant-multiplicand vs. two-input dichotomy for `mulMSB`. -/
theorem bollig08_bryant86_wegener_obdd_bridge :
    type_of% @PNP.Bryant86CanonicityAndApplyCore.bryant86_robdd_canonicity ∧
    type_of% @PNP.Bryant86CanonicityAndApplyCore.obdd_size_ge_fooling_set ∧
    type_of% @PNP.Bryant86OrderingSeparationTheorem.bryant86_ordering_separation ∧
    type_of% @PNP.Bryant86OrderingSeparationTheorem.bryant91_hwb_exp_lb ∧
    type_of% @PNP.Bryant86OrderingSeparationTheorem.bryant86_order_independent_exp_lb ∧
    type_of% @PNP.ROBDDCanonicityBryant86Atlas.dfa_state_count_ge_distinct_cofactors ∧
    type_of% @PNP.ROBDDCanonicityBryant86Atlas.bridge5_robdd_vs_general_circuits_synthesis ∧
    type_of% @bollig08_mulMSB_obdd_exp_lb ∧
    type_of% @bollig08_mulMSB_dfa_exp_lb ∧
    type_of% @bollig08_const_vs_two_input_dichotomy :=
  ⟨@PNP.Bryant86CanonicityAndApplyCore.bryant86_robdd_canonicity,
   @PNP.Bryant86CanonicityAndApplyCore.obdd_size_ge_fooling_set,
   @PNP.Bryant86OrderingSeparationTheorem.bryant86_ordering_separation,
   @PNP.Bryant86OrderingSeparationTheorem.bryant91_hwb_exp_lb,
   @PNP.Bryant86OrderingSeparationTheorem.bryant86_order_independent_exp_lb,
   @PNP.ROBDDCanonicityBryant86Atlas.dfa_state_count_ge_distinct_cofactors,
   @PNP.ROBDDCanonicityBryant86Atlas.bridge5_robdd_vs_general_circuits_synthesis,
   @bollig08_mulMSB_obdd_exp_lb, @bollig08_mulMSB_dfa_exp_lb,
   @bollig08_const_vs_two_input_dichotomy⟩

/-! ## Section 3: `Type 0` Clocked `BinaryMachine` & `decide` Witnesses + Peano-Free Barriers -/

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

private def mulMSB3Leaf (acc : Nat) : Bool :=
  let x := acc / 8
  let y := acc % 8
  decide (32 ≤ x * y)

private def mulMSB4Leaf (acc : Nat) : Bool :=
  let x := acc / 16
  let y := acc % 16
  decide (128 ≤ x * y)

/-- Constructive `Type 0` Boolean decider on `6`-bit words `[x2, x1, x0, y2, y1, y0]` deciding
`mulMSB 3` (`x * y ≥ 2 ^ 5 = 32`). -/
def bollig08MulMSB3Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval mulMSB3Leaf 0 6 0 w

/-- Constructive `Type 0` Boolean decider on `8`-bit words `[x3..x0, y3..y0]` deciding
`mulMSB 4` (`x * y ≥ 2 ^ 7 = 128`). -/
def bollig08MulMSB4Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval mulMSB4Leaf 0 8 0 w

/-- Kernel-checked `decide` witnesses for `Bollig08`: zero annihilator on `bollig08MulMSB3Word`,
tight threshold crossings (`6 * 6 = 36 ≥ 32`, `5 * 6 = 30 < 32`, `11 * 12 = 132 ≥ 128`,
`11 * 11 = 121 < 128`), and all `[BOLLIG08-E1..E6]` manuscript-errata refutation theorems. -/
theorem bollig08_type0_and_decide_witnesses_exact :
    (∀ x2 x1 x0 : Bool, bollig08MulMSB3Word [x2, x1, x0, false, false, false] = false) ∧
    (bollig08MulMSB3Word [true, true, false, true, true, false] = true ∧
      bollig08MulMSB3Word [true, false, true, true, true, false] = false) ∧
    (bollig08MulMSB4Word [true, false, true, true, true, true, false, false] = true ∧
      bollig08MulMSB4Word [true, false, true, true, true, false, true, true] = false) ∧
    type_of% @bollig08_concrete_small_n_witnesses ∧
    type_of% @bollig08_e1_d1_carry_collision_refutation ∧
    type_of% @bollig08_e2_e6_refutations ∧
    type_of% @bollig08_e4_minI_conflict_refutation ∧
    type_of% @bollig08_e5_odd_n_refutation := by
  refine ⟨fun x2 x1 x0 => ?_, by decide, by decide,
    @bollig08_concrete_small_n_witnesses, @bollig08_e1_d1_carry_collision_refutation,
    @bollig08_e2_e6_refutations, @bollig08_e4_minI_conflict_refutation,
    @bollig08_e5_odd_n_refutation⟩
  cases x2 <;> cases x1 <;> cases x0 <;> decide

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` membership for
`bollig08MulMSB3Word` and `bollig08MulMSB4Word` via `HeytingFPBinaryBridge` (pure `BM`). -/
theorem bollig08_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bollig08MulMSB3Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [bollig08MulMSB3Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [bollig08MulMSB3Word w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bollig08MulMSB4Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [bollig08MulMSB4Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [bollig08MulMSB4Word w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bollig08MulMSB3Word w]) :=
    core_bitTreeEval mulMSB3Leaf 0 6 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bollig08MulMSB4Word w]) :=
    core_bitTreeEval mulMSB4Leaf 0 8 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

/-- **Unconditional `Bollig08` + `Bryant86` Bridge + `Type 0` + Peano-Free 4-Barriers:**
Combines `Bollig08ArbitraryOrderMultOBDDPackage`, the `Bryant86`/Wegener scope-closure bridge,
`Type 0` clocked `BinaryMachine` deciders and `decide` witnesses, `HeytingFPBinaryBridge`,
`AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`,
`HL25DecisionTreeAndSmallBiasBarrier`, and choice-free constructive separations without assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem bollig08_type0_and_peano_free_barriers_bridge :
    Bollig08ArbitraryOrderMultOBDDPackage ∧
    type_of% @bollig08_bryant86_wegener_obdd_bridge ∧
    type_of% @bollig08_type0_and_decide_witnesses_exact ∧
    type_of% @bollig08_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨bollig08_arbitrary_order_mult_obdd_atlas, bollig08_bryant86_wegener_obdd_bridge,
   bollig08_type0_and_decide_witnesses_exact, bollig08_type0_words_clocked_polytime,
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

/-- **Isolated Peano-Consistent Capstone (`bollig08_grand_barrier_and_escape_capstone`):**
The **sole** theorem in the Bollig (`2008`) integer-multiplication `OBDD` formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting
`Bollig08ArbitraryOrderMultOBDDPackage`, `ROBDDCanonicityBryant86Atlas.bryant86_grand_atlas_capstone`,
and all Peano-free bridges with `hl25_grand_barrier_synthesis` and
`four_barrier_and_escape_route_synthesis`. -/
theorem bollig08_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    Bollig08ArbitraryOrderMultOBDDPackage ∧
    type_of% @bollig08_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.ROBDDCanonicityBryant86Atlas.bryant86_grand_atlas_capstone ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨bollig08_arbitrary_order_mult_obdd_atlas, bollig08_type0_and_peano_free_barriers_bridge,
   @PNP.ROBDDCanonicityBryant86Atlas.bryant86_grand_atlas_capstone,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.Bollig08ArbitraryOrderMultOBDDAtlas
