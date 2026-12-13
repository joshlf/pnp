/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Ross15PartitionRestrictionCore
import PNP.Ross15BoundedDepthSwitchingCore
import PNP.Ross15ParityCorrelationTheorem
import PNP.AC0AverageSensitivityBoppana97Atlas
import PNP.RegularFormulaCriticalityRossman19Atlas
import PNP.AC0XorFormulaVsCircuitRS17Atlas
import PNP.HeytingFPBinaryBridge
import PNP.BF99TwoQBoundedQueryOracleCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.AlgebraicNaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
import PNP.HL25DecisionTreeAndSmallBiasBarrier

/-!
# Bounded-Depth Formula Parity Lower Bound, Average Sensitivity, & Separation Atlas (Rossman '15)

This zero-Mathlib-import synthesis atlas unifies the four-module Lean 4 formalization of
Benjamin Rossman, *The Average Sensitivity of Bounded-Depth Formulas*, *FOCS* 2015
(`doi:10.1109/focs.2015.33`), *Computational Complexity* 27(2):209–223 (2018)
(`doi:10.1007/s00037-017-0156-0`), ECCC TR15-143:

`Ross15PartitionRestrictionCore` → `Ross15BoundedDepthSwitchingCore` →
`Ross15ParityCorrelationTheorem` → `Ross15BoundedDepthFormulaAtlas`

## Main Results

1. **Core Package & Grand Unconditional Atlas (`Section 1`):**
   `Ross15BoundedDepthFormulaPackage` and `ross15_bounded_depth_formula_atlas`, bundling the exact
   rational switching-ratio sandwich (`cSw = 45`), non-uniform partition-grid switching lemma
   (`Theorem 10`), universal gate-literal deduplication and `E_out` truncation perturbation bound
   (`[Ross15-Fix]`) with finite witnesses (`[Ross15-E1]`, `[Ross15-E2]`), average-sensitivity
   upper bound (`Theorem 4`), `AC⁰`-to-`UBFormula` unfolding (`Fact 5`), deduplicated Khrapchenko
   parity lower bound (`[Ross15-E4]`), `Theorem 3` (`c₀ = 1 / 200000`), sub-exponential parity
   correlation (`exp(-n^{1/(d+1)} / 360)`), and `Corollary 11` formula-vs-circuit separations.
2. **Cross-Literature Synthesis (`Section 2`):**
   Connects Rossman '15 with Boppana '97 (`AC0AverageSensitivityBoppana97Atlas`), Rossman '19
   (`RegularFormulaCriticalityRossman19Atlas`), Rossman–Srinivasan '17
   (`AC0XorFormulaVsCircuitRS17Atlas`), and Karchmer–Raz–Wigderson / Khrapchenko
   (`UniversalRelationKRWLowerBound`).
3. **`Type 0` Parity Decider, `decide` Witnesses & Peano-Free Barriers (`Section 3`):**
   Constructive `CorePolyTimeFn` / `BMPolyTimeFn` / `PolyTimeFn` / `BF99.InP` membership for
   `parityWord` via `core_loopBits_bounded`, kernel `decide` witnesses for `cSw = 45`, `ubTruncate`,
   `ubToDM`, `ac0ToUBFormula`, `ubRestrictTailFalse`, and `parityPrefix`, plus Peano-free synthesis
   of relativization, algebrization, natural proofs, algebraic natural proofs, Pich's bounded
   arithmetic contrast, and Håstad–Lee '25 small-bias / decision-tree PRG barriers.
4. **Isolated Peano-Consistent Capstone (`Section 4`):**
   `ross15_peano_grand_barrier_capstone`, isolating the sole
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` dependency outside the package.
-/

set_option autoImplicit false

namespace PNP.Ross15BoundedDepthFormulaAtlas

open PNP.Ross15PartitionRestrictionCore
open PNP.Ross15BoundedDepthSwitchingCore
open PNP.Ross15ParityCorrelationTheorem

/-! ## Section 1: Complete Rossman (2015) Formula Package & Unconditional Atlas -/

/-- Complete Rossman (2015) package covering the rational `cSw = 45` sandwich, partition-grid
switching (`Theorem 10`), universal literal-deduplicated truncation (`[Ross15-Fix]`) and finite
witnesses (`[Ross15-E1]`, `[Ross15-E2]`), `Theorem 4` (`avgSens`), `Fact 5` (`AC⁰ → UBFormula`),
deduplicated Khrapchenko parity size bound (`[Ross15-E4]`), `Theorem 3` (`c₀ = 1/200000`),
sub-exponential parity correlation, and all three `Corollary 11` formula-vs-circuit separations. -/
def Ross15BoundedDepthFormulaPackage : Prop :=
  type_of% @switchingRatio_sandwich ∧
  type_of% @sixteen_div_45_mul_exp_lt_one ∧
  type_of% @lemma9_switching_fixed_ge ∧
  type_of% @ross15_theorem10_tail_bound ∧
  type_of% @ross15_theorem10_tail_bound_rational ∧
  type_of% @ubVars_truncate_card_le ∧
  type_of% @disagreeProb_ubTruncate_le ∧
  type_of% @ubEOut_truncate_le ∧
  type_of% @avgSens_le_avgSens_ubTruncate ∧
  type_of% @ross15_e1_duplicate_literal_witness ∧
  type_of% @ross15_e2_nonlayered_mixed_depth_witness ∧
  type_of% @ross15_theorem4_avgSens_bound ∧
  type_of% @ross15_theorem4_avgSens_bound_depth_d ∧
  type_of% @ross15_fact5_ac0_to_ubformula ∧
  type_of% @ross15_khrapchenko_parity_size_lb ∧
  type_of% @ross15_khrapchenko_parity_size_lb_max1 ∧
  type_of% @ross15_theorem3_parity_formula_lb ∧
  type_of% @ross15_theorem3_parity_formula_lb_max1 ∧
  type_of% @ross15_parity_correlation_general ∧
  type_of% @ross15_parity_correlation_exp ∧
  type_of% @ross15_corollary11_finite_separation ∧
  type_of% @ross15_corollary11_superpoly_separation ∧
  type_of% @ross15_corollary11_strong_loglog_separation

/-- **Grand Unconditional Rossman (2015) Bounded-Depth Formula Atlas (`0` axioms):**
inhabits `Ross15BoundedDepthFormulaPackage` directly from Modules 1–3. -/
theorem ross15_bounded_depth_formula_atlas : Ross15BoundedDepthFormulaPackage :=
  ⟨@switchingRatio_sandwich,
   @sixteen_div_45_mul_exp_lt_one,
   @lemma9_switching_fixed_ge,
   @ross15_theorem10_tail_bound,
   @ross15_theorem10_tail_bound_rational,
   @ubVars_truncate_card_le,
   @disagreeProb_ubTruncate_le,
   @ubEOut_truncate_le,
   @avgSens_le_avgSens_ubTruncate,
   @ross15_e1_duplicate_literal_witness,
   @ross15_e2_nonlayered_mixed_depth_witness,
   @ross15_theorem4_avgSens_bound,
   @ross15_theorem4_avgSens_bound_depth_d,
   @ross15_fact5_ac0_to_ubformula,
   @ross15_khrapchenko_parity_size_lb,
   @ross15_khrapchenko_parity_size_lb_max1,
   @ross15_theorem3_parity_formula_lb,
   @ross15_theorem3_parity_formula_lb_max1,
   @ross15_parity_correlation_general,
   @ross15_parity_correlation_exp,
   @ross15_corollary11_finite_separation,
   @ross15_corollary11_superpoly_separation,
   @ross15_corollary11_strong_loglog_separation⟩

/-! ## Section 2: Cross-Literature Synthesis (`Boppana97`, `Rossman19`, `RS17`, `KRW`) -/

/-- **Rossman '15 ↔ Boppana '97 ↔ Rossman '19 ↔ RS '17 ↔ KRW Cross-Literature Bridge:**
unifies:
1. Boppana '97 `DeMorganAC0` average-sensitivity bound + `Fact 5` (`ac0ToUBFormula`) + Rossman '15
   `Theorem 4` bounded-depth formula average sensitivity + `parityAC0Circuit` sharpness;
2. Rossman '19 regular-formula criticality & Fourier LMN/GKKRW spectrum atlas
   (`regular_formula_criticality_unconditional_atlas`);
3. Rossman–Srinivasan '17 optimal `AC⁰[⊕]` formula vs. monotone `AC⁰` circuit separations
   (`rs17_unconditional_atlas`), paired directly with Rossman '15 `Corollary 11` for pure
   De Morgan `UBFormula`s;
4. KRW / Khrapchenko quadratic binary parity formula leaf-size bound (`parity_leafSize_lb`) paired
   with deduplicated `UBFormula` size lower bound (`ross15_khrapchenko_parity_size_lb`). -/
theorem ross15_cross_literature_bridge :
    (∀ {n d s : ℕ}, 2 ≤ d → 2 ≤ s → ∀ (C : PNP.Boppana97AC0AvgSensTheorem.DeMorganAC0 n),
      C.WellFormed → C.depth ≤ d → C.gates.length ≤ s →
      (PNP.Boppana97AverageSensitivityCore.avgSens C.eval ≤
        (896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1)) ∧
      ((ac0ToUBFormula C).eval = C.eval ∧
        (ac0ToUBFormula C).depth ≤ C.depth ∧
        (ac0ToUBFormula C).size ≤ s ^ (C.depth - 1))) ∧
    type_of% @PNP.AC0AverageSensitivityBoppana97Atlas.boppana97_grand_atlas ∧
    type_of% @PNP.RegularFormulaCriticalityRossman19Atlas.regular_formula_criticality_unconditional_atlas ∧
    type_of% @PNP.AC0XorFormulaVsCircuitRS17Atlas.rs17_unconditional_atlas ∧
    type_of% @PNP.UniversalRelationKRWLowerBound.parity_leafSize_lb ∧
    type_of% @ross15_khrapchenko_parity_size_lb := by
  refine ⟨fun {n d s} hd hs C hwf hdep hlen => ?_,
    @PNP.AC0AverageSensitivityBoppana97Atlas.boppana97_grand_atlas,
    @PNP.RegularFormulaCriticalityRossman19Atlas.regular_formula_criticality_unconditional_atlas,
    @PNP.AC0XorFormulaVsCircuitRS17Atlas.rs17_unconditional_atlas,
    @PNP.UniversalRelationKRWLowerBound.parity_leafSize_lb,
    @ross15_khrapchenko_parity_size_lb⟩
  have hb := PNP.Boppana97AC0AvgSensTheorem.boppana97_ac0_avgSens_bound hd hs C hwf hdep hlen
  have hf5 := ross15_fact5_ac0_to_ubformula C hwf
  have hle1 : max 1 C.gates.length ≤ s := max_le (by omega) hlen
  exact ⟨hb, funext hf5.1, hf5.2.1,
    hf5.2.2.trans (Nat.pow_le_pow_left hle1 (C.depth - 1))⟩

/-! ## Section 3: Constructive `Type 0` Parity Decider, `decide` Witnesses & Peano-Free Barriers -/

/-- Exact Boolean parity function on binary words (`Word = List Bool`). -/
def parityWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  w.foldl xor false

private def parityStepWord (b : Bool)
    (acc _u : PNP.HeytingRefutationLattice.Word) : PNP.HeytingRefutationLattice.Word :=
  if b then (if acc == [true] then [false] else [true]) else acc

private theorem parityStepWord_eq_foldl
    (u : PNP.HeytingRefutationLattice.Word) :
    ∀ (xs acc : PNP.HeytingRefutationLattice.Word),
      (acc = [false] ∨ acc = [true]) →
      xs.foldl (fun a b => parityStepWord b a u) acc =
        [xs.foldl xor (acc.headD false)] := by
  intro xs
  induction xs with
  | nil =>
      intro acc hacc
      rcases hacc with rfl | rfl <;> rfl
  | cons b bs ih =>
      intro acc hacc
      have hnext : parityStepWord b acc u = [false] ∨ parityStepWord b acc u = [true] := by
        cases b <;> rcases hacc with rfl | rfl <;> simp [parityStepWord]
      have hhd : (parityStepWord b acc u).headD false = (acc.headD false ^^ b) := by
        cases b <;> rcases hacc with rfl | rfl <;> simp [parityStepWord]
      simp only [List.foldl_cons]
      rw [ih (parityStepWord b acc u) hnext, hhd]

/-- Constructive polynomial-time `CorePolyTimeFn` decider for `parityWord` via
`HeytingFPBinaryBridge.core_loopBits_bounded`. -/
theorem parityWord_corePolyTimeFn :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [parityWord w]) := by
  let bitFn :=
    fun p : PNP.HeytingRefutationLattice.Word =>
      (match PNP.HeytingRefutationLattice.fstWord p with
       | [] => []
       | b :: _ => [b]) == [true]
  have hbit : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun p => [bitFn p]) :=
    PNP.HeytingFPBinaryBridge.core_eq
      (PNP.HeytingFPBinaryBridge.core_comp
        PNP.HeytingFPBinaryBridge.core_headBit
        (PNP.HeytingFPBinaryBridge.core_fst_of PNP.HeytingFPBinaryBridge.core_id))
      (PNP.HeytingFPBinaryBridge.core_const [true])
  have hacc_true : PNP.HeytingFPBinaryBridge.CorePolyTimeFn
      (fun p => [PNP.HeytingRefutationLattice.fstWord (PNP.HeytingRefutationLattice.sndWord p) == [true]]) :=
    PNP.HeytingFPBinaryBridge.core_eq
      (PNP.HeytingFPBinaryBridge.core_fst_of
        (PNP.HeytingFPBinaryBridge.core_snd_of PNP.HeytingFPBinaryBridge.core_id))
      (PNP.HeytingFPBinaryBridge.core_const [true])
  have hstep_expr : PNP.HeytingFPBinaryBridge.CorePolyTimeFn
      (fun p =>
        if bitFn p then
          (if PNP.HeytingRefutationLattice.fstWord (PNP.HeytingRefutationLattice.sndWord p) == [true]
           then [false] else [true])
        else PNP.HeytingRefutationLattice.fstWord (PNP.HeytingRefutationLattice.sndWord p)) :=
    PNP.HeytingFPBinaryBridge.core_iteBool hbit
      (PNP.HeytingFPBinaryBridge.core_iteBool hacc_true
        (PNP.HeytingFPBinaryBridge.core_const [false])
        (PNP.HeytingFPBinaryBridge.core_const [true]))
      (PNP.HeytingFPBinaryBridge.core_fst_of
        (PNP.HeytingFPBinaryBridge.core_snd_of PNP.HeytingFPBinaryBridge.core_id))
  have hstep : PNP.HeytingFPBinaryBridge.CorePolyTimeFn
      (fun p => parityStepWord ((PNP.HeytingRefutationLattice.fstWord p).headD false)
        (PNP.HeytingRefutationLattice.fstWord (PNP.HeytingRefutationLattice.sndWord p))
        (PNP.HeytingRefutationLattice.sndWord (PNP.HeytingRefutationLattice.sndWord p))) := by
    refine hstep_expr.of_eq fun p => ?_
    have hbeq : bitFn p = (PNP.HeytingRefutationLattice.fstWord p).headD false := by
      dsimp only [bitFn]
      cases PNP.HeytingRefutationLattice.fstWord p with
      | nil => rfl
      | cons b bs => cases b <;> rfl
    rw [hbeq]
    rfl
  have hloop := PNP.HeytingFPBinaryBridge.core_loopBits_bounded
    PNP.HeytingFPBinaryBridge.core_id
    (PNP.HeytingFPBinaryBridge.core_const [false])
    hstep
    (fun _ acc => acc = [false] ∨ acc = [true])
    1 0
    (fun _ => Or.inl rfl)
    (fun u b acc hacc => by
      refine ⟨?_, ?_⟩
      · rcases hacc with rfl | rfl <;> simp
      · cases b <;> rcases hacc with rfl | rfl <;> simp [parityStepWord])
  refine hloop.of_eq fun u => ?_
  simpa [parityWord] using parityStepWord_eq_foldl u u [false] (Or.inl rfl)

/-- **Constructive `Type 0` Parity Computability Witness:**
certifies `CorePolyTimeFn`, physical clocked `BMPolyTimeFn`, `PolyTimeFn`, and `BF99.InP`
simultaneously for `parityWord`. -/
theorem ross15_parity_in_p_witness :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [parityWord w]) ∧
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [parityWord w]) ∧
    PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [parityWord w]) ∧
    PNP.BF99.InP parityWord := by
  have hc := parityWord_corePolyTimeFn
  have hb := (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hc
  exact ⟨hc, hb, hc.toPolyTimeFn, (PNP.BF99.inP_iff_bmPolyTimeFn parityWord).mpr hb⟩

/-- Concrete computable depth-2 `DeMorganAC0 3` OR-of-ANDs circuit computing `PARITY_3`. -/
def parity3WitnessCircuit : PNP.Boppana97AC0AvgSensTheorem.DeMorganAC0 3 where
  gates :=
    [ .lit ⟨0, true⟩, .lit ⟨0, false⟩, .lit ⟨1, true⟩, .lit ⟨1, false⟩,
      .lit ⟨2, true⟩, .lit ⟨2, false⟩,
      .andGate [0, 2, 4], .andGate [0, 3, 5], .andGate [1, 2, 5], .andGate [1, 3, 4],
      .orGate [6, 7, 8, 9] ]
  output := 10

/-- Concrete kernel `decide` witnesses exercising `cSw = 45`, `parityWord`, `ubTruncate`,
`ubToDM`, `ubRestrictTailFalse`, `parityPrefix`, and `ac0ToUBFormula` on `parity3WitnessCircuit`. -/
theorem ross15_concrete_witnesses_decide :
    cSw = 45 ∧
    16 * 14 < 5 * 45 ∧
    5 * 11743 < 4320 * 14 ∧
    parityWord [true, false, true] = false ∧
    parityWord [true, true, true] = true ∧
    parity3WitnessCircuit.depth = 2 ∧
    (ac0ToUBFormula parity3WitnessCircuit).depth ≤ 2 ∧
    (∀ x : Fin 3 → Bool, parity3WitnessCircuit.eval x =
      PNP.Boppana97AC0AvgSensTheorem.parityVec x) ∧
    (∀ x : Fin 3 → Bool, (ac0ToUBFormula parity3WitnessCircuit).eval x =
      parity3WitnessCircuit.eval x) ∧
    (ubToDM (ubTruncate 3 (ac0ToUBFormula parity3WitnessCircuit))).eval (fun _ => true) = true ∧
    (ubRestrictTailFalse (by decide : 2 ≤ 3)
      (ac0ToUBFormula parity3WitnessCircuit)).eval (fun _ => true) = false ∧
    parityPrefix 2 3 (by decide : 2 ≤ 3) (fun _ => true) = false := by
  decide

/-- **Peano-Free Complexity Barrier Synthesis:**
unites Relativization & Algebrization (`AlgebrizationBarrier`), Natural Proofs
(`NaturalProofsBarrier`), Algebraic Natural Proofs (`AlgebraicNaturalProofsBarrier`), Pich's
bounded-arithmetic unprovability contrast (`PichVTC0AndVNC1Unprovability`), and Håstad–Lee '25
small-bias & decision-tree PRG barriers (`HL25DecisionTreeAndSmallBiasBarrier`) cleanly without
any `FFL.Entailment.Consistent Peano` assumption. -/
theorem ross15_peano_free_barriers :
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers⟩

/-! ## Section 4: Isolated Peano-Consistent Capstone -/

/-- **Isolated Peano-Consistent Grand-Barrier Capstone (`ross15_peano_grand_barrier_capstone`):**
the *sole* theorem across all four Rossman (2015) modules carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing `Ross15BoundedDepthFormulaPackage`
with the four-barrier and escape-route synthesis (`GrandBarrierSynthesis`), the non-extensional
three-barrier counterexample (`AlgebrizationBarrier`), and `hl25_grand_barrier_synthesis`. -/
theorem ross15_peano_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    Ross15BoundedDepthFormulaPackage ∧
    type_of% PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis ∧
    type_of% PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample ∧
    type_of% PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis :=
  ⟨ross15_bounded_depth_formula_atlas,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis,
   PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample,
   PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis⟩

end PNP.Ross15BoundedDepthFormulaAtlas
