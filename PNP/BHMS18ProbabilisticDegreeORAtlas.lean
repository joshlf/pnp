/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BHMS18HyperplaneCoveringAndORUpperCore
import PNP.BHMS18AlonFurediAndLittlewoodOffordCore
import PNP.BHMS18HyperplaneCoveringORLowerTheorem
import PNP.Tarui93ProbIntPolyCore
import PNP.ProbPolyAC0Tarui93Atlas
import PNP.MZ13DecisionTreeRegularityCore
import PNP.PaturiMinskyPapertSymCore
import PNP.HeytingFPBinaryBridge
import PNP.HL25DecisionTreeAndSmallBiasBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
/-!
# Atlas: Hyperplane-Covering Probabilistic Degree of `OR_n` over the Reals (`BHMS18`)

Unified `PNP.*`-only (pure `PNP.*`) capstone for Siddharth Bhandari, Prahladh Harsha,
Tulasimohan Molli, and Srikanth Srinivasan, *"On the Probabilistic Degree of OR over the Reals"*,
*FSTTCS 2018*, LIPIcs 122, 5:1–5:12 (`doi:10.4230/LIPIcs.FSTTCS.2018.5`) / *Random Structures &
Algorithms* **59**(1):53–67, 2021 (`doi:10.1002/rsa.20991`) / `arXiv:1812.01982v2`
(`doi:10.48550/arXiv.1812.01982`) / *ECCC TR18-207*:
1. `BHMS18ProbabilisticDegreeORPackage` & `bhms18_probabilistic_degree_or_atlas` (`[BHMS18-E1..E5]`,
   gapless `Theorem 3.2` upper bound, and rational `Theorem 4.5` & `Theorem 1.3` lower bounds).
2. Live literature bridges (`Tarui93`, `ProbPolyAC0Tarui93Atlas`, `MZ13`, `PaturiSymApprox`).
3. Constructive `Type 0` clocked `BinaryMachine` deciders (`HeytingFPBinaryBridge`, pure `BM`),
   kernel-checked `decide` witnesses, Peano-free 4-barriers, and isolated Peano capstone.
-/
set_option autoImplicit false
namespace PNP.BHMS18ProbabilisticDegreeORAtlas
open PNP.BHMS18HyperplaneCoveringAndORUpperCore
open PNP.BHMS18AlonFurediAndLittlewoodOffordCore
open PNP.BHMS18HyperplaneCoveringORLowerTheorem
/-! ## Section 1: Unified `BHMS18` Package & Atlas Capstone -/
/-- Complete zero-black-box formalized package of Bhandari–Harsha–Molli–Srinivasan (`FSTTCS 2018` /
`RSA 2021`), uniting hyperplane-covering upper bounds (`Theorem 3.1`, `Lemma 3.3`, `Theorem 3.2`),
Alon–Füredi (`Lemma 2.5`), Boolean Littlewood–Offord (`Lemma 2.6`), `(0, *)`-restrictions (`Claim 4.4`),
rational potential bounds (`Claims 4.9–4.10`, `Proposition 4.7`), greedy variable partition
(`Proposition 4.8`), almost-matching lower bounds (`Theorem 4.5`, `Theorem 1.3`), and `[BHMS18-E1..E5]`
manuscript-errata refutations and repairs. -/
structure BHMS18ProbabilisticDegreeORPackage : Prop where
  claim2_7_repaired : type_of% @bhms18_claim2_7_repaired
  e5_claim2_7_typo_refutation : type_of% @bhms18_e5_claim2_7_typo_refutation
  claim2_4_combineList : type_of% @HCPoly.bhms18_claim2_4_combineList
  exactSliceHCPoly_spec_field : type_of% @exactSliceHCPoly_spec
  hasProbDegR_of_hasHCDeg_field : type_of% @hasProbDegR_of_hasHCDeg
  prop2_1_and_2_3_exact_and_small_eps : type_of% @bhms18_prop2_1_and_2_3_exact_and_small_eps
  prop2_3_4_hcPDeg_amp : type_of% @bhms18_prop2_3_4_hcPDeg_amp
  prop2_3_5_small_eps_linear_lb : type_of% @bhms18_prop2_3_5_small_eps_linear_lb
  e5_two_sided_or_combine_refutation : type_of% @bhms18_e5_two_sided_or_combine_refutation
  taruiOrHCPoly_eq_taruiOrPoly_field : type_of% @taruiOrHCPoly_eq_taruiOrPoly
  thm3_1_tarui93_hcpoly_bridge : type_of% @bhms18_thm3_1_tarui93_hcpoly_bridge
  e1_closed_epoch_and_cutoff_refutation : type_of% @bhms18_e1_closed_epoch_and_cutoff_refutation
  half_open_epoch_hit_prob_ge_quarter_field : type_of% @half_open_epoch_hit_prob_ge_quarter
  lem3_3_repaired_half_open : type_of% @bhms18_lem3_3_repaired_half_open
  gapless_slice_and_epoch_coverage : type_of% @bhms18_gapless_slice_and_epoch_coverage
  thm3_2_improved_or_upper : type_of% @bhms18_thm3_2_improved_or_upper
  alon_furedi_isCubeDegLe_field : type_of% @alon_furedi_isCubeDegLe
  lem2_5_alon_furedi : type_of% @bhms18_lem2_5_alon_furedi
  alon_furedi_hcPoly_prodOneMinus_field : type_of% @alon_furedi_hcPoly_prodOneMinus
  lem2_6_littlewood_offord_bool : type_of% @bhms18_lem2_6_littlewood_offord_bool
  littlewood_offord_bool_conditioned_field : type_of% @littlewood_offord_bool_conditioned
  restrictLinForm_spec_field : type_of% @restrictLinForm_spec
  restrictHCPoly_spec_field : type_of% @restrictHCPoly_spec
  restrict_unif_eq_bernoulliMask_field : type_of% @restrict_unif_eq_bernoulliMask
  probEventR_hardDist_eq_avg_restrict_field : type_of% @probEventR_hardDist_eq_avg_restrict
  claim4_4_hardDist_zero_lt : type_of% @bhms18_claim4_4_hardDist_zero_lt
  expectR_pow_restrict_support_card_field : type_of% @expectR_pow_restrict_support_card
  e2_claim4_9_k3_refutation : type_of% @bhms18_e2_claim4_9_k3_refutation
  claim4_9_repaired : type_of% @bhms18_claim4_9_repaired
  e3_claim4_10_chernoff_and_ell0_refutation : type_of% @bhms18_e3_claim4_10_chernoff_and_ell0_refutation
  two_mul_one_sub_inv_two_mul_pow_le_three_quarters_field :
    type_of% @two_mul_one_sub_inv_two_mul_pow_le_three_quarters
  sum_inv_sq_succ_le_two_field : type_of% @sum_inv_sq_succ_le_two
  claim4_10_repaired : type_of% @bhms18_claim4_10_repaired
  prop4_7_potential_sum_lt_nine : type_of% @bhms18_prop4_7_potential_sum_lt_nine
  prop4_8_greedy_partition : type_of% @bhms18_prop4_8_greedy_partition
  e4_thm4_5_parameter_and_complement_refutation :
    type_of% @bhms18_e4_thm4_5_parameter_and_complement_refutation
  thm4_5_repaired : type_of% @bhms18_thm4_5_repaired
  thm1_3_hcpoly_or_lower_bound : type_of% @bhms18_thm1_3_hcpoly_or_lower_bound
/-- Master witness of `BHMS18ProbabilisticDegreeORPackage` using standard Lean axioms only. -/
theorem bhms18_probabilistic_degree_or_atlas : BHMS18ProbabilisticDegreeORPackage :=
  ⟨@bhms18_claim2_7_repaired, @bhms18_e5_claim2_7_typo_refutation, @HCPoly.bhms18_claim2_4_combineList,
   @exactSliceHCPoly_spec, @hasProbDegR_of_hasHCDeg, @bhms18_prop2_1_and_2_3_exact_and_small_eps,
   @bhms18_prop2_3_4_hcPDeg_amp, @bhms18_prop2_3_5_small_eps_linear_lb,
   @bhms18_e5_two_sided_or_combine_refutation, @taruiOrHCPoly_eq_taruiOrPoly,
   @bhms18_thm3_1_tarui93_hcpoly_bridge, @bhms18_e1_closed_epoch_and_cutoff_refutation,
   @half_open_epoch_hit_prob_ge_quarter, @bhms18_lem3_3_repaired_half_open,
   @bhms18_gapless_slice_and_epoch_coverage, @bhms18_thm3_2_improved_or_upper,
   @alon_furedi_isCubeDegLe, @bhms18_lem2_5_alon_furedi, @alon_furedi_hcPoly_prodOneMinus,
   @bhms18_lem2_6_littlewood_offord_bool, @littlewood_offord_bool_conditioned, @restrictLinForm_spec,
   @restrictHCPoly_spec, @restrict_unif_eq_bernoulliMask, @probEventR_hardDist_eq_avg_restrict,
   @bhms18_claim4_4_hardDist_zero_lt, @expectR_pow_restrict_support_card,
   @bhms18_e2_claim4_9_k3_refutation, @bhms18_claim4_9_repaired,
   @bhms18_e3_claim4_10_chernoff_and_ell0_refutation, @two_mul_one_sub_inv_two_mul_pow_le_three_quarters,
   @sum_inv_sq_succ_le_two, @bhms18_claim4_10_repaired, @bhms18_prop4_7_potential_sum_lt_nine,
   @bhms18_prop4_8_greedy_partition, @bhms18_e4_thm4_5_parameter_and_complement_refutation,
   @bhms18_thm4_5_repaired, @bhms18_thm1_3_hcpoly_or_lower_bound⟩
/-! ## Section 2: Literature Bridges (`Tarui93`, `ProbPolyAC0Tarui93Atlas`, `MZ13`, `PaturiSymApprox`) -/
/-- **`Tarui93` & `ProbPolyAC0Tarui93Atlas` Hyperplane-Covering Degree Bridge:**
Unites `Tarui93ProbIntPolyCore.tarui93_or_poly` and `ProbPolyAC0Tarui93Atlas.probPolyAC0_tarui93_grand_atlas`
with `taruiOrHCPoly_eq_taruiOrPoly`, `Theorem 3.1` (`O(log n · log(1/ε))`), improved `Theorem 3.2`
(`hcPDeg (orReal n) ε ≤ 20 * log₂ C(n, ≤ ⌊log₂(1/ε)⌋)`), and almost-matching `Theorem 1.3`. -/
theorem bhms18_tarui93_ac0_prob_poly_bridge :
    type_of% @PNP.Tarui93ProbIntPolyCore.tarui93_or_poly ∧
    type_of% @PNP.ProbPolyAC0Tarui93Atlas.probPolyAC0_tarui93_grand_atlas ∧
    type_of% @taruiOrHCPoly_eq_taruiOrPoly ∧ type_of% @bhms18_thm3_1_tarui93_hcpoly_bridge ∧
    type_of% @bhms18_thm3_2_improved_or_upper ∧ type_of% @bhms18_thm1_3_hcpoly_or_lower_bound :=
  ⟨@PNP.Tarui93ProbIntPolyCore.tarui93_or_poly,
   @PNP.ProbPolyAC0Tarui93Atlas.probPolyAC0_tarui93_grand_atlas, @taruiOrHCPoly_eq_taruiOrPoly,
   @bhms18_thm3_1_tarui93_hcpoly_bridge, @bhms18_thm3_2_improved_or_upper,
   @bhms18_thm1_3_hcpoly_or_lower_bound⟩
/-- **`MZ13` Anti-Concentration & `PaturiSymApprox` Symmetric Degree Bridge:**
Connects `MZ13DecisionTreeRegularityCore` (`littlewood_offord_anticonc`, `one_sub_pow_ceil_inv_le_half`)
and `PaturiSymApprox` (`exactDeg_or`, `minsky_papert_symmetrization`, `jumpRadius_or`) directly to
`BHMS18`'s Boolean Littlewood–Offord (`Lemma 2.6` and fiber-conditioned anti-concentration), `Claim 4.4`
zero-atom bound, `Propositions 2.1 & 2.3` (`hcP-deg_0(OR_n) = n`), and `Theorem 4.5`. -/
theorem bhms18_mz13_paturi_anticoncentration_bridge :
    type_of% @PNP.MZ13DecisionTreeRegularityCore.littlewood_offord_anticonc ∧
    type_of% @PNP.MZ13DecisionTreeRegularityCore.one_sub_pow_ceil_inv_le_half ∧
    type_of% @PNP.PaturiSymApprox.exactDeg_or ∧ type_of% @PNP.PaturiSymApprox.minsky_papert_symmetrization ∧
    type_of% @PNP.PaturiSymApprox.jumpRadius_or ∧ type_of% @bhms18_lem2_6_littlewood_offord_bool ∧
    type_of% @littlewood_offord_bool_conditioned ∧ type_of% @bhms18_claim4_4_hardDist_zero_lt ∧
    type_of% @bhms18_prop2_1_and_2_3_exact_and_small_eps ∧ type_of% @bhms18_thm4_5_repaired :=
  ⟨@PNP.MZ13DecisionTreeRegularityCore.littlewood_offord_anticonc,
   @PNP.MZ13DecisionTreeRegularityCore.one_sub_pow_ceil_inv_le_half, @PNP.PaturiSymApprox.exactDeg_or,
   @PNP.PaturiSymApprox.minsky_papert_symmetrization, @PNP.PaturiSymApprox.jumpRadius_or,
   @bhms18_lem2_6_littlewood_offord_bool, @littlewood_offord_bool_conditioned,
   @bhms18_claim4_4_hardDist_zero_lt, @bhms18_prop2_1_and_2_3_exact_and_small_eps, @bhms18_thm4_5_repaired⟩
/-! ## Section 3: `Type 0` Clocked `BinaryMachine` & `decide` Witnesses + Peano-Free Barriers -/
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
private def maskCover4Leaf (acc : Nat) : Bool :=
  decide (bitAt acc 7 * bitAt acc 3 + bitAt acc 6 * bitAt acc 2 +
    bitAt acc 5 * bitAt acc 1 + bitAt acc 4 * bitAt acc 0 = 1)
private def twoFormHC3Leaf (acc : Nat) : Bool :=
  let hitA := bitAt acc 8 * bitAt acc 2 + bitAt acc 7 * bitAt acc 1 + bitAt acc 6 * bitAt acc 0
  let hitB := bitAt acc 5 * bitAt acc 2 + bitAt acc 4 * bitAt acc 1 + bitAt acc 3 * bitAt acc 0
  decide (hitA = 1 ∨ hitB = 1)
/-- Constructive `Type 0` Boolean decider on `8`-bit words `[s0..s3, x0..x3]` testing single-hyperplane
unique-isolation covering `L_s(x) = ∑_{i=0}^3 s_i x_i = 1` (`Lemma 3.3`). -/
def bhms18MaskCover4Word (w : PNP.HeytingRefutationLattice.Word) : Bool := bitTreeEval maskCover4Leaf 0 8 0 w
/-- Constructive `Type 0` Boolean decider on `9`-bit words `[a0..a2, b0..b2, x0..x2]` testing 2-form
hyperplane covering `1 - (1 - L_a(x))(1 - L_b(x)) = 1` (`Definition 1.2` / `HCPoly.eval_eq_one_iff`). -/
def bhms18TwoFormHC3Word (w : PNP.HeytingRefutationLattice.Word) : Bool := bitTreeEval twoFormHC3Leaf 0 9 0 w
/-- Kernel-checked `decide` witnesses for `BHMS18` (`P(0^n) = 0`, `[BHMS18-E1]` `ℓ = 0, |x| = 2` failure
`L_{1^4}(1,1,0,0) = 2 ≠ 1` vs half-open `ℓ = 1` hit, 2-form covering, and `[BHMS18-E1..E5]` refutations). -/
theorem bhms18_type0_and_decide_witnesses_exact :
    (∀ s0 s1 s2 s3 : Bool, bhms18MaskCover4Word [s0, s1, s2, s3, false, false, false, false] = false) ∧
    (bhms18MaskCover4Word [true, true, true, true, true, true, false, false] = false ∧
      bhms18MaskCover4Word [true, false, true, false, true, true, false, false] = true) ∧
    (∀ a0 a1 a2 b0 b1 b2 : Bool,
      bhms18TwoFormHC3Word [a0, a1, a2, b0, b1, b2, false, false, false] = false) ∧
    (2 * 2 ^ 30 < 2297730633 ∧ 2 ^ 15 ≤ 39203 ∧ 39203 < 2 ^ 16 ∧ (3 : Nat) ^ 3 * 2 ≤ 4 ^ 3) ∧
    type_of% @bhms18_e1_closed_epoch_and_cutoff_refutation ∧ type_of% @bhms18_e2_claim4_9_k3_refutation ∧
    type_of% @bhms18_e3_claim4_10_chernoff_and_ell0_refutation ∧
    type_of% @bhms18_e4_thm4_5_parameter_and_complement_refutation ∧
    type_of% @bhms18_e5_claim2_7_typo_refutation ∧ type_of% @bhms18_e5_two_sided_or_combine_refutation := by
  refine ⟨fun s0 s1 s2 s3 => ?_, by decide, fun a0 a1 a2 b0 b1 b2 => ?_, by decide,
    @bhms18_e1_closed_epoch_and_cutoff_refutation, @bhms18_e2_claim4_9_k3_refutation,
    @bhms18_e3_claim4_10_chernoff_and_ell0_refutation, @bhms18_e4_thm4_5_parameter_and_complement_refutation,
    @bhms18_e5_claim2_7_typo_refutation, @bhms18_e5_two_sided_or_combine_refutation⟩
  · cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> decide
  · cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> decide
/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` membership for
`bhms18MaskCover4Word` and `bhms18TwoFormHC3Word` via `HeytingFPBinaryBridge` (pure `BM`). -/
theorem bhms18_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bhms18MaskCover4Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [bhms18MaskCover4Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [bhms18MaskCover4Word w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bhms18TwoFormHC3Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [bhms18TwoFormHC3Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [bhms18TwoFormHC3Word w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bhms18MaskCover4Word w]) :=
    core_bitTreeEval maskCover4Leaf 0 8 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bhms18TwoFormHC3Word w]) :=
    core_bitTreeEval twoFormHC3Leaf 0 9 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩
/-- **Unconditional `BHMS18` + Literature Bridges + `Type 0` + Peano-Free 4-Barriers:**
Combines `BHMS18ProbabilisticDegreeORPackage`, both literature bridges, `Type 0` clocked `BinaryMachine`
deciders and `decide` witnesses, `HeytingFPBinaryBridge`, `AlgebrizationBarrier`, `NaturalProofsBarrier`,
`PichVTC0AndVNC1Unprovability`, `HL25DecisionTreeAndSmallBiasBarrier`, and choice-free constructive
separations without assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem bhms18_type0_and_peano_free_barriers_bridge :
    BHMS18ProbabilisticDegreeORPackage ∧ type_of% @bhms18_tarui93_ac0_prob_poly_bridge ∧
    type_of% @bhms18_mz13_paturi_anticoncentration_bridge ∧ type_of% @bhms18_type0_and_decide_witnesses_exact ∧
    type_of% @bhms18_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨bhms18_probabilistic_degree_or_atlas, bhms18_tarui93_ac0_prob_poly_bridge,
   bhms18_mz13_paturi_anticoncentration_bridge, bhms18_type0_and_decide_witnesses_exact,
   bhms18_type0_words_clocked_polytime, @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩
/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/
/-- **Isolated Peano-Consistent Capstone (`bhms18_grand_barrier_and_escape_capstone`):**
The **sole** theorem in the Bhandari–Harsha–Molli–Srinivasan (`BHMS18`) formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting `BHMS18ProbabilisticDegreeORPackage`
and all Peano-free bridges with `hl25_grand_barrier_synthesis` and `four_barrier_and_escape_route_synthesis`. -/
theorem bhms18_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    BHMS18ProbabilisticDegreeORPackage ∧ type_of% @bhms18_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨bhms18_probabilistic_degree_or_atlas, bhms18_type0_and_peano_free_barriers_bridge,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩
end PNP.BHMS18ProbabilisticDegreeORAtlas
