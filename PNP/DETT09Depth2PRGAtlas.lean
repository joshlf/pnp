/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DETT09SmallBiasSandwichCore
import PNP.DETT09GeneralDNFFoolingTheorem
import PNP.DETT09SmallBiasDNFLowerBoundTheorem
import PNP.GMRTV12PseudorandomRestrictCore
import PNP.GMRTV12IteratedRestrictionPRGCore
import PNP.GMRTV12ROCNFFoolingTheorem
import PNP.HL25ProbablyUniformPRGCore
import PNP.Boppana97DNFInfluenceBoundCore
import PNP.LT21DNFCoverEncodingCore
import PNP.RZ21FarkasAmortizedDualityTheorem
import PNP.HeytingFPBinaryBridge
import PNP.HL25DecisionTreeAndSmallBiasBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
/-!
# Atlas: Improved Pseudorandom Generators for Depth-2 Circuits (`DETT09`)

Unified `PNP.*`-only capstone for Anindya De, Omid Etesami, Luca Trevisan, and Madhur Tulsiani,
*"Improved Pseudorandom Generators for Depth 2 Circuits"*, *ECCC TR09-141*
(`https://eccc.weizmann.ac.il/report/2009/141/`) / *RANDOM 2010*, LNCS 6302, pp. 504–517
(`doi:10.1007/978-3-642-15369-3_38`):
1. `DETT09Depth2PRGPackage` & `dett09_depth2_prg_atlas`: LP sandwich duality (`Propositions 2.6–2.7`,
   `[DETT09-E5]`), constructive cyclotomic `𝔽₂[x]/(x^(2·3^r)+x^(3^r)+1)` AGHP small-bias generator,
   zero-black-box switching-lemma general DNF/CNF fooling (`Observation 2.9`, `Lemmas 4.3–4.5`,
   `Theorems 4.1–4.2`, `[DETT09-E1, E6]`), and exact Section 5 + Appendix A lower bounds
   (`Theorems 5.1, 5.4, 5.9`, `Fact 5.2`, `Claims 5.3, 5.6, A.1`, `Corollaries 5.7, 5.10`,
   `Lemma 5.8`, `[DETT09-E2..E4]`).
2. Live literature bridges (`GMRTV12`, `HL25`, `Boppana97`, `LT21`, `RZ21`).
3. Constructive `Type 0` clocked `BinaryMachine` deciders (`HeytingFPBinaryBridge`, pure `BM`),
   kernel-checked `decide` witnesses, Peano-free 4-barriers, and isolated Peano capstone.
-/
set_option autoImplicit false
namespace PNP.DETT09Depth2PRGAtlas
open PNP.DETT09SmallBiasSandwichCore
open PNP.DETT09GeneralDNFFoolingTheorem
open PNP.DETT09SmallBiasDNFLowerBoundTheorem
/-! ## Section 1: Unified `DETT09` Package & Atlas Capstone -/
/-- Complete zero-black-box formalized package of De–Etesami–Trevisan–Tulsiani (`ECCC TR09-141` /
*RANDOM 2010*), uniting LP sandwich duality (`Propositions 2.6–2.7`), constructive cyclotomic AGHP
small-bias spaces, switching-lemma depth-2 fooling (`Theorems 3.1, 4.1, 4.2`, `Lemmas 4.3–4.5`),
read-once and `MOD_3` small-bias lower bounds (`Theorems 5.1, 5.4, 5.9`, `Appendix A Claim A.1`),
and all `[DETT09-E1..E6]` errata refutations and repairs. -/
structure DETT09Depth2PRGPackage : Prop where
  fourierL1_mul_le_field : type_of% @fourierL1_mul_le
  prop2_6_sandwich_fooling : type_of% @dett09_prop2_6_sandwich_fooling
  prop2_6_unified_sandwich_fooling : type_of% @dett09_prop2_6_unified_sandwich_fooling
  prop2_7_separated_lp_converse : type_of% @dett09_prop2_7_separated_lp_converse
  prop2_6_2_7_sandwich_iff : type_of% @dett09_prop2_6_2_7_sandwich_iff
  prop2_7_unified_two_eps_cor : type_of% @dett09_prop2_7_unified_two_eps_cor
  e5_and2_shared_sandwich_refutation : type_of% @dett09_e5_and2_shared_sandwich_refutation
  two_primitive_root_mod_three_pow_field : type_of% @two_primitive_root_mod_three_pow
  cyclotomicPhi_irreducible_field : type_of% @cyclotomicPhi_irreducible
  cyclotomicAGHPGen_isEpsBiased_field : type_of% @cyclotomicAGHPGen_isEpsBiased
  cyclotomicRank_bounds_field : type_of% @cyclotomicRank_bounds
  cyclotomicAGHP_for_degree_field : type_of% @cyclotomicAGHP_for_degree
  cyclotomicAGHPBitOps_le_field : type_of% @cyclotomicAGHPBitOps_le
  cyclotomic_r1_concrete_witness_field : type_of% @cyclotomic_r1_concrete_witness
  obs2_9_termEvalQ_fourierL1_le_one_field : type_of% @obs2_9_termEvalQ_fourierL1_le_one
  e6_dnfNormalize_bridge : type_of% @dett09_e6_dnfNormalize_bridge
  lemma4_3_sandwich_of_l2_approx : type_of% @dett09_lemma4_3_sandwich_of_l2_approx
  lemma4_4_wigderson_telescoping : type_of% @dett09_lemma4_4_wigderson_telescoping
  dtree_fourierL1_le_two_pow_depth_field : type_of% @dtree_fourierL1_le_two_pow_depth
  dtree_fourierCoeff_eq_zero_field : type_of% @dtree_fourierCoeff_eq_zero_of_depth_lt
  expect_restrictPMF_fourierCoeff_field : type_of% @expect_restrictPMF_fourierCoeff
  expect_restrictPMF_high_fourier_sq_field : type_of% @expect_restrictPMF_high_fourier_sq
  maskPMF_card_inter_gt_ge_half_field : type_of% @maskPMF_card_inter_gt_ge_half
  lemma4_5_dnf_fourier_truncation : type_of% @dett09_lemma4_5_dnf_fourier_truncation
  thm4_1_width_dnf_epsBiased : type_of% @dett09_thm4_1_width_dnf_epsBiased
  thm4_1_width_dnf_cyclotomicPRG : type_of% @dett09_thm4_1_width_dnf_cyclotomicPRG
  thm4_2_general_dnf_epsBiased : type_of% @dett09_thm4_2_general_dnf_epsBiased
  thm4_2_general_dnf_cyclotomicPRG : type_of% @dett09_thm4_2_general_dnf_cyclotomicPRG
  thm4_2_general_cnf_cyclotomicPRG : type_of% @dett09_thm4_2_general_cnf_cyclotomicPRG
  e1_printed_case2_refutation : type_of% @dett09_e1_printed_case2_refutation
  e1_repaired_tau_bounds : type_of% @dett09_e1_repaired_tau_bounds
  thm3_1_readOnce_cyclotomic_bridge : type_of% @dett09_thm3_1_readOnce_cyclotomic_bridge
  fact5_2_ip2_fourier_exact_field : type_of% @fact5_2_ip2_fourier_exact
  e2_fact5_2_and_t4_refutation : type_of% @dett09_e2_fact5_2_and_t4_refutation
  claim5_3_ip2ZeroDist_isEpsBiased_field : type_of% @claim5_3_ip2ZeroDist_isEpsBiased
  thm5_1_readOnce_dnf_lb : type_of% @dett09_thm5_1_readOnce_dnf_lb
  claimA_1_monicPolyRootDist_field : type_of% @claimA_1_monicPolyRootDist
  claim5_6_polyBlockDist_bias_field : type_of% @claim5_6_polyBlockDist_bias
  e3_m2_d1_boundary_refutation : type_of% @dett09_e3_m2_d1_boundary_refutation
  thm5_4_and_cor5_7_readOnce_dnf_lb : type_of% @dett09_thm5_4_and_cor5_7_readOnce_dnf_lb
  thm5_4_gf4_d1_witness : type_of% @dett09_thm5_4_gf4_d1_witness
  mod3CharSum_exact_invariants_field : type_of% @mod3CharSum_exact_invariants
  lemma5_8_mod3_bias_field : type_of% @lemma5_8_mod3_bias
  thm5_9_mod3_dnf_lb : type_of% @dett09_thm5_9_mod3_dnf_lb
  cor5_10_mod3_log_sq_tightness : type_of% @dett09_cor5_10_mod3_log_sq_tightness
  mod3_concrete_n3_witness_field : type_of% @mod3_concrete_n3_witness
/-- Master witness of `DETT09Depth2PRGPackage` using standard Lean axioms only. -/
theorem dett09_depth2_prg_atlas : DETT09Depth2PRGPackage :=
  ⟨@fourierL1_mul_le, @dett09_prop2_6_sandwich_fooling, @dett09_prop2_6_unified_sandwich_fooling,
   @dett09_prop2_7_separated_lp_converse, @dett09_prop2_6_2_7_sandwich_iff,
   @dett09_prop2_7_unified_two_eps_cor, @dett09_e5_and2_shared_sandwich_refutation,
   @two_primitive_root_mod_three_pow, @cyclotomicPhi_irreducible, @cyclotomicAGHPGen_isEpsBiased,
   @cyclotomicRank_bounds, @cyclotomicAGHP_for_degree, @cyclotomicAGHPBitOps_le,
   @cyclotomic_r1_concrete_witness, @obs2_9_termEvalQ_fourierL1_le_one, @dett09_e6_dnfNormalize_bridge,
   @dett09_lemma4_3_sandwich_of_l2_approx, @dett09_lemma4_4_wigderson_telescoping,
   @dtree_fourierL1_le_two_pow_depth, @dtree_fourierCoeff_eq_zero_of_depth_lt,
   @expect_restrictPMF_fourierCoeff, @expect_restrictPMF_high_fourier_sq,
   @maskPMF_card_inter_gt_ge_half, @dett09_lemma4_5_dnf_fourier_truncation,
   @dett09_thm4_1_width_dnf_epsBiased, @dett09_thm4_1_width_dnf_cyclotomicPRG,
   @dett09_thm4_2_general_dnf_epsBiased, @dett09_thm4_2_general_dnf_cyclotomicPRG,
   @dett09_thm4_2_general_cnf_cyclotomicPRG, @dett09_e1_printed_case2_refutation,
   @dett09_e1_repaired_tau_bounds, @dett09_thm3_1_readOnce_cyclotomic_bridge,
   @fact5_2_ip2_fourier_exact, @dett09_e2_fact5_2_and_t4_refutation, @claim5_3_ip2ZeroDist_isEpsBiased,
   @dett09_thm5_1_readOnce_dnf_lb, @claimA_1_monicPolyRootDist, @claim5_6_polyBlockDist_bias,
   @dett09_e3_m2_d1_boundary_refutation, @dett09_thm5_4_and_cor5_7_readOnce_dnf_lb,
   @dett09_thm5_4_gf4_d1_witness, @mod3CharSum_exact_invariants, @lemma5_8_mod3_bias,
   @dett09_thm5_9_mod3_dnf_lb, @dett09_cor5_10_mod3_log_sq_tightness, @mod3_concrete_n3_witness⟩
/-! ## Section 2: Literature Bridges (`GMRTV12`, `HL25`, `Boppana97`, `LT21`, `RZ21`) -/
/-- **`GMRTV12` & `HL25` Small-Bias / Depth-2 PRG Bridge:**
Unites `GMRTV12` (`aghpBitGen_isEpsBiased`, `rocnf_bonferroni_epsBiased_fooling`,
`gmrtv12_rocnf_prg_theorem`, `gmrtv12_rodnf_prg_theorem`) and `HL25` (`parseval_eq`,
`theorem1_5_fool_decisionTree`, `theorem1_7_smallBias_seed_lower_bound`,
`corollary6_6_smallBias_cannot_prove_hl25`) with `DETT09`'s computable cyclotomic AGHP generator,
read-once bridge (`Theorem 3.1`), general DNF PRG (`Theorem 4.2`), and matching small-bias lower
bounds (`Theorem 5.1`, `Corollary 5.10`). -/
theorem dett09_gmrtv12_hl25_prg_bridge :
    type_of% @PNP.GMRTV12PseudorandomRestrictCore.aghpBitGen_isEpsBiased ∧
    type_of% @PNP.GMRTV12IteratedRestrictionPRGCore.rocnf_bonferroni_epsBiased_fooling ∧
    type_of% @PNP.GMRTV12ROCNFFoolingTheorem.gmrtv12_rocnf_prg_theorem ∧
    type_of% @PNP.GMRTV12ROCNFFoolingTheorem.gmrtv12_rodnf_prg_theorem ∧
    type_of% @PNP.HL25ProbablyUniformPRGCore.parseval_eq ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.theorem1_5_fool_decisionTree ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.theorem1_7_smallBias_seed_lower_bound ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.corollary6_6_smallBias_cannot_prove_hl25 ∧
    type_of% @cyclotomicAGHP_for_degree ∧ type_of% @dett09_thm3_1_readOnce_cyclotomic_bridge ∧
    type_of% @dett09_thm4_2_general_dnf_cyclotomicPRG ∧ type_of% @dett09_thm5_1_readOnce_dnf_lb ∧
    type_of% @dett09_cor5_10_mod3_log_sq_tightness :=
  ⟨@PNP.GMRTV12PseudorandomRestrictCore.aghpBitGen_isEpsBiased,
   @PNP.GMRTV12IteratedRestrictionPRGCore.rocnf_bonferroni_epsBiased_fooling,
   @PNP.GMRTV12ROCNFFoolingTheorem.gmrtv12_rocnf_prg_theorem,
   @PNP.GMRTV12ROCNFFoolingTheorem.gmrtv12_rodnf_prg_theorem,
   @PNP.HL25ProbablyUniformPRGCore.parseval_eq,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.theorem1_5_fool_decisionTree,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.theorem1_7_smallBias_seed_lower_bound,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.corollary6_6_smallBias_cannot_prove_hl25,
   @cyclotomicAGHP_for_degree, @dett09_thm3_1_readOnce_cyclotomic_bridge,
   @dett09_thm4_2_general_dnf_cyclotomicPRG, @dett09_thm5_1_readOnce_dnf_lb,
   @dett09_cor5_10_mod3_log_sq_tightness⟩
/-- **`Boppana97`, `LT21`, & `RZ21` Switching-Lemma / Normalization / LP-Duality Bridge:**
Unites `Boppana97` (`hastad_switching_lemma_rp`), `LT21` (`dnfNormalize_eval`,
`dnfNormalize_hasWidth`, `dnfNormalize_hasRead`), and `RZ21` (`strong_lp_duality_rat`) directly with
`DETT09`'s LP sandwich equivalence (`Propositions 2.6–2.7`), `[DETT09-E6]` normalization bridge,
zero-black-box `Lemma 4.5` Fourier truncation, and De Morgan dual general CNF PRG. -/
theorem dett09_boppana97_lt21_rz21_bridge :
    type_of% @PNP.Boppana97DNFInfluenceBoundCore.hastad_switching_lemma_rp ∧
    type_of% @PNP.LT21DNFCoverEncodingCore.dnfNormalize_eval ∧
    type_of% @PNP.LT21DNFCoverEncodingCore.dnfNormalize_hasWidth ∧
    type_of% @PNP.LT21DNFCoverEncodingCore.dnfNormalize_hasRead ∧
    type_of% @PNP.RZ21FarkasAmortizedDualityTheorem.strong_lp_duality_rat ∧
    type_of% @dett09_prop2_6_2_7_sandwich_iff ∧ type_of% @dett09_e6_dnfNormalize_bridge ∧
    type_of% @dett09_lemma4_5_dnf_fourier_truncation ∧
    type_of% @dett09_thm4_2_general_cnf_cyclotomicPRG :=
  ⟨@PNP.Boppana97DNFInfluenceBoundCore.hastad_switching_lemma_rp,
   @PNP.LT21DNFCoverEncodingCore.dnfNormalize_eval,
   @PNP.LT21DNFCoverEncodingCore.dnfNormalize_hasWidth,
   @PNP.LT21DNFCoverEncodingCore.dnfNormalize_hasRead,
   @PNP.RZ21FarkasAmortizedDualityTheorem.strong_lp_duality_rat,
   @dett09_prop2_6_2_7_sandwich_iff, @dett09_e6_dnfNormalize_bridge,
   @dett09_lemma4_5_dnf_fourier_truncation, @dett09_thm4_2_general_cnf_cyclotomicPRG⟩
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
private def tribes4Leaf (acc : Nat) : Bool :=
  decide ((bitAt acc 7 = 1 ∧ bitAt acc 6 = 1) ∨ (bitAt acc 5 = 1 ∧ bitAt acc 4 = 1) ∨
    (bitAt acc 3 = 1 ∧ bitAt acc 2 = 1) ∨ (bitAt acc 1 = 1 ∧ bitAt acc 0 = 1))
private def mod3Block2x3Leaf (acc : Nat) : Bool :=
  let w0 := bitAt acc 5 + bitAt acc 4 + bitAt acc 3
  let w1 := bitAt acc 2 + bitAt acc 1 + bitAt acc 0
  decide (w0 % 3 ≠ 0 ∨ w1 % 3 ≠ 0)
/-- Constructive `Type 0` Boolean decider on `8`-bit words evaluating the 4-term width-2 read-once
Tribes DNF `(x₀ ∧ x₁) ∨ (x₂ ∧ x₃) ∨ (x₄ ∧ x₅) ∨ (x₆ ∧ x₇)` (`Theorems 5.1, 5.4`). -/
def dett09Tribes4Word (w : PNP.HeytingRefutationLattice.Word) : Bool := bitTreeEval tribes4Leaf 0 8 0 w
/-- Constructive `Type 0` Boolean decider on `6`-bit words evaluating the 2-block `MOD_3` DNF
`(HW(x₀..x₂) % 3 ≠ 0) ∨ (HW(x₃..x₅) % 3 ≠ 0)` (`Theorem 5.9`). -/
def dett09Mod3BlockWord (w : PNP.HeytingRefutationLattice.Word) : Bool := bitTreeEval mod3Block2x3Leaf 0 6 0 w
/-- Kernel-checked `decide` witnesses for `DETT09` (`Type 0` Tribes and `MOD_3` word deciders,
`𝔽₂[x]/(x⁶ + x³ + 1)` cyclotomic arithmetic, `MOD_3` `Q = 2 * 3^(|S|-1)`, `𝔽₄, d = 1` gap `81/256`,
and `[DETT09-E1..E5]` refutations). -/
theorem dett09_type0_and_decide_witnesses_exact :
    (dett09Tribes4Word [false, true, true, false, false, false, true, false] = false ∧
      dett09Tribes4Word [false, false, true, true, false, false, false, false] = true) ∧
    (dett09Mod3BlockWord [false, false, false, true, true, true] = false ∧
      dett09Mod3BlockWord [true, false, false, false, false, false] = true) ∧
    type_of% @cyclotomic_r1_concrete_witness ∧
    type_of% @dett09_e5_and2_shared_sandwich_refutation ∧
    type_of% @dett09_e1_printed_case2_refutation ∧
    type_of% @dett09_e2_fact5_2_and_t4_refutation ∧
    type_of% @dett09_e3_m2_d1_boundary_refutation ∧
    type_of% @dett09_thm5_4_gf4_d1_witness ∧
    type_of% @mod3_concrete_n3_witness :=
  ⟨by decide, by decide, @cyclotomic_r1_concrete_witness, @dett09_e5_and2_shared_sandwich_refutation,
   @dett09_e1_printed_case2_refutation, @dett09_e2_fact5_2_and_t4_refutation,
   @dett09_e3_m2_d1_boundary_refutation, @dett09_thm5_4_gf4_d1_witness, @mod3_concrete_n3_witness⟩
/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` membership for
`dett09Tribes4Word` and `dett09Mod3BlockWord` via `HeytingFPBinaryBridge` (pure `BM`). -/
theorem dett09_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [dett09Tribes4Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [dett09Tribes4Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [dett09Tribes4Word w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [dett09Mod3BlockWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [dett09Mod3BlockWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [dett09Mod3BlockWord w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [dett09Tribes4Word w]) :=
    core_bitTreeEval tribes4Leaf 0 8 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [dett09Mod3BlockWord w]) :=
    core_bitTreeEval mod3Block2x3Leaf 0 6 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩
/-- **Unconditional `DETT09` + Literature Bridges + `Type 0` + Peano-Free 4-Barriers:**
Combines `DETT09Depth2PRGPackage`, both literature bridges, `Type 0` clocked `BinaryMachine` deciders
and `decide` witnesses, `HeytingFPBinaryBridge`, `AlgebrizationBarrier`, `NaturalProofsBarrier`,
`PichVTC0AndVNC1Unprovability`, `HL25DecisionTreeAndSmallBiasBarrier`, and choice-free constructive
separations without assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem dett09_type0_and_peano_free_barriers_bridge :
    DETT09Depth2PRGPackage ∧ type_of% @dett09_gmrtv12_hl25_prg_bridge ∧
    type_of% @dett09_boppana97_lt21_rz21_bridge ∧ type_of% @dett09_type0_and_decide_witnesses_exact ∧
    type_of% @dett09_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨dett09_depth2_prg_atlas, dett09_gmrtv12_hl25_prg_bridge, dett09_boppana97_lt21_rz21_bridge,
   dett09_type0_and_decide_witnesses_exact, dett09_type0_words_clocked_polytime,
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
/-- **Isolated Peano-Consistent Capstone (`dett09_grand_barrier_and_escape_capstone`):**
The **sole** theorem in the De–Etesami–Trevisan–Tulsiani (`DETT09`) formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting `DETT09Depth2PRGPackage`
and all Peano-free bridges with `hl25_grand_barrier_synthesis` and
`four_barrier_and_escape_route_synthesis`. -/
theorem dett09_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    DETT09Depth2PRGPackage ∧ type_of% @dett09_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨dett09_depth2_prg_atlas, dett09_type0_and_peano_free_barriers_bridge,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩
end PNP.DETT09Depth2PRGAtlas
