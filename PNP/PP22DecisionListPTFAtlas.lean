/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PP22RationalIntervalApproxCore
import PNP.PP22DecisionListPTFUpperCore
import PNP.PP22HammingBallPTFTradeoffTheorem
import PNP.KS04ChebyshevAndDecisionListPTFCore
import PNP.DNFLearningPTFKS04Atlas
import PNP.AlonVuAndPodolskiiPTFWeightLB
import PNP.Podolskii13ImprovedPTFWeightLB
import PNP.PaturiMinskyPapertSymCore
import PNP.PaturiSymmetricApproxDegreeTheorem
import PNP.R21DecisionListShrinkageTheorem
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.SATTimeSpaceTradeoff
import PNP.EasyWitnessWilliamsBridge
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
/-! # Atlas: Polynomial Threshold Functions for Decision Lists & Hamming-Ball Phase Transition (`PP22`)
Synthesis atlas unifying the four-module zero-black-box formalization of Podolskii and Proskurin, *"Polynomial Threshold
Functions for Decision Lists"*, *ISAAC* LIPIcs 248:52 (`https://doi.org/10.4230/LIPIcs.ISAAC.2022.52`,
`https://doi.org/10.48550/arXiv.2207.09371`), and the inlined univariate interval-decay polynomial (`§3.2–3.4`,
`Theorem 3.7`) of Sherstov, *"Algorithmic Polynomials"*, *SIAM J. Comput.* 49(6):1173–1231
(`https://doi.org/10.1137/19M1278831`, `https://doi.org/10.48550/arXiv.1801.04607`), using strictly `PNP.*` imports:
1. `PP22RationalIntervalApproxCore`: rational Chebyshev/Taylor/Bernstein `B₀ = 50` interval decay (`[PP22-E1..E2]`).
2. `PP22DecisionListPTFUpperCore`: cleared `ℤ[X]` weights, canonicalization, `Thms 4–5`, `Cor 1` (`[PP22-E3..E4]`).
3. `PP22HammingBallPTFTradeoffTheorem`: `Corollaries 2–6`, Balanced-Winnow, `Theorems 6–8` (`[PP22-E5..E8]`).
4. `PP22DecisionListPTFAtlas`: `decide` witnesses, `Type 0` clocked `BMPolyTimeFn`, PTF/DL anchors, 4 barriers. -/
set_option autoImplicit false
namespace PNP.PP22DecisionListPTFAtlas
open PNP.PP22RationalIntervalApproxCore PNP.PP22DecisionListPTFUpperCore PNP.PP22HammingBallPTFTradeoffTheorem
/-! ## Section 1: Concrete Kernel Witnesses & Master `PP22` Theorem Package -/
private def mkBool3 (b0 b1 b2 : Bool) : Fin 3 → Bool | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | _ => b2
private def mkBool4 (b0 b1 b2 b3 : Bool) : Fin 4 → Bool | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | _ => b3
/-- Concrete 3-variable literal decision list `(x₀ ↦ true; ¬x₁ ↦ false; x₂ ↦ true; default false)`. -/
def sampleLitDL3 : LitDL 3 := ⟨[((0, true), true), ((1, false), false), ((2, true), true)], false⟩
/-- **Concrete Kernel-Checked `PP22` Witnesses (`concrete_pp22_witnesses`):** Verifies exact evaluations of `ceilCbrt`,
  `[PP22-E4]` `64 / 4^2 = 4 < 16`, `oddMaxBitBool` and `oddMaxBitLitDL` on concrete 4-bit inputs, `sampleLitDL3.eval` on
  3-bit inputs, variable canonicalization `canonLitDL` (`[PP22-E4..E5]`, collapsing repeated and complementary `x₀`
  rules to length `1` with updated default `false`), Hamming-ball negative-literal pruning `canonHammingModDL`
  (`[PP22-E5]`), and `Lit.toPolyExpr` evaluation. -/
theorem concrete_pp22_witnesses :
    ceilCbrt 64 = 4 ∧ (64 / (4 ^ 2) = 4 ∧ 4 < 16) ∧
    oddMaxBitBool (mkBool4 false false false false) = true ∧ oddMaxBitBool (mkBool4 true false true false) = false ∧
    oddMaxBitBool (mkBool4 true false false true) = true ∧
    (oddMaxBitLitDL 4).eval (mkBool4 true false true false) = false ∧
    sampleLitDL3.eval (mkBool3 true false false) = true ∧ sampleLitDL3.eval (mkBool3 false true false) = false ∧
    (let Lc := canonLitDL (⟨[((0, true), true), ((0, true), false), ((0, false), false)], true⟩ : LitDL 2)
     Lc.rules.length = 1 ∧ Lc.defaultOut = false) ∧
    (canonHammingModDL 1 ([((0, false), 1), ((1, false), -1), ((2, true), 1)] : ModLitDL 3)).length = 2 ∧
    PNP.AlonVuAndPodolskiiPTFWeightLB.PolyExpr.eval
      (Lit.toPolyExpr ((0, false) : Lit 2)) (boolToBitZ (fun _ => false)) = 1 :=
  ⟨by decide, ⟨by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide,
   ⟨by decide, by decide⟩, by decide, by decide⟩
/-- Master theorem bundle covering every core lemma, `[PP22-E1..E8]` refutation and repair, decision-list PTF upper
  bound, Balanced-Winnow mistake bound, and Hamming-ball phase-transition theorem across `PP22`
  (`https://doi.org/10.4230/LIPIcs.ISAAC.2022.52`) and Sherstov '18 (`https://doi.org/10.1137/19M1278831`). -/
structure PP22DecisionListPTFAtlasPackage : Prop where
  polyWeightQ_comp : type_of% @polyWeightQ_comp_le
  homogClear_rat : type_of% @homogClear_map_rat
  chebQ_growth_rat : type_of% @chebQ_upper_growth_rat
  cheb_growth_sqrt : type_of% @cheb_real_upper_growth_sqrt
  pp22_e2_refutation : type_of% @pp22_e2_p6_chebyshev_bound_refutation
  chebQ_ceilSqrt_48 : type_of% @chebQ_ceilSqrt_le_48
  pp22_e1_p1_neg_refutation : type_of% @pp22_e1_published_p1_negative_at_5
  pp22_e1_cor34_overshoot : type_of% @pp22_e1_sherstov_unscaled_cor34_overshoot
  six_A_p1_cleared : type_of% @six_mul_A_mul_p1PolyQ
  p1_bounds : type_of% @p1PolyQ_bounds
  sherstov_lem_3_5 : type_of% @sherstov18_lemma_3_5
  p2_decay : type_of% @p2Q_decay_on_two_ninths_one
  bernstein_upper_mgf : type_of% @bernsteinTailQ_upper_mgf
  bernstein_lower_mgf : type_of% @bernsteinTailQ_lower_mgf
  sherstov_lem_3_6 : type_of% @sherstov18_lemma_3_6
  thm3_interval_approx : type_of% @pp22_thm_3_rational_interval_approx
  clearConst_mul_poly : type_of% @pp22ClearConst_mul_intervalPolyQ
  clearConst_ub : type_of% @pp22ClearConst_le
  clearedZ_weight_eq : type_of% @polyWeightZ_pp22IntervalClearedZ_eq
  evalUnivar_polyExpr : type_of% @evalUnivarPolyExpr_spec
  abs_eval_le_weight : type_of% @abs_polyExpr_eval_le_weight
  polyExpr_to_mvPoly : type_of% @polyExprToMvPolyR_spec
  polyExpr_to_ks04 : type_of% @polyExpr_isPTF_to_ks04
  litDL_eq_ks04 : type_of% @LitDL.eval_eq_ks04
  canon_litDL : type_of% @canonLitDL_spec
  canon_modLitDL : type_of% @canonModLitDL_spec
  pp22_e3_Ai_refutation : type_of% @pp22_e3_published_A_i_refutation
  modLitDL_param_approx : type_of% @modLitDL_parametric_approx
  thm4_mod_dl_approx : type_of% @pp22_thm_4_mod_dl_approx
  cor1_mod_dl_ptf : type_of% @pp22_cor_1_mod_dl_ptf
  pp22_e4_cor3_refutation : type_of% @pp22_e4_cor3_exponent_refutation
  thm5_cube_dl_ptf : type_of% @pp22_thm_5_cube_dl_ptf
  cor2_deg_wt_tradeoff : type_of% @pp22_cor_2_degree_weight_tradeoff
  cor3_cube_root_ptf : type_of% @pp22_cor_3_cube_root_dl_ptf
  monom_features_card : type_of% @card_monomFeatures_bounds
  pp22_e8_winnow_drift : type_of% @pp22_e8_winnow_drift_ineq
  thm1_balanced_winnow : type_of% @pp22_thm_1_balanced_winnow_online_learning
  cor4_cube_winnow : type_of% @pp22_cor_4_cube_dl_online_learning
  pp22_e5_jump_refutation : type_of% @pp22_e5_repeated_var_jump_refutation
  canon_hamming_modDL : type_of% @canonHammingModDL_spec
  thm7_hamming_approx : type_of% @pp22_thm_7_hamming_ball_mod_dl_approx
  cor5_hamming_ptf : type_of% @pp22_cor_5_hamming_ball_dl_ptf
  cor6_hamming_winnow : type_of% @pp22_cor_6_hamming_ball_online_learning
  oddMaxBit_dl_eq : type_of% @oddMaxBitLitDL_eval_eq
  pp22_e6_ptilde_refutation : type_of% @pp22_e6_published_ptilde_refutation
  thm8_hamming_weight_lb : type_of% @pp22_thm_8_hamming_ball_oddMaxBit_weight_lb
  thm6_beigel_cube_lb : type_of% @pp22_thm_6_beigel94_cube_weight_lb
/-- Canonical inhabited witness of `PP22DecisionListPTFAtlasPackage` verified using only standard Lean 4 axioms
  (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem pp22_decision_list_ptf_grand_atlas : PP22DecisionListPTFAtlasPackage :=
  ⟨@polyWeightQ_comp_le, @homogClear_map_rat, @chebQ_upper_growth_rat,
   @cheb_real_upper_growth_sqrt, @pp22_e2_p6_chebyshev_bound_refutation, @chebQ_ceilSqrt_le_48,
   @pp22_e1_published_p1_negative_at_5, @pp22_e1_sherstov_unscaled_cor34_overshoot,
   @six_mul_A_mul_p1PolyQ, @p1PolyQ_bounds, @sherstov18_lemma_3_5, @p2Q_decay_on_two_ninths_one,
   @bernsteinTailQ_upper_mgf, @bernsteinTailQ_lower_mgf, @sherstov18_lemma_3_6,
   @pp22_thm_3_rational_interval_approx, @pp22ClearConst_mul_intervalPolyQ, @pp22ClearConst_le,
   @polyWeightZ_pp22IntervalClearedZ_eq, @evalUnivarPolyExpr_spec, @abs_polyExpr_eval_le_weight,
   @polyExprToMvPolyR_spec, @polyExpr_isPTF_to_ks04, @LitDL.eval_eq_ks04, @canonLitDL_spec,
   @canonModLitDL_spec, @pp22_e3_published_A_i_refutation, @modLitDL_parametric_approx,
   @pp22_thm_4_mod_dl_approx, @pp22_cor_1_mod_dl_ptf, @pp22_e4_cor3_exponent_refutation,
   @pp22_thm_5_cube_dl_ptf, @pp22_cor_2_degree_weight_tradeoff, @pp22_cor_3_cube_root_dl_ptf,
   @card_monomFeatures_bounds, @pp22_e8_winnow_drift_ineq,
   @pp22_thm_1_balanced_winnow_online_learning, @pp22_cor_4_cube_dl_online_learning,
   @pp22_e5_repeated_var_jump_refutation, @canonHammingModDL_spec,
   @pp22_thm_7_hamming_ball_mod_dl_approx, @pp22_cor_5_hamming_ball_dl_ptf,
   @pp22_cor_6_hamming_ball_online_learning, @oddMaxBitLitDL_eval_eq,
   @pp22_e6_published_ptilde_refutation, @pp22_thm_8_hamming_ball_oddMaxBit_weight_lb,
   @pp22_thm_6_beigel94_cube_weight_lb⟩
/-! ## Section 2: `Type 0` Clocked `BinaryMachine` Witnesses, Live Anchors & Peano-Free Barriers -/
private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail
private theorem core_wordBitWindow (k : Nat) : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ _ ih =>
    exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq fun _ => rfl
private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool := wordBitWindow k w == [true]
private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl
private theorem core_boolNot {p : PNP.HeytingRefutationLattice.Word → Bool}
    (hp : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w])) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [!p w]) :=
  (PNP.HeytingFPBinaryBridge.core_iteBool hp (PNP.HeytingFPBinaryBridge.core_const [false])
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun w => by cases p w <;> rfl
/-- Constructive `Type 0` Boolean decider evaluating 4-bit `ODD-MAX-BIT_4` (`PP22` Definition 5) on `[b0, b1, b2, b3]`
  via reverse-index `if-then-else` cascade. -/
def oddMaxBit4Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  if wordBitBool 3 w then true else if wordBitBool 2 w then false
  else if wordBitBool 1 w then true else !(wordBitBool 0 w)
/-- Constructive `Type 0` Boolean decider evaluating the 3-variable decision list `sampleLitDL3` (`x₀ ↦ true; ¬x₁ ↦
  false; x₂ ↦ true; default false`) on 3-bit words `[b0, b1, b2]`. -/
def sampleLitDL3Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  if wordBitBool 0 w then true else if !(wordBitBool 1 w) then false else wordBitBool 2 w
/-- Exact agreement of `oddMaxBit4Word` with `oddMaxBitBool` and `oddMaxBitLitDL 4` across all `16` 4-bit Boolean words
  `[b0, b1, b2, b3]`. -/
theorem oddMaxBit4Word_eq_oddMaxBitBool (b0 b1 b2 b3 : Bool) :
    oddMaxBit4Word [b0, b1, b2, b3] = oddMaxBitBool (mkBool4 b0 b1 b2 b3) ∧
    oddMaxBit4Word [b0, b1, b2, b3] = (oddMaxBitLitDL 4).eval (mkBool4 b0 b1 b2 b3) := by revert b0 b1 b2 b3; decide
/-- Exact agreement of `sampleLitDL3Word` with `sampleLitDL3.eval` across all `8` 3-bit Boolean words `[b0, b1, b2]`. -/
theorem sampleLitDL3Word_eq_sampleLitDL3 (b0 b1 b2 : Bool) :
    sampleLitDL3Word [b0, b1, b2] = sampleLitDL3.eval (mkBool3 b0 b1 b2) := by revert b0 b1 b2; decide
/-- Both `oddMaxBit4Word` and `sampleLitDL3Word` are clocked `Type 0` polynomial-time computable in `CorePolyTimeFn`,
  `BMPolyTimeFn` (via `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`), and `PolyTimeFn`. -/
theorem pp22_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [oddMaxBit4Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [oddMaxBit4Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [oddMaxBit4Word w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [sampleLitDL3Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [sampleLitDL3Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [sampleLitDL3Word w])) := by
  have hcore_omb : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [oddMaxBit4Word w]) :=
    (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool 3) (PNP.HeytingFPBinaryBridge.core_const [true])
      (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool 2) (PNP.HeytingFPBinaryBridge.core_const [false])
        (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool 1) (PNP.HeytingFPBinaryBridge.core_const [true])
          (core_boolNot (core_wordBitBool 0))))).of_eq fun w => by
      unfold oddMaxBit4Word; cases wordBitBool 3 w <;> cases wordBitBool 2 w <;> cases wordBitBool 1 w <;> rfl
  have hcore_dl : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [sampleLitDL3Word w]) :=
    (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool 0) (PNP.HeytingFPBinaryBridge.core_const [true])
      (PNP.HeytingFPBinaryBridge.core_iteBool (core_boolNot (core_wordBitBool 1))
        (PNP.HeytingFPBinaryBridge.core_const [false]) (core_wordBitBool 2))).of_eq fun w => by
      unfold sampleLitDL3Word; cases wordBitBool 0 w <;> cases wordBitBool 1 w <;> rfl
  exact ⟨⟨hcore_omb, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore_omb,
      hcore_omb.toPolyTimeFn⟩,
    ⟨hcore_dl, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore_dl, hcore_dl.toPolyTimeFn⟩⟩
/-- **Unconditional `PP22` + `Type 0` Clocked `BMPolyTimeFn` + Live PTF/DL/Shrinkage Anchors + Peano-Free Four-Barrier
  Synthesis (`pp22_type0_and_peano_free_barriers_bridge`):** Unites `PP22DecisionListPTFAtlasPackage`, concrete `decide`
  witnesses, clocked `Type 0` evaluators for `ODD-MAX-BIT_4` and `sampleLitDL3`, live PTF/DNF/approx-degree/shrinkage
  anchors (`KS04`, Alon–Vu / Podolskii '09–'13, Paturi, Rossman), all four Peano-free complexity barriers, and
  choice-free constructive separations, with zero Peano-consistency assumption. -/
theorem pp22_type0_and_peano_free_barriers_bridge :
    PP22DecisionListPTFAtlasPackage ∧ type_of% @concrete_pp22_witnesses ∧
    ((PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [oddMaxBit4Word w]) ∧
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [oddMaxBit4Word w]) ∧
        PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [oddMaxBit4Word w]) ∧
        type_of% @oddMaxBit4Word_eq_oddMaxBitBool) ∧
      (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [sampleLitDL3Word w]) ∧
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [sampleLitDL3Word w]) ∧
        PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [sampleLitDL3Word w]) ∧
        type_of% @sampleLitDL3Word_eq_sampleLitDL3)) ∧
    type_of% @PNP.DNFLearningPTFKS04Atlas.ks04_dnf_learning_atlas ∧
    type_of% @PNP.AlonVuAndPodolskiiPTFWeightLB.podolskii13_gt_exp_n4_cor ∧
    type_of% @PNP.AlonVuAndPodolskiiPTFWeightLB.podolskii09_n_pow_d_cor ∧
    type_of% @PNP.Podolskii13ImprovedPTFWeightLB.podolskii13_high_deg_cor ∧
    type_of% @PNP.PaturiSymApprox.paturi_symmetric_approxDeg_theta ∧
    type_of% @PNP.PaturiSymApprox.orBoolFn_approxDeg_theta ∧
    type_of% @PNP.R21DecisionListShrinkageTheorem.rossman21_theorem3_dl ∧
    type_of% @PNP.R21DecisionListShrinkageTheorem.rossman21_corollary14_odl ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound ∧
    type_of% @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier ∧
    type_of% @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨pp22_decision_list_ptf_grand_atlas, @concrete_pp22_witnesses,
   ⟨⟨pp22_words_clocked_polytime.1.1, pp22_words_clocked_polytime.1.2.1,
     pp22_words_clocked_polytime.1.2.2, @oddMaxBit4Word_eq_oddMaxBitBool⟩,
    ⟨pp22_words_clocked_polytime.2.1, pp22_words_clocked_polytime.2.2.1,
     pp22_words_clocked_polytime.2.2.2, @sampleLitDL3Word_eq_sampleLitDL3⟩⟩,
   @PNP.DNFLearningPTFKS04Atlas.ks04_dnf_learning_atlas,
   @PNP.AlonVuAndPodolskiiPTFWeightLB.podolskii13_gt_exp_n4_cor,
   @PNP.AlonVuAndPodolskiiPTFWeightLB.podolskii09_n_pow_d_cor,
   @PNP.Podolskii13ImprovedPTFWeightLB.podolskii13_high_deg_cor,
   @PNP.PaturiSymApprox.paturi_symmetric_approxDeg_theta, @PNP.PaturiSymApprox.orBoolFn_approxDeg_theta,
   @PNP.R21DecisionListShrinkageTheorem.rossman21_theorem3_dl,
   @PNP.R21DecisionListShrinkageTheorem.rossman21_corollary14_odl,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound,
   @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier,
   @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩
/-! ## Section 3: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/
/-- **Isolated Peano-Consistent Capstone (`pp22_grand_barrier_and_escape_capstone`):** The sole declaration across the
  `PP22` four-module formalization assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting
  `PP22DecisionListPTFAtlasPackage`, the Peano-free `Type 0` and PTF/DL/four-barrier bridge, and
  `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem pp22_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    PP22DecisionListPTFAtlasPackage ∧
    type_of% @pp22_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨pp22_decision_list_ptf_grand_atlas,
   @pp22_type0_and_peano_free_barriers_bridge,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩
end PNP.PP22DecisionListPTFAtlas
