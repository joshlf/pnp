/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SV21ProbDegreeAndSensitivityORCore
import PNP.SV21CramerCountingAndPseudoAddrCore
import PNP.SV21TrulyNVariateProbDegreeTheorem
import PNP.Tarui93ProbIntPolyCore
import PNP.ABKRT21ApproxDegQuarticAndReadOnceCore
import PNP.BBCMWBlockSensitivityDegreeCore
import PNP.Boppana97AverageSensitivityCore
import PNP.HeytingFPBinaryBridge
import PNP.HL25DecisionTreeAndSmallBiasBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Probabilistic Degree of Truly `n`-Variate Boolean Functions (SV21)

This unified `PNP.*`-only atlas packages the complete zero-black-box formalization of Srikanth
Srinivasan and S. Venkitesh, *"On the Probabilistic Degree of an `n`-variate Boolean Function"*,
*APPROX/RANDOM 2021*, LIPIcs Vol. 207, pp. 42:1–42:18
(`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2021.42`; `arXiv:2107.03171v1`,
`https://arxiv.org/abs/2107.03171`, `https://doi.org/10.48550/arXiv.2107.03171`).

It connects SV21 directly to `Tarui93ProbIntPolyCore` (`tarui93_or_poly`, `tarui93_and_poly`),
`ABKRT21ApproxDegQuarticAndReadOnceCore` (`huang_exactDeg_le_spectralSens_sq`,
`midrijanis_hasDTDepth_bs_mul_exactDeg`, `abkrt21_deg_le_s0_s1`, `exactDeg_andOrFn`),
`BBCMWBlockSensitivityDegreeCore` (`bs_le_exactDeg_sq`, `majority_lower_bound`,
`andOr_lower_bound`), and `Boppana97AverageSensitivityCore` (`avgSens_le_avgDepth`,
`avgSens_le_depth`), provides constructive `Type 0` clocked `BinaryMachine` deciders via
`HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn` with kernel-checked `decide` witnesses and
exact `[SV21-E1..E6]` manuscript-errata repairs and refutations, preserves Peano-free barriers, and
isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single final
capstone theorem.

## Four-Section Architecture

1. **Section 1 — Unified `SV21` Package & Atlas Capstone (`SV21ProbabilisticDegreePackage`):**
   - **Module 1 (`SV21ProbDegreeAndSensitivityORCore`):** multilinear polynomial algebra and
     subcube constancy (`MLPoly.degLe_to_bbcmw`, `MLPoly.eval_interp`, `MLPoly.degLe_interp`,
     `MLPoly.evalR_eq_const_of_subcube`), `Fact 9(1–4)` including `[SV21-E6]` rational exponential
     tilting `(8/9)^{20} < 1/10` at `ℓ = 41` (`sv21_fact9_1_hasProbDeg_zero`,
     `sv21_fact9_2_neg`, `sv21_fact9_2_shift`, `sv21_fact9_2_restrict`, `sv21_fact9_2_project`,
     `sv21_fact9_3_majority_markov`, `eight_ninths_pow_twenty_lt_one_tenth`,
     `sv21_fact9_3_one_tenth_le_41_pdeg`, `sv21_fact9_3_inv_nat`, `sv21_fact9_4_comp`),
     unconditional `Theorem 10` via `Tarui93` (`sv21_thm10_tarui93_or`,
     `sv21_thm10_tarui93_or_one_third`, `sv21_thm10_tarui93_or_one_tenth`,
     `pdegEps_andFn_eq_orFn`), `[SV21-E1]` repaired `Lemma 15` over `i ∈ {0..⌈log₂ s⌉}` with
     `p = 13` and refutation (`five_sixths_pow_thirteen_lt_one_tenth`,
     `sv21_e1_lem15_misses_t1_and_nonpow2`, `sv21_lem15_or_from_zero_restrictions`), and
     `Lemma 14` (`sv21_lem14_or_pdeg_le_sens`).
   - **Module 2 (`SV21CramerCountingAndPseudoAddrCore`):** zero-black-box `Lemma 21` Cramer
     rational extraction and fixed-length bit encoding (`factorial_le_two_pow_sq`,
     `abs_det_int01_le_factorial`, `exists_submatrix_mulVec_inj`, `sv21_lem21_cramer_01`,
     `encodeCramerBox_injective`), `[SV21-E4]` pure-`ℕ` `11^{10} < 32 · 10^9` binomial tail,
     Appendix A refutations, and `Lemma 17` (`card_lowDegMonomials_le`,
     `eleven_pow_ten_lt_32_mul_ten_pow_nine`, `sv21_e4_appA_refutations`,
     `binom_tail_one_tenth_pow10_lt`, `sv21_lem17_random_fn_count`), `Theorem 13`
     (`sv21_thm13_hasDTDepth_maxSens_pow6`), Caro–Wei (`caro_wei_indep_set`,
     `indep_set_of_sum_deg_le`), `[SV21-E2]` refutation and repaired `Claim 19`
     (`sv21_e2_claim19_avg_deg_refutation`, `sv21_claim19_pseudoAddressing_of_dtDepth`), and
     `[SV21-E3]` exact `|X| = t` `Claim 20` (`sv21_claim20_pseudoAddressing_pdeg_lower`).
   - **Module 3 (`SV21TrulyNVariateProbDegreeTheorem`):** `Lemma 16` and sensitivity tradeoff
     (`sv21_lem16_small_sens_pdeg_lower`, `one_le_pdeg_of_trulyNVariate`,
     `two_le_maxSens_of_trulyNVariate`, `sv21_lem16_exp_upper_n`, `sv21_real_sens_tradeoff`),
     `Remark 8`, conditional `Theorem 4`, and `Corollary 6` (`sv21_remark8_loglog_lower`,
     `sv21_thm4_conditional_pdeg_lower`, `sv21_cor6_conditional_one_third_lower`), computable
     Hadamard code and `[SV21-E5]` `t = 1` refutation (`hadamardWord_isLinear_and_decode`,
     `isLinearGF2_iff_eq_hadamardWord`, `sum_hadamardWord_orthog`,
     `hadamardWord_dist_and_single_flip_nonLinear`, `sv21_e5_hadamard_t1_refutation`), repaired
     Section 4 Hadamard-addressed function for all `n ≥ 10` (`sv21HadFn_trulyNVariate`,
     `sv21_sec4_hadamard_prob_poly`), unconditional `Corollary 7`
     (`sv21_cor7_unconditional_sqrt_log_upper`, `sv21_cor7_unconditional_asymptotic_upper`), and
     conditional `Theorem 5` (`sv21_thm5_conditional_pdeg_upper`).
2. **Section 2 — Literature Bridges (`Tarui93`, `ABKRT21`, `BBCMW`, `Boppana97`):**
   - `sv21_tarui93_abkrt21_sensitivity_degree_bridge` and
     `sv21_bbcmw_boppana97_polynomial_method_bridge`.
3. **Section 3 — `Type 0` Clocked `BinaryMachine` & `decide` Witnesses + Peano-Free Barriers:**
   - Clocked `CorePolyTimeFn` / `BMPolyTimeFn` / `PolyTimeFn` deciders (`sv21Had2LinearWord`,
     `sv21MiniHadAddrWord`) via `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn` (pure
     `BinaryMachine` combinators), verified via kernel-checked `decide`, alongside Peano-free
     4-barriers.
4. **Section 4 — Isolated Peano-Consistent Capstone (`sv21_grand_barrier_and_escape_capstone`):**
   - The **sole** theorem assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.SV21ProbabilisticDegreeAtlas

/-! ## Section 1: Unified `SV21` Package & Atlas Capstone -/

/-- Complete formalized package of Srinivasan–Venkitesh (*APPROX/RANDOM 2021*,
`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2021.42`; `arXiv:2107.03171v1`,
`https://doi.org/10.48550/arXiv.2107.03171`), uniting all zero-black-box probabilistic degree
foundations, `Tarui93` `OR` bridge, sensitivity-to-`OR` reduction, Cramer rational encoding,
pure-`ℕ` binomial-tail counting, `(r, t)`-pseudoaddressing reduction, conditional `Theorems 4–5`,
unconditional `Corollary 7`, and `[SV21-E1..E6]` manuscript-errata repairs and refutations. -/
structure SV21ProbabilisticDegreePackage : Prop where
  -- Module 1 (`SV21ProbDegreeAndSensitivityORCore`):
  one_le_maxSens_of_trulyNVariate :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.one_le_maxSens_of_trulyNVariate
  degLe_to_bbcmw :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.MLPoly.degLe_to_bbcmw
  eval_interp :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.MLPoly.eval_interp
  degLe_interp :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.MLPoly.degLe_interp
  evalR_eq_const_of_subcube :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.MLPoly.evalR_eq_const_of_subcube
  fact9_1_hasProbDeg_zero :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_fact9_1_hasProbDeg_zero
  fact9_1_pdegEps_le_n :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_fact9_1_pdegEps_le_n
  fact9_2_neg :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_fact9_2_neg
  fact9_2_shift :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_fact9_2_shift
  fact9_2_restrict :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_fact9_2_restrict
  fact9_2_project :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_fact9_2_project
  fact9_3_majority_markov :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_fact9_3_majority_markov
  eight_ninths_pow_twenty_lt_one_tenth :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.eight_ninths_pow_twenty_lt_one_tenth
  fact9_3_one_third_to_eight_ninths :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_fact9_3_one_third_to_eight_ninths
  fact9_3_one_tenth_le_41_pdeg :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_fact9_3_one_tenth_le_41_pdeg
  fact9_3_inv_nat :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_fact9_3_inv_nat
  fact9_4_comp :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_fact9_4_comp
  thm10_tarui93_or :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_thm10_tarui93_or
  thm10_tarui93_or_one_third :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_thm10_tarui93_or_one_third
  thm10_tarui93_or_one_tenth :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_thm10_tarui93_or_one_tenth
  pdegEps_andFn_eq_orFn :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.pdegEps_andFn_eq_orFn
  one_sub_inv_pow_ge_one_third :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.one_sub_inv_pow_ge_one_third
  five_sixths_pow_thirteen_lt_one_tenth :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.five_sixths_pow_thirteen_lt_one_tenth
  e1_lem15_misses_t1_and_nonpow2 :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_e1_lem15_misses_t1_and_nonpow2
  lem15_or_from_zero_restrictions :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_lem15_or_from_zero_restrictions
  lem14_or_pdeg_le_sens :
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_lem14_or_pdeg_le_sens
  -- Module 2 (`SV21CramerCountingAndPseudoAddrCore`):
  factorial_le_two_pow_sq :
    type_of% @PNP.SV21CramerCountingAndPseudoAddrCore.factorial_le_two_pow_sq
  abs_det_int01_le_factorial :
    type_of% @PNP.SV21CramerCountingAndPseudoAddrCore.abs_det_int01_le_factorial
  exists_submatrix_mulVec_inj :
    type_of% @PNP.SV21CramerCountingAndPseudoAddrCore.exists_submatrix_mulVec_inj
  lem21_cramer_01 :
    type_of% @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_lem21_cramer_01
  encodeCramerBox_injective :
    type_of% @PNP.SV21CramerCountingAndPseudoAddrCore.encodeCramerBox_injective
  card_lowDegMonomials_le :
    type_of% @PNP.SV21CramerCountingAndPseudoAddrCore.card_lowDegMonomials_le
  eleven_pow_ten_lt_32_mul_ten_pow_nine :
    type_of% @PNP.SV21CramerCountingAndPseudoAddrCore.eleven_pow_ten_lt_32_mul_ten_pow_nine
  e4_appA_refutations :
    type_of% @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_e4_appA_refutations
  binom_tail_one_tenth_pow10_lt :
    type_of% @PNP.SV21CramerCountingAndPseudoAddrCore.binom_tail_one_tenth_pow10_lt
  lem17_random_fn_count :
    type_of% @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_lem17_random_fn_count
  thm13_hasDTDepth_maxSens_pow6 :
    type_of% @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_thm13_hasDTDepth_maxSens_pow6
  caro_wei_indep_set :
    type_of% @PNP.SV21CramerCountingAndPseudoAddrCore.caro_wei_indep_set.{0}
  indep_set_of_sum_deg_le :
    type_of% @PNP.SV21CramerCountingAndPseudoAddrCore.indep_set_of_sum_deg_le
  e2_claim19_avg_deg_refutation :
    type_of% @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_e2_claim19_avg_deg_refutation
  claim19_pseudoAddressing_of_dtDepth :
    type_of% @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_claim19_pseudoAddressing_of_dtDepth
  claim20_pseudoAddressing_pdeg_lower :
    type_of% @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_claim20_pseudoAddressing_pdeg_lower
  -- Module 3 (`SV21TrulyNVariateProbDegreeTheorem`):
  lem16_small_sens_pdeg_lower :
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_lem16_small_sens_pdeg_lower
  one_le_pdeg_of_trulyNVariate :
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.one_le_pdeg_of_trulyNVariate
  two_le_maxSens_of_trulyNVariate :
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.two_le_maxSens_of_trulyNVariate
  lem16_exp_upper_n :
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_lem16_exp_upper_n
  real_sens_tradeoff :
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_real_sens_tradeoff
  remark8_loglog_lower :
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_remark8_loglog_lower
  thm4_conditional_pdeg_lower :
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_thm4_conditional_pdeg_lower
  cor6_conditional_one_third_lower :
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_cor6_conditional_one_third_lower
  hadamardWord_isLinear_and_decode :
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.hadamardWord_isLinear_and_decode
  isLinearGF2_iff_eq_hadamardWord :
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.isLinearGF2_iff_eq_hadamardWord
  sum_hadamardWord_orthog :
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.sum_hadamardWord_orthog
  hadamardWord_dist_and_single_flip_nonLinear :
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.hadamardWord_dist_and_single_flip_nonLinear
  e5_hadamard_t1_refutation :
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_e5_hadamard_t1_refutation
  hadFn_trulyNVariate :
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21HadFn_trulyNVariate
  sec4_hadamard_prob_poly :
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_sec4_hadamard_prob_poly
  cor7_unconditional_sqrt_log_upper :
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_cor7_unconditional_sqrt_log_upper
  cor7_unconditional_asymptotic_upper :
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_cor7_unconditional_asymptotic_upper
  thm5_conditional_pdeg_upper :
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_thm5_conditional_pdeg_upper

/-- Master witness of `SV21ProbabilisticDegreePackage`: complete zero-placeholder, zero-black-box
formalization of Srinivasan–Venkitesh (2021) using standard Lean axioms only. -/
theorem sv21_probabilistic_degree_atlas : SV21ProbabilisticDegreePackage where
  one_le_maxSens_of_trulyNVariate :=
    @PNP.SV21ProbDegreeAndSensitivityORCore.one_le_maxSens_of_trulyNVariate
  degLe_to_bbcmw := @PNP.SV21ProbDegreeAndSensitivityORCore.MLPoly.degLe_to_bbcmw
  eval_interp := @PNP.SV21ProbDegreeAndSensitivityORCore.MLPoly.eval_interp
  degLe_interp := @PNP.SV21ProbDegreeAndSensitivityORCore.MLPoly.degLe_interp
  evalR_eq_const_of_subcube :=
    @PNP.SV21ProbDegreeAndSensitivityORCore.MLPoly.evalR_eq_const_of_subcube
  fact9_1_hasProbDeg_zero := @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_fact9_1_hasProbDeg_zero
  fact9_1_pdegEps_le_n := @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_fact9_1_pdegEps_le_n
  fact9_2_neg := @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_fact9_2_neg
  fact9_2_shift := @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_fact9_2_shift
  fact9_2_restrict := @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_fact9_2_restrict
  fact9_2_project := @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_fact9_2_project
  fact9_3_majority_markov := @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_fact9_3_majority_markov
  eight_ninths_pow_twenty_lt_one_tenth :=
    @PNP.SV21ProbDegreeAndSensitivityORCore.eight_ninths_pow_twenty_lt_one_tenth
  fact9_3_one_third_to_eight_ninths :=
    @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_fact9_3_one_third_to_eight_ninths
  fact9_3_one_tenth_le_41_pdeg :=
    @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_fact9_3_one_tenth_le_41_pdeg
  fact9_3_inv_nat := @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_fact9_3_inv_nat
  fact9_4_comp := @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_fact9_4_comp
  thm10_tarui93_or := @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_thm10_tarui93_or
  thm10_tarui93_or_one_third :=
    @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_thm10_tarui93_or_one_third
  thm10_tarui93_or_one_tenth :=
    @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_thm10_tarui93_or_one_tenth
  pdegEps_andFn_eq_orFn := @PNP.SV21ProbDegreeAndSensitivityORCore.pdegEps_andFn_eq_orFn
  one_sub_inv_pow_ge_one_third :=
    @PNP.SV21ProbDegreeAndSensitivityORCore.one_sub_inv_pow_ge_one_third
  five_sixths_pow_thirteen_lt_one_tenth :=
    @PNP.SV21ProbDegreeAndSensitivityORCore.five_sixths_pow_thirteen_lt_one_tenth
  e1_lem15_misses_t1_and_nonpow2 :=
    @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_e1_lem15_misses_t1_and_nonpow2
  lem15_or_from_zero_restrictions :=
    @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_lem15_or_from_zero_restrictions
  lem14_or_pdeg_le_sens := @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_lem14_or_pdeg_le_sens
  factorial_le_two_pow_sq :=
    @PNP.SV21CramerCountingAndPseudoAddrCore.factorial_le_two_pow_sq
  abs_det_int01_le_factorial :=
    @PNP.SV21CramerCountingAndPseudoAddrCore.abs_det_int01_le_factorial
  exists_submatrix_mulVec_inj :=
    @PNP.SV21CramerCountingAndPseudoAddrCore.exists_submatrix_mulVec_inj
  lem21_cramer_01 := @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_lem21_cramer_01
  encodeCramerBox_injective :=
    @PNP.SV21CramerCountingAndPseudoAddrCore.encodeCramerBox_injective
  card_lowDegMonomials_le :=
    @PNP.SV21CramerCountingAndPseudoAddrCore.card_lowDegMonomials_le
  eleven_pow_ten_lt_32_mul_ten_pow_nine :=
    @PNP.SV21CramerCountingAndPseudoAddrCore.eleven_pow_ten_lt_32_mul_ten_pow_nine
  e4_appA_refutations := @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_e4_appA_refutations
  binom_tail_one_tenth_pow10_lt :=
    @PNP.SV21CramerCountingAndPseudoAddrCore.binom_tail_one_tenth_pow10_lt
  lem17_random_fn_count := @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_lem17_random_fn_count
  thm13_hasDTDepth_maxSens_pow6 :=
    @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_thm13_hasDTDepth_maxSens_pow6
  caro_wei_indep_set := @PNP.SV21CramerCountingAndPseudoAddrCore.caro_wei_indep_set.{0}
  indep_set_of_sum_deg_le := @PNP.SV21CramerCountingAndPseudoAddrCore.indep_set_of_sum_deg_le
  e2_claim19_avg_deg_refutation :=
    @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_e2_claim19_avg_deg_refutation
  claim19_pseudoAddressing_of_dtDepth :=
    @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_claim19_pseudoAddressing_of_dtDepth
  claim20_pseudoAddressing_pdeg_lower :=
    @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_claim20_pseudoAddressing_pdeg_lower
  lem16_small_sens_pdeg_lower :=
    @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_lem16_small_sens_pdeg_lower
  one_le_pdeg_of_trulyNVariate :=
    @PNP.SV21TrulyNVariateProbDegreeTheorem.one_le_pdeg_of_trulyNVariate
  two_le_maxSens_of_trulyNVariate :=
    @PNP.SV21TrulyNVariateProbDegreeTheorem.two_le_maxSens_of_trulyNVariate
  lem16_exp_upper_n := @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_lem16_exp_upper_n
  real_sens_tradeoff := @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_real_sens_tradeoff
  remark8_loglog_lower := @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_remark8_loglog_lower
  thm4_conditional_pdeg_lower :=
    @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_thm4_conditional_pdeg_lower
  cor6_conditional_one_third_lower :=
    @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_cor6_conditional_one_third_lower
  hadamardWord_isLinear_and_decode :=
    @PNP.SV21TrulyNVariateProbDegreeTheorem.hadamardWord_isLinear_and_decode
  isLinearGF2_iff_eq_hadamardWord :=
    @PNP.SV21TrulyNVariateProbDegreeTheorem.isLinearGF2_iff_eq_hadamardWord
  sum_hadamardWord_orthog := @PNP.SV21TrulyNVariateProbDegreeTheorem.sum_hadamardWord_orthog
  hadamardWord_dist_and_single_flip_nonLinear :=
    @PNP.SV21TrulyNVariateProbDegreeTheorem.hadamardWord_dist_and_single_flip_nonLinear
  e5_hadamard_t1_refutation :=
    @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_e5_hadamard_t1_refutation
  hadFn_trulyNVariate := @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21HadFn_trulyNVariate
  sec4_hadamard_prob_poly := @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_sec4_hadamard_prob_poly
  cor7_unconditional_sqrt_log_upper :=
    @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_cor7_unconditional_sqrt_log_upper
  cor7_unconditional_asymptotic_upper :=
    @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_cor7_unconditional_asymptotic_upper
  thm5_conditional_pdeg_upper :=
    @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_thm5_conditional_pdeg_upper

/-! ## Section 2: Literature Bridges (`Tarui93`, `ABKRT21`, `BBCMW`, `Boppana97`) -/

section LiteratureBridges

/-- **`Tarui93` & `ABKRT21` Sensitivity / Probabilistic Degree Bridge:**
Connects `Tarui93ProbIntPolyCore` (`tarui93_or_poly`, `tarui93_and_poly`) and
`ABKRT21ApproxDegQuarticAndReadOnceCore` (Huang's Sensitivity Theorem
`huang_exactDeg_le_spectralSens_sq`, Midrijānis's `D(f) ≤ bs(f) · deg(f)`
`midrijanis_hasDTDepth_bs_mul_exactDeg`, `abkrt21_deg_le_s0_s1`, `exactDeg_andOrFn`) directly to
SV21's `Theorem 10` (`sv21_thm10_tarui93_or`), `Theorem 13` (`D(f) ≤ s(f)^6`,
`sv21_thm13_hasDTDepth_maxSens_pow6`), `Lemma 14` (`sv21_lem14_or_pdeg_le_sens`), `Lemma 16`
(`sv21_lem16_exp_upper_n`), conditional `Theorem 4` (`sv21_thm4_conditional_pdeg_lower`),
unconditional `Corollary 7` (`sv21_cor7_unconditional_sqrt_log_upper`), and conditional `Theorem 5`
(`sv21_thm5_conditional_pdeg_upper`). -/
theorem sv21_tarui93_abkrt21_sensitivity_degree_bridge :
    type_of% @PNP.Tarui93ProbIntPolyCore.tarui93_or_poly ∧
    type_of% @PNP.Tarui93ProbIntPolyCore.tarui93_and_poly ∧
    type_of% @PNP.ABKRT21ApproxDegQuarticAndReadOnceCore.huang_exactDeg_le_spectralSens_sq ∧
    type_of% @PNP.ABKRT21ApproxDegQuarticAndReadOnceCore.midrijanis_hasDTDepth_bs_mul_exactDeg ∧
    type_of% @PNP.ABKRT21ApproxDegQuarticAndReadOnceCore.abkrt21_deg_le_s0_s1 ∧
    type_of% @PNP.ABKRT21ApproxDegQuarticAndReadOnceCore.exactDeg_andOrFn ∧
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_thm10_tarui93_or ∧
    type_of% @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_thm13_hasDTDepth_maxSens_pow6 ∧
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_lem14_or_pdeg_le_sens ∧
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_lem16_exp_upper_n ∧
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_thm4_conditional_pdeg_lower ∧
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_cor7_unconditional_sqrt_log_upper ∧
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_thm5_conditional_pdeg_upper :=
  ⟨@PNP.Tarui93ProbIntPolyCore.tarui93_or_poly,
   @PNP.Tarui93ProbIntPolyCore.tarui93_and_poly,
   @PNP.ABKRT21ApproxDegQuarticAndReadOnceCore.huang_exactDeg_le_spectralSens_sq,
   @PNP.ABKRT21ApproxDegQuarticAndReadOnceCore.midrijanis_hasDTDepth_bs_mul_exactDeg,
   @PNP.ABKRT21ApproxDegQuarticAndReadOnceCore.abkrt21_deg_le_s0_s1,
   @PNP.ABKRT21ApproxDegQuarticAndReadOnceCore.exactDeg_andOrFn,
   @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_thm10_tarui93_or,
   @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_thm13_hasDTDepth_maxSens_pow6,
   @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_lem14_or_pdeg_le_sens,
   @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_lem16_exp_upper_n,
   @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_thm4_conditional_pdeg_lower,
   @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_cor7_unconditional_sqrt_log_upper,
   @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_thm5_conditional_pdeg_upper⟩

/-- **`BBCMW` Polynomial Method & `Boppana97` Decision-Tree Depth Bridge:**
Connects `BBCMWBlockSensitivityDegreeCore` (`bs_le_exactDeg_sq`, `majority_lower_bound`,
`andOr_lower_bound`), SV21's multilinear-degree embedding (`MLPoly.degLe_to_bbcmw`), and
`Boppana97AverageSensitivityCore` (`avgSens_le_avgDepth`, `avgSens_le_depth`) directly to SV21's
`(r, t)`-pseudoaddressing extraction (`sv21_claim19_pseudoAddressing_of_dtDepth`), random-function
projection lower bound (`sv21_claim20_pseudoAddressing_pdeg_lower`), conditional `(log n)^{1/3-o(1)}`
lower bound (`sv21_cor6_conditional_one_third_lower`), and Hadamard-addressed probabilistic
polynomial (`sv21_sec4_hadamard_prob_poly`). -/
theorem sv21_bbcmw_boppana97_polynomial_method_bridge :
    type_of% @PNP.BBCMWBlockSensitivityDegreeCore.bs_le_exactDeg_sq ∧
    type_of% @PNP.BBCMWBlockSensitivityDegreeCore.majority_lower_bound ∧
    type_of% @PNP.BBCMWBlockSensitivityDegreeCore.andOr_lower_bound ∧
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.MLPoly.degLe_to_bbcmw ∧
    type_of% @PNP.Boppana97AverageSensitivityCore.avgSens_le_avgDepth ∧
    type_of% @PNP.Boppana97AverageSensitivityCore.avgSens_le_depth ∧
    type_of% @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_claim19_pseudoAddressing_of_dtDepth ∧
    type_of% @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_claim20_pseudoAddressing_pdeg_lower ∧
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_cor6_conditional_one_third_lower ∧
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_sec4_hadamard_prob_poly :=
  ⟨@PNP.BBCMWBlockSensitivityDegreeCore.bs_le_exactDeg_sq,
   @PNP.BBCMWBlockSensitivityDegreeCore.majority_lower_bound,
   @PNP.BBCMWBlockSensitivityDegreeCore.andOr_lower_bound,
   @PNP.SV21ProbDegreeAndSensitivityORCore.MLPoly.degLe_to_bbcmw,
   @PNP.Boppana97AverageSensitivityCore.avgSens_le_avgDepth,
   @PNP.Boppana97AverageSensitivityCore.avgSens_le_depth,
   @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_claim19_pseudoAddressing_of_dtDepth,
   @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_claim20_pseudoAddressing_pdeg_lower,
   @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_cor6_conditional_one_third_lower,
   @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_sec4_hadamard_prob_poly⟩

end LiteratureBridges

/-! ## Section 3: `Type 0` Clocked `BinaryMachine` & `decide` Witnesses + Peano-Free Barriers -/

section Type0AndBarriers

-- Extract the `k`-th bit window (`[]`, `[false]`, or `[true]`) using core combinators.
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
          dsimp only [bitTreeEval]
          cases wordBitBool idx w <;> rfl

-- `4`-bit `t = 2` Hadamard codeword membership `[g00, g01, g10, g11] ∈ H_2` iff `g00 = false ∧ g11 = g01 ⊕ g10`.
private def had2LinearLeaf (acc : Nat) : Bool :=
  let g00 : Bool := decide ((acc / 8) % 2 = 1)
  let g01 : Bool := decide ((acc / 4) % 2 = 1)
  let g10 : Bool := decide ((acc / 2) % 2 = 1)
  let g11 : Bool := decide (acc % 2 = 1)
  (!g00) && (g11 == xor g01 g10)

-- `7`-bit `[SV21-E5]` miniature Hadamard-addressed function (`t = 2, r = 1, S_T = {(0, 0), (0, 1)}`):
-- `[g00, g01, g10, g11, t0, t1, b]` returns `t0` at `(0, 0)`, `t1` at `(0, 1)`, `false` off `S_T`, and `b` off `H_2`.
private def miniHadAddrLeaf (acc : Nat) : Bool :=
  let g00 : Bool := decide ((acc / 64) % 2 = 1)
  let g01 : Bool := decide ((acc / 32) % 2 = 1)
  let g10 : Bool := decide ((acc / 16) % 2 = 1)
  let g11 : Bool := decide ((acc / 8) % 2 = 1)
  let t0 : Bool := decide ((acc / 4) % 2 = 1)
  let t1 : Bool := decide ((acc / 2) % 2 = 1)
  let b : Bool := decide (acc % 2 = 1)
  if (!g00) && (g11 == xor g01 g10) then
    if !g10 then (if !g01 then t0 else t1) else false
  else b

/-- Constructive `Type 0` Boolean decider on `Word` deciding `t = 2` Hadamard codeword membership
`g ∈ H_2` (`g(0, 0) = 0` and `g(1, 1) = g(0, 1) ⊕ g(1, 0)`). -/
def sv21Had2LinearWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval had2LinearLeaf 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` evaluating the `7`-variable `[SV21-E5]`
Hadamard-addressed function at `t = 2, r = 1, |S_T| = 2` (returning `false` when `g ∈ H_2` decodes
outside `S_T`, and fallback `b` when `g ∉ H_2`). -/
def sv21MiniHadAddrWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval miniHadAddrLeaf 0 7 0 w

/-- Construct a `2`-variable Boolean assignment `Assignment 2` from two bits `(b0, b1)`. -/
def mkAssign2 (b0 b1 : Bool) (i : Fin 2) : Bool :=
  if i.1 = 0 then b0 else b1

/-- Decode `4` bits `(g00, g01, g10, g11)` as a truth table `Assignment 2 → Bool`. -/
def word4Table (g00 g01 g10 g11 : Bool) (α : PNP.FiniteSearch.Assignment 2) : Bool :=
  match α 0, α 1 with
  | false, false => g00
  | false, true => g01
  | true, false => g10
  | true, true => g11

/-- Kernel-checked `decide` witnesses for Srinivasan–Venkitesh (2021):
1. Exact agreement of `sv21Had2LinearWord [g00, g01, g10, g11]` with `t = 2` Hadamard codeword
   membership (`hadamardWord`) across all `16` truth tables;
2. Single-bit flip departure from `H_2` (`d_min = 2` at `t = 2`, contrasting `[SV21-E5]` `t = 1`);
3. Full `7`-coordinate sensitivity and off-`S_T` zero-padding of `sv21MiniHadAddrWord`;
4. Exact integer bounds `10 · 5^{13} < 6^{13}` (`Lemma 15`), `10 · 8^{20} < 9^{20}` (`Fact 9(3)`),
   and `11^{10} < 32 · 10^9` (`Lemma 17`), plus `[SV21-E1, E2, E4, E5]` refutations. -/
theorem sv21_type0_and_decide_witnesses_exact :
    (∀ g00 g01 g10 g11 : Bool,
      sv21Had2LinearWord [g00, g01, g10, g11] =
        decide (∃ u0 u1 : Bool, ∀ a0 a1 : Bool,
          word4Table g00 g01 g10 g11 (mkAssign2 a0 a1) =
            PNP.SV21TrulyNVariateProbDegreeTheorem.hadamardWord
              (mkAssign2 u0 u1) (mkAssign2 a0 a1))) ∧
    (∀ u0 u1 : Bool,
      sv21Had2LinearWord [true, u1, u0, xor u0 u1] = false ∧
      sv21Had2LinearWord [false, !u1, u0, xor u0 u1] = false ∧
      sv21Had2LinearWord [false, u1, !u0, xor u0 u1] = false ∧
      sv21Had2LinearWord [false, u1, u0, !(xor u0 u1)] = false) ∧
    (sv21MiniHadAddrWord [false, false, false, false, false, false, true] !=
        sv21MiniHadAddrWord [true, false, false, false, false, false, true] ∧
      sv21MiniHadAddrWord [false, false, false, false, false, false, true] !=
        sv21MiniHadAddrWord [false, true, false, false, false, false, true] ∧
      sv21MiniHadAddrWord [false, false, false, false, false, false, true] !=
        sv21MiniHadAddrWord [false, false, true, false, false, false, true] ∧
      sv21MiniHadAddrWord [false, false, false, false, false, false, true] !=
        sv21MiniHadAddrWord [false, false, false, true, false, false, true] ∧
      sv21MiniHadAddrWord [false, false, false, false, false, false, false] !=
        sv21MiniHadAddrWord [false, false, false, false, true, false, false] ∧
      sv21MiniHadAddrWord [false, true, false, true, false, false, false] !=
        sv21MiniHadAddrWord [false, true, false, true, false, true, false] ∧
      sv21MiniHadAddrWord [true, false, false, false, false, false, false] !=
        sv21MiniHadAddrWord [true, false, false, false, false, false, true] ∧
      sv21MiniHadAddrWord [false, false, true, true, true, true, true] = false) ∧
    (10 * 5 ^ 13 < 6 ^ 13 ∧ 10 * 8 ^ 20 < 9 ^ 20 ∧ 11 ^ 10 < 32 * 10 ^ 9) ∧
    type_of% @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_e1_lem15_misses_t1_and_nonpow2 ∧
    type_of% @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_e2_claim19_avg_deg_refutation ∧
    type_of% @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_e4_appA_refutations ∧
    type_of% @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_e5_hadamard_t1_refutation := by
  refine ⟨fun g00 g01 g10 g11 => ?_, fun u0 u1 => ?_, by decide, by decide,
    @PNP.SV21ProbDegreeAndSensitivityORCore.sv21_e1_lem15_misses_t1_and_nonpow2,
    @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_e2_claim19_avg_deg_refutation,
    @PNP.SV21CramerCountingAndPseudoAddrCore.sv21_e4_appA_refutations,
    @PNP.SV21TrulyNVariateProbDegreeTheorem.sv21_e5_hadamard_t1_refutation⟩
  · cases g00 <;> cases g01 <;> cases g10 <;> cases g11 <;> decide
  · cases u0 <;> cases u1 <;> decide

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` membership for
`sv21Had2LinearWord` and `sv21MiniHadAddrWord` via
`HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn` (pure `BinaryMachine` combinators). -/
theorem sv21_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [sv21Had2LinearWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [sv21Had2LinearWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [sv21Had2LinearWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [sv21MiniHadAddrWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [sv21MiniHadAddrWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [sv21MiniHadAddrWord w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [sv21Had2LinearWord w]) :=
    core_bitTreeEval had2LinearLeaf 0 4 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [sv21MiniHadAddrWord w]) :=
    core_bitTreeEval miniHadAddrLeaf 0 7 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

/-- **Unconditional SV21 + Literature Bridges + `Type 0` + Peano-Free Barriers:**
Combines `SV21ProbabilisticDegreePackage`, both sensitivity/polynomial-method literature bridges,
constructive `Type 0` clocked deciders and `decide` witnesses,
`HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`, algebrization
(`AlgebrizationBarrier`), Razborov–Rudich natural proofs (`NaturalProofsBarrier`), Pich's
`VTC⁰`/`VNC¹` unprovability (`PichVTC0AndVNC1Unprovability`), `HL25`'s consistency-free barrier
package (`HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers`), and choice-free
constructive separations (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`)
without assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem sv21_type0_and_peano_free_barriers_bridge :
    SV21ProbabilisticDegreePackage ∧
    type_of% @sv21_tarui93_abkrt21_sensitivity_degree_bridge ∧
    type_of% @sv21_bbcmw_boppana97_polynomial_method_bridge ∧
    type_of% @sv21_type0_and_decide_witnesses_exact ∧
    type_of% @sv21_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨sv21_probabilistic_degree_atlas,
   sv21_tarui93_abkrt21_sensitivity_degree_bridge,
   sv21_bbcmw_boppana97_polynomial_method_bridge,
   sv21_type0_and_decide_witnesses_exact,
   sv21_type0_words_clocked_polytime,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

end Type0AndBarriers

/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`sv21_grand_barrier_and_escape_capstone`):**
The **sole** theorem in the Srinivasan–Venkitesh (2021) formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the unconditional
`SV21ProbabilisticDegreePackage`, sensitivity/polynomial-method literature bridges, `Type 0`
clocked deciders, `decide` concrete witnesses, and Peano-free barriers with
`HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis` and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem sv21_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    SV21ProbabilisticDegreePackage ∧
    type_of% @sv21_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨sv21_probabilistic_degree_atlas,
   sv21_type0_and_peano_free_barriers_bridge,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.SV21ProbabilisticDegreeAtlas
