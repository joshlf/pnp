/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BB14ChebyshevAdmissibleCore
import PNP.BB14SingleOverlapConvolutionCore
import PNP.BB14L1InfluenceAndCutDeviationTheorem
import PNP.DFKO07BoundedFourierTailCore
import PNP.Boppana97AverageSensitivityCore
import PNP.RazTalAC0FourierTailCore
import PNP.ForrelationQuantumQueryCore
import PNP.HeytingFPBinaryBridge
import PNP.HL25DecisionTreeAndSmallBiasBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Sum of `L₁` Influences and Graph Cut-Deviation (BB14)

This unified zero-Mathlib (`PNP.*` only) atlas packages the complete zero-black-box formalization
of Artūrs Bačkurs and Mohammad Bavarian, *"On the Sum of `L₁` Influences"*, *29th IEEE Conference
on Computational Complexity (CCC 2014)*, pp. 132–143 (`https://doi.org/10.1109/CCC.2014.21`;
`arXiv:1302.4625v4`, `https://arxiv.org/abs/1302.4625`,
`https://doi.org/10.48550/arXiv.1302.4625`; *ECCC TR13-039*,
`https://eccc.weizmann.ac.il/report/2013/039/`).

It connects BB14 directly to `DFKO07BoundedFourierTailCore` (`fourier_inversion`, `parseval`,
`totalInf_eq_sum_wt`, `totalInf_le_deg_mul_variance`), `Boppana97AverageSensitivityCore`
(`avgSens_eq_sum_inf`, `avgSens_eq_fourier_weight`), `RazTalAC0FourierTailCore`
(`fourierL1Level_le_sqrt_pow`, `ac0_fourier_l1_level2_bound`, `raztal_ac0_fooling_forrelation`),
and `ForrelationQuantumQueryCore` (`quantum_forrelation_amplitude_eq`,
`forrelation1QueryAcceptProb_eq`, `quantum_forrelation_separation`), provides constructive `Type 0`
clocked `BinaryMachine` deciders via `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn` with
kernel-checked `decide` witnesses and exact manuscript-errata refutations, preserves Peano-free
barriers, and isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
the single final capstone theorem.

## Four-Section Architecture

1. **Section 1 — Unified `BB14` Package & Atlas Capstone (`BB14TotalL1InfluencePackage`):**
   - **Module 1 (`BB14ChebyshevAdmissibleCore`):** odd-`d` Theorem A.1 (`bb14_thm_A1_odd`),
     even-`d` refutations (`bb14_thm_A1_even_two_refutation`, `bb14_thm_A1_all_even_refutation`),
     purely real discrete Chebyshev orthogonality and `Q_d(x) = T_d(x) / x` Parseval
     (`trap_cheb_orthog`, `X_mul_chebQuotPoly`, `chebSymMeasure_isAdmissible_odd`,
     `chebSymMeasure_isAdmissible_succ_even`, `chebSymMeasure_l1Norm`), all-`d ≥ 1` Lemma 5.3
     (`bb14_lem5_3_exists_admissible`), exact Eq. (14) `m = 0` refutation
     (`bb14_eq14_moment_zero_eq_neg_one`), IVT Rivlin bound (`bb14_rivlin_poly_bound_ivt`),
     Lemma 6.2 (`bb14_lem6_2_poly_extrapolation`), and `p = 1 / (2 d²)` extrapolation
     (`bb14_eval_T_inv_one_sub_half_deg_sq`).
   - **Module 2 (`BB14SingleOverlapConvolutionCore`):** `B_i f` Fourier expansion
     (`discreteDeriv_eq_fourier_sum`), `DFKO07` & `Boppana97` influence bridges
     (`coordL1Inf_sq_le_dfko07_coordInf`, `totalL1Inf_pm1_eq_boppana97_avgSens`), convolution and
     Young's inequality (`fourierHat_conv`, `linfNorm_conv_le`), kernel `P_S`
     (`fourierHat_kernelOfMeasure`, `bb14_lem5_4_kernel_from_measure`,
     `bb14_prop4_4_kernel_exists`, `conv_kernelOfMeasure_eq_singleOverlap`), Proposition 4.3
     (`bb14_prop4_3_singleOverlap_linf`), and total-sign repaired Proposition 4.7
     (`bb14_prop4_7_sum_deriv_eq_eval`, `bb14_prop4_7_sum_deriv_le`,
     `sum_coordL1Inf_singleOverlap_le_linfNorm`).
   - **Module 3 (`BB14L1InfluenceAndCutDeviationTheorem`):** `p`-random subset weights & `I_p(f)`
     (`sum_subsetWeight`, `sum_powersetWeight_disjoint`, `bb14Ip_le_deg_mul_linfNorm`), Fact 4.9
     (`bb14_fact4_9`), exact homogeneous Lemma 4.8 & Theorem 4.1 (`bb14_lem4_8_homogeneous`,
     `bb14_thm4_1_deg_zero`, `bb14_thm4_1_homogeneous`), noise operator `T_ρ` contraction &
     extrapolation (`linfNorm_noiseOp_le_of_mem_Icc`, `linfNorm_noiseOp_le_of_one_lt`), Lemma 6.1
     (`bb14_lem6_1_noise_lower`), general cubic Theorem 1.2 (`bb14_thm1_2_general`), zero-Hölder
     Khintchine (`rademacherSum_moments_two_four`, `bb14_khintchine_l1_lb`), disjoint-flip bound
     (`unifExpect_abs_linear_disjoint_ge`), Lemma 7.3 & homogeneity (`bb14_lem7_3_cutPoly_eq`,
     `linfNorm_cutPoly_eq_cutDeviation`, `cutPoly_isHomogeneous_two`, `abs_discreteDeriv_cutPoly`),
     Theorem 1.4 / 7.2 (`bb14_thm7_2_cut_deviation`), odd-`n = 3` refutation
     (`bb14_thm7_2_odd3_max_deg_refutation`), and `K_k ⊔ K_k` one-sided sharpness
     (`bb14_disjClique_oneSided_optimality`, `bb14_disjClique_k3_k4_concrete`).
2. **Section 2 — Literature & Fourier/Query Bridges (`DFKO07`, `Boppana97`, `RazTal`, `Forrelation`):**
   - `bb14_dfko07_boppana97_influence_bridge` and `bb14_raztal_forrelation_query_bridge`.
3. **Section 3 — `Type 0` Clocked `BinaryMachine` & `decide` Witnesses + Peano-Free Barriers:**
   - Clocked `CorePolyTimeFn` / `BMPolyTimeFn` / `PolyTimeFn` deciders
     (`bb14DisjK2CutNonnegWord`, `bb14Odd3EdgeCutWord`) via
     `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn` (zero `OracleRAM`), verified via
     kernel-checked `decide`, alongside all Peano-free 4-barriers.
4. **Section 4 — Isolated Peano-Consistent Capstone (`bb14_grand_barrier_and_escape_capstone`):**
   - The **sole** theorem assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.BB14TotalL1InfluenceAtlas

/-! ## Section 1: Unified `BB14` Package & Atlas Capstone -/

/-- Complete formalized package of Bačkurs–Bavarian (*CCC 2014*,
`https://doi.org/10.1109/CCC.2014.21`; `arXiv:1302.4625v4`,
`https://doi.org/10.48550/arXiv.1302.4625`; *ECCC TR13-039*), uniting all zero-black-box Chebyshev
admissibility, single-overlap convolution, homogeneous and general total `L₁` influence,
zero-Hölder Khintchine, graph cut-deviation, and manuscript-errata refutation theorems from
Modules 1–3. -/
structure BB14TotalL1InfluencePackage : Prop where
  -- Module 1 (`BB14ChebyshevAdmissibleCore`):
  thm_A1_odd :
    type_of% @PNP.BB14ChebyshevAdmissibleCore.bb14_thm_A1_odd
  thm_A1_even_two_refutation :
    type_of% @PNP.BB14ChebyshevAdmissibleCore.bb14_thm_A1_even_two_refutation
  thm_A1_all_even_refutation :
    type_of% @PNP.BB14ChebyshevAdmissibleCore.bb14_thm_A1_all_even_refutation
  trap_cheb_orthog :
    type_of% @PNP.BB14ChebyshevAdmissibleCore.trap_cheb_orthog
  x_mul_chebQuotPoly :
    type_of% @PNP.BB14ChebyshevAdmissibleCore.X_mul_chebQuotPoly
  chebSymMeasure_isAdmissible_odd :
    type_of% @PNP.BB14ChebyshevAdmissibleCore.chebSymMeasure_isAdmissible_odd
  chebSymMeasure_isAdmissible_succ_even :
    type_of% @PNP.BB14ChebyshevAdmissibleCore.chebSymMeasure_isAdmissible_succ_even
  chebSymMeasure_l1Norm :
    type_of% @PNP.BB14ChebyshevAdmissibleCore.chebSymMeasure_l1Norm
  lem5_3_exists_admissible :
    type_of% @PNP.BB14ChebyshevAdmissibleCore.bb14_lem5_3_exists_admissible
  eq14_moment_zero_eq_neg_one :
    type_of% @PNP.BB14ChebyshevAdmissibleCore.bb14_eq14_moment_zero_eq_neg_one
  rivlin_poly_bound_ivt :
    type_of% @PNP.BB14ChebyshevAdmissibleCore.bb14_rivlin_poly_bound_ivt
  lem6_2_poly_extrapolation :
    type_of% @PNP.BB14ChebyshevAdmissibleCore.bb14_lem6_2_poly_extrapolation
  eval_T_inv_one_sub_half_deg_sq :
    type_of% @PNP.BB14ChebyshevAdmissibleCore.bb14_eval_T_inv_one_sub_half_deg_sq
  -- Module 2 (`BB14SingleOverlapConvolutionCore`):
  discreteDeriv_eq_fourier_sum :
    type_of% @PNP.BB14SingleOverlapConvolutionCore.discreteDeriv_eq_fourier_sum
  coordL1Inf_sq_le_dfko07_coordInf :
    type_of% @PNP.BB14SingleOverlapConvolutionCore.coordL1Inf_sq_le_dfko07_coordInf
  totalL1Inf_pm1_eq_boppana97_avgSens :
    type_of% @PNP.BB14SingleOverlapConvolutionCore.totalL1Inf_pm1_eq_boppana97_avgSens
  fourierHat_conv :
    type_of% @PNP.BB14SingleOverlapConvolutionCore.fourierHat_conv
  linfNorm_conv_le :
    type_of% @PNP.BB14SingleOverlapConvolutionCore.linfNorm_conv_le
  fourierHat_kernelOfMeasure :
    type_of% @PNP.BB14SingleOverlapConvolutionCore.fourierHat_kernelOfMeasure
  lem5_4_kernel_from_measure :
    type_of% @PNP.BB14SingleOverlapConvolutionCore.bb14_lem5_4_kernel_from_measure
  prop4_4_kernel_exists :
    type_of% @PNP.BB14SingleOverlapConvolutionCore.bb14_prop4_4_kernel_exists
  conv_kernelOfMeasure_eq_singleOverlap :
    type_of% @PNP.BB14SingleOverlapConvolutionCore.conv_kernelOfMeasure_eq_singleOverlap
  prop4_3_singleOverlap_linf :
    type_of% @PNP.BB14SingleOverlapConvolutionCore.bb14_prop4_3_singleOverlap_linf
  prop4_7_sum_deriv_eq_eval :
    type_of% @PNP.BB14SingleOverlapConvolutionCore.bb14_prop4_7_sum_deriv_eq_eval
  prop4_7_sum_deriv_le :
    type_of% @PNP.BB14SingleOverlapConvolutionCore.bb14_prop4_7_sum_deriv_le
  sum_coordL1Inf_singleOverlap_le_linfNorm :
    type_of% @PNP.BB14SingleOverlapConvolutionCore.sum_coordL1Inf_singleOverlap_le_linfNorm
  -- Module 3 (`BB14L1InfluenceAndCutDeviationTheorem`):
  sum_subsetWeight :
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.sum_subsetWeight
  sum_powersetWeight_disjoint :
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.sum_powersetWeight_disjoint
  ip_le_deg_mul_linfNorm :
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14Ip_le_deg_mul_linfNorm
  fact4_9 :
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_fact4_9
  lem4_8_homogeneous :
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_lem4_8_homogeneous
  thm4_1_deg_zero :
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_thm4_1_deg_zero
  thm4_1_homogeneous :
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_thm4_1_homogeneous
  linfNorm_noiseOp_le_of_mem_Icc :
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.linfNorm_noiseOp_le_of_mem_Icc
  linfNorm_noiseOp_le_of_one_lt :
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.linfNorm_noiseOp_le_of_one_lt
  lem6_1_noise_lower :
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_lem6_1_noise_lower
  thm1_2_general :
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_thm1_2_general
  rademacherSum_moments_two_four :
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.rademacherSum_moments_two_four
  khintchine_l1_lb :
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_khintchine_l1_lb
  unifExpect_abs_linear_disjoint_ge :
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.unifExpect_abs_linear_disjoint_ge
  lem7_3_cutPoly_eq :
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_lem7_3_cutPoly_eq
  linfNorm_cutPoly_eq_cutDeviation :
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.linfNorm_cutPoly_eq_cutDeviation
  cutPoly_isHomogeneous_two :
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.cutPoly_isHomogeneous_two
  abs_discreteDeriv_cutPoly :
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.abs_discreteDeriv_cutPoly
  thm7_2_cut_deviation :
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_thm7_2_cut_deviation
  thm7_2_odd3_max_deg_refutation :
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_thm7_2_odd3_max_deg_refutation
  disjClique_oneSided_optimality :
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_disjClique_oneSided_optimality
  disjClique_k3_k4_concrete :
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_disjClique_k3_k4_concrete

/-- Master witness of `BB14TotalL1InfluencePackage`: complete zero-placeholder, zero-black-box
formalization of Bačkurs–Bavarian (2014) using standard Lean axioms only. -/
theorem bb14_total_l1_influence_atlas : BB14TotalL1InfluencePackage where
  thm_A1_odd := @PNP.BB14ChebyshevAdmissibleCore.bb14_thm_A1_odd
  thm_A1_even_two_refutation := @PNP.BB14ChebyshevAdmissibleCore.bb14_thm_A1_even_two_refutation
  thm_A1_all_even_refutation := @PNP.BB14ChebyshevAdmissibleCore.bb14_thm_A1_all_even_refutation
  trap_cheb_orthog := @PNP.BB14ChebyshevAdmissibleCore.trap_cheb_orthog
  x_mul_chebQuotPoly := @PNP.BB14ChebyshevAdmissibleCore.X_mul_chebQuotPoly
  chebSymMeasure_isAdmissible_odd :=
    @PNP.BB14ChebyshevAdmissibleCore.chebSymMeasure_isAdmissible_odd
  chebSymMeasure_isAdmissible_succ_even :=
    @PNP.BB14ChebyshevAdmissibleCore.chebSymMeasure_isAdmissible_succ_even
  chebSymMeasure_l1Norm := @PNP.BB14ChebyshevAdmissibleCore.chebSymMeasure_l1Norm
  lem5_3_exists_admissible := @PNP.BB14ChebyshevAdmissibleCore.bb14_lem5_3_exists_admissible
  eq14_moment_zero_eq_neg_one := @PNP.BB14ChebyshevAdmissibleCore.bb14_eq14_moment_zero_eq_neg_one
  rivlin_poly_bound_ivt := @PNP.BB14ChebyshevAdmissibleCore.bb14_rivlin_poly_bound_ivt
  lem6_2_poly_extrapolation := @PNP.BB14ChebyshevAdmissibleCore.bb14_lem6_2_poly_extrapolation
  eval_T_inv_one_sub_half_deg_sq :=
    @PNP.BB14ChebyshevAdmissibleCore.bb14_eval_T_inv_one_sub_half_deg_sq
  discreteDeriv_eq_fourier_sum :=
    @PNP.BB14SingleOverlapConvolutionCore.discreteDeriv_eq_fourier_sum
  coordL1Inf_sq_le_dfko07_coordInf :=
    @PNP.BB14SingleOverlapConvolutionCore.coordL1Inf_sq_le_dfko07_coordInf
  totalL1Inf_pm1_eq_boppana97_avgSens :=
    @PNP.BB14SingleOverlapConvolutionCore.totalL1Inf_pm1_eq_boppana97_avgSens
  fourierHat_conv := @PNP.BB14SingleOverlapConvolutionCore.fourierHat_conv
  linfNorm_conv_le := @PNP.BB14SingleOverlapConvolutionCore.linfNorm_conv_le
  fourierHat_kernelOfMeasure := @PNP.BB14SingleOverlapConvolutionCore.fourierHat_kernelOfMeasure
  lem5_4_kernel_from_measure :=
    @PNP.BB14SingleOverlapConvolutionCore.bb14_lem5_4_kernel_from_measure
  prop4_4_kernel_exists := @PNP.BB14SingleOverlapConvolutionCore.bb14_prop4_4_kernel_exists
  conv_kernelOfMeasure_eq_singleOverlap :=
    @PNP.BB14SingleOverlapConvolutionCore.conv_kernelOfMeasure_eq_singleOverlap
  prop4_3_singleOverlap_linf :=
    @PNP.BB14SingleOverlapConvolutionCore.bb14_prop4_3_singleOverlap_linf
  prop4_7_sum_deriv_eq_eval := @PNP.BB14SingleOverlapConvolutionCore.bb14_prop4_7_sum_deriv_eq_eval
  prop4_7_sum_deriv_le := @PNP.BB14SingleOverlapConvolutionCore.bb14_prop4_7_sum_deriv_le
  sum_coordL1Inf_singleOverlap_le_linfNorm :=
    @PNP.BB14SingleOverlapConvolutionCore.sum_coordL1Inf_singleOverlap_le_linfNorm
  sum_subsetWeight := @PNP.BB14L1InfluenceAndCutDeviationTheorem.sum_subsetWeight
  sum_powersetWeight_disjoint :=
    @PNP.BB14L1InfluenceAndCutDeviationTheorem.sum_powersetWeight_disjoint
  ip_le_deg_mul_linfNorm := @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14Ip_le_deg_mul_linfNorm
  fact4_9 := @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_fact4_9
  lem4_8_homogeneous := @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_lem4_8_homogeneous
  thm4_1_deg_zero := @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_thm4_1_deg_zero
  thm4_1_homogeneous := @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_thm4_1_homogeneous
  linfNorm_noiseOp_le_of_mem_Icc :=
    @PNP.BB14L1InfluenceAndCutDeviationTheorem.linfNorm_noiseOp_le_of_mem_Icc
  linfNorm_noiseOp_le_of_one_lt :=
    @PNP.BB14L1InfluenceAndCutDeviationTheorem.linfNorm_noiseOp_le_of_one_lt
  lem6_1_noise_lower := @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_lem6_1_noise_lower
  thm1_2_general := @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_thm1_2_general
  rademacherSum_moments_two_four :=
    @PNP.BB14L1InfluenceAndCutDeviationTheorem.rademacherSum_moments_two_four
  khintchine_l1_lb := @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_khintchine_l1_lb
  unifExpect_abs_linear_disjoint_ge :=
    @PNP.BB14L1InfluenceAndCutDeviationTheorem.unifExpect_abs_linear_disjoint_ge
  lem7_3_cutPoly_eq := @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_lem7_3_cutPoly_eq
  linfNorm_cutPoly_eq_cutDeviation :=
    @PNP.BB14L1InfluenceAndCutDeviationTheorem.linfNorm_cutPoly_eq_cutDeviation
  cutPoly_isHomogeneous_two := @PNP.BB14L1InfluenceAndCutDeviationTheorem.cutPoly_isHomogeneous_two
  abs_discreteDeriv_cutPoly := @PNP.BB14L1InfluenceAndCutDeviationTheorem.abs_discreteDeriv_cutPoly
  thm7_2_cut_deviation := @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_thm7_2_cut_deviation
  thm7_2_odd3_max_deg_refutation :=
    @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_thm7_2_odd3_max_deg_refutation
  disjClique_oneSided_optimality :=
    @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_disjClique_oneSided_optimality
  disjClique_k3_k4_concrete := @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_disjClique_k3_k4_concrete

/-! ## Section 2: Literature Bridges (`DFKO07`, `Boppana97`, `RazTal`, `Forrelation`) -/

section LiteratureBridges

/-- **`DFKO07` & `Boppana97` Influence Bridge:**
Connects `DFKO07BoundedFourierTailCore` (`L²` Fourier inversion, Parseval, and degree-`k` `L²`
influence budget `totalInf_le_deg_mul_variance`) and `Boppana97AverageSensitivityCore` (Boolean
average sensitivity `avgSens_eq_sum_inf`, `avgSens_eq_fourier_weight`) directly to BB14's `L₁`-to-
`L²` coordinate bridge (`coordL1Inf_sq_le_dfko07_coordInf`), Boolean coincidence
(`totalL1Inf_pm1_eq_boppana97_avgSens`), homogeneous `O(d² ‖f‖_∞)` and general `O(d³ ‖f‖_∞)` `L₁`
influence upper bounds (`bb14_thm4_1_homogeneous`, `bb14_thm1_2_general`), and the graph
cut-deviation separation (`bb14_thm7_2_cut_deviation`) beating the `L²` `Ω(n)` barrier. -/
theorem bb14_dfko07_boppana97_influence_bridge :
    type_of% @PNP.DFKO07BoundedFourierTailCore.fourier_inversion ∧
    type_of% @PNP.DFKO07BoundedFourierTailCore.parseval ∧
    type_of% @PNP.DFKO07BoundedFourierTailCore.totalInf_eq_sum_wt ∧
    type_of% @PNP.DFKO07BoundedFourierTailCore.totalInf_le_deg_mul_variance ∧
    type_of% @PNP.Boppana97AverageSensitivityCore.avgSens_eq_sum_inf ∧
    type_of% @PNP.Boppana97AverageSensitivityCore.avgSens_eq_fourier_weight ∧
    type_of% @PNP.BB14SingleOverlapConvolutionCore.coordL1Inf_sq_le_dfko07_coordInf ∧
    type_of% @PNP.BB14SingleOverlapConvolutionCore.totalL1Inf_pm1_eq_boppana97_avgSens ∧
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_thm4_1_homogeneous ∧
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_thm1_2_general ∧
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_thm7_2_cut_deviation :=
  ⟨@PNP.DFKO07BoundedFourierTailCore.fourier_inversion,
   @PNP.DFKO07BoundedFourierTailCore.parseval,
   @PNP.DFKO07BoundedFourierTailCore.totalInf_eq_sum_wt,
   @PNP.DFKO07BoundedFourierTailCore.totalInf_le_deg_mul_variance,
   @PNP.Boppana97AverageSensitivityCore.avgSens_eq_sum_inf,
   @PNP.Boppana97AverageSensitivityCore.avgSens_eq_fourier_weight,
   @PNP.BB14SingleOverlapConvolutionCore.coordL1Inf_sq_le_dfko07_coordInf,
   @PNP.BB14SingleOverlapConvolutionCore.totalL1Inf_pm1_eq_boppana97_avgSens,
   @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_thm4_1_homogeneous,
   @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_thm1_2_general,
   @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_thm7_2_cut_deviation⟩

/-- **`RazTal` `AC⁰` Fourier `L₁` Tail & `Forrelation` Quantum Query Bridge:**
Connects `RazTalAC0FourierTailCore` (`fourierL1Level_le_sqrt_pow`, `ac0_fourier_l1_level2_bound`,
`raztal_ac0_fooling_forrelation`) and `ForrelationQuantumQueryCore` (partial-function quantum query
polynomials `quantum_forrelation_amplitude_eq`, `forrelation1QueryAcceptProb_eq`,
`quantum_forrelation_separation`, the Aaronson–Ambainis motivating domain of BB14 Section 2)
directly to BB14's extremal Chebyshev admissibility (`bb14_thm_A1_odd`,
`bb14_lem5_3_exists_admissible`), single-overlap norm (`bb14_prop4_3_singleOverlap_linf`), and
general bounded low-degree `L₁` influence theorem (`bb14_thm1_2_general`). -/
theorem bb14_raztal_forrelation_query_bridge :
    type_of% @PNP.RazTalAC0FourierTailCore.fourierL1Level_le_sqrt_pow ∧
    type_of% @PNP.RazTalAC0FourierTailCore.ac0_fourier_l1_level2_bound ∧
    type_of% @PNP.RazTalAC0FourierTailCore.raztal_ac0_fooling_forrelation ∧
    type_of% @PNP.ForrelationQuantumQueryCore.quantum_forrelation_amplitude_eq ∧
    type_of% @PNP.ForrelationQuantumQueryCore.forrelation1QueryAcceptProb_eq ∧
    type_of% @PNP.ForrelationQuantumQueryCore.quantum_forrelation_separation ∧
    type_of% @PNP.BB14ChebyshevAdmissibleCore.bb14_thm_A1_odd ∧
    type_of% @PNP.BB14ChebyshevAdmissibleCore.bb14_lem5_3_exists_admissible ∧
    type_of% @PNP.BB14SingleOverlapConvolutionCore.bb14_prop4_3_singleOverlap_linf ∧
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_thm1_2_general :=
  ⟨@PNP.RazTalAC0FourierTailCore.fourierL1Level_le_sqrt_pow,
   @PNP.RazTalAC0FourierTailCore.ac0_fourier_l1_level2_bound,
   @PNP.RazTalAC0FourierTailCore.raztal_ac0_fooling_forrelation,
   @PNP.ForrelationQuantumQueryCore.quantum_forrelation_amplitude_eq,
   @PNP.ForrelationQuantumQueryCore.forrelation1QueryAcceptProb_eq,
   @PNP.ForrelationQuantumQueryCore.quantum_forrelation_separation,
   @PNP.BB14ChebyshevAdmissibleCore.bb14_thm_A1_odd,
   @PNP.BB14ChebyshevAdmissibleCore.bb14_lem5_3_exists_admissible,
   @PNP.BB14SingleOverlapConvolutionCore.bb14_prop4_3_singleOverlap_linf,
   @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_thm1_2_general⟩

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
  | succ j ih =>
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

-- For `K_2 ⊔ K_2` (`disjCliqueGraph 2`, `ρ = 1/3`), a cut `S` has `3 · |E(S, S^c)| ≥ |S| · (4 - |S|)`
-- iff `3 · (b0 ≠ b1 + b2 ≠ b3) ≥ s · (4 - s)` where `b_j` encodes `j ∈ S`.
private def disjK2CutNonnegLeaf (acc : Nat) : Bool :=
  let b0 : Nat := (acc / 8) % 2
  let b1 : Nat := (acc / 4) % 2
  let b2 : Nat := (acc / 2) % 2
  let b3 : Nat := acc % 2
  let s : Nat := b0 + b1 + b2 + b3
  let ce : Nat := (if b0 != b1 then 1 else 0) + (if b2 != b3 then 1 else 0)
  decide (s * (4 - s) ≤ 3 * ce)

-- For `odd3WitnessGraph` (`K_2 ⊔ K_1`, edge `0 ~ 1`), a cut crosses the edge iff `b0 ≠ b1`.
private def odd3EdgeCutLeaf (acc : Nat) : Bool :=
  let b0 : Nat := (acc / 4) % 2
  let b1 : Nat := (acc / 2) % 2
  b0 != b1

/-- Constructive `Type 0` Boolean decider on `Word` deciding nonnegative cut discrepancy
`3 · |E(S, S^c)| ≥ |S| · (4 - |S|)` on `K_2 ⊔ K_2` (`disjCliqueGraph 2`, `ρ = 1/3`). -/
def bb14DisjK2CutNonnegWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval disjK2CutNonnegLeaf 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` deciding positive cut-edge count
`|E(S, S^c)| > 0` on `odd3WitnessGraph` (`K_2 ⊔ K_1`). -/
def bb14Odd3EdgeCutWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval odd3EdgeCutLeaf 0 3 0 w

/-- Concrete `4`-vertex subset `{i : Fin 4 | x_i = true}` for `K_2 ⊔ K_2`. -/
def word4CutSet (x0 x1 x2 x3 : Bool) : Finset (Fin 4) :=
  Finset.univ.filter (fun i : Fin 4 =>
    (if i.1 = 0 then x0 else if i.1 = 1 then x1 else if i.1 = 2 then x2 else x3) = true)

/-- Concrete `3`-vertex subset `{i : Fin 3 | x_i = true}` for `odd3WitnessGraph`. -/
def word3CutSet (x0 x1 x2 : Bool) : Finset (Fin 3) :=
  Finset.univ.filter (fun i : Fin 3 =>
    (if i.1 = 0 then x0 else if i.1 = 1 then x1 else x2) = true)

/-- Kernel-checked `decide` witnesses for Bačkurs–Bavarian (2014):
1. Exact agreement of `bb14DisjK2CutNonnegWord` with
   `decide (S.card * (4 - S.card) ≤ 3 * cutEdges (disjCliqueGraph 2) S)` across all `16` cuts;
2. Exact agreement of `bb14Odd3EdgeCutWord` with
   `decide (0 < cutEdges odd3WitnessGraph S)` across all `8` cuts;
3. Direct bundling of all exact manuscript refutations (`Eq. (14)` `m = 0 = -1 ≠ 0`, even `d = 2`
   `Thm A.1` refutation, odd `n = 3` degree-split refutation, and `K_3 ⊔ K_3` / `K_4 ⊔ K_4`
   one-sided sharpness). -/
theorem bb14_type0_and_decide_witnesses_exact :
    (∀ x0 x1 x2 x3 : Bool,
      bb14DisjK2CutNonnegWord [x0, x1, x2, x3] =
        decide ((word4CutSet x0 x1 x2 x3).card * (4 - (word4CutSet x0 x1 x2 x3).card) ≤
          3 * PNP.BB14L1InfluenceAndCutDeviationTheorem.cutEdges
            (PNP.BB14L1InfluenceAndCutDeviationTheorem.disjCliqueGraph 2)
            (word4CutSet x0 x1 x2 x3))) ∧
    (∀ x0 x1 x2 : Bool,
      bb14Odd3EdgeCutWord [x0, x1, x2] =
        decide (0 < PNP.BB14L1InfluenceAndCutDeviationTheorem.cutEdges
          PNP.BB14L1InfluenceAndCutDeviationTheorem.odd3WitnessGraph
          (word3CutSet x0 x1 x2))) ∧
    type_of% @PNP.BB14ChebyshevAdmissibleCore.bb14_eq14_moment_zero_eq_neg_one ∧
    type_of% @PNP.BB14ChebyshevAdmissibleCore.bb14_thm_A1_even_two_refutation ∧
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_thm7_2_odd3_max_deg_refutation ∧
    type_of% @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_disjClique_k3_k4_concrete := by
  refine ⟨fun x0 x1 x2 x3 => ?_, fun x0 x1 x2 => ?_,
    @PNP.BB14ChebyshevAdmissibleCore.bb14_eq14_moment_zero_eq_neg_one,
    @PNP.BB14ChebyshevAdmissibleCore.bb14_thm_A1_even_two_refutation,
    @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_thm7_2_odd3_max_deg_refutation,
    @PNP.BB14L1InfluenceAndCutDeviationTheorem.bb14_disjClique_k3_k4_concrete⟩
  · cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide
  · cases x0 <;> cases x1 <;> cases x2 <;> decide

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` membership for
`bb14DisjK2CutNonnegWord` and `bb14Odd3EdgeCutWord` via
`HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn` (zero `OracleRAM`). -/
theorem bb14_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bb14DisjK2CutNonnegWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [bb14DisjK2CutNonnegWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [bb14DisjK2CutNonnegWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bb14Odd3EdgeCutWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [bb14Odd3EdgeCutWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [bb14Odd3EdgeCutWord w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bb14DisjK2CutNonnegWord w]) :=
    core_bitTreeEval disjK2CutNonnegLeaf 0 4 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bb14Odd3EdgeCutWord w]) :=
    core_bitTreeEval odd3EdgeCutLeaf 0 3 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

/-- **Unconditional BB14 + Literature Bridges + `Type 0` + Peano-Free Barriers:**
Combines `BB14TotalL1InfluencePackage`, both Fourier/query literature bridges, constructive
`Type 0` clocked deciders and `decide` witnesses,
`HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`, algebrization
(`AlgebrizationBarrier`), Razborov–Rudich natural proofs (`NaturalProofsBarrier`), Pich's
`VTC⁰`/`VNC¹` unprovability (`PichVTC0AndVNC1Unprovability`), `HL25`'s consistency-free barrier
package (`HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers`), and choice-free
constructive separations (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`)
without assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem bb14_type0_and_peano_free_barriers_bridge :
    BB14TotalL1InfluencePackage ∧
    type_of% @bb14_dfko07_boppana97_influence_bridge ∧
    type_of% @bb14_raztal_forrelation_query_bridge ∧
    type_of% @bb14_type0_and_decide_witnesses_exact ∧
    type_of% @bb14_type0_words_clocked_polytime ∧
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
  ⟨bb14_total_l1_influence_atlas,
   bb14_dfko07_boppana97_influence_bridge,
   bb14_raztal_forrelation_query_bridge,
   bb14_type0_and_decide_witnesses_exact,
   bb14_type0_words_clocked_polytime,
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

/-- **Isolated Peano-Consistent Capstone (`bb14_grand_barrier_and_escape_capstone`):**
The **sole** theorem in the Bačkurs–Bavarian (2014) formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the unconditional
`BB14TotalL1InfluencePackage`, Fourier/query literature bridges, `Type 0` clocked deciders,
`decide` concrete witnesses, and Peano-free barriers with
`HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis` and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem bb14_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    BB14TotalL1InfluencePackage ∧
    type_of% @bb14_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨bb14_total_l1_influence_atlas,
   bb14_type0_and_peano_free_barriers_bridge,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.BB14TotalL1InfluenceAtlas
