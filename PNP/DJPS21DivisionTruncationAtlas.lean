/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DJPS21DivisionEliminationCore
import PNP.DJPS21BorderDivisionCore
import PNP.DJPS21RationalTruncationCore
import PNP.DivisionEliminationStrassenAtlas
import PNP.DGIJL24LocalBorderWaringCore
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.HHL20SignRankVsDiscrepancyAtlas
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Arithmetic Circuit Complexity of Division and Truncation (`DJPS '21`)

This atlas synthesizes our complete, zero-black-box four-module Lean 4 formalization of
Pranjal Dutta, Gorav Jindal, Anurag Pandey, and Amit Sinhababu,
*"Arithmetic Circuit Complexity of Division and Truncation"*, *36th Computational Complexity
Conference (CCC 2021)*, LIPIcs Vol. 200, Art. 25, pp. 25:1–25:36
(`https://doi.org/10.4230/LIPIcs.CCC.2021.25`; *ECCC TR21-072*,
`https://eccc.weizmann.ac.il/report/2021/072/`), cleanly excluding Section 7 transcendence and
Appendix H GRH to preserve strict standard-axioms purity (`{propext, Classical.choice,
Quot.sound}`) with zero direct `Mathlib` imports in this synthesis layer.

## Architecture

1. `PNP.DJPS21DivisionEliminationCore`: proves univariate division-with-remainder and exact
   division (`djps21_theorem13_univariate_div_mod`, `djps21_corollary14_univariate_exact_div`),
   explicit `O(log d)` geometric-sum and monomial-power circuits
   (`djps21_remark15_geom_sum_log_circuit`, `djps21_monomial_pow_log_circuit`), the
   ring-universal `x_n`-coefficient extractor (`djps21_lemma61_ring_universal_coeff_extraction`,
   repairing `[DJPS21-E1]` over every `CommRing` including small finite fields), schoolbook
   monic division (`djps21_lemma16_lemma70_schoolbook_div`), and exact multivariate monic
   division (`djps21_lemma17_multivar_monic_div`).
2. `PNP.DJPS21BorderDivisionCore`: proves the degree-preserving monic transformation
   (`djps21_lemma68_monic_transformation`), multivariate division elimination with complexity
   depending on denominator degree `d_h` (`djps21_theorem18_multivariate_div_elim`,
   `djps21_theorem18_infinite_field`, `djps21_remark19_constant_free_monic_div`,
   `djps21_remark19_bounded_int_shear`), and the sharp `𝔽₂` obstruction
   (`djps21_f2_monic_obstruction`); develops the local ring `F[ε]_{(ε)}` and exact border
   complexity (`HasBorderSizeLe`, `HasPolyBorderSizeLe`), proves homogeneous truncation
   (`djps21_lemma62_homog_trunc`), refutes naive border monicity
   (`djps21_border_naive_monicity_counterexample`, `[DJPS21-E2]`), and establishes repaired
   border division elimination (`djps21_theorem22_border_division_elimination`,
   `djps21_theorem22_infinite_field`, `djps21_theorem22_from_poly_border`) and Kronecker
   homogeneous truncation (`djps21_lemma69_kronecker_hom_trunc`); formalizes constant-free
   `IntSLP`, division-SLP pair elimination (`djps21_proposition58_div_slp_to_pair`), repaired
   sign-safe 1-query `PosSLP` rational comparison (`djps21_lemma59_rational_cmp_posslp`,
   `[DJPS21-E5]`), and the `PosSLP` reduction for `X^d ∣ f` (`djps21_theorem60_m0_witness`,
   `djps21_theorem60_xd_divisibility_threshold`, `djps21_theorem60_xd_divisibility_posslp`).
3. `PNP.DJPS21RationalTruncationCore`: establishes valuation divisibility
   (`djps21_lemma65_valuation`), `O(log d)` inverse-linear truncation
   (`djps21_lemma25_inv_linear_trunc`), partial fractions (`djps21_lemma24_partial_fractions`),
   splitting factorization (`djps21_split_factorization_fin`), the characteristic-`p` Hasse
   obstruction (`djps21_hasse_char_p_obstruction`), characteristic-free Hasse-derivative circuit
   compilation (`djps21_lemma63_hasse_deriv_circuit`, `[DJPS21-E3]`), and full rational
   truncation (`djps21_theorem26_rational_truncation`, `djps21_theorem26_isAlgClosed`); proves
   central-binomial-to-factorial (`djps21_lemma29_central_binom_to_factorial`), negative-binomial
   and `(1 + x)^d mod x^k` truncation hardness (`djps21_theorem30_neg_binom_trunc`,
   `djps21_theorem54_mod_xd_to_factorial`, `djps21_one_add_X_pow_constFree_circuit`), Legendre's
   valuation theorem (`djps21_fact74_consec_prod_dvd`, `djps21_theorem76_legendre`),
   `√(1 + 4x)` and `(1 + k^2 x)^{i / k}` integrality (`djps21_lemma71_sqrt_one_plus_4x_integral`,
   `djps21_theorem72_sqrt_trunc_to_factorial`, `djps21_theorem31_77_kth_root_integral`), the
   Algorithm 1 product identity, verbatim bug witnesses (`k = 3, n = 9` and `k = 4, n = 6`),
   repaired factoring algorithm, and ultimate factorial (`djps21_alg1_product_identity`,
   `djps21_alg1_bug_witnesses`, `djps21_alg1_repaired_correct`,
   `djps21_theorem32_alg_trunc_to_factoring`, `djps21_theorem35_ultimate_factorial`); and proves
   the complete Section 8 Sum-of-Squares suite (`djps21_sos_char2_obstruction`,
   `djps21_lemma67_paper_bound_counterexample`, `djps21_lemma67_sos_geom_sum`,
   `djps21_lemma50_sos_hasse_deriv`, `djps21_lemma51_sos_inv_linear_pow`,
   `djps21_theorem49_sos_rational_trunc`, `[DJPS21-E4]`).
4. `PNP.DJPS21DivisionTruncationAtlas` (this module): verifies concrete kernel witnesses, bundles
   all `52` `djps21_*` theorems into `DJPS21DivisionTruncationPackage`, bridges comparatively to
   Strassen (1973, `https://doi.org/10.1515/crll.1973.264.184`) and Dutta–Gesmundo–Ikenmeyer–
   Jindal–Lysikov (STACS 2024, `https://doi.org/10.4230/LIPIcs.STACS.2024.30`), provides a
   constructive `Type 0` clocked `CorePolyTimeFn` / `BMPolyTimeFn` witness for repaired
   Algorithm 1 (`alg1RepairedFindsFactorWord`), links Peano-freely to all four barriers, and
   isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` in the single final
   capstone `djps21_grand_barrier_and_escape_capstone`.
-/

set_option autoImplicit false

namespace PNP.DJPS21DivisionTruncationAtlas

open PNP.DJPS21DivisionEliminationCore
open PNP.DJPS21BorderDivisionCore
open PNP.DJPS21RationalTruncationCore

/-! ## Section 1: Concrete Kernel Witnesses & Master DJPS '21 Package -/

/-- **Concrete Kernel-Checked Witnesses (`concrete_djps21_witnesses`):**
Verifies the verbatim Algorithm 1 failure witnesses (`k = 3, n = 9` returns `none`; `k = 4, n = 6`
returns trivial factor `some 6`), exact repairs by `alg1Repaired` (including Phase-1 `alg1N`
execution at `k = 2, n = 15`), exact `alg1N` values (`alg1N 1 2 = 2`, `alg1N 2 2 = 6`,
`alg1N 2 3 = 810`), and the `[DJPS21-E4]` Appendix B Eq. (6)–(7) counterexample at `d = 10`
(`34^2 = 1156 > 810 = 81 * 10`). -/
theorem concrete_djps21_witnesses :
    (alg1Buggy 3 9 = none ∧ alg1Buggy 4 6 = some 6) ∧
    (alg1Repaired 3 9 = (some 3, 0)) ∧
    (alg1Repaired 4 6 = (some 2, 0)) ∧
    (alg1Repaired 2 15 = (some 3, 2)) ∧
    (alg1N 1 2 = 2 ∧ alg1N 2 2 = 6 ∧ alg1N 2 3 = 810) ∧
    (¬ ((8 * 4 + 2) ^ 2 ≤ 81 * 10) ∧ (4 * 4 ≥ 10 + 1) ∧ (3 * 3 < 10 + 1)) := by
  exact ⟨djps21_alg1_bug_witnesses, by decide, by decide, by decide,
    ⟨by decide, by decide, by decide⟩, djps21_lemma67_paper_bound_counterexample⟩

/-- Master theorem bundle covering all `52` core division-elimination, border-division, `PosSLP`,
rational/algebraic truncation, factoring, and sum-of-squares theorems across the three `DJPS21*`
modules (`https://doi.org/10.4230/LIPIcs.CCC.2021.25`). -/
structure DJPS21DivisionTruncationPackage : Prop where
  -- Module 1: Univariate division with remainder (`Theorem 13`).
  theorem13_univariate_div_mod : type_of% @djps21_theorem13_univariate_div_mod.{0}
  -- Module 1: Univariate exact division (`Corollary 14`).
  corollary14_univariate_exact_div : type_of% @djps21_corollary14_univariate_exact_div.{0}
  -- Module 1: `O(log d)` geometric-sum circuit (`Remark 15`).
  remark15_geom_sum_log_circuit : type_of% @djps21_remark15_geom_sum_log_circuit.{0}
  -- Module 1: `O(log d)` monomial power circuit.
  monomial_pow_log_circuit : type_of% @djps21_monomial_pow_log_circuit.{0}
  -- Module 1: Ring-universal `x_n`-coefficient extraction (`Lemma 61`, `[DJPS21-E1]`).
  lemma61_ring_universal_coeff_extraction :
    type_of% @djps21_lemma61_ring_universal_coeff_extraction.{0}
  -- Module 1: Schoolbook monic division (`Lemma 16` / `Lemma 70`).
  lemma16_lemma70_schoolbook_div : type_of% @djps21_lemma16_lemma70_schoolbook_div.{0}
  -- Module 1: Multivariate monic division (`Lemma 17`).
  lemma17_multivar_monic_div : type_of% @djps21_lemma17_multivar_monic_div.{0}
  -- Module 2: Degree-preserving monic transformation (`Lemma 68`).
  lemma68_monic_transformation : type_of% @djps21_lemma68_monic_transformation
  -- Module 2: Multivariate division elimination over large fields (`Theorem 18`).
  theorem18_multivariate_div_elim : type_of% @djps21_theorem18_multivariate_div_elim
  -- Module 2: Infinite-field corollary of `Theorem 18`.
  theorem18_infinite_field : type_of% @djps21_theorem18_infinite_field
  -- Module 2: Constant-free monic division (`Remark 19`).
  remark19_constant_free_monic_div : type_of% @djps21_remark19_constant_free_monic_div.{0}
  -- Module 2: Bounded-integer monic shear (`Remark 19`).
  remark19_bounded_int_shear : type_of% @djps21_remark19_bounded_int_shear
  -- Module 2: Sharp `𝔽₂` monic-transformation obstruction.
  f2_monic_obstruction : type_of% @djps21_f2_monic_obstruction
  -- Module 2: Homogeneous truncation of arithmetic circuits (`Lemma 62`).
  lemma62_homog_trunc : type_of% @djps21_lemma62_homog_trunc.{0}
  -- Module 2: Counterexample to naive border monicity (`[DJPS21-E2]`).
  border_naive_monicity_counterexample :
    type_of% @djps21_border_naive_monicity_counterexample.{0}
  -- Module 2: Repaired border division elimination (`Theorem 22`, `[DJPS21-E2]`).
  theorem22_border_division_elimination :
    type_of% @djps21_theorem22_border_division_elimination
  -- Module 2: Infinite-field border division elimination (`Theorem 22`).
  theorem22_infinite_field : type_of% @djps21_theorem22_infinite_field
  -- Module 2: Polynomial-border input corollary of `Theorem 22`.
  theorem22_from_poly_border : type_of% @djps21_theorem22_from_poly_border
  -- Module 2: Kronecker homogeneous truncation (`Lemma 69`).
  lemma69_kronecker_hom_trunc : type_of% @djps21_lemma69_kronecker_hom_trunc.{0}
  -- Module 2: Division-SLP numerator/denominator pair elimination (`Proposition 58`).
  proposition58_div_slp_to_pair : type_of% @djps21_proposition58_div_slp_to_pair
  -- Module 2: Repaired sign-safe 1-query `PosSLP` rational comparator (`Lemma 59`, `[DJPS21-E5]`).
  lemma59_rational_cmp_posslp : type_of% @djps21_lemma59_rational_cmp_posslp
  -- Module 2: Concrete `m_0` witness for `Theorem 60`.
  theorem60_m0_witness : type_of% @djps21_theorem60_m0_witness
  -- Module 2: Exact `X^d ∣ f` evaluation-threshold criterion (`Theorem 60`).
  theorem60_xd_divisibility_threshold : type_of% @djps21_theorem60_xd_divisibility_threshold
  -- Module 2: Single-query `PosSLP` reduction for `X^d ∣ f` (`Theorem 60`).
  theorem60_xd_divisibility_posslp : type_of% @djps21_theorem60_xd_divisibility_posslp
  -- Module 3: `X^m` valuation divisibility (`Lemma 65`).
  lemma65_valuation : type_of% @djps21_lemma65_valuation.{0}
  -- Module 3: `O(log d)` inverse-linear power-series truncation (`Lemma 25`).
  lemma25_inv_linear_trunc : type_of% @djps21_lemma25_inv_linear_trunc.{0}
  -- Module 3: Partial-fraction decomposition in `PowerSeries F` (`Lemma 24`).
  lemma24_partial_fractions : type_of% @djps21_lemma24_partial_fractions.{0}
  -- Module 3: Split-polynomial finite linear-factor product decomposition.
  split_factorization_fin : type_of% @djps21_split_factorization_fin.{0}
  -- Module 3: Characteristic-`p` classical-derivative obstruction (`[DJPS21-E3]`).
  hasse_char_p_obstruction : type_of% @djps21_hasse_char_p_obstruction
  -- Module 3: Characteristic-free Hasse-derivative circuit (`Lemma 63`, `[DJPS21-E3]`).
  lemma63_hasse_deriv_circuit : type_of% @djps21_lemma63_hasse_deriv_circuit.{0}
  -- Module 3: Rational function truncation over splitting fields (`Theorem 26`).
  theorem26_rational_truncation : type_of% @djps21_theorem26_rational_truncation.{0}
  -- Module 3: Algebraically closed field corollary of `Theorem 26`.
  theorem26_isAlgClosed : type_of% @djps21_theorem26_isAlgClosed.{0}
  -- Module 3: Central binomials to factorials (`Lemma 29`).
  lemma29_central_binom_to_factorial : type_of% @djps21_lemma29_central_binom_to_factorial
  -- Module 3: Negative-binomial truncation hardness (`Theorem 30`).
  theorem30_neg_binom_trunc : type_of% @djps21_theorem30_neg_binom_trunc
  -- Module 3: `(1 + x)^d mod x^k` truncation hardness (`Theorem 54`).
  theorem54_mod_xd_to_factorial : type_of% @djps21_theorem54_mod_xd_to_factorial
  -- Module 3: Constant-free `O(log d)` circuit for `(1 + x)^d`.
  one_add_X_pow_constFree_circuit : type_of% @djps21_one_add_X_pow_constFree_circuit
  -- Module 3: Consecutive product divisibility (`Fact 74`).
  fact74_consec_prod_dvd : type_of% @djps21_fact74_consec_prod_dvd
  -- Module 3: Legendre's `p`-adic valuation formula and bound (`Theorem 76`).
  theorem76_legendre : type_of% @djps21_theorem76_legendre
  -- Module 3: Integrality of `√(1 + 4x) ∈ ℤ[[x]]` (`Lemma 71`).
  lemma71_sqrt_one_plus_4x_integral : type_of% @djps21_lemma71_sqrt_one_plus_4x_integral
  -- Module 3: Square-root truncation hardness to factorials (`Theorem 72`).
  theorem72_sqrt_trunc_to_factorial : type_of% @djps21_theorem72_sqrt_trunc_to_factorial
  -- Module 3: Integrality of `(1 + k^2 x)^{i / k} ∈ ℤ[[x]]` (`Theorem 31` / `Theorem 77`).
  theorem31_77_kth_root_integral : type_of% @djps21_theorem31_77_kth_root_integral
  -- Module 3: Exact Algorithm 1 product identity (`Section 6.1`).
  alg1_product_identity : type_of% @djps21_alg1_product_identity
  -- Module 3: Verbatim Appendix I Algorithm 1 failure witnesses (`k = 3, n = 9` & `k = 4, n = 6`).
  alg1_bug_witnesses : type_of% @djps21_alg1_bug_witnesses
  -- Module 3: Repaired Algorithm 1 correctness and `O(log n)` query bound.
  alg1_repaired_correct : type_of% @djps21_alg1_repaired_correct
  -- Module 3: Algebraic-function truncation hardness to factoring (`Theorem 32`).
  theorem32_alg_trunc_to_factoring : type_of% @djps21_theorem32_alg_trunc_to_factoring
  -- Module 3: Ultimate factorial SLP reduction (`Theorem 35`).
  theorem35_ultimate_factorial : type_of% @djps21_theorem35_ultimate_factorial
  -- Module 3: Characteristic-`2` SOS obstruction (`[DJPS21-E4]`).
  sos_char2_obstruction : type_of% @djps21_sos_char2_obstruction
  -- Module 3: Appendix B Eq. (6)–(7) counterexample at `d = 10` (`[DJPS21-E4]`).
  lemma67_paper_bound_counterexample : type_of% @djps21_lemma67_paper_bound_counterexample
  -- Module 3: Repaired `O(√d)` SOS geometric-sum bound (`Lemma 67`, `[DJPS21-E4]`).
  lemma67_sos_geom_sum : type_of% @djps21_lemma67_sos_geom_sum.{0}
  -- Module 3: Repaired characteristic-free Hasse-Leibniz SOS bound (`Lemma 50`, `[DJPS21-E4]`).
  lemma50_sos_hasse_deriv : type_of% @djps21_lemma50_sos_hasse_deriv.{0}
  -- Module 3: SOS bound for truncated inverse linear powers (`Lemma 51`).
  lemma51_sos_inv_linear_pow : type_of% @djps21_lemma51_sos_inv_linear_pow.{0}
  -- Module 3: Rational function truncation is `O(√d)` SOS-easy (`Theorem 49`).
  theorem49_sos_rational_trunc : type_of% @djps21_theorem49_sos_rational_trunc.{0}

/-- **Grand Atlas (`djps21_division_truncation_grand_atlas`):**
Every one of the `52` theorems in `DJPS21DivisionTruncationPackage` holds unconditionally from
`{propext, Classical.choice, Quot.sound}`. -/
theorem djps21_division_truncation_grand_atlas : DJPS21DivisionTruncationPackage where
  theorem13_univariate_div_mod := @djps21_theorem13_univariate_div_mod.{0}
  corollary14_univariate_exact_div := @djps21_corollary14_univariate_exact_div.{0}
  remark15_geom_sum_log_circuit := @djps21_remark15_geom_sum_log_circuit.{0}
  monomial_pow_log_circuit := @djps21_monomial_pow_log_circuit.{0}
  lemma61_ring_universal_coeff_extraction :=
    @djps21_lemma61_ring_universal_coeff_extraction.{0}
  lemma16_lemma70_schoolbook_div := @djps21_lemma16_lemma70_schoolbook_div.{0}
  lemma17_multivar_monic_div := @djps21_lemma17_multivar_monic_div.{0}
  lemma68_monic_transformation := @djps21_lemma68_monic_transformation
  theorem18_multivariate_div_elim := @djps21_theorem18_multivariate_div_elim
  theorem18_infinite_field := @djps21_theorem18_infinite_field
  remark19_constant_free_monic_div := @djps21_remark19_constant_free_monic_div.{0}
  remark19_bounded_int_shear := @djps21_remark19_bounded_int_shear
  f2_monic_obstruction := @djps21_f2_monic_obstruction
  lemma62_homog_trunc := @djps21_lemma62_homog_trunc.{0}
  border_naive_monicity_counterexample :=
    @djps21_border_naive_monicity_counterexample.{0}
  theorem22_border_division_elimination := @djps21_theorem22_border_division_elimination
  theorem22_infinite_field := @djps21_theorem22_infinite_field
  theorem22_from_poly_border := @djps21_theorem22_from_poly_border
  lemma69_kronecker_hom_trunc := @djps21_lemma69_kronecker_hom_trunc.{0}
  proposition58_div_slp_to_pair := @djps21_proposition58_div_slp_to_pair
  lemma59_rational_cmp_posslp := @djps21_lemma59_rational_cmp_posslp
  theorem60_m0_witness := @djps21_theorem60_m0_witness
  theorem60_xd_divisibility_threshold := @djps21_theorem60_xd_divisibility_threshold
  theorem60_xd_divisibility_posslp := @djps21_theorem60_xd_divisibility_posslp
  lemma65_valuation := @djps21_lemma65_valuation.{0}
  lemma25_inv_linear_trunc := @djps21_lemma25_inv_linear_trunc.{0}
  lemma24_partial_fractions := @djps21_lemma24_partial_fractions.{0}
  split_factorization_fin := @djps21_split_factorization_fin.{0}
  hasse_char_p_obstruction := @djps21_hasse_char_p_obstruction
  lemma63_hasse_deriv_circuit := @djps21_lemma63_hasse_deriv_circuit.{0}
  theorem26_rational_truncation := @djps21_theorem26_rational_truncation.{0}
  theorem26_isAlgClosed := @djps21_theorem26_isAlgClosed.{0}
  lemma29_central_binom_to_factorial := @djps21_lemma29_central_binom_to_factorial
  theorem30_neg_binom_trunc := @djps21_theorem30_neg_binom_trunc
  theorem54_mod_xd_to_factorial := @djps21_theorem54_mod_xd_to_factorial
  one_add_X_pow_constFree_circuit := @djps21_one_add_X_pow_constFree_circuit
  fact74_consec_prod_dvd := @djps21_fact74_consec_prod_dvd
  theorem76_legendre := @djps21_theorem76_legendre
  lemma71_sqrt_one_plus_4x_integral := @djps21_lemma71_sqrt_one_plus_4x_integral
  theorem72_sqrt_trunc_to_factorial := @djps21_theorem72_sqrt_trunc_to_factorial
  theorem31_77_kth_root_integral := @djps21_theorem31_77_kth_root_integral
  alg1_product_identity := @djps21_alg1_product_identity
  alg1_bug_witnesses := @djps21_alg1_bug_witnesses
  alg1_repaired_correct := @djps21_alg1_repaired_correct
  theorem32_alg_trunc_to_factoring := @djps21_theorem32_alg_trunc_to_factoring
  theorem35_ultimate_factorial := @djps21_theorem35_ultimate_factorial
  sos_char2_obstruction := @djps21_sos_char2_obstruction
  lemma67_paper_bound_counterexample := @djps21_lemma67_paper_bound_counterexample
  lemma67_sos_geom_sum := @djps21_lemma67_sos_geom_sum.{0}
  lemma50_sos_hasse_deriv := @djps21_lemma50_sos_hasse_deriv.{0}
  lemma51_sos_inv_linear_pow := @djps21_lemma51_sos_inv_linear_pow.{0}
  theorem49_sos_rational_trunc := @djps21_theorem49_sos_rational_trunc.{0}


/-! ## Section 2: Comparative Algebraic-Circuit Landscape (`DJPS '21`, Strassen '73, & `DGIJL '24`) -/

/-- **Unconditional Comparative Algebraic-Circuit Synthesis (`DJPS '21`, Strassen '73, `DGIJL '24`):**
Pairs `DJPS21DivisionTruncationPackage` (denominator-degree `d_h` division elimination,
`O(log d)` geometric-sum compilation, repaired border division elimination, `PosSLP`, algebraic
truncation hardness, and `O(√d)` SOS bounds) directly alongside:
1. Strassen's 1973 output-degree `O(d^2 · s)` division elimination and homogenization atlas
   (`DivisionEliminationStrassenAtlas.strassen_division_elimination_grand_atlas`,
   `https://doi.org/10.1515/crll.1973.264.184`); and
2. Dutta–Gesmundo–Ikenmeyer–Jindal–Lysikov's STACS 2024 local border Waring debordering core
   (`DGIJL24LocalBorderWaringCore`, `https://doi.org/10.4230/LIPIcs.STACS.2024.30`: essential
   variables `Lemma 4`, standardized local border decomposition `Lemma 6`, Euler factoring
   `Lemma 7`, and the `n = 3` index-typo witness). -/
theorem djps21_vs_strassen_and_dgijl_comparative_bridge :
    DJPS21DivisionTruncationPackage ∧
    type_of% @PNP.DivisionEliminationStrassenAtlas.strassen_division_elimination_grand_atlas ∧
    type_of% @PNP.DGIJL24LocalBorderWaringCore.dgijl_lemma4_essVars_le_borderRank ∧
    type_of% @PNP.DGIJL24LocalBorderWaringCore.dgijl_lemma6_standard_local_decomp ∧
    type_of% @PNP.DGIJL24LocalBorderWaringCore.dgijl_lemma7_local_border_factoring ∧
    type_of% @PNP.DGIJL24LocalBorderWaringCore.lemma6_index_typo_fails_n3 :=
  ⟨djps21_division_truncation_grand_atlas,
   @PNP.DivisionEliminationStrassenAtlas.strassen_division_elimination_grand_atlas,
   @PNP.DGIJL24LocalBorderWaringCore.dgijl_lemma4_essVars_le_borderRank,
   @PNP.DGIJL24LocalBorderWaringCore.dgijl_lemma6_standard_local_decomp,
   @PNP.DGIJL24LocalBorderWaringCore.dgijl_lemma7_local_border_factoring,
   @PNP.DGIJL24LocalBorderWaringCore.lemma6_index_typo_fails_n3⟩


/-! ## Section 3: `Type 0` Clocked `BinaryMachine` Witness & Peano-Free Barriers -/

-- Extract the `i`-th bit window (`[]`, `[false]`, or `[true]`) using `core_headBit`/`core_tailW`.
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

-- Decode a 5-bit index `acc ∈ [0, 31]` into `(k, n) ∈ {2, 3, 4, 5} × [4, 11]` and check whether
-- `alg1Repaired k n` finds a nontrivial divisor (`Option.isSome`).
private def alg1RepairedCode (acc : Nat) : Bool :=
  let k := (acc / 8) % 4 + 2
  let n := acc % 8 + 4
  (alg1Repaired k n).1.isSome

-- Bounded 5-bit decision tree compiled via pure `CorePolyTimeFn` combinators (`core_iteBool`).
private def alg1RepairedTree (idx rem acc : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => alg1RepairedCode acc
  | r + 1 =>
      if wordBitBool idx w then alg1RepairedTree (idx + 1) r (2 * acc + 1) w
      else alg1RepairedTree (idx + 1) r (2 * acc) w

private theorem core_alg1RepairedTree (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [alg1RepairedTree idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [alg1RepairedCode acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [alg1RepairedTree]
          cases wordBitBool idx w <;> rfl

/-- Constructive `Type 0` Boolean decider evaluating whether repaired Algorithm 1
(`alg1Repaired k n`) returns a factor on 5-bit binary words `[b₀, b₁, b₂, b₃, b₄]` encoding
`(k, n) ∈ {2, 3, 4, 5} × {4, ..., 11}`. -/
def alg1RepairedFindsFactorWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  alg1RepairedTree 0 5 0 w

/-- Exact semantic agreement between `alg1RepairedFindsFactorWord` on 5-bit words and
`(alg1Repaired (k + 2) (n + 4)).1.isSome` across all `32` pairs `(k, n) : Fin 4 × Fin 8`. -/
theorem alg1RepairedFindsFactorWord_eq (k : Fin 4) (n : Fin 8) :
    alg1RepairedFindsFactorWord [decide (k.val ≥ 2), decide (k.val % 2 = 1),
      decide (n.val ≥ 4), decide ((n.val / 2) % 2 = 1), decide (n.val % 2 = 1)] =
      (alg1Repaired (k.val + 2) (n.val + 4)).1.isSome := by
  revert k n
  decide

/-- `alg1RepairedFindsFactorWord` lies in `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn`
without hand-compiled opcodes. -/
theorem alg1RepairedFindsFactorWord_clocked_polytime :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [alg1RepairedFindsFactorWord w]) ∧
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [alg1RepairedFindsFactorWord w]) ∧
    PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [alg1RepairedFindsFactorWord w]) := by
  have hcore : PNP.HeytingFPBinaryBridge.CorePolyTimeFn
      (fun w => [alg1RepairedFindsFactorWord w]) :=
    core_alg1RepairedTree 0 5 0
  have hbm : PNP.HeytingFPBinaryBridge.BMPolyTimeFn
      (fun w => [alg1RepairedFindsFactorWord w]) :=
    (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore
  exact ⟨hcore, hbm, hcore.toPolyTimeFn⟩

/-- **Unconditional `DJPS '21` + `Type 0` + Peano-Free Four-Barrier Synthesis:**
Combines `DJPS21DivisionTruncationPackage`, concrete `alg1Repaired` clocked `Type 0` witnesses,
`HeytingFPBinaryBridge` search-ideal synthesis,
`hhl20_peano_free_four_barriers_and_bounded_arith_bridge`, and choice-free constructive
separations (`unconditional_constructive_separations_choice_free`) without requiring
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem djps21_type0_and_peano_free_barriers_bridge :
    DJPS21DivisionTruncationPackage ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [alg1RepairedFindsFactorWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [alg1RepairedFindsFactorWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [alg1RepairedFindsFactorWord w]) ∧
      (∀ (k : Fin 4) (n : Fin 8),
        alg1RepairedFindsFactorWord [decide (k.val ≥ 2), decide (k.val % 2 = 1),
          decide (n.val ≥ 4), decide ((n.val / 2) % 2 = 1), decide (n.val % 2 = 1)] =
          (alg1Repaired (k.val + 2) (n.val + 4)).1.isSome)) ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨djps21_division_truncation_grand_atlas,
   ⟨alg1RepairedFindsFactorWord_clocked_polytime.1,
    alg1RepairedFindsFactorWord_clocked_polytime.2.1,
    alg1RepairedFindsFactorWord_clocked_polytime.2.2,
    alg1RepairedFindsFactorWord_eq⟩,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩


/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`djps21_grand_barrier_and_escape_capstone`):**
Combines the unconditional `DJPS '21` division-elimination, border-division, `PosSLP`,
rational/algebraic truncation, factoring, and `O(√d)` sum-of-squares grand atlas with `HHL20`
(`hhl20_grand_barrier_and_escape_capstone`) and the repository's four-barrier and escape-route
synthesis (`four_barrier_and_escape_route_synthesis`). -/
theorem djps21_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    DJPS21DivisionTruncationPackage ∧
    type_of% @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨djps21_division_truncation_grand_atlas,
   @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.DJPS21DivisionTruncationAtlas
