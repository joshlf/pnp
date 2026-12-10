/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OS15ProbPolyLowErrorCore
import PNP.OS15DisjointORModQLowerBoundCore
import PNP.OS15AC0pCompressionLowerBoundCore
import PNP.OS15PureAC0UpperBoundCore
import PNP.OS15OracleCircuitAndTC0ContrastCore
import PNP.Smol93AC0pLinearAlgebraLBTheorem
import PNP.RS17ProbPolyFormulaCore
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.CGJWXDepth4IPLowerBoundTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# OS '15 `AC⁰[p]` Incompressibility of `Majority`, Oracle Circuits, & `MAJ ∘ MAJ` Contrast Atlas

Capstone synthesis of Igor Carboni Oliveira and Rahul Santhanam, *Majority is Incompressible by
`AC⁰[p]` Circuits*, *30th Conference on Computational Complexity (CCC 2015)*, LIPIcs Vol. 33,
pp. 124–157 (`https://doi.org/10.4230/LIPIcs.CCC.2015.124`; *ECCC TR14-173*,
`https://eccc.weizmann.ac.il/report/2014/173/`), covering `Section 3`, `Proposition 5.1`,
`Corollary 1.2 / Corollary 5.3`, `Proposition 6.1`, and `Appendices B–C` with zero external
black-boxes and zero direct Mathlib imports in this atlas module:

1. **Pillar 1 — Wallis Central Binomial Tail, Low-Error `MOD_q` Polynomial Degree LB
   (`Proposition 3.3` / `Appendix B`), & Low-Error `AC⁰_d[p]` Probabilistic Polynomials
   (`Proposition 3.4` / `Appendix C`) (`PNP.OS15ProbPolyLowErrorCore`):**
   - Proves Wallis's central binomial bound (`wallis_central_binom_sq_lb`:
     `4r · C(2r, r)² ≥ 16^r`), records the `r = 17` integer-rounding boundary witness
     (`os15_appB_lemma_2_4_r17_rounding_catch`), and establishes the repaired universal `1 / 25`
     reverse binomial tail (`os15_appB_lemma_2_4_repaired`).
   - Proves exponentially small-error `MOD_q` degree lower bounds over `𝔽_p` for distinct primes
     `p ≠ q` (`os15_prop_3_3_modQ_low_error_deg_lb`, `os15_prop_3_3_modQZero_low_error_deg_lb`,
     `os15_prop_3_3_q_two_or_three`), together with the explicit `2^{-(q - 2)}` padding-factor
     guard and `q = 10` boundary witness (`os15_general_prime_padding_factor_witness`).
   - Proves Fermat `{0, 1}`-normalization (`fermatNormalize_boolean`, `fermatNormalize_error`)
     and low-error `AC⁰_d[p]` probabilistic polynomial approximations (`os15_prop_3_4_prob_poly`,
     `os15_prop_3_4_dist_approx`, `os15_prop_3_4_uniform_approx`).
2. **Pillar 2 — Disjoint-OR `AC⁰_d[p]` Exponential Lower Bounds for `MOD_q` (`Lemma 3.6`) &
   DAG Circuit Composition Utilities (`PNP.OS15DisjointORModQLowerBoundCore`):**
   - Proves the non-disjoint `𝔽_p`-sum wraparound counterexample
     (`non_disjoint_fp_sum_wraparound_negctrl`) and pairwise-disjoint `𝔽_p`-sum degree
     preservation (`disjoint_or_fp_sum_approx`).
   - Establishes `Lemma 3.6` in exact worst-case (`os15_lemma_3_6_exact`:
     `2^{n / (log n)^{2d + 7}} ≤ T`) and average-case (`os15_lemma_3_6_avg_case`,
     `os15_lemma_3_6_avg_case_q_two_or_three`, `os15_lemma_3_6_avg_case_arbitrary_prime`) forms,
     together with zero-depth input remapping, gate padding, and conjunction composition
     (`remapCircuitInputs_spec`, `padCircuitGates_spec`, `andAllCircuits_spec`).
3. **Pillar 3 — Interactive `AC⁰[p]`-Compression, Repaired `Proposition 3.5`, Zero-Depth Bob
   Unary Padding (`Proposition 3.2`), & `Theorems 1.1 / 3.7` and `1.3 / 3.8`
   (`PNP.OS15AC0pCompressionLowerBoundCore`):**
   - Proves empty-Alice-round normalization (`normalizeEmptyRounds_exists`) and repaired
     `Proposition 3.5` (`os15_prop_3_5_repaired`, `os15_prop_3_5_normalized`) converting any
     deterministic `AC⁰_d[p]`-compression protocol of cost `c` into a pairwise-disjoint family of
     `≤ 2^c` circuits of depth `≤ d + 1`.
   - Proves exact Hamming-weight recovery via binary search over zero-depth Bob unary padding
     `1^(n - m) 0^m` (`majBool_append_unaryPadVec`, `bsearchWeight_spec`,
     `os15_prop_3_2_zero_depth_bob_padding`, `maj_even_from_odd_protocol_spec`) and randomized
     majority-vote amplification (`amplifyRandomizedProtocol_spec`,
     `randomized_bobUnaryPadProtocol_spec`, `randomized_to_avg_case_deterministic`).
   - Proves deterministic and randomized `AC⁰_d[p]`-incompressibility of coprime `MOD_q` and of
     `Majority_N` across **all** primes `p` via `q ∈ {2, 3}`
     (`os15_theorem_3_7_modQ_deterministic_lb`, `os15_theorem_3_7_majority_deterministic_lb`,
     `os15_theorem_3_8_modQ_randomized_lb`, `os15_theorem_3_8_majority_randomized_lb`).
4. **Pillar 4 — Matching Pure-`AC⁰_d` Upper Bound (`Lemma 3.1`), `AC⁰_d[p]`-Oracle Circuits
   (`Proposition 5.1` / `Corollary 1.2 & 5.3`), & `MAJ ∘ MAJ` Compression of `IP_n`
   (`Proposition 6.1`) (`PNP.OS15PureAC0UpperBoundCore` &
   `PNP.OS15OracleCircuitAndTC0ContrastCore`):**
   - Proves the matching single-round pure-`AC⁰_d` upper bound
     (`os15_lemma_3_1_pure_ac0_upper_bound`: `O_d(n (log log n / log n)^{d - 1})` bits, cubic
     size `≤ n^3`) and two-sided `Theorem 1.1` (`os15_theorem_1_1_two_sided_majority_compression`).
   - Proves the oracle-circuit-to-protocol compiler (`os15_prop_5_1_oracle_circuit_to_protocol`)
     and `Corollary 1.2 / Corollary 5.3` (`os15_corollary_5_3_majority_oracle_fanin_lb`,
     `os15_corollary_5_3_modQ_oracle_fanin_lb`, `os15_corollary_5_3_layered_cut_width_lb`).
   - Proves `Proposition 6.1` (`os15_prop_6_1_maj_comp_maj_ip_compression`: pure unweighted
     `MAJ ∘ MAJ` compresses `IP_n` in `⌈log₂(n + 1)⌉` bits with `4n + 3` gates and depth `≤ 2`)
     and the compression-vs-computation contrast (`os15_sec_6_compression_vs_computation_contrast`).
5. **Comparative `Smol93` / `RS17` / `TC⁰` / `CGJWX` Bridge, Peano-Free Four-Barrier Fence, &
   Isolated Peano Capstone (`Sections 1–3`):**
   - Bridges OS '15 alongside Smolensky '93 (`AC⁰[p]` polynomial lower bounds), Razborov–Smolensky /
     RS '17 probabilistic polynomial formulas, `TC⁰` depth-2 `IP_2` exponential lower bounds vs.
     depth-3 upper bounds, and CGJWX '16 depth-4 `AC⁰ ∘ MOD₂` `IP_n` lower bounds.
   - Packages the Peano-free four-barrier fence and isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
     `os15_peano_consistent_grand_barrier_capstone`.

## References

- Igor Carboni Oliveira and Rahul Santhanam (2015), *Majority is Incompressible by `AC⁰[p]`
  Circuits*, *CCC 2015*, LIPIcs Vol. 33, pp. 124–157
  (`https://doi.org/10.4230/LIPIcs.CCC.2015.124`; *ECCC TR14-173*).
- Roman Smolensky (1993), *On Representations by Low-Degree Polynomials*, *FOCS 1993*, pp. 130–138
  (`https://doi.org/10.1109/SFCS.1993.366874`).
- Mahdi Cheraghchi, Elena Grigorescu, Brendan Juba, Karl Wimmer, and Ning Xie (2016), *`AC⁰ ∘
  MOD₂` Lower Bounds for the Boolean Inner Product*, *ICALP 2016*, LIPIcs Vol. 55
  (`https://doi.org/10.4230/LIPIcs.ICALP.2016.35`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.OS15MajorityIncompressibilityAtlas

/-! ## Section 1: Pillars 1–4, Flagship Headline, & Comparative Complexity Bridge -/

/-- **Pillar 1 (`os15_pillar1_low_error_prob_poly_and_modQ_deg`):**
Wallis central binomial bound, `r = 17` rounding catch, repaired universal `1 / 25` reverse
binomial tail (`Appendix B Lemma 2.4`), `2^{-(q - 2)}` padding-factor guard witness, exponentially
small-error `MOD_q` degree lower bounds (`Proposition 3.3`), Fermat `{0, 1}`-normalization, and
low-error `AC⁰_d[p]` probabilistic polynomial approximations (`Proposition 3.4` / `Appendix C`). -/
theorem os15_pillar1_low_error_prob_poly_and_modQ_deg :
    (type_of% @PNP.OS15ProbPolyLowErrorCore.wallis_central_binom_sq_lb) ∧
    (type_of% @PNP.OS15ProbPolyLowErrorCore.os15_appB_lemma_2_4_r17_rounding_catch) ∧
    (type_of% @PNP.OS15ProbPolyLowErrorCore.os15_appB_lemma_2_4_repaired) ∧
    (type_of% @PNP.OS15ProbPolyLowErrorCore.os15_general_prime_padding_factor_witness) ∧
    (type_of% @PNP.OS15ProbPolyLowErrorCore.os15_prop_3_3_modQ_low_error_deg_lb) ∧
    (type_of% @PNP.OS15ProbPolyLowErrorCore.os15_prop_3_3_modQZero_low_error_deg_lb) ∧
    (type_of% @PNP.OS15ProbPolyLowErrorCore.os15_prop_3_3_q_two_or_three) ∧
    (type_of% @PNP.OS15ProbPolyLowErrorCore.fermatNormalize_boolean) ∧
    (type_of% @PNP.OS15ProbPolyLowErrorCore.fermatNormalize_error) ∧
    (type_of% @PNP.OS15ProbPolyLowErrorCore.os15_prop_3_4_prob_poly) ∧
    (type_of% @PNP.OS15ProbPolyLowErrorCore.os15_prop_3_4_dist_approx) ∧
    (type_of% @PNP.OS15ProbPolyLowErrorCore.os15_prop_3_4_uniform_approx) :=
  ⟨@PNP.OS15ProbPolyLowErrorCore.wallis_central_binom_sq_lb,
   @PNP.OS15ProbPolyLowErrorCore.os15_appB_lemma_2_4_r17_rounding_catch,
   @PNP.OS15ProbPolyLowErrorCore.os15_appB_lemma_2_4_repaired,
   @PNP.OS15ProbPolyLowErrorCore.os15_general_prime_padding_factor_witness,
   @PNP.OS15ProbPolyLowErrorCore.os15_prop_3_3_modQ_low_error_deg_lb,
   @PNP.OS15ProbPolyLowErrorCore.os15_prop_3_3_modQZero_low_error_deg_lb,
   @PNP.OS15ProbPolyLowErrorCore.os15_prop_3_3_q_two_or_three,
   @PNP.OS15ProbPolyLowErrorCore.fermatNormalize_boolean,
   @PNP.OS15ProbPolyLowErrorCore.fermatNormalize_error,
   @PNP.OS15ProbPolyLowErrorCore.os15_prop_3_4_prob_poly,
   @PNP.OS15ProbPolyLowErrorCore.os15_prop_3_4_dist_approx,
   @PNP.OS15ProbPolyLowErrorCore.os15_prop_3_4_uniform_approx⟩

/-- **Pillar 2 (`os15_pillar2_disjoint_or_modQ_exp_leap`):**
non-disjoint `𝔽_p`-sum wraparound counterexample, pairwise-disjoint `𝔽_p`-sum degree preservation,
exact and average-case Disjoint-OR `AC⁰_d[p]` exponential lower bounds for coprime `MOD_q`
(`Lemma 3.6`), and zero-depth DAG circuit remapping, padding, and conjunction composition. -/
theorem os15_pillar2_disjoint_or_modQ_exp_leap :
    (type_of% @PNP.OS15DisjointORModQLowerBoundCore.non_disjoint_fp_sum_wraparound_negctrl) ∧
    (type_of% @PNP.OS15DisjointORModQLowerBoundCore.disjoint_or_fp_sum_approx) ∧
    (type_of% @PNP.OS15DisjointORModQLowerBoundCore.os15_lemma_3_6_exact) ∧
    (type_of% @PNP.OS15DisjointORModQLowerBoundCore.os15_lemma_3_6_avg_case) ∧
    (type_of% @PNP.OS15DisjointORModQLowerBoundCore.os15_lemma_3_6_avg_case_q_two_or_three) ∧
    (type_of% @PNP.OS15DisjointORModQLowerBoundCore.os15_lemma_3_6_avg_case_arbitrary_prime) ∧
    (type_of% @PNP.OS15DisjointORModQLowerBoundCore.remapCircuitInputs_spec) ∧
    (type_of% @PNP.OS15DisjointORModQLowerBoundCore.padCircuitGates_spec) ∧
    (type_of% @PNP.OS15DisjointORModQLowerBoundCore.andAllCircuits_spec) :=
  ⟨@PNP.OS15DisjointORModQLowerBoundCore.non_disjoint_fp_sum_wraparound_negctrl,
   @PNP.OS15DisjointORModQLowerBoundCore.disjoint_or_fp_sum_approx,
   @PNP.OS15DisjointORModQLowerBoundCore.os15_lemma_3_6_exact,
   @PNP.OS15DisjointORModQLowerBoundCore.os15_lemma_3_6_avg_case,
   @PNP.OS15DisjointORModQLowerBoundCore.os15_lemma_3_6_avg_case_q_two_or_three,
   @PNP.OS15DisjointORModQLowerBoundCore.os15_lemma_3_6_avg_case_arbitrary_prime,
   @PNP.OS15DisjointORModQLowerBoundCore.remapCircuitInputs_spec,
   @PNP.OS15DisjointORModQLowerBoundCore.padCircuitGates_spec,
   @PNP.OS15DisjointORModQLowerBoundCore.andAllCircuits_spec⟩

/-- **Pillar 3 (`os15_pillar3_ac0p_compression_and_majority_lb`):**
empty-Alice-round normalization, repaired `Proposition 3.5` (inclusive Bob prefix `j ≤ i`),
zero-depth Bob unary padding `Proposition 3.2`, even-from-odd `Majority` reduction, randomized
amplification and Yao-averaging reductions, and `Theorems 1.1 / 3.7` and `1.3 / 3.8` establishing
deterministic and randomized `AC⁰_d[p]`-incompressibility of `MOD_q` and `Majority_N` across every
prime `p`. -/
theorem os15_pillar3_ac0p_compression_and_majority_lb :
    (type_of% @PNP.OS15AC0pCompressionLowerBoundCore.normalizeEmptyRounds_exists) ∧
    (type_of% @PNP.OS15AC0pCompressionLowerBoundCore.os15_prop_3_5_repaired) ∧
    (type_of% @PNP.OS15AC0pCompressionLowerBoundCore.os15_prop_3_5_normalized) ∧
    (type_of% @PNP.OS15AC0pCompressionLowerBoundCore.majBool_append_unaryPadVec) ∧
    (type_of% @PNP.OS15AC0pCompressionLowerBoundCore.bsearchWeight_spec) ∧
    (type_of% @PNP.OS15AC0pCompressionLowerBoundCore.os15_prop_3_2_zero_depth_bob_padding) ∧
    (type_of% @PNP.OS15AC0pCompressionLowerBoundCore.maj_even_from_odd_protocol_spec) ∧
    (type_of% @PNP.OS15AC0pCompressionLowerBoundCore.amplifyRandomizedProtocol_spec) ∧
    (type_of% @PNP.OS15AC0pCompressionLowerBoundCore.randomized_bobUnaryPadProtocol_spec) ∧
    (type_of% @PNP.OS15AC0pCompressionLowerBoundCore.randomized_to_avg_case_deterministic) ∧
    (type_of% @PNP.OS15AC0pCompressionLowerBoundCore.os15_theorem_3_7_modQ_deterministic_lb) ∧
    (type_of% @PNP.OS15AC0pCompressionLowerBoundCore.os15_theorem_3_7_majority_deterministic_lb) ∧
    (type_of% @PNP.OS15AC0pCompressionLowerBoundCore.os15_theorem_3_8_modQ_randomized_lb) ∧
    (type_of% @PNP.OS15AC0pCompressionLowerBoundCore.os15_theorem_3_8_majority_randomized_lb) :=
  ⟨@PNP.OS15AC0pCompressionLowerBoundCore.normalizeEmptyRounds_exists,
   @PNP.OS15AC0pCompressionLowerBoundCore.os15_prop_3_5_repaired,
   @PNP.OS15AC0pCompressionLowerBoundCore.os15_prop_3_5_normalized,
   @PNP.OS15AC0pCompressionLowerBoundCore.majBool_append_unaryPadVec,
   @PNP.OS15AC0pCompressionLowerBoundCore.bsearchWeight_spec,
   @PNP.OS15AC0pCompressionLowerBoundCore.os15_prop_3_2_zero_depth_bob_padding,
   @PNP.OS15AC0pCompressionLowerBoundCore.maj_even_from_odd_protocol_spec,
   @PNP.OS15AC0pCompressionLowerBoundCore.amplifyRandomizedProtocol_spec,
   @PNP.OS15AC0pCompressionLowerBoundCore.randomized_bobUnaryPadProtocol_spec,
   @PNP.OS15AC0pCompressionLowerBoundCore.randomized_to_avg_case_deterministic,
   @PNP.OS15AC0pCompressionLowerBoundCore.os15_theorem_3_7_modQ_deterministic_lb,
   @PNP.OS15AC0pCompressionLowerBoundCore.os15_theorem_3_7_majority_deterministic_lb,
   @PNP.OS15AC0pCompressionLowerBoundCore.os15_theorem_3_8_modQ_randomized_lb,
   @PNP.OS15AC0pCompressionLowerBoundCore.os15_theorem_3_8_majority_randomized_lb⟩

/-- **Pillar 4 (`os15_pillar4_upper_bound_oracle_and_tc0_contrast`):**
single-round pure-`AC⁰_d` upper bound (`Lemma 3.1`) and two-sided `Theorem 1.1`, `AC⁰_d[p]`-oracle
circuit compiler (`Proposition 5.1`) and `Corollary 1.2 / Corollary 5.3` fan-in / cut-width lower
bounds, and pure `MAJ ∘ MAJ` (`TC⁰_2`) `O(log n)`-bit interactive compression of `IP_n`
(`Proposition 6.1`) with its compression-vs-computation contrast. -/
theorem os15_pillar4_upper_bound_oracle_and_tc0_contrast :
    (type_of% @PNP.OS15PureAC0UpperBoundCore.os15_lemma_3_1_pure_ac0_upper_bound) ∧
    (type_of%
      @PNP.OS15PureAC0UpperBoundCore.os15_theorem_1_1_two_sided_majority_compression) ∧
    (type_of% @PNP.OS15OracleCircuitAndTC0ContrastCore.os15_prop_5_1_oracle_circuit_to_protocol) ∧
    (type_of%
      @PNP.OS15OracleCircuitAndTC0ContrastCore.os15_corollary_5_3_majority_oracle_fanin_lb) ∧
    (type_of% @PNP.OS15OracleCircuitAndTC0ContrastCore.os15_corollary_5_3_modQ_oracle_fanin_lb) ∧
    (type_of%
      @PNP.OS15OracleCircuitAndTC0ContrastCore.os15_corollary_5_3_layered_cut_width_lb) ∧
    (type_of% @PNP.OS15OracleCircuitAndTC0ContrastCore.ipWeightCompareRound0Circuit_spec) ∧
    (type_of% @PNP.OS15OracleCircuitAndTC0ContrastCore.ipWeightCompareRoundPosCircuit_spec) ∧
    (type_of% @PNP.OS15OracleCircuitAndTC0ContrastCore.ip2Word_ofFn_eq_innerProdCube) ∧
    (type_of% @PNP.OS15OracleCircuitAndTC0ContrastCore.os15_prop_6_1_maj_comp_maj_ip_compression) ∧
    (type_of%
      @PNP.OS15OracleCircuitAndTC0ContrastCore.os15_sec_6_compression_vs_computation_contrast) :=
  ⟨@PNP.OS15PureAC0UpperBoundCore.os15_lemma_3_1_pure_ac0_upper_bound,
   @PNP.OS15PureAC0UpperBoundCore.os15_theorem_1_1_two_sided_majority_compression,
   @PNP.OS15OracleCircuitAndTC0ContrastCore.os15_prop_5_1_oracle_circuit_to_protocol,
   @PNP.OS15OracleCircuitAndTC0ContrastCore.os15_corollary_5_3_majority_oracle_fanin_lb,
   @PNP.OS15OracleCircuitAndTC0ContrastCore.os15_corollary_5_3_modQ_oracle_fanin_lb,
   @PNP.OS15OracleCircuitAndTC0ContrastCore.os15_corollary_5_3_layered_cut_width_lb,
   @PNP.OS15OracleCircuitAndTC0ContrastCore.ipWeightCompareRound0Circuit_spec,
   @PNP.OS15OracleCircuitAndTC0ContrastCore.ipWeightCompareRoundPosCircuit_spec,
   @PNP.OS15OracleCircuitAndTC0ContrastCore.ip2Word_ofFn_eq_innerProdCube,
   @PNP.OS15OracleCircuitAndTC0ContrastCore.os15_prop_6_1_maj_comp_maj_ip_compression,
   @PNP.OS15OracleCircuitAndTC0ContrastCore.os15_sec_6_compression_vs_computation_contrast⟩

/-- **Flagship OS '15 Headline Theorem (`os15_flagship_majority_incompressibility_headline`):**
flat projection uniting the core theorems of Oliveira–Santhanam '15 across all four technical
modules: `Proposition 3.3` (`q ∈ {2, 3}`), `Proposition 3.4` (low-error `AC⁰_d[p]` probabilistic
polynomials), `Lemma 3.6` (exact & average-case Disjoint-OR `MOD_q` exponential leap), repaired
`Proposition 3.5`, zero-depth Bob-padding `Proposition 3.2`, deterministic `Theorem 1.1 / 3.7`
and randomized `Theorem 1.3 / 3.8` `Majority_N` incompressibility, two-sided `Theorem 1.1` with
`Lemma 3.1`, `Corollary 1.2 / 5.3` oracle fan-in lower bound, and `Proposition 6.1` `MAJ ∘ MAJ`
compression of `IP_n`. -/
theorem os15_flagship_majority_incompressibility_headline :
    (type_of% @PNP.OS15ProbPolyLowErrorCore.os15_prop_3_3_q_two_or_three) ∧
    (type_of% @PNP.OS15ProbPolyLowErrorCore.os15_prop_3_4_prob_poly) ∧
    (type_of% @PNP.OS15DisjointORModQLowerBoundCore.os15_lemma_3_6_exact) ∧
    (type_of% @PNP.OS15DisjointORModQLowerBoundCore.os15_lemma_3_6_avg_case) ∧
    (type_of% @PNP.OS15AC0pCompressionLowerBoundCore.os15_prop_3_5_repaired) ∧
    (type_of% @PNP.OS15AC0pCompressionLowerBoundCore.os15_prop_3_2_zero_depth_bob_padding) ∧
    (type_of% @PNP.OS15AC0pCompressionLowerBoundCore.os15_theorem_3_7_majority_deterministic_lb) ∧
    (type_of% @PNP.OS15AC0pCompressionLowerBoundCore.os15_theorem_3_8_majority_randomized_lb) ∧
    (type_of%
      @PNP.OS15PureAC0UpperBoundCore.os15_theorem_1_1_two_sided_majority_compression) ∧
    (type_of%
      @PNP.OS15OracleCircuitAndTC0ContrastCore.os15_corollary_5_3_majority_oracle_fanin_lb) ∧
    (type_of% @PNP.OS15OracleCircuitAndTC0ContrastCore.os15_prop_6_1_maj_comp_maj_ip_compression) :=
  ⟨@PNP.OS15ProbPolyLowErrorCore.os15_prop_3_3_q_two_or_three,
   @PNP.OS15ProbPolyLowErrorCore.os15_prop_3_4_prob_poly,
   @PNP.OS15DisjointORModQLowerBoundCore.os15_lemma_3_6_exact,
   @PNP.OS15DisjointORModQLowerBoundCore.os15_lemma_3_6_avg_case,
   @PNP.OS15AC0pCompressionLowerBoundCore.os15_prop_3_5_repaired,
   @PNP.OS15AC0pCompressionLowerBoundCore.os15_prop_3_2_zero_depth_bob_padding,
   @PNP.OS15AC0pCompressionLowerBoundCore.os15_theorem_3_7_majority_deterministic_lb,
   @PNP.OS15AC0pCompressionLowerBoundCore.os15_theorem_3_8_majority_randomized_lb,
   @PNP.OS15PureAC0UpperBoundCore.os15_theorem_1_1_two_sided_majority_compression,
   @PNP.OS15OracleCircuitAndTC0ContrastCore.os15_corollary_5_3_majority_oracle_fanin_lb,
   @PNP.OS15OracleCircuitAndTC0ContrastCore.os15_prop_6_1_maj_comp_maj_ip_compression⟩

/-- **Comparative `Smol93` / `RS17` / `TC⁰` / `CGJWX` Bridge
(`os15_vs_smol93_rs17_tc0_cgjwx_bridge`):**
pairs OS '15's interactive compression and oracle-circuit lower bounds directly alongside the
repository's upstream `AC⁰[p]` and `TC⁰` milestones:
1. `Smol93AC0pLinearAlgebraLBTheorem`: universal-field `Majority` and `𝔽_p` `MOD_q` degree bounds
   and polynomial-size `AC⁰[p]` lower bounds (`smol93_maj_not_in_poly_size_ac0p`,
   `smol93_modQ_not_in_poly_size_ac0p`);
2. `RS17ProbPolyFormulaCore`: probabilistic polynomial error amplification and `AC⁰[p]` formula
   approximations (`rs17_prob_poly_error_amp`, `rs17_ac0p_formula_prob_poly`);
3. `ThresholdAndNaturalProofsFrontier`: `PARITY ∈ TC⁰ \ AC⁰[3]`, depth-2 `MAJ ∘ LTF` exponential
   `IP_2` lower bound, and depth-3 linear-size `TC⁰` `IP_2` upper bound;
4. `CGJWXDepth4IPLowerBoundTheorem`: depth-4 `AC⁰ ∘ MOD₂` lower bound for `IP_n`
   (`cgjwx_thm3_depth4_ac0_mod2_ip_lb`);
5. `OS15OracleCircuitAndTC0ContrastCore`: `os15_sec_6_compression_vs_computation_contrast`. -/
theorem os15_vs_smol93_rs17_tc0_cgjwx_bridge :
    (type_of% @PNP.Smol93AC0pLinearAlgebraLBTheorem.smol93_maj_universal_field_approx_lb.{0}) ∧
    (type_of% @PNP.Smol93AC0pLinearAlgebraLBTheorem.smol93_mod_q_approx_lb_over_fp) ∧
    (type_of% @PNP.Smol93AC0pLinearAlgebraLBTheorem.ac0pDag_razborov_smolensky_approx) ∧
    (type_of% @PNP.Smol93AC0pLinearAlgebraLBTheorem.smol93_maj_not_in_poly_size_ac0p) ∧
    (type_of% @PNP.Smol93AC0pLinearAlgebraLBTheorem.smol93_modQ_not_in_poly_size_ac0p) ∧
    (type_of% @PNP.RS17ProbPolyFormulaCore.rs17_prob_poly_error_amp.{0}) ∧
    (type_of% @PNP.RS17ProbPolyFormulaCore.rs17_ac0p_formula_prob_poly) ∧
    (type_of% @PNP.ThresholdAndNaturalProofsFrontier.parity_separates_TC0_from_AC0_3) ∧
    (type_of% @PNP.ThresholdAndNaturalProofsFrontier.ip2_depth2_tc0_exp_lower_bound) ∧
    (type_of% @PNP.ThresholdAndNaturalProofsFrontier.ip2_in_TC0_depth3) ∧
    (type_of% @PNP.CGJWXDepth4IPLowerBoundTheorem.cgjwx_thm3_depth4_ac0_mod2_ip_lb) ∧
    (type_of%
      @PNP.OS15OracleCircuitAndTC0ContrastCore.os15_sec_6_compression_vs_computation_contrast) :=
  ⟨@PNP.Smol93AC0pLinearAlgebraLBTheorem.smol93_maj_universal_field_approx_lb.{0},
   @PNP.Smol93AC0pLinearAlgebraLBTheorem.smol93_mod_q_approx_lb_over_fp,
   @PNP.Smol93AC0pLinearAlgebraLBTheorem.ac0pDag_razborov_smolensky_approx,
   @PNP.Smol93AC0pLinearAlgebraLBTheorem.smol93_maj_not_in_poly_size_ac0p,
   @PNP.Smol93AC0pLinearAlgebraLBTheorem.smol93_modQ_not_in_poly_size_ac0p,
   @PNP.RS17ProbPolyFormulaCore.rs17_prob_poly_error_amp.{0},
   @PNP.RS17ProbPolyFormulaCore.rs17_ac0p_formula_prob_poly,
   @PNP.ThresholdAndNaturalProofsFrontier.parity_separates_TC0_from_AC0_3,
   @PNP.ThresholdAndNaturalProofsFrontier.ip2_depth2_tc0_exp_lower_bound,
   @PNP.ThresholdAndNaturalProofsFrontier.ip2_in_TC0_depth3,
   @PNP.CGJWXDepth4IPLowerBoundTheorem.cgjwx_thm3_depth4_ac0_mod2_ip_lb,
   @PNP.OS15OracleCircuitAndTC0ContrastCore.os15_sec_6_compression_vs_computation_contrast⟩

/-! ## Section 2: Peano-Free Four-Barrier Fence & Master Atlas Package -/

/-- **Peano-Free Four-Barrier Fence (`os15_four_barriers_peano_free`):**
couples the relativization and algebrization barriers, Razborov–Rudich natural proofs barrier,
Pich `VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumptions. -/
theorem os15_four_barriers_peano_free :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- Master **OS '15 `Majority` `AC⁰[p]`-Incompressibility Atlas** package uniting Pillars 1–4,
the flagship headline projection, the `Smol93`/`RS17`/`TC⁰`/`CGJWX` comparative bridge, and the
Peano-free four-barrier fence. -/
structure OS15MajorityIncompressibilityAtlasPackage : Prop where
  -- Pillar 1: Wallis tail, `r = 17` repair, `Proposition 3.3`, and `Proposition 3.4`.
  pillar1LowErrorProbPolyAndModQDeg : type_of% @os15_pillar1_low_error_prob_poly_and_modQ_deg
  -- Pillar 2: Disjoint-OR `𝔽_p`-sum leap (`Lemma 3.6`) and DAG composition utilities.
  pillar2DisjointORModQExpLeap : type_of% @os15_pillar2_disjoint_or_modQ_exp_leap
  -- Pillar 3: `Proposition 3.5`, `Proposition 3.2`, and `Theorems 3.7 / 3.8`.
  pillar3AC0pCompressionAndMajorityLB : type_of% @os15_pillar3_ac0p_compression_and_majority_lb
  -- Pillar 4: `Lemma 3.1`, `Proposition 5.1` / `Corollary 5.3`, and `Proposition 6.1`.
  pillar4UpperBoundOracleAndTC0Contrast : type_of% @os15_pillar4_upper_bound_oracle_and_tc0_contrast
  -- Flat flagship projection of the main OS '15 theorems across all four core modules.
  headline : type_of% @os15_flagship_majority_incompressibility_headline
  -- Side-by-side bridge with `Smol93`, `RS17`, `TC⁰`, and `CGJWX`.
  comparativeBridge : type_of% @os15_vs_smol93_rs17_tc0_cgjwx_bridge
  -- Peano-free four-barrier fence (relativization, algebrization, natural proofs, `VTC⁰`/`VNC¹`).
  fourBarriersPeanoFree : type_of% @os15_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`os15_peano_free_master_atlas`):**
constructive witness of `OS15MajorityIncompressibilityAtlasPackage` over standard Lean foundations
with zero Peano consistency assumptions. -/
theorem os15_peano_free_master_atlas : OS15MajorityIncompressibilityAtlasPackage where
  pillar1LowErrorProbPolyAndModQDeg := os15_pillar1_low_error_prob_poly_and_modQ_deg
  pillar2DisjointORModQExpLeap := os15_pillar2_disjoint_or_modQ_exp_leap
  pillar3AC0pCompressionAndMajorityLB := os15_pillar3_ac0p_compression_and_majority_lb
  pillar4UpperBoundOracleAndTC0Contrast := os15_pillar4_upper_bound_oracle_and_tc0_contrast
  headline := os15_flagship_majority_incompressibility_headline
  comparativeBridge := os15_vs_smol93_rs17_tc0_cgjwx_bridge
  fourBarriersPeanoFree := os15_four_barriers_peano_free

/-! ## Section 3: Concrete `decide` Errata & Parameter Witnesses + Isolated Peano Capstone -/

/-- Concrete `decide` arithmetic witnesses auditing the OS '15 errata repairs and explicit
exponent checkpoints:
1. `Appendix B Lemma 2.4` rounding boundary at `r = 17` (`16 < 17 < 64`, `t₀ = 2` satisfies
   `4 · 2² = 16 < 17 < 4 · 3²`) and Wallis `r = 4` check (`4 · 4 · 70² = 78400 ≥ 65536 = 16⁴`);
2. `Smol93` `2^{-(q - 2)}` padding-factor guard: `q ∈ {2, 3}` gives `2^(q - 2) ∈ {1, 2}`
   (`100 · 2^(2 - 2) = 100`, `100 · 2^(3 - 2) = 200`), while at `q = 10`, `2^9 = 512 > 220 = 20·11`;
3. Explicit polylog exponent constants across `Lemma 3.6`, `Theorem 3.7`, and `Theorem 3.8`:
   `os15Lemma36Const = 7`, `os15Thm37Const = 11`, `os15Thm38Const = 11`;
4. `Proposition 6.1` `3`-input strict-majority conjunction threshold check:
   `3 + 1 ≤ 2 · 2` (`true ∧ true ∧ false -> true`) and `¬ (3 + 1 ≤ 2 · 1)`
   (`true ∧ false ∧ false -> false`). -/
theorem os15_errata_and_parameter_decide_witnesses :
    (16 < 17 ∧ 17 < 64 ∧ 4 * 4 * 70 ^ 2 ≥ 16 ^ 4) ∧
    (2 ^ (2 - 2) = 1 ∧ 2 ^ (3 - 2) = 2 ∧ 2 ^ (10 - 1) = 512 ∧ 2 ^ (10 - 1) > 20 * 11) ∧
    (PNP.OS15DisjointORModQLowerBoundCore.os15Lemma36Const = 7 ∧
      PNP.OS15AC0pCompressionLowerBoundCore.os15Thm37Const = 11 ∧
      PNP.OS15AC0pCompressionLowerBoundCore.os15Thm38Const = 11) ∧
    (3 + 1 ≤ 2 * 2 ∧ ¬ (3 + 1 ≤ 2 * 1)) := by
  decide

/-- **Isolated Peano-Consistent Grand Barrier Capstone
(`os15_peano_consistent_grand_barrier_capstone`):**
the *sole* theorem across the OS '15 six-module suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with the repository's four-barrier and escape-route synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem os15_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @os15_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨@os15_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.OS15MajorityIncompressibilityAtlas
