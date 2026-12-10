/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AB23SpectralAdversaryAndPolyDegCore
import PNP.AB23TripartiteShiftFourierIsometryCore
import PNP.AB23QuantumQueryVsExactDegreeTheorem
import PNP.BBCMWQuantumQueryPolyCore
import PNP.ABKRT21ApproxDegQuarticAndReadOnceCore
import PNP.QuantumSpanProgramDualityCore
import PNP.ReichardtTwoReflectionsUpperBound
import PNP.BBCMWQuantumVsDetQueryTheorem
import PNP.ForrelationQuantumQueryCore
import PNP.ClockedAlternationCore
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# AB '23 Module 4: Quantum Query Complexity vs. Exact Polynomial Degree Synthesis Atlas

This zero-Mathlib synthesis atlas completes our four-module, zero-black-box formalization of
Andris Ambainis and Aleksandrs Belovs, *"An Exponential Separation Between Quantum Query Complexity
and the Polynomial Degree"*, *38th Computational Complexity Conference (CCC 2023)*, LIPIcs Vol. 264,
Art. 24, pp. 24:1–24:13 (`https://doi.org/10.4230/LIPIcs.CCC.2023.24`; journal version
*Computational Complexity* 34, 2025, `https://doi.org/10.1007/s00037-025-00277-4`), uniting
Modules 1–3 with the live query-complexity, span-program, and complexity-barrier corpus:

1. **Total-vs.-Partial Chasm, Span-Program Adversary, & Partial-Separation Bridges (`Section 1`):**
   - `ab23_vs_bbcmw_abkrt21_total_vs_partial_chasm`: contrasts total-function polynomial
     equivalence (`BBCMW` `deg_{1/3}(f) ≤ 2 Q_2(f)`, `D(f) ≤ deg(f)^4`, Huang's `deg(f) ≤ λ(f)^2`,
     Midrijānis's `D(f) ≤ bs(f) · deg(f)`, and `ABKRT '21` `deg(f) ≤ 9 deg̃_{1/3}(f)^2` /
     `D(f) ≤ 720 Q_2(f)^4`) against `AB '23`'s partial-function exponential separation
     (`deg(f̃) = O(log N)` vs `Q_{1/3}(f̃) = Ω((N / log N)^{1/3})`).
   - `ab23_vs_span_program_adversary_bridge`: connects our self-contained Høyer–Lee–Špalek spectral
     negative-weight adversary lower bound directly on `QueryAlgorithm` (both `phaseOracle` and
     `xorOracle`, with zero-loss Boolean bit-mask sign conjugation) to
     `QuantumSpanProgramDualityCore` (weak duality, `ADV^± ≤ n`, span-program equivalence) and
     `ReichardtTwoReflectionsUpperBound` (`Q(f) = O(wsize)`).
   - `ab23_vs_dj_and_forrelation_partial_separations`: places `AB '23`'s exact-degree vs. quantum
     query chasm alongside the Deutsch–Jozsa (`1` vs `m + 1`) and Forrelation (`1` quantum query vs
     classical lower bound) partial-function separations.
2. **Kernel `decide` Checkpoints & Complete Structural Pillar Audit (`Section 2`):**
   - `ab23_decide_arithmetic_witnesses`: pure kernel-checked `decide` verification of all rational
     square bounds (`2829^2 > 8 · 1000^2`, `3 · 58^2 > 100^2`, `1415^2 > 2 · 1000^2`,
     `57 · 17 · 600 > 4 · 1415 · 100`) and parameter thresholds (`2^12 = 4096 ≥ 32`, `2 ≤ 36^12`).
   - `ab23_all_structural_pillars_audit`: bundles every major theorem across Modules 1–3.
3. **Peano-Free Master Package, Clocked Type-0 Bridge, & Four-Barrier Fence (`Section 3`):**
   - `ab23_clocked_type0_and_four_barriers_peano_free`, `AB23QuantumQueryExactDegreePackage`, and
     `ab23_peano_free_master_atlas` over standard Lean foundations with zero Peano assumptions.
4. **Strictly Isolated Peano-Consistent Grand Barrier Capstone (`Section 4`):**
   - `ab23_peano_consistent_grand_barrier_capstone` is the **sole** declaration across all four
     AB '23 modules carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.QuantumQueryExactDegreeSeparationAB23Atlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

open PNP.BBCMWQuantumQueryPolyCore
  (exactDeg_le_two_mul_of_exact approxDeg_le_two_mul_of_boundedError)
open PNP.ABKRT21ApproxDegQuarticAndReadOnceCore
  (huang_exactDeg_le_spectralSens_sq midrijanis_hasDTDepth_bs_mul_exactDeg
   abkrt21_thm4_deg_le_9_approxDeg_sq abkrt21_quartic_det_vs_q2)
open PNP.QuantumSpanProgramDualityCore
  (exists_span_iff_exists_dual AdvLowerBound)
open PNP.ReichardtTwoReflectionsUpperBound
  (reflection_algorithm_correct reflection_algorithm_query_bound query_algorithm_of_dual)
open PNP.BBCMWQuantumVsDetQueryTheorem
  (hasDTDepth_exactDeg_four hasDTDepth_approxDeg_six dj_separation)
open PNP.ForrelationQuantumQueryCore
  (quantum_forrelation_separation)
open PNP.AB23SpectralAdversaryAndPolyDegCore
open PNP.AB23TripartiteShiftFourierIsometryCore
open PNP.AB23QuantumQueryVsExactDegreeTheorem

/-! ## Section 1: Total-vs.-Partial Chasm, Span-Program Adversary, & Partial-Separation Bridges -/

section ComparativeBridges

/-- **Total-Function Polynomial Equivalence vs. `AB '23` Partial-Function Exponential Chasm:**
contrasts total-function polynomial bounds (`BBCMW`, Huang, Midrijānis, and `ABKRT '21`:
`deg ≤ 9 · deg̃_{1/3}^2`, `D ≤ 720 · Q_2^4`) with `AB '23`'s unconditional partial-function
separations (`Theorem 1`: alphabet `deg ≤ 9` vs `Q_{1/3} > n^{1/3} / 600`; `Corollary 2`:
Boolean `deg < 108 · log₂ N` vs `Q_{1/3} > (N / (36 · log₂ N))^{1/3} / 600`). -/
theorem ab23_vs_bbcmw_abkrt21_total_vs_partial_chasm :
    (type_of% @exactDeg_le_two_mul_of_exact) ∧
    (type_of% @approxDeg_le_two_mul_of_boundedError) ∧
    (type_of% @hasDTDepth_exactDeg_four) ∧
    (type_of% @hasDTDepth_approxDeg_six) ∧
    (type_of% @huang_exactDeg_le_spectralSens_sq) ∧
    (type_of% @midrijanis_hasDTDepth_bs_mul_exactDeg) ∧
    (type_of% @abkrt21_thm4_deg_le_9_approxDeg_sq) ∧
    (type_of% @abkrt21_quartic_det_vs_q2) ∧
    (type_of% @ab23_thm1_alphabet_deg9_vs_quantum_n_cuberoot) ∧
    (type_of% @ab23_cor2_boolean_exponential_deg_vs_quantum_query_sep) ∧
    (type_of% @ab23_cor2_unbounded_family) :=
  ⟨@exactDeg_le_two_mul_of_exact,
   @approxDeg_le_two_mul_of_boundedError,
   @hasDTDepth_exactDeg_four,
   @hasDTDepth_approxDeg_six,
   @huang_exactDeg_le_spectralSens_sq,
   @midrijanis_hasDTDepth_bs_mul_exactDeg,
   @abkrt21_thm4_deg_le_9_approxDeg_sq,
   @abkrt21_quartic_det_vs_q2,
   @ab23_thm1_alphabet_deg9_vs_quantum_n_cuberoot,
   @ab23_cor2_boolean_exponential_deg_vs_quantum_query_sep,
   @ab23_cor2_unbounded_family⟩

/-- **Spectral Negative-Weight Adversary Lower Bound vs. Span-Program Upper Bound Bridge:**
couples our self-contained Høyer–Lee–Špalek lower bound directly on
`PNP.BBCMWQuantumQueryPolyCore.QueryAlgorithm` (`hls07_spectral_adversary_query_lb`,
`hls07_alpha_spectral_adversary_lb`, `quadBound_of_opNormQuad_le`,
`opNormQuad_delta_le_two_mul`, `opNormQuad_boolBit_le_symbol`) with Reichardt's span-program /
dual-adversary equivalence (`exists_span_iff_exists_dual`, `AdvLowerBound.le_of_dual`,
`AdvLowerBound.le_card`) and two-reflections quantum upper bound
(`reflection_algorithm_correct`, `reflection_algorithm_query_bound`,
`query_algorithm_of_dual`). -/
theorem ab23_vs_span_program_adversary_bridge :
    (type_of% @quadBound_of_opNormQuad_le.{0}) ∧
    (type_of% @opNormQuad_delta_le_two_mul.{0, 0, 0}) ∧
    (type_of% @opNormQuad_boolBit_le_symbol.{0, 0, 0}) ∧
    (type_of% @hls07_alpha_spectral_adversary_lb.{0, 0}) ∧
    (type_of% @hls07_spectral_adversary_query_lb.{0}) ∧
    (type_of% @exists_span_iff_exists_dual.{0}) ∧
    (type_of% @AdvLowerBound.le_of_dual.{0, 0, 0}) ∧
    (type_of% @AdvLowerBound.le_card.{0}) ∧
    (type_of% @reflection_algorithm_correct.{0, 0, 0, 0}) ∧
    (type_of% @reflection_algorithm_query_bound.{0, 0, 0, 0}) ∧
    (type_of% @query_algorithm_of_dual.{0, 0}) :=
  ⟨@quadBound_of_opNormQuad_le.{0},
   @opNormQuad_delta_le_two_mul.{0, 0, 0},
   @opNormQuad_boolBit_le_symbol.{0, 0, 0},
   @hls07_alpha_spectral_adversary_lb.{0, 0},
   @hls07_spectral_adversary_query_lb.{0},
   @exists_span_iff_exists_dual.{0},
   @AdvLowerBound.le_of_dual.{0, 0, 0},
   @AdvLowerBound.le_card.{0},
   @reflection_algorithm_correct.{0, 0, 0, 0},
   @reflection_algorithm_query_bound.{0, 0, 0, 0},
   @query_algorithm_of_dual.{0, 0}⟩

/-- **Partial-Function Quantum Query Separations Bridge:**
unites three orthogonal partial-function separations in the corpus: Deutsch–Jozsa (`Q_E = 1` vs
`D = m + 1`), Forrelation (`1` quantum query distinguishing `forrPMF` from uniform), and `AB '23`
(exact degree `O(log N)` vs bounded-error quantum query complexity `Ω((N / log N)^{1/3})`). -/
theorem ab23_vs_dj_and_forrelation_partial_separations :
    (type_of% @dj_separation) ∧
    (type_of% @quantum_forrelation_separation) ∧
    (type_of% @tripartiteShift_quantum_query_lb.{0}) ∧
    (type_of% @ab23_cor2_boolean_exponential_deg_vs_quantum_query_sep) :=
  ⟨@dj_separation,
   @quantum_forrelation_separation,
   @tripartiteShift_quantum_query_lb.{0},
   @ab23_cor2_boolean_exponential_deg_vs_quantum_query_sep⟩

end ComparativeBridges

/-! ## Section 2: Kernel `decide` Checkpoints & Complete Structural Pillar Audit -/

section DecideAndStructuralAudit

/-- Kernel-checked `decide` checkpoints verifying all finite integer and rational-square
thresholds used in the `AB '23` separation:
1. `n = 2` boundary for `Theorem 1`: `2 ^ 12 = 4096`, `4 * 2 ^ 3 = 32`, and `32 ≤ 4096`;
2. `n = 1` vacuous boundary for `Proposition 5`: `1 ^ 3 < 4 * 1`;
3. Exact rational-square certificates backing `> 1 / 600` (`ab23_rational_constant_gt`):
   - `8 * 1000 ^ 2 < 9 * 943 ^ 2` (`2 √(2 / 9) < 943 / 1000`, so `1 - 2 √(2 / 9) > 57 / 1000`),
   - `100 ^ 2 < 3 * 58 ^ 2` (`1 / √3 < 58 / 100`, so `3 / 4 - 1 / √3 > 17 / 100`),
   - `2 * 1000 ^ 2 < 1415 ^ 2` (`√2 < 1415 / 1000`),
   - `4 * 1415 * 100 < 57 * 17 * 600` (`(57 / 1000) · (17 / 100) / (4 · 1415 / 1000) > 1 / 600`);
4. Logarithmic alphabet bound for all `n ≥ 2`: `2 ≤ 36 ^ 12` (`2^ℓ < 2 n^12 ≤ (36 n)^12 ≤ N^12`). -/
theorem ab23_decide_arithmetic_witnesses :
    (2 ^ 12 = 4096 ∧ 4 * 2 ^ 3 = 32 ∧ 32 ≤ 4096) ∧
    (1 ^ 3 < 4 * 1) ∧
    (8 * 1000 ^ 2 < 9 * 943 ^ 2 ∧ 100 ^ 2 < 3 * 58 ^ 2 ∧
      2 * 1000 ^ 2 < 1415 ^ 2 ∧ 4 * 1415 * 100 < 57 * 17 * 600) ∧
    (2 ≤ 36 ^ 12) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Unified structural audit theorem bundling every major analytic and algebraic pillar across
Modules 1–3: partial/alphabet degree multiplication, block-pinching, zero-loss Boolean bit-mask
sign conjugation, self-contained HLS07 lower bound on `QueryAlgorithm`, `Proposition 5`,
`Theorem 6`, `Claim 9`, pure-real Gram isometries `Claims 10–11`, `Claim 12`, `Claim 13`,
uniform test-vector lower bound, rational constant `> 1 / 600`, `Theorem 8`, `Theorem 1`, and
`Corollary 2`. -/
theorem ab23_all_structural_pillars_audit :
    (type_of% @partialExactDegLe_decodeAssign.{0}) ∧
    (type_of% @opNormQuad_delta_le_two_mul.{0, 0, 0}) ∧
    (type_of% @opNormQuad_boolBit_le_symbol.{0, 0, 0}) ∧
    (type_of% @hls07_spectral_adversary_query_lb.{0}) ∧
    (type_of% @exists_good_rhs_lt_four_mul_n) ∧
    (type_of% @thresholdSat_exactDeg_le_nine) ∧
    (type_of% @card_neg_ge_three_quarters) ∧
    (type_of% @card_pos_mu_ge_three_quarters) ∧
    (type_of% @card_pos_ge_three_quarters) ∧
    (type_of% @psiTriple_gram_eq) ∧
    (type_of% @psiMu_gram_eq) ∧
    (type_of% @opNormQuad_matG_le) ∧
    (type_of% @matG_delta_eq_partialAlpha) ∧
    (type_of% @sum_sq_ab23Alpha_empty) ∧
    (type_of% @sum_sq_partial_alpha_le_two) ∧
    (type_of% @advMat_delta_opNormQuad_le) ∧
    (type_of% @advMat_opNormQuad_ge) ∧
    (type_of% @ab23_rational_constant_gt) ∧
    (type_of% @tripartiteShift_quantum_query_lb.{0}) ∧
    (type_of% @ab23_thm1_alphabet_deg9_vs_quantum_n_cuberoot) ∧
    (type_of% @ab23_cor2_boolean_exponential_deg_vs_quantum_query_sep) :=
  ⟨@partialExactDegLe_decodeAssign.{0},
   @opNormQuad_delta_le_two_mul.{0, 0, 0},
   @opNormQuad_boolBit_le_symbol.{0, 0, 0},
   @hls07_spectral_adversary_query_lb.{0},
   @exists_good_rhs_lt_four_mul_n,
   @thresholdSat_exactDeg_le_nine,
   @card_neg_ge_three_quarters,
   @card_pos_mu_ge_three_quarters,
   @card_pos_ge_three_quarters,
   @psiTriple_gram_eq,
   @psiMu_gram_eq,
   @opNormQuad_matG_le,
   @matG_delta_eq_partialAlpha,
   @sum_sq_ab23Alpha_empty,
   @sum_sq_partial_alpha_le_two,
   @advMat_delta_opNormQuad_le,
   @advMat_opNormQuad_ge,
   ab23_rational_constant_gt,
   @tripartiteShift_quantum_query_lb.{0},
   @ab23_thm1_alphabet_deg9_vs_quantum_n_cuberoot,
   @ab23_cor2_boolean_exponential_deg_vs_quantum_query_sep⟩

end DecideAndStructuralAudit

/-! ## Section 3: Peano-Free Clocked Type-0 & Four-Barrier Fence and Master `AB '23` Package -/

section PeanoFreeAtlas

/-- **Peano-Free Clocked Type-0 & Four-Barrier Fence (`ab23_clocked_type0_and_four_barriers_peano_free`):**
couples the clocked `BinaryMachine` polynomial-time equivalence (`corePolyTimeFn_iff_bmPolyTimeFn`),
the relativization and algebrization barriers, Razborov–Rudich natural proofs barrier, Pich
`VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumptions. -/
theorem ab23_clocked_type0_and_four_barriers_peano_free :
    (type_of% @PNP.ClockedAlternationCore.bmBoundedRun_eq_boundedRun) ∧
    (type_of% @PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn) ∧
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
  ⟨@PNP.ClockedAlternationCore.bmBoundedRun_eq_boundedRun,
   @PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- Master **AB '23 Exponential Separation Between Exact Polynomial Degree and Quantum Query
Complexity** package uniting all core theorems across Modules 1–4, total-vs.-partial and
span-program comparative bridges, kernel `decide` witnesses, and the Peano-free four-barrier
fence. -/
structure AB23QuantumQueryExactDegreePackage : Prop where
  -- Module 1: Partial/alphabet degree, binary encoding, spectral norm, block-pinching, HLS07.
  partialExactDegSomeIff : type_of% @partialExactDegLe_some_iff
  partialExactDegOfExactAlg : type_of% @partialExactDegLe_of_exact_queryAlg.{0}
  binaryEncodingDegMul : type_of% @partialExactDegLe_decodeAssign.{0}
  blockPinchingBound : type_of% @opNormQuad_delta_le_two_mul.{0, 0, 0}
  boolBitSignConjBound : type_of% @opNormQuad_boolBit_le_symbol.{0, 0, 0}
  quadBoundBridge : type_of% @quadBound_of_opNormQuad_le.{0}
  hls07AlphaLb : type_of% @hls07_alpha_spectral_adversary_lb.{0, 0}
  hls07QueryAlgLb : type_of% @hls07_spectral_adversary_query_lb.{0}
  -- Module 2: Proposition 5, Theorem 6, Claim 9, pure-real Gram isometries Claims 10–12.
  prop5GoodRhs : type_of% @exists_good_rhs_lt_four_mul_n
  thm6ExactDegNine : type_of% @thresholdSat_exactDeg_le_nine
  thm6BoolExactDegNineMul : type_of% @thresholdSat_bool_exactDeg_le_nine_mul
  claim9NegDensity : type_of% @card_neg_ge_three_quarters
  claim9PosMuDensity : type_of% @card_pos_mu_ge_three_quarters
  claim9PosDensity : type_of% @card_pos_ge_three_quarters
  claim10TripleGram : type_of% @psiTriple_gram_eq
  claim11MuGram : type_of% @psiMu_gram_eq
  claim12MatGNorm : type_of% @opNormQuad_matG_le
  claim12MatGDelta : type_of% @matG_delta_eq_partialAlpha
  -- Module 3: Claim 13, adversary bounds, Theorem 8, Theorem 1, Corollary 2.
  claim13NormEmpty : type_of% @sum_sq_ab23Alpha_empty
  claim13PartialLeTwo : type_of% @sum_sq_partial_alpha_le_two
  advMatDeltaBound : type_of% @advMat_delta_opNormQuad_le
  advMatNormLowerBound : type_of% @advMat_opNormQuad_ge
  rationalConstantGt : type_of% @ab23_rational_constant_gt
  thm8TripartiteShiftLb : type_of% @tripartiteShift_quantum_query_lb.{0}
  thm1AlphabetSeparation : type_of% @ab23_thm1_alphabet_deg9_vs_quantum_n_cuberoot
  encodedZeroLossLb : type_of% @encodedTripartiteShift_queryAlg_lb.{0}
  cor2BooleanSeparation : type_of% @ab23_cor2_boolean_exponential_deg_vs_quantum_query_sep
  cor2UnboundedFamily : type_of% @ab23_cor2_unbounded_family
  -- Module 4: Comparative bridges, kernel witnesses, pillar audit, Peano-free fence.
  totalVsPartialChasm : type_of% @ab23_vs_bbcmw_abkrt21_total_vs_partial_chasm
  spanProgramAdversaryBridge : type_of% @ab23_vs_span_program_adversary_bridge
  djForrelationBridge : type_of% @ab23_vs_dj_and_forrelation_partial_separations
  decideArithmeticWitnesses : type_of% @ab23_decide_arithmetic_witnesses
  allStructuralPillarsAudit : type_of% @ab23_all_structural_pillars_audit
  clockedAndFourBarriersPeanoFree : type_of% @ab23_clocked_type0_and_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`ab23_peano_free_master_atlas`):**
verified inhabitant of `AB23QuantumQueryExactDegreePackage` over standard Lean foundations with
zero Peano consistency assumptions. -/
theorem ab23_peano_free_master_atlas : AB23QuantumQueryExactDegreePackage where
  partialExactDegSomeIff := @partialExactDegLe_some_iff
  partialExactDegOfExactAlg := @partialExactDegLe_of_exact_queryAlg.{0}
  binaryEncodingDegMul := @partialExactDegLe_decodeAssign.{0}
  blockPinchingBound := @opNormQuad_delta_le_two_mul.{0, 0, 0}
  boolBitSignConjBound := @opNormQuad_boolBit_le_symbol.{0, 0, 0}
  quadBoundBridge := @quadBound_of_opNormQuad_le.{0}
  hls07AlphaLb := @hls07_alpha_spectral_adversary_lb.{0, 0}
  hls07QueryAlgLb := @hls07_spectral_adversary_query_lb.{0}
  prop5GoodRhs := @exists_good_rhs_lt_four_mul_n
  thm6ExactDegNine := @thresholdSat_exactDeg_le_nine
  thm6BoolExactDegNineMul := @thresholdSat_bool_exactDeg_le_nine_mul
  claim9NegDensity := @card_neg_ge_three_quarters
  claim9PosMuDensity := @card_pos_mu_ge_three_quarters
  claim9PosDensity := @card_pos_ge_three_quarters
  claim10TripleGram := @psiTriple_gram_eq
  claim11MuGram := @psiMu_gram_eq
  claim12MatGNorm := @opNormQuad_matG_le
  claim12MatGDelta := @matG_delta_eq_partialAlpha
  claim13NormEmpty := @sum_sq_ab23Alpha_empty
  claim13PartialLeTwo := @sum_sq_partial_alpha_le_two
  advMatDeltaBound := @advMat_delta_opNormQuad_le
  advMatNormLowerBound := @advMat_opNormQuad_ge
  rationalConstantGt := ab23_rational_constant_gt
  thm8TripartiteShiftLb := @tripartiteShift_quantum_query_lb.{0}
  thm1AlphabetSeparation := @ab23_thm1_alphabet_deg9_vs_quantum_n_cuberoot
  encodedZeroLossLb := @encodedTripartiteShift_queryAlg_lb.{0}
  cor2BooleanSeparation := @ab23_cor2_boolean_exponential_deg_vs_quantum_query_sep
  cor2UnboundedFamily := @ab23_cor2_unbounded_family
  totalVsPartialChasm := ab23_vs_bbcmw_abkrt21_total_vs_partial_chasm
  spanProgramAdversaryBridge := ab23_vs_span_program_adversary_bridge
  djForrelationBridge := ab23_vs_dj_and_forrelation_partial_separations
  decideArithmeticWitnesses := ab23_decide_arithmetic_witnesses
  allStructuralPillarsAudit := ab23_all_structural_pillars_audit
  clockedAndFourBarriersPeanoFree := ab23_clocked_type0_and_four_barriers_peano_free

end PeanoFreeAtlas

/-! ## Section 4: Strictly Isolated Peano-Consistent Grand Barrier Capstone -/

/-- **Strictly Isolated Peano Capstone (`ab23_peano_consistent_grand_barrier_capstone`):**
the **sole** declaration across all four AB '23 modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem ab23_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    AB23QuantumQueryExactDegreePackage ∧
      (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨ab23_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.QuantumQueryExactDegreeSeparationAB23Atlas
