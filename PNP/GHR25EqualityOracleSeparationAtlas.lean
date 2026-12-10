/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebrizationBarrier
import PNP.CHHS23Gamma2AndEqOracleSeparationTheorem
import PNP.CHHS23PointLineCRTProtocolCore
import PNP.CommComplexityClassesBFS86Atlas
import PNP.CommunicationComplexityClassesCore
import PNP.CommunicationLandscapeGPWAtlas
import PNP.GHR25BlockyCoverNDEqAndHDkTheorem
import PNP.GHR25Gamma2AndFourierSeparationTheorem
import PNP.GHR25RankOneEqualityCore
import PNP.GrandBarrierSynthesis
import PNP.HadamardSchurGamma2ApproxDegCore
import PNP.LogRankSignRankAndPartitionBarriersAtlas
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.XORCommFourierSparsityCore

/-!
# Equality Is Far Weaker Than Constant-Cost Communication (`GHR '25`) Separation Atlas

Capstone synthesis of Mika Göös, Nathaniel Harms, and Artur Riazanov, *Equality Is Far Weaker Than
Constant-Cost Communication*, *APPROX/RANDOM 2025*, LIPIcs Vol. 353, pp. 58:1–58:14,
`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2025.58`, together with the inlined and repaired
reduction from `k`-Hamming Distance queries to Equality queries of Yuting Fang, Lianna
Hambardzumyan, Nathaniel Harms, and Pooya Hatami, *No Complete Problem for Constant-Cost Randomized
Communication*, *56th ACM STOC* / `arXiv:2404.00812`, `https://doi.org/10.48550/arXiv.2404.00812`:

1. **Pillar 1 — `RankOne_n` `𝔽₂`-Rank Core, `BPP₀^{cc}` Upper Bound, & `D^{Eq} ≤ 2n`
   (`PNP.GHR25RankOneEqualityCore`):**
   - Formalizes `rankOneBool n`, `rankOneComm n := xorLift (rankOneBool n)`, the exact rank-`≤ 1`
     count `R_n = (2^n - 1)^2 + 1` (`card_rankOneBool_eq`), constant-depth `32` one-sided-error
     randomized parity decision trees / `64`-bit `coRP₀^{cc}` and `BPP₀^{cc}` protocols (`Theorem 6`),
     and deterministic Equality-oracle depth `2n` (`Proposition 7`).
2. **Pillar 2 — `γ₂(RankOne_n) = 2^{Ω(n)}`, `BPP₀^{cc} ⊈ P^{Eq}`, & Spectral-Norm/PDT Separations
   (`PNP.GHR25Gamma2AndFourierSeparationTheorem`):**
   - Proves the SVD-free spectral trace bound `‖M‖_F^6 ≤ N^2 · tr((Mᵀ M)^2) · γ₂(M)^2`
     (`Lemma 8`), fourth-moment triple counting `γ₂(RankOne_n)^2 ≥ (9 / 320) · (4 / 3)^n` for
     `n ≥ 3` (`Theorem 9`), `D^{Eq}(RankOne_n) = Θ(n)` and `rankOneFamily ∉ P^{Eq}` (`Theorem 4`),
     plus exponential gaps for approximate vs. exact Fourier `L₁` norm (`Corollary 18`) and
     deterministic vs. randomized parity decision tree leaves (`Corollary 19`).
3. **Pillar 3 — Blocky Covers, `BPP₀^{cc} ⊈ NP^{Eq}`, & Patched `FHHH '24 Prop 4.1` (`P^{HD_k}`)
   (`PNP.GHR25BlockyCoverNDEqAndHDkTheorem`):**
   - Proves `Proposition 24` fractional/integral blocky cover closure and pure-`ℚ` Bernoulli
     derandomization (`Claim 25–28`), `Lemma 11` (`NDEq` to `bc`), `Theorem 12`
     (`bc(RankOne_n) > 2^{n / 200}` at `n ≥ 70` and `rankOneFamily ∉ NP^{Eq}`), inlined repaired
     `FHHH '24 Proposition 4.1` (`D^{Eq}(Q) ≤ O(k log log(|X| + |Y|))`), `Remark 15`, and
     `Corollary 5` (`D^{HD_k}(RankOne_n) = Ω(n / (k log n))` and `rankOneFamily ∉ P^{HD_k}`).
4. **Published Cross-Module Bridges, Peano-Free Four-Barrier Fence, & Concrete Witnesses
   (`Sections 2–3`):**
   - Bridges `GHR '25` directly to `CHHS '23` (`https://doi.org/10.4230/LIPIcs.CCC.2023.1`),
     `CLV '19` (`https://doi.org/10.4230/LIPIcs.CCC.2019.14`), the Babai–Frankl–Simon communication
     taxonomy, the Göös–Pitassi–Watson communication landscape, log-rank/sign-rank/partition
     barriers, and `ABKRT '21` spectral-sensitivity vs. approximate-degree theorems.
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final
     `ghr25_peano_consistent_grand_barrier_capstone`.

## References

- Mika Göös, Nathaniel Harms, and Artur Riazanov (2025), *Equality Is Far Weaker Than
  Constant-Cost Communication*, *APPROX/RANDOM 2025*, LIPIcs Vol. 353, pp. 58:1–58:14,
  `https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2025.58`.
- Yuting Fang, Lianna Hambardzumyan, Nathaniel Harms, and Pooya Hatami (2024), *No Complete
  Problem for Constant-Cost Randomized Communication*, *56th ACM STOC* / `arXiv:2404.00812`,
  `https://doi.org/10.48550/arXiv.2404.00812`.
- Tsun-Ming Cheung, Hamed Hatami, Kaave Hosseini, and Morgan Shirley (2023), *Separation of the
  Factorization Norm and Randomized Communication Complexity*, *38th CCC*, LIPIcs Vol. 264,
  pp. 1:1–1:16, `https://doi.org/10.4230/LIPIcs.CCC.2023.1`.
- Arkadev Chattopadhyay, Shachar Lovett, and Marc Vinyals (2019), *Equality alone does not simulate
  randomness*, *34th CCC*, LIPIcs Vol. 137, pp. 14:1–14:11,
  `https://doi.org/10.4230/LIPIcs.CCC.2019.14`.
-/

set_option autoImplicit false

namespace PNP.GHR25EqualityOracleSeparationAtlas

open PNP.CHHS23PointLineCRTProtocolCore (boolMat HasDeqCost)
open PNP.CommunicationComplexityClassesCore (CommFamily)
open PNP.HadamardSchurGamma2ApproxDegCore (gamma2Norm)
open PNP.FiniteSearch (Assignment)
open PNP.XORCommFourierSparsityCore (ParityDT boolZeroOne)
open PNP.GHR25RankOneEqualityCore
open PNP.GHR25Gamma2AndFourierSeparationTheorem
open PNP.GHR25BlockyCoverNDEqAndHDkTheorem

/-! ## Section 1: Pillars 1–3, Flagship Separation Headline, & Published Bridges -/

/-- **Pillar 1 (`ghr25_pillar1_rankOne_and_protocols`):**
Bundles `RankOne_n` definitions, exact `𝔽₂`-rank characterization, cardinality
`R_n = (2^n - 1)^2 + 1`, Frobenius norm `2^{n^2} · R_n`, constant-cost one-sided randomized PDT
and `coRP₀^{cc}` / `BPP₀^{cc}` protocols (`Theorem 6`), `Proposition 7` (`D^{Eq}(RankOne_n) ≤ 2n`),
and inclusion hierarchy embeddings. -/
theorem ghr25_pillar1_rankOne_and_protocols :
    (type_of% @isRankOneBoolMat_iff_rank_le_one) ∧
    (type_of% @isRankOneBoolMat_iff_rows_eq) ∧
    (type_of% @rankOneBool_eq_true_iff_rank) ∧
    (type_of% @rankOneComm_eq_true_iff_rank) ∧
    (type_of% @card_rankOneBool_eq) ∧
    (type_of% @frobNormSq_rankOneComm) ∧
    (type_of% @rankOneBool_hasCoRPPDT_32_eps) ∧
    (type_of% @hasCoRPCost_rankOne_le_64) ∧
    (type_of% @hasBPPCost_rankOne_le_64) ∧
    (type_of% @hasBPPCost_rankOne_eps) ∧
    (type_of% @hasDeqCost_rankOne_le_two_n) ∧
    (type_of% @inCoRP0cc_to_inBPP0cc) ∧
    (type_of% @inBPP0cc_to_inBPPcc) ∧
    (type_of% @inPEqcc_to_inNPEqcc) ∧
    (type_of% @rankOneFamily_in_coRP0cc) ∧
    (type_of% @rankOneFamily_in_BPP0cc) :=
  ⟨@isRankOneBoolMat_iff_rank_le_one,
   @isRankOneBoolMat_iff_rows_eq,
   @rankOneBool_eq_true_iff_rank,
   @rankOneComm_eq_true_iff_rank,
   @card_rankOneBool_eq,
   @frobNormSq_rankOneComm,
   @rankOneBool_hasCoRPPDT_32_eps,
   @hasCoRPCost_rankOne_le_64,
   @hasBPPCost_rankOne_le_64,
   @hasBPPCost_rankOne_eps,
   @hasDeqCost_rankOne_le_two_n,
   @inCoRP0cc_to_inBPP0cc,
   @inBPP0cc_to_inBPPcc,
   @inPEqcc_to_inNPEqcc,
   @rankOneFamily_in_coRP0cc,
   @rankOneFamily_in_BPP0cc⟩

/-- **Pillar 2 (`ghr25_pillar2_gamma2_and_fourier_separations`):**
Bundles `Lemma 8` SVD-free trace lower bound, `Theorem 9` (`γ₂(RankOne_n)^2 ≥ 9/320 · (4/3)^n`
and strict `1 < γ₂(RankOne_n)` for `n ≥ 10`), `Theorem 4` (`D^{Eq}(RankOne_n) = Θ(n)` and
`BPP₀^{cc} ⊈ P^{Eq}`), `ε`-parameterized `BPP` approximation, and `Corollaries 18–19`. -/
theorem ghr25_pillar2_gamma2_and_fourier_separations :
    (type_of% (@lemma8_gamma2_sq_lower.{0})) ∧
    (type_of% (@lemma8_gamma2_lower.{0})) ∧
    (type_of% @thm9_gamma2_rankOne_sq_ge) ∧
    (type_of% @thm9_gamma2_rankOne_gt_one) ∧
    (type_of% @thm4_deq_rankOne_linear_lb) ∧
    (type_of% @rankOneFamily_not_in_PEqcc) ∧
    (type_of% @thm4_bpp0_not_subset_peq) ∧
    (type_of% @thm4_rankOne_exact_theta) ∧
    (type_of% @hasBPPCost_approxGamma2Norm_le_eps) ∧
    (type_of% @gamma2Norm_xorMatrix_le_fourierL1) ∧
    (type_of% @fourierL1_xorAvg_le_gamma2Norm) ∧
    (type_of% @cor18_rankOne_approx_vs_exact_fourierL1) ∧
    (type_of% @fourierL1_affineCell_le_one) ∧
    (type_of% @cor19_rankOne_pdt_size_exp_lb) :=
  ⟨@lemma8_gamma2_sq_lower.{0},
   @lemma8_gamma2_lower.{0},
   @thm9_gamma2_rankOne_sq_ge,
   @thm9_gamma2_rankOne_gt_one,
   @thm4_deq_rankOne_linear_lb,
   @rankOneFamily_not_in_PEqcc,
   @thm4_bpp0_not_subset_peq,
   @thm4_rankOne_exact_theta,
   @hasBPPCost_approxGamma2Norm_le_eps,
   @gamma2Norm_xorMatrix_le_fourierL1,
   @fourierL1_xorAvg_le_gamma2Norm,
   @cor18_rankOne_approx_vs_exact_fourierL1,
   @fourierL1_affineCell_le_one,
   @cor19_rankOne_pdt_size_exp_lb⟩

/-- **Pillar 3 (`ghr25_pillar3_blocky_ndeq_and_hdk`):**
Bundles blocky matrix algebra, `Proposition 24` (`Claim 25–28`), `Lemma 11`, `Theorem 12`
(`Claim 13–14`, `bc(RankOne_n) > 2^{n/200}` at `n ≥ 70`, `NDEq(RankOne_n) = Ω(n)`, and
`BPP₀^{cc} ⊈ NP^{Eq}`), inlined patched `FHHH '24 Lemma 4.3 / Prop 4.4 / Prop 4.1`,
`Remark 15`, and `Corollary 5` (`D^{HD_k}(RankOne_n) = Ω(n / (k log n))` and `BPP₀^{cc} ⊈ P^{HD_k}`). -/
theorem ghr25_pillar3_blocky_ndeq_and_hdk :
    (type_of% @isBlockyMatrix_allFalse) ∧
    (type_of% @isBlockyMatrix_allTrue) ∧
    (type_of% @isBlockyMatrix_rect) ∧
    (type_of% @isBlockyMatrix_and) ∧
    (type_of% @isBlockyMatrix_eq) ∧
    (type_of% @prop24_1_blocky_comp_fbc) ∧
    (type_of% @prop24_2_and_fbc) ∧
    (type_of% @prop24_3_or_fbc) ∧
    (type_of% @prop24_4_fbc_to_bc) ∧
    (type_of% @lemma11_detEq_to_fbc) ∧
    (type_of% @lemma11_ndeq_to_fbc) ∧
    (type_of% @lemma11_ndeq_to_bc) ∧
    (type_of% @thm12_claim13_monochromatic_rect) ∧
    (type_of% @thm12_claim14_large_rect_impossible) ∧
    (type_of% @thm12_bc_rankOne_exp_lb) ∧
    (type_of% @thm12_ndeq_rankOne_linear_lb) ∧
    (type_of% @thm12_bpp0_not_subset_npeq) ∧
    (type_of% @fhhh24_lemma4_3_partition) ∧
    (type_of% @fhhh24_prop4_4_gt_protocol) ∧
    (type_of% @fhhh24_prop4_1_submatrix_hdk_to_deq) ∧
    (type_of% @remark15_detHDk_to_detEq) ∧
    (type_of% @cor5_rankOne_hdk_lower) ∧
    (type_of% @cor5_rankOne_not_in_PHDkcc) :=
  ⟨@isBlockyMatrix_allFalse,
   @isBlockyMatrix_allTrue,
   @isBlockyMatrix_rect,
   @isBlockyMatrix_and,
   @isBlockyMatrix_eq,
   @prop24_1_blocky_comp_fbc,
   @prop24_2_and_fbc,
   @prop24_3_or_fbc,
   @prop24_4_fbc_to_bc,
   @lemma11_detEq_to_fbc,
   @lemma11_ndeq_to_fbc,
   @lemma11_ndeq_to_bc,
   @thm12_claim13_monochromatic_rect,
   @thm12_claim14_large_rect_impossible,
   @thm12_bc_rankOne_exp_lb,
   @thm12_ndeq_rankOne_linear_lb,
   @thm12_bpp0_not_subset_npeq,
   @fhhh24_lemma4_3_partition,
   @fhhh24_prop4_4_gt_protocol,
   @fhhh24_prop4_1_submatrix_hdk_to_deq,
   @remark15_detHDk_to_detEq,
   @cor5_rankOne_hdk_lower,
   @cor5_rankOne_not_in_PHDkcc⟩

/-- **Flat Flagship Headline (`ghr25_flagship_separations_headline`):**
Concrete flat summary of the five headline results:
1. `rankOneFamily ∈ InCoRP0cc ∧ rankOneFamily ∈ InBPP0cc` (`64`-bit cost) vs.
   `¬ InPEqcc rankOneFamily` and `¬ InNPEqcc rankOneFamily` (`Theorem 4` & `Theorem 12`);
2. For every fixed `k : ℕ`, `¬ InPHDkcc k rankOneFamily` (`Corollary 5`, via `FHHH '24 Prop 4.1` and
   `Remark 15`);
3. Exponential factorization-norm growth `(9 / 320) · (4 / 3)^n ≤ γ₂(RankOne_n)^2` (`n ≥ 3`) and
   strict threshold `1 < γ₂(RankOne_n)` (`n ≥ 10`, `Theorem 9`);
4. Approximate vs. exact Fourier `L₁` separation (`‖ĝ‖₁ ≤ 2^64` within `(55/64)^8 < 1/3` vs.
   `‖f̂‖₁^2 ≥ (9/320) · (4/3)^n`, `Corollary 18`);
5. Exponential deterministic vs. constant-depth randomized parity decision tree leaf lower bound
   `(9 / 320) · (4 / 3)^n ≤ (T.leaves)^2` (`Corollary 19`). -/
theorem ghr25_flagship_separations_headline :
    (InCoRP0cc rankOneFamily ∧ InBPP0cc rankOneFamily ∧
      ¬ InPEqcc rankOneFamily ∧ ¬ InNPEqcc rankOneFamily) ∧
    (∀ k : ℕ, ¬ InPHDkcc k rankOneFamily) ∧
    ((∀ {n : ℕ}, 3 ≤ n → (9 : ℝ) / 320 * (4 / 3 : ℝ) ^ n ≤
        gamma2Norm (boolMat (rankOneComm n)) ^ 2) ∧
      (∀ {n : ℕ}, 10 ≤ n → 1 < gamma2Norm (boolMat (rankOneComm n)))) ∧
    (∀ n : ℕ, (∃ g : Assignment (n * n) → ℝ,
        (∀ z : Assignment (n * n),
          |g z - boolZeroOne ℝ (rankOneBool n) z| ≤ (55 : ℝ) ^ 8 / 64 ^ 8) ∧
        fourierL1Norm g ≤ (2 : ℝ) ^ 64) ∧
      (3 ≤ n → (9 : ℝ) / 320 * (4 / 3 : ℝ) ^ n ≤
        fourierL1Norm (boolZeroOne ℝ (rankOneBool n)) ^ 2)) ∧
    (∀ {n : ℕ} (T : ParityDT (n * n) Bool), T.ComputesFn (rankOneBool n) →
      3 ≤ n → (9 : ℝ) / 320 * (4 / 3 : ℝ) ^ n ≤ (T.leaves : ℝ) ^ 2) := by
  refine ⟨⟨rankOneFamily_in_coRP0cc, rankOneFamily_in_BPP0cc,
      rankOneFamily_not_in_PEqcc, thm12_bpp0_not_subset_npeq.2.2.1⟩,
    fun k => (cor5_rankOne_not_in_PHDkcc k).2.2.1,
    ⟨fun hn => thm9_gamma2_rankOne_sq_ge hn, fun hn => thm9_gamma2_rankOne_gt_one hn⟩,
    fun n => ?_,
    fun T hT hn => (cor19_rankOne_pdt_size_exp_lb T hT).1 hn⟩
  obtain ⟨⟨g, herr, _, _, hl1⟩, hsq, _⟩ := cor18_rankOne_approx_vs_exact_fourierL1 n
  exact ⟨⟨g, herr, hl1⟩, hsq⟩

/-- **Published Communication & Approx-Degree Bridges (`ghr25_comm_and_barrier_bridges`):**
Pairs the `GHR '25` separations directly with:
1. `CHHS '23` (`https://doi.org/10.4230/LIPIcs.CCC.2023.1`: `PL` / `IIP_3` / `Theorem 3` vs. `γ₂`,
   `UP^{eq}`, and `CLV '19` `D^{eq}`);
2. Babai–Frankl–Simon communication complexity classes (`CommComplexityClassesBFS86Atlas`);
3. Göös–Pitassi–Watson communication landscape (`CommunicationLandscapeGPWAtlas`);
4. Log-rank, sign-rank, and partition-separation barriers (`LogRankSignRankAndPartitionBarriersAtlas`);
5. `ABKRT '21` spectral-sensitivity vs. approximate-degree theorems (`HadamardSchurGamma2ApproxDegCore`). -/
theorem ghr25_comm_and_barrier_bridges :
    (type_of% @PNP.CHHS23Gamma2AndEqOracleSeparationTheorem.theorem3_in_corpcc) ∧
    (type_of% @PNP.CHHS23Gamma2AndEqOracleSeparationTheorem.corollaries7_8_upeq_linear_lb) ∧
    (type_of% @PNP.CHHS23Gamma2AndEqOracleSeparationTheorem.corollary_clv19_deq_linear_lb) ∧
    (type_of% @PNP.CHHS23Gamma2AndEqOracleSeparationTheorem.corollary6_approxGamma2_poly_vs_gamma2_exp) ∧
    (type_of% @PNP.CommComplexityClassesBFS86Atlas.comm_complexity_classes_bfs86_atlas) ∧
    (type_of% @PNP.CommComplexityClassesBFS86Atlas.comm_complexity_classes_bfs86_headline) ∧
    (type_of% @PNP.CommunicationLandscapeGPWAtlas.communication_landscape_gpw18_grand_atlas) ∧
    (type_of% @PNP.LogRankSignRankAndPartitionBarriersAtlas.logRank_signRank_and_partition_barriers_atlas) ∧
    (type_of% @PNP.HadamardSchurGamma2ApproxDegCore.abkrt21_thm18_one_third) ∧
    (type_of% @PNP.HadamardSchurGamma2ApproxDegCore.abkrt21_thm10_lambda_le_deg) :=
  ⟨@PNP.CHHS23Gamma2AndEqOracleSeparationTheorem.theorem3_in_corpcc,
   @PNP.CHHS23Gamma2AndEqOracleSeparationTheorem.corollaries7_8_upeq_linear_lb,
   @PNP.CHHS23Gamma2AndEqOracleSeparationTheorem.corollary_clv19_deq_linear_lb,
   @PNP.CHHS23Gamma2AndEqOracleSeparationTheorem.corollary6_approxGamma2_poly_vs_gamma2_exp,
   @PNP.CommComplexityClassesBFS86Atlas.comm_complexity_classes_bfs86_atlas,
   @PNP.CommComplexityClassesBFS86Atlas.comm_complexity_classes_bfs86_headline,
   @PNP.CommunicationLandscapeGPWAtlas.communication_landscape_gpw18_grand_atlas,
   @PNP.LogRankSignRankAndPartitionBarriersAtlas.logRank_signRank_and_partition_barriers_atlas,
   @PNP.HadamardSchurGamma2ApproxDegCore.abkrt21_thm18_one_third,
   @PNP.HadamardSchurGamma2ApproxDegCore.abkrt21_thm10_lambda_le_deg⟩

/-! ## Section 2: Peano-Free Four-Barrier Fence & Master Atlas Package -/

/-- **Peano-Free Four-Barrier Fence (`ghr25_four_barriers_peano_free`):**
Couples the relativization/algebrization synthesis, bidirectional algebrization barrier, Razborov–Rudich
natural proofs barrier, Pich `VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing
contrast, and choice-free constructive separations without Peano consistency assumptions. -/
theorem ghr25_four_barriers_peano_free :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- Master **Equality Is Far Weaker Than Constant-Cost Communication (`GHR '25`) Atlas**
package uniting Pillars 1–3, the flat flagship separation headline, published communication/barrier
bridges, and the Peano-free four-barrier fence. -/
structure GHR25EqualitySeparationAtlasPackage : Prop where
  -- Pillar 1: `RankOne_n` rank characterization, `R_n`, `coRP₀^{cc}`/`BPP₀^{cc}`, and `D^{Eq} ≤ 2n`.
  pillar1RankOneCore : type_of% @ghr25_pillar1_rankOne_and_protocols
  -- Pillar 2: `Lemma 8`, `Theorem 9`, `Theorem 4`, and Fourier/PDT `Corollaries 18–19`.
  pillar2Gamma2AndFourier : type_of% @ghr25_pillar2_gamma2_and_fourier_separations
  -- Pillar 3: Blocky covers, `Prop 24`, `Lemma 11`, `Theorem 12`, `FHHH '24 Prop 4.1`, `Corollary 5`.
  pillar3BlockyNDEqAndHDk : type_of% @ghr25_pillar3_blocky_ndeq_and_hdk
  -- Flat flagship projection of `Theorem 4`, `Theorem 9`, `Theorem 12`, `Corollaries 5, 18, 19`.
  headline : type_of% @ghr25_flagship_separations_headline
  -- Published bridges to `CHHS '23`, `BFS '86`, `GPW '18`, log-rank/sign-rank, and `ABKRT '21`.
  commAndBarrierBridges : type_of% @ghr25_comm_and_barrier_bridges
  -- Peano-free four-barrier fence (relativization, algebrization, natural proofs, `VTC⁰`/`VNC¹`).
  fourBarriersPeanoFree : type_of% @ghr25_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`ghr25_peano_free_master_atlas`):**
Constructive witness of `GHR25EqualitySeparationAtlasPackage` over standard Lean foundations with
zero Peano consistency assumptions. -/
theorem ghr25_peano_free_master_atlas : GHR25EqualitySeparationAtlasPackage where
  pillar1RankOneCore := ghr25_pillar1_rankOne_and_protocols
  pillar2Gamma2AndFourier := ghr25_pillar2_gamma2_and_fourier_separations
  pillar3BlockyNDEqAndHDk := ghr25_pillar3_blocky_ndeq_and_hdk
  headline := ghr25_flagship_separations_headline
  commAndBarrierBridges := ghr25_comm_and_barrier_bridges
  fourBarriersPeanoFree := ghr25_four_barriers_peano_free

/-! ## Section 3: Concrete `decide` Boundary Witnesses & Isolated Peano Grand Capstone -/

/-- Concrete arithmetic `decide` witnesses verifying exact repaired boundaries across `GHR '25` and
`FHHH '24 Proposition 4.1`:
1. Exact rank-`≤ 1` matrix counts `R_1 = 2 < 4`, `R_2 = 10 < 16`, `R_3 = 50 < 64` (empty-rectangle
   overlap correction vs. naive `2^{2n}`);
2. `Theorem 6` `8`-trial error threshold `(55 / 64)^8 < 3 / 10 < 1 / 3`;
3. `Theorem 9` sharp threshold `n = 10` (`32^3 · 15 · 3^{10} < 31^3 · 4^{10}`) and `Theorem 4`
   step ratio `3^8 · 9 < 4^8`;
4. `Theorem 12 Claim 14` elementary product bounds `2 · 15^{11} ≤ 16^{11}` and
   `32^3 · 15^2 < 31^3 · 16^2`;
5. `FHHH '24 Prop 4.1` `t = 1` margin: `A = BD + 9` fails `(BD + 4 > (BD + 9) · 1 - 6)` at
   `BD = 5` while `A = BD + 10` succeeds (`BD + 4 ≤ (BD + 10) · 1 - 6`). -/
theorem ghr25_errata_and_threshold_decide_witnesses :
    ((2 ^ 1 - 1) ^ 2 + 1 = 2 ∧ 2 < 4) ∧
    ((2 ^ 2 - 1) ^ 2 + 1 = 10 ∧ 10 < 16) ∧
    ((2 ^ 3 - 1) ^ 2 + 1 = 50 ∧ 50 < 64) ∧
    (10 * 55 ^ 8 < 3 * 64 ^ 8) ∧
    (32 ^ 3 * 15 * 3 ^ 10 < 31 ^ 3 * 4 ^ 10) ∧
    (3 ^ 8 * 9 < 4 ^ 8) ∧
    (2 * 15 ^ 11 ≤ 16 ^ 11 ∧ 32 ^ 3 * 15 ^ 2 < 31 ^ 3 * 16 ^ 2) ∧
    (5 + 4 > (5 + 9) * 1 - 6 ∧ 5 + 4 ≤ (5 + 10) * 1 - 6) := by
  decide

/-- **Isolated Peano-Consistent Grand Barrier Capstone (`ghr25_peano_consistent_grand_barrier_capstone`):**
The *sole* theorem across the `GHR '25` four-module suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with the repository's four-barrier and escape-route synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem ghr25_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @ghr25_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨@ghr25_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.GHR25EqualityOracleSeparationAtlas
