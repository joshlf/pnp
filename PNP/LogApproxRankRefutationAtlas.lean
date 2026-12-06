/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SinkXORFourierApproxCore
import PNP.CMSApproximateRankUpperBound
import PNP.SinkXORRandomizedCommLBTheorem
import PNP.NW95SuperlinearLogRankSepTheorem
import PNP.LogRankVsCommNW95Atlas
import PNP.GLMWZExtensionComplexityAndLogRankSep
import PNP.NonnegativeJuntasGLMWZAtlas
import PNP.XORCommFourierSparsityCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Log-Approximate-Rank Conjecture Refutation Atlas (`Sink_m ◦ XOR` & Exact-to-Approximate Upgrade)

This capstone atlas unites the three core modules formalizing Arkadev Chattopadhyay, Nikhil S.
Mande, and Suhail Sherif's exponential refutation of Lee and Shraibman's Log-Approximate-Rank
Conjecture (*STOC 2019*, pp. 443–453, `doi:10.1145/3313276.3316353`; *J. ACM* 67(4):23, 2020,
`doi:10.1145/3396695`; Lee–Shraibman, *Found. Trends Theor. Comput. Sci.* 3(4):263–399, 2009,
`doi:10.1561/0400000040`) and bridges them directly to the published exact-rank, lifting, Fourier,
and barrier libraries:

1. **Pillar 1 — Tournament Sink (`Sink_m`) Exact Spectrum & Parity-Hash `L_∞` Approximation
   (`PNP.SinkXORFourierApproxCore`):**
   - Disjoint-sum decomposition `sink_eq_sum_vertexSink`, exact Fourier sparsity
     `fourierSparsity_sinkFn` (`1 + m * (2 ^ (m - 1) - m)`), exact `Sink_3..5` sparsities
     `4, 17, 56` (`sink3_sparsity_decide`, `sink4_sparsity_decide`, `sink5_sparsity_decide`,
     `sink345_exact_sparsities`), and the kernel-checked `AND_{12}` `𝔽₆₄ × 𝔽₆₄` parity-hash
     witness (`and12_parityHash_approx_witness`, `L_∞ ≤ 1 / 9 ≤ 0.12 < 1 / 3`, sparsity `≤ 576`).
   - General parity-hash `L_∞` approximator (`exists_sinkFn_fourier_approx_oneThird`, sparsity
     `≤ 168 * m ^ 4`) contrasting with exponential exact rank `sinkXORMatrix_rank_eq`.
2. **Pillar 2 — `O(m⁴)` Approximate Rank Upper Bound & `rk⁺_{1/3}` Complement Asymmetry
   (`PNP.CMSApproximateRankUpperBound`):**
   - XOR spectral bridge `approxRank_xorMatrix_le_fourierApproxSparsity`, polynomial upper bounds
     `cms_sinkXOR_approxRank_le_poly` (`rk_{1/3}(Sink_m ◦ XOR) ≤ 168 * m ^ 4`) and
     `cms_noSinkXOR_approxRank_le_poly` (`rk_{1/3}(¬Sink_m ◦ XOR) ≤ 169 * m ^ 4`), exact-vs-
     approximate rank collapse (`cms_sinkXOR_exact_vs_approx_rank_collapse`), and the polynomial
     approximate nonnegative-rank witness `cms_sinkXOR_approxNonnegRank_le_poly` for unnegated
     `Sink_m ◦ XOR`.
3. **Pillar 3 — `Ω(m)` Randomized CC, `2^{Ω(m)}` `rk⁺_{1/3}`, & Exponential Refutation
   (`PNP.SinkXORRandomizedCommLBTheorem`):**
   - Finite-space Shearer's inequality (`shearer_ineq`) + sharp Pinsker corruption bound
     (`sinkXOR_rectangle_corruption`), unconditional randomized lower bounds `sinkXOR_randCC_lb`
     and `noSinkXOR_randCC_lb`, layer-cake `2^{Ω(m)}` approximate nonnegative rank lower bound
     `noSinkXOR_approxNonnegRank_lb` / `noSinkXOR_approxNonnegRank_ge`, quartic gap
     `sinkXOR_quartic_approxRank_comm_gap` (`R^{cc}_{1/3} = Ω(rk_{1/3}^{1/4})`), super-polylog
     separation `sinkXOR_superpolylog_approxRank_separation`, and unconditional refutations
     `not_logApproxRankConjecture` and `not_realLogApproxRankConjecture`.
4. **Pillar 4 — Live Exact-Rank & Barrier Library Bridges:**
   - Upgrades Nisan–Wigderson (*Combinatorica* 1995, `doi:10.1007/BF01192527`,
     `NW95SuperlinearLogRankSepTheorem`, `LogRankVsCommNW95Atlas`) and
     Göös–Lovett–Meka–Watson–Zuckerman (*SIAM J. Comput.* 2016, `doi:10.1137/15M103145X`,
     `GLMWZExtensionComplexityAndLogRankSep`, `NonnegativeJuntasGLMWZAtlas`) from exact rank /
     exact nonnegative rank to `(1 / 3)`-approximate rank and approximate nonnegative rank.
   - Pairs the exact Walsh–Hadamard spectral rank identity (`XORCommFourierSparsityCore`) with
     the approximate XOR spectral upper bound and the unconditional Razborov–Rudich natural proofs
     barrier (`NaturalProofsBarrier`).
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
     final synthesis capstone `log_approx_rank_refutation_barrier_synthesis_with_peano` linking to
     `GrandBarrierSynthesis`.

## References

- Arkadev Chattopadhyay, Nikhil S. Mande, and Suhail Sherif (2019 / 2020), *The Log-Approximate-Rank
  Conjecture is False*, *STOC 2019*, pp. 443–453, `doi:10.1145/3313276.3316353`; *J. ACM*
  67(4):23:1–23:28 (2020), `doi:10.1145/3396695`.
- Troy Lee and Adi Shraibman (2009), *Lower Bounds in Communication Complexity*, *Found. Trends
  Theor. Comput. Sci.* 3(4):263–399, `doi:10.1561/0400000040`.
- Noam Nisan and Avi Wigderson (1995), *On rank vs. communication complexity*, *Combinatorica*
  15(4):557–565, `doi:10.1007/BF01192527`.
- Mika Göös, Shachar Lovett, Raghu Meka, Thomas Watson, and David Zuckerman (2016),
  *Rectangles are nonnegative juntas*, *SIAM J. Comput.* 45(5):1835–1869, `doi:10.1137/15M103145X`.
- Hamed Hatami, Kaave Hosseini, and Shachar Lovett (2018), *Structure of protocols for XOR
  functions*, *SIAM J. Comput.* 47(1):208–217, `doi:10.1137/17m1136869`.
-/

namespace PNP.LogApproxRankRefutationAtlas

open PNP.FiniteSearch (Assignment)
open PNP.TreeCPDensityCore (XDom YDom)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol liftedFn)
open PNP.RandomizedQueryAndCommCore (HasRandCCCost)
open PNP.ConicalJuntaAndNonnegRankCore (commMatrix HasNonnegRank)
open PNP.XORCommFourierSparsityCore
  (boolZeroOne fourierSparsity xorMatrix xorMatrix_rank_eq_fourierSparsity)
open PNP.SinkXORFourierApproxCore
  (sinkFn vertexSink sink_eq_sum_vertexSink fourierSparsity_sinkFn
    sinkSparsityFast sinkStarSparsity sink3_sparsity_decide sink4_sparsity_decide
    sink5_sparsity_decide sink345_exact_sparsities and12ParityHashApprox andFn
    and12_parityHash_approx_witness exists_sinkFn_fourier_approx_oneThird
    sinkXORFn noSinkXORFn sinkXORMatrix noSinkXORMatrix sinkXORMatrix_rank_eq)
open PNP.CMSApproximateRankUpperBound
  (approxRank fourierApproxSparsity approxNonnegRank HasApproxNonnegRankLe
    approxRank_xorMatrix_le_fourierApproxSparsity cms_sinkXOR_approxRank_le_explicit
    cms_sinkXOR_approxRank_le_poly cms_noSinkXOR_approxRank_le_poly
    cms_sinkXOR_exact_vs_approx_rank_collapse cms_sinkXOR_approxNonnegRank_le_poly)
open PNP.SinkXORRandomizedCommLBTheorem
  (sinkXOR_randCC_lb noSinkXOR_randCC_lb noSinkXOR_approxNonnegRank_lb
    noSinkXOR_approxNonnegRank_ge sinkXOR_quartic_approxRank_comm_gap
    sinkXOR_superpolylog_approxRank_separation LogApproxRankConjecture
    RealLogApproxRankConjecture not_logApproxRankConjecture not_realLogApproxRankConjecture
    exp_approxNonnegRank_vs_approxRank_separation)
open PNP.NW95SuperlinearLogRankSepTheorem
  (LinearLogRankBound RealLinearLogRankBound not_linear_log_rank_bound
    not_real_linear_log_rank_bound nwSepConstSharp nw95_superlinear_log_rank_separation)
open PNP.LogRankVsCommNW95Atlas (log_rank_vs_comm_nw95_atlas)
open PNP.GLMWZExtensionComplexityAndLogRankSep
  (glmwz_log_rank_vs_cc_8_5 udisjSqMat nonnegRank_exp_vs_rank)
open PNP.NonnegativeJuntasGLMWZAtlas
  (nonnegative_juntas_glmwz16_grand_atlas glmwz_nonneg_juntas_headline)
open PNP.NaturalProofsBarrier
  (PRFEnsemble PRFSecure TruthTableProperty ConstructiveProperty LargeDensity
    UsefulAgainstBitSize razborov_rudich_natural_proofs_barrier
    compileTableauWord_non_extensional switchedHardTable switchedHardTable_genuinely_hard_in_nat)
open PNP.GrandBarrierSynthesis
  (unconditional_constructive_separations_choice_free seven_way_not_inP_satWord_equivalence
    four_barrier_and_escape_route_synthesis)

/-! ## Section 1: Exact-Rank vs. Approximate-Rank Separation Bridges -/

/-- **XOR Spectral Rank Bridge — Exact (`HHL18`) vs. Approximate (`CMS20`):**
Pairs the exact Walsh–Hadamard diagonalization `rank_ℝ(M_{g ∘ ⊕}) = fourierSparsity ℝ g`
(`XORCommFourierSparsityCore`) with the approximate XOR upper bound
`approxRank eps (xorMatrix g) ≤ fourierApproxSparsity eps g` and the exponential exact-vs-
approximate rank collapse on `Sink_m ◦ XOR`. -/
theorem xor_exact_vs_approx_spectral_bridge :
    (∀ {n : Nat} (g : Assignment n → ℝ),
      (xorMatrix g).rank = fourierSparsity ℝ g) ∧
    (∀ {n : Nat} (g : Assignment n → ℝ) {eps : ℝ}, 0 ≤ eps →
      approxRank eps (xorMatrix g) ≤ fourierApproxSparsity eps g) ∧
    (∀ m : Nat, 1 ≤ m →
      (sinkXORMatrix m).rank = 1 + m * (2 ^ (m - 1) - m) ∧
      approxRank (1 / 3 : ℝ) (sinkXORMatrix m) ≤ 168 * m ^ 4) :=
  ⟨fun g => xorMatrix_rank_eq_fourierSparsity (F := ℝ) (by norm_num) g,
   approxRank_xorMatrix_le_fourierApproxSparsity,
   fun _ hm => cms_sinkXOR_exact_vs_approx_rank_collapse hm⟩

/-- **Exact-to-Approximate Communication Separation Upgrade (`NW95` + `GLMWZ16` → `CMS20`):**
Unites the exact-rank superlinear separations of Nisan–Wigderson (`log₂ 3 ≈ 1.585`, refuting
`LinearLogRankBound` and `RealLinearLogRankBound`) and Kushilevitz / GLMWZ (`8 / 5 = 1.6`) with
Chattopadhyay–Mande–Sherif's exponential separation between `(1 / 3)`-approximate rank (`O(m⁴)`)
and randomized communication complexity (`Ω(m)`), unconditionally refuting both
`LogApproxRankConjecture` and `RealLogApproxRankConjecture`. -/
theorem exact_to_approx_rank_comm_upgrade :
    -- (1) Nisan–Wigderson (1995) exact-rank refutation of linear log-rank:
    (¬ LinearLogRankBound ∧ ¬ RealLinearLogRankBound) ∧
    -- (2) GLMWZ (2016) lifted exact-rank `8/5` separation:
    (∀ C : Nat, ∃ N M : Nat, 1 ≤ N ∧ 256 * N ≤ M ∧
      ∃ f : Assignment N → Bool,
        let m := M ^ 5
        ∀ (F : Type) [Field F] (π : DetCommProtocol (XDom N m) (YDom N m) Bool),
          π.ComputesFn (liftedFn f m) →
          (C * (Nat.log 2 (commMatrix F (liftedFn f m)).rank + 1)) ^ 8 < π.ccCost ^ 5) ∧
    -- (3) CMS (2019/2020) exponential refutation of Log-Approximate-Rank Conjecture:
    (¬ LogApproxRankConjecture ∧ ¬ RealLogApproxRankConjecture ∧
      (∀ C d : Nat, ∃ m : Nat, 10 ≤ m ∧
        ∀ c : Nat, HasRandCCCost (sinkXORFn m) (1 / 3 : ℝ) c →
          C * (Nat.clog 2 (approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 2) + 1) ^ d < c)) :=
  ⟨⟨not_linear_log_rank_bound, not_real_linear_log_rank_bound⟩,
   glmwz_log_rank_vs_cc_8_5,
   ⟨not_logApproxRankConjecture, not_realLogApproxRankConjecture,
    sinkXOR_superpolylog_approxRank_separation⟩⟩

/-- **Exact-to-Approximate Nonnegative-Rank Separation Upgrade (`GLMWZ` / Kaibel–Weltge → `CMS20`):**
Pairs the exact exponential `rank_+` vs. `rank` separation on `udisjSqMat`
(`rank ≤ n² + 1` vs. `3^n ≤ r · 2^n`, from `GLMWZExtensionComplexityAndLogRankSep`) with the
robust `(1 / 3)`-approximate exponential separation on `noSinkXORMatrix m`
(`rk_{1/3} ≤ 169 · m⁴` vs. `2^{⌊m / 262144⌋} ≤ 23 · rk⁺_{1/3}`) and the complement asymmetry
`rk⁺_{1/3}(sinkXORMatrix m) ≤ 168 · m⁴`. -/
theorem exact_to_approx_nonnegRank_upgrade :
    (∀ n : Nat,
      (udisjSqMat n ℝ).rank ≤ n ^ 2 + 1 ∧
      ∀ r : Nat, HasNonnegRank (udisjSqMat n ℝ) r → 3 ^ n ≤ r * 2 ^ n) ∧
    (∀ m : Nat, 10 ≤ m →
      approxRank (1 / 3 : ℝ) (noSinkXORMatrix m) ≤ 169 * m ^ 4 ∧
      2 ^ (m / 262144) ≤ 23 * approxNonnegRank (1 / 3 : ℝ) (noSinkXORMatrix m) ∧
      approxNonnegRank (1 / 3 : ℝ) (sinkXORMatrix m) ≤ 168 * m ^ 4) :=
  ⟨fun n => ⟨(nonnegRank_exp_vs_rank n ℝ).2.1, (nonnegRank_exp_vs_rank n ℝ).2.2⟩,
   fun _ hm => exp_approxNonnegRank_vs_approxRank_separation hm⟩

/-! ## Section 2: Unconditional Capstone Atlas (Zero `Consistent Peano` Assumptions) -/

/-- **Unconditional Log-Approximate-Rank Refutation Atlas
(`log_approx_rank_refutation_atlas_unconditional`):**
Unites all four pillars without assuming `[FFL.Entailment.Consistent Peano]`:
1. Exact `Sink_m` Fourier sparsity (`4, 17, 56` `decide` witnesses + closed form) and `AND_{12}`
   parity-hash `L_∞ ≤ 1 / 9 ≤ 0.12 < 1 / 3` witness;
2. `O(m⁴)` approximate-rank upper bound (`cms_sinkXOR_approxRank_le_poly`) and exact-vs-approx
   rank collapse;
3. `Ω(m)` randomized CC lower bound, quartic power separation `R^{cc}_{1/3} = Ω(rk_{1/3}^{1/4})`,
   `2^{Ω(m)}` approximate nonnegative rank lower bound, and unconditional refutation of both
   `LogApproxRankConjecture` and `RealLogApproxRankConjecture`;
4. Full upgrades over `NW95`, `GLMWZ`, `XORCommFourierSparsityCore`, and pairing with
   `NaturalProofsBarrier` and `GrandBarrierSynthesis` unconditional theorems. -/
theorem log_approx_rank_refutation_atlas_unconditional :
    -- Pillar 1: Exact `Sink_m` witnesses & `AND_{12}` parity-hash `L_∞ ≤ 0.12 < 1/3` witness
    ((sinkSparsityFast 3 = 4 ∧ sinkStarSparsity 3 = 4) ∧
      (sinkSparsityFast 4 = 17 ∧ sinkStarSparsity 4 = 17) ∧
      sinkStarSparsity 5 = 56 ∧
      (fourierSparsity ℝ (boolZeroOne ℝ (sinkFn 3)) = 4 ∧
        fourierSparsity ℝ (boolZeroOne ℝ (sinkFn 4)) = 17 ∧
        fourierSparsity ℝ (boolZeroOne ℝ (sinkFn 5)) = 56) ∧
      (fourierSparsity ℝ and12ParityHashApprox ≤ 576 ∧
        (∀ z : Assignment 12,
          |and12ParityHashApprox z - boolZeroOne ℝ (andFn 12) z| ≤ (1 / 9 : ℝ)) ∧
        (1 / 9 : ℝ) ≤ (12 / 100 : ℝ) ∧ (12 / 100 : ℝ) < (1 / 3 : ℝ))) ∧
    -- Pillar 2: Polynomial `O(m⁴)` approximate rank & exact-vs-approx spectral bridge
    ((∃ C_ub : Nat, 0 < C_ub ∧
        ∀ m : Nat, 1 ≤ m → approxRank (1 / 3 : ℝ) (sinkXORMatrix m) ≤ C_ub * m ^ 4) ∧
      (∀ {n : Nat} (g : Assignment n → ℝ) {eps : ℝ}, 0 ≤ eps →
        approxRank eps (xorMatrix g) ≤ fourierApproxSparsity eps g) ∧
      (∀ m : Nat, 1 ≤ m →
        (sinkXORMatrix m).rank = 1 + m * (2 ^ (m - 1) - m) ∧
        approxRank (1 / 3 : ℝ) (sinkXORMatrix m) ≤ 168 * m ^ 4)) ∧
    -- Pillar 3: `Ω(m)` randomized CC, `2^{Ω(m)}` `rk⁺_{1/3}`, & Log-Approx-Rank refutation
    ((∀ m c : Nat, HasRandCCCost (sinkXORFn m) (1 / 3 : ℝ) c → m ≤ 262144 * (c + 6)) ∧
      (∀ m c : Nat, 1 ≤ m → HasRandCCCost (sinkXORFn m) (1 / 3 : ℝ) c →
        approxRank (1 / 3 : ℝ) (sinkXORMatrix m) ≤ 168 * (262144 * (c + 6)) ^ 4) ∧
      (∀ m : Nat, 10 ≤ m →
        approxRank (1 / 3 : ℝ) (noSinkXORMatrix m) ≤ 169 * m ^ 4 ∧
        2 ^ (m / 262144) ≤ 23 * approxNonnegRank (1 / 3 : ℝ) (noSinkXORMatrix m) ∧
        approxNonnegRank (1 / 3 : ℝ) (sinkXORMatrix m) ≤ 168 * m ^ 4) ∧
      ¬ LogApproxRankConjecture ∧ ¬ RealLogApproxRankConjecture) ∧
    -- Pillar 4: Bridges to `NW95`, `GLMWZ`, `NaturalProofsBarrier`, & unconditional `GrandBarrierSynthesis`
    ((¬ LinearLogRankBound ∧ ¬ RealLinearLogRankBound) ∧
      (∀ n : Nat,
        (udisjSqMat n ℝ).rank ≤ n ^ 2 + 1 ∧
        ∀ r : Nat, HasNonnegRank (udisjSqMat n ℝ) r → 3 ^ n ≤ r * 2 ^ n) ∧
      (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬(ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
          PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
        ((¬SATCertificate.InP SATCertificate.satWord) ↔
          (¬SATCertificate.satExists.Evalb (M := Nat) ![])))) := by
  have hnw := log_rank_vs_comm_nw95_atlas
  have hgl := glmwz_nonneg_juntas_headline
  have hcons := unconditional_constructive_separations_choice_free
  have h7 := seven_way_not_inP_satWord_equivalence
  refine ⟨⟨sink3_sparsity_decide, sink4_sparsity_decide, sink5_sparsity_decide,
      sink345_exact_sparsities, and12_parityHash_approx_witness⟩,
    ⟨cms_sinkXOR_approxRank_le_poly,
      approxRank_xorMatrix_le_fourierApproxSparsity,
      fun _ hm => cms_sinkXOR_exact_vs_approx_rank_collapse hm⟩,
    ⟨sinkXOR_randCC_lb,
      fun _ _ hm hcc => sinkXOR_quartic_approxRank_comm_gap hm hcc,
      fun _ hm => exp_approxNonnegRank_vs_approxRank_separation hm,
      not_logApproxRankConjecture, not_realLogApproxRankConjecture⟩,
    ⟨hnw.2.2.1.2.2,
      fun n => ⟨(hgl.2.2.2 n).1, (hgl.2.2.2 n).2.1⟩,
      razborov_rudich_natural_proofs_barrier,
      hcons.1, h7.1⟩⟩

/-! ## Section 3: Final Peano-Consistent Synthesis Capstone -/

/-- **Final Barrier Synthesis Capstone (Strictly Isolating `[FFL.Entailment.Consistent Peano]`):**
Combines the exponential refutation of Lee–Shraibman's Log-Approximate-Rank Conjecture and the
exponential `rk⁺_{1/3}` vs. `rk_{1/3}` separation with the four-barrier Peano synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). No other declaration across
Modules 1–4 assumes `Consistent Peano`. -/
theorem log_approx_rank_refutation_barrier_synthesis_with_peano
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∃ C_ub : Nat, 0 < C_ub ∧
        ∀ m : Nat, 1 ≤ m → approxRank (1 / 3 : ℝ) (sinkXORMatrix m) ≤ C_ub * m ^ 4) ∧
      (∀ m c : Nat, HasRandCCCost (sinkXORFn m) (1 / 3 : ℝ) c → m ≤ 262144 * (c + 6)) ∧
      (∀ m : Nat, 10 ≤ m →
        2 ^ (m / 262144) ≤ 23 * approxNonnegRank (1 / 3 : ℝ) (noSinkXORMatrix m)) ∧
      ¬ LogApproxRankConjecture ∧ ¬ RealLogApproxRankConjecture) ∧
    ((∀ n S : Nat, S + 1 ≤ 2 ^ n →
        ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n (switchedHardTable n S)) n S) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hsw := switchedHardTable_genuinely_hard_in_nat
  have h4 := four_barrier_and_escape_route_synthesis
  exact ⟨⟨cms_sinkXOR_approxRank_le_poly, sinkXOR_randCC_lb,
      fun _ hm => noSinkXOR_approxNonnegRank_ge hm,
      not_logApproxRankConjecture, not_realLogApproxRankConjecture⟩,
    ⟨hsw.2.2, h4.1.1.2.2.2.2.2.2⟩⟩

end PNP.LogApproxRankRefutationAtlas
