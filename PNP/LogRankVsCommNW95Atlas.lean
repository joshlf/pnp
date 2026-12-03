/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DeterministicQueryLiftingCore
import PNP.LovettDiscrepancyAndRankCore
import PNP.LovettLargeMonochromaticRectCore
import PNP.LovettRootRankProtocolTheorem
import PNP.GLMWZExtensionComplexityAndLogRankSep
import PNP.NW95RankHalvingProtocolCore
import PNP.NW95IteratedBaseFunctionCore
import PNP.NW95SuperlinearLogRankSepTheorem

/-!
# Nisan–Wigderson (1995) Log-Rank vs. Communication Complexity Atlas

This capstone atlas unites the four pillars of Noam Nisan and Avi Wigderson's *On rank vs.
communication complexity* (*Combinatorica* 15(4):557–565, 1995, `doi:10.1007/bf01192527`;
preliminary version in *FOCS 1994*, `doi:10.1109/sfcs.1994.365711`) and bridges them directly to
the published communication-complexity and lifting library:

1. **Pillar 1 — Rank-Halving Protocol & Log-Rank Equivalence (`NW95RankHalvingProtocolCore`):**
   - `nw95_rank_halving_protocol` turns any monotone monochromatic-rectangle density guarantee
     `2^{-f(r)}` into a deterministic protocol of cost `O((f(r) + log r) · log r)`.
   - `hasLargeMonoRect_of_detComm` establishes the exact converse `D^{cc}(M) ≤ c ⇒ 2^{-c}` density.
   - `nw95_log_rank_iff_large_mono_rect` proves `LogRankConjecture ↔ PolyLogMonoRectConjecture`.
2. **Pillar 2 — Iterated `NAE₃` Rank Upper Bound & XOR Fourier Sparsity
   (`NW95IteratedBaseFunctionCore`):**
   - Proves the `6`-monomial degree-`2` real polynomial representation of `NAE₃` (`nae3_real_poly`),
     the real rank sandwich `3 ^ k ≤ matRank (nwMatrix k) ≤ 6 ^ (2 ^ k - 1)`, and
     `Real.logb 2 (matRank (nwMatrix k) : ℝ) ≤ Real.logb 2 6 * 2 ^ k ≤ 3 * 2 ^ k`.
   - Proves the exact Walsh–Hadamard diagonalization theorem
     `rank_xor_eq_fourier_sparsity : matRank (xorMatrix g) = fourierSparsity g`.
3. **Pillar 3 — Unconditional `Ω(3^k)` Communication Lower Bound & Superlinear `log₂ 3` Separation
   (`NW95SuperlinearLogRankSepTheorem`):**
   - Proves `nw95_zero_mono_rect_measure_decay` (`μ(R) ≤ (2 / 3) ^ (3 ^ k)` for every
     `0`-monochromatic rectangle `R`), `nw95_iterated_n0_lb` (`N⁰ ≥ log₂(3/2) · 3^k`), and
     `nw95_iterated_comm_lb` (`D^{cc}(nwMatrix k) ≥ log₂(3/2) · 3^k ≥ (1/2) · 3^k`).
   - Proves `nw95_superlinear_log_rank_separation`:
     `D^{cc}(nwMatrix k) ≥ nwSepConstSharp * (log₂ rank_ℝ(nwMatrix k))^{log₂ 3}`,
     `D^{cc}(nwMatrix k) ≥ (1 / 18) * (log₂ rank_ℝ(nwMatrix k))^{log₂ 3}`, and
     `(⌈log₂ rank_ℝ(nwMatrix k)⌉) ^ 3 ≤ 108 * (D^{cc}(nwMatrix k)) ^ 2`, unconditionally refuting
     both `LinearLogRankBound` and `RealLinearLogRankBound`.
4. **Pillar 4 — Published Library Bridges (Lovett 2016, GLMWZ/Kushilevitz, & Lifting):**
   - Bridges Lovett's `2^{-O(√r)}` monochromatic-rectangle theorem
     (`PNP.LovettLargeMonochromaticRectCore`) directly into `HasLargeMonoRect` and
     `nw95_rank_halving_protocol` (`lovett_large_mono_rect_real_density`,
     `lovett_protocol_from_nw95_rank_halving`).
   - Connects Nisan–Wigderson's `log₂ 3 ≈ 1.585` separation with the later Kushilevitz / GLMWZ
     `8 / 5 = 1.6` lifted separation (`glmwz_log_rank_vs_cc_8_5`) and Lovett's `O(√r · log r)` /
     `2^{O(√r)}` upper bounds (`lovett_root_rank_upper_bound`, `lovett_partition_number_upper_bound`)
     in the capstone theorem `log_rank_vs_comm_nw95_atlas`.

## References

- Noam Nisan and Avi Wigderson (1995), *On rank vs. communication complexity*, *Combinatorica*
  15(4):557–565, `doi:10.1007/bf01192527`; preliminary version in *FOCS 1994*,
  `doi:10.1109/sfcs.1994.365711`.
- Shachar Lovett (2016), *Communication is Bounded by Root of Rank*, *J. ACM* 63(1):1–9,
  `doi:10.1145/2724704`.
- Mika Göös, Shachar Lovett, Raghu Meka, Thomas Watson, and David Zuckerman (2016),
  *Rectangles are nonnegative juntas*, *SIAM J. Comput.* 45(5):1835–1869, `doi:10.1137/15m103145x`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2018), *Deterministic communication vs.
  partition number*, *SIAM J. Comput.* 47(6):2435–2459, `doi:10.1137/16M1082007`.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LogRankVsCommNW95Atlas

open PNP.FiniteSearch (Assignment)
open PNP.TreeCPDensityCore (XDom YDom)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost MonoRectPartition
  HasRectPartition liftedFn rectPartition_le_two_pow_ccCost)
open PNP.CommunicationComplexityClassesCore (MonoRectCover)
open PNP.LovettDiscrepancyAndRankCore (matRank subMatRank mehlhorn_schmidt_clog2_rank_le_ccCost)
open PNP.LovettLargeMonochromaticRectCore (lovettRectConst lovett_large_monochromatic_subrectangle
  lovett_large_monochromatic_rectangle lovett_density_exponent_mono)
open PNP.LovettRootRankProtocolTheorem (lovettCCConst lovettPartConst lovett_root_rank_upper_bound
  lovett_partition_number_upper_bound eqMatrix eqMatrix_rank_eq eqMatrix_comm_bounds)
open PNP.ConicalJuntaAndNonnegRankCore (commMatrix)
open PNP.GLMWZExtensionComplexityAndLogRankSep (glmwz_log_rank_vs_cc_8_5)
open PNP.NW95RankHalvingProtocolCore (HasLargeMonoRect HasLargeMonoSubRect
  real_inv_two_pow_of_nat_density hasLargeMonoRect_of_detComm nw95_rank_halving_protocol
  LogRankConjecture PolyLogMonoRectConjecture nw95_log_rank_iff_large_mono_rect
  mehlhorn_schmidt_real_logb_le_ccCost)
open PNP.NW95IteratedBaseFunctionCore (nae3 bitToReal nae3_real_poly nwMatrix
  nwMatrix_rank_sandwich nwMatrix_clog2_rank_le nwMatrix_real_logb_rank_le
  xorMatrix fourierSparsity rank_xor_eq_fourier_sparsity)
open PNP.NW95SuperlinearLogRankSepTheorem (disjMeasure nw95_zero_mono_rect_measure_decay
  nw95_iterated_n0_lb nw95_iterated_comm_lb nw95_iterated_comm_ub nwSepConstSharp
  nwSepConstSharp_pos nw95_superlinear_log_rank_separation nw95_rational_power_separation
  LinearLogRankBound RealLinearLogRankBound not_linear_log_rank_bound
  not_real_linear_log_rank_bound)

/-! ## Section 1: Bridges to Lovett (2016) Monochromatic Rectangles & Rank-Halving -/

/-- **Lovett-to-NW95 Density Bridge (`lovett_large_mono_rect_real_density`):**
Packages `lovett_large_monochromatic_rectangle` directly as a real-density witness
`HasLargeMonoRect M (((2 : ℝ) ^ (lovettRectConst * (Nat.sqrt (matRank M) + 1)))⁻¹)`. -/
theorem lovett_large_mono_rect_real_density {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (M : X → Y → Bool) :
    HasLargeMonoRect M (((2 : ℝ) ^ (lovettRectConst * (Nat.sqrt (matRank M) + 1)))⁻¹) := by
  classical
  obtain ⟨A', B', v, hAne, hBne, hmono, hdens⟩ := lovett_large_monochromatic_rectangle M
  exact ⟨A', B', v, hAne, hBne, hmono, real_inv_two_pow_of_nat_density hdens⟩

/-- **Lovett Submatrix Bridge (`lovett_large_mono_subrect_real_density`):**
Packages `lovett_large_monochromatic_subrectangle` as a real-density `HasLargeMonoSubRect` witness
for every nonempty submatrix `A × B`. -/
theorem lovett_large_mono_subrect_real_density {X Y : Type*} (M : X → Y → Bool)
    (A : Finset X) (B : Finset Y) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    HasLargeMonoSubRect M A B
      (((2 : ℝ) ^ (lovettRectConst * (Nat.sqrt (subMatRank M A B) + 1)))⁻¹) := by
  classical
  obtain ⟨A', B', v, hAs, hBs, hA'ne, hB'ne, hmono, hdens⟩ :=
    lovett_large_monochromatic_subrectangle M A B hAne hBne
  exact ⟨A', B', v, hAs, hBs, hA'ne, hB'ne, hmono, real_inv_two_pow_of_nat_density hdens⟩

/-- **Direct Instantiation of `nw95_rank_halving_protocol` with Lovett (2016):**
Feeding `lovett_large_mono_subrect_real_density` directly into `nw95_rank_halving_protocol`
recovers a deterministic communication protocol of explicit cost
`2 * Nat.clog 2 r * (lovettRectConst * (Nat.sqrt r + 1) + Nat.clog 2 (2 * r + 2)) + 2`. -/
theorem lovett_protocol_from_nw95_rank_halving {X Y : Type} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) :
    HasCCCost M (2 * Nat.clog 2 (matRank M) *
      (lovettRectConst * (Nat.sqrt (matRank M) + 1) + Nat.clog 2 (2 * matRank M + 2)) + 2) :=
  nw95_rank_halving_protocol M (fun s => lovettRectConst * (Nat.sqrt s + 1))
    lovett_density_exponent_mono
    fun A B hAne hBne _ => lovett_large_mono_subrect_real_density M A B hAne hBne

/-! ## Section 2: Capstone Atlas Uniting All Four Pillars -/

/-- **Nisan–Wigderson (1995) Log-Rank vs. Communication Complexity Atlas
(`log_rank_vs_comm_nw95_atlas`):**
Unites all four pillars of the Nisan–Wigderson (1995) theory together with the published Lovett
(2016) and Kushilevitz / GLMWZ (2016) bounds:

1. **Pillar 1 (Rank-Halving & Log-Rank Equivalence):**
   `LogRankConjecture ↔ PolyLogMonoRectConjecture`, together with the quantitative protocol
   converse `HasCCCost M c → HasLargeMonoRect M (((2 : ℝ) ^ c)⁻¹)` and Mehlhorn–Schmidt
   (`Nat.clog 2 (matRank M) ≤ c` and `Real.logb 2 (matRank M) ≤ c`).
2. **Pillar 2 (Iterated `NAE₃` Rank Upper Bound & Exact XOR Fourier Sparsity):**
   For every `k : Nat`, `3 ^ k ≤ matRank (nwMatrix k) ≤ 6 ^ (2 ^ k - 1)` and
   `Real.logb 2 (matRank (nwMatrix k) : ℝ) ≤ Real.logb 2 6 * 2 ^ k ≤ 3 * 2 ^ k`; and for every
   Boolean function `g : (Fin n → Bool) → Bool`, `matRank (xorMatrix g) = fourierSparsity g`.
3. **Pillar 3 (Unconditional `Ω(3^k)` Lower Bound & Superlinear `log₂ 3` Separation):**
   For every `k : Nat`:
   - every `0`-monochromatic rectangle of `nwMatrix k` has disjoint-pair measure
     `≤ (2 / 3) ^ (3 ^ k)`,
   - every `0`-cover `C` satisfies `3 ^ (3 ^ k) ≤ C.size * 2 ^ (3 ^ k)`,
   - `HasCCCost (nwMatrix k) (3 ^ k + 1)`, while every deterministic protocol `π` computing
     `nwMatrix k` satisfies `Real.logb 2 (3 / 2) * 3 ^ k ≤ π.ccCost`,
     `nwSepConstSharp * (Real.logb 2 (matRank (nwMatrix k) : ℝ)) ^ (Real.logb 2 3) ≤ π.ccCost`,
     `(1 / 18 : ℝ) * (Real.logb 2 (matRank (nwMatrix k) : ℝ)) ^ (Real.logb 2 3) ≤ π.ccCost`, and
     `(Nat.clog 2 (matRank (nwMatrix k))) ^ 3 ≤ 108 * π.ccCost ^ 2`,
   - unconditionally refuting `LinearLogRankBound` and `RealLinearLogRankBound`.
4. **Pillar 4 (Published Lovett 2016, `EQ_n` Tightness, & Kushilevitz / GLMWZ `8/5` Bridge):**
   - `EQ_n` tightness (`matRank (eqMatrix n) = 2 ^ n`, `n ≤ D^{cc} ≤ n + 1`),
   - Lovett's `2^{-O(√r)}` monochromatic rectangle density, `O(√r · log r)` deterministic protocol
     bound, and `2^{O(√r)}` partition-number bound,
   - Kushilevitz / GLMWZ lifted superlinear separation with exponent `8 / 5 > log₂ 3`. -/
theorem log_rank_vs_comm_nw95_atlas :
    -- Pillar 1: Log-Rank Equivalence, Exact Converse, and Mehlhorn–Schmidt
    ((LogRankConjecture ↔ PolyLogMonoRectConjecture) ∧
      (∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
        (M : X → Y → Bool) (c : Nat),
        HasCCCost M c →
          HasLargeMonoRect M (((2 : ℝ) ^ c)⁻¹) ∧
          Nat.clog 2 (matRank M) ≤ c ∧
          Real.logb 2 (matRank M : ℝ) ≤ (c : ℝ))) ∧
    -- Pillar 2: Iterated `NAE₃` Rank Upper Bound & Exact XOR Fourier Sparsity
    ((∀ k : Nat,
        3 ^ k ≤ matRank (nwMatrix k) ∧
        matRank (nwMatrix k) ≤ 6 ^ (2 ^ k - 1) ∧
        Nat.clog 2 (matRank (nwMatrix k)) ≤ 3 * 2 ^ k ∧
        Real.logb 2 (matRank (nwMatrix k) : ℝ) ≤ Real.logb 2 6 * (2 ^ k : ℝ)) ∧
      (∀ (n : Nat) (g : (Fin n → Bool) → Bool),
        matRank (xorMatrix g) = fourierSparsity g)) ∧
    -- Pillar 3: `Ω(3^k)` Lower Bound, `log₂ 3` Superlinear Separation, & Linear Refutation
    ((0 < nwSepConstSharp) ∧
      (∀ k : Nat,
        (∀ A B : (Fin (3 ^ k) → Bool) → Bool,
          (∀ x y, A x = true → B y = true → nwMatrix k x y = false) →
          disjMeasure (3 ^ k) A B ≤ ((2 : ℝ) / 3) ^ (3 ^ k)) ∧
        (∀ C : MonoRectCover (nwMatrix k) false, 3 ^ (3 ^ k) ≤ C.size * 2 ^ (3 ^ k)) ∧
        HasCCCost (nwMatrix k) (3 ^ k + 1) ∧
        (∀ π : DetCommProtocol (Fin (3 ^ k) → Bool) (Fin (3 ^ k) → Bool) Bool,
          π.ComputesFn (nwMatrix k) →
            Real.logb 2 (3 / 2) * (3 ^ k : ℝ) ≤ (π.ccCost : ℝ) ∧
            nwSepConstSharp * (Real.logb 2 (matRank (nwMatrix k) : ℝ)) ^ (Real.logb 2 3) ≤
              (π.ccCost : ℝ) ∧
            (1 / 18 : ℝ) * (Real.logb 2 (matRank (nwMatrix k) : ℝ)) ^ (Real.logb 2 3) ≤
              (π.ccCost : ℝ) ∧
            (Nat.clog 2 (matRank (nwMatrix k))) ^ 3 ≤ 108 * π.ccCost ^ 2)) ∧
      ¬ LinearLogRankBound ∧ ¬ RealLinearLogRankBound) ∧
    -- Pillar 4: Bridges to `EQ_n`, Lovett (2016), and Kushilevitz / GLMWZ `8/5` Separation
    ((∀ n : Nat,
        matRank (eqMatrix n) = 2 ^ n ∧
        (∀ π : DetCommProtocol (Fin n → Bool) (Fin n → Bool) Bool,
          π.ComputesFn (eqMatrix n) → n ≤ π.ccCost) ∧
        HasCCCost (eqMatrix n) (n + 1)) ∧
      (∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (M : X → Y → Bool),
        HasLargeMonoRect M (((2 : ℝ) ^ (lovettRectConst * (Nat.sqrt (matRank M) + 1)))⁻¹) ∧
        HasCCCost M (lovettCCConst * (Nat.sqrt (matRank M) + 1) *
          (Nat.clog 2 (matRank M + 2) + 1)) ∧
        HasRectPartition M (2 ^ (lovettPartConst * (Nat.sqrt (matRank M) + 1)))) ∧
      (∀ C : Nat,
        ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧
          ∃ f : Assignment N → Bool,
            let m := M ^ 5
            ∀ (F : Type) [Field F] (π : DetCommProtocol (XDom N m) (YDom N m) Bool),
              π.ComputesFn (liftedFn f m) →
              (C * (Nat.log 2 (commMatrix F (liftedFn f m)).rank + 1)) ^ 8 < π.ccCost ^ 5)) := by
  refine ⟨⟨nw95_log_rank_iff_large_mono_rect, fun X Y _ _ _ _ M c hcc =>
      ⟨hasLargeMonoRect_of_detComm hcc,
       mehlhorn_schmidt_clog2_rank_le_ccCost hcc,
       mehlhorn_schmidt_real_logb_le_ccCost hcc⟩⟩,
    ⟨fun k => ⟨(nwMatrix_rank_sandwich k).1, (nwMatrix_rank_sandwich k).2.1,
        nwMatrix_clog2_rank_le k, (nwMatrix_real_logb_rank_le k).1⟩,
      fun _ g => rank_xor_eq_fourier_sparsity g⟩,
    ⟨nwSepConstSharp_pos, fun k =>
        ⟨fun A B hmono => (nw95_zero_mono_rect_measure_decay k A B hmono).2,
         fun C => (nw95_iterated_n0_lb k C).1,
         nw95_iterated_comm_ub k,
         fun π hcomp =>
           ⟨(nw95_iterated_comm_lb k π hcomp).2.1,
            (nw95_superlinear_log_rank_separation k π hcomp).1,
            (nw95_superlinear_log_rank_separation k π hcomp).2.1,
            (nw95_superlinear_log_rank_separation k π hcomp).2.2⟩⟩,
      not_linear_log_rank_bound, not_real_linear_log_rank_bound⟩,
    ⟨fun n => ⟨eqMatrix_rank_eq n, (eqMatrix_comm_bounds n).1, (eqMatrix_comm_bounds n).2⟩,
      fun X Y _ _ _ _ M =>
        ⟨lovett_large_mono_rect_real_density M,
         lovett_root_rank_upper_bound M,
         lovett_partition_number_upper_bound M⟩,
      glmwz_log_rank_vs_cc_8_5⟩⟩

end PNP.LogRankVsCommNW95Atlas
