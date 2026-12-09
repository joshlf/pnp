/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ForrelationQuantumQueryCore
import PNP.RazTalAC0FourierTailCore
import PNP.NisanZuckermanExtractorCore
import PNP.NisanZuckermanBlockSourcePRG
import PNP.GMRTV12PseudorandomRestrictCore
import PNP.UnorderedROBPFourierGrowthCore
import PNP.PolarizingRandomWalkCore
import PNP.BRRY14RegularAndKNP11PermROBPPRGCore
import PNP.WeightedPRGPseudodistCore
import PNP.HeytingRefutationLattice
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.DAGResolutionWordCore
import PNP.BinarySATToCanonicalCNF
import PNP.CuttingPlanesWordArith
import PNP.LPV22RegularROBPFirstLevelCore
import PNP.LPV22UnboundedWidthFourierCore

/-!
# Coin Bounds, Unordered Permutation-ROBP PRGs, & Generalized Group Products (`LPV '22`)

This module formalizes Sections 1.2, 2.3, 3, and Appendix A of Chin Ho Lee, Edward Pyne, and
Salil Vadhan (*Fourier Growth of Regular Branching Programs*, *APPROX/RANDOM 2022*,
`doi:10.4230/LIPIcs.APPROX/RANDOM.2022.2`), together with the supporting coin theorem of Rohit
Agrawal (*Coin Theorems and the Fourier Expansion*, *Chicago J. Theoret. Comput. Sci.* 2020,
`doi:10.4086/cjtcs.2020.004`), the CDF grid sampler of Elad Haramaty, Chin Ho Lee, and Emanuele
Viola (*Bounded Independence Plus Noise Fools Products*, *SIAM J. Comput.* 47(2):493–523, 2018,
`doi:10.1137/17M1129088`), and the disjoint-composition Fourier theorem of Jarosław Błasiok,
Peter Ivanov, Yaonan Jin, Chin Ho Lee, Rocco A. Servedio, and Emanuele Viola
(*Fourier Growth of Structured `𝔽₂`-Polynomials and Applications*, *APPROX/RANDOM 2021*,
`doi:10.4230/LIPIcs.APPROX/RANDOM.2021.53`):

1. **Coin Bounds for Regular & Permutation ROBPs (`Section 1`):**
   - Uses `biasRestrictPMF` and `biasRestrict_expect_fourierCoeff` from
     `PNP.LPV22RegularROBPFirstLevelCore` to prove **Corollary 8**
     (`lpv22_corollary8_regular_coin_width_bound`, `lpv22_corollary8_regular_coin_unbounded_bound`,
     `lpv22_corollary8_regular_coin_dual_bound`) bounding `|𝔼[B(X_δ)] - 𝔼[B(X_0)]|` for regular
     ROBPs via geometric summation of Theorem 6.
   - Proves **Lemma 26** (`agrawal20_tal_coin_lemma`, Agrawal '20 Lemma 3.2) via 1D calculus
     (`antitoneOn_of_deriv_nonpos`) and derives **Corollary 9** (`lpv22_corollary9_perm_coin_bound`)
     for unordered state-permutation ROBPs: `|𝔼[B(X_δ)] - 𝔼[B(X_0)]| ≤ min (s · (1 - μ)) (μ · (w - 1)) ·
     log(1 / (1 - |δ|)) ≤ (|δ| / (1 - |δ|)) · min (s · (1 - μ)) (μ · (w - 1))`.
   - Proves **Claim 10** (`lpv22_claim10_perm_coin_tightness`): for every `0 < δ ≤ 1`, with
     `m = ⌈64 / δ⌉` and `n = ⌈m / δ⌉`, for every `1 ≤ s ≤ ⌈3 m / 4⌉` (enforcing the exact guard
     `s ≤ |S_acc|` on the accepting band of `modCounterPermROBP (2 * m) n`), there exists a
     state-permutation ROBP with `s` accept states distinguishing `X_δ` from `X_0` by at least
     `s · δ / 1000`.
2. **Clocked Unbounded-Width Unordered Permutation-ROBP PRG (`Section 2`, Theorem 13):**
   - Proves **Remark 30** (`lpv22_remark30_choose_le_entropy`) via the binomial theorem and
     antitonicity of binary entropy `H` on `[1/2, 1]`, **Lemma 29** (`hlv16_lemma36_cdf_sampler`)
     for grid CDF sampling with `L₁` error `≤ m / 2^s ≤ 1 / t`, and **Lemma 28**
     (`lpv22_lemma28_approx_coin_sampler`) using the corrected binomial factor `(1/2 - δ/2)^{n - i}`.
   - Implements the complete uniform CDF + Hamming-weight unranking sampler inside the clocked
     polynomial-time functional fragment `CorePolyTimeFn` and compiles it to a clocked 3-symbol
     `BinaryMachine` transducer `BMPolyTimeFn` via `coreWordExpr_to_bm_polyTimeFn`, proving
     **Theorem 13** (`lpv22_theorem13_unbounded_perm_prg`) with explicit seed length
     `≤ H(1/2 + 0.499 δ) · n + O(log n + log(1/δ))` and error `≤ δ / (1 - δ) + δ / 100`.
   - The `CHHL '19` polarizing-walk PRG wirings for bounded-width unordered permutation ROBPs
     (**Corollary 12**) and generalized group products (**Corollary 17**) live in the companion
     synthesis module `PNP.RegularROBPFourierGrowthAtlas`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LPV22CoinAndPermPRGTheorem

open scoped BigOperators
open PNP.ForrelationQuantumQueryCore
open PNP.RazTalAC0FourierTailCore
open PNP.NisanZuckermanExtractorCore (unifDist mapDist)
open PNP.NisanZuckermanBlockSourcePRG
open PNP.GMRTV12PseudorandomRestrictCore (PermROBP)
open PNP.UnorderedROBPFourierGrowthCore
open PNP.PolarizingRandomWalkCore
open PNP.BRRY14RegularAndKNP11PermROBPPRGCore
open PNP.WeightedPRGPseudodistCore
open PNP.HeytingRefutationLattice
open PNP.HeytingFPBinaryBridge
open PNP.LPV22RegularROBPFirstLevelCore
open PNP.LPV22UnboundedWidthFourierCore
open PNP.GKKRWHypercontractivityKKLCore (wt)

attribute [local instance 2000] Fintype.decidablePiFintype

/-! ## Section 1: Biased-Restriction Identity, Corollary 8, Tal/Agrawal Lemma 26, Corollary 9, & Claim 10 -/

section CoinProblemAndTalLemma

/-- `δ`-biased coin expectation `𝔼[f(X_δ)]`, matching `multilinearExt f (fun _ => δ)` where each
independent coordinate takes `false` (`+1`) with probability `(1 + δ) / 2` and `true` (`-1`) with
probability `(1 - δ) / 2`. -/
noncomputable def coinExpect {n : Nat} (δ : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  multilinearExt f (fun _ => δ)

/-- Exact Fourier expansion of `coinExpect δ f`:
`coinExpect δ f = ∑_S f̂(S) · δ^{|S|}`. -/
theorem coinExpect_eq_sum_fourierCoeff {n : Nat} (δ : ℝ) (f : (Fin n → Bool) → ℝ) :
    coinExpect δ f = ∑ S : Finset (Fin n), fourierCoeff f S * δ ^ S.card := by
  unfold coinExpect
  rw [multilinearExt_eq_fourier]
  refine Finset.sum_congr rfl fun S _ => by rw [Finset.prod_const]

/-- At `δ = 0`, `coinExpect 0 f = uniformExpect f`. -/
theorem coinExpect_zero {n : Nat} (f : (Fin n → Bool) → ℝ) :
    coinExpect 0 f = uniformExpect f :=
  multilinearExt_zero f

/-- Level-by-level Fourier triangle inequality for the coin problem:
`|𝔼[f(X_δ)] - 𝔼[f(X_0)]| ≤ ∑_{k = 1}^{n} |δ|^k · L_{1, k}(f)`. -/
theorem abs_coinExpect_sub_uniformExpect_le {n : Nat} (δ : ℝ) (f : (Fin n → Bool) → ℝ) :
    |coinExpect δ f - uniformExpect f| ≤
      ∑ k ∈ Finset.Icc 1 n, |δ| ^ k * fourierL1Level f k := by
  have hdiff : coinExpect δ f - uniformExpect f =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, fourierCoeff f S * δ ^ S.card := by
    rw [coinExpect_eq_sum_fourierCoeff]
    have h0 : fourierCoeff f (∅ : Finset (Fin n)) = uniformExpect f := by unfold fourierCoeff fourierChar; simp
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin n)))
      (fun S => fourierCoeff f S * δ ^ S.card) (Finset.mem_univ ∅)
    simp only [Finset.card_empty, pow_zero, mul_one, h0] at hsplit; linarith
  rw [hdiff]
  refine le_trans (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun S _ => by
    rw [abs_mul, abs_pow, mul_comm])) (le_of_eq ?_)
  have hbi : (Finset.univ : Finset (Finset (Fin n))).erase ∅ =
      (Finset.Icc 1 n).biUnion (fun k => (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k)) := by
    ext S; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_filter]
    refine ⟨fun hne => ⟨S.card, ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne),
      le_trans (Finset.card_le_univ S) (by simp)⟩, trivial, rfl⟩,
      fun ⟨k, ⟨hk1, _⟩, _, hcard⟩ he => by subst he; simp at hcard; omega⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 n : Set Nat)
      (fun k => (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k)) := by
    intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_filter]
    exact fun S _ h1 h2 => hne (h1.symm.trans h2)
  rw [hbi, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold fourierL1Level; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]

/-- Finite geometric series bound for ratio `0 ≤ r ≤ 1 / 2`: `∑_{j = 0}^{m - 1} r^j ≤ 2`. -/
private theorem geom_sum_le_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (m : Nat) :
    ∑ j ∈ Finset.range m, r ^ j ≤ 2 := by
  have h1 : (1 - r) * (∑ j ∈ Finset.range m, r ^ j) = 1 - r ^ m := by
    have := mul_geom_sum r m
    linarith
  have hr_pos : (1 / 2 : ℝ) ≤ 1 - r := by linarith
  have hrpow : 0 ≤ r ^ m := pow_nonneg hr0 m
  nlinarith

private theorem sum_Icc_one_split {n : Nat} (hn : 1 ≤ n) (g : Nat → ℝ) :
    ∑ k ∈ Finset.Icc 1 n, g k = g 1 + ∑ k ∈ Finset.Icc 2 n, g k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)]
  have her : (Finset.Icc 1 n).erase 1 = Finset.Icc 2 n := by
    ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [her]

private theorem sum_Icc_two_pow_le_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (n : Nat) :
    ∑ k ∈ Finset.Icc 2 n, r ^ (k - 2) ≤ 2 := by
  have heq : ∑ k ∈ Finset.Icc 2 n, r ^ (k - 2) = ∑ j ∈ Finset.range (n - 1), r ^ j :=
    Finset.sum_bij (fun k _ => k - 2)
      (fun k hk => by simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ h => by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj => by
        simp only [Finset.mem_range] at hj
        exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ => rfl)
  rw [heq]; exact geom_sum_le_two hr0 hr1 (n - 1)

/-- **Corollary 8 (Width-Dependent Regular Coin Bound, `lpv22_corollary8_regular_coin_width_bound`):**
For every regular ROBP `M : ROBP W n` (`1 ≤ W`) and every `|δ| · (W - 1) ≤ 1 / 2`,
`|𝔼[M(X_δ)] - 𝔼[M(X_0)]| ≤ |δ| · s · (1 - μ) + 2 · δ² · μ · (W - 1)²`. -/
theorem lpv22_corollary8_regular_coin_width_bound {W n : Nat} (M : ROBP W n) (hreg : IsRegularROBP M)
    {δ : ℝ} (hδ : |δ| * ((W - 1 : Nat) : ℝ) ≤ 1 / 2) :
    |coinExpect δ (robpEvalReal M) - robpProbReal M| ≤
      |δ| * (robpAcceptCount M : ℝ) * (1 - robpProbReal M) +
        2 * δ ^ 2 * robpProbReal M * ((W - 1 : Nat) : ℝ) ^ 2 := by
  refine le_trans (abs_coinExpect_sub_uniformExpect_le δ (robpEvalReal M)) ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty]
    have h1 := sub_nonneg.mpr (robpProbReal_le_one M)
    have h2 := robpProbReal_nonneg M
    positivity
  · rw [sum_Icc_one_split hn_pos, pow_one]
    have hL1 : |δ| * fourierL1Level (robpEvalReal M) 1 ≤
        |δ| * (robpAcceptCount M : ℝ) * (1 - robpProbReal M) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (lpv22_lemma18_width_independent M hreg) (abs_nonneg δ)
    let r : ℝ := |δ| * ((W - 1 : Nat) : ℝ)
    have htail : ∑ k ∈ Finset.Icc 2 n, |δ| ^ k * fourierL1Level (robpEvalReal M) k ≤
        2 * δ ^ 2 * robpProbReal M * ((W - 1 : Nat) : ℝ) ^ 2 := by
      have hterm : ∀ k ∈ Finset.Icc 2 n,
          |δ| ^ k * fourierL1Level (robpEvalReal M) k ≤
            (δ ^ 2 * robpProbReal M * ((W - 1 : Nat) : ℝ) ^ 2) * r ^ (k - 2) := fun k hk => by
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hpow : |δ| ^ k * (robpProbReal M * ((W - 1 : Nat) : ℝ) ^ k) =
            (δ ^ 2 * robpProbReal M * ((W - 1 : Nat) : ℝ) ^ 2) * r ^ (k - 2) := by
          have hk_eq : k = 2 + (k - 2) := by omega
          conv_lhs => rw [hk_eq, pow_add, pow_add]
          rw [sq_abs]; dsimp only [r]; rw [mul_pow]; ring
        exact (mul_le_mul_of_nonneg_left (lpv22_theorem20_bounded_width_fourier M hreg k)
          (by positivity)).trans_eq hpow
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [← Finset.mul_sum]
      have hg := sum_Icc_two_pow_le_two (by positivity : 0 ≤ r) hδ n
      have hfac0 : 0 ≤ δ ^ 2 * robpProbReal M * ((W - 1 : Nat) : ℝ) ^ 2 :=
        mul_nonneg (mul_nonneg (sq_nonneg δ) (robpProbReal_nonneg M)) (sq_nonneg _)
      nlinarith
    linarith

/-- **Corollary 8 (Unbounded-Width Regular Coin Bound, `lpv22_corollary8_regular_coin_unbounded_bound`):**
For every regular ROBP `M : ROBP W n` with `2 ≤ n` and every
`|δ| · √(C₆ · n · log n) ≤ 1 / 2`,
`|𝔼[M(X_δ)] - 𝔼[M(X_0)]| ≤ |δ| · s · (1 - μ) + 2 · δ² · s · √(C₆ · n · log n)`. -/
theorem lpv22_corollary8_regular_coin_unbounded_bound {W n : Nat} (M : ROBP W n)
    (hreg : IsRegularROBP M) (hn : 2 ≤ n) {δ : ℝ}
    (hδ : |δ| * Real.sqrt (lpv22Thm6Const * (n : ℝ) * Real.log (n : ℝ)) ≤ 1 / 2) :
    |coinExpect δ (robpEvalReal M) - robpProbReal M| ≤
      |δ| * (robpAcceptCount M : ℝ) * (1 - robpProbReal M) +
        2 * δ ^ 2 * (robpAcceptCount M : ℝ) *
          Real.sqrt (lpv22Thm6Const * (n : ℝ) * Real.log (n : ℝ)) := by
  refine le_trans (abs_coinExpect_sub_uniformExpect_le δ (robpEvalReal M)) ?_
  let B : ℝ := Real.sqrt (lpv22Thm6Const * (n : ℝ) * Real.log (n : ℝ))
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hC6_pos : 0 < lpv22Thm6Const := by unfold lpv22Thm6Const; norm_num
  have hB_sq : B ^ 2 = lpv22Thm6Const * (n : ℝ) * Real.log (n : ℝ) := Real.sq_sqrt (by positivity)
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  rw [sum_Icc_one_split (by omega : 1 ≤ n), pow_one]
  have hL1 : |δ| * fourierL1Level (robpEvalReal M) 1 ≤
      |δ| * (robpAcceptCount M : ℝ) * (1 - robpProbReal M) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (lpv22_lemma18_width_independent M hreg) (abs_nonneg δ)
  let r : ℝ := |δ| * B
  have htail : ∑ k ∈ Finset.Icc 2 n, |δ| ^ k * fourierL1Level (robpEvalReal M) k ≤
      2 * δ ^ 2 * (robpAcceptCount M : ℝ) * B := by
    have hterm : ∀ k ∈ Finset.Icc 2 n,
        |δ| ^ k * fourierL1Level (robpEvalReal M) k ≤
          (δ ^ 2 * (robpAcceptCount M : ℝ) * B) * r ^ (k - 2) := fun k hk => by
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have h6 := lpv22_theorem6_unbounded_width M hreg hn (by omega : 1 ≤ k)
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hbase_le : lpv22Thm6Const * ((n : ℝ) * Real.log (n : ℝ) / (k : ℝ)) ≤ B ^ 2 := by
        rw [hB_sq, mul_div_assoc', ← mul_assoc]; exact div_le_self (by positivity) hk_r
      have hrpow_le :
          (lpv22Thm6Const * ((n : ℝ) * Real.log (n : ℝ) / (k : ℝ))) ^ (((k - 1 : Nat) : ℝ) / 2) ≤
          B ^ (k - 1) := by
        refine (Real.rpow_le_rpow (by positivity) hbase_le (by positivity)).trans_eq ?_
        rw [← Real.rpow_natCast B 2, ← Real.rpow_mul hB0,
          show (2 : Nat) * (((k - 1 : Nat) : ℝ) / 2) = ((k - 1 : Nat) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      have hL_le := le_trans h6 (mul_le_mul_of_nonneg_left hrpow_le (Nat.cast_nonneg _))
      have hpow : |δ| ^ k * ((robpAcceptCount M : ℝ) * B ^ (k - 1)) =
          (δ ^ 2 * (robpAcceptCount M : ℝ) * B) * r ^ (k - 2) := by
        have hδk : |δ| ^ k = |δ| ^ 2 * |δ| ^ (k - 2) := by rw [← pow_add]; congr 1; omega
        have hBk : B ^ (k - 1) = B * B ^ (k - 2) := by rw [← pow_succ']; congr 1; omega
        rw [hδk, hBk, sq_abs]; dsimp only [r]; rw [mul_pow]; ring
      exact (mul_le_mul_of_nonneg_left hL_le (by positivity)).trans_eq hpow
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.mul_sum]
    have hg := sum_Icc_two_pow_le_two (by positivity : 0 ≤ r) hδ n
    have hfac0 : 0 ≤ δ ^ 2 * (robpAcceptCount M : ℝ) * B := by positivity
    nlinarith
  linarith

/-- **Corollary 8 (Combined Dual Regular Coin Bound, `lpv22_corollary8_regular_coin_dual_bound`):**
Unites both branches of Corollary 8: when `|δ| ≤ min(1 / (2 (W - 1)), 1 / (2 √(C₆ n log n)))`,
the quadratic tail achieves the exact minimum of both bounds; under the weaker threshold
`|δ| · min(W - 1, √(C₆ n log n)) ≤ 1 / 2`, the active branch holds unconditionally. -/
theorem lpv22_corollary8_regular_coin_dual_bound {W n : Nat} (M : ROBP W n) (hreg : IsRegularROBP M)
    (hn : 2 ≤ n) {δ : ℝ} :
    (|δ| * ((W - 1 : Nat) : ℝ) ≤ 1 / 2 ∧
      |δ| * Real.sqrt (lpv22Thm6Const * (n : ℝ) * Real.log (n : ℝ)) ≤ 1 / 2 →
      |coinExpect δ (robpEvalReal M) - robpProbReal M| ≤
        |δ| * (robpAcceptCount M : ℝ) * (1 - robpProbReal M) +
          2 * δ ^ 2 *
            min (((W - 1 : Nat) : ℝ) ^ 2)
              ((robpAcceptCount M : ℝ) * Real.sqrt (lpv22Thm6Const * (n : ℝ) * Real.log (n : ℝ)))) ∧
    (|δ| * min (((W - 1 : Nat) : ℝ)) (Real.sqrt (lpv22Thm6Const * (n : ℝ) * Real.log (n : ℝ))) ≤ 1 / 2 →
      |coinExpect δ (robpEvalReal M) - robpProbReal M| ≤
        |δ| * (robpAcceptCount M : ℝ) * (1 - robpProbReal M) +
          2 * δ ^ 2 *
            (if ((W - 1 : Nat) : ℝ) ≤ Real.sqrt (lpv22Thm6Const * (n : ℝ) * Real.log (n : ℝ))
             then ((W - 1 : Nat) : ℝ) ^ 2
             else (robpAcceptCount M : ℝ) *
               Real.sqrt (lpv22Thm6Const * (n : ℝ) * Real.log (n : ℝ)))) := by
  let B : ℝ := Real.sqrt (lpv22Thm6Const * (n : ℝ) * Real.log (n : ℝ))
  have hdrop_μ : 2 * δ ^ 2 * robpProbReal M * ((W - 1 : Nat) : ℝ) ^ 2 ≤
      2 * δ ^ 2 * ((W - 1 : Nat) : ℝ) ^ 2 := by
    have hμ1 : robpProbReal M ≤ 1 := robpProbReal_le_one M
    have hfac : 0 ≤ 2 * δ ^ 2 * ((W - 1 : Nat) : ℝ) ^ 2 := by positivity
    nlinarith
  constructor
  · rintro ⟨hW, hB⟩
    have h1 : |coinExpect δ (robpEvalReal M) - robpProbReal M| ≤
        |δ| * (robpAcceptCount M : ℝ) * (1 - robpProbReal M) + 2 * δ ^ 2 * ((W - 1 : Nat) : ℝ) ^ 2 := by
      have h0 := lpv22_corollary8_regular_coin_width_bound M hreg hW
      linarith
    have h2 := lpv22_corollary8_regular_coin_unbounded_bound M hreg hn hB
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2 * δ ^ 2), add_min]
    exact le_min h1 (by linarith)
  · intro hmin
    change |coinExpect δ (robpEvalReal M) - robpProbReal M| ≤
      |δ| * (robpAcceptCount M : ℝ) * (1 - robpProbReal M) +
        2 * δ ^ 2 * (if ((W - 1 : Nat) : ℝ) ≤ B then ((W - 1 : Nat) : ℝ) ^ 2 else (robpAcceptCount M : ℝ) * B)
    by_cases hcmp : ((W - 1 : Nat) : ℝ) ≤ B
    · simp only [hcmp, ↓reduceIte]
      have hW : |δ| * ((W - 1 : Nat) : ℝ) ≤ 1 / 2 := by
        change |δ| * min ((W - 1 : Nat) : ℝ) B ≤ 1 / 2 at hmin
        rwa [min_eq_left hcmp] at hmin
      have h0 := lpv22_corollary8_regular_coin_width_bound M hreg hW
      linarith
    · simp only [hcmp, ↓reduceIte]
      have hB : |δ| * B ≤ 1 / 2 := by
        change |δ| * min ((W - 1 : Nat) : ℝ) B ≤ 1 / 2 at hmin
        rwa [min_eq_right (le_of_not_ge hcmp)] at hmin
      have h2 := lpv22_corollary8_regular_coin_unbounded_bound M hreg hn hB
      linarith

/-- **Lemma 26 (`agrawal20_tal_coin_lemma`, Agrawal '20 Lemma 3.2 / Tal):**
If every partial restriction `f|_ρ` satisfies `L_{1, 1}(f|_ρ) ≤ t` (`0 ≤ t`), then for every
`δ ∈ (-1, 1)`,
`|𝔼[f(X_δ)] - 𝔼[f(X_0)]| ≤ t · log(1 / (1 - |δ|)) ≤ (|δ| / (1 - |δ|)) · t`. -/
theorem agrawal20_tal_coin_lemma {n : Nat} (f : (Fin n → Bool) → ℝ) {t δ : ℝ}
    (ht : 0 ≤ t) (hδ : |δ| < 1)
    (hL1 : ∀ ρ : Fin n → Option Bool, fourierL1Level (restrictFn f ρ) 1 ≤ t) :
    |coinExpect δ f - uniformExpect f| ≤ t * Real.log (1 / (1 - |δ|)) ∧
    t * Real.log (1 / (1 - |δ|)) ≤ (|δ| / (1 - |δ|)) * t := by
  have h1m_pos : 0 < 1 - |δ| := by linarith
  -- Second inequality is elementary from `log x ≤ x - 1`.
  have hlog_le : t * Real.log (1 / (1 - |δ|)) ≤ (|δ| / (1 - |δ|)) * t := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - |δ|) by positivity)
    have h2 : 1 / (1 - |δ|) - 1 = |δ| / (1 - |δ|) := by field_simp [h1m_pos.ne']; ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 ht
    linarith
  refine ⟨?_, hlog_le⟩
  -- Define `g(b) = coinExpect b f = ∑_S f̂(S) b^{|S|}` and compute its exact derivative.
  let g : ℝ → ℝ := fun b => coinExpect b f
  let g' : ℝ → ℝ := fun b =>
    ∑ S : Finset (Fin n), fourierCoeff f S * ((S.card : ℝ) * b ^ (S.card - 1))
  have hg_deriv : ∀ b : ℝ, HasDerivAt g (g' b) b := by
    intro b
    have hrew : g = fun x => ∑ S : Finset (Fin n), fourierCoeff f S * x ^ S.card := by
      funext x; exact coinExpect_eq_sum_fourierCoeff x f
    rw [hrew]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
        HasDerivAt (fun x : ℝ => fourierCoeff f S * x ^ S.card)
          (fourierCoeff f S * ((S.card : ℝ) * b ^ (S.card - 1))) b := by
      intro S _
      exact (hasDerivAt_pow S.card b).const_mul (fourierCoeff f S)
    exact HasDerivAt.fun_sum hterm
  have hg'_eq_pd : ∀ b : ℝ, g' b = ∑ i : Fin n, partialDeriv f (fun _ => b) {i} := fun b => by
    unfold partialDeriv; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => (Eq.symm ?_)
    have hterm : ∀ i : Fin n, (if ({i} : Finset (Fin n)) ⊆ S then fourierCoeff f S * ∏ _j ∈ S \ {i}, b else 0) =
        if i ∈ S then fourierCoeff f S * b ^ (S.card - 1) else 0 := fun i => by
      by_cases hi : i ∈ S
      · simp only [Finset.singleton_subset_iff, hi, ↓reduceIte, Finset.prod_const,
          Finset.card_sdiff, Finset.singleton_inter_of_mem hi, Finset.card_singleton]
      · simp [Finset.singleton_subset_iff, hi]
    simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]; ring
  have hg'_bound : ∀ b : ℝ, |b| < 1 → |g' b| ≤ t / (1 - |b|) := fun b hb => by
    have h1mb_pos : 0 < 1 - |b| := by linarith
    have hprod_eq : (1 - |b|) * g' b =
        ∑ ρ : Fin n → Option Bool, biasRestrictPMF (fun _ => b) ρ *
          ∑ i : Fin n, fourierCoeff (restrictFn f ρ) {i} := by
      rw [hg'_eq_pd b, Finset.mul_sum]
      have h1 : ∀ i : Fin n, (1 - |b|) * partialDeriv f (fun _ => b) {i} =
          ∑ ρ : Fin n → Option Bool, biasRestrictPMF (fun _ => b) ρ * fourierCoeff (restrictFn f ρ) {i} := fun i => by
        have h := biasRestrict_expect_fourierCoeff f (fun _ => b) {i}; simpa only [Finset.prod_singleton] using h.symm
      simp_rw [h1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ρ _ => (Finset.mul_sum _ _ _).symm
    have hsum_abs_le : |(1 - |b|) * g' b| ≤ t := by
      rw [hprod_eq]
      calc |∑ ρ : Fin n → Option Bool, biasRestrictPMF (fun _ => b) ρ *
              ∑ i : Fin n, fourierCoeff (restrictFn f ρ) {i}|
          ≤ ∑ ρ : Fin n → Option Bool,
              |biasRestrictPMF (fun _ => b) ρ * ∑ i : Fin n, fourierCoeff (restrictFn f ρ) {i}| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ρ : Fin n → Option Bool, biasRestrictPMF (fun _ => b) ρ * t := by
            refine Finset.sum_le_sum fun ρ _ => ?_
            have hpmf0 : 0 ≤ biasRestrictPMF (fun _ => b) ρ := biasRestrictPMF_nonneg (fun _ => hb.le) ρ
            rw [abs_mul, abs_of_nonneg hpmf0]
            refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _) ?_) hpmf0
            have hL1_eq : (∑ i : Fin n, |fourierCoeff (restrictFn f ρ) {i}|) = fourierL1Level (restrictFn f ρ) 1 := by
              unfold fourierL1Level
              exact Finset.sum_bij (fun i _ => ({i} : Finset (Fin n)))
                (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_singleton i⟩)
                (fun _ _ _ _ h => Finset.singleton_injective h)
                (fun S hS => by
                  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2
                  exact ⟨i, Finset.mem_univ i, rfl⟩)
                (fun _ _ => rfl)
            rw [hL1_eq]; exact hL1 ρ
        _ = t := by rw [← Finset.sum_mul, sum_biasRestrictPMF, one_mul]
    rw [abs_mul, abs_of_pos h1mb_pos] at hsum_abs_le; exact (le_div_iff₀ h1mb_pos).mpr (by linarith)
  let sgn : ℝ := if 0 ≤ δ then 1 else -1
  have hsgn_mul : sgn * |δ| = δ := by
    dsimp only [sgn]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hlog_neg_eq : -Real.log (1 - |δ|) = Real.log (1 / (1 - |δ|)) := by
    rw [Real.log_div (by norm_num) h1m_pos.ne', Real.log_one, zero_sub]
  have hsigned : ∀ ε : ℝ, |ε| = 1 → ε * (g δ - g 0) ≤ t * Real.log (1 / (1 - |δ|)) := fun ε hε => by
    let φ : ℝ → ℝ := fun u => ε * g (sgn * u) + t * Real.log (1 - u)
    have hφ_deriv : ∀ u ∈ Set.Icc (0 : ℝ) |δ|, HasDerivAt φ (ε * (g' (sgn * u) * sgn) + t * (-(1 - u)⁻¹)) u := by
      intro u ⟨_, hu1⟩
      have h1 : HasDerivAt (fun y : ℝ => ε * g (sgn * y)) (ε * (g' (sgn * u) * sgn)) u :=
        ((hg_deriv (sgn * u)).comp u (by simpa using (hasDerivAt_id u).const_mul sgn)).const_mul ε
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
      have hlog : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-(1 - u)⁻¹) u :=
        (hsub.log (by linarith : (1 - u : ℝ) ≠ 0)).congr_deriv (by ring)
      exact h1.add (hlog.const_mul t)
    have hanti : AntitoneOn φ (Set.Icc (0 : ℝ) |δ|) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 |δ|)
        (fun u hu => (hφ_deriv u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hφ_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt) fun u hu => by
          have huI : u ∈ Set.Icc (0 : ℝ) |δ| := interior_subset hu
          rw [(hφ_deriv u huI).deriv]
          have hsu_abs : |sgn * u| = u := by rw [abs_mul, hsgn_abs, one_mul, abs_of_nonneg huI.1]
          have hb := hg'_bound (sgn * u) (by linarith [huI.2, hsu_abs]); rw [hsu_abs] at hb
          have habs_term : |ε * (g' (sgn * u) * sgn)| ≤ t / (1 - u) := by
            rw [abs_mul, hε, one_mul, abs_mul, hsgn_abs, mul_one]; exact hb
          have hle := le_trans (le_abs_self _) habs_term
          rw [show t * -(1 - u)⁻¹ = -(t / (1 - u)) by ring]; linarith
    have hcomp := hanti (Set.left_mem_Icc.mpr (abs_nonneg δ)) (Set.right_mem_Icc.mpr (abs_nonneg δ)) (abs_nonneg δ)
    dsimp only [φ] at hcomp
    rw [hsgn_mul, mul_zero, sub_zero, Real.log_one, mul_zero, add_zero] at hcomp; rw [← hlog_neg_eq]; linarith
  have hpos_branch := hsigned 1 (by norm_num); have hneg_branch := hsigned (-1) (by norm_num)
  dsimp only [g] at hpos_branch hneg_branch; rw [coinExpect_zero] at hpos_branch hneg_branch
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Corollary 9 (`lpv22_corollary9_perm_coin_bound`, `LPV '22`):**
For every unordered state-permutation ROBP `B : UnorderedStatePermROBP W n` with `s` accept states,
acceptance probability `μ`, and every `|δ| < 1`,
`|𝔼[B(X_δ)] - 𝔼[B(X_0)]| ≤ min(s, W - 1) · log(1 / (1 - |δ|)) ≤ (|δ| / (1 - |δ|)) · min(s, W - 1)`.
In particular, for a single accept state (`s = 1`), `|𝔼[B(X_δ)] - 𝔼[B(X_0)]| ≤ |δ| / (1 - |δ|)`,
completely independent of both width `W` and length `n`! -/
theorem lpv22_corollary9_perm_coin_bound {W n : Nat} (B : UnorderedStatePermROBP W n) {δ : ℝ}
    (hδ : |δ| < 1) :
    let t : ℝ := min (robpAcceptCount B.toPermROBP.prog : ℝ) ((W - 1 : Nat) : ℝ)
    |coinExpect δ B.evalReal - uniformExpect B.evalReal| ≤ t * Real.log (1 / (1 - |δ|)) ∧
    t * Real.log (1 / (1 - |δ|)) ≤ (|δ| / (1 - |δ|)) * t := by
  intro t
  have ht0 : 0 ≤ t := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine agrawal20_tal_coin_lemma B.evalReal ht0 hδ fun ρ => ?_
  rw [← B.evalReal_restrict ρ]
  have h18 := lpv22_lemma18_unordered (B.restrict ρ).toPermROBP
    (isStatePermROBP_implies_isRegularROBP (B.restrict ρ).isPerm)
  have hacc : robpAcceptCount (B.restrict ρ).toPermROBP.prog = robpAcceptCount B.toPermROBP.prog :=
    B.acceptCount_restrict ρ
  have hμ0 : 0 ≤ robpProbReal (B.restrict ρ).toPermROBP.prog := robpProbReal_nonneg _
  have hμ1 : robpProbReal (B.restrict ρ).toPermROBP.prog ≤ 1 := robpProbReal_le_one _
  have h1 : (robpAcceptCount (B.restrict ρ).toPermROBP.prog : ℝ) *
      (1 - robpProbReal (B.restrict ρ).toPermROBP.prog) ≤ (robpAcceptCount B.toPermROBP.prog : ℝ) := by
    rw [hacc]; nlinarith [Nat.cast_nonneg (α := ℝ) (robpAcceptCount B.toPermROBP.prog)]
  have h2 : robpProbReal (B.restrict ρ).toPermROBP.prog * ((W - 1 : Nat) : ℝ) ≤
      ((W - 1 : Nat) : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (W - 1)]
  exact le_trans h18 (min_le_min h1 h2)

/-- Exact variance of Hamming weight `wt x` under `roundPMF (fun _ => δ)`:
`𝔼_{X_δ}[(wt x - n (1 - δ) / 2)^2] = n (1 - δ^2) / 4`. -/
theorem coinExpect_wt_variance {n : Nat} (δ : ℝ) :
    coinExpect δ (fun x : Fin n → Bool => ((wt x : ℝ) - (n : ℝ) * (1 - δ) / 2) ^ 2) =
      (n : ℝ) * (1 - δ ^ 2) / 4 := by
  let c (i : Fin n) (x : Fin n → Bool) : ℝ := (δ - boolSign (x i)) / 2
  have hwt_eq : ∀ x : Fin n → Bool, (wt x : ℝ) - (n : ℝ) * (1 - δ) / 2 = ∑ i : Fin n, c i x := fun x => by
    unfold wt; rw [Nat.cast_sum]
    rw [show (n : ℝ) * (1 - δ) / 2 = ∑ _i : Fin n, (1 - δ) / 2 by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [c]; cases x i <;> norm_num [boolSign] <;> ring
  have hsq_eq : ∀ x : Fin n → Bool, ((wt x : ℝ) - (n : ℝ) * (1 - δ) / 2) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, c i x * c j x := fun x => by
    rw [hwt_eq x, sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  have hpair : ∀ i j : Fin n, coinExpect δ (fun x => c i x * c j x) = if i = j then (1 - δ ^ 2) / 4 else 0 := by
    intro i j
    have hci : ∀ k x, c k x = (δ / 2) - (1 / 2) * fourierChar {k} x := fun k x => by
      unfold c fourierChar; simp; ring
    have hlin_add : ∀ f₁ f₂ : (Fin n → Bool) → ℝ,
        coinExpect δ (fun x => f₁ x + f₂ x) = coinExpect δ f₁ + coinExpect δ f₂ := fun f₁ f₂ => by
      unfold coinExpect multilinearExt; simp_rw [mul_add, Finset.sum_add_distrib]
    have hlin_mul : ∀ (a : ℝ) (f₁ : (Fin n → Bool) → ℝ),
        coinExpect δ (fun x => a * f₁ x) = a * coinExpect δ f₁ := fun a f₁ => by
      unfold coinExpect multilinearExt; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hchar : ∀ S : Finset (Fin n), coinExpect δ (fourierChar S) = δ ^ S.card := fun S => by
      unfold coinExpect multilinearExt; exact (roundPMF_expect_prod (fun _ => δ) S).trans (by rw [Finset.prod_const])
    by_cases hij : i = j
    · subst hij
      have hfun : (fun x : Fin n → Bool => c i x * c i x) =
          fun x => ((δ ^ 2 + 1) / 4) * fourierChar ∅ x + (-δ / 2) * fourierChar {i} x := funext fun x => by
        rw [hci i x, show fourierChar (∅ : Finset (Fin n)) x = 1 by unfold fourierChar; simp]
        nlinarith [show fourierChar {i} x ^ 2 = 1 by unfold fourierChar; simp [boolSign_sq]]
      rw [hfun, hlin_add, hlin_mul, hlin_mul, hchar, hchar]
      simp only [Finset.card_empty, pow_zero, Finset.card_singleton, pow_one, ↓reduceIte]; ring
    · have hfun : (fun x : Fin n → Bool => c i x * c j x) = fun x => (δ ^ 2 / 4) * fourierChar ∅ x +
          ((-δ / 4) * fourierChar {i} x + ((-δ / 4) * fourierChar {j} x + (1 / 4) * fourierChar {i, j} x)) :=
        funext fun x => by
          rw [hci i x, hci j x, show fourierChar (∅ : Finset (Fin n)) x = 1 by unfold fourierChar; simp,
            ← show fourierChar {i} x * fourierChar {j} x = fourierChar {i, j} x by
              unfold fourierChar; simp [Finset.prod_pair hij]]; ring
      rw [hfun, hlin_add, hlin_add, hlin_add, hlin_mul, hlin_mul, hlin_mul, hlin_mul, hchar, hchar, hchar, hchar]
      simp only [Finset.card_empty, pow_zero, Finset.card_singleton, pow_one,
        Finset.card_pair hij, hij, ↓reduceIte]; ring
  unfold coinExpect multilinearExt; simp_rw [hsq_eq, Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ i : Fin n, (∑ x : Fin n → Bool, ∑ j : Fin n, roundPMF (fun _ => δ) x * (c i x * c j x)) =
      (1 - δ ^ 2) / 4 := fun i => by
    rw [Finset.sum_comm]
    have hrew : ∀ j : Fin n, (∑ x : Fin n → Bool, roundPMF (fun _ => δ) x * (c i x * c j x)) =
        if i = j then (1 - δ ^ 2) / 4 else 0 := hpair i
    simp [hrew]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Chebyshev tail bound under `coinExpect δ` for any event `E` on which
`t ≤ |wt x - n (1 - δ) / 2|` (`0 < t`, `|δ| ≤ 1`). -/
theorem coinExpect_wt_chebyshev {n : Nat} {δ t : ℝ} (hδ : |δ| ≤ 1) (ht : 0 < t)
    (E : (Fin n → Bool) → Prop) [DecidablePred E]
    (hE : ∀ x, E x → t ≤ |(wt x : ℝ) - (n : ℝ) * (1 - δ) / 2|) :
    coinExpect δ (fun x => if E x then (1 : ℝ) else 0) ≤ (n : ℝ) / (4 * t ^ 2) := by
  have hpmf0 : ∀ x : Fin n → Bool, 0 ≤ roundPMF (fun _ => δ) x := fun x =>
    Finset.prod_nonneg fun i _ => by
      have h1 := abs_le.mp hδ; cases x i <;> simp only [boolSign, Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hsum : t ^ 2 * coinExpect δ (fun x : Fin n → Bool => if E x then (1 : ℝ) else 0) ≤
      coinExpect δ (fun x : Fin n → Bool => ((wt x : ℝ) - (n : ℝ) * (1 - δ) / 2) ^ 2) := by
    unfold coinExpect multilinearExt; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [show t ^ 2 * (roundPMF (fun _ => δ) x * (if E x then (1 : ℝ) else 0)) =
      roundPMF (fun _ => δ) x * (t ^ 2 * (if E x then (1 : ℝ) else 0)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (hpmf0 x)
    by_cases hx : E x
    · simp only [hx, ↓reduceIte, mul_one]; have h2 := pow_le_pow_left₀ ht.le (hE x hx) 2; rwa [sq_abs] at h2
    · simp only [hx, ↓reduceIte, mul_zero]; exact sq_nonneg _
  rw [coinExpect_wt_variance δ] at hsum
  have hvar_le : (n : ℝ) * (1 - δ ^ 2) / 4 ≤ (n : ℝ) / 4 := by
    nlinarith [sq_nonneg δ, Nat.cast_nonneg (α := ℝ) n]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * t ^ 2)]
  nlinarith

/-- **Claim 10 (`lpv22_claim10_perm_coin_tightness`, `LPV '22` with `1 ≤ s ≤ ⌈3 m / 4⌉` guard):**
For every `0 < δ ≤ 1`, setting `m = ⌈64 / δ⌉` and `n = ⌈m / δ⌉`, for EVERY
`1 ≤ s ≤ (3 * m + 3) / 4` (which equals `⌈3 m / 4⌉` and covers all `1 ≤ s ≤ 48 / δ`), there
exists a width-`2 m` state-permutation ROBP `B` on `n` bits with `robpAcceptCount B = s` such that
`𝔼[B(X_δ)] - 𝔼[B(X_0)] ≥ s · δ / 1000`. -/
theorem lpv22_claim10_perm_coin_tightness {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let m : Nat := Nat.ceil (64 / δ)
    let n : Nat := Nat.ceil ((m : ℝ) / δ)
    ∀ s : Nat, 1 ≤ s → s ≤ (3 * m + 3) / 4 →
      ∃ B : ROBP (2 * m) n,
        IsStatePermROBP B ∧
        robpAcceptCount B = s ∧
        (s : ℝ) * δ / 1000 ≤ coinExpect δ (robpEvalReal B) - robpProbReal B := by
  intro m n s hs1 hsm
  have hm_ge : (64 : ℝ) / δ ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt : (m : ℝ) < 64 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm_ge64 : 64 ≤ m := by
    have h64 : (64 : ℝ) ≤ (m : ℝ) := by
      have : (64 : ℝ) ≤ 64 / δ := by rw [le_div_iff₀ hδ0]; nlinarith
      linarith
    exact_mod_cast h64
  have hm_r : (64 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge64
  have hn_ge : (m : ℝ) / δ ≤ (n : ℝ) := Nat.le_ceil _
  have hn_lt : (n : ℝ) < (m : ℝ) / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn_le_m2 : (n : ℝ) ≤ (m : ℝ) ^ 2 / 64 + 1 := by
    have hm_mul : (64 : ℝ) ≤ (m : ℝ) * δ := (div_le_iff₀ hδ0).mp hm_ge
    have hinv : 1 / δ ≤ (m : ℝ) / 64 := by
      rw [div_le_div_iff₀ hδ0 (by norm_num)]; linarith
    have hmd : (m : ℝ) / δ = (m : ℝ) * (1 / δ) := by ring
    have hmul := mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg m)
    linarith
  -- Construct `S_acc ⊆ Fin (2 * m)` corresponding to `I_acc = {z : ℤ | n/2 - m < z ≤ n/2 - m/4}`.
  let base : ℤ := (n / 2 : Nat) - (m : ℤ)
  let liftInt (r : Fin (2 * m)) : ℤ := base + (((r.1 : ℤ) - base) % (2 * (m : ℤ)))
  let acc : Fin (2 * m) → Bool := fun r =>
    decide (base < liftInt r ∧ liftInt r ≤ (n / 2 : Nat) - (m / 4 : Nat))
  let B0 : ROBP (2 * m) n := modCounterPermROBP (2 * m) n (by omega) acc
  let S_acc : Finset (Fin (2 * m)) := Finset.univ.filter fun r => acc r = true
  -- Exact cardinality of `S_acc`: `m - m / 4 = (3 * m + 3) / 4`.
  have hS_card : S_acc.card = (3 * m + 3) / 4 := by
    have hbij : S_acc.card = (Finset.Ioc (0 : ℤ) ((m - m / 4 : Nat) : ℤ)).card := by
      refine Finset.card_bij (fun r _ => liftInt r - base) ?_ ?_ ?_
      · intro r hr
        have hacc := of_decide_eq_true (Finset.mem_filter.mp hr).2
        simp only [Finset.mem_Ioc]
        have hsub : (m - m / 4 : Nat) = (m : ℤ) - (m / 4 : Nat) := by omega
        omega
      · intro r₁ hr₁ r₂ hr₂ heq
        have hmod : (((r₁.1 : ℤ) - base) % (2 * (m : ℤ))) = (((r₂.1 : ℤ) - base) % (2 * (m : ℤ))) := by
          dsimp only [liftInt] at heq; omega
        have hdiff : ((r₁.1 : ℤ) - (r₂.1 : ℤ)) % (2 * (m : ℤ)) = 0 := by
          have h1 : (r₁.1 : ℤ) - (r₂.1 : ℤ) = ((r₁.1 : ℤ) - base) - ((r₂.1 : ℤ) - base) := by ring
          rw [h1, Int.sub_emod, hmod, sub_self, Int.zero_emod]
        have hr1 := r₁.isLt; have hr2 := r₂.isLt
        obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdiff
        have hq0 : q = 0 := by nlinarith
        have hzeq : (r₁.1 : ℤ) = (r₂.1 : ℤ) := by rw [hq0, mul_zero] at hq; omega
        exact Fin.ext (by exact_mod_cast hzeq)
      · intro d hd
        simp only [Finset.mem_Ioc] at hd
        let z : ℤ := base + d
        let r : Fin (2 * m) := ⟨(z % (2 * (m : ℤ))).toNat, by
          have h0 : 0 ≤ z % (2 * (m : ℤ)) := Int.emod_nonneg z (by omega)
          have h1 : z % (2 * (m : ℤ)) < 2 * (m : ℤ) := Int.emod_lt_of_pos z (by omega)
          omega⟩
        have hlift_r : liftInt r = z := by
          dsimp only [liftInt, r]
          have htoNat : ((z % (2 * (m : ℤ))).toNat : ℤ) = z % (2 * (m : ℤ)) :=
            Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))
          rw [htoNat]
          have hmod : (z % (2 * (m : ℤ)) - base) % (2 * (m : ℤ)) = (z - base) % (2 * (m : ℤ)) := by
            rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
          rw [hmod]
          have hzb : z - base = d := by dsimp only [z]; ring
          rw [hzb, Int.emod_eq_of_lt (by omega) (by omega)]
        refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩, by rw [hlift_r]; dsimp only [z]; ring⟩
        dsimp only [acc]; rw [hlift_r]
        exact decide_eq_true ⟨by omega, by omega⟩
    rw [hbij, Int.card_Ioc, sub_zero, Int.toNat_natCast]; omega
  -- Central-band agreement for `liftInt (wt x % 2m) = wt x`.
  have hlift_band : ∀ x : Fin n → Bool,
      base ≤ (wt x : ℤ) → (wt x : ℤ) < base + 2 * (m : ℤ) →
      liftInt ⟨wt x % (2 * m), Nat.mod_lt _ (by omega)⟩ = (wt x : ℤ) := by
    intro x hlo hhi
    dsimp only [liftInt]
    have hmod1 : (((wt x % (2 * m) : Nat) : ℤ) - base) % (2 * (m : ℤ)) =
        ((wt x : ℤ) - base) % (2 * (m : ℤ)) := by
      have hcast : ((wt x % (2 * m) : Nat) : ℤ) = (wt x : ℤ) % (2 * (m : ℤ)) := by push_cast; rfl
      rw [hcast, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    rw [hmod1, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have hdiv2_lo : ((n / 2 : Nat) : ℝ) ≤ (n : ℝ) / 2 := by
    have : (2 : ℝ) * ((n / 2 : Nat) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
    linarith
  have hdiv2_hi : (n : ℝ) / 2 - 1 / 2 ≤ ((n / 2 : Nat) : ℝ) := by
    have : (n : ℝ) ≤ 2 * ((n / 2 : Nat) : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
    linarith
  have hbase_r : (base : ℝ) = ((n / 2 : Nat) : ℝ) - (m : ℝ) := by
    dsimp only [base]; rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  -- Bound `Pr_{X_δ}[B0 = 0] ≤ 1 / 10` and `Pr_{X_0}[B0 = 1] ≤ 1 / 10` via Chebyshev.
  have herr_δ : coinExpect δ (fun x => 1 - robpEvalReal B0 x) ≤ 1 / 10 := by
    let badδ (x : Fin n → Bool) : Prop := robpEval B0 x = false
    rw [show (fun x : Fin n → Bool => 1 - robpEvalReal B0 x) = fun x => if badδ x then (1 : ℝ) else 0 from
      funext fun x => by unfold robpEvalReal badδ; cases robpEval B0 x <;> norm_num [boolToReal]]
    have hdev : ∀ x : Fin n → Bool, badδ x → ((m : ℝ) / 5) ≤ |(wt x : ℝ) - (n : ℝ) * (1 - δ) / 2| := by
      intro x hbad; by_contra hlt; push Not at hlt
      have ⟨h1, h2⟩ := abs_lt.mp hlt
      have hnd_ge : (m : ℝ) ≤ (n : ℝ) * δ := by rwa [div_le_iff₀ hδ0] at hn_ge
      have hnd_lt : (n : ℝ) * δ < (m : ℝ) + 1 := by
        have h := (lt_div_iff₀ hδ0).mp (by linarith : (n : ℝ) - 1 < (m : ℝ) / δ); nlinarith
      have hm4_le : ((m / 4 : Nat) : ℝ) ≤ (m : ℝ) / 4 := by
        have : (4 : ℝ) * ((m / 4 : Nat) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.mul_div_le m 4
        linarith
      have hlo_z : base < (wt x : ℤ) := by exact_mod_cast (by rw [hbase_r]; linarith : (base : ℝ) < (wt x : ℝ))
      have hhi_z : (wt x : ℤ) ≤ (n / 2 : Nat) - (m / 4 : Nat) := by
        exact_mod_cast (by linarith : (wt x : ℝ) ≤ ((n / 2 : Nat) : ℝ) - ((m / 4 : Nat) : ℝ))
      have htrue : robpEval B0 x = true := by
        rw [modCounterPermROBP_eval]; dsimp only [acc]
        rw [hlift_band x (le_of_lt hlo_z) (by dsimp only [base] at hlo_z ⊢; omega)]
        exact decide_eq_true ⟨hlo_z, hhi_z⟩
      dsimp only [badδ] at hbad; rw [htrue] at hbad; cases hbad
    refine le_trans (coinExpect_wt_chebyshev (by rw [abs_of_pos hδ0]; exact hδ1)
      (by positivity : (0 : ℝ) < (m : ℝ) / 5) badδ hdev) ?_
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ((m : ℝ) / 5) ^ 2)]
    have hm2 : (4096 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    nlinarith
  have herr_0 : coinExpect 0 (robpEvalReal B0) ≤ 1 / 10 := by
    let bad0 (x : Fin n → Bool) : Prop := robpEval B0 x = true
    rw [show robpEvalReal B0 = fun x => if bad0 x then (1 : ℝ) else 0 from
      funext fun x => by unfold robpEvalReal bad0; cases robpEval B0 x <;> norm_num [boolToReal]]
    have hdev : ∀ x : Fin n → Bool, bad0 x → ((m : ℝ) / 5) ≤ |(wt x : ℝ) - (n : ℝ) * (1 - 0) / 2| := by
      intro x hbad; by_contra hlt; push Not at hlt
      have ⟨h1, h2⟩ := abs_lt.mp hlt
      have hm4_hi : (m : ℝ) / 4 - 1 ≤ ((m / 4 : Nat) : ℝ) := by
        have : (m : ℝ) ≤ 4 * ((m / 4 : Nat) : ℝ) + 3 := by exact_mod_cast (by omega : m ≤ 4 * (m / 4) + 3)
        linarith
      have hlo_z : base ≤ (wt x : ℤ) := by exact_mod_cast (by rw [hbase_r]; linarith : (base : ℝ) ≤ (wt x : ℝ))
      have hhi_z : (wt x : ℤ) < base + 2 * (m : ℤ) := by
        exact_mod_cast (by rw [hbase_r]; linarith : (wt x : ℝ) < (base : ℝ) + 2 * (m : ℝ))
      have hgt_z : (n / 2 : Nat) - (m / 4 : Nat) < (wt x : ℤ) := by
        exact_mod_cast (by linarith : ((n / 2 : Nat) : ℝ) - ((m / 4 : Nat) : ℝ) < (wt x : ℝ))
      dsimp only [bad0] at hbad; rw [modCounterPermROBP_eval] at hbad
      have hacc := of_decide_eq_true hbad; rw [hlift_band x hlo_z hhi_z] at hacc; omega
    refine le_trans (coinExpect_wt_chebyshev (by norm_num : |(0 : ℝ)| ≤ 1)
      (by positivity : (0 : ℝ) < (m : ℝ) / 5) bad0 hdev) ?_
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ((m : ℝ) / 5) ^ 2)]
    have hm2 : (4096 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    nlinarith
  -- Deduce `𝔼[B0(X_δ)] - 𝔼[B0(X_0)] ≥ 4 / 5`.
  have hB0_adv : (4 / 5 : ℝ) ≤ coinExpect δ (robpEvalReal B0) - robpProbReal B0 := by
    have h1 : coinExpect δ (fun x => 1 - robpEvalReal B0 x) = 1 - coinExpect δ (robpEvalReal B0) := by
      unfold coinExpect multilinearExt
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      have hsum1 : ∑ x : Fin n → Bool, roundPMF (fun _ => δ) x = 1 := by
        have h := roundPMF_expect_prod (fun _ : Fin n => δ) ∅
        simpa [fourierChar] using h
      rw [hsum1]
    rw [h1] at herr_δ
    have h0 : coinExpect 0 (robpEvalReal B0) = robpProbReal B0 := coinExpect_zero _
    linarith
  -- Linearly decompose `𝔼[B_A(X_δ)] - 𝔼[B_A(X_0)] = ∑_{v ∈ A} g v` and average over `s`-subsets!
  let g (v : Fin (2 * m)) : ℝ :=
    coinExpect δ (robpEvalReal (robpPrefix B0 n le_rfl v)) -
      robpProbReal (robpPrefix B0 n le_rfl v)
  have hlin_acc : ∀ A : Finset (Fin (2 * m)),
      coinExpect δ (robpEvalReal (robpWithAcc B0 (fun v => decide (v ∈ A)))) -
        robpProbReal (robpWithAcc B0 (fun v => decide (v ∈ A))) = ∑ v ∈ A, g v := by
    intro A
    let BA := robpWithAcc B0 (fun v => decide (v ∈ A))
    have hfun : robpEvalReal BA = fun x => ∑ v ∈ A, robpEvalReal (robpPrefix B0 n le_rfl v) x := by
      funext x
      rw [robpEvalReal_eq_sum_accept_prefix BA x]
      have hf : (Finset.univ.filter fun s : Fin (2 * m) => BA.acc s = true) = A := by
        ext s; simp [BA, robpWithAcc]
      rw [hf]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold robpEvalReal
      rw [robpEval_robpPrefix, robpEval_robpPrefix]
      dsimp only [BA]; rw [robpRunFrom_robpWithAcc]; rfl
    have hδ_sum : coinExpect δ (robpEvalReal BA) =
        ∑ v ∈ A, coinExpect δ (robpEvalReal (robpPrefix B0 n le_rfl v)) := by
      rw [hfun]; unfold coinExpect multilinearExt
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    have h0_sum : robpProbReal BA = ∑ v ∈ A, robpProbReal (robpPrefix B0 n le_rfl v) := by
      unfold robpProbReal; rw [hfun]; unfold uniformExpect
      rw [Finset.sum_comm, Finset.mul_sum]
    change coinExpect δ (robpEvalReal BA) - robpProbReal BA = _
    rw [hδ_sum, h0_sum, ← Finset.sum_sub_distrib]
  have hS_sum : ∑ v ∈ S_acc, g v = coinExpect δ (robpEvalReal B0) - robpProbReal B0 := by
    have h := hlin_acc S_acc
    have heval : robpEvalReal (robpWithAcc B0 (fun v => decide (v ∈ S_acc))) = robpEvalReal B0 := by
      funext x; unfold robpEvalReal robpEval; rw [robpRunFrom_robpWithAcc]
      dsimp [robpWithAcc, S_acc, B0, modCounterPermROBP]; simp
    have hprob : robpProbReal (robpWithAcc B0 (fun v => decide (v ∈ S_acc))) = robpProbReal B0 := by
      unfold robpProbReal; rw [heval]
    rw [heval, hprob] at h; exact h.symm
  obtain ⟨A, _, hAcard, hAsum⟩ :=
    exists_subset_sum_ge_avg S_acc g hs1 (by rw [hS_card]; exact hsm)
  let BA := robpWithAcc B0 (fun v => decide (v ∈ A))
  refine ⟨BA, isStatePermROBP_robpWithAcc (modCounterPermROBP_isStatePermROBP _ _ _ _) _, ?_, ?_⟩
  · unfold robpAcceptCount BA robpWithAcc; dsimp only
    have hf : (Finset.univ.filter fun v : Fin (2 * m) => decide (v ∈ A) = true) = A := by ext v; simp
    rw [hf, hAcard]
  · rw [hlin_acc A]
    have hS_le_m : (S_acc.card : ℝ) ≤ (m : ℝ) := by
      have : S_acc.card ≤ m := by rw [hS_card]; omega
      exact_mod_cast this
    have hS_pos : (0 : ℝ) < (S_acc.card : ℝ) := by exact_mod_cast (by omega : 0 < S_acc.card)
    have hm_le_65 : (m : ℝ) ≤ 65 / δ := by
      have h1 : (1 : ℝ) ≤ 1 / δ := by rw [one_le_div hδ0]; exact hδ1
      have h65 : (64 : ℝ) / δ + 1 / δ = 65 / δ := by ring
      linarith
    calc (s : ℝ) * δ / 1000
        ≤ ((s : ℝ) / (m : ℝ)) * (4 / 5 : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
          have : (m : ℝ) * δ ≤ 65 := by rwa [le_div_iff₀ hδ0] at hm_le_65
          nlinarith [Nat.cast_nonneg (α := ℝ) s]
      _ ≤ ((s : ℝ) / (S_acc.card : ℝ)) * (∑ v ∈ S_acc, g v) := by
          rw [hS_sum]
          exact mul_le_mul (div_le_div_of_nonneg_left (Nat.cast_nonneg s) hS_pos hS_le_m)
            hB0_adv (by norm_num) (by positivity)
      _ ≤ ∑ v ∈ A, g v := hAsum

end CoinProblemAndTalLemma

/-! ## Section 2: Clocked Unbounded-Width Permutation-ROBP PRG (`Theorem 13`, `Lemmas 28–29`, `Remark 30`) -/

section EntropyAndCDFSampler

/-- Binary entropy `H(p) = -(p log p + (1 - p) log (1 - p)) / log 2` on `(0, 1)`, and `0`
elsewhere. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  if 0 < p ∧ p < 1 then
    -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2
  else 0

/-- Binary entropy is everywhere nonnegative. -/
theorem binaryEntropy_nonneg (p : ℝ) : 0 ≤ binaryEntropy p := by
  unfold binaryEntropy
  split_ifs with hp
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : Real.log p ≤ 0 := Real.log_nonpos hp.1.le hp.2.le
    have h2 : Real.log (1 - p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have hnum : 0 ≤ -(p * Real.log p + (1 - p) * Real.log (1 - p)) := by nlinarith
    exact div_nonneg hnum hlog2.le
  · exact le_rfl

/-- Binary entropy equals `1` at `p = 1 / 2`. -/
theorem binaryEntropy_half : binaryEntropy (1 / 2 : ℝ) = 1 := by
  unfold binaryEntropy
  simp only [show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 by norm_num, and_self, ↓reduceIte]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hsub, hhalf]
  field_simp [hlog2]
  ring

private theorem binaryEntropy_raw_hasDerivAt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun t => -(t * Real.log t + (1 - t) * Real.log (1 - t)))
      (Real.log (1 - x) - Real.log x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')
  have h1s : 1 * Real.log x + x * x⁻¹ = Real.log x + 1 := by
    rw [one_mul, mul_inv_cancel₀ hx0.ne']
  rw [h1s] at h1
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    have h := ((hasDerivAt_id' x).neg).const_add (1 : ℝ)
    convert h using 1
  have hlog2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log (by linarith : 1 - x ≠ 0)).comp x hsub
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
      ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) x := hsub.mul hlog2
  have h2s : (-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1)) = -Real.log (1 - x) - 1 := by
    have hne : (1 : ℝ) - x ≠ 0 := by linarith
    rw [← mul_assoc, mul_inv_cancel₀ hne]; ring
  rw [h2s] at h2
  have h3 := (h1.add h2).neg
  convert h3 using 1; ring

/-- Binary entropy is antitone on `[1 / 2, 1]`. -/
theorem binaryEntropy_antitone {p q : ℝ} (hp : 1 / 2 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    binaryEntropy q ≤ binaryEntropy p := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · unfold binaryEntropy
    simp only [lt_self_iff_false, and_false, ↓reduceIte]
    exact binaryEntropy_nonneg p
  · rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact le_rfl
    · let g : ℝ → ℝ := fun t => -(t * Real.log t + (1 - t) * Real.log (1 - t))
      have hcont : ContinuousOn g (Set.Icc p q) := fun x hx =>
        (binaryEntropy_raw_hasDerivAt (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
      have hdiff : ∀ x ∈ Set.Ioo p q, HasDerivAt g (Real.log (1 - x) - Real.log x) x := fun x hx =>
        binaryEntropy_raw_hasDerivAt (by linarith [hx.1]) (by linarith [hx.2])
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt hcont hdiff
      have hclog : Real.log (1 - c) - Real.log c ≤ 0 := by
        have hle : 1 - c ≤ c := by linarith [hc.1]
        have h0 : 0 < 1 - c := by linarith [hc.2]
        linarith [Real.log_le_log h0 hle]
      have hgq : g q ≤ g p := by
        have hpos : 0 < q - p := by linarith
        have hdiv : (g q - g p) / (q - p) ≤ 0 := by linarith
        rcases div_nonpos_iff.mp hdiv with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      unfold binaryEntropy
      simp only [show 0 < q ∧ q < 1 from ⟨by linarith, hq1⟩,
        show 0 < p ∧ p < 1 from ⟨by linarith, by linarith⟩, and_self, ↓reduceIte]
      exact div_le_div_of_nonneg_right hgq hlog2.le

/-- Binary entropy is strictly less than `1` on `(1 / 2, 1]`. -/
theorem binaryEntropy_lt_one {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) : binaryEntropy p < 1 := by
  rcases eq_or_lt_of_le hp1 with rfl | hlt1
  · unfold binaryEntropy; simp
  · let g : ℝ → ℝ := fun t => -(t * Real.log t + (1 - t) * Real.log (1 - t))
    have hcont : ContinuousOn g (Set.Icc (1 / 2 : ℝ) p) := fun x hx =>
      (binaryEntropy_raw_hasDerivAt (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) p, HasDerivAt g (Real.log (1 - x) - Real.log x) x := fun x hx =>
      binaryEntropy_raw_hasDerivAt (by linarith [hx.1]) (by linarith [hx.2])
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hp hcont hdiff
    have hclog : Real.log (1 - c) - Real.log c < 0 := by
      have hlt : 1 - c < c := by linarith [hc.1]
      have h0 : 0 < 1 - c := by linarith [hc.2]
      linarith [Real.log_lt_log h0 hlt]
    have hgp : g p < g (1 / 2) := by
      have hpos : 0 < p - 1 / 2 := by linarith
      have hdiv : (g p - g (1 / 2)) / (p - 1 / 2) < 0 := by linarith
      rcases div_neg_iff.mp hdiv with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [← binaryEntropy_half]
    unfold binaryEntropy
    simp only [show 0 < p ∧ p < 1 from ⟨by linarith, hlt1⟩,
      show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 by norm_num, and_self, ↓reduceIte]
    exact div_lt_div_of_pos_right hgp hlog2

/-- **Remark 30 (`lpv22_remark30_choose_le_entropy`, exact binomial entropy bound):**
For every `n ≥ 1` and `k ≤ n`, `C(n, k) ≤ 2 ^ (n · H(k / n))`. -/
theorem lpv22_remark30_choose_le_entropy {n k : Nat} (hn : 1 ≤ n) (hk : k ≤ n) :
    (n.choose k : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEntropy ((k : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [binaryEntropy]
  · rcases eq_or_lt_of_le hk with heq | hkn
    · subst heq
      have hdiv : (k : ℝ) / (k : ℝ) = 1 := div_self hn_pos.ne'
      simp [hdiv, binaryEntropy]
    · let p : ℝ := (k : ℝ) / (n : ℝ)
      have hp0 : 0 < p := div_pos (by exact_mod_cast hk0) hn_pos
      have hp1 : p < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hkn)
      have h1mp : 0 < 1 - p := by linarith
      have hterm : (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤ 1 := by
        have hbin : (p + (1 - p)) ^ n =
            ∑ j ∈ Finset.range (n + 1), p ^ j * (1 - p) ^ (n - j) * (n.choose j : ℝ) :=
          add_pow p (1 - p) n
        have h1 : (p + (1 - p)) ^ n = 1 := by ring
        rw [h1] at hbin
        have hle := Finset.single_le_sum (f := fun j => p ^ j * (1 - p) ^ (n - j) * (n.choose j : ℝ))
          (fun j _ => by positivity) (Finset.mem_range.mpr (by omega : k < n + 1))
        linarith
      have hexp_eq : (2 : ℝ) ^ ((n : ℝ) * binaryEntropy p) = (p ^ k * (1 - p) ^ (n - k))⁻¹ := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        unfold binaryEntropy
        simp only [hp0, hp1, and_self, ↓reduceIte]
        have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
        have hnp : (n : ℝ) * p = (k : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
        have hn1p : (n : ℝ) * (1 - p) = ((n - k : Nat) : ℝ) := by
          rw [Nat.cast_sub hk]; linarith
        have harg : Real.log 2 * ((n : ℝ) * (-(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2)) =
            -((k : ℝ) * Real.log p + ((n - k : Nat) : ℝ) * Real.log (1 - p)) := by
          have : Real.log 2 * ((n : ℝ) * (-(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2)) =
              -(((n : ℝ) * p) * Real.log p + ((n : ℝ) * (1 - p)) * Real.log (1 - p)) := by
            field_simp [hlog2]
          rw [this, hnp, hn1p]
        rw [harg, Real.exp_neg, Real.exp_add, mul_comm (k : ℝ) (Real.log p),
          mul_comm ((n - k : Nat) : ℝ) (Real.log (1 - p)),
          ← Real.rpow_def_of_pos hp0, ← Real.rpow_def_of_pos h1mp,
          Real.rpow_natCast, Real.rpow_natCast]
      rw [hexp_eq]
      have hpos : 0 < p ^ k * (1 - p) ^ (n - k) := by positivity
      calc (n.choose k : ℝ)
          = (n.choose k : ℝ) * (p ^ k * (1 - p) ^ (n - k)) * (p ^ k * (1 - p) ^ (n - k))⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
        _ ≤ 1 * (p ^ k * (1 - p) ^ (n - k))⁻¹ := by
              exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
        _ = (p ^ k * (1 - p) ^ (n - k))⁻¹ := one_mul _

/-- **Remark 30 tail form (`lpv22_remark30_choose_tail`):**
For `0 < ρ`, `1 / 2 + ρ ≤ 1`, `n ≥ 1`, and `⌈n · (1 / 2 + ρ)⌉ ≤ k ≤ n`,
`C(n, k) ≤ 2 ^ (n · H(1 / 2 + ρ))`. -/
theorem lpv22_remark30_choose_tail {n k : Nat} {ρ : ℝ} (hn : 1 ≤ n) (hρ0 : 0 < ρ)
    (hlo : Nat.ceil ((n : ℝ) * (1 / 2 + ρ)) ≤ k) (hhi : k ≤ n) :
    (n.choose k : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEntropy (1 / 2 + ρ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1 : (1 / 2 : ℝ) + ρ ≤ (k : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have hc : (n : ℝ) * (1 / 2 + ρ) ≤ (Nat.ceil ((n : ℝ) * (1 / 2 + ρ)) : ℝ) := Nat.le_ceil _
    have hk' : (Nat.ceil ((n : ℝ) * (1 / 2 + ρ)) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlo
    linarith
  have h2 : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hhi)
  have hent := binaryEntropy_antitone (by linarith : (1 / 2 : ℝ) ≤ 1 / 2 + ρ) h1 h2
  refine le_trans (lpv22_remark30_choose_le_entropy hn hhi) ?_
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (mul_le_mul_of_nonneg_left hent hn_pos.le)

/-- Cumulative sum of integer weights `w : Fin m → Nat` strictly below index `i`. -/
def cdfLo {m : Nat} (w : Fin m → Nat) (i : Fin m) : Nat :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), w j

/-- Cumulative sum of integer weights `w : Fin m → Nat` up to and including index `i`. -/
def cdfUp {m : Nat} (w : Fin m → Nat) (i : Fin m) : Nat :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 ≤ i.1), w j

private theorem cdfUp_eq_cdfLo_add {m : Nat} (w : Fin m → Nat) (i : Fin m) :
    cdfUp w i = cdfLo w i + w i := by
  unfold cdfUp cdfLo
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin m => j.1 < i.1) {i} := by
    simp [Finset.disjoint_singleton_right]
  have hunion : (Finset.univ.filter fun j : Fin m => j.1 ≤ i.1) =
      (Finset.univ.filter fun j : Fin m => j.1 < i.1) ∪ {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Fin.ext_iff]; omega
  rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]

private theorem cdfUp_mono {m : Nat} (w : Fin m → Nat) {i j : Fin m} (hij : i.1 ≤ j.1) :
    cdfUp w i ≤ cdfUp w j :=
  Finset.sum_le_sum_of_subset (by intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega)

private theorem cdfUp_last {m : Nat} (hm : 1 ≤ m) (w : Fin m → Nat) :
    cdfUp w ⟨m - 1, by omega⟩ = ∑ j : Fin m, w j := by
  unfold cdfUp
  have hfilt : (Finset.univ.filter fun j : Fin m => j.1 ≤ m - 1) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; have := j.isLt; omega
  rw [hfilt]

private theorem lt_ceilDiv_iff {u x total : Nat} (htot : 0 < total) :
    u < (x + total - 1) / total ↔ u * total < x := by
  cases x with
  | zero =>
      have : (0 + total - 1) / total = 0 := Nat.div_eq_of_lt (by omega)
      rw [this]; simp
  | succ x' =>
      rw [show x' + 1 + total - 1 = x' + total by omega]
      constructor
      · intro h
        have h1 : (u + 1) * total ≤ x' + total :=
          le_trans (Nat.mul_le_mul_right total (by omega : u + 1 ≤ (x' + total) / total))
            (Nat.div_mul_le_self (x' + total) total)
        nlinarith
      · intro h
        have h1 : (u + 1) * total ≤ x' + total := by nlinarith
        have h2 : u + 1 ≤ (x' + total) / total := (Nat.le_div_iff_mul_le htot).mpr h1
        omega

private theorem cdfGridSample_exists {m : Nat} (w : Fin m → Nat) (htot : 0 < ∑ j : Fin m, w j)
    (s : Nat) (u : Fin (2 ^ s)) :
    ∃ k : Nat, ∃ hk : k < m, u.1 * (∑ j : Fin m, w j) < cdfUp w ⟨k, hk⟩ * 2 ^ s := by
  have hm : 1 ≤ m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := by omega
    subst hm0; simp at htot
  refine ⟨m - 1, by omega, ?_⟩
  rw [cdfUp_last hm w, Nat.mul_comm (∑ j : Fin m, w j) (2 ^ s)]
  exact Nat.mul_lt_mul_of_pos_right u.isLt htot

/-- Grid CDF sampler on `Fin m` (`HLV '16` Lemma 36 / `LPV '22` Lemma 29): given weights `w` with
positive total `T = ∑ w` and grid precision `s` (`2^s` grid points), maps `u : Fin (2^s)` to the
smallest index `i : Fin m` with `u · T < cdfUp w i · 2^s`. -/
def cdfGridSample {m : Nat} (w : Fin m → Nat) (htot : 0 < ∑ j : Fin m, w j) (s : Nat)
    (u : Fin (2 ^ s)) : Fin m :=
  ⟨Nat.find (cdfGridSample_exists w htot s u), (Nat.find_spec (cdfGridSample_exists w htot s u)).1⟩

private theorem cdfGridSample_eq_iff {m : Nat} (w : Fin m → Nat) (htot : 0 < ∑ j : Fin m, w j)
    (s : Nat) (u : Fin (2 ^ s)) (i : Fin m) :
    cdfGridSample w htot s u = i ↔
      (cdfLo w i * 2 ^ s + (∑ j, w j) - 1) / (∑ j, w j) ≤ u.1 ∧
      u.1 < (cdfUp w i * 2 ^ s + (∑ j, w j) - 1) / (∑ j, w j) := by
  let T := ∑ j : Fin m, w j
  have hup : u.1 < (cdfUp w i * 2 ^ s + T - 1) / T ↔ u.1 * T < cdfUp w i * 2 ^ s :=
    lt_ceilDiv_iff htot
  have hlo : (cdfLo w i * 2 ^ s + T - 1) / T ≤ u.1 ↔ cdfLo w i * 2 ^ s ≤ u.1 * T := by
    rw [← not_lt, ← not_lt]; exact not_congr (lt_ceilDiv_iff htot)
  rw [hlo, hup]
  unfold cdfGridSample
  rw [Fin.ext_iff]
  let hex := cdfGridSample_exists w htot s u
  constructor
  · intro heq
    change Nat.find hex = i.1 at heq
    have hspec := (Nat.find_spec hex).2
    have hhi : u.1 * T < cdfUp w i * 2 ^ s := by
      have hfin : (⟨Nat.find hex, (Nat.find_spec hex).1⟩ : Fin m) = i := Fin.ext heq
      simpa only [hfin] using hspec
    refine ⟨?_, hhi⟩
    cases hi : i.1 with
    | zero =>
        have h0 : cdfLo w i = 0 := by
          unfold cdfLo; refine Finset.sum_eq_zero fun j hj => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi] at hj; omega
        rw [h0, Nat.zero_mul]; exact Nat.zero_le _
    | succ k' =>
        have hlt_find : k' < Nat.find hex := by omega
        have hnot := Nat.find_min hex hlt_find
        push Not at hnot
        have hle := hnot (by omega : k' < m)
        have hlo_eq : cdfLo w i = cdfUp w ⟨k', by omega⟩ := by
          unfold cdfLo cdfUp; congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi]; omega
        rwa [hlo_eq]
  · rintro ⟨hlo', hhi'⟩
    change Nat.find hex = i.1
    have hle_find : Nat.find hex ≤ i.1 := Nat.find_min' hex ⟨i.isLt, hhi'⟩
    by_contra hne
    have hlt_i : Nat.find hex < i.1 := by omega
    have hspec := (Nat.find_spec hex).2
    have hcdf_le : cdfUp w ⟨Nat.find hex, (Nat.find_spec hex).1⟩ ≤ cdfLo w i := by
      unfold cdfUp cdfLo
      exact Finset.sum_le_sum_of_subset (by
        intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact Nat.lt_of_le_of_lt hj hlt_i)
    have hmul := Nat.mul_le_mul_right (2 ^ s) hcdf_le
    dsimp only [T] at hlo'
    omega

/-- **Lemma 29 (`hlv16_lemma36_cdf_sampler`, Haramaty–Lee–Viola '16 Lem. 36 / `LPV '22` Lem. 29):**
The grid CDF sampler `cdfGridSample w htot s` samples strictly within the support of `w`, and its
exact `L₁` distance from the normalized target distribution `w i / ∑ w` is at most `m / 2^s`. -/
theorem hlv16_lemma36_cdf_sampler {m : Nat} (w : Fin m → Nat) (htot : 0 < ∑ j : Fin m, w j)
    (s : Nat) :
    (∀ u : Fin (2 ^ s), 0 < w (cdfGridSample w htot s u)) ∧
    ∑ i : Fin m,
      |(((Finset.univ.filter fun u : Fin (2 ^ s) => cdfGridSample w htot s u = i).card : ℝ) /
          ((2 ^ s : Nat) : ℝ)) -
        ((w i : ℝ) / ((∑ j : Fin m, w j : Nat) : ℝ))| ≤
      (m : ℝ) / ((2 ^ s : Nat) : ℝ) := by
  let T := ∑ j : Fin m, w j
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast htot
  have h2s_pos : (0 : ℝ) < ((2 ^ s : Nat) : ℝ) := by exact_mod_cast (Nat.two_pow_pos s)
  constructor
  · intro u
    have hiff := (cdfGridSample_eq_iff w htot s u (cdfGridSample w htot s u)).mp rfl
    have hlt : (cdfLo w (cdfGridSample w htot s u) * 2 ^ s + T - 1) / T <
        (cdfUp w (cdfGridSample w htot s u) * 2 ^ s + T - 1) / T := by
      dsimp only [T]; omega
    by_contra hw0
    have hwz : w (cdfGridSample w htot s u) = 0 := by omega
    have heq : cdfUp w (cdfGridSample w htot s u) = cdfLo w (cdfGridSample w htot s u) := by
      rw [cdfUp_eq_cdfLo_add, hwz, Nat.add_zero]
    rw [heq] at hlt; exact lt_irrefl _ hlt
  · have hpoint : ∀ i : Fin m,
        |(((Finset.univ.filter fun u : Fin (2 ^ s) => cdfGridSample w htot s u = i).card : ℝ) /
            ((2 ^ s : Nat) : ℝ)) -
          ((w i : ℝ) / (T : ℝ))| ≤ (1 : ℝ) / ((2 ^ s : Nat) : ℝ) := by
      intro i
      let L := (cdfLo w i * 2 ^ s + T - 1) / T
      let R := (cdfUp w i * 2 ^ s + T - 1) / T
      have hLR : L ≤ R := by
        dsimp only [L, R]
        exact Nat.div_le_div_right (by
          have : cdfLo w i ≤ cdfUp w i := by rw [cdfUp_eq_cdfLo_add]; omega
          have := Nat.mul_le_mul_right (2 ^ s) this; omega)
      have hR_le : R ≤ 2 ^ s := by
        dsimp only [R]
        have hle_T : cdfUp w i ≤ T := by
          unfold cdfUp; exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have hmul : cdfUp w i * 2 ^ s ≤ T * 2 ^ s := Nat.mul_le_mul_right _ hle_T
        have hdiv : (T * 2 ^ s + T - 1) / T = 2 ^ s := by
          have : T * 2 ^ s + T - 1 = (T - 1) + 2 ^ s * T := by
            rw [Nat.mul_comm T (2 ^ s)]; omega
          rw [this, Nat.add_mul_div_right _ _ htot, Nat.div_eq_of_lt (by omega : T - 1 < T), Nat.zero_add]
        exact le_trans (Nat.div_le_div_right (by omega : cdfUp w i * 2 ^ s + T - 1 ≤ T * 2 ^ s + T - 1))
          (le_of_eq hdiv)
      have hcard : (Finset.univ.filter fun u : Fin (2 ^ s) => cdfGridSample w htot s u = i).card = R - L := by
        have hbij : (Finset.univ.filter fun u : Fin (2 ^ s) => cdfGridSample w htot s u = i).card =
            (Finset.Ico L R).card := by
          refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
          · intro u hu
            have heq := (Finset.mem_filter.mp hu).2
            exact Finset.mem_Ico.mpr ((cdfGridSample_eq_iff w htot s u i).mp heq)
          · intro u₁ _ u₂ _ h; exact Fin.ext h
          · intro k hk
            rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
            refine ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            exact (cdfGridSample_eq_iff w htot s ⟨k, by omega⟩ i).mpr ⟨hk1, hk2⟩
        rw [hbij, Nat.card_Ico]
      rw [hcard]
      have hceil_bounds : ∀ x : Nat,
          (x : ℝ) / (T : ℝ) ≤ (((x + T - 1) / T : Nat) : ℝ) ∧
          (((x + T - 1) / T : Nat) : ℝ) < (x : ℝ) / (T : ℝ) + 1 := by
        intro x
        constructor
        · rw [div_le_iff₀ hT_pos]
          have h1 : x ≤ ((x + T - 1) / T) * T := by
            have hmod := Nat.div_add_mod (x + T - 1) T
            have hlt := Nat.mod_lt (x + T - 1) htot
            dsimp only [T] at hmod hlt ⊢
            rw [Nat.mul_comm (∑ j, w j)] at hmod; omega
          exact_mod_cast h1
        · rw [lt_iff_not_ge]
          intro hge
          have h1 : ((x + T - 1) / T) * T ≤ x + T - 1 := Nat.div_mul_le_self _ _
          have h1r : ((((x + T - 1) / T : Nat) : ℝ)) * (T : ℝ) ≤ (x : ℝ) + (T : ℝ) - 1 := by
            have hT1 : (1 : Nat) ≤ x + T := by omega
            have hcast : ((x + T - 1 : Nat) : ℝ) = (x : ℝ) + (T : ℝ) - 1 := by
              rw [Nat.cast_sub hT1, Nat.cast_add, Nat.cast_one]
            rw [← hcast]; exact_mod_cast h1
          have h2r : ((x : ℝ) / (T : ℝ) + 1) * (T : ℝ) ≤ ((((x + T - 1) / T : Nat) : ℝ)) * (T : ℝ) :=
            mul_le_mul_of_nonneg_right hge hT_pos.le
          have h3r : ((x : ℝ) / (T : ℝ) + 1) * (T : ℝ) = (x : ℝ) + (T : ℝ) := by
            field_simp [hT_pos.ne']
          linarith
      have hL := hceil_bounds (cdfLo w i * 2 ^ s)
      have hR := hceil_bounds (cdfUp w i * 2 ^ s)
      have hsub : ((R - L : Nat) : ℝ) = (R : ℝ) - (L : ℝ) := Nat.cast_sub hLR
      have hup_r : ((cdfUp w i * 2 ^ s : Nat) : ℝ) =
          ((cdfLo w i * 2 ^ s : Nat) : ℝ) + (w i : ℝ) * ((2 ^ s : Nat) : ℝ) := by
        rw [cdfUp_eq_cdfLo_add, Nat.add_mul]; push_cast; ring
      have hdiff_abs : |((R - L : Nat) : ℝ) - (w i : ℝ) * ((2 ^ s : Nat) : ℝ) / (T : ℝ)| ≤ 1 := by
        rw [hsub, abs_le]
        have hup_div : ((cdfUp w i * 2 ^ s : Nat) : ℝ) / (T : ℝ) =
            ((cdfLo w i * 2 ^ s : Nat) : ℝ) / (T : ℝ) + (w i : ℝ) * ((2 ^ s : Nat) : ℝ) / (T : ℝ) := by
          rw [hup_r, add_div]
        constructor <;> linarith [hL.1, hL.2, hR.1, hR.2]
      have hdiv_eq : ((R - L : Nat) : ℝ) / ((2 ^ s : Nat) : ℝ) - (w i : ℝ) / (T : ℝ) =
          (((R - L : Nat) : ℝ) - (w i : ℝ) * ((2 ^ s : Nat) : ℝ) / (T : ℝ)) / ((2 ^ s : Nat) : ℝ) := by
        field_simp [h2s_pos.ne', hT_pos.ne']
      rw [hdiv_eq, abs_div, abs_of_pos h2s_pos]
      exact div_le_div_of_nonneg_right hdiff_abs h2s_pos.le
    calc ∑ i : Fin m,
            |(((Finset.univ.filter fun u : Fin (2 ^ s) => cdfGridSample w htot s u = i).card : ℝ) /
                ((2 ^ s : Nat) : ℝ)) -
              ((w i : ℝ) / (T : ℝ))|
        ≤ ∑ _i : Fin m, (1 : ℝ) / ((2 ^ s : Nat) : ℝ) := Finset.sum_le_sum fun i _ => hpoint i
      _ = (m : ℝ) / ((2 ^ s : Nat) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Specialization of `cdfGridSample` to the uniform distribution on `Fin K` (`K ≥ 1`): the grid
sampler reduces to exact integer division `(u * K) / 2^s` with `L₁` error `≤ K / 2^s`. -/
theorem hlv16_uniform_grid_sampler {K : Nat} (hK : 0 < K) (s : Nat) :
    ∑ r : Fin K,
      |(((Finset.univ.filter fun u : Fin (2 ^ s) => (u.1 * K) / 2 ^ s = r.1).card : ℝ) /
          ((2 ^ s : Nat) : ℝ)) -
        ((1 : ℝ) / (K : ℝ))| ≤
      (K : ℝ) / ((2 ^ s : Nat) : ℝ) := by
  let w : Fin K → Nat := fun _ => 1
  have htot : 0 < ∑ j : Fin K, w j := by simp [w, hK]
  have hsum : (∑ j : Fin K, w j) = K := by simp [w]
  have h2s : 0 < 2 ^ s := Nat.two_pow_pos s
  have hsample : ∀ u : Fin (2 ^ s), (cdfGridSample w htot s u).1 = (u.1 * K) / 2 ^ s := by
    intro u
    let r : Fin K := ⟨(u.1 * K) / 2 ^ s, (Nat.div_lt_iff_lt_mul h2s).mpr (by
      rw [Nat.mul_comm K (2 ^ s)]; exact Nat.mul_lt_mul_of_pos_right u.isLt hK)⟩
    have heq : cdfGridSample w htot s u = r := by
      rw [cdfGridSample_eq_iff]
      have hlo_w : cdfLo w r = r.1 := by
        unfold cdfLo; simp only [w, Finset.sum_const, smul_eq_mul, mul_one]
        have hbij : (Finset.univ.filter fun j : Fin K => j.1 < r.1).card = (Finset.range r.1).card := by
          refine Finset.card_bij (fun j _ => j.1)
            (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun k hk => ⟨⟨k, lt_trans (Finset.mem_range.mp hk) r.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      have hup_w : cdfUp w r = r.1 + 1 := by rw [cdfUp_eq_cdfLo_add, hlo_w]
      rw [hlo_w, hup_w, hsum]
      constructor
      · rw [← not_lt, lt_ceilDiv_iff hK]; push Not
        exact Nat.div_mul_le_self (u.1 * K) (2 ^ s)
      · rw [lt_ceilDiv_iff hK]
        have hmod := Nat.div_add_mod (u.1 * K) (2 ^ s)
        have hlt := Nat.mod_lt (u.1 * K) h2s
        dsimp only [r]
        rw [Nat.add_mul, Nat.one_mul]
        rw [Nat.mul_comm (2 ^ s)] at hmod
        omega
    exact congrArg Fin.val heq
  have hmain := (hlv16_lemma36_cdf_sampler w htot s).2
  refine le_of_eq_of_le ?_ hmain
  refine Finset.sum_congr rfl fun r _ => ?_
  have hfilt : (Finset.univ.filter fun u : Fin (2 ^ s) => (u.1 * K) / 2 ^ s = r.1) =
      (Finset.univ.filter fun u : Fin (2 ^ s) => cdfGridSample w htot s u = r) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, hsample u]
  rw [hfilt, hsum]; simp [w]

end EntropyAndCDFSampler

/-! ### Section 3b: Clocked `CorePolyTimeFn` & `BMPolyTimeFn` Binary-Word CDF / Unranking Sampler -/

section ClockedBinaryPRG

open PNP.HeytingRefutationLattice
open PNP.HeytingFPBinaryBridge
open PNP.DAGResolutionWordCore (encodePairList encodePairList_length_le)
open PNP.BinarySATToCanonicalCNF
  (pairListStateFoldl pairListStateFoldl_encode core_pairListStateFoldl
   pairListReverseW pairListReverseW_encode core_pairListReverseW_of)
open PNP.CuttingPlanesWordArith
  (encodeNatB decodeNatB decodeNatB_nil decodeNatB_cons decodeNatB_encodeNatB
   encodeNatB_length_le isCanonNatB isCanonNatB_encodeNatB encodeNatB_decodeNatB
   trimZerosW trimZerosW_spec core_trimZerosW_of
   addNatB addNatB_spec core_addNatB_of
   subNatB subNatB_spec core_subNatB_of
   ltNatB ltNatB_iff core_ltNatB_of
   mulNatB mulNatB_spec core_mulNatB_of
   core_revW_of core_notW core_orW)

private theorem decodeNatB_lt_two_pow_pub (w : Word) : decodeNatB w < 2 ^ w.length := by
  induction w with
  | nil => simp
  | cons b bs ih =>
    simp only [decodeNatB_cons, List.length_cons, Nat.pow_succ]
    cases b <;> (simp; omega)

private theorem two_pow_encodeNatB_len_sub_one_le {n : Nat} (hn : 1 ≤ n) :
    2 ^ ((encodeNatB n).length - 1) ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => omega
    | succ m =>
      simp only [encodeNatB, List.length_cons, Nat.add_sub_cancel]
      by_cases h1 : (m + 1) / 2 = 0
      · rw [h1]; simp [encodeNatB]
      · have hih := ih ((m + 1) / 2) (by omega) (by omega)
        have hpos : 1 ≤ (encodeNatB ((m + 1) / 2)).length := by
          cases hq : (m + 1) / 2 with
          | zero => omega
          | succ q => simp [encodeNatB]
        have hlen : (encodeNatB ((m + 1) / 2)).length =
            ((encodeNatB ((m + 1) / 2)).length - 1) + 1 := by omega
        have hpow : 2 ^ (encodeNatB ((m + 1) / 2)).length =
            2 * 2 ^ ((encodeNatB ((m + 1) / 2)).length - 1) := by
          conv_lhs => rw [hlen]
          rw [Nat.pow_succ']
        omega

private theorem lt_two_pow_encodeNatB_len (n : Nat) : n < 2 ^ (encodeNatB n).length := by
  simpa only [decodeNatB_encodeNatB] using decodeNatB_lt_two_pow_pub (encodeNatB n)

private theorem encodeNatB_length_le_of_lt_two_pow {n k : Nat} (h : n < 2 ^ k) :
    (encodeNatB n).length ≤ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [encodeNatB]
  · by_contra hgt; push Not at hgt
    have h1 := two_pow_encodeNatB_len_sub_one_le hpos
    have h2 : 2 ^ k ≤ 2 ^ ((encodeNatB n).length - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

private theorem decodeNatB_append (a b : Word) :
    decodeNatB (a ++ b) = decodeNatB a + 2 ^ a.length * decodeNatB b := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, decodeNatB_cons, ih, List.length_cons, Nat.pow_succ]
    ring

private theorem decodeNatB_replicate_false_append (k : Nat) (w : Word) :
    decodeNatB (List.replicate k false ++ w) = 2 ^ k * decodeNatB w := by
  rw [decodeNatB_append, List.length_replicate]
  have hz : decodeNatB (List.replicate k false) = 0 := by
    induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]
  rw [hz, Nat.zero_add]

private theorem decodeNatB_drop (k : Nat) (w : Word) : decodeNatB (w.drop k) = decodeNatB w / 2 ^ k := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    cases w with
    | nil => simp
    | cons b bs =>
      simp only [List.drop_succ_cons, ih bs, decodeNatB_cons, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      congr 1; cases b <;> (simp; try omega)

private theorem trimZerosW_eq_encodeNatB (w : Word) : trimZerosW w = encodeNatB (decodeNatB w) := by
  obtain ⟨hc, hd, _⟩ := trimZerosW_spec w
  rw [← encodeNatB_decodeNatB hc, hd]

private theorem addNatB_eq_encode (a b : Word) :
    addNatB a b = encodeNatB (decodeNatB a + decodeNatB b) := by
  obtain ⟨hc, hd, _⟩ := addNatB_spec a b
  rw [← encodeNatB_decodeNatB hc, hd]

private theorem mulNatB_eq_encode (a b : Word) :
    mulNatB a b = encodeNatB (decodeNatB a * decodeNatB b) := by
  obtain ⟨hc, hd, _⟩ := mulNatB_spec a b
  rw [← encodeNatB_decodeNatB hc, hd]

private theorem mulNatB_length_le_add (a b : Word) : (mulNatB a b).length ≤ a.length + b.length := by
  rw [mulNatB_eq_encode]
  exact encodeNatB_length_le_of_lt_two_pow (by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul'' (decodeNatB_lt_two_pow_pub a) (decodeNatB_lt_two_pow_pub b))

private theorem subNatB_eq_encode {a b : Word} (h : decodeNatB b ≤ decodeNatB a) :
    subNatB a b = encodeNatB (decodeNatB a - decodeNatB b) := by
  obtain ⟨hc, hd, _⟩ := subNatB_spec h
  rw [← encodeNatB_decodeNatB hc, hd]

private theorem subNatB_length_le_left {a b : Word} (h : decodeNatB b ≤ decodeNatB a) :
    (subNatB a b).length ≤ a.length := by
  rw [subNatB_eq_encode h]
  exact encodeNatB_length_le_of_lt_two_pow (lt_of_le_of_lt (Nat.sub_le _ _) (decodeNatB_lt_two_pow_pub a))

private theorem core_headBit_pub {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => match f x with | [] => [] | b :: _ => [b]) :=
  core_comp core_headBit hf

private theorem core_headD_false {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [(f x).headD false]) :=
  (core_ite (core_isNil_of hf) (core_const [false]) (core_headBit_pub hf)).of_eq fun x => by
    cases f x <;> rfl

private theorem core_pair_apply {op : Word → Word → Word} {f g : Word → Word}
    (hop : CorePolyTimeFn (fun p => op (fstWord p) (sndWord p)))
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => op (f x) (g x)) :=
  (core_comp hop (core_pair hf hg)).of_eq fun x => by
    simp only [fstWord_pairWord, sndWord_pairWord]

/-- Drop `v.length` bits from `w` (`w.drop v.length`). -/
def dropW (v w : Word) : Word := w.drop v.length

private theorem core_dropW : CorePolyTimeFn (fun p => dropW (fstWord p) (sndWord p)) := by
  let step : Bool → Word → Word → Word := fun _ acc _ => acc.tail
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_tailW_of (core_fst_of core_snd)
  have hloop := core_loopBits_bounded core_fst core_snd hstep
    (fun u acc => acc.length ≤ (sndWord u).length) 1 1
    (fun _ => le_rfl) (fun u _ acc h => by
      have hs : (sndWord u).length ≤ u.length := sndWord_length_le u
      exact ⟨by rw [Nat.one_mul, Nat.pow_one]; omega,
        le_trans (by cases acc <;> simp [step]) h⟩)
  have hfold : ∀ (xs w u : Word), xs.foldl (fun a b => step b a u) w = w.drop xs.length := by
    intro xs; induction xs with
    | nil => intro w u; simp
    | cons _ xs ih =>
      intro w u
      rw [List.foldl_cons]
      change xs.foldl (fun a b => step b a u) w.tail = w.drop (xs.length + 1)
      rw [ih w.tail u]
      cases w <;> simp
  exact hloop.of_eq fun p => by rw [hfold (fstWord p) (sndWord p) p]; rfl

/-- Take `v.length` bits from `w` (`w.take v.length`). -/
def takeW (v w : Word) : Word := w.take v.length

private theorem core_takeW : CorePolyTimeFn (fun p => takeW (fstWord p) (sndWord p)) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc; have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_ite (core_headBit_pub hrem) (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]; cases fstWord (fstWord (sndWord p)) with
      | nil => rfl | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_fst (core_pair core_snd (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = (sndWord u).length) 3 1
    (fun u => ⟨sndWord u, [], rfl, Nat.add_zero _⟩) (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc; have hs := sndWord_length_le u
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hl⟩
      | cons b rs => exact ⟨rs, b :: out, by simp only [step, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons],
          by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word),
      xs.foldl (fun a b => step b a u) (pairWord rem out) =
        pairWord (rem.drop xs.length) ((rem.take xs.length).reverse ++ out) := by
    intro xs; induction xs with
    | nil => intro rem out u; simp
    | cons c xs ih =>
      intro rem out u; rw [List.foldl_cons]
      cases rem with
      | nil =>
        have hs0 : step c (pairWord [] out) u = pairWord [] out := by
          simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
        rw [hs0, ih [] out u]; simp
      | cons b rs =>
        have hs1 : step c (pairWord (b :: rs) out) u = pairWord rs (b :: out) := by
          simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
        rw [hs1, ih rs (b :: out) u]
        simp only [List.length_cons, List.drop_succ_cons, List.take_succ_cons, List.reverse_cons,
          List.append_assoc, List.singleton_append]
  exact (core_revW_of (core_snd_of hloop)).of_eq fun p => by
    simp only [hfold (fstWord p) (sndWord p) [] p, sndWord_pairWord, List.append_nil,
      List.reverse_reverse]; rfl

/-- Word of `v.length` `false` bits (`List.replicate v.length false`). -/
def zeroPad (v : Word) : Word := List.replicate v.length false

private theorem core_zeroPad : CorePolyTimeFn zeroPad := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    if (fstWord acc).isEmpty then acc else pairWord (fstWord acc).tail (false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc; have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem) (core_consBit_of hout false))).of_eq fun p => by
      dsimp only [step]; cases fstWord (fstWord (sndWord p)) <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 3 1
    (fun u => ⟨u, [], rfl, Nat.add_zero _⟩) (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc; refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hl⟩
      | cons _ rs => exact ⟨rs, false :: out, by simp only [step, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons],
          by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) =
        pairWord [] (List.replicate rem.length false ++ out) := by
    intro xs; induction xs with
    | nil => intro rem out u h; cases rem with
      | nil => rfl | cons _ _ => simp at h
    | cons c xs ih => intro rem out u h; cases rem with
      | nil => simp at h
      | cons a rs =>
        rw [List.foldl_cons]
        have hs1 : step c (pairWord (a :: rs) out) u = pairWord rs (false :: out) := by
          simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        rw [hs1, ih rs (false :: out) u (Nat.succ.inj h)]
        simp only [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
  exact (core_snd_of hloop).of_eq fun v => by
    have h := congrArg sndWord (hfold v v [] v rfl)
    simpa only [sndWord_pairWord, List.append_nil, zeroPad] using h

/-- Convert unary length `u.length` to canonical binary `encodeNatB u.length`. -/
def unaryToBinW (u : Word) : Word := encodeNatB u.length

private theorem core_unaryToBinW : CorePolyTimeFn unaryToBinW := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (addNatB (sndWord acc) [true])
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc; have hbin := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_addNatB_of hbin (core_const [true])))).of_eq fun p => by
      dsimp only [step]; cases fstWord (fstWord (sndWord p)) <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem k, acc = pairWord rem (encodeNatB k) ∧ rem.length + k = u.length) 4 1
    (fun u => ⟨u, 0, by simp [encodeNatB], Nat.add_zero _⟩) (fun u _ acc ⟨rem, k, hacc, hk⟩ => by
      subst hacc
      have hlen := encodeNatB_length_le k
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], k, by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hk⟩
      | cons _ rs =>
        refine ⟨rs, k + 1, ?_, by simp only [List.length_cons] at hk ⊢; omega⟩
        simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
          ↓reduceIte, List.tail_cons, addNatB_eq_encode, decodeNatB_encodeNatB]
        rfl)
  have hfold : ∀ (xs rem u : Word) (k : Nat), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem (encodeNatB k)) =
        pairWord [] (encodeNatB (k + rem.length)) := by
    intro xs; induction xs with
    | nil => intro rem u k h; cases rem with | nil => simp | cons _ _ => simp at h
    | cons c xs ih => intro rem u k h; cases rem with
      | nil => simp at h
      | cons a rs =>
        rw [List.foldl_cons]
        have hs1 : step c (pairWord (a :: rs) (encodeNatB k)) u =
            pairWord rs (encodeNatB (k + 1)) := by
          simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte, List.tail_cons, addNatB_eq_encode, decodeNatB_encodeNatB]; rfl
        rw [hs1, ih rs u (k + 1) (Nat.succ.inj h)]
        simp only [List.length_cons]; congr 2; omega
  exact (core_snd_of hloop).of_eq fun u => by
    have h := congrArg sndWord (hfold u u u 0 rfl)
    simpa only [sndWord_pairWord, Nat.zero_add, unaryToBinW, encodeNatB] using h

/-- Pure `Nat` list recurrence: `[c_0, ..., c_t] ↦ [c_0 * B, c_0 * A + c_1 * B, ..., c_t * A]`. -/
def linStepNatList (A B : Nat) : List Nat → List Nat
  | [] => []
  | c :: cs =>
    let rec go (prev : Nat) : List Nat → List Nat
      | [] => [prev * A]
      | x :: xs => (prev * A + x * B) :: go x xs
    (c * B) :: go c cs

/-- Binomial weighted row `j ↦ C(t, j) * A^j * B^(t - j)` for `j = 0, ..., t`. -/
def binomMassNatList (A B : Nat) : Nat → List Nat
  | 0 => [1]
  | t + 1 => linStepNatList A B (binomMassNatList A B t)

private theorem linStepNatList_eq (A B t : Nat) :
    linStepNatList A B (List.ofFn fun j : Fin (t + 1) => t.choose j.1 * A ^ j.1 * B ^ (t - j.1)) =
      List.ofFn fun j : Fin (t + 2) => (t + 1).choose j.1 * A ^ j.1 * B ^ (t + 1 - j.1) := by
  have hgo : ∀ (k : Nat) (hk : k ≤ t) (prev : Nat),
      prev = t.choose k * A ^ k * B ^ (t - k) →
      linStepNatList.go A B prev
        (List.ofFn fun j : Fin (t - k) =>
          t.choose (k + 1 + j.1) * A ^ (k + 1 + j.1) * B ^ (t - (k + 1 + j.1))) =
        List.ofFn fun j : Fin (t - k + 1) =>
          (t + 1).choose (k + 1 + j.1) * A ^ (k + 1 + j.1) * B ^ (t + 1 - (k + 1 + j.1)) := by
    intro k hk
    induction hdiff : t - k generalizing k with
    | zero =>
      intro prev hprev
      have hkt : k = t := by omega
      subst hkt; subst hprev
      simp only [List.ofFn_zero, linStepNatList.go, List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
        Nat.add_zero, Nat.choose_self, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.pow_succ]
      ring_nf
    | succ d ih =>
      intro prev hprev
      rw [List.ofFn_succ, linStepNatList.go]
      simp only [Fin.val_zero, Fin.val_succ]
      have hhd : prev * A + (t.choose (k + 1) * A ^ (k + 1) * B ^ (t - (k + 1))) * B =
          (t + 1).choose (k + 1) * A ^ (k + 1) * B ^ (t + 1 - (k + 1)) := by
        rw [hprev, Nat.choose_succ_succ]
        have hsub : t - (k + 1) = d := by omega
        have hsub2 : t + 1 - (k + 1) = d + 1 := by omega
        have hsucc : k.succ = k + 1 := rfl
        rw [hsub, hsub2, hsucc, Nat.pow_succ, Nat.pow_succ]; ring
      have htl := ih (k + 1) (by omega) (by omega)
        (t.choose (k + 1) * A ^ (k + 1) * B ^ (t - (k + 1))) (by rw [show t - (k + 1) = d by omega])
      have hshift : (List.ofFn fun j : Fin d =>
            t.choose (k + 1 + (j.1 + 1)) * A ^ (k + 1 + (j.1 + 1)) * B ^ (t - (k + 1 + (j.1 + 1)))) =
          (List.ofFn fun j : Fin d =>
            t.choose (k + 1 + 1 + j.1) * A ^ (k + 1 + 1 + j.1) * B ^ (t - (k + 1 + 1 + j.1))) :=
        congrArg List.ofFn (funext fun j => by
          have : k + 1 + (j.1 + 1) = k + 1 + 1 + j.1 := by omega
          rw [this])
      simp only [Nat.add_zero]
      rw [hshift, htl]
      conv_rhs => rw [List.ofFn_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero]
      congr 1
      exact congrArg List.ofFn (funext fun j => by
        have : k + 1 + 1 + j.1 = k + 1 + (j.1 + 1) := by omega
        rw [this])
  rw [List.ofFn_succ, linStepNatList]
  simp only [Fin.val_zero, Fin.val_succ, Nat.sub_zero]
  have h0 := hgo 0 (Nat.zero_le t) (t.choose 0 * A ^ 0 * B ^ (t - 0)) rfl
  simp only [Nat.zero_add, Nat.sub_zero] at h0
  have h1 : (List.ofFn fun i : Fin t => t.choose (i.1 + 1) * A ^ (i.1 + 1) * B ^ (t - (i.1 + 1))) =
      (List.ofFn fun j : Fin t => t.choose (1 + j.1) * A ^ (1 + j.1) * B ^ (t - (1 + j.1))) :=
    congrArg List.ofFn (funext fun j => by rw [Nat.add_comm 1 j.1])
  rw [h1, h0]
  conv_rhs => rw [List.ofFn_succ]
  simp only [Fin.val_zero, Fin.val_succ]
  congr 1
  · simp [Nat.pow_succ]
  · exact congrArg List.ofFn (funext fun j => by rw [Nat.add_comm 1 j.1])

/-- Exact formula for `binomMassNatList A B t`. -/
theorem binomMassNatList_eq (A B t : Nat) :
    binomMassNatList A B t =
      List.ofFn fun j : Fin (t + 1) => t.choose j.1 * A ^ j.1 * B ^ (t - j.1) := by
  induction t with
  | zero => simp [binomMassNatList]
  | succ t ih => rw [binomMassNatList, ih, linStepNatList_eq]

/-- Word-level step `linStepRowW A B` implementing `linStepNatList A B` on `encodePairList`. -/
def linStepRowW (A B : Nat) (rowW : Word) : Word :=
  let stepItem : Word → Word → Word → Word := fun item st _ =>
    let saw := (fstWord (fstWord st)).headD false
    let prev := sndWord (fstWord st)
    let revOut := sndWord st
    let elem := if saw then addNatB (mulNatB prev (encodeNatB A)) (mulNatB item (encodeNatB B))
      else mulNatB item (encodeNatB B)
    pairWord (pairWord [true] item) (pairWord elem revOut)
  let fin := pairListStateFoldl stepItem rowW (pairWord (pairWord [false] []) []) []
  let saw := (fstWord (fstWord fin)).headD false
  let last := sndWord (fstWord fin)
  let revOut := sndWord fin
  pairListReverseW (if saw then pairWord (mulNatB last (encodeNatB A)) revOut else revOut)

private theorem linStepRowW_encode (A B : Nat) (xs : List Nat) :
    linStepRowW A B (encodePairList (xs.map encodeNatB)) =
      encodePairList ((linStepNatList A B xs).map encodeNatB) := by
  dsimp only [linStepRowW]
  rw [pairListStateFoldl_encode]
  let fStep : Word → Word → Word := fun st item =>
    let saw := (fstWord (fstWord st)).headD false
    let p := sndWord (fstWord st)
    let revOut := sndWord st
    let elem := if saw then addNatB (mulNatB p (encodeNatB A)) (mulNatB item (encodeNatB B))
      else mulNatB item (encodeNatB B)
    pairWord (pairWord [true] item) (pairWord elem revOut)
  change (let fin := (xs.map encodeNatB).foldl fStep (pairWord (pairWord [false] []) [])
    pairListReverseW (if (fstWord (fstWord fin)).headD false then
      pairWord (mulNatB (sndWord (fstWord fin)) (encodeNatB A)) (sndWord fin) else sndWord fin)) = _
  cases xs with
  | nil =>
    have hrev0 : pairListReverseW [] = [] := pairListReverseW_encode []
    simpa only [List.map_nil, List.foldl_nil, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
      Bool.false_eq_true, ↓reduceIte, linStepNatList, encodePairList] using hrev0
  | cons c cs =>
    have hinit : fStep (pairWord (pairWord [false] []) []) (encodeNatB c) =
        pairWord (pairWord [true] (encodeNatB c)) (encodePairList ([c * B].map encodeNatB)) := by
      dsimp only [fStep]
      simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.false_eq_true, ↓reduceIte,
        mulNatB_eq_encode, decodeNatB_encodeNatB]; rfl
    have hgo : ∀ (ys : List Nat) (prev : Nat) (acc : List Nat),
        (ys.map encodeNatB).foldl fStep
          (pairWord (pairWord [true] (encodeNatB prev)) (encodePairList (acc.map encodeNatB))) =
        let revFinal := (linStepNatList.go A B prev ys).reverse.tail ++ acc
        let lastVal := match ys.getLast? with | none => prev | some v => v
        pairWord (pairWord [true] (encodeNatB lastVal)) (encodePairList (revFinal.map encodeNatB)) := by
      intro ys; induction ys with
      | nil => intro prev acc; simp [linStepNatList.go]
      | cons y ys ih =>
        intro prev acc
        rw [List.map_cons, List.foldl_cons]
        have hf1 : fStep (pairWord (pairWord [true] (encodeNatB prev))
              (encodePairList (acc.map encodeNatB))) (encodeNatB y) =
            pairWord (pairWord [true] (encodeNatB y))
              (encodePairList (((prev * A + y * B) :: acc).map encodeNatB)) := by
          dsimp only [fStep]
          simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, ↓reduceIte,
            mulNatB_eq_encode, addNatB_eq_encode, decodeNatB_encodeNatB]; rfl
        rw [hf1, ih y ((prev * A + y * B) :: acc)]
        dsimp only
        congr 2
        · cases ys with
          | nil => simp
          | cons z zs =>
            have hne : (z :: zs).getLast? ≠ none := by simp
            cases hgl : (z :: zs).getLast? with
            | none => exact False.elim (hne hgl)
            | some v => simp [List.getLast?_cons_cons, hgl]
        · congr 1
          simp only [linStepNatList.go, List.reverse_cons]
          have hne : (linStepNatList.go A B y ys).reverse ≠ [] := by
            intro he; have := List.reverse_eq_nil_iff.mp he
            cases ys <;> simp [linStepNatList.go] at this
          cases hrev : (linStepNatList.go A B y ys).reverse with
          | nil => exact False.elim (hne hrev)
          | cons hd tl => simp
    have hmain := hgo cs c [c * B]
    dsimp only at hmain
    dsimp only
    rw [List.map_cons, List.foldl_cons, hinit, hmain]
    simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, ↓reduceIte,
      mulNatB_eq_encode, decodeNatB_encodeNatB]
    have hhead_last : (linStepNatList.go A B c cs).reverse =
        ((match cs.getLast? with | none => c | some v => v) * A) ::
          (linStepNatList.go A B c cs).reverse.tail := by
      have hlast : ∀ (ys : List Nat) (p : Nat),
          (linStepNatList.go A B p ys).getLast? =
            some ((match ys.getLast? with | none => p | some v => v) * A) := by
        intro ys; induction ys with
        | nil => intro p; simp [linStepNatList.go]
        | cons y ys ih =>
          intro p; simp only [linStepNatList.go, List.getLast?_cons]
          have hne : linStepNatList.go A B y ys ≠ [] := by
            cases ys <;> simp [linStepNatList.go]
          cases hgo_eq : linStepNatList.go A B y ys with
          | nil => exact False.elim (hne hgo_eq)
          | cons z zs =>
            rw [← hgo_eq, ih y]
            cases ys with
            | nil => simp
            | cons a as =>
              have hne2 : (a :: as).getLast? ≠ none := by simp
              cases hgl : (a :: as).getLast? with
              | none => exact False.elim (hne2 hgl)
              | some v => simp [List.getLast?_cons_cons, hgl]
      cases hr : (linStepNatList.go A B c cs).reverse with
      | nil =>
        have : linStepNatList.go A B c cs = [] := List.reverse_eq_nil_iff.mp hr
        cases cs <;> simp [linStepNatList.go] at this
      | cons hd tl =>
        have h1 : (linStepNatList.go A B c cs).getLast? = some hd := by
          rw [← List.head?_reverse, hr]; rfl
        rw [hlast cs c] at h1
        injection h1 with hhd
        rw [hhd]; rfl
    rw [show pairWord (encodeNatB ((match cs.getLast? with | none => c | some v => v) * A))
          (encodePairList (((linStepNatList.go A B c cs).reverse.tail ++ [c * B]).map encodeNatB)) =
        encodePairList ((((match cs.getLast? with | none => c | some v => v) * A) ::
          ((linStepNatList.go A B c cs).reverse.tail ++ [c * B])).map encodeNatB) from rfl,
      pairListReverseW_encode, ← List.map_reverse]
    congr 2
    rw [← List.cons_append, ← hhead_last, List.reverse_append, List.reverse_reverse]
    rfl

private theorem core_linStepRowW (A B : Nat) : CorePolyTimeFn (linStepRowW A B) := by
  let stepItem : Word → Word → Word → Word := fun item st _ =>
    let saw := (fstWord (fstWord st)).headD false
    let prev := sndWord (fstWord st)
    let revOut := sndWord st
    let elem := if saw then addNatB (mulNatB prev (encodeNatB A)) (mulNatB item (encodeNatB B))
      else mulNatB item (encodeNatB B)
    pairWord (pairWord [true] item) (pairWord elem revOut)
  have hitem := core_fst
  have hst := core_fst_of core_snd
  have hsaw := core_headD_false (core_fst_of (core_fst_of hst))
  have hprev := core_snd_of (core_fst_of hst)
  have hrevOut := core_snd_of hst
  have hmulA := core_mulNatB_of hprev (core_const (encodeNatB A))
  have hmulB := core_mulNatB_of hitem (core_const (encodeNatB B))
  have helem := core_iteBool hsaw (core_addNatB_of hmulA hmulB) hmulB
  have hstep : CorePolyTimeFn
      (fun p => stepItem (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pair (core_pair (core_const [true]) hitem) (core_pair helem hrevOut)).of_eq fun _ => rfl
  let cA := (encodeNatB A).length
  let cB := (encodeNatB B).length
  let K := 4 * (cA + cB + 4)
  let P (u st : Word) (remLen : Nat) : Prop :=
    ∃ saw prev revOut, st = pairWord (pairWord [saw] prev) revOut ∧
      revOut.length + 2 * prev.length + K * remLen ≤ K * u.length
  have hfold := core_pairListStateFoldl core_id (core_const (pairWord (pairWord [false] []) []))
    hstep P (4 * K + 10) 1
    (fun u => ⟨false, [], [], rfl, by simp⟩)
    (fun u st remLen _ ⟨saw, prev, revOut, hst, hpot⟩ => by
      subst hst
      simp only [pairWord_length, List.length_singleton, Nat.pow_one]
      have hmul : (4 * K + 10) * (u.length + 1) = 4 * (K * u.length) + 4 * K + 10 * u.length + 10 := by ring
      omega)
    (fun u item st remLen remNext hlt _ ⟨saw, prev, revOut, hst, hpot⟩ => by
      subst hst
      refine ⟨true, item, _, rfl, ?_⟩
      simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons]
      have hmA := mulNatB_length_le_add prev (encodeNatB A)
      have hmB := mulNatB_length_le_add item (encodeNatB B)
      have helem_le : (if saw then addNatB (mulNatB prev (encodeNatB A)) (mulNatB item (encodeNatB B))
          else mulNatB item (encodeNatB B)).length ≤ prev.length + item.length + cA + cB + 1 := by
        cases saw
        · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [cB]; omega
        · simp only [↓reduceIte]
          have ha := (addNatB_spec (mulNatB prev (encodeNatB A)) (mulNatB item (encodeNatB B))).2.2
          dsimp only [cA, cB]; omega
      rw [pairWord_length]
      have hdiff : K * (2 * item.length + 1) ≤ K * (remLen - remNext) :=
        Nat.mul_le_mul_left K (by omega)
      have hsplit : K * remLen = K * (remLen - remNext) + K * remNext := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hKexpand : K * (2 * item.length + 1) =
          (8 * (cA + cB + 4)) * item.length + 4 * (cA + cB + 4) := by
        dsimp only [K]; ring
      have hitem_big : 4 * item.length ≤ (8 * (cA + cB + 4)) * item.length := by nlinarith
      omega)
  have hfin_saw := core_headD_false (core_fst_of (core_fst_of hfold))
  have hfin_last := core_snd_of (core_fst_of hfold)
  have hfin_rev := core_snd_of hfold
  have hbody := core_iteBool hfin_saw
    (core_pair (core_mulNatB_of hfin_last (core_const (encodeNatB A))) hfin_rev) hfin_rev
  exact (core_pairListReverseW_of hbody).of_eq fun rowW => by
    dsimp only [linStepRowW]
    have hfl : pairListStateFoldl stepItem rowW (pairWord (pairWord [false] []) []) rowW =
        pairListStateFoldl stepItem rowW (pairWord (pairWord [false] []) []) [] := by
      unfold pairListStateFoldl; rfl
    rw [hfl]

/-- Binomial weighted row `encodePairList [encodeNatB (C(n, j) * A^j * B^(n - j))]` in `CorePolyTimeFn`. -/
def binomMassRowW (A B : Nat) (uN : Word) : Word :=
  sndWord (uN.foldl (fun acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (linStepRowW A B (sndWord acc)))
    (pairWord uN (encodePairList [[true]])))

private theorem binomMassRowW_eq (A B : Nat) (uN : Word) :
    binomMassRowW A B uN = encodePairList ((binomMassNatList A B uN.length).map encodeNatB) := by
  unfold binomMassRowW
  have hfold : ∀ (xs rem : Word) (t : Nat), rem.length = xs.length →
      xs.foldl (fun acc _ =>
        let r := fstWord acc
        if r.isEmpty then acc else pairWord r.tail (linStepRowW A B (sndWord acc)))
        (pairWord rem (encodePairList ((binomMassNatList A B t).map encodeNatB))) =
      pairWord [] (encodePairList ((binomMassNatList A B (t + rem.length)).map encodeNatB)) := by
    intro xs; induction xs with
    | nil => intro rem t h; cases rem with | nil => simp | cons _ _ => simp at h
    | cons _ xs ih =>
      intro rem t h; cases rem with
      | nil => simp at h
      | cons _ rs =>
        rw [List.foldl_cons]
        simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
          ↓reduceIte, List.tail_cons, linStepRowW_encode]
        rw [show linStepNatList A B (binomMassNatList A B t) = binomMassNatList A B (t + 1) from rfl,
          ih rs (t + 1) (Nat.succ.inj h)]
        simp only [List.length_cons]; rw [show t + 1 + rs.length = t + (rs.length + 1) by omega]
  have h0 := congrArg sndWord (hfold uN uN 0 rfl)
  have h1 : (binomMassNatList A B 0).map encodeNatB = [[true]] := by
    simp [binomMassNatList, encodeNatB]
  rw [h1, sndWord_pairWord, Nat.zero_add] at h0
  exact h0

private theorem core_binomMassRowW (A B : Nat) : CorePolyTimeFn (binomMassRowW A B) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (linStepRowW A B (sndWord acc))
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc; have hrow := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem) (core_comp (core_linStepRowW A B) hrow))).of_eq
      fun p => by dsimp only [step]; cases fstWord (fstWord (sndWord p)) <;> rfl
  let cAB := (encodeNatB (A + B + 1)).length + 1
  have hval_le : ∀ t x, x ∈ binomMassNatList A B t → x < 2 ^ (t * cAB + 1) := by
    intro t x hx
    rw [binomMassNatList_eq] at hx
    rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩
    have hsum_le : t.choose j.1 * A ^ j.1 * B ^ (t - j.1) ≤ (A + B + 1) ^ t := by
      have h1 : t.choose j.1 * A ^ j.1 * B ^ (t - j.1) ≤ (A + B) ^ t := by
        have hbin : (A + B) ^ t = ∑ i ∈ Finset.range (t + 1), A ^ i * B ^ (t - i) * t.choose i :=
          add_pow A B t
        rw [hbin]
        have hle := Finset.single_le_sum (f := fun i => A ^ i * B ^ (t - i) * t.choose i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr j.isLt)
        linarith
      exact le_trans h1 (Nat.pow_le_pow_left (by omega) t)
    have hbase : A + B + 1 < 2 ^ cAB := lt_of_lt_of_le (lt_two_pow_encodeNatB_len _)
      (Nat.pow_le_pow_right (by omega) (by dsimp only [cAB]; omega))
    have hpow : (A + B + 1) ^ t ≤ (2 ^ cAB) ^ t := Nat.pow_le_pow_left (by omega) t
    rw [← Nat.pow_mul, Nat.mul_comm cAB t] at hpow
    have h2 : 2 ^ (t * cAB) < 2 ^ (t * cAB + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos (t * cAB); omega
    omega
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const (encodePairList [[true]]))) hstep
    (fun u acc => ∃ rem t, acc = pairWord rem (encodePairList ((binomMassNatList A B t).map encodeNatB)) ∧
      rem.length + t = u.length)
    (6 * cAB + 12) 2
    (fun u => ⟨u, 0, by
      have h1 : (binomMassNatList A B 0).map encodeNatB = [[true]] := by
        simp [binomMassNatList, encodeNatB]
      rw [h1], Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, t, hacc, ht⟩ => by
      subst hacc
      have hlen_list : ((binomMassNatList A B t).map encodeNatB).length = t + 1 := by
        rw [List.length_map, binomMassNatList_eq, List.length_ofFn]
      have hsum_lens : (((binomMassNatList A B t).map encodeNatB).map List.length).sum ≤
          (t + 1) * (t * cAB + 1) := by
        have hbound : ∀ w ∈ (binomMassNatList A B t).map encodeNatB, w.length ≤ t * cAB + 1 := by
          intro w hw
          rcases List.mem_map.mp hw with ⟨x, hx, rfl⟩
          exact encodeNatB_length_le_of_lt_two_pow (hval_le t x hx)
        have h1 : ∀ ls : List Word, (∀ w ∈ ls, w.length ≤ t * cAB + 1) →
            (ls.map List.length).sum ≤ ls.length * (t * cAB + 1) := by
          intro ls; induction ls with
          | nil => intro _; simp
          | cons hd tl ih =>
            intro hall; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
            have hhd := hall hd (by simp)
            have htl := ih fun w hw => hall w (by simp [hw])
            omega
        rw [← hlen_list]
        exact h1 _ hbound
      have hrow_le := encodePairList_length_le ((binomMassNatList A B t).map encodeNatB)
      have htu : t ≤ u.length := by omega
      have hru : rem.length ≤ u.length := by omega
      have hrow_quad : (encodePairList ((binomMassNatList A B t).map encodeNatB)).length ≤
          (3 * cAB + 4) * (u.length + 1) ^ 2 := by
        have h1 : (t + 1) * (t * cAB + 1) ≤ (u.length + 1) * ((u.length + 1) * cAB + (u.length + 1)) := by
          refine Nat.mul_le_mul (by omega) ?_
          have hm1 : t * cAB ≤ u.length * cAB := Nat.mul_le_mul_right cAB htu
          have hm2 : (u.length + 1) * cAB = u.length * cAB + cAB := by ring
          omega
        have h2 : (u.length + 1) * ((u.length + 1) * cAB + (u.length + 1)) = (cAB + 1) * (u.length + 1) ^ 2 := by ring
        have h3 : t + 1 ≤ (u.length + 1) ^ 2 := by nlinarith
        have h4 : (3 * cAB + 4) * (u.length + 1) ^ 2 =
            3 * ((cAB + 1) * (u.length + 1) ^ 2) + (u.length + 1) ^ 2 := by ring
        omega
      refine ⟨?_, ?_⟩
      · rw [pairWord_length]
        have hsq : u.length ≤ (u.length + 1) ^ 2 := by nlinarith
        have h1sq : 1 ≤ (u.length + 1) ^ 2 := by nlinarith
        have hbig : 2 * u.length + 1 ≤ (3 * cAB + 8) * (u.length + 1) ^ 2 := by nlinarith
        have hexp : (6 * cAB + 12) * (u.length + 1) ^ 2 =
            (3 * cAB + 4) * (u.length + 1) ^ 2 + (3 * cAB + 8) * (u.length + 1) ^ 2 := by ring
        omega
      · cases rem with
        | nil => exact ⟨[], t, by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], ht⟩
        | cons _ rs =>
          refine ⟨rs, t + 1, ?_, by simp only [List.length_cons] at ht ⊢; omega⟩
          simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte, List.tail_cons, linStepRowW_encode]; rfl)
  exact (core_snd_of hloop).of_eq fun _ => rfl

/-- `j`-th entry (`0`-indexed by `jU.length`) of a right-nested `encodePairList`. -/
def nthPairListW (jU rowW : Word) : Word :=
  fstWord (jU.foldl (fun acc _ => sndWord acc) rowW)

private theorem nthPairListW_encode (jU : Word) (xs : List Word) :
    nthPairListW jU (encodePairList xs) = xs.getD jU.length [] := by
  unfold nthPairListW
  have hfold : ∀ (ys : List Bool) (ls : List Word),
      ys.foldl (fun acc _ => sndWord acc) (encodePairList ls) = encodePairList (ls.drop ys.length) := by
    intro ys; induction ys with
    | nil => intro ls; simp
    | cons _ ys ih =>
      intro ls; rw [List.foldl_cons]
      cases ls with
      | nil =>
        have hnil : sndWord [] = [] := rfl
        have hnil2 : encodePairList [] = [] := rfl
        rw [hnil2, hnil, List.drop_nil]
        simpa only [hnil2, List.drop_nil] using ih []
      | cons hd tl =>
        simp only [encodePairList, sndWord_pairWord, List.length_cons, List.drop_succ_cons]
        exact ih tl
  rw [hfold]
  cases hdrop : xs.drop jU.length with
  | nil =>
    have hle : xs.length ≤ jU.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hfst : fstWord [] = [] := rfl
    simp [encodePairList, hfst, List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
  | cons hd tl =>
    have hget : xs[jU.length]? = some hd := by
      have h1 : (xs.drop jU.length).head? = xs[jU.length]? := List.head?_drop
      rw [hdrop] at h1; exact h1.symm
    simp [encodePairList, fstWord_pairWord, List.getD_eq_getElem?_getD, hget]

private theorem core_nthPairListW : CorePolyTimeFn (fun p => nthPairListW (fstWord p) (sndWord p)) := by
  let step : Bool → Word → Word → Word := fun _ acc _ => sndWord acc
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_snd_of (core_fst_of core_snd)
  have hloop := core_loopBits_bounded core_fst core_snd hstep
    (fun u acc => acc.length ≤ (sndWord u).length) 1 1
    (fun _ => le_rfl) (fun u _ acc h => ⟨by
      have := sndWord_length_le u; rw [Nat.one_mul, Nat.pow_one]; omega,
      le_trans (sndWord_length_le acc) h⟩)
  exact (core_fst_of hloop).of_eq fun _ => rfl

/-- Sum of all canonical `Nat` entries in a right-nested `encodePairList`. -/
def sumPairListW (rowW : Word) : Word :=
  pairListStateFoldl (fun item st _ => addNatB st item) rowW [] []

private theorem sumPairListW_encode (xs : List Nat) :
    sumPairListW (encodePairList (xs.map encodeNatB)) = encodeNatB xs.sum := by
  unfold sumPairListW
  rw [pairListStateFoldl_encode]
  have hgen : ∀ (ys : List Nat) (acc : Nat),
      (ys.map encodeNatB).foldl (fun st item => addNatB st item) (encodeNatB acc) =
        encodeNatB (acc + ys.sum) := by
    intro ys; induction ys with
    | nil => intro acc; simp
    | cons y ys ih =>
      intro acc
      rw [List.map_cons, List.foldl_cons, addNatB_eq_encode, decodeNatB_encodeNatB,
        decodeNatB_encodeNatB, ih (acc + y), List.sum_cons]
      congr 1; omega
  simpa only [encodeNatB, Nat.zero_add] using hgen xs 0

private theorem core_sumPairListW : CorePolyTimeFn sumPairListW := by
  let step : Word → Word → Word → Word := fun item st _ => addNatB st item
  have hstep : CorePolyTimeFn (fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_addNatB_of (core_fst_of core_snd) core_fst
  have hfold := core_pairListStateFoldl core_id (core_const []) hstep
    (fun u st remLen => st.length + remLen ≤ u.length) 2 1
    (fun _ => by simp)
    (fun u st remLen _ h => by rw [Nat.pow_one]; omega)
    (fun u item st remLen remNext hlt _ h => by
      have ha := (addNatB_spec st item).2.2
      dsimp only [step]; omega)
  exact hfold.of_eq fun rowW => by unfold sumPairListW pairListStateFoldl; rfl

/-- Clocked linear CDF scan on `p = pairWord rowW (pairWord lhsW shiftW)`: returns unary index
of the smallest prefix whose sum `accSum` satisfies `decodeNatB lhsW < decodeNatB accSum * 2 ^ shiftW.length`. -/
def cdfScanW (p : Word) : Word :=
  let step : Word → Word → Word → Word := fun item st u =>
    let done := (fstWord (fstWord st)).headD false
    let accSum := sndWord (fstWord st)
    let iU := sndWord st
    if done then st
    else
      let accSum' := addNatB accSum item
      let rhs := zeroPad (sndWord (sndWord u)) ++ accSum'
      if ltNatB (fstWord (sndWord u)) rhs then pairWord (pairWord [true] accSum') iU
      else pairWord (pairWord [false] accSum') (true :: iU)
  sndWord (pairListStateFoldl step (fstWord p) (pairWord (pairWord [false] []) []) p)

private theorem core_cdfScanW : CorePolyTimeFn cdfScanW := by
  let step : Word → Word → Word → Word := fun item st u =>
    let done := (fstWord (fstWord st)).headD false
    let accSum := sndWord (fstWord st)
    let iU := sndWord st
    if done then st
    else
      let accSum' := addNatB accSum item
      let rhs := zeroPad (sndWord (sndWord u)) ++ accSum'
      if ltNatB (fstWord (sndWord u)) rhs then pairWord (pairWord [true] accSum') iU
      else pairWord (pairWord [false] accSum') (true :: iU)
  have hitem := core_fst
  have hst := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hdone := core_headD_false (core_fst_of (core_fst_of hst))
  have haccSum := core_snd_of (core_fst_of hst)
  have hiU := core_snd_of hst
  have hacc' := core_addNatB_of haccSum hitem
  have hrhs := core_append (core_comp core_zeroPad (core_snd_of (core_snd_of hu))) hacc'
  have hlt := core_ltNatB_of (core_fst_of (core_snd_of hu)) hrhs
  have hbranch := core_iteBool hlt
    (core_pair (core_pair (core_const [true]) hacc') hiU)
    (core_pair (core_pair (core_const [false]) hacc') (core_consBit_of hiU true))
  have hstep : CorePolyTimeFn (fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hdone hst hbranch).of_eq fun _ => rfl
  let P (u st : Word) (remLen : Nat) : Prop :=
    ∃ done accSum iU, st = pairWord (pairWord [done] accSum) iU ∧
      accSum.length + iU.length + 2 * remLen ≤ 2 * (fstWord u).length
  have hfold := core_pairListStateFoldl core_fst
    (core_const (pairWord (pairWord [false] []) [])) hstep P 12 1
    (fun _ => ⟨false, [], [], rfl, by simp⟩)
    (fun u st remLen _ ⟨done, accSum, iU, hst, hpot⟩ => by
      subst hst
      have hfu := fstWord_length_le u
      simp only [pairWord_length, List.length_singleton, Nat.pow_one]; omega)
    (fun u item st remLen remNext hlt _ ⟨done, accSum, iU, hst, hpot⟩ => by
      subst hst
      dsimp only [step]
      simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons]
      cases done
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ha := (addNatB_spec accSum item).2.2
        split_ifs
        · exact ⟨true, addNatB accSum item, iU, rfl, by omega⟩
        · exact ⟨false, addNatB accSum item, true :: iU, rfl, by simp only [List.length_cons]; omega⟩
      · exact ⟨true, accSum, iU, rfl, by omega⟩)
  exact core_snd_of hfold

private theorem cdfScanW_spec {m : Nat} (w : Fin m → Nat) (htot : 0 < ∑ j : Fin m, w j)
    (s : Nat) (u : Fin (2 ^ s)) (shiftW : Word) (hsh : shiftW.length = s) :
    (cdfScanW (pairWord (encodePairList (List.ofFn fun j : Fin m => encodeNatB (w j)))
      (pairWord (encodeNatB (u.1 * ∑ j : Fin m, w j)) shiftW))).length =
      (cdfGridSample w htot s u).1 := by
  dsimp only [cdfScanW]
  rw [fstWord_pairWord, pairListStateFoldl_encode]
  let T := ∑ j : Fin m, w j
  let lhs := u.1 * T
  let stepCdf : Word → Word → Word := fun st item =>
    let d := (fstWord (fstWord st)).headD false
    let aS := sndWord (fstWord st)
    let iU := sndWord st
    if d then st
    else
      let aS' := addNatB aS item
      let rhs := zeroPad shiftW ++ aS'
      if ltNatB (encodeNatB lhs) rhs then pairWord (pairWord [true] aS') iU
      else pairWord (pairWord [false] aS') (true :: iU)
  have hstep_run : ∀ (d k : Nat) (hk : k + d = m) (done : Bool) (accSum : Nat) (iLen : Nat),
      (done = true → iLen < m ∧ lhs < accSum * 2 ^ s) →
      (done = false → iLen = k ∧ accSum = ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < k), w j ∧
        accSum * 2 ^ s ≤ lhs) →
      (sndWord ((List.ofFn fun j : Fin d => encodeNatB (w ⟨k + j.1, by omega⟩)).foldl stepCdf
        (pairWord (pairWord [done] (encodeNatB accSum)) (List.replicate iLen true)))).length =
      if done then iLen else (cdfGridSample w htot s u).1 := by
    intro d
    induction d with
    | zero =>
      intro k hk done accSum iLen htrue hfalse
      simp only [List.ofFn_zero, List.foldl_nil, sndWord_pairWord, List.length_replicate]
      cases done
      · exfalso
        have hkm : k = m := by omega
        rcases hfalse rfl with ⟨_, hsum, hle⟩
        have hall : (Finset.univ.filter fun j : Fin m => j.1 < k) = Finset.univ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; have := j.isLt; omega
        rw [hall] at hsum
        have hlt : lhs < T * 2 ^ s := by
          dsimp only [lhs, T]; rw [Nat.mul_comm (∑ j, w j) (2 ^ s)]
          exact Nat.mul_lt_mul_of_pos_right u.isLt htot
        dsimp only [T] at hlt; rw [hsum] at hle; omega
      · rfl
    | succ d ih =>
      intro k hk done accSum iLen htrue hfalse
      rw [List.ofFn_succ, List.foldl_cons]
      have hshift_list : (List.ofFn fun j : Fin d => encodeNatB (w ⟨k + (j.succ).1, by omega⟩)) =
          (List.ofFn fun j : Fin d => encodeNatB (w ⟨k + 1 + j.1, by omega⟩)) :=
        congrArg List.ofFn (funext fun j => congrArg encodeNatB (congrArg w (Fin.ext (by simp; omega))))
      rw [hshift_list]
      cases done
      · rcases hfalse rfl with ⟨hiLen, hacc, hle⟩
        rw [hacc] at hle ⊢; rw [hiLen]
        let idx : Fin m := ⟨k, by omega⟩
        have hlo_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < k), w j = cdfLo w idx := rfl
        have hlt_iff : ltNatB (encodeNatB lhs) (zeroPad shiftW ++ encodeNatB (cdfUp w idx)) = true ↔
            lhs < cdfUp w idx * 2 ^ s := by
          rw [ltNatB_iff, decodeNatB_encodeNatB, zeroPad, hsh, decodeNatB_replicate_false_append,
            decodeNatB_encodeNatB, Nat.mul_comm (2 ^ s)]
        have hrew_idx : (⟨k + (0 : Fin (d + 1)).1, by omega⟩ : Fin m) = idx := Fin.ext (by simp [idx])
        have houter : stepCdf (pairWord (pairWord [false] (encodeNatB (cdfLo w idx))) (List.replicate k true))
              (encodeNatB (w ⟨k + (0 : Fin (d + 1)).1, by omega⟩)) =
            if ltNatB (encodeNatB lhs) (zeroPad shiftW ++ encodeNatB (cdfUp w idx)) then
              pairWord (pairWord [true] (encodeNatB (cdfUp w idx))) (List.replicate k true)
            else pairWord (pairWord [false] (encodeNatB (cdfUp w idx))) (List.replicate (k + 1) true) := by
          dsimp only [stepCdf]
          simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.false_eq_true,
            ↓reduceIte, hrew_idx, addNatB_eq_encode, decodeNatB_encodeNatB, ← cdfUp_eq_cdfLo_add,
            List.replicate_succ]
        rw [hlo_eq, houter]
        by_cases hhit : ltNatB (encodeNatB lhs) (zeroPad shiftW ++ encodeNatB (cdfUp w idx)) = true
        · simp only [hhit, ↓reduceIte]
          have hlt_val := hlt_iff.mp hhit
          have hres := ih (k + 1) (by omega) true (cdfUp w idx) k
            (fun _ => ⟨by omega, hlt_val⟩) (fun h => by cases h)
          simp only [↓reduceIte] at hres
          rw [hres]
          have hsample : cdfGridSample w htot s u = idx := by
            rw [cdfGridSample_eq_iff, ← not_lt, lt_ceilDiv_iff htot, lt_ceilDiv_iff htot]
            push Not; exact ⟨by rw [← hlo_eq]; exact hle, hlt_val⟩
          rw [hsample]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
        · simp only [hhit, Bool.false_eq_true, ↓reduceIte]
          have hge_val : cdfUp w idx * 2 ^ s ≤ lhs := by
            have := mt hlt_iff.mpr hhit; omega
          have hup_lt : cdfUp w idx = ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < k + 1), w j := by
            unfold cdfUp; congr 1; ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx]; omega
          have hres := ih (k + 1) (by omega) false (cdfUp w idx) (k + 1)
            (fun h => by cases h) (fun _ => ⟨rfl, hup_lt, hge_val⟩)
          simpa only [Bool.false_eq_true, ↓reduceIte] using hres
      · have houter_t : stepCdf (pairWord (pairWord [true] (encodeNatB accSum)) (List.replicate iLen true))
              (encodeNatB (w ⟨k + (0 : Fin (d + 1)).1, by omega⟩)) =
            pairWord (pairWord [true] (encodeNatB accSum)) (List.replicate iLen true) := by
          dsimp only [stepCdf]; simp only [fstWord_pairWord, List.headD_cons, ↓reduceIte]
        rw [houter_t]
        have hres := ih (k + 1) (by omega) true accSum iLen htrue (fun h => by cases h)
        simpa only [↓reduceIte] using hres
  have h0 := hstep_run m 0 (Nat.zero_add m) false 0 0 (fun h => by cases h)
    (fun _ => ⟨rfl, by simp, by simp⟩)
  have hofFn : (List.ofFn fun j : Fin m => encodeNatB (w j)) =
      (List.ofFn fun j : Fin m => encodeNatB (w ⟨0 + j.1, by omega⟩)) :=
    congrArg List.ofFn (funext fun j => congrArg encodeNatB (congrArg w (Fin.ext (Nat.zero_add j.1).symm)))
  have hstep_eq : (fun st item =>
        let done := (fstWord (fstWord st)).headD false
        let accSum := sndWord (fstWord st)
        let iU := sndWord st
        if done then st
        else
          let accSum' := addNatB accSum item
          let rhs := zeroPad (sndWord (sndWord (pairWord (encodePairList (List.ofFn fun j : Fin m => encodeNatB (w j)))
            (pairWord (encodeNatB lhs) shiftW)))) ++ accSum'
          if ltNatB (fstWord (sndWord (pairWord (encodePairList (List.ofFn fun j : Fin m => encodeNatB (w j)))
            (pairWord (encodeNatB lhs) shiftW)))) rhs then pairWord (pairWord [true] accSum') iU
          else pairWord (pairWord [false] accSum') (true :: iU)) = stepCdf := by
    funext st item; dsimp only [stepCdf]; simp only [fstWord_pairWord, sndWord_pairWord]
  change (sndWord ((List.ofFn fun j : Fin m => encodeNatB (w j)).foldl _
    (pairWord (pairWord [false] []) []))).length = _
  rw [hstep_eq, hofFn]
  simpa only [Bool.false_eq_true, ↓reduceIte, encodeNatB, List.replicate_zero] using h0

/-- Clocked unary threshold `k₀ = ⌈n · (5000·den + 4995·num) / (10000·den)⌉` computed via addition. -/
def thresholdUnaryW (num den : Nat) (uN : Word) : Word :=
  let target := mulNatB (unaryToBinW uN) (encodeNatB (5000 * den + 4995 * num))
  let stepB := encodeNatB (10000 * den)
  fstWord (sndWord (uN.foldl (fun acc _ =>
    let rem := fstWord acc
    let jU := fstWord (sndWord acc)
    let cur := sndWord (sndWord acc)
    if rem.isEmpty then acc
    else if ltNatB cur target then pairWord rem.tail (pairWord (true :: jU) (addNatB cur stepB))
    else pairWord rem.tail (pairWord jU cur))
    (pairWord uN (pairWord [] []))))

private theorem core_thresholdUnaryW (num den : Nat) : CorePolyTimeFn (thresholdUnaryW num den) := by
  let targetFn : Word → Word := fun u => mulNatB (unaryToBinW u) (encodeNatB (5000 * den + 4995 * num))
  let stepB := encodeNatB (10000 * den)
  let step : Bool → Word → Word → Word := fun _ acc u =>
    let rem := fstWord acc
    let jU := fstWord (sndWord acc)
    let cur := sndWord (sndWord acc)
    if rem.isEmpty then acc
    else if ltNatB cur (targetFn u) then pairWord rem.tail (pairWord (true :: jU) (addNatB cur stepB))
    else pairWord rem.tail (pairWord jU cur)
  have hacc := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hrem := core_fst_of hacc
  have hjU := core_fst_of (core_snd_of hacc)
  have hcur := core_snd_of (core_snd_of hacc)
  have htarget := core_mulNatB_of (core_comp core_unaryToBinW hu)
    (core_const (encodeNatB (5000 * den + 4995 * num)))
  have hlt := core_ltNatB_of hcur htarget
  have hbranch := core_iteBool hlt
    (core_pair (core_tailW_of hrem) (core_pair (core_consBit_of hjU true)
      (core_addNatB_of hcur (core_const stepB))))
    (core_pair (core_tailW_of hrem) (core_pair hjU hcur))
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc hbranch).of_eq fun p => by
      dsimp only [step, targetFn]
      cases fstWord (fstWord (sndWord p))
      · rfl
      · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        cases ltNatB (sndWord (sndWord (fstWord (sndWord p))))
          (mulNatB (unaryToBinW (sndWord (sndWord p))) (encodeNatB (5000 * den + 4995 * num))) <;> rfl
  let cS := stepB.length + 1
  have hloop := core_loopBits_bounded core_id
    (core_pair core_id (core_pair (core_const []) (core_const []))) hstep
    (fun u acc => ∃ rem jU cur, acc = pairWord rem (pairWord jU cur) ∧
      rem.length + jU.length ≤ u.length ∧ cur.length ≤ (u.length - rem.length) * cS)
    (cS + 10) 1
    (fun u => ⟨u, [], [], rfl, by simp, by simp⟩)
    (fun u _ acc ⟨rem, jU, cur, hacc, hrj, hcur⟩ => by
      subst hacc
      refine ⟨by simp only [pairWord_length, Nat.pow_one]
                 have hm1 : (cS + 10) * (u.length + 1) = u.length * cS + cS + 10 * u.length + 10 := by ring
                 have hm2 : (u.length - rem.length) * cS ≤ u.length * cS := Nat.mul_le_mul_right cS (Nat.sub_le _ _)
                 omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], jU, cur, by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hrj, hcur⟩
      | cons _ rs =>
        dsimp only [step]
        simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
          ↓reduceIte, List.tail_cons]
        split_ifs
        · refine ⟨rs, true :: jU, addNatB cur stepB, rfl, by simp only [List.length_cons] at hrj ⊢; omega, ?_⟩
          have ha := (addNatB_spec cur stepB).2.2
          have hsub : u.length - rs.length = (u.length - (rs.length + 1)) + 1 := by
            simp only [List.length_cons] at hrj; omega
          simp only [List.length_cons] at hcur
          rw [hsub, Nat.add_mul, Nat.one_mul]; dsimp only [cS] at hcur ⊢; omega
        · refine ⟨rs, jU, cur, rfl, by simp only [List.length_cons] at hrj ⊢; omega, ?_⟩
          have hle : u.length - (rs.length + 1) ≤ u.length - rs.length := by omega
          exact le_trans hcur (Nat.mul_le_mul_right cS hle))
  exact (core_fst_of (core_snd_of hloop)).of_eq fun _ => rfl

private theorem thresholdUnaryW_length {num den : Nat} (hden : 0 < den) (h2 : 2 * num < den)
    (uN : Word) :
    (thresholdUnaryW num den uN).length =
      Nat.ceil ((uN.length : ℝ) * (1 / 2 + (4995 / 10000 : ℝ) * ((num : ℝ) / (den : ℝ)))) := by
  let A := 5000 * den + 4995 * num
  let B := 10000 * den
  have hB_pos : 0 < B := by dsimp only [B]; omega
  have hAB : A < B := by dsimp only [A, B]; omega
  let k0 := (uN.length * A + B - 1) / B
  have hk0_le : k0 ≤ uN.length := by
    dsimp only [k0]
    have hmul : uN.length * A + B - 1 < (uN.length + 1) * B := by
      have : uN.length * A ≤ uN.length * B := Nat.mul_le_mul_left _ (le_of_lt hAB)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hlt := (Nat.div_lt_iff_lt_mul hB_pos).mpr hmul
    omega
  have hceil_eq : k0 = Nat.ceil ((uN.length : ℝ) * (1 / 2 + (4995 / 10000 : ℝ) * ((num : ℝ) / (den : ℝ)))) := by
    by_cases hu0 : uN.length = 0
    · simp only [k0, hu0, Nat.zero_mul, Nat.zero_add, Nat.cast_zero, zero_mul, Nat.ceil_zero]
      exact Nat.div_eq_of_lt (by omega)
    · have hk0_pos : 1 ≤ k0 := by
        dsimp only [k0]
        have hApos : 1 ≤ A := by dsimp only [A]; omega
        have hmul : 1 ≤ uN.length * A := Nat.mul_pos (by omega) hApos
        exact (Nat.le_div_iff_mul_le hB_pos).mpr (by omega)
      symm
      rw [Nat.ceil_eq_iff (by omega : k0 ≠ 0)]
      have hreal : (uN.length : ℝ) * (1 / 2 + (4995 / 10000 : ℝ) * ((num : ℝ) / (den : ℝ))) =
          ((uN.length * A : Nat) : ℝ) / (B : ℝ) := by
        dsimp only [A, B]; push_cast
        have hd : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
        field_simp [hd]; ring
      rw [hreal]
      have hBr : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
      constructor
      · rw [lt_div_iff₀ hBr]
        have h1 : (k0 - 1) * B < uN.length * A := (lt_ceilDiv_iff hB_pos).mp (by omega : k0 - 1 < k0)
        exact_mod_cast h1
      · rw [div_le_iff₀ hBr]
        have h1 : uN.length * A ≤ k0 * B := by
          dsimp only [k0]
          have hmod := Nat.div_add_mod (uN.length * A + B - 1) B
          have hlt := Nat.mod_lt (uN.length * A + B - 1) hB_pos
          rw [Nat.mul_comm B] at hmod; omega
        exact_mod_cast h1
  dsimp only [thresholdUnaryW]
  let stepF : Word → Bool → Word := fun acc _ =>
    let r := fstWord acc; let jU := fstWord (sndWord acc); let cur := sndWord (sndWord acc)
    if r.isEmpty then acc
    else if ltNatB cur (mulNatB (unaryToBinW uN) (encodeNatB A)) then
      pairWord r.tail (pairWord (true :: jU) (addNatB cur (encodeNatB B)))
    else pairWord r.tail (pairWord jU cur)
  have hfold : ∀ (xs rem : Word) (j : Nat), rem.length = xs.length → j ≤ k0 →
      (fstWord (sndWord (xs.foldl stepF
        (pairWord rem (pairWord (List.replicate j true) (encodeNatB (j * B))))))).length =
      min k0 (j + rem.length) := by
    intro xs; induction xs with
    | nil => intro rem j h hjk; cases rem with | nil => simp; omega | cons _ _ => simp at h
    | cons c xs ih =>
      intro rem j h hjk; cases rem with
      | nil => simp at h
      | cons a rs =>
        rw [List.foldl_cons]
        have hlt_iff : ltNatB (encodeNatB (j * B)) (encodeNatB (uN.length * A)) = true ↔ j < k0 := by
          rw [ltNatB_iff, decodeNatB_encodeNatB, decodeNatB_encodeNatB]
          exact (lt_ceilDiv_iff hB_pos).symm
        by_cases hj : j < k0
        · have hs1 : stepF (pairWord (a :: rs) (pairWord (List.replicate j true) (encodeNatB (j * B)))) c =
              pairWord rs (pairWord (List.replicate (j + 1) true) (encodeNatB ((j + 1) * B))) := by
            dsimp only [stepF]
            simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
              ↓reduceIte, List.tail_cons, mulNatB_eq_encode, unaryToBinW, decodeNatB_encodeNatB,
              hlt_iff.mpr hj, addNatB_eq_encode, List.replicate_succ, show j * B + B = (j + 1) * B by ring]
          rw [hs1, ih rs (j + 1) (Nat.succ.inj h) (by omega)]
          simp only [List.length_cons]; omega
        · have hj_eq : j = k0 := by omega
          have hfalse : ltNatB (encodeNatB (j * B)) (encodeNatB (uN.length * A)) = false := by
            cases hq : ltNatB (encodeNatB (j * B)) (encodeNatB (uN.length * A))
            · rfl
            · exact False.elim (hj (hlt_iff.mp hq))
          have hs0 : stepF (pairWord (a :: rs) (pairWord (List.replicate j true) (encodeNatB (j * B)))) c =
              pairWord rs (pairWord (List.replicate j true) (encodeNatB (j * B))) := by
            dsimp only [stepF]
            simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
              ↓reduceIte, List.tail_cons, mulNatB_eq_encode, unaryToBinW, decodeNatB_encodeNatB,
              hfalse]
          rw [hs0, ih rs j (Nat.succ.inj h) hjk, hj_eq]
          simp only [List.length_cons]; omega
  have h0 := hfold uN uN 0 rfl (Nat.zero_le _)
  simp only [List.replicate_zero, Nat.zero_mul, encodeNatB, Nat.zero_add,
    min_eq_left hk0_le] at h0
  rw [← hceil_eq]
  exact h0

/-- Combinatorial unranking of length-`m` strings with exactly `j` `false` bits (`r < C(m, j)`). -/
def unrankFalseList : Nat → Nat → Nat → Word
  | 0, _, _ => []
  | m + 1, j, r =>
    let c := m.choose j
    if r < c then true :: unrankFalseList m j r
    else false :: unrankFalseList m (j - 1) (r - c)

/-- Number of `false` (`+1`) bits in a binary word. -/
def countFalse (w : Word) : Nat := (w.filter fun b => !b).length

private theorem unrankFalseList_length (m j r : Nat) : (unrankFalseList m j r).length = m := by
  induction m generalizing j r with
  | zero => rfl
  | succ m ih => dsimp only [unrankFalseList]; split_ifs <;> simp [ih]

private theorem unrankFalseList_countFalse (m j r : Nat) (hjm : j ≤ m) (hr : r < m.choose j) :
    countFalse (unrankFalseList m j r) = j := by
  induction m generalizing j r with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | succ m ih =>
    dsimp only [unrankFalseList]
    split_ifs with hlt
    · have hle : j ≤ m := by
        by_contra hgt; push Not at hgt
        rw [Nat.choose_eq_zero_of_lt (by omega)] at hlt; omega
      simp only [countFalse, List.filter_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih j r hle hlt
    · have hjpos : 1 ≤ j := by
        by_contra hj0
        have h0 : j = 0 := by omega
        subst h0
        simp only [Nat.choose_zero_right] at hr hlt; omega
      have hrec : (m + 1).choose j = m.choose j + m.choose (j - 1) := by
        cases j with | zero => omega | succ j' => rw [Nat.choose_succ_succ, Nat.add_comm]; rfl
      have hsub := ih (j - 1) (r - m.choose j) (by omega) (by omega)
      have hstep : countFalse (false :: unrankFalseList m (j - 1) (r - m.choose j)) =
          countFalse (unrankFalseList m (j - 1) (r - m.choose j)) + 1 := rfl
      rw [hstep, hsub]; omega

private theorem unrankFalseList_bij (m j : Nat) (hjm : j ≤ m) :
    (∀ r₁ r₂, r₁ < m.choose j → r₂ < m.choose j →
      unrankFalseList m j r₁ = unrankFalseList m j r₂ → r₁ = r₂) ∧
    (∀ w : Word, w.length = m → countFalse w = j →
      ∃ r, r < m.choose j ∧ unrankFalseList m j r = w) := by
  induction m generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    refine ⟨fun r₁ r₂ h1 h2 _ => by simp at h1 h2; omega, fun w hw _ => ?_⟩
    cases w with | nil => exact ⟨0, by simp, rfl⟩ | cons _ _ => simp at hw
  | succ m ih =>
    constructor
    · intro r₁ r₂ h1 h2 heq
      dsimp only [unrankFalseList] at heq
      split_ifs at heq with c1 c2 c2
      · have hle : j ≤ m := by
          by_contra hgt; rw [Nat.choose_eq_zero_of_lt (by omega)] at c1; omega
        exact (ih j hle).1 r₁ r₂ c1 c2 (List.cons.inj heq).2
      · cases heq
      · cases heq
      · have hjpos : 1 ≤ j := by
          by_contra hj0
          have h0 : j = 0 := by omega
          subst h0
          simp only [Nat.choose_zero_right] at h1 c1; omega
        have hrec : (m + 1).choose j = m.choose j + m.choose (j - 1) := by
          cases j with | zero => omega | succ j' => rw [Nat.choose_succ_succ, Nat.add_comm]; rfl
        have hsub := (ih (j - 1) (by omega)).1 (r₁ - m.choose j) (r₂ - m.choose j)
          (by omega) (by omega) (List.cons.inj heq).2
        omega
    · intro w hw hc
      cases w with
      | nil => simp at hw
      | cons b bs =>
        cases b
        · have hc_bs : countFalse bs + 1 = j := by
            simpa only [countFalse, List.filter_cons, Bool.not_false, ↓reduceIte, List.length_cons] using hc
          have hjpos : 1 ≤ j := by omega
          have hrec : (m + 1).choose j = m.choose j + m.choose (j - 1) := by
            cases j with | zero => omega | succ j' => rw [Nat.choose_succ_succ, Nat.add_comm]; rfl
          obtain ⟨r', hr', hbs⟩ := (ih (j - 1) (by omega)).2 bs (by simp at hw; omega) (by omega)
          refine ⟨m.choose j + r', by omega, ?_⟩
          dsimp only [unrankFalseList]
          simp only [show ¬(m.choose j + r' < m.choose j) by omega, ↓reduceIte,
            Nat.add_sub_cancel_left, hbs]
        · have hc_bs : countFalse bs = j := by
            simpa only [countFalse, List.filter_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hc
          have hle : j ≤ m := by
            have hcf : countFalse bs ≤ bs.length := List.length_filter_le _ _
            simp only [List.length_cons] at hw; omega
          obtain ⟨r', hr', hbs⟩ := (ih j hle).2 bs (by simp at hw; omega) hc_bs
          have hrec : m.choose j ≤ (m + 1).choose j := by
            cases j with | zero => simp | succ j' => rw [Nat.choose_succ_succ]; exact Nat.le_add_left _ _
          refine ⟨r', lt_of_lt_of_le hr' hrec, ?_⟩
          dsimp only [unrankFalseList]
          simp only [hr', ↓reduceIte, hbs]

/-- Clocked word-level unranking transducer matching `unrankFalseList`. -/
def unrankFalseWeightW (uN iU rW : Word) : Word :=
  let step : Word → Word := fun st =>
    let mU := fstWord (fstWord st)
    let jU := sndWord (fstWord st)
    let rCur := fstWord (sndWord st)
    let outRev := sndWord (sndWord st)
    if mU.isEmpty then st
    else
      let m' := mU.tail
      let c := nthPairListW jU (binomMassRowW 1 1 m')
      if ltNatB rCur c then pairWord (pairWord m' jU) (pairWord rCur (true :: outRev))
      else pairWord (pairWord m' jU.tail) (pairWord (subNatB rCur c) (false :: outRev))
  (sndWord (sndWord (uN.foldl (fun st _ => step st) (pairWord (pairWord uN iU) (pairWord rW []))))).reverse

private theorem core_unrankFalseWeightW :
    CorePolyTimeFn (fun p => unrankFalseWeightW (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  let step : Word → Word := fun st =>
    let mU := fstWord (fstWord st)
    let jU := sndWord (fstWord st)
    let rCur := fstWord (sndWord st)
    let outRev := sndWord (sndWord st)
    if mU.isEmpty then st
    else
      let m' := mU.tail
      let c := nthPairListW jU (binomMassRowW 1 1 m')
      if ltNatB rCur c then pairWord (pairWord m' jU) (pairWord rCur (true :: outRev))
      else pairWord (pairWord m' jU.tail) (pairWord (subNatB rCur c) (false :: outRev))
  have hmU := core_fst_of core_fst
  have hjU := core_snd_of core_fst
  have hrCur := core_fst_of core_snd
  have hout := core_snd_of core_snd
  have hm' := core_tailW_of hmU
  have hc := core_pair_apply core_nthPairListW hjU (core_comp (core_binomMassRowW 1 1) hm')
  have hlt := core_ltNatB_of hrCur hc
  have hbranch := core_iteBool hlt
    (core_pair (core_pair hm' hjU) (core_pair hrCur (core_consBit_of hout true)))
    (core_pair (core_pair hm' (core_tailW_of hjU))
      (core_pair (core_subNatB_of hrCur hc) (core_consBit_of hout false)))
  have hstep1 : CorePolyTimeFn step :=
    (core_ite (core_isNil_of hmU) core_id hbranch).of_eq fun st => by
      dsimp only [step]
      cases fstWord (fstWord st)
      · rfl
      · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        cases ltNatB (fstWord (sndWord st))
          (nthPairListW (sndWord (fstWord st)) (binomMassRowW 1 1 (fstWord (fstWord st)).tail)) <;> rfl
  have hstep : CorePolyTimeFn (fun p => step (fstWord (sndWord p))) :=
    core_comp hstep1 (core_fst_of core_snd)
  let hinit := core_pair (core_pair core_fst (core_fst_of core_snd))
    (core_pair (core_snd_of core_snd) (core_const []))
  let P (u st : Word) : Prop :=
    ∃ mU jU rCur outRev, st = pairWord (pairWord mU jU) (pairWord rCur outRev) ∧
      mU.length + outRev.length = (fstWord u).length ∧
      jU.length ≤ (fstWord (sndWord u)).length ∧
      rCur.length ≤ (sndWord (sndWord u)).length
  have hloop := core_loopBits_bounded (stepFn := fun _ st _ => step st) core_fst hinit hstep P 14 1
    (fun u => ⟨fstWord u, fstWord (sndWord u), sndWord (sndWord u), [], rfl, Nat.add_zero _, le_rfl, le_rfl⟩)
    (fun u _ st ⟨mU, jU, rCur, outRev, hst, hmo, hj, hr⟩ => by
      subst hst
      have hf := fstWord_length_le u
      have hs := sndWord_length_le u
      have hsf := le_trans (fstWord_length_le (sndWord u)) hs
      have hss := le_trans (sndWord_length_le (sndWord u)) hs
      refine ⟨by simp only [pairWord_length, Nat.pow_one]; omega, ?_⟩
      dsimp only [step]; simp only [fstWord_pairWord, sndWord_pairWord]
      cases mU with
      | nil => exact ⟨[], jU, rCur, outRev, rfl, hmo, hj, hr⟩
      | cons _ ms =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        by_cases hlt : ltNatB rCur (nthPairListW jU (binomMassRowW 1 1 ms)) = true
        · simp only [hlt, ↓reduceIte]
          exact ⟨ms, jU, rCur, true :: outRev, rfl,
            by simp only [List.length_cons] at hmo ⊢; omega, hj, hr⟩
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
          have hge : decodeNatB (nthPairListW jU (binomMassRowW 1 1 ms)) ≤ decodeNatB rCur := by
            have := mt (ltNatB_iff rCur (nthPairListW jU (binomMassRowW 1 1 ms))).mpr hlt; omega
          exact ⟨ms, jU.tail, subNatB rCur (nthPairListW jU (binomMassRowW 1 1 ms)), false :: outRev,
            rfl, by simp only [List.length_cons] at hmo ⊢; omega,
            le_trans (by cases jU <;> simp) hj, le_trans (subNatB_length_le_left hge) hr⟩)
  exact (core_revW_of (core_snd_of (core_snd_of hloop))).of_eq fun _ => rfl

private theorem unrankFalseWeightW_eq (uN iU : Word) (r : Nat) :
    unrankFalseWeightW uN iU (encodeNatB r) = unrankFalseList uN.length iU.length r := by
  unfold unrankFalseWeightW
  have hfold : ∀ (xs mU jU outRev : Word) (rv : Nat), mU.length = xs.length →
      (sndWord (sndWord (xs.foldl (fun st _ =>
        let m := fstWord (fstWord st); let j := sndWord (fstWord st)
        let rC := fstWord (sndWord st); let oR := sndWord (sndWord st)
        if m.isEmpty then st
        else
          let m' := m.tail; let c := nthPairListW j (binomMassRowW 1 1 m')
          if ltNatB rC c then pairWord (pairWord m' j) (pairWord rC (true :: oR))
          else pairWord (pairWord m' j.tail) (pairWord (subNatB rC c) (false :: oR)))
        (pairWord (pairWord mU jU) (pairWord (encodeNatB rv) outRev))))).reverse =
      outRev.reverse ++ unrankFalseList mU.length jU.length rv := by
    intro xs; induction xs with
    | nil =>
      intro mU jU outRev rv h
      cases mU with | nil => simp [unrankFalseList] | cons _ _ => simp at h
    | cons _ xs ih =>
      intro mU jU outRev rv h
      cases mU with
      | nil => simp at h
      | cons _ ms =>
        rw [List.foldl_cons]
        simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
          ↓reduceIte, List.tail_cons, List.length_cons]
        have hc_eq : nthPairListW jU (binomMassRowW 1 1 ms) = encodeNatB (ms.length.choose jU.length) := by
          rw [binomMassRowW_eq, nthPairListW_encode, binomMassNatList_eq]
          simp only [one_pow, Nat.mul_one, List.map_ofFn, List.getD_eq_getElem?_getD,
            List.getElem?_ofFn]
          by_cases hjm : jU.length < ms.length + 1
          · simp [hjm]
          · simp [hjm, Nat.choose_eq_zero_of_lt (by omega : ms.length < jU.length), encodeNatB]
        rw [hc_eq]
        have hlt_iff : ltNatB (encodeNatB rv) (encodeNatB (ms.length.choose jU.length)) = true ↔
            rv < ms.length.choose jU.length := by
          rw [ltNatB_iff, decodeNatB_encodeNatB, decodeNatB_encodeNatB]
        unfold unrankFalseList
        by_cases hlt : rv < ms.length.choose jU.length
        · simp only [hlt, hlt_iff.mpr hlt, ↓reduceIte]
          rw [ih ms jU (true :: outRev) rv (Nat.succ.inj h), List.reverse_cons, List.append_assoc,
            List.singleton_append]
        · have hf : ltNatB (encodeNatB rv) (encodeNatB (ms.length.choose jU.length)) = false := by
            cases hq : ltNatB (encodeNatB rv) (encodeNatB (ms.length.choose jU.length))
            · rfl
            · exact False.elim (hlt (hlt_iff.mp hq))
          have hge : decodeNatB (encodeNatB (ms.length.choose jU.length)) ≤ decodeNatB (encodeNatB rv) := by
            rw [decodeNatB_encodeNatB, decodeNatB_encodeNatB]; omega
          simp only [hlt, hf, Bool.false_eq_true, ↓reduceIte, subNatB_eq_encode hge,
            decodeNatB_encodeNatB]
          rw [ih ms jU.tail (false :: outRev) (rv - ms.length.choose jU.length) (Nat.succ.inj h),
            List.reverse_cons, List.append_assoc, List.singleton_append, List.length_tail]
  simpa only [List.reverse_nil, List.nil_append] using hfold uN uN iU [] r rfl

/-- First-stage seed length `s₁` for the binomial weight CDF grid sampler. -/
def lpv22SeedLen1 (den n : Nat) : Nat := (encodeNatB (600 * den * (n + 1))).length

/-- Second-stage seed length `s₂` for the Hamming-weight unranking uniform grid sampler. -/
def lpv22SeedLen2 (num den n : Nat) : Nat :=
  (encodeNatB (600 * den * n.choose (thresholdUnaryW num den (List.replicate n true)).length)).length

/-- Exact seed-length specification `s₁ + s₂` for the clocked Theorem 13 PRG with rational bias
`δ = num / den`. -/
def lpv22Thm13SeedLen (num den n : Nat) : Nat :=
  lpv22SeedLen1 den n + lpv22SeedLen2 num den n

private def lpv22M1W (den : Nat) (z : Word) : Word :=
  mulNatB (encodeNatB (600 * den)) (unaryToBinW (true :: fstWord z))

private theorem core_lpv22M1W (den : Nat) : CorePolyTimeFn (lpv22M1W den) :=
  core_mulNatB_of (core_const (encodeNatB (600 * den)))
    (core_comp core_unaryToBinW (core_consBit_of core_fst true))

private def lpv22WeightIndexW (num den : Nat) (z : Word) : Word :=
  let massRow := binomMassRowW (den + num) (den - num) (fstWord z)
  let total := sumPairListW massRow
  let m1 := lpv22M1W den z
  let u1 := takeW m1 (sndWord z)
  cdfScanW (pairWord massRow (pairWord (mulNatB u1 total) m1))

private theorem core_lpv22WeightIndexW (num den : Nat) : CorePolyTimeFn (lpv22WeightIndexW num den) := by
  have hmass := core_comp (core_binomMassRowW (den + num) (den - num)) core_fst
  have htot := core_comp core_sumPairListW hmass
  have hm1 := core_lpv22M1W den
  have hu1 := core_pair_apply core_takeW hm1 core_snd
  exact (core_comp core_cdfScanW (core_pair hmass (core_pair (core_mulNatB_of hu1 htot) hm1))).of_eq
    fun z => by dsimp only [lpv22WeightIndexW]

private def lpv22SampleRankW (num den : Nat) (z : Word) : Word :=
  let uN := fstWord z
  let pas := binomMassRowW 1 1 uN
  let k0U := thresholdUnaryW num den uN
  let iU := lpv22WeightIndexW num den z
  let m1 := lpv22M1W den z
  let m2 := mulNatB (encodeNatB (600 * den)) (nthPairListW k0U pas)
  let u2 := takeW m2 (dropW m1 (sndWord z))
  let binI := nthPairListW iU pas
  trimZerosW (dropW m2 (mulNatB u2 binI))

private theorem core_lpv22SampleRankW (num den : Nat) : CorePolyTimeFn (lpv22SampleRankW num den) := by
  have hpas := core_comp (core_binomMassRowW 1 1) core_fst
  have hk0U := core_comp (core_thresholdUnaryW num den) core_fst
  have hiU := core_lpv22WeightIndexW num den
  have hm1 := core_lpv22M1W den
  have hm2 := core_mulNatB_of (core_const (encodeNatB (600 * den)))
    (core_pair_apply core_nthPairListW hk0U hpas)
  have hu2 := core_pair_apply core_takeW hm2 (core_pair_apply core_dropW hm1 core_snd)
  have hbinI := core_pair_apply core_nthPairListW hiU hpas
  exact (core_trimZerosW_of (core_pair_apply core_dropW hm2 (core_mulNatB_of hu2 hbinI))).of_eq
    fun z => by dsimp only [lpv22SampleRankW]

/-- **Clocked Uniform PRG Transducer (`lpv22PrgWord num den`, `[F-LPV-4]`):**
Takes `z = pairWord (List.replicate n true) seed` and outputs a length-`n` binary string sampled
from the `HLV '16` / `LPV '22` CDF + Hamming-weight unranking sampler for bias `num / den`. -/
def lpv22PrgWord (num den : Nat) (z : Word) : Word :=
  if (dropW (lpv22WeightIndexW num den z) (thresholdUnaryW num den (fstWord z))).isEmpty then
    unrankFalseWeightW (fstWord z) (lpv22WeightIndexW num den z) (lpv22SampleRankW num den z)
  else fstWord z

/-- **Clocked `CorePolyTimeFn` Receipt (`[F-LPV-4]`):** `lpv22PrgWord num den` is uniform
polynomial-time computable in the pure functional fragment `CorePolyTimeFn`. -/
theorem lpv22PrgWord_corePolyTimeFn (num den : Nat) : CorePolyTimeFn (lpv22PrgWord num den) := by
  have hiU := core_lpv22WeightIndexW num den
  have hk0U := core_comp (core_thresholdUnaryW num den) core_fst
  have hcond := core_isNil_of (core_pair_apply core_dropW hiU hk0U)
  have hunrank := core_comp core_unrankFalseWeightW
    (core_pair core_fst (core_pair hiU (core_lpv22SampleRankW num den)))
  exact (core_iteBool hcond hunrank core_fst).of_eq fun z => by
    simp only [lpv22PrgWord, fstWord_pairWord, sndWord_pairWord]

/-- **Physical Clocked `BinaryMachine` Receipt (`[F-LPV-4]`):** `lpv22PrgWord num den` compiles
directly to a physical polynomial-time clocked 3-symbol `BinaryMachine` transducer (`BMPolyTimeFn`). -/
theorem lpv22PrgWord_bmPolyTimeFn (num den : Nat) : BMPolyTimeFn (lpv22PrgWord num den) :=
  coreWordExpr_to_bm_polyTimeFn (lpv22PrgWord_corePolyTimeFn num den)

/-! ### Section 3c: `Lemma 28` Approximate Coin Sampler & `Theorem 13` Unbounded-Width PRG -/

/-- Convert a `Word` into a length-`n` Boolean vector `Fin n → Bool` (padding with `false`). -/
def wordToFinVec (n : Nat) (w : Word) : Fin n → Bool :=
  fun i => w.getD i.1 false

private theorem list_ofFn_wordToFinVec {n : Nat} {w : Word} (h : w.length = n) :
    List.ofFn (wordToFinVec n w) = w := by
  refine List.ext_getElem (by simp [h]) fun i hi1 hi2 => ?_
  simp only [List.getElem_ofFn, wordToFinVec, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi2, Option.getD_some]

private theorem wordToFinVec_ofFn {n : Nat} (x : Fin n → Bool) :
    wordToFinVec n (List.ofFn x) = x := by
  funext i; simp [wordToFinVec, List.getD_eq_getElem?_getD]

private theorem decodeNatB_ofFn_divMod (s k : Nat) :
    decodeNatB (List.ofFn fun i : Fin s => (k / 2 ^ i.1) % 2 == 1) = k % 2 ^ s := by
  induction s generalizing k with
  | zero => simp [Nat.mod_one]
  | succ s ih =>
    rw [List.ofFn_succ, decodeNatB_cons]
    simp only [Fin.val_zero, Nat.pow_zero, Nat.div_one, Fin.val_succ]
    have hshift : (List.ofFn fun i : Fin s => (k / 2 ^ (i.1 + 1)) % 2 == 1) =
        List.ofFn fun i : Fin s => ((k / 2) / 2 ^ i.1) % 2 == 1 :=
      congrArg List.ofFn (funext fun i => by rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul])
    rw [hshift, ih (k / 2)]
    have hbit : (if (k % 2 == 1) = true then (1 : Nat) else 0) = k % 2 := by
      have hlt := Nat.mod_lt k (by omega : 0 < 2)
      interval_cases h : k % 2 <;> simp
    rw [hbit, Nat.pow_succ']
    have h1 := Nat.div_add_mod k 2
    have h2 := Nat.div_add_mod (k / 2) (2 ^ s)
    have hlt1 := Nat.mod_lt k (by omega : 0 < 2)
    have hlt2 := Nat.mod_lt (k / 2) (Nat.two_pow_pos s)
    have hdiv : k = (2 * 2 ^ s) * (k / 2 / 2 ^ s) + (2 * (k / 2 % 2 ^ s) + k % 2) := by linarith
    conv_rhs => rw [hdiv, Nat.mul_add_mod]
    exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem divMod_decodeNatB_ofFn {s : Nat} (x : Fin s → Bool) (i : Fin s) :
    ((decodeNatB (List.ofFn x) / 2 ^ i.1) % 2 == 1) = x i := by
  induction s with
  | zero => exact Fin.elim0 i
  | succ s ih =>
    rw [List.ofFn_succ, decodeNatB_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero, Nat.pow_zero, Nat.div_one]
      cases x 0 <;> simp
    · simp only [Fin.val_succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv2 : (2 * decodeNatB (List.ofFn fun i : Fin s => x i.succ) +
            if x 0 = true then 1 else 0) / 2 =
          decodeNatB (List.ofFn fun i : Fin s => x i.succ) := by
        cases x 0 <;> simp [Nat.mul_add_div]
      rw [hdiv2]; exact ih (fun j => x j.succ) j

private def finBoolEquivNat (s : Nat) : (Fin s → Bool) ≃ Fin (2 ^ s) where
  toFun x := ⟨decodeNatB (List.ofFn x), by simpa only [List.length_ofFn] using decodeNatB_lt_two_pow_pub (List.ofFn x)⟩
  invFun u i := (u.1 / 2 ^ i.1) % 2 == 1
  left_inv x := funext fun i => divMod_decodeNatB_ofFn x i
  right_inv u := Fin.ext ((decodeNatB_ofFn_divMod s u.1).trans (Nat.mod_eq_of_lt u.isLt))

private def seedSplitEquiv (s₁ s₂ : Nat) : (Fin (s₁ + s₂) → Bool) ≃ Fin (2 ^ s₁) × Fin (2 ^ s₂) :=
  { toFun := fun seed =>
      (finBoolEquivNat s₁ (fun j => seed ⟨j.1, by omega⟩),
       finBoolEquivNat s₂ (fun j => seed ⟨s₁ + j.1, by omega⟩))
    invFun := fun p i =>
      if h : i.1 < s₁ then (finBoolEquivNat s₁).symm p.1 ⟨i.1, h⟩
      else (finBoolEquivNat s₂).symm p.2 ⟨i.1 - s₁, by omega⟩
    left_inv := fun seed => by
      funext i
      by_cases h : i.1 < s₁
      · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]
      · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]
        congr 1; apply Fin.ext; simp only [Fin.val_mk]; omega
    right_inv := fun ⟨u₁, u₂⟩ => by
      ext1
      · have h1 : (fun j : Fin s₁ => if h : j.1 < s₁ then (finBoolEquivNat s₁).symm u₁ ⟨j.1, h⟩
            else (finBoolEquivNat s₂).symm u₂ ⟨j.1 - s₁, by omega⟩) = (finBoolEquivNat s₁).symm u₁ := by
          funext j; simp only [j.isLt, ↓reduceDIte]
        simpa only [h1] using (finBoolEquivNat s₁).apply_symm_apply u₁
      · have h2 : (fun j : Fin s₂ =>
            if h : s₁ + j.1 < s₁ then (finBoolEquivNat s₁).symm u₁ ⟨s₁ + j.1, h⟩
            else (finBoolEquivNat s₂).symm u₂ ⟨s₁ + j.1 - s₁, by omega⟩) = (finBoolEquivNat s₂).symm u₂ := by
          funext j
          have hnot : ¬ s₁ + j.1 < s₁ := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg ((finBoolEquivNat s₂).symm u₂) (Fin.ext (by simp only [Fin.val_mk]; omega))
        simpa only [h2] using (finBoolEquivNat s₂).apply_symm_apply u₂ }

private def thm13SeedEquiv (num den n : Nat) :
    (Fin (lpv22Thm13SeedLen num den n) → Bool) ≃
      Fin (2 ^ lpv22SeedLen1 den n) × Fin (2 ^ lpv22SeedLen2 num den n) :=
  seedSplitEquiv (lpv22SeedLen1 den n) (lpv22SeedLen2 num den n)

private theorem countFalse_ofFn_add_wt {n : Nat} (x : Fin n → Bool) :
    countFalse (List.ofFn x) + wt x = n := by
  induction n with
  | zero => simp [countFalse, wt]
  | succ n ih =>
    rw [List.ofFn_succ]
    have hwt : wt x = (if x 0 then 1 else 0) + wt (fun j : Fin n => x j.succ) := by
      unfold wt; rw [Fin.sum_univ_succ]
    have hcf : countFalse (x 0 :: List.ofFn fun i : Fin n => x i.succ) =
        (if x 0 then 0 else 1) + countFalse (List.ofFn fun i : Fin n => x i.succ) := by
      cases x 0 <;> simp [countFalse, Nat.add_comm]
    have hih := ih (fun j => x j.succ)
    rw [hwt, hcf]; cases x 0 <;> simp <;> omega

/-- Exact `[F-LPV-3]` product-measure formula for `roundPMF (fun _ => δ) x` in terms of
`i = countFalse (List.ofFn x)`: `roundPMF (fun _ => δ) x = (1/2 + δ/2)^i · (1/2 - δ/2)^(n - i)`
(correcting the `(1/2 - δ)^{n-i}` factor typo in `LPV '22` Appendix A). -/
theorem roundPMF_eq_pow_countFalse {n : Nat} (δ : ℝ) (x : Fin n → Bool) :
    roundPMF (fun _ => δ) x =
      (1 / 2 + δ / 2) ^ (countFalse (List.ofFn x)) *
        (1 / 2 - δ / 2) ^ (n - countFalse (List.ofFn x)) := by
  induction n with
  | zero => simp [roundPMF, countFalse]
  | succ n ih =>
    unfold roundPMF
    rw [Fin.prod_univ_succ, List.ofFn_succ]
    let x' : Fin n → Bool := fun j => x j.succ
    have hih : (∏ j : Fin n, (1 + boolSign (x' j) * δ) / 2) =
        (1 / 2 + δ / 2) ^ countFalse (List.ofFn x') * (1 / 2 - δ / 2) ^ (n - countFalse (List.ofFn x')) :=
      ih x'
    have hle : countFalse (List.ofFn x') ≤ n := by have := countFalse_ofFn_add_wt x'; omega
    cases h0 : x 0 with
    | false =>
      have hcf : countFalse (false :: List.ofFn x') = countFalse (List.ofFn x') + 1 := by simp [countFalse]
      change (1 + boolSign false * δ) / 2 * (∏ j : Fin n, (1 + boolSign (x' j) * δ) / 2) = _
      rw [hih, hcf, show n + 1 - (countFalse (List.ofFn x') + 1) = n - countFalse (List.ofFn x') by omega,
        pow_succ]
      simp only [boolSign, Bool.false_eq_true, ↓reduceIte]; ring
    | true =>
      have hcf : countFalse (true :: List.ofFn x') = countFalse (List.ofFn x') := by simp [countFalse]
      change (1 + boolSign true * δ) / 2 * (∏ j : Fin n, (1 + boolSign (x' j) * δ) / 2) = _
      rw [hih, hcf, show n + 1 - countFalse (List.ofFn x') = (n - countFalse (List.ofFn x')) + 1 by omega,
        pow_succ]
      simp only [boolSign, ↓reduceIte]; ring

private theorem choose_antitone_ge_half {n k i : Nat} (hk : n ≤ 2 * k) (hki : k ≤ i) :
    n.choose i ≤ n.choose k := by
  induction hdiff : i - k generalizing i with
  | zero =>
    have hik : i = k := by omega
    rw [hik]
  | succ d ih =>
    have hle_prev : n.choose (i - 1) ≤ n.choose k := ih (by omega) (by omega)
    have hstep : n.choose i ≤ n.choose (i - 1) := by
      let j := i - 1; rw [show i = j + 1 by omega]
      have h1 := Nat.descFactorial_eq_factorial_mul_choose n (j + 1)
      have h2 := Nat.descFactorial_eq_factorial_mul_choose n j
      have h3 := Nat.descFactorial_succ n j
      rw [Nat.factorial_succ] at h1
      have h5 : (j + 1) * j.factorial * n.choose (j + 1) ≤ (j + 1) * j.factorial * n.choose j := by
        calc (j + 1) * j.factorial * n.choose (j + 1)
            = (n - j) * (j.factorial * n.choose j) := by rw [← h1, h3, h2]
          _ ≤ (j + 1) * (j.factorial * n.choose j) := Nat.mul_le_mul_right _ (by omega)
          _ = (j + 1) * j.factorial * n.choose j := by ring
      exact Nat.le_of_mul_le_mul_left h5 (Nat.mul_pos (Nat.succ_pos j) (Nat.factorial_pos j))
    exact le_trans hstep hle_prev

private theorem encodeNatB_len_le_log2 {M : Nat} (hM : 1 ≤ M) :
    ((encodeNatB M).length : ℝ) ≤ Real.log (M : ℝ) / Real.log 2 + 1 := by
  have h1 : (2 : ℝ) ^ ((encodeNatB M).length - 1) ≤ (M : ℝ) := by
    exact_mod_cast two_pow_encodeNatB_len_sub_one_le hM
  have hlog := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlen1 : 1 ≤ (encodeNatB M).length := by cases M with | zero => omega | succ m => simp [encodeNatB]
  rw [Nat.cast_sub hlen1, Nat.cast_one] at hlog
  have hdiv : ((encodeNatB M).length : ℝ) - 1 ≤ Real.log (M : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr (by linarith)
  linarith

private def lpv22BinomMass (num den n : Nat) (j : Fin (n + 1)) : Nat :=
  n.choose j.1 * (den + num) ^ j.1 * (den - num) ^ (n - j.1)

private def lpv22K0 (num den n : Nat) : Nat :=
  (thresholdUnaryW num den (List.replicate n true)).length

private theorem lpv22BinomMass_sum_pos {num den n : Nat} (h2 : 2 * num < den) :
    0 < ∑ j : Fin (n + 1), lpv22BinomMass num den n j := by
  have hpos : 0 < lpv22BinomMass num den n ⟨0, Nat.succ_pos n⟩ := by
    simp only [lpv22BinomMass, Nat.choose_zero_right, pow_zero, Nat.mul_one, Nat.one_mul, Nat.sub_zero]
    exact Nat.pow_pos (by omega)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

private theorem lpv22PrgWord_eval_eq {num den n : Nat} (hnum : 0 < num) (h2 : 2 * num < den) (_hn : 1 ≤ n)
    (seed : Fin (lpv22Thm13SeedLen num den n) → Bool) :
    wordToFinVec n (lpv22PrgWord num den (pairWord (List.replicate n true) (List.ofFn seed))) =
      if lpv22K0 num den n ≤
          (cdfGridSample (lpv22BinomMass num den n) (lpv22BinomMass_sum_pos h2) (lpv22SeedLen1 den n)
            (thm13SeedEquiv num den n seed).1).1 then
        wordToFinVec n (unrankFalseList n
          (cdfGridSample (lpv22BinomMass num den n) (lpv22BinomMass_sum_pos h2) (lpv22SeedLen1 den n)
            (thm13SeedEquiv num den n seed).1).1
          (((thm13SeedEquiv num den n seed).2.1 *
            n.choose (cdfGridSample (lpv22BinomMass num den n) (lpv22BinomMass_sum_pos h2) (lpv22SeedLen1 den n)
              (thm13SeedEquiv num den n seed).1).1) / 2 ^ lpv22SeedLen2 num den n))
      else fun _ => true := by
  let k0 := lpv22K0 num den n
  let wMass := lpv22BinomMass num den n
  let htot := lpv22BinomMass_sum_pos (n := n) h2
  let p := thm13SeedEquiv num den n seed
  let i := cdfGridSample wMass htot (lpv22SeedLen1 den n) p.1
  let s₁ := lpv22SeedLen1 den n
  let s₂ := lpv22SeedLen2 num den n
  have hlen_eq : lpv22Thm13SeedLen num den n = s₁ + s₂ := rfl
  let z := pairWord (List.replicate n true) (List.ofFn seed)
  have hfst : fstWord z = List.replicate n true := fstWord_pairWord _ _
  have hsnd : sndWord z = List.ofFn seed := sndWord_pairWord _ _
  have hden : 0 < den := by omega
  have hk0_eq : k0 = Nat.ceil ((n : ℝ) * (1 / 2 + (4995 / 10000 : ℝ) * ((num : ℝ) / (den : ℝ)))) := by
    dsimp only [k0, lpv22K0]
    simpa only [List.length_replicate] using thresholdUnaryW_length hden h2 (List.replicate n true)
  have hk0_le : k0 ≤ n := by
    rw [hk0_eq, Nat.ceil_le]
    have h2r : 2 * (num : ℝ) < (den : ℝ) := by exact_mod_cast h2
    have hnum_lt : (num : ℝ) / (den : ℝ) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by exact_mod_cast hden) (by norm_num)]; linarith
    have hfac : (1 / 2 : ℝ) + (4995 / 10000 : ℝ) * ((num : ℝ) / (den : ℝ)) ≤ 1 := by nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  let seed1 : Fin s₁ → Bool := fun j => seed ⟨j.1, by rw [hlen_eq]; omega⟩
  let seed2 : Fin s₂ → Bool := fun j => seed ⟨s₁ + j.1, by rw [hlen_eq]; omega⟩
  have hseed_app : List.ofFn seed = List.ofFn seed1 ++ List.ofFn seed2 := by
    refine List.ext_getElem (by simp [hlen_eq]) fun t ht1 ht2 => ?_
    rw [List.getElem_ofFn]
    by_cases hlt : t < s₁
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      dsimp only [seed2]; congr 1; apply Fin.ext; simp only [Fin.val_mk, List.length_ofFn]; omega
  have hm1_eq : lpv22M1W den z = encodeNatB (600 * den * (n + 1)) := by
    unfold lpv22M1W unaryToBinW
    rw [hfst, mulNatB_eq_encode, decodeNatB_encodeNatB, decodeNatB_encodeNatB]; simp
  have hu1_eq : takeW (lpv22M1W den z) (sndWord z) = List.ofFn seed1 := by
    unfold takeW; rw [hm1_eq, hsnd, hseed_app]
    exact List.take_left' (by simp [s₁, lpv22SeedLen1])
  have hdrop1_eq : dropW (lpv22M1W den z) (sndWord z) = List.ofFn seed2 := by
    unfold dropW; rw [hm1_eq, hsnd, hseed_app]
    exact List.drop_left' (by simp [s₁, lpv22SeedLen1])
  have hmass_eq : binomMassRowW (den + num) (den - num) (fstWord z) =
      encodePairList (List.ofFn fun j : Fin (n + 1) => encodeNatB (wMass j)) := by
    rw [hfst, binomMassRowW_eq, List.length_replicate, binomMassNatList_eq, List.map_ofFn]; rfl
  have htot_eq : sumPairListW (binomMassRowW (den + num) (den - num) (fstWord z)) =
      encodeNatB (∑ j : Fin (n + 1), wMass j) := by
    rw [hmass_eq]
    have hmap : (List.ofFn fun j : Fin (n + 1) => encodeNatB (wMass j)) =
        (List.ofFn wMass).map encodeNatB := by rw [List.map_ofFn]; rfl
    rw [hmap, sumPairListW_encode, List.sum_ofFn]
  have hiLen : (lpv22WeightIndexW num den z).length = i.1 := by
    unfold lpv22WeightIndexW; dsimp only
    rw [htot_eq, hmass_eq, hu1_eq, hm1_eq, mulNatB_eq_encode, decodeNatB_encodeNatB]
    exact cdfScanW_spec wMass htot s₁ p.1 (encodeNatB (600 * den * (n + 1))) rfl
  have hpas_eq : binomMassRowW 1 1 (fstWord z) =
      encodePairList (List.ofFn fun j : Fin (n + 1) => encodeNatB (n.choose j.1)) := by
    rw [hfst, binomMassRowW_eq, List.length_replicate, binomMassNatList_eq, List.map_ofFn]
    exact congrArg encodePairList (congrArg List.ofFn (funext fun j =>
      congrArg encodeNatB (by simp only [one_pow, Nat.mul_one])))
  have hnth_pas : ∀ (v : Word) (hv : v.length < n + 1),
      nthPairListW v (binomMassRowW 1 1 (fstWord z)) = encodeNatB (n.choose v.length) := by
    intro v hv; rw [hpas_eq, nthPairListW_encode]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hv, ↓reduceDIte, Option.getD_some]
  have hk0_def : (thresholdUnaryW num den (List.replicate n true)).length = k0 := rfl
  have hr_eq : lpv22SampleRankW num den z = encodeNatB ((p.2.1 * n.choose i.1) / 2 ^ s₂) := by
    unfold lpv22SampleRankW; dsimp only
    have hk0_pas : nthPairListW (thresholdUnaryW num den (fstWord z)) (binomMassRowW 1 1 (fstWord z)) =
        encodeNatB (n.choose k0) := by rw [hnth_pas _ (by rw [hfst, hk0_def]; omega), hfst, hk0_def]
    have hm2_eq : mulNatB (encodeNatB (600 * den))
        (nthPairListW (thresholdUnaryW num den (fstWord z)) (binomMassRowW 1 1 (fstWord z))) =
        encodeNatB (600 * den * n.choose k0) := by
      rw [hk0_pas, mulNatB_eq_encode, decodeNatB_encodeNatB, decodeNatB_encodeNatB]
    have hu2_eq : takeW (encodeNatB (600 * den * n.choose k0)) (dropW (lpv22M1W den z) (sndWord z)) =
        List.ofFn seed2 := by
      unfold takeW; rw [hdrop1_eq]
      exact List.take_of_length_le (by simp only [List.length_ofFn, s₂, lpv22SeedLen2, k0, lpv22K0]; exact le_rfl)
    have hi_pas : nthPairListW (lpv22WeightIndexW num den z) (binomMassRowW 1 1 (fstWord z)) =
        encodeNatB (n.choose i.1) := by rw [hnth_pas _ (by rw [hiLen]; exact i.isLt), hiLen]
    rw [hm2_eq, hu2_eq, hi_pas, mulNatB_eq_encode, decodeNatB_encodeNatB, trimZerosW_eq_encodeNatB,
      dropW, decodeNatB_drop, decodeNatB_encodeNatB]; rfl
  change wordToFinVec n (lpv22PrgWord num den z) =
    if k0 ≤ i.1 then wordToFinVec n (unrankFalseList n i.1 ((p.2.1 * n.choose i.1) / 2 ^ s₂))
    else fun _ => true
  unfold lpv22PrgWord
  have hcond_iff : (dropW (lpv22WeightIndexW num den z) (thresholdUnaryW num den (fstWord z))).isEmpty = true ↔
      k0 ≤ i.1 := by unfold dropW; rw [List.isEmpty_iff, List.drop_eq_nil_iff, hiLen, hfst, hk0_def]
  by_cases hki : k0 ≤ i.1
  · rw [hcond_iff.mpr hki]
    simp only [hki, ↓reduceIte, hr_eq, hfst, unrankFalseWeightW_eq, List.length_replicate, hiLen]
  · have hf : (dropW (lpv22WeightIndexW num den z) (thresholdUnaryW num den (fstWord z))).isEmpty = false := by
      cases hq : (dropW (lpv22WeightIndexW num den z) (thresholdUnaryW num den (fstWord z))).isEmpty
      · rfl
      · exact False.elim (hki (hcond_iff.mp hq))
    rw [hf]
    simp only [hki, Bool.false_eq_true, ↓reduceIte, hfst]
    funext j; simp [wordToFinVec, List.getD_eq_getElem?_getD, j.isLt]

private theorem unrankFalseList_spec (m j r : Nat) (hjm : j ≤ m) (hr : r < m.choose j) :
    (unrankFalseList m j r).length = m ∧ countFalse (unrankFalseList m j r) = j :=
  ⟨unrankFalseList_length m j r, unrankFalseList_countFalse m j r hjm hr⟩

/-- **Lemma 28 (`lpv22_lemma28_approx_coin_sampler`, `LPV '22` App. A with `[F-LPV-3]` fix):**
For rational bias `δ = num / den ∈ (0, 1/2)` and `n ≥ 6 · 10^8 / δ^3`, the clocked transducer
`lpv22PrgWord num den` samples within exact `L₁` distance `≤ δ / 100` of the `δ`-biased coin
product measure `roundPMF (fun _ => δ)` using seed length
`≤ n · H(1/2 + 0.4995 δ) + log₂(n + 1) + 2 log₂(600 · den) + 2`. -/
theorem lpv22_lemma28_approx_coin_sampler {num den n : Nat} (hnum : 0 < num) (h2 : 2 * num < den)
    (hn : 1 ≤ n) (hn_big : (6 * 10 ^ 8 : ℝ) / ((num : ℝ) / (den : ℝ)) ^ 3 ≤ (n : ℝ)) :
    let δ : ℝ := (num : ℝ) / (den : ℝ)
    let prg : (Fin (lpv22Thm13SeedLen num den n) → Bool) → (Fin n → Bool) :=
      fun seed => wordToFinVec n (lpv22PrgWord num den (pairWord (List.replicate n true) (List.ofFn seed)))
    let Q : (Fin n → Bool) → ℝ := fun x =>
      ((Finset.univ.filter fun seed => prg seed = x).card : ℝ) /
        ((2 ^ lpv22Thm13SeedLen num den n : Nat) : ℝ)
    (∑ x : Fin n → Bool, |Q x - roundPMF (fun _ => δ) x|) ≤ δ / 100 ∧
    (lpv22Thm13SeedLen num den n : ℝ) ≤
      (n : ℝ) * binaryEntropy (1 / 2 + (4995 / 10000 : ℝ) * δ) +
        Real.log ((n + 1 : Nat) : ℝ) / Real.log 2 +
        2 * Real.log ((600 * den : Nat) : ℝ) / Real.log 2 + 2 := by
  intro δ prg Q
  have hden : 0 < den := by omega
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hδ0 : 0 < δ := div_pos (by exact_mod_cast hnum) hden_pos
  have hδ_half : δ < 1 / 2 := by
    have h2r : 2 * (num : ℝ) < (den : ℝ) := by exact_mod_cast h2
    rw [div_lt_div_iff₀ hden_pos (by norm_num)]; linarith
  have hinv_den : (1 : ℝ) / (600 * (den : ℝ)) ≤ δ / 600 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (1 : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnum
    have hmul : (600 : ℝ) * (den : ℝ) * δ = 600 * (num : ℝ) := by dsimp only [δ]; field_simp [hden_pos.ne']
    linarith
  let k0 := lpv22K0 num den n
  let s₁ := lpv22SeedLen1 den n
  let s₂ := lpv22SeedLen2 num den n
  have hk0_eq : k0 = Nat.ceil ((n : ℝ) * (1 / 2 + (4995 / 10000 : ℝ) * δ)) := by
    dsimp only [k0, lpv22K0]
    simpa only [List.length_replicate] using thresholdUnaryW_length hden h2 (List.replicate n true)
  have hk0_le : k0 ≤ n := by rw [hk0_eq, Nat.ceil_le]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hk0_ge_half : n ≤ 2 * k0 := by
    have hc : (n : ℝ) * (1 / 2 + (4995 / 10000 : ℝ) * δ) ≤ (k0 : ℝ) := by rw [hk0_eq]; exact Nat.le_ceil _
    have h2' : (n : ℝ) ≤ (2 * k0 : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast h2'
  have hk0_pos : 1 ≤ k0 := by omega
  let wMass := lpv22BinomMass num den n
  have hsum_w : (∑ j : Fin (n + 1), wMass j) = (2 * den) ^ n := by
    have hbin := add_pow (den + num) (den - num) n
    rw [show (den + num) + (den - num) = 2 * den by omega] at hbin
    rw [hbin, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by dsimp only [wMass, lpv22BinomMass]; simp only [Nat.cast_id]; ring
  have htot : 0 < ∑ j : Fin (n + 1), wMass j := lpv22BinomMass_sum_pos h2
  let pTrue (i : Fin (n + 1)) : ℝ := (wMass i : ℝ) / ((∑ j : Fin (n + 1), wMass j : Nat) : ℝ)
  let pHat (i : Fin (n + 1)) : ℝ :=
    ((Finset.univ.filter fun u : Fin (2 ^ s₁) => cdfGridSample wMass htot s₁ u = i).card : ℝ) /
      ((2 ^ s₁ : Nat) : ℝ)
  have hpHat0 : ∀ i, 0 ≤ pHat i := fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpTrue_formula : ∀ i : Fin (n + 1),
      pTrue i = (n.choose i.1 : ℝ) * (1 / 2 + δ / 2) ^ i.1 * (1 / 2 - δ / 2) ^ (n - i.1) := by
    intro i; dsimp only [pTrue]; rw [hsum_w]; dsimp only [wMass, lpv22BinomMass]
    have hi_le : i.1 ≤ n := Nat.le_of_lt_succ i.isLt
    have h1 : (1 / 2 + δ / 2 : ℝ) = ((den + num : Nat) : ℝ) / (2 * (den : ℝ)) := by
      push_cast; dsimp only [δ]; field_simp [hden_pos.ne']
    have h2' : (1 / 2 - δ / 2 : ℝ) = ((den - num : Nat) : ℝ) / (2 * (den : ℝ)) := by
      rw [Nat.cast_sub (by omega : num ≤ den)]; dsimp only [δ]; field_simp [hden_pos.ne']
    rw [h1, h2', div_pow, div_pow]
    have h2dn : (((2 * den) ^ n : Nat) : ℝ) = (2 * (den : ℝ)) ^ n := by push_cast; rfl
    rw [h2dn]; push_cast
    field_simp [show (2 * (den : ℝ)) ^ n ≠ 0 by positivity,
      show (2 * (den : ℝ)) ^ i.1 ≠ 0 by positivity, show (2 * (den : ℝ)) ^ (n - i.1) ≠ 0 by positivity]
    have hps : ((den : ℝ) * 2) ^ i.1 * ((den : ℝ) * 2) ^ (n - i.1) = ((den : ℝ) * 2) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hi_le]
    rw [mul_assoc _ (((den : ℝ) * 2) ^ i.1), hps]
  have hp_l1 : ∑ i : Fin (n + 1), |pHat i - pTrue i| ≤ δ / 600 := by
    have h2s : (600 * den * (n + 1) : ℝ) ≤ ((2 ^ s₁ : Nat) : ℝ) := by
      exact_mod_cast le_of_lt (lt_two_pow_encodeNatB_len (600 * den * (n + 1)))
    have hle : ((n + 1 : Nat) : ℝ) / ((2 ^ s₁ : Nat) : ℝ) ≤ (1 : ℝ) / (600 * (den : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : ((n + 1 : Nat) : ℝ) * (600 * (den : ℝ)) = (600 * den * (n + 1) : ℝ) := by push_cast; ring
      linarith
    exact le_trans (hlv16_lemma36_cdf_sampler wMass htot s₁).2 (le_trans hle hinv_den)
  have hpHat_sum1 : ∑ i : Fin (n + 1), pHat i = 1 := by
    dsimp only [pHat]; rw [← Finset.sum_div]
    have hcard : ∑ i : Fin (n + 1),
        (Finset.univ.filter fun u : Fin (2 ^ s₁) => cdfGridSample wMass htot s₁ u = i).card = 2 ^ s₁ := by
      rw [← Finset.card_biUnion]
      · have hall : (Finset.univ.biUnion fun i : Fin (n + 1) =>
            Finset.univ.filter fun u : Fin (2 ^ s₁) => cdfGridSample wMass htot s₁ u = i) = Finset.univ := by
          ext u; simp
        rw [hall, Finset.card_univ, Fintype.card_fin]
      · intro i₁ _ i₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro u h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Nat.cast_sum, hcard, div_self (by positivity)]
  have hpart_cf : ∀ (P : Nat → Prop) [DecidablePred P],
      (Finset.univ.filter fun x : Fin n → Bool => P (countFalse (List.ofFn x))) =
        (Finset.univ.filter fun i : Fin (n + 1) => P i.1).biUnion fun i =>
          Finset.univ.filter fun x : Fin n → Bool => countFalse (List.ofFn x) = i.1 := by
    intro P _; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hx => ⟨⟨countFalse (List.ofFn x), by have := countFalse_ofFn_add_wt x; omega⟩, hx, rfl⟩,
      fun ⟨i, hi, hcf⟩ => hcf ▸ hi⟩
  have hdisj_cf : ∀ (S : Finset (Fin (n + 1))),
      Set.PairwiseDisjoint (S : Set (Fin (n + 1)))
        (fun i => Finset.univ.filter fun x : Fin n → Bool => countFalse (List.ofFn x) = i.1) := by
    intro _ i₁ _ i₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
    exact hne (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  have hprg_eval : ∀ seed : Fin (lpv22Thm13SeedLen num den n) → Bool,
      let p := thm13SeedEquiv num den n seed
      let j := cdfGridSample wMass htot s₁ p.1
      prg seed = if k0 ≤ j.1 then wordToFinVec n (unrankFalseList n j.1 ((p.2.1 * n.choose j.1) / 2 ^ s₂))
        else fun _ => true := fun seed => lpv22PrgWord_eval_eq hnum h2 hn seed
  have hprg_cf : ∀ seed : Fin (lpv22Thm13SeedLen num den n) → Bool,
      let p := thm13SeedEquiv num den n seed
      let j := cdfGridSample wMass htot s₁ p.1
      (k0 ≤ j.1 → (p.2.1 * n.choose j.1) / 2 ^ s₂ < n.choose j.1 ∧
        countFalse (List.ofFn (prg seed)) = j.1) ∧
      (j.1 < k0 → prg seed = fun _ => true) := by
    intro seed; dsimp only; set p := thm13SeedEquiv num den n seed; set j := cdfGridSample wMass htot s₁ p.1
    have hev : prg seed = if k0 ≤ j.1 then wordToFinVec n (unrankFalseList n j.1 ((p.2.1 * n.choose j.1) / 2 ^ s₂))
        else fun _ => true := hprg_eval seed
    constructor
    · intro hkj
      have hrj : (p.2.1 * n.choose j.1) / 2 ^ s₂ < n.choose j.1 :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s₂)).mpr (by
          rw [Nat.mul_comm (n.choose j.1)]; exact Nat.mul_lt_mul_of_pos_right p.2.isLt
            (Nat.choose_pos (Nat.le_of_lt_succ j.isLt)))
      have hsp := unrankFalseList_spec n j.1 ((p.2.1 * n.choose j.1) / 2 ^ s₂) (Nat.le_of_lt_succ j.isLt) hrj
      refine ⟨hrj, ?_⟩
      rw [hev]; simp only [hkj, ↓reduceIte, list_ofFn_wordToFinVec hsp.1, hsp.2]
    · intro hlt
      rw [hev]; simp only [show ¬ k0 ≤ j.1 by omega, ↓reduceIte]
  have hfiber_bi : ∀ i : Fin (n + 1),
      (Finset.univ.filter fun x : Fin n → Bool => countFalse (List.ofFn x) = i.1).card = n.choose i.1 := by
    intro i; have hi_le : i.1 ≤ n := Nat.le_of_lt_succ i.isLt
    obtain ⟨hinj, hsurj⟩ := unrankFalseList_bij n i.1 hi_le
    refine (Finset.card_bij (fun (r : Fin (n.choose i.1)) _ => wordToFinVec n (unrankFalseList n i.1 r.1))
      (fun r _ => by have hsp := unrankFalseList_spec n i.1 r.1 hi_le r.isLt
                     exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [list_ofFn_wordToFinVec hsp.1, hsp.2]⟩)
      (fun r₁ _ r₂ _ heq => by
        have h1 := unrankFalseList_spec n i.1 r₁.1 hi_le r₁.isLt
        have h2 := unrankFalseList_spec n i.1 r₂.1 hi_le r₂.isLt
        exact Fin.ext (hinj r₁.1 r₂.1 r₁.isLt r₂.isLt
          (by rw [← list_ofFn_wordToFinVec h1.1, ← list_ofFn_wordToFinVec h2.1, heq])))
      (fun x hx => by
        obtain ⟨r, hr, hlist⟩ := hsurj (List.ofFn x) (by simp) (Finset.mem_filter.mp hx).2
        exact ⟨⟨r, hr⟩, Finset.mem_univ _, by rw [hlist, wordToFinVec_ofFn]⟩)).symm.trans (by simp)
  have htail_true : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => countFalse (List.ofFn x) < k0),
      roundPMF (fun _ => δ) x) ≤ δ / 600 := by
    have hrew : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => countFalse (List.ofFn x) < k0),
          roundPMF (fun _ => δ) x) =
        coinExpect δ (fun x : Fin n → Bool => if countFalse (List.ofFn x) < k0 then (1 : ℝ) else 0) := by
      unfold coinExpect multilinearExt; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs with h <;> simp [h]
    rw [hrew]
    have hch := coinExpect_wt_chebyshev (n := n) (δ := δ) (t := δ * (n : ℝ) / 2000)
      (by rw [abs_of_pos hδ0]; linarith) (by positivity) (fun x => countFalse (List.ofFn x) < k0) fun x hx => by
      have hlt_r : (countFalse (List.ofFn x) : ℝ) < (n : ℝ) * (1 / 2 + (4995 / 10000 : ℝ) * δ) := by
        rw [hk0_eq] at hx; exact Nat.lt_ceil.mp hx
      have hsum_r : (countFalse (List.ofFn x) : ℝ) + (wt x : ℝ) = (n : ℝ) := by
        exact_mod_cast countFalse_ofFn_add_wt x
      exact le_trans (by linarith : δ * (n : ℝ) / 2000 ≤ (wt x : ℝ) - (n : ℝ) * (1 - δ) / 2) (le_abs_self _)
    refine le_trans hch ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hn_mul : (6 * 10 ^ 8 : ℝ) ≤ (n : ℝ) * δ ^ 3 := (div_le_iff₀ (by positivity)).mp hn_big
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have htail_pTrue : (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 < k0), pTrue i) ≤ δ / 600 := by
    have heq : (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 < k0), pTrue i) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => countFalse (List.ofFn x) < k0),
          roundPMF (fun _ => δ) x := by
      rw [hpart_cf (fun c => c < k0), Finset.sum_biUnion (hdisj_cf _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool => countFalse (List.ofFn x) = i.1),
          roundPMF (fun _ => δ) x = (1 / 2 + δ / 2) ^ i.1 * (1 / 2 - δ / 2) ^ (n - i.1) := fun x hx => by
        rw [roundPMF_eq_pow_countFalse, (Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfiber_bi i, hpTrue_formula i]; ring
    rw [heq]; exact htail_true
  constructor
  · rw [← Finset.sum_filter_add_sum_filter_not (p := fun x : Fin n → Bool => k0 ≤ countFalse (List.ofFn x))]
    have hgood : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => k0 ≤ countFalse (List.ofFn x)),
          |Q x - roundPMF (fun _ => δ) x|) ≤ 2 * (δ / 600) := by
      rw [hpart_cf (fun c => k0 ≤ c), Finset.sum_biUnion (hdisj_cf _)]
      have hper_i : ∀ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => k0 ≤ i.1),
          (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => countFalse (List.ofFn x) = i.1),
            |Q x - roundPMF (fun _ => δ) x|) ≤ pHat i * (δ / 600) + |pHat i - pTrue i| := by
        intro i hi
        have hki : k0 ≤ i.1 := (Finset.mem_filter.mp hi).2
        have hi_le : i.1 ≤ n := Nat.le_of_lt_succ i.isLt
        let Ki := n.choose i.1
        have hKi_pos : 0 < Ki := Nat.choose_pos hi_le
        obtain ⟨hinj, hsurj⟩ := unrankFalseList_bij n i.1 hi_le
        let qHat (r : Fin Ki) : ℝ :=
          ((Finset.univ.filter fun u : Fin (2 ^ s₂) => (u.1 * Ki) / 2 ^ s₂ = r.1).card : ℝ) / ((2 ^ s₂ : Nat) : ℝ)
        have hsum_r : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => countFalse (List.ofFn x) = i.1),
              |Q x - roundPMF (fun _ => δ) x|) =
            ∑ r : Fin Ki, |pHat i * qHat r - pTrue i * ((1 : ℝ) / (Ki : ℝ))| := by
          refine (Finset.sum_bij (fun (r : Fin Ki) _ => wordToFinVec n (unrankFalseList n i.1 r.1))
            (fun r _ => by have hsp := unrankFalseList_spec n i.1 r.1 hi_le r.isLt
                           exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [list_ofFn_wordToFinVec hsp.1, hsp.2]⟩)
            (fun r₁ _ r₂ _ heq => by
              have h1 := unrankFalseList_spec n i.1 r₁.1 hi_le r₁.isLt
              have h2 := unrankFalseList_spec n i.1 r₂.1 hi_le r₂.isLt
              exact Fin.ext (hinj r₁.1 r₂.1 r₁.isLt r₂.isLt
                (by rw [← list_ofFn_wordToFinVec h1.1, ← list_ofFn_wordToFinVec h2.1, heq])))
            (fun x hx => by
              obtain ⟨r, hr, hlist⟩ := hsurj (List.ofFn x) (by simp) (Finset.mem_filter.mp hx).2
              exact ⟨⟨r, hr⟩, Finset.mem_univ _, by rw [hlist, wordToFinVec_ofFn]⟩) fun r _ => ?_).symm
          have hsp := unrankFalseList_spec n i.1 r.1 hi_le r.isLt
          have hcf : countFalse (List.ofFn (wordToFinVec n (unrankFalseList n i.1 r.1))) = i.1 := by
            rw [list_ofFn_wordToFinVec hsp.1, hsp.2]
          have hQ_eq : Q (wordToFinVec n (unrankFalseList n i.1 r.1)) = pHat i * qHat r := by
            dsimp only [Q, pHat, qHat]
            have hcard_prod : (Finset.univ.filter fun seed : Fin (lpv22Thm13SeedLen num den n) → Bool =>
                  prg seed = wordToFinVec n (unrankFalseList n i.1 r.1)).card =
                (Finset.univ.filter fun u : Fin (2 ^ s₁) => cdfGridSample wMass htot s₁ u = i).card *
                (Finset.univ.filter fun u : Fin (2 ^ s₂) => (u.1 * Ki) / 2 ^ s₂ = r.1).card := by
              rw [← Finset.card_product]
              refine Finset.card_bij (fun seed _ => thm13SeedEquiv num den n seed) ?_
                (fun _ _ _ _ h => (thm13SeedEquiv num den n).injective h) ?_
              · intro seed hsd
                have hpeq := (Finset.mem_filter.mp hsd).2
                have ⟨hge_cf, hlt_at⟩ := hprg_cf seed
                set p := thm13SeedEquiv num den n seed; set j := cdfGridSample wMass htot s₁ p.1
                by_cases hkj : k0 ≤ j.1
                · obtain ⟨hrj, hcfj⟩ := hge_cf hkj
                  have hji : j = i := Fin.ext (by rw [← hcfj, hpeq, hcf])
                  subst hji
                  have hev : prg seed = if k0 ≤ j.1 then
                      wordToFinVec n (unrankFalseList n j.1 ((p.2.1 * n.choose j.1) / 2 ^ s₂))
                    else fun _ => true := hprg_eval seed
                  rw [hev] at hpeq; simp only [hkj, ↓reduceIte] at hpeq
                  have hspj := unrankFalseList_spec n j.1 ((p.2.1 * Ki) / 2 ^ s₂) hi_le hrj
                  have hreq := hinj _ _ hrj r.isLt
                    (by rw [← list_ofFn_wordToFinVec hspj.1, ← list_ofFn_wordToFinVec hsp.1, hpeq])
                  exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreq⟩⟩
                · have hat := hlt_at (by omega); rw [hat] at hpeq
                  have hcf0 := congrArg (fun v => countFalse (List.ofFn v)) hpeq
                  rw [show countFalse (List.ofFn fun _ : Fin n => true) = 0 by simp [countFalse], hcf] at hcf0; omega
              · intro ⟨u₁, u₂⟩ hm
                rcases Finset.mem_product.mp hm with ⟨hu1, hu2⟩
                refine ⟨(thm13SeedEquiv num den n).symm (u₁, u₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                  (thm13SeedEquiv num den n).apply_symm_apply _⟩
                rw [hprg_eval]
                have hu1' : cdfGridSample wMass htot s₁ u₁ = i := (Finset.mem_filter.mp hu1).2
                have hu2' : (u₂.1 * Ki) / 2 ^ s₂ = r.1 := (Finset.mem_filter.mp hu2).2
                simp only [Equiv.apply_symm_apply, hu1', hki, ↓reduceIte]
                exact congrArg (wordToFinVec n) (congrArg (unrankFalseList n i.1) hu2')
            rw [hcard_prod, show lpv22Thm13SeedLen num den n = s₁ + s₂ from rfl, Nat.pow_add]; push_cast; ring
          have hpmf_eq : roundPMF (fun _ => δ) (wordToFinVec n (unrankFalseList n i.1 r.1)) =
              pTrue i * ((1 : ℝ) / (Ki : ℝ)) := by
            rw [roundPMF_eq_pow_countFalse, hcf, hpTrue_formula i]; dsimp only [Ki]
            field_simp [show (n.choose i.1 : ℝ) ≠ 0 by exact_mod_cast hKi_pos.ne']
          rw [hQ_eq, hpmf_eq]
        rw [hsum_r]
        have hq_l1 : ∑ r : Fin Ki, |qHat r - (1 : ℝ) / (Ki : ℝ)| ≤ δ / 600 := by
          have h2s : (600 * den * n.choose k0 : ℝ) ≤ ((2 ^ s₂ : Nat) : ℝ) := by
            exact_mod_cast le_of_lt (lt_two_pow_encodeNatB_len (600 * den * n.choose k0))
          have hKi_r : (Ki : ℝ) ≤ (n.choose k0 : ℝ) := by exact_mod_cast choose_antitone_ge_half hk0_ge_half hki
          have hle : (Ki : ℝ) / ((2 ^ s₂ : Nat) : ℝ) ≤ (1 : ℝ) / (600 * (den : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : (n.choose k0 : ℝ) * (600 * (den : ℝ)) = (600 * den * n.choose k0 : ℝ) := by ring
            nlinarith
          exact le_trans (hlv16_uniform_grid_sampler hKi_pos s₂) (le_trans hle hinv_den)
        calc ∑ r : Fin Ki, |pHat i * qHat r - pTrue i * ((1 : ℝ) / (Ki : ℝ))|
            ≤ ∑ r : Fin Ki, (pHat i * |qHat r - (1 : ℝ) / (Ki : ℝ)| +
                |pHat i - pTrue i| * ((1 : ℝ) / (Ki : ℝ))) := Finset.sum_le_sum fun r _ => by
              rw [show pHat i * qHat r - pTrue i * ((1 : ℝ) / (Ki : ℝ)) =
                pHat i * (qHat r - (1 : ℝ) / (Ki : ℝ)) + (pHat i - pTrue i) * ((1 : ℝ) / (Ki : ℝ)) by ring]
              refine (abs_add_le _ _).trans_eq ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (hpHat0 i),
                abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / (Ki : ℝ))]
          _ = pHat i * (∑ r : Fin Ki, |qHat r - (1 : ℝ) / (Ki : ℝ)|) +
                |pHat i - pTrue i| * (∑ _r : Fin Ki, ((1 : ℝ) / (Ki : ℝ))) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ pHat i * (δ / 600) + |pHat i - pTrue i| := by
              have hsum1 : (∑ _r : Fin Ki, ((1 : ℝ) / (Ki : ℝ))) = 1 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp [show (Ki : ℝ) ≠ 0 by exact_mod_cast hKi_pos.ne']
              rw [hsum1, mul_one]
              linarith [mul_le_mul_of_nonneg_left hq_l1 (hpHat0 i)]
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => k0 ≤ i.1),
            ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => countFalse (List.ofFn x) = i.1),
              |Q x - roundPMF (fun _ => δ) x|
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => k0 ≤ i.1),
              (pHat i * (δ / 600) + |pHat i - pTrue i|) := Finset.sum_le_sum hper_i
        _ ≤ ∑ i : Fin (n + 1), (pHat i * (δ / 600) + |pHat i - pTrue i|) :=
            Finset.sum_le_univ_sum_of_nonneg fun i => add_nonneg (mul_nonneg (hpHat0 i) (by positivity)) (abs_nonneg _)
        _ = (∑ i : Fin (n + 1), pHat i) * (δ / 600) + ∑ i : Fin (n + 1), |pHat i - pTrue i| := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ ≤ 2 * (δ / 600) := by rw [hpHat_sum1]; linarith [hp_l1]
    have hbad : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬ k0 ≤ countFalse (List.ofFn x)),
          |Q x - roundPMF (fun _ => δ) x|) ≤ 3 * (δ / 600) := by
      have hfilt_eq : (Finset.univ.filter fun x : Fin n → Bool => ¬ k0 ≤ countFalse (List.ofFn x)) =
          Finset.univ.filter fun x : Fin n → Bool => countFalse (List.ofFn x) < k0 := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_le]
      rw [hfilt_eq]
      have hsumQ_bad : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => countFalse (List.ofFn x) < k0), Q x) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 < k0), pHat i := by
        have honly_allTrue : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool => countFalse (List.ofFn x) < k0),
            x ≠ (fun _ => true) → Q x = 0 := by
          intro x hx hne; dsimp only [Q]
          have hemp : (Finset.univ.filter fun seed => prg seed = x) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro seed hsd
            have ⟨hge_cf, hlt_at⟩ := hprg_cf seed
            have hpeq := (Finset.mem_filter.mp hsd).2
            by_cases hkj : k0 ≤ (cdfGridSample wMass htot s₁ (thm13SeedEquiv num den n seed).1).1
            · have hcf := (hge_cf hkj).2; rw [hpeq] at hcf; have := (Finset.mem_filter.mp hx).2; omega
            · exact hne ((hlt_at (by omega)).symm.trans hpeq).symm
          rw [hemp]; simp
        have hallTrue_mem : (fun _ : Fin n => true) ∈
            Finset.univ.filter (fun x : Fin n → Bool => countFalse (List.ofFn x) < k0) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            show countFalse (List.ofFn fun _ : Fin n => true) = 0 by simp [countFalse]]; omega
        rw [Finset.sum_eq_single (fun _ : Fin n => true) honly_allTrue (fun h => False.elim (h hallTrue_mem))]
        dsimp only [Q, pHat]; rw [← Finset.sum_div, ← Nat.cast_sum]
        have hcard_at : (Finset.univ.filter fun seed : Fin (lpv22Thm13SeedLen num den n) → Bool =>
              prg seed = fun _ => true).card =
            (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 < k0),
              (Finset.univ.filter fun u : Fin (2 ^ s₁) => cdfGridSample wMass htot s₁ u = i).card) * 2 ^ s₂ := by
          have hbiU : (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 < k0),
                (Finset.univ.filter fun u : Fin (2 ^ s₁) => cdfGridSample wMass htot s₁ u = i).card) =
              (Finset.univ.filter fun u : Fin (2 ^ s₁) => (cdfGridSample wMass htot s₁ u).1 < k0).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext u; simp
            · intro i₁ _ i₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro u h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          rw [hbiU, ← Fintype.card_fin (2 ^ s₂), ← Finset.card_univ, ← Finset.card_product]
          refine Finset.card_bij (fun seed _ => thm13SeedEquiv num den n seed) ?_
            (fun _ _ _ _ h => (thm13SeedEquiv num den n).injective h) ?_
          · intro seed hsd
            have hpeq := (Finset.mem_filter.mp hsd).2
            have ⟨hge_cf, _⟩ := hprg_cf seed
            have hlt : (cdfGridSample wMass htot s₁ (thm13SeedEquiv num den n seed).1).1 < k0 := by
              by_contra hge; push Not at hge
              have hcf := (hge_cf hge).2
              rw [hpeq, show countFalse (List.ofFn fun _ : Fin n => true) = 0 by simp [countFalse]] at hcf; omega
            exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Finset.mem_univ _⟩
          · intro ⟨u₁, u₂⟩ hm
            have hlt : (cdfGridSample wMass htot s₁ u₁).1 < k0 := (Finset.mem_filter.mp (Finset.mem_product.mp hm).1).2
            refine ⟨(thm13SeedEquiv num den n).symm (u₁, u₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              (thm13SeedEquiv num den n).apply_symm_apply _⟩
            rw [hprg_eval]
            simp only [Equiv.apply_symm_apply, show ¬ k0 ≤ (cdfGridSample wMass htot s₁ u₁).1 by omega, ↓reduceIte]
        rw [hcard_at, show lpv22Thm13SeedLen num den n = s₁ + s₂ from rfl, Nat.pow_add]; push_cast
        field_simp [show ((2 ^ s₂ : Nat) : ℝ) ≠ 0 by positivity]
      have hbad_pHat : (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 < k0), pHat i) ≤ 2 * (δ / 600) := by
        have hstep : (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 < k0), pHat i) ≤
            (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 < k0), pTrue i) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 < k0), |pHat i - pTrue i| := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ => by linarith [le_abs_self (pHat i - pTrue i)]
        have hdiff_le := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.filter fun i : Fin (n + 1) => i.1 < k0)
          fun i => abs_nonneg (pHat i - pTrue i)
        linarith [htail_pTrue, hp_l1]
      calc ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => countFalse (List.ofFn x) < k0),
              |Q x - roundPMF (fun _ => δ) x|
          ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => countFalse (List.ofFn x) < k0),
              (Q x + roundPMF (fun _ => δ) x) := Finset.sum_le_sum fun x _ => by
            refine (abs_sub _ _).trans_eq ?_
            rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
              abs_of_nonneg (by
                rw [roundPMF_eq_pow_countFalse]
                exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))]
        _ = (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => countFalse (List.ofFn x) < k0), Q x) +
              (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => countFalse (List.ofFn x) < k0),
                roundPMF (fun _ => δ) x) := Finset.sum_add_distrib
        _ ≤ 3 * (δ / 600) := by rw [hsumQ_bad]; linarith [hbad_pHat, htail_true]
    linarith [hgood, hbad]
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hs1_le := encodeNatB_len_le_log2 (M := 600 * den * (n + 1)) (by nlinarith)
    have hchk0_pos : 1 ≤ n.choose k0 := Nat.choose_pos hk0_le
    have hs2_le := encodeNatB_len_le_log2 (M := 600 * den * n.choose k0) (by nlinarith)
    have hlog_s1 : Real.log ((600 * den * (n + 1) : Nat) : ℝ) =
        Real.log ((600 * den : Nat) : ℝ) + Real.log ((n + 1 : Nat) : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hlog_s2 : Real.log ((600 * den * n.choose k0 : Nat) : ℝ) =
        Real.log ((600 * den : Nat) : ℝ) + Real.log ((n.choose k0 : Nat) : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hchoo_le : Real.log ((n.choose k0 : Nat) : ℝ) / Real.log 2 ≤
        (n : ℝ) * binaryEntropy (1 / 2 + (4995 / 10000 : ℝ) * δ) := by
      have hr30 := lpv22_remark30_choose_tail hn (by positivity : (0 : ℝ) < (4995 / 10000 : ℝ) * δ)
        (le_of_eq hk0_eq.symm) hk0_le
      have hpos : (0 : ℝ) < ((n.choose k0 : Nat) : ℝ) := by exact_mod_cast hchk0_pos
      have hlog_r := Real.log_le_log hpos hr30
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_r
      exact (div_le_iff₀ hlog2).mpr (by linarith)
    have hseed_cast : (lpv22Thm13SeedLen num den n : ℝ) = (s₁ : ℝ) + (s₂ : ℝ) := by
      exact_mod_cast (rfl : lpv22Thm13SeedLen num den n = s₁ + s₂)
    rw [hseed_cast]; rw [hlog_s1, add_div] at hs1_le; rw [hlog_s2, add_div] at hs2_le
    change (s₁ : ℝ) ≤ _ at hs1_le; change (s₂ : ℝ) ≤ _ at hs2_le
    rw [mul_div_assoc]; linarith

/-- **Theorem 13 (`lpv22_theorem13_unbounded_perm_prg`, `LPV '22` with clocked `[F-LPV-4]` PRG):**
For EVERY real `δ ∈ (0, 1/2)`, there exists an explicit uniform polynomial-time PRG
`lpv22PrgWord num den` (`CorePolyTimeFn` and physical clocked `BinaryMachine` `BMPolyTimeFn`) and
threshold `n₀ ≥ 1` such that for every `n ≥ n₀`, every width `W`, and every single-accept
unbounded-width `B : UnorderedStatePermROBP W n`:
1. `|𝔼[B(PRG)] - 𝔼[B(U_n)]| ≤ δ / (1 - δ) + δ / 100`;
2. seed length `≤ n · H(1/2 + 0.499 δ) + log₂(n + 1) + 2 log₂(600 · den) + 2` with
   `H(1/2 + 0.499 δ) < 1` (strictly sublinear `< (1 - c_δ) n` for large `n`). -/
theorem lpv22_theorem13_unbounded_perm_prg {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ (num den n₀ : Nat), 0 < num ∧ 2 * num < den ∧ 1 ≤ n₀ ∧
      CorePolyTimeFn (lpv22PrgWord num den) ∧
      BMPolyTimeFn (lpv22PrgWord num den) ∧
      binaryEntropy (1 / 2 + (499 / 1000 : ℝ) * δ) < 1 ∧
      ∀ (n : Nat), n₀ ≤ n →
        (lpv22Thm13SeedLen num den n : ℝ) ≤
          (n : ℝ) * binaryEntropy (1 / 2 + (499 / 1000 : ℝ) * δ) +
            Real.log ((n + 1 : Nat) : ℝ) / Real.log 2 +
            2 * Real.log ((600 * den : Nat) : ℝ) / Real.log 2 + 2 ∧
        ∀ {W : Nat} (B : UnorderedStatePermROBP W n),
          robpAcceptCount B.toPermROBP.prog = 1 →
          |uniformExpect (fun seed : Fin (lpv22Thm13SeedLen num den n) → Bool =>
              B.evalReal (wordToFinVec n (lpv22PrgWord num den
                (pairWord (List.replicate n true) (List.ofFn seed))))) -
            uniformExpect B.evalReal| ≤ δ / (1 - δ) + δ / 100 := by
  let den : Nat := Nat.ceil (10000 / δ)
  have hden_ge : (10000 : ℝ) / δ ≤ (den : ℝ) := Nat.le_ceil _
  have hden_pos : (0 : ℝ) < (den : ℝ) := lt_of_lt_of_le (by positivity) hden_ge
  have hδden_ge : (10000 : ℝ) ≤ δ * (den : ℝ) := by
    have := (div_le_iff₀ hδ0).mp hden_ge; linarith
  let num : Nat := Nat.floor (δ * (den : ℝ))
  have hnum_ge : 10000 ≤ num := Nat.le_floor hδden_ge
  have hnum_pos : 0 < num := by omega
  have hnum_le : (num : ℝ) ≤ δ * (den : ℝ) := Nat.floor_le (by positivity)
  have h2num : 2 * num < den := by
    have : (2 * num : ℝ) < (den : ℝ) := by nlinarith
    exact_mod_cast this
  let δ' : ℝ := (num : ℝ) / (den : ℝ)
  have hδ'_le : δ' ≤ δ := (div_le_iff₀ hden_pos).mpr hnum_le
  have hδ'_pos : 0 < δ' := div_pos (by exact_mod_cast hnum_pos) hden_pos
  have hδ'_ge : (9999 / 10000 : ℝ) * δ ≤ δ' := by
    have hlt := Nat.lt_floor_add_one (δ * (den : ℝ))
    have h1 : δ * (den : ℝ) - 1 < (num : ℝ) := by linarith
    have h2' : (1 : ℝ) ≤ δ * (den : ℝ) / 10000 := by linarith
    rw [le_div_iff₀ hden_pos]; nlinarith
  let n₀ : Nat := max 1 (Nat.ceil ((6 * 10 ^ 8 : ℝ) / δ' ^ 3))
  refine ⟨num, den, n₀, hnum_pos, h2num, le_max_left _ _, lpv22PrgWord_corePolyTimeFn num den,
    lpv22PrgWord_bmPolyTimeFn num den,
    binaryEntropy_lt_one (by linarith) (by linarith), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_big : (6 * 10 ^ 8 : ℝ) / δ' ^ 3 ≤ (n : ℝ) := by
    refine le_trans (Nat.le_ceil _) ?_
    exact_mod_cast le_trans (le_max_right _ _) hn
  obtain ⟨hl1, hseed⟩ := lpv22_lemma28_approx_coin_sampler hnum_pos h2num hn1 hn_big
  have hent_le : binaryEntropy (1 / 2 + (4995 / 10000 : ℝ) * δ') ≤
      binaryEntropy (1 / 2 + (499 / 1000 : ℝ) * δ) :=
    binaryEntropy_antitone (by linarith) (by nlinarith) (by nlinarith)
  refine ⟨le_trans hseed (by nlinarith [Nat.cast_nonneg (α := ℝ) n]), fun {W} B hacc => ?_⟩
  let prg : (Fin (lpv22Thm13SeedLen num den n) → Bool) → (Fin n → Bool) :=
    fun seed => wordToFinVec n (lpv22PrgWord num den (pairWord (List.replicate n true) (List.ofFn seed)))
  let Q : (Fin n → Bool) → ℝ := fun x =>
    ((Finset.univ.filter fun seed => prg seed = x).card : ℝ) /
      ((2 ^ lpv22Thm13SeedLen num den n : Nat) : ℝ)
  have hexp_prg : uniformExpect (fun seed => B.evalReal (prg seed)) = ∑ x : Fin n → Bool, Q x * B.evalReal x := by
    unfold uniformExpect
    have hcard : (Fintype.card (Fin (lpv22Thm13SeedLen num den n) → Bool) : ℝ) =
        ((2 ^ lpv22Thm13SeedLen num den n : Nat) : ℝ) := by simp [Fintype.card_fun]
    rw [hcard]
    have hpart : (Finset.univ : Finset (Fin (lpv22Thm13SeedLen num den n) → Bool)) =
        Finset.univ.biUnion fun x : Fin n → Bool => Finset.univ.filter fun seed => prg seed = x := by
      ext seed; simp
    conv_lhs => rw [hpart, Finset.sum_biUnion (by
      intro x₁ _ x₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro s h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hconst : ∀ s ∈ Finset.univ.filter (fun seed => prg seed = x), B.evalReal (prg s) = B.evalReal x :=
      fun s hs => congrArg B.evalReal (Finset.mem_filter.mp hs).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; dsimp only [Q]; ring
  have herr_sampler : |uniformExpect (fun seed => B.evalReal (prg seed)) - coinExpect δ' B.evalReal| ≤
      δ / 100 := by
    rw [hexp_prg]; unfold coinExpect multilinearExt
    rw [← Finset.sum_sub_distrib]
    have hle_l1 : |∑ x : Fin n → Bool, (Q x * B.evalReal x - roundPMF (fun _ => δ') x * B.evalReal x)| ≤
        ∑ x : Fin n → Bool, |Q x - roundPMF (fun _ => δ') x| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => ?_)
      rw [← sub_mul, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_boolToReal_le_one _)
    exact le_trans hle_l1 (le_trans hl1 (by linarith))
  have herr_coin : |coinExpect δ' B.evalReal - uniformExpect B.evalReal| ≤ δ / (1 - δ) := by
    have h9 := lpv22_corollary9_perm_coin_bound B (by rw [abs_of_pos hδ'_pos]; linarith)
    have hstep := le_trans h9.1 h9.2
    rw [abs_of_pos hδ'_pos, hacc, Nat.cast_one] at hstep
    have hmin : min (1 : ℝ) ((W - 1 : Nat) : ℝ) ≤ 1 := min_le_left _ _
    have hfrac : δ' / (1 - δ') ≤ δ / (1 - δ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    exact le_trans hstep (le_trans (mul_le_of_le_one_right (div_nonneg hδ'_pos.le (by linarith)) hmin) hfrac)
  calc |uniformExpect (fun seed => B.evalReal (prg seed)) - uniformExpect B.evalReal|
      = |(uniformExpect (fun seed => B.evalReal (prg seed)) - coinExpect δ' B.evalReal) +
          (coinExpect δ' B.evalReal - uniformExpect B.evalReal)| := by ring_nf
    _ ≤ |uniformExpect (fun seed => B.evalReal (prg seed)) - coinExpect δ' B.evalReal| +
          |coinExpect δ' B.evalReal - uniformExpect B.evalReal| := abs_add_le _ _
    _ ≤ δ / (1 - δ) + δ / 100 := by linarith

/-- Concrete `decide` witnesses exercising `unrankFalseList`, `countFalse`, and `binomMassNatList`. -/
theorem lpv22_clocked_prg_decide_witness :
    unrankFalseList 4 2 0 = [true, true, false, false] ∧
    unrankFalseList 4 2 5 = [false, false, true, true] ∧
    countFalse (unrankFalseList 4 2 5) = 2 ∧
    binomMassNatList 1 1 4 = [1, 4, 6, 4, 1] ∧
    binomMassNatList 3 1 3 = [1, 9, 27, 27] := by
  decide

end ClockedBinaryPRG

end PNP.LPV22CoinAndPermPRGTheorem
