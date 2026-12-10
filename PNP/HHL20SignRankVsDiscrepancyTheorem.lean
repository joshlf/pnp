/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HHL20SignRankThreeHardDistCore
import PNP.HHL20ZpExponentialSumCore
import PNP.BFS86CommClassTaxonomyCore
import PNP.BFS86ProjectionReductionsAndCompleteCore
import PNP.GPWCommunicationSeparations
import PNP.RS10ForsterSignRankCore
import PNP.SherstovApproxDegreeDualCore
import PNP.SherstovDiscrepancyAndCommLB
import PNP.SudakovTomonMatrixDiscrepancyCore
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HHL '20 Main Separation Theorems: Sign-Rank `3` vs. Discrepancy, `PP^{cc} ⊊ UPP^{cc}`, & `rk_α`

This module assembles the main theorems of Hamed Hatami, Kaave Hosseini, and Shachar Lovett,
*"Sign Rank vs Discrepancy"*, *35th Computational Complexity Conference (CCC 2020)*,
LIPIcs Vol. 169, Art. 18, pp. 18:1–18:14 (`doi:10.4230/LIPIcs.CCC.2020.18`; ECCC TR19-067),
combining `PNP.HHL20SignRankThreeHardDistCore` and `PNP.HHL20ZpExponentialSumCore` with the
repository's Babai–Frankl–Simon communication taxonomy (`doi:10.1109/SFCS.1986.15`) and the
elementary Rademacher–Grothendieck rectangle-discrepancy theorem
(`PNP.SudakovTomonMatrixDiscrepancyCore.grothendieck_rect_discrepancy`).

## Main Results

1. **Theorem 7 & Theorem 4 (Explicit Exponential Discrepancy Upper Bound):**
   - `hhl20_theorem7_hardDist_rectDisc`: for every `N ≥ 2` and every combinatorial rectangle
     `A × B`,
     `rectDisc (hhlHardDist N hN) (hhlBool N) A B ≤ 3810 · (1 + log(12 N²)) / √N`
     (with explicit `C₀ = 2257` corollary `13542 · (1 + log(12 N²)) / √N`).
   - `hhl20_theorem4_dyadic_discrepancy`: on the dyadic family `hhlFamily` (`N = 2^(n + 1)`,
     `m = 4n + 7` input bits), `hhlFamily.fn n` has sign-rank `≤ 3` yet rectangle discrepancy at
     most `3810 · m / √(2^(n + 1))` and `7620 · m · 2^(-m / 8)` under `hhlHardDist`.
2. **Exact Sign-Rank `3` Floor (Separation of Sign-Rank `2` from Sign-Rank `3`):**
   - `hhlBool_signRank_eq_three` and `hhlFamily_signRank_eq_three`: combining the Section 3
     sign-rank-`2` discrepancy floor (`signRank_two_rectDisc_lb`, `n^{-O(log log n)}`) with
     Theorem 7 rules out sign-rank `≤ 2` for all `N ≥ 2 ^ 200` (and dyadic `n ≥ 199`), proving
     exact equality `signRank (sgnMatrix (hhlBool N)) = 3`.
3. **Corollary 5 (Unconditional `PP^{cc} ⊊ UPP^{cc}` and Linear `BPP`/`PP` Lower Bounds):**
   - `hhl20_pp_cost_omega_n`: `HasPPCost (hhlFamily.fn n) c → n ≤ 8 * c` for all `n ≥ 78`.
   - `hhl20_bpp_cost_omega_n`: `HasBPPCost (hhlFamily.fn n) c → n ≤ 4 * c` for all `n ≥ 85`.
   - `hhlFamily_not_in_ppcc` and `hhl20_corollary5_ppcc_strict_subset_uppcc`: unconditional strict
     separation `PP^{cc} ⊊ UPP^{cc}` witnessed by `hhlFamily` (which has constant `4`-bit `UPP`
     cost and sign-rank `≤ 3`, yet requires `Ω(n)` bits in both `BPP^{cc}` and `PP^{cc}`).
4. **Zero-Black-Box Exponential `α`-Approximate Rank Lower Bound (Cramer + Grothendieck `576`):**
   - `exists_nonzero_minor_of_rank` & `cramer_max_det_sdp_factorization`: every real matrix `B`
     of rank `k` and entrywise `ℓ_∞` bound `M` admits unit-ball vectors
     `u : X → EuclideanSpace ℝ (Fin k)`, `v : Y → EuclideanSpace ℝ (Fin k)` satisfying
     `B x y = k · M · ⟨u x, v y⟩`, proved elementarily by maximizing `|(B.submatrix rows cols).det|`
     and applying `Matrix.det_updateRow_sum` (Cramer's rule).
   - `alphaApproxRank_rectDisc_lb` & `hhl20_alphaApproxRank_exponential_lb`: combining Cramer
     factorization with `grothendieck_rect_discrepancy` (`576`) yields
     `rk_α(S) ≥ 1 / (576 · α · Disc_μ(f))` and hence exponential `α`-approximate rank
     `Ω(2^{m / 8} / (α · m))` for `hhlFamily.fn n` despite sign-rank `3` (`α → ∞`).
-/

set_option autoImplicit false

namespace PNP.HHL20SignRankVsDiscrepancyTheorem

open scoped BigOperators Matrix
open PNP.CommunicationComplexityClassesCore
open PNP.BFS86CommClassTaxonomyCore
open PNP.BFS86ProjectionReductionsAndCompleteCore
open PNP.GPWCommunicationSeparations
open PNP.RS10ForsterSignRankCore
open PNP.SherstovApproxDegreeDualCore
open PNP.SherstovDiscrepancyAndCommLB
open PNP.SudakovTomonMatrixDiscrepancyCore
open PNP.HHL20SignRankThreeHardDistCore
open PNP.HHL20ZpExponentialSumCore

/-! ## Section 1: HHL '20 Theorem 7 & Theorem 4 — Explicit Discrepancy Upper Bounds -/

/-- **HHL '20 Theorem 7 (Sharp Explicit Constant `3810`):**
For every `N ≥ 2` and every combinatorial rectangle `A × B ⊆ HHLAlice N × HHLBob N`,
the rectangle discrepancy of `hhlBool N` under the balanced hard distribution `hhlHardDist N hN`
satisfies `Disc_ν^{A×B}(hhlBool N) ≤ 3810 · (1 + log(12 N²)) / √N`. -/
theorem hhl20_theorem7_hardDist_rectDisc {N : ℕ} (hN : 2 ≤ N)
    (A : Finset (HHLAlice N)) (B : Finset (HHLBob N)) :
    rectDisc (hhlHardDist N hN) (hhlBool N) A B ≤
      3810 * (1 + Real.log (12 * (N : ℝ) ^ 2)) / Real.sqrt (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h12N2_ge1 : (1 : ℝ) ≤ 12 * (N : ℝ) ^ 2 := by nlinarith
  have hlog_nn : 0 ≤ Real.log (12 * (N : ℝ) ^ 2) := Real.log_nonneg h12N2_ge1
  by_cases hB : B.Nonempty
  · obtain ⟨p, hp, hp_lo, hp_hi⟩ := exists_hhl_prime (show 1 ≤ N by omega)
    have : NeZero p := ⟨hp.ne_zero⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
    have htv := hhlHardDist_rectDisc_le_shift_tv hN hp_lo A B hB
    have hlem8 := hhl20_lemma8_shift_tv_bound hp hN hp_lo hp_hi B hB
    have hpref_nn : 0 ≤ (B.card : ℝ) * (p : ℝ) / (2 * (N : ℝ) ^ 2) := by positivity
    have hcomb : rectDisc (hhlHardDist N hN) (hhlBool N) A B ≤
        ((B.card : ℝ) * (p : ℝ) / (2 * (N : ℝ) ^ 2)) *
          (635 * harmonicSum p / Real.sqrt ((B.card : ℝ) * (N : ℝ) ^ 3)) :=
      htv.trans (mul_le_mul_of_nonneg_left hlem8 hpref_nn)
    have hp_real : (p : ℝ) ≤ 12 * (N : ℝ) ^ 2 := by exact_mod_cast hp_hi
    have hpref_le : (B.card : ℝ) * (p : ℝ) / (2 * (N : ℝ) ^ 2) ≤ 6 * (B.card : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ) ^ 2)]
      nlinarith
    have hB_le_N2 : (B.card : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hcard : B.card ≤ Fintype.card (HHLBob N) := Finset.card_le_univ B
      have hcard_bob : Fintype.card (HHLBob N) = N ^ 2 := by
        simp [HHLBob, HHLVec, sq]
      exact_mod_cast hcard.trans_eq hcard_bob
    have hB_sqrt_le : (B.card : ℝ) * Real.sqrt (N : ℝ) ≤
        Real.sqrt ((B.card : ℝ) * (N : ℝ) ^ 3) := by
      have hsq : ((B.card : ℝ) * Real.sqrt (N : ℝ)) ^ 2 ≤
          (Real.sqrt ((B.card : ℝ) * (N : ℝ) ^ 3)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hN_pos.le, Real.sq_sqrt (by positivity)]
        have hBN_nn : 0 ≤ (B.card : ℝ) * (N : ℝ) := by positivity
        nlinarith
      nlinarith [Real.sqrt_nonneg ((B.card : ℝ) * (N : ℝ) ^ 3),
        mul_nonneg hB_pos.le (Real.sqrt_nonneg (N : ℝ))]
    have hB_div_le : (B.card : ℝ) / Real.sqrt ((B.card : ℝ) * (N : ℝ) ^ 3) ≤
        1 / Real.sqrt (N : ℝ) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hN_pos)]
      linarith
    have hH_nn : 0 ≤ harmonicSum p :=
      (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_harmonicSum hp.one_le)
    have hH_le : harmonicSum p ≤ 1 + Real.log (12 * (N : ℝ) ^ 2) :=
      (harmonicSum_le_one_add_log hp.one_le).trans
        (add_le_add_right (Real.log_le_log hp_pos hp_real) 1)
    calc rectDisc (hhlHardDist N hN) (hhlBool N) A B
        ≤ (6 * (B.card : ℝ)) *
            (635 * harmonicSum p / Real.sqrt ((B.card : ℝ) * (N : ℝ) ^ 3)) :=
          hcomb.trans (mul_le_mul_of_nonneg_right hpref_le (by positivity))
      _ = 3810 * harmonicSum p * ((B.card : ℝ) / Real.sqrt ((B.card : ℝ) * (N : ℝ) ^ 3)) := by
          ring
      _ ≤ 3810 * harmonicSum p * (1 / Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hB_div_le (by positivity)
      _ = 3810 * harmonicSum p / Real.sqrt (N : ℝ) := by ring
      _ ≤ 3810 * (1 + Real.log (12 * (N : ℝ) ^ 2)) / Real.sqrt (N : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          linarith
  · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    subst hBe
    simp only [rectDisc, Finset.sum_empty, Finset.sum_const_zero, abs_zero]
    positivity

/-- **HHL '20 Theorem 7 (`C₀ = 2257` Constant Form):** Direct weakening of
`hhl20_theorem7_hardDist_rectDisc` matching the `6 · 2257 = 13542` constant. -/
theorem hhl20_theorem7_hardDist_rectDisc_2257 {N : ℕ} (hN : 2 ≤ N)
    (A : Finset (HHLAlice N)) (B : Finset (HHLBob N)) :
    rectDisc (hhlHardDist N hN) (hhlBool N) A B ≤
      13542 * (1 + Real.log (12 * (N : ℝ) ^ 2)) / Real.sqrt (N : ℝ) := by
  have h1 := hhl20_theorem7_hardDist_rectDisc hN A B
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_nn : 0 ≤ Real.log (12 * (N : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
  refine h1.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  linarith

/-- Elementary log bound: `1 + Real.log (12 * N²) ≤ 2 * k + 7` whenever `N < 2 ^ (k + 1)`. -/
private theorem one_add_log_twelve_sq_le {N k : ℕ} (hN : 1 ≤ N) (hNk : N < 2 ^ (k + 1)) :
    1 + Real.log (12 * (N : ℝ) ^ 2) ≤ ((2 * k + 7 : ℕ) : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNk_real : (N : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    have : N ≤ 2 ^ (k + 1) := Nat.le_of_lt hNk
    exact_mod_cast this
  have h12 : 12 * (N : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * k + 6) := by
    calc 12 * (N : ℝ) ^ 2
        ≤ 16 * ((2 : ℝ) ^ (k + 1)) ^ 2 := by
          have hsq : (N : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (k + 1)) ^ 2 := by nlinarith
          have hpow_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ (k + 1)) ^ 2 := by positivity
          linarith
      _ = (2 : ℝ) ^ 4 * (2 : ℝ) ^ (2 * k + 2) := by
          rw [← pow_mul]
          norm_num
          ring
      _ = (2 : ℝ) ^ (2 * k + 6) := by
          rw [← pow_add]
          congr 1; omega
  have hlog_le : Real.log (12 * (N : ℝ) ^ 2) ≤ ((2 * k + 6 : ℕ) : ℝ) * Real.log 2 := by
    calc Real.log (12 * (N : ℝ) ^ 2)
        ≤ Real.log ((2 : ℝ) ^ (2 * k + 6)) := Real.log_le_log (by positivity) h12
      _ = ((2 * k + 6 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (2 * k + 6)
  have hlog2_lt : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hmul : ((2 * k + 6 : ℕ) : ℝ) * Real.log 2 ≤ ((2 * k + 6 : ℕ) : ℝ) := by
    have hnn : (0 : ℝ) ≤ ((2 * k + 6 : ℕ) : ℝ) := by positivity
    nlinarith
  push_cast at hlog_le hmul ⊢
  linarith

/-- **HHL '20 Theorem 4 (Dyadic Sign-Rank `3` vs. Exponentially Small Discrepancy):**
At every dyadic index `n : ℕ` (`N = 2^(n + 1)`, input length `m = hhlFamily.inputBits n = 4n + 7`),
the Boolean function `hhlFamily.fn n` simultaneously satisfies:
1. `signRank (sgnMatrix (hhlFamily.fn n)) ≤ 3`,
2. `Disc_ν^{A×B}(hhlFamily.fn n) ≤ 3810 · m / √(2^(n + 1))`, and
3. `Disc_ν^{A×B}(hhlFamily.fn n) ≤ 7620 · m · 2^(-m / 8)` for every rectangle `A × B`. -/
theorem hhl20_theorem4_dyadic_discrepancy (n : ℕ) :
    let N := 2 ^ (n + 1)
    let hN : 2 ≤ N := by
      have h1 : 2 ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using h1
    let m := hhlFamily.inputBits n
    signRank (sgnMatrix (hhlFamily.fn n)) ≤ 3 ∧
      (∀ (A : Finset (hhlFamily.X n)) (B : Finset (hhlFamily.Y n)),
        rectDisc (hhlHardDist N hN) (hhlFamily.fn n) A B ≤
          3810 * (m : ℝ) / Real.sqrt (N : ℝ)) ∧
      (∀ (A : Finset (hhlFamily.X n)) (B : Finset (hhlFamily.Y n)),
        rectDisc (hhlHardDist N hN) (hhlFamily.fn n) A B ≤
          7620 * (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / 8)) := by
  intro N hN m
  have hlog : 1 + Real.log (12 * (N : ℝ) ^ 2) ≤ (m : ℝ) := by
    have h12 : 12 * (N : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * n + 6) := by
      dsimp only [N]
      have hN_cast : (((2 ^ (n + 1) : ℕ) : ℝ)) = (2 : ℝ) ^ (n + 1) := by push_cast; rfl
      rw [hN_cast, ← pow_mul]
      have hpow : (2 : ℝ) ^ (2 * n + 6) = 16 * (2 : ℝ) ^ ((n + 1) * 2) := by
        have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        rw [h16, ← pow_add]
        congr 1; omega
      rw [hpow]
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((n + 1) * 2) := by positivity
      linarith
    have hlog_le : Real.log (12 * (N : ℝ) ^ 2) ≤ ((2 * n + 6 : ℕ) : ℝ) * Real.log 2 := by
      calc Real.log (12 * (N : ℝ) ^ 2)
          ≤ Real.log ((2 : ℝ) ^ (2 * n + 6)) := Real.log_le_log (by positivity) h12
        _ = ((2 * n + 6 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (2 * n + 6)
    have hlog2_le : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hmul : ((2 * n + 6 : ℕ) : ℝ) * Real.log 2 ≤ ((2 * n + 6 : ℕ) : ℝ) := by
      have hnn : (0 : ℝ) ≤ ((2 * n + 6 : ℕ) : ℝ) := by positivity
      nlinarith
    have hm_eq : (m : ℝ) = 4 * (n : ℝ) + 7 := by dsimp only [m, hhlFamily]; push_cast; ring
    push_cast at hlog_le hmul
    linarith
  have hpart1 : ∀ (A : Finset (hhlFamily.X n)) (B : Finset (hhlFamily.Y n)),
      rectDisc (hhlHardDist N hN) (hhlFamily.fn n) A B ≤
        3810 * (m : ℝ) / Real.sqrt (N : ℝ) := by
    intro A B
    have h7 := hhl20_theorem7_hardDist_rectDisc hN A B
    refine h7.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    linarith
  refine ⟨hhlBool_signRank_le_three N, hpart1, fun A B => ?_⟩
  have h1 := hpart1 A B
  have hinv_sqrt : 1 / Real.sqrt (N : ℝ) ≤ 2 * (2 : ℝ) ^ (-(m : ℝ) / 8) := by
    have hN_eq : (N : ℝ) = (2 : ℝ) ^ ((n + 1 : ℕ) : ℝ) := by
      dsimp only [N]; rw [Real.rpow_natCast]; push_cast; rfl
    have hsqrt_eq : Real.sqrt (N : ℝ) = (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
      rw [hN_eq, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have hdiv_eq : 1 / Real.sqrt (N : ℝ) =
        (2 : ℝ) ^ ((3 : ℝ) / 8) * (2 : ℝ) ^ (-(m : ℝ) / 8) := by
      rw [hsqrt_eq, one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      have hm_eq : (m : ℝ) = 4 * (n : ℝ) + 7 := by dsimp only [m, hhlFamily]; push_cast; ring
      rw [hm_eq]; push_cast; ring
    have h238 : (2 : ℝ) ^ ((3 : ℝ) / 8) ≤ 2 := by
      calc (2 : ℝ) ^ ((3 : ℝ) / 8)
          ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [hdiv_eq]
    exact mul_le_mul_of_nonneg_right h238 (Real.rpow_nonneg (by norm_num) _)
  calc rectDisc (hhlHardDist N hN) (hhlFamily.fn n) A B
      ≤ 3810 * (m : ℝ) / Real.sqrt (N : ℝ) := h1
    _ = 3810 * (m : ℝ) * (1 / Real.sqrt (N : ℝ)) := by ring
    _ ≤ 3810 * (m : ℝ) * (2 * (2 : ℝ) ^ (-(m : ℝ) / 8)) :=
        mul_le_mul_of_nonneg_left hinv_sqrt (by positivity)
    _ = 7620 * (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / 8) := by ring


/-! ## Section 2: Exact Sign-Rank `3` Floor (`signRank (sgnMatrix (hhlBool N)) = 3`) -/

/-- Elementary ceiling-log bound: `Nat.clog 2 (3 * d) ≤ d` for all `d ≥ 5`. -/
private theorem clog2_three_mul_le {d : ℕ} (hd : 5 ≤ d) : Nat.clog 2 (3 * d) ≤ d := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      have h3 : 3 ≤ 2 ^ m := by
        have h1 : 2 ^ 5 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
        omega
      rw [Nat.pow_succ']
      omega

/-- Elementary quadratic-vs-exponential bound: `4 * d * (d + 1) + 16 < 2 ^ (d - 4)` for `d ≥ 14`. -/
private theorem quad_lt_two_pow_sub_four {d : ℕ} (hd : 14 ≤ d) :
    4 * d * (d + 1) + 16 < 2 ^ (d - 4) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      have hsub : m + 1 - 4 = (m - 4) + 1 := by omega
      rw [hsub, Nat.pow_succ']
      nlinarith

/-- Elementary polynomial-vs-exponential bound: `(11430 * (2 * k + 7)) ^ 2 < 2 ^ (k / 4)` for
all `k ≥ 200`. -/
private theorem poly_hhl_lt_two_pow_quarter {k : ℕ} (hk : 200 ≤ k) :
    (11430 * (2 * k + 7)) ^ 2 < 2 ^ (k / 4) := by
  have haux : ∀ q : ℕ, 50 ≤ q → (11430 * (8 * q + 13)) ^ 2 < 2 ^ q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
        have hstep : (11430 * (8 * (m + 1) + 13)) ^ 2 ≤ 2 * (11430 * (8 * m + 13)) ^ 2 := by
          nlinarith
        have h2p : 2 ^ (m + 1) = 2 * 2 ^ m := Nat.pow_succ'
        omega
  have hq : 50 ≤ k / 4 := by omega
  have hlin : 2 * k + 7 ≤ 8 * (k / 4) + 13 := by omega
  calc (11430 * (2 * k + 7)) ^ 2
      ≤ (11430 * (8 * (k / 4) + 13)) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hlin) 2
    _ < 2 ^ (k / 4) := haux (k / 4) hq

/-- **Exact Sign-Rank `3` Floor (`hhlBool_signRank_eq_three`):**
For every `N ≥ 2 ^ 200`, `hhlBool N` cannot be realized in sign-rank `≤ 2` (since Section 3's
`signRank_two_rectDisc_lb` forces discrepancy `n^{-O(log log n)}`, contradicting Theorem 7's
`O(log N / √N)` upper bound). Combined with `hhlBool_signRank_le_three`, its exact sign-rank
is `3`. -/
theorem hhlBool_signRank_eq_three {N : ℕ} (hN_big : 2 ^ 200 ≤ N) :
    signRank (sgnMatrix (hhlBool N)) = 3 := by
  have hN2 : 2 ≤ N := by
    have h2 : 2 ^ 1 ≤ 2 ^ 200 := Nat.pow_le_pow_right (by decide) (by decide)
    exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (h2.trans hN_big)
  have hle3 : signRank (sgnMatrix (hhlBool N)) ≤ 3 := hhlBool_signRank_le_three N
  have hnot2 : ¬ HasSignRankLe (sgnMatrix (hhlBool N)) 2 := by
    intro hsr2
    set k : ℕ := Nat.log 2 N
    have hk_ge : 200 ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) hN_big
    have hk_pow_le : 2 ^ k ≤ N := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hk_lt_pow : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    let m : ℕ := 4 * k + 7
    have hX : Fintype.card (HHLAlice N) ≤ 2 ^ m := by
      simp only [HHLAlice, HHLVec, HHLZDom, Fintype.card_prod, Fintype.card_fin]
      have h1 : 6 * N ^ 2 + 1 ≤ 8 * N ^ 2 := by
        have hNsq : 1 ≤ N ^ 2 := by rw [sq]; exact Nat.mul_pos (by omega) (by omega)
        omega
      have hNle : N ≤ 2 ^ (k + 1) := Nat.le_of_lt hk_lt_pow
      calc N * N * (6 * N ^ 2 + 1)
          ≤ N * N * (8 * N ^ 2) := Nat.mul_le_mul_left _ h1
        _ = 2 ^ 3 * N ^ 4 := by ring
        _ ≤ 2 ^ 3 * (2 ^ (k + 1)) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hNle 4)
        _ = 2 ^ m := by
            rw [← Nat.pow_mul, ← Nat.pow_add]
            congr 1; dsimp only [m]; omega
    have hY : Fintype.card (HHLBob N) ≤ 2 ^ m := by
      simp only [HHLBob, HHLVec, Fintype.card_prod, Fintype.card_fin]
      have hNle : N ≤ 2 ^ (k + 1) := Nat.le_of_lt hk_lt_pow
      calc N * N
          ≤ 2 ^ (k + 1) * 2 ^ (k + 1) := Nat.mul_le_mul hNle hNle
        _ = 2 ^ (2 * k + 2) := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by dsimp only [m]; omega)
    let d : ℕ := Nat.clog 2 (m + 2)
    let t : ℕ := Nat.clog 2 (3 * d)
    have hpow_d_lt : 2 ^ (d - 1) < m + 2 := by
      have hne : m + 2 > 1 := by dsimp only [m]; omega
      have hpred := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hne
      simpa [d] using hpred
    have hexp_le : 2 * d * (t + 1) + 8 ≤ 3 * k / 4 := by
      by_cases hd14 : 14 ≤ d
      · have ht_le_d : t ≤ d := clog2_three_mul_le (by omega)
        have h2dm4_lt_k : 2 ^ (d - 4) < k := by
          have hmul8 : 8 * 2 ^ (d - 4) = 2 ^ (d - 1) := by
            have h8 : 8 = 2 ^ 3 := by decide
            rw [h8, ← Nat.pow_add]
            congr 1; omega
          have hm2_le : m + 2 ≤ 8 * k := by dsimp only [m]; omega
          omega
        have hquad : 4 * d * (d + 1) + 16 < 2 ^ (d - 4) := quad_lt_two_pow_sub_four hd14
        have h1 : 2 * (2 * d * (t + 1) + 8) ≤ 4 * d * (d + 1) + 16 := by nlinarith
        omega
      · by_cases hd10 : d ≤ 10
        · have ht5 : t ≤ 5 := by
            rw [show t = Nat.clog 2 (3 * d) from rfl, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
            have h32 : 2 ^ 5 = 32 := by decide
            omega
          have h1 : 2 * d * (t + 1) + 8 ≤ 2 * 10 * 6 + 8 := by nlinarith
          omega
        · have hd11 : 11 ≤ d := by omega
          have hd13 : d ≤ 13 := by omega
          have ht6 : t ≤ 6 := by
            rw [show t = Nat.clog 2 (3 * d) from rfl, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
            have h64 : 2 ^ 6 = 64 := by decide
            omega
          have h1024 : 2 ^ 10 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have hk254 : 254 ≤ k := by
            have h10 : 2 ^ 10 = 1024 := by decide
            dsimp only [m] at hpow_d_lt
            omega
          have h1 : 2 * d * (t + 1) + 8 ≤ 2 * 13 * 7 + 8 := by nlinarith
          omega
    have hpoly : (11430 * (2 * k + 7)) ^ 2 < 2 ^ (k / 4) :=
      poly_hhl_lt_two_pow_quarter hk_ge
    have hnat_strict :
        (11430 * (2 * k + 7)) ^ 2 * 2 ^ (2 * d * (t + 1) + 8) < N := by
      have h2e : 2 ^ (2 * d * (t + 1) + 8) ≤ 2 ^ (3 * k / 4) :=
        Nat.pow_le_pow_right (by decide) hexp_le
      calc (11430 * (2 * k + 7)) ^ 2 * 2 ^ (2 * d * (t + 1) + 8)
          < 2 ^ (k / 4) * 2 ^ (2 * d * (t + 1) + 8) :=
            Nat.mul_lt_mul_of_pos_right hpoly (Nat.pos_of_ne_zero (by positivity))
        _ ≤ 2 ^ (k / 4) * 2 ^ (3 * k / 4) := Nat.mul_le_mul_left _ h2e
        _ = 2 ^ (k / 4 + 3 * k / 4) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ N := hk_pow_le
    obtain ⟨A, B, hlb⟩ :=
      signRank_two_rectDisc_lb hX hY (hhlBool N) hsr2 (hhlHardDist N hN2)
    have hub := hhl20_theorem7_hardDist_rectDisc hN2 A B
    have hlog := one_add_log_twelve_sq_le (show 1 ≤ N by omega) hk_lt_pow
    have hchain : 1 / (3 * (2 : ℝ) ^ (d * (t + 1) + 4)) ≤
        3810 * ((2 * k + 7 : ℕ) : ℝ) / Real.sqrt (N : ℝ) := by
      calc 1 / (3 * (2 : ℝ) ^ (d * (t + 1) + 4))
          ≤ rectDisc (hhlHardDist N hN2) (hhlBool N) A B := hlb
        _ ≤ 3810 * (1 + Real.log (12 * (N : ℝ) ^ 2)) / Real.sqrt (N : ℝ) := hub
        _ ≤ 3810 * ((2 * k + 7 : ℕ) : ℝ) / Real.sqrt (N : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hcross : Real.sqrt (N : ℝ) ≤
        11430 * ((2 * k + 7 : ℕ) : ℝ) * (2 : ℝ) ^ (d * (t + 1) + 4) := by
      rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hN_pos)] at hchain
      linarith
    have hsq_real : (N : ℝ) ≤
        ((11430 * (2 * k + 7)) ^ 2 * 2 ^ (2 * d * (t + 1) + 8) : ℕ) := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (N : ℝ)) hcross 2
      rw [Real.sq_sqrt hN_pos.le] at hsq
      have hrhs : (11430 * ((2 * k + 7 : ℕ) : ℝ) * (2 : ℝ) ^ (d * (t + 1) + 4)) ^ 2 =
          (((11430 * (2 * k + 7)) ^ 2 * 2 ^ (2 * d * (t + 1) + 8) : ℕ) : ℝ) := by
        rw [mul_pow, ← pow_mul]
        have hexp : (d * (t + 1) + 4) * 2 = 2 * d * (t + 1) + 8 := by ring
        rw [hexp]
        push_cast; ring
      linarith
    have hnat_ge : N ≤ (11430 * (2 * k + 7)) ^ 2 * 2 ^ (2 * d * (t + 1) + 8) := by
      exact_mod_cast hsq_real
    omega
  have hgt2 : 2 < signRank (sgnMatrix (hhlBool N)) := by
    by_contra hle2
    exact hnot2 ((signRank_le_iff (isSignMatrix_sgnMatrix (hhlBool N)) 2).mp (by omega))
  omega

/-- **Exact Sign-Rank `3` on the Dyadic Family (`hhlFamily_signRank_eq_three`):**
For every `n ≥ 199`, `signRank (sgnMatrix (hhlFamily.fn n)) = 3`. -/
theorem hhlFamily_signRank_eq_three {n : ℕ} (hn : 199 ≤ n) :
    signRank (sgnMatrix (hhlFamily.fn n)) = 3 :=
  hhlBool_signRank_eq_three (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))


/-! ## Section 3: Corollary 5 — Unconditional `PP^{cc} ⊊ UPP^{cc}` & `Ω(n)` Lower Bounds -/

/-- Exponential `PP` communication lower bound on `hhlFamily.fn n` for every `n : ℕ`. -/
theorem hhl20_pp_cost_exp_lb (n c : ℕ) (hPP : HasPPCost (hhlFamily.fn n) c) :
    2 ^ (n + 1) ≤ (3810 * (4 * n + 7)) ^ 2 * 2 ^ (4 * c) := by
  set N : ℕ := 2 ^ (n + 1)
  have hN : 2 ≤ N := by
    have h1 : 2 ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [N] using h1
  have hdisc := (hhl20_theorem4_dyadic_discrepancy n).2.1
  have hlb := hasPPCost_rectDisc_lb (hhlHardDist N hN) (hhlFamily.fn n) hPP hdisc
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hm_eq : (hhlFamily.inputBits n : ℝ) = ((4 * n + 7 : ℕ) : ℝ) := rfl
  rw [hm_eq] at hlb
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ (2 : ℝ) ^ (2 * c) * (3810 * ((4 * n + 7 : ℕ) : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hlb (Real.sqrt_nonneg (N : ℝ))
    have hrhs : (2 : ℝ) ^ (2 * c) * (3810 * ((4 * n + 7 : ℕ) : ℝ) / Real.sqrt (N : ℝ)) *
        Real.sqrt (N : ℝ) = (2 : ℝ) ^ (2 * c) * (3810 * ((4 * n + 7 : ℕ) : ℝ)) := by
      field_simp [(Real.sqrt_pos.mpr hN_pos).ne']
    linarith
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (N : ℝ)) hsqrt_le 2
  rw [Real.sq_sqrt hN_pos.le, mul_pow, ← pow_mul] at hsq
  have hreal : ((2 ^ (n + 1) : ℕ) : ℝ) ≤ (((3810 * (4 * n + 7)) ^ 2 * 2 ^ (4 * c) : ℕ) : ℝ) := by
    have h4c : 2 * c * 2 = 4 * c := by ring
    rw [h4c] at hsq
    dsimp only [N] at hsq
    push_cast at hsq ⊢
    linarith
  exact_mod_cast hreal

/-- Elementary quartic-vs-exponential domination for `PP`: `(3810 * (4n + 7)) ^ 4 < 2 ^ (n + 3)`
for every `n ≥ 78`. -/
private theorem pp_quartic_lt_two_pow {n : ℕ} (hn : 78 ≤ n) :
    (3810 * (4 * n + 7)) ^ 4 < 2 ^ (n + 3) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      have hlin : 10 * (4 * (m + 1) + 7) ≤ 11 * (4 * m + 7) := by omega
      have hpow4 : (10 * (4 * (m + 1) + 7)) ^ 4 ≤ (11 * (4 * m + 7)) ^ 4 :=
        Nat.pow_le_pow_left hlin 4
      have hstep : (4 * (m + 1) + 7) ^ 4 ≤ 2 * (4 * m + 7) ^ 4 := by
        rw [Nat.mul_pow, Nat.mul_pow] at hpow4
        have h10 : 10 ^ 4 = 10000 := by decide
        have h11 : 11 ^ 4 = 14641 := by decide
        rw [h10, h11] at hpow4
        omega
      have hmul : (3810 * (4 * (m + 1) + 7)) ^ 4 ≤ 2 * (3810 * (4 * m + 7)) ^ 4 := by
        rw [Nat.mul_pow, Nat.mul_pow]
        calc 3810 ^ 4 * (4 * (m + 1) + 7) ^ 4
            ≤ 3810 ^ 4 * (2 * (4 * m + 7) ^ 4) := Nat.mul_le_mul_left _ hstep
          _ = 2 * (3810 ^ 4 * (4 * m + 7) ^ 4) := by ring
      have hexp : m + 1 + 3 = (m + 3) + 1 := by omega
      have h2p : 2 ^ (m + 1 + 3) = 2 * 2 ^ (m + 3) := by rw [hexp]; exact Nat.pow_succ'
      omega

/-- **Linear `Ω(n)` Lower Bound for `PP` Communication (`hhl20_pp_cost_omega_n`):**
For every `n ≥ 78`, every weakly unbounded-error `PP` protocol for `hhlFamily.fn n` uses at
least `n / 8` bits (`n ≤ 8 * c` and `hhlFamily.inputBits n ≤ 40 * c`). -/
theorem hhl20_pp_cost_omega_n {n c : ℕ} (hn : 78 ≤ n) (hPP : HasPPCost (hhlFamily.fn n) c) :
    n ≤ 8 * c ∧ hhlFamily.inputBits n ≤ 40 * c := by
  have h1 := hhl20_pp_cost_exp_lb n c hPP
  have hsq : 2 ^ (2 * n + 2) ≤ (3810 * (4 * n + 7)) ^ 4 * 2 ^ (8 * c) := by
    have h := Nat.pow_le_pow_left h1 2
    rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h
    have he1 : (n + 1) * 2 = 2 * n + 2 := by ring
    have he2 : 4 * c * 2 = 8 * c := by ring
    have he3 : 2 * 2 = 4 := by decide
    rw [he1, he2, he3] at h
    exact h
  have h8c : n ≤ 8 * c := by
    by_contra hlt
    have hle : 8 * c ≤ n - 1 := by omega
    have hdom := pp_quartic_lt_two_pow hn
    have h2le : 2 ^ (8 * c) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) hle
    have hstrict : (3810 * (4 * n + 7)) ^ 4 * 2 ^ (8 * c) < 2 ^ (2 * n + 2) := by
      calc (3810 * (4 * n + 7)) ^ 4 * 2 ^ (8 * c)
          < 2 ^ (n + 3) * 2 ^ (8 * c) :=
            Nat.mul_lt_mul_of_pos_right hdom (Nat.pos_of_ne_zero (by positivity))
        _ ≤ 2 ^ (n + 3) * 2 ^ (n - 1) := Nat.mul_le_mul_left _ h2le
        _ = 2 ^ (2 * n + 2) := by rw [← Nat.pow_add]; congr 1; omega
    omega
  refine ⟨h8c, ?_⟩
  dsimp only [hhlFamily]
  omega

/-- Elementary quartic-vs-exponential domination for `BPP`: `(11430 * (4n + 7)) ^ 4 < 2 ^ (n + 3)`
for every `n ≥ 85`. -/
private theorem bpp_quartic_lt_two_pow {n : ℕ} (hn : 85 ≤ n) :
    (11430 * (4 * n + 7)) ^ 4 < 2 ^ (n + 3) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      have hlin : 10 * (4 * (m + 1) + 7) ≤ 11 * (4 * m + 7) := by omega
      have hpow4 : (10 * (4 * (m + 1) + 7)) ^ 4 ≤ (11 * (4 * m + 7)) ^ 4 :=
        Nat.pow_le_pow_left hlin 4
      have hstep : (4 * (m + 1) + 7) ^ 4 ≤ 2 * (4 * m + 7) ^ 4 := by
        rw [Nat.mul_pow, Nat.mul_pow] at hpow4
        have h10 : 10 ^ 4 = 10000 := by decide
        have h11 : 11 ^ 4 = 14641 := by decide
        rw [h10, h11] at hpow4
        omega
      have hmul : (11430 * (4 * (m + 1) + 7)) ^ 4 ≤ 2 * (11430 * (4 * m + 7)) ^ 4 := by
        rw [Nat.mul_pow, Nat.mul_pow]
        calc 11430 ^ 4 * (4 * (m + 1) + 7) ^ 4
            ≤ 11430 ^ 4 * (2 * (4 * m + 7) ^ 4) := Nat.mul_le_mul_left _ hstep
          _ = 2 * (11430 ^ 4 * (4 * m + 7) ^ 4) := by ring
      have hexp : m + 1 + 3 = (m + 3) + 1 := by omega
      have h2p : 2 ^ (m + 1 + 3) = 2 * 2 ^ (m + 3) := by rw [hexp]; exact Nat.pow_succ'
      omega

/-- **Linear `Ω(n)` Lower Bound for Bounded-Error `BPP` Communication (`hhl20_bpp_cost_omega_n`):**
For every `n ≥ 85`, every `1/3`-error public-coin `BPP` protocol for `hhlFamily.fn n` uses at
least `n / 4` bits (`n ≤ 4 * c` and `hhlFamily.inputBits n ≤ 20 * c`). -/
theorem hhl20_bpp_cost_omega_n {n c : ℕ} (hn : 85 ≤ n) (hBPP : HasBPPCost (hhlFamily.fn n) c) :
    n ≤ 4 * c ∧ hhlFamily.inputBits n ≤ 20 * c := by
  set N : ℕ := 2 ^ (n + 1)
  have hN : 2 ≤ N := by
    have h1 : 2 ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [N] using h1
  have hdisc := (hhl20_theorem4_dyadic_discrepancy n).2.1
  have hlb := hasBPPCost_rectDisc_lb (hhlHardDist N hN) (hhlFamily.fn n) hBPP hdisc
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hm_eq : (hhlFamily.inputBits n : ℝ) = ((4 * n + 7 : ℕ) : ℝ) := rfl
  rw [hm_eq] at hlb
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ (2 : ℝ) ^ c * (11430 * ((4 * n + 7 : ℕ) : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hlb (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt (N : ℝ))
    have hlhs : (1 / 3 : ℝ) * (3 * Real.sqrt (N : ℝ)) = Real.sqrt (N : ℝ) := by ring
    have hrhs : (2 : ℝ) ^ c * (3810 * ((4 * n + 7 : ℕ) : ℝ) / Real.sqrt (N : ℝ)) *
        (3 * Real.sqrt (N : ℝ)) = (2 : ℝ) ^ c * (11430 * ((4 * n + 7 : ℕ) : ℝ)) := by
      field_simp [(Real.sqrt_pos.mpr hN_pos).ne']
      ring
    linarith
  have hsq1 : 2 ^ (n + 1) ≤ (11430 * (4 * n + 7)) ^ 2 * 2 ^ (2 * c) := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (N : ℝ)) hsqrt_le 2
    rw [Real.sq_sqrt hN_pos.le, mul_pow, ← pow_mul] at hsq
    have hreal : ((2 ^ (n + 1) : ℕ) : ℝ) ≤
        (((11430 * (4 * n + 7)) ^ 2 * 2 ^ (2 * c) : ℕ) : ℝ) := by
      have h2c : c * 2 = 2 * c := by ring
      rw [h2c] at hsq
      dsimp only [N] at hsq
      push_cast at hsq ⊢
      linarith
    exact_mod_cast hreal
  have hsq2 : 2 ^ (2 * n + 2) ≤ (11430 * (4 * n + 7)) ^ 4 * 2 ^ (4 * c) := by
    have h := Nat.pow_le_pow_left hsq1 2
    rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h
    have he1 : (n + 1) * 2 = 2 * n + 2 := by ring
    have he2 : 2 * c * 2 = 4 * c := by ring
    have he3 : 2 * 2 = 4 := by decide
    rw [he1, he2, he3] at h
    exact h
  have h4c : n ≤ 4 * c := by
    by_contra hlt
    have hle : 4 * c ≤ n - 1 := by omega
    have hdom := bpp_quartic_lt_two_pow hn
    have h2le : 2 ^ (4 * c) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) hle
    have hstrict : (11430 * (4 * n + 7)) ^ 4 * 2 ^ (4 * c) < 2 ^ (2 * n + 2) := by
      calc (11430 * (4 * n + 7)) ^ 4 * 2 ^ (4 * c)
          < 2 ^ (n + 3) * 2 ^ (4 * c) :=
            Nat.mul_lt_mul_of_pos_right hdom (Nat.pos_of_ne_zero (by positivity))
        _ ≤ 2 ^ (n + 3) * 2 ^ (n - 1) := Nat.mul_le_mul_left _ h2le
        _ = 2 ^ (2 * n + 2) := by rw [← Nat.pow_add]; congr 1; omega
    omega
  refine ⟨h4c, ?_⟩
  dsimp only [hhlFamily]
  omega

/-- **`hhlFamily ∉ PP^{cc}` (`hhlFamily_not_in_ppcc`):** No polylogarithmic-cost `PP` protocol
computes the HHL '20 sign-rank-`3` family. -/
theorem hhlFamily_not_in_ppcc : ¬ InPPcc hhlFamily := by
  rintro ⟨cost, hpl, hpp⟩
  refine not_polylogCost_linear_lb 1 4 78 ?_ hpl ?_
  · intro s hs
    dsimp only [hhlFamily]
    have h2s : 2 ≤ 2 ^ s := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
    have hpow : 2 ^ (1 * s + 4) = 16 * 2 ^ s := by
      rw [Nat.one_mul, Nat.pow_add]; ring
    rw [hpow]
    omega
  · intro s _
    by_cases hge : 78 ≤ 2 ^ s
    · have hlb := (hhl20_pp_cost_omega_n hge (hpp (2 ^ s))).1
      omega
    · omega

/-- **`hhlFamily ∉ BPP^{cc}` (`hhlFamily_not_in_bppcc`).** -/
theorem hhlFamily_not_in_bppcc : ¬ InBPPcc hhlFamily :=
  fun h => hhlFamily_not_in_ppcc (bppcc_subset_ppcc h)

/-- **HHL '20 Corollary 5 (Unconditional Strict Separation `PP^{cc} ⊊ UPP^{cc}`):**
Every family in `PP^{cc}` lies in `UPP^{cc}`, whereas `hhlFamily` lies in `UPP^{cc}` with
constant `4`-bit communication cost and sign-rank `≤ 3` (equal to `3` for `n ≥ 199`), yet
lies in neither `PP^{cc}` nor `BPP^{cc}`. -/
theorem hhl20_corollary5_ppcc_strict_subset_uppcc :
    (∀ F, InPPcc F → InUPPcc F) ∧
    InUPPcc hhlFamily ∧ ¬ InPPcc hhlFamily ∧ ¬ InBPPcc hhlFamily :=
  ⟨fun _ h => ppcc_subset_uppcc h,
   hhlFamily_in_uppcc, hhlFamily_not_in_ppcc, hhlFamily_not_in_bppcc⟩


/-! ## Section 4: Zero-Black-Box Exponential `α`-Approximate Rank Separation (Cramer + `576`) -/

/-- Multiplicative `α`-approximate rank `rk_α(S) ≤ r`: some real matrix `B` of rank at most `r`
matches every sign entry of `S` within the multiplicative interval `[1, α]`, i.e.,
`1 ≤ S x y * B x y ≤ α` for all `(x, y)`. -/
def HasAlphaApproxRankLe {X Y : Type} [Fintype X] [Fintype Y]
    (S : Matrix X Y ℝ) (α : ℝ) (r : ℕ) : Prop :=
  ∃ B : Matrix X Y ℝ, B.rank ≤ r ∧ ∀ x y, 1 ≤ S x y * B x y ∧ S x y * B x y ≤ α

/-- Bridge from additive `ε`-approximate rank (`SherstovDiscrepancyAndCommLB.HasApproxRankLe`)
on any `{±1}`-valued sign matrix to multiplicative `((1 + ε) / (1 - ε))`-approximate rank. -/
theorem hasApproxRankLe_to_hasAlphaApproxRankLe {X Y : Type} [Fintype X] [Fintype Y]
    {S : Matrix X Y ℝ} (hS : IsSignMatrix S) {ε : ℝ} (_hε0 : 0 ≤ ε) (hε1 : ε < 1) {r : ℕ}
    (happrox : HasApproxRankLe S ε r) :
    HasAlphaApproxRankLe S ((1 + ε) / (1 - ε)) r := by
  classical
  obtain ⟨M, hMrank, hM⟩ := happrox
  let c : ℝ := (1 - ε)⁻¹
  have h1m_pos : 0 < 1 - ε := by linarith
  let B : Matrix X Y ℝ := c • M
  have hBrank : B.rank ≤ r := by
    have hfac : B = (c • (1 : Matrix X X ℝ)) * M := by
      simp [B, Matrix.smul_mul, Matrix.one_mul]
    rw [hfac]
    exact (Matrix.rank_mul_le_right _ M).trans hMrank
  refine ⟨B, hBrank, fun x y => ?_⟩
  have habs := abs_le.mp (hM x y)
  have hSxy : S x y * M x y ∈ Set.Icc (1 - ε) (1 + ε) := by
    rcases hS x y with h1 | hm1
    · rw [h1] at habs ⊢
      constructor <;> linarith
    · rw [hm1] at habs ⊢
      constructor <;> linarith
  have hmul : S x y * B x y = (S x y * M x y) / (1 - ε) := by
    simp only [B, Matrix.smul_apply, smul_eq_mul, c]
    ring
  rw [hmul, one_le_div h1m_pos, div_le_div_iff_of_pos_right h1m_pos]
  exact hSxy

/-- Extract `A.rank` linearly independent rows from any real matrix `A : Matrix m n ℝ`. -/
private theorem exists_linearIndependent_subrows {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ∃ rows : Fin A.rank → m, LinearIndependent ℝ (A.submatrix rows id).row := by
  classical
  obtain ⟨κ, a, ha_inj, hspan, hli⟩ := exists_linearIndependent' ℝ A.row
  have : Finite κ := Finite.of_injective a ha_inj
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = A.rank := by
    calc Fintype.card κ
        = Module.finrank ℝ (Submodule.span ℝ (Set.range (A.row ∘ a))) :=
          (finrank_span_eq_card hli).symm
      _ = Module.finrank ℝ (Submodule.span ℝ (Set.range A.row)) := by rw [hspan]
      _ = A.rank := A.rank_eq_finrank_span_row.symm
  let e : Fin A.rank ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hrow_eq : (A.submatrix (a ∘ e) id).row = (A.row ∘ a) ∘ e := by
    ext i j; rfl
  rw [hrow_eq]
  exact hli.comp e e.injective

/-- **Nonzero Rank-Sized Minor (`exists_nonzero_minor_of_rank`):**
Every real matrix `B : Matrix X Y ℝ` on finite domains possesses a `B.rank × B.rank` submatrix
with nonzero determinant. -/
theorem exists_nonzero_minor_of_rank {X Y : Type} [Fintype X] [Fintype Y] (B : Matrix X Y ℝ) :
    ∃ (rows : Fin B.rank → X) (cols : Fin B.rank → Y), (B.submatrix rows cols).det ≠ 0 := by
  classical
  obtain ⟨rows, hrows_li⟩ := exists_linearIndependent_subrows B
  let R : Matrix (Fin B.rank) Y ℝ := B.submatrix rows id
  have hR_rank : R.rank = B.rank := by
    simpa [R] using hrows_li.rank_matrix
  have hRt_rank : Rᵀ.rank = B.rank := by rw [Matrix.rank_transpose, hR_rank]
  obtain ⟨cols0, hcols0_li⟩ := exists_linearIndependent_subrows Rᵀ
  let e : Fin B.rank ≃ Fin Rᵀ.rank := finCongr hRt_rank.symm
  let cols : Fin B.rank → Y := cols0 ∘ e
  have hS_li : LinearIndependent ℝ (B.submatrix rows cols)ᵀ.row := by
    have hrow_eq : (B.submatrix rows cols)ᵀ.row = (Rᵀ.submatrix cols0 id).row ∘ e := by
      ext i j; rfl
    rw [hrow_eq]
    exact hcols0_li.comp e e.injective
  refine ⟨rows, cols, fun hdet0 => ?_⟩
  have hdet_t : (B.submatrix rows cols)ᵀ.det = 0 := by
    rw [Matrix.det_transpose, hdet0]
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet_t
  have hsum0 : ∑ i : Fin B.rank, v i • (B.submatrix rows cols)ᵀ.row i = 0 := by
    ext j
    have hj := congrFun hv_mul j
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
  have hv_all : ∀ i : Fin B.rank, v i = 0 := Fintype.linearIndependent_iff.mp hS_li v hsum0
  exact hv_ne (funext hv_all)

/-- **Elementary Cramer Max-Determinant SDP Factorization (`cramer_max_det_sdp_factorization`):**
Every real matrix `B : Matrix X Y ℝ` with `|B x y| ≤ M` (`M ≥ 0`) admits unit-ball vectors
`u : X → EuclideanSpace ℝ (Fin B.rank)` and `v : Y → EuclideanSpace ℝ (Fin B.rank)` satisfying
`B x y = B.rank · M · ⟨u x, v y⟩` for all `(x, y)`. Proved without SVD or external factorization
packages by maximizing `|(B.submatrix rows cols).det|` over all `B.rank × B.rank` minors and
bounding the row-basis coefficients `|c x i| ≤ 1` via `Matrix.det_updateRow_sum`. -/
theorem cramer_max_det_sdp_factorization {X Y : Type} [Fintype X] [Fintype Y]
    (B : Matrix X Y ℝ) {M : ℝ} (hM : 0 ≤ M) (hB : ∀ x y, |B x y| ≤ M) :
    ∃ (u : X → EuclideanSpace ℝ (Fin B.rank)) (v : Y → EuclideanSpace ℝ (Fin B.rank)),
      (∀ x, ‖u x‖ ≤ 1) ∧ (∀ y, ‖v y‖ ≤ 1) ∧
      ∀ x y, B x y = (B.rank : ℝ) * M * inner ℝ (u x) (v y) := by
  classical
  set k : ℕ := B.rank
  by_cases hk0 : k = 0
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => by simp, fun _ => by simp, fun x y => ?_⟩
    have hfin0 : Module.finrank ℝ (Submodule.span ℝ (Set.range B.row)) = 0 := by
      rw [← B.rank_eq_finrank_span_row]; exact hk0
    have hbot : Submodule.span ℝ (Set.range B.row) = ⊥ :=
      Submodule.finrank_eq_zero.mp hfin0
    have hrow0 : B.row x = 0 := by
      have hmem : B.row x ∈ (⊥ : Submodule ℝ (Y → ℝ)) :=
        hbot ▸ Submodule.subset_span ⟨x, rfl⟩
      simpa using hmem
    have hBxy : B x y = 0 := congrFun hrow0 y
    simp [hk0, hBxy]
  by_cases hM0 : M = 0
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => by simp, fun _ => by simp, fun x y => ?_⟩
    have habs : |B x y| ≤ 0 := hM0 ▸ hB x y
    have hBxy : B x y = 0 := abs_nonpos_iff.mp habs
    simp [hM0, hBxy]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
  have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  obtain ⟨rows₁, cols₁, hdet₁⟩ := exists_nonzero_minor_of_rank B
  let P : Finset ((Fin k → X) × (Fin k → Y)) := Finset.univ
  have hPne : P.Nonempty := ⟨(rows₁, cols₁), Finset.mem_univ _⟩
  obtain ⟨⟨rows₀, cols₀⟩, _, hmax⟩ :=
    Finset.exists_max_image P (fun p => |(B.submatrix p.1 p.2).det|) hPne
  let A₀ : Matrix (Fin k) (Fin k) ℝ := B.submatrix rows₀ cols₀
  have hA₀_pos : 0 < |A₀.det| := by
    have hle := hmax (rows₁, cols₁) (Finset.mem_univ _)
    exact lt_of_lt_of_le (abs_pos.mpr hdet₁) hle
  have hA₀_ne : A₀.det ≠ 0 := abs_pos.mp hA₀_pos
  -- The selected rows `rows₀` are linearly independent and hence span the entire row space of `B`.
  let R₀ : Matrix (Fin k) Y ℝ := B.submatrix rows₀ id
  have hR₀_li : LinearIndependent ℝ R₀.row := by
    rw [Fintype.linearIndependent_iff]
    intro w hw
    by_contra hne
    have hwnz : w ≠ 0 := fun h0 => hne fun i => congrFun h0 i
    have hvm : w ᵥ* A₀ = 0 := by
      ext j
      have hj := congrFun hw (cols₀ j)
      simpa [Matrix.vecMul, dotProduct, A₀, R₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        using hj
    exact hA₀_ne (Matrix.exists_vecMul_eq_zero_iff.mp ⟨w, hwnz, hvm⟩)
  have hspan_eq : Submodule.span ℝ (Set.range R₀.row) = Submodule.span ℝ (Set.range B.row) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨rows₀ i, rfl⟩
    · rw [finrank_span_eq_card hR₀_li, Fintype.card_fin, ← B.rank_eq_finrank_span_row]
  have hex_c : ∀ x : X, ∃ cx : Fin k → ℝ, ∑ i : Fin k, cx i • R₀.row i = B.row x := by
    intro x
    have hmem : B.row x ∈ Submodule.span ℝ (Set.range R₀.row) :=
      hspan_eq.symm ▸ Submodule.subset_span ⟨x, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  choose c hc using hex_c
  -- Cramer's rule via `Matrix.det_updateRow_sum` + determinant maximality forces `|c x j| ≤ 1`.
  have hc_le : ∀ (x : X) (j : Fin k), |c x j| ≤ 1 := by
    intro x j
    let rows' : Fin k → X := Function.update rows₀ j x
    have hsub_eq : B.submatrix rows' cols₀ = A₀.updateRow j (∑ i : Fin k, c x i • A₀ i) := by
      ext a b
      by_cases haj : a = j
      · subst haj
        have hbx : B x (cols₀ b) = ∑ i : Fin k, c x i * B (rows₀ i) (cols₀ b) := by
          have h := congrFun (hc x) (cols₀ b)
          simpa [R₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.symm
        simp [rows', A₀, hbx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      · simp [rows', A₀, haj]
    have hdet' : (B.submatrix rows' cols₀).det = c x j * A₀.det := by
      rw [hsub_eq, Matrix.det_updateRow_sum, smul_eq_mul]
    have hle_max := hmax (rows', cols₀) (Finset.mem_univ _)
    rw [hdet', abs_mul] at hle_max
    have h1 : |c x j| * |A₀.det| ≤ 1 * |A₀.det| := by linarith
    exact le_of_mul_le_mul_right h1 hA₀_pos
  -- Build the unit-ball vectors `u x, v y ∈ EuclideanSpace ℝ (Fin k)`.
  let u : X → EuclideanSpace ℝ (Fin k) :=
    fun x => WithLp.toLp 2 (fun i => c x i / Real.sqrt (k : ℝ))
  let v : Y → EuclideanSpace ℝ (Fin k) :=
    fun y => WithLp.toLp 2 (fun i => B (rows₀ i) y / (M * Real.sqrt (k : ℝ)))
  have hu : ∀ x, ‖u x‖ ≤ 1 := by
    intro x
    have hsq : ‖u x‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin k, ‖u x i‖ ^ 2 ≤ 1 / (k : ℝ) := fun i => by
        simp only [u, Real.norm_eq_abs, sq_abs]
        rw [div_pow, Real.sq_sqrt hk_pos.le]
        have hc2 : (c x i) ^ 2 ≤ 1 := by
          have ha := abs_le.mp (hc_le x i)
          nlinarith
        exact div_le_div_of_nonneg_right hc2 hk_pos.le
      calc ∑ i : Fin k, ‖u x i‖ ^ 2
          ≤ ∑ _i : Fin k, (1 / (k : ℝ)) := Finset.sum_le_sum fun i _ => hterm i
        _ = (k : ℝ) * (1 / (k : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by field_simp [hk_pos.ne']
        _ = 1 ^ 2 := by norm_num
    nlinarith [norm_nonneg (u x)]
  have hv : ∀ y, ‖v y‖ ≤ 1 := by
    intro y
    have hsq : ‖v y‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin k, ‖v y i‖ ^ 2 ≤ 1 / (k : ℝ) := fun i => by
        simp only [v, Real.norm_eq_abs, sq_abs]
        rw [div_pow, mul_pow, Real.sq_sqrt hk_pos.le]
        have hB2 : (B (rows₀ i) y) ^ 2 ≤ M ^ 2 := by
          have ha := abs_le.mp (hB (rows₀ i) y)
          nlinarith
        have hdiv : (B (rows₀ i) y) ^ 2 / (M ^ 2 * (k : ℝ)) ≤ M ^ 2 / (M ^ 2 * (k : ℝ)) :=
          div_le_div_of_nonneg_right hB2 (by positivity)
        have hsimp : M ^ 2 / (M ^ 2 * (k : ℝ)) = 1 / (k : ℝ) := by
          field_simp [hM_pos.ne', hk_pos.ne']
        linarith
      calc ∑ i : Fin k, ‖v y i‖ ^ 2
          ≤ ∑ _i : Fin k, (1 / (k : ℝ)) := Finset.sum_le_sum fun i _ => hterm i
        _ = (k : ℝ) * (1 / (k : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by field_simp [hk_pos.ne']
        _ = 1 ^ 2 := by norm_num
    nlinarith [norm_nonneg (v y)]
  refine ⟨u, v, hu, hv, fun x y => ?_⟩
  have hinner : inner ℝ (u x) (v y) =
      (∑ i : Fin k, c x i * B (rows₀ i) y) / ((k : ℝ) * M) := by
    rw [PiLp.inner_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [u, v, RCLike.inner_apply, conj_trivial]
    have hsk_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
    field_simp [hsk_ne, hM_pos.ne', hk_pos.ne']
    rw [Real.sq_sqrt hk_pos.le]
    ring
  have hbx : B x y = ∑ i : Fin k, c x i * B (rows₀ i) y := by
    have h := congrFun (hc x) y
    simpa [R₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.symm
  rw [hinner, ← hbx]
  field_simp [hk_pos.ne', hM_pos.ne']

/-- **Zero-Black-Box `α`-Approximate Rank vs. Discrepancy Lower Bound
(`alphaApproxRank_rectDisc_lb`):**
Combining `cramer_max_det_sdp_factorization` with `grothendieck_rect_discrepancy` (`576`), any
distribution `μ` under which `∀ A B, rectDisc μ f A B ≤ D` (`D > 0`) forces every multiplicative
`α`-approximate rank realization `HasAlphaApproxRankLe (sgnMatrix f) α r` (`α > 0`) to satisfy
`1 / (576 · α · D) ≤ r`. -/
theorem alphaApproxRank_rectDisc_lb {X Y : Type} [Fintype X] [Fintype Y]
    (μ : ProbDist2 X Y) (f : X → Y → Bool) {D α : ℝ} {r : ℕ}
    (hD_pos : 0 < D) (hα_pos : 0 < α)
    (hD : ∀ (A : Finset X) (B : Finset Y), rectDisc μ f A B ≤ D)
    (hr : HasAlphaApproxRankLe (sgnMatrix f) α r) :
    1 / (576 * α * D) ≤ (r : ℝ) := by
  classical
  obtain ⟨B, hBrank, hBspec⟩ := hr
  have hB_abs : ∀ x y, |B x y| ≤ α := fun x y => by
    have h1 := hBspec x y
    dsimp only [sgnMatrix, Matrix.of_apply] at h1
    have hsgn : |sgn (f x y)| = 1 := abs_sgn_eq_one (f x y)
    calc |B x y| = |sgn (f x y)| * |B x y| := by rw [hsgn, one_mul]
      _ = |sgn (f x y) * B x y| := (abs_mul _ _).symm
      _ = sgn (f x y) * B x y := abs_of_nonneg (by linarith [h1.1])
      _ ≤ α := h1.2
  obtain ⟨u, v, hu, hv, hfac⟩ := cramer_max_det_sdp_factorization B hα_pos.le hB_abs
  let A : X → Y → ℝ := fun x y => μ.prob x y * sgn (f x y)
  have h1_le_sdp : 1 ≤ (B.rank : ℝ) * α * sdpNorm A := by
    have hbil_le : sdpBilVal A u v ≤ sdpNorm A := sdpBilVal_le_sdpNorm A u v hu hv
    have hsum_ge : 1 ≤ ∑ x : X, ∑ y : Y, A x y * B x y := by
      calc (1 : ℝ)
          = ∑ x : X, ∑ y : Y, μ.prob x y := μ.sum_eq_one.symm
        _ ≤ ∑ x : X, ∑ y : Y, μ.prob x y * (sgn (f x y) * B x y) := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
            have hge1 : 1 ≤ sgn (f x y) * B x y := (hBspec x y).1
            nlinarith [μ.nonneg x y]
        _ = ∑ x : X, ∑ y : Y, A x y * B x y := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            dsimp only [A]; ring
    have hsum_eq : (∑ x : X, ∑ y : Y, A x y * B x y) =
        (B.rank : ℝ) * α * ∑ x : X, ∑ y : Y, A x y * inner ℝ (u x) (v y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hfac x y]
      ring
    calc (1 : ℝ)
        ≤ (B.rank : ℝ) * α * ∑ x : X, ∑ y : Y, A x y * inner ℝ (u x) (v y) :=
          hsum_ge.trans_eq hsum_eq
      _ ≤ (B.rank : ℝ) * α * |∑ x : X, ∑ y : Y, A x y * inner ℝ (u x) (v y)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ = (B.rank : ℝ) * α * sdpBilVal A u v := rfl
      _ ≤ (B.rank : ℝ) * α * sdpNorm A :=
          mul_le_mul_of_nonneg_left hbil_le (by positivity)
  obtain ⟨A', B', hgroth⟩ := grothendieck_rect_discrepancy A
  have hsdp_le : sdpNorm A ≤ 576 * D := by
    have hrect : |∑ x ∈ A', ∑ y ∈ B', A x y| ≤ D := hD A' B'
    linarith
  have hprod : 1 ≤ 576 * α * D * (r : ℝ) := by
    have hrank_real : (B.rank : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hBrank
    calc (1 : ℝ)
        ≤ (B.rank : ℝ) * α * sdpNorm A := h1_le_sdp
      _ ≤ (B.rank : ℝ) * α * (576 * D) :=
          mul_le_mul_of_nonneg_left hsdp_le (by positivity)
      _ = 576 * α * D * (B.rank : ℝ) := by ring
      _ ≤ 576 * α * D * (r : ℝ) := mul_le_mul_of_nonneg_left hrank_real (by positivity)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 576 * α * D)]
  linarith

/-- **Additive `ε`-Approximate Rank vs. Discrepancy Lower Bound (`approxRank_rectDisc_lb`):**
Direct bridge from `SherstovDiscrepancyAndCommLB.HasApproxRankLe (sgnMatrix f) ε r`
(`0 ≤ ε < 1`) to `(1 - ε) / (576 · (1 + ε) · D) ≤ r`. -/
theorem approxRank_rectDisc_lb {X Y : Type} [Fintype X] [Fintype Y]
    (μ : ProbDist2 X Y) (f : X → Y → Bool) {D ε : ℝ} {r : ℕ}
    (hD_pos : 0 < D) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hD : ∀ (A : Finset X) (B : Finset Y), rectDisc μ f A B ≤ D)
    (hr : HasApproxRankLe (sgnMatrix f) ε r) :
    (1 - ε) / (576 * (1 + ε) * D) ≤ (r : ℝ) := by
  have hα_pos : 0 < (1 + ε) / (1 - ε) := div_pos (by linarith) (by linarith)
  have h1 := alphaApproxRank_rectDisc_lb μ f hD_pos hα_pos hD
    (hasApproxRankLe_to_hasAlphaApproxRankLe (isSignMatrix_sgnMatrix f) hε0 hε1 hr)
  have heq : 1 / (576 * ((1 + ε) / (1 - ε)) * D) = (1 - ε) / (576 * (1 + ε) * D) := by
    field_simp [(show 1 - ε ≠ 0 by linarith), (show 1 + ε ≠ 0 by linarith), hD_pos.ne']
  linarith

/-- **HHL '20 Exponential `α`-Approximate Rank vs. Sign-Rank `3` Separation
(`hhl20_alphaApproxRank_exponential_lb`):**
For every `N ≥ 2` and `α > 0`, `hhlBool N` has sign-rank `≤ 3` yet every `α`-approximate rank
realization satisfies `√N / (2194560 · α · (1 + log(12 N²))) ≤ r`. On the dyadic family
`hhlFamily.fn n` (`m = 4n + 7` bits), this gives `2^{m / 8} / (4389120 · α · m) ≤ r`. -/
theorem hhl20_alphaApproxRank_exponential_lb :
    (∀ {N r : ℕ}, 2 ≤ N → ∀ {α : ℝ}, 0 < α →
      HasAlphaApproxRankLe (sgnMatrix (hhlBool N)) α r →
        Real.sqrt (N : ℝ) / (2194560 * α * (1 + Real.log (12 * (N : ℝ) ^ 2))) ≤ (r : ℝ)) ∧
    (∀ (n r : ℕ) {α : ℝ}, 0 < α →
      HasAlphaApproxRankLe (sgnMatrix (hhlFamily.fn n)) α r →
        (2 : ℝ) ^ ((hhlFamily.inputBits n : ℝ) / 8) /
          (4389120 * α * (hhlFamily.inputBits n : ℝ)) ≤ (r : ℝ)) := by
  constructor
  · intro N r hN α hα hr
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlog_nn : 0 ≤ Real.log (12 * (N : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    let D : ℝ := 3810 * (1 + Real.log (12 * (N : ℝ) ^ 2)) / Real.sqrt (N : ℝ)
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    have hlb := alphaApproxRank_rectDisc_lb (hhlHardDist N hN) (hhlBool N) hD_pos hα
      (hhl20_theorem7_hardDist_rectDisc hN) hr
    have heq : 1 / (576 * α * D) =
        Real.sqrt (N : ℝ) / (2194560 * α * (1 + Real.log (12 * (N : ℝ) ^ 2))) := by
      dsimp only [D]
      have hL_ne : 1 + Real.log (12 * (N : ℝ) ^ 2) ≠ 0 := by linarith
      field_simp [(Real.sqrt_pos.mpr hN_pos).ne', hα.ne', hL_ne]
      ring
    linarith
  · intro n r α hα hr
    set N : ℕ := 2 ^ (n + 1)
    have hN : 2 ≤ N := by
      have h1 : 2 ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa [N] using h1
    set m : ℕ := hhlFamily.inputBits n
    have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp only [m, hhlFamily]; positivity
    let D : ℝ := 7620 * (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / 8)
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    have hlb := alphaApproxRank_rectDisc_lb (hhlHardDist N hN) (hhlFamily.fn n) hD_pos hα
      (hhl20_theorem4_dyadic_discrepancy n).2.2 hr
    have heq : 1 / (576 * α * D) =
        (2 : ℝ) ^ ((m : ℝ) / 8) / (4389120 * α * (m : ℝ)) := by
      dsimp only [D]
      have hpow_neg : (2 : ℝ) ^ (-(m : ℝ) / 8) = ((2 : ℝ) ^ ((m : ℝ) / 8))⁻¹ := by
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      rw [hpow_neg]
      have h2m_ne : (2 : ℝ) ^ ((m : ℝ) / 8) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      field_simp [h2m_ne, hα.ne', hm_pos.ne']
      ring
    linarith

end PNP.HHL20SignRankVsDiscrepancyTheorem
