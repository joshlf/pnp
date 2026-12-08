/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SherstovApproxDegreeDualCore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Modular-Weight Fourier Uniformity for Halfspaces

This module formalizes the random modular-weight Fourier uniformity lemmas of Alexander A. Sherstov,
*Optimal Bounds for Sign-Representing the Intersection of Two Halfspaces by Polynomials*
(*Combinatorica* 33(1):73–96, 2013, `doi:10.1007/s00493-013-2759-7`; preliminary version in
*STOC 2010*, pp. 523–532, `doi:10.1145/1806689.1806762`), unconditionally in Lean 4:

1. **Binary Entropy & Binomial Tail (`Section 1`):**
   - Defines binary entropy `binEntropy p = (-p log p - (1 - p) log (1 - p)) / log 2` and proves
     the Chernoff binomial tail `sum_choose_le_two_pow_binEntropy`: for `0 < ε ≤ 1/2` and `k ≤ ε n`,
     `∑_{i ≤ k} choose n i ≤ 2 ^ (binEntropy ε * n)`.

2. **Verified Uniformity Exponent Calibration (`Section 2`):**
   - Formally verifies the parameter choice `ζ = 1/5`, `α = 1/200`, `ε = 2 * α = 1/100`,
     proving `-(1 - 2 * ζ) + binEntropy ε + α < -1 / (3 * Real.log 2)` (numerically
     `-0.51421... < -0.48090...`), so the modular Fourier uniformity failure probability decays as
     `< exp (-n / 3)`.
   - Also proves the explicit threshold witness `alpha_one_hundredth_fails_exponent` showing why
     `α = 1/100` (`ε = 1/50`) violates `-(1 - 2 * ζ) + binEntropy ε + α < -1 / (3 * Real.log 2)`.

3. **Random XOR & Modular-Weight Fourier Uniformity (`Section 3`–`Section 5`):**
   - Random XOR Parseval sparsity and union bound (`randomXor_fourier_uniform`).
   - Inductive modular halving over bit planes `0, ..., k` (`modularPow2_fourier_uniform`).
   - Uniform random integer weights `w : Fin n → ℕ` in `{0, ..., 2^{k+1}-1}` and existence of
     simultaneously Fourier-uniform modular weight vectors (`exists_uniform_modular_weights`).
-/

namespace PNP.TwoHalfspaceModularFourierCore

open scoped BigOperators
open Finset PNP.SherstovApproxDegreeDualCore

/-! ## Section 1: Binary Entropy & Binomial Sum Bound -/

/-- Binary entropy function `H_2(p) = (-p log p - (1 - p) log (1 - p)) / log 2`. -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  (-p * Real.log p - (1 - p) * Real.log (1 - p)) / Real.log 2

/-- Exponential form `2 ^ (H_2(p) * n) = (p ^ (-p) * (1 - p) ^ (-(1 - p))) ^ n` for `p ∈ (0, 1)`. -/
theorem two_rpow_binEntropy_mul {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    (2 : ℝ) ^ (binEntropy p * (n : ℝ)) =
      (p ^ (-p) * (1 - p) ^ (-(1 - p))) ^ n := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hbase : (2 : ℝ) ^ binEntropy p = p ^ (-p) * (1 - p) ^ (-(1 - p)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos h1p, ← Real.exp_add]
    congr 1
    simp only [binEntropy]
    field_simp [hlog2]
    ring
  rw [Real.rpow_mul (by positivity), hbase, Real.rpow_natCast]

/-- Elementary Chernoff binomial sum bound: for `0 < ε ≤ 1/2` and `(k : ℝ) ≤ ε * n`,
`∑ i ∈ range (k + 1), choose n i ≤ 2 ^ (binEntropy ε * n)`. -/
theorem sum_choose_le_two_pow_binEntropy {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (n k : ℕ) (hk : (k : ℝ) ≤ ε * (n : ℝ)) :
    (∑ i ∈ Finset.range (k + 1), (Nat.choose n i : ℝ)) ≤
      (2 : ℝ) ^ (binEntropy ε * (n : ℝ)) := by
  have hε1 : ε < 1 := by linarith
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hbase_pos : 0 < ε ^ (-ε) * (1 - ε) ^ (-(1 - ε)) := by positivity
  rw [two_rpow_binEntropy_mul hε0 hε1 n]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (Nat.choose n i : ℝ) * (ε ^ (ε * (n : ℝ)) * (1 - ε) ^ ((1 - ε) * (n : ℝ))) ≤
        (Nat.choose n i : ℝ) * (ε ^ i * (1 - ε) ^ (n - i)) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hin : i ≤ n := by
      have h1 : (i : ℝ) ≤ ε * (n : ℝ) := le_trans (Nat.cast_le.mpr hik) hk
      have h2 : ε * (n : ℝ) ≤ (1 : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (le_of_lt hε1) (Nat.cast_nonneg n)
      exact Nat.cast_le.mp (le_trans h1 (by linarith))
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hpow : ε ^ (ε * (n : ℝ)) * (1 - ε) ^ ((1 - ε) * (n : ℝ)) ≤
        ε ^ (i : ℝ) * (1 - ε) ^ ((n - i : ℕ) : ℝ) := by
      have hratio : 1 ≤ ((1 - ε) / ε) ^ (ε * (n : ℝ) - (i : ℝ)) := by
        refine Real.one_le_rpow ?_ ?_
        · exact (one_le_div hε0).mpr (by linarith)
        · exact sub_nonneg.mpr (le_trans (Nat.cast_le.mpr hik) hk)
      have hid : ε ^ (ε * (n : ℝ)) * (1 - ε) ^ ((1 - ε) * (n : ℝ)) *
          ((1 - ε) / ε) ^ (ε * (n : ℝ) - (i : ℝ)) =
          ε ^ (i : ℝ) * (1 - ε) ^ ((n - i : ℕ) : ℝ) := by
        rw [Real.div_rpow (le_of_lt h1ε) (le_of_lt hε0)]
        have hcast : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := by
          rw [Nat.cast_sub hin]
        rw [hcast]
        have he1 : ε ^ (ε * (n : ℝ)) / ε ^ (ε * (n : ℝ) - (i : ℝ)) = ε ^ (i : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hε0), ← Real.rpow_add hε0]
          congr 1; ring
        have he2 : (1 - ε) ^ ((1 - ε) * (n : ℝ)) * (1 - ε) ^ (ε * (n : ℝ) - (i : ℝ)) =
            (1 - ε) ^ ((n : ℝ) - (i : ℝ)) := by
          rw [← Real.rpow_add h1ε]
          congr 1; ring
        calc
          ε ^ (ε * (n : ℝ)) * (1 - ε) ^ ((1 - ε) * (n : ℝ)) *
              ((1 - ε) ^ (ε * (n : ℝ) - (i : ℝ)) / ε ^ (ε * (n : ℝ) - (i : ℝ)))
            = (ε ^ (ε * (n : ℝ)) / ε ^ (ε * (n : ℝ) - (i : ℝ))) *
                ((1 - ε) ^ ((1 - ε) * (n : ℝ)) * (1 - ε) ^ (ε * (n : ℝ) - (i : ℝ))) := by ring
          _ = ε ^ (i : ℝ) * (1 - ε) ^ ((n : ℝ) - (i : ℝ)) := by rw [he1, he2]
      calc
        ε ^ (ε * (n : ℝ)) * (1 - ε) ^ ((1 - ε) * (n : ℝ))
          ≤ ε ^ (ε * (n : ℝ)) * (1 - ε) ^ ((1 - ε) * (n : ℝ)) *
              ((1 - ε) / ε) ^ (ε * (n : ℝ) - (i : ℝ)) :=
            le_mul_of_one_le_right (by positivity) hratio
        _ = ε ^ (i : ℝ) * (1 - ε) ^ ((n - i : ℕ) : ℝ) := hid
    simpa [Real.rpow_natCast] using hpow
  have hsum_le : (∑ i ∈ Finset.range (k + 1), (Nat.choose n i : ℝ)) *
      (ε ^ (ε * (n : ℝ)) * (1 - ε) ^ ((1 - ε) * (n : ℝ))) ≤ 1 := by
    rw [Finset.sum_mul]
    calc
      ∑ i ∈ Finset.range (k + 1),
          (Nat.choose n i : ℝ) * (ε ^ (ε * (n : ℝ)) * (1 - ε) ^ ((1 - ε) * (n : ℝ)))
        ≤ ∑ i ∈ Finset.range (k + 1), (Nat.choose n i : ℝ) * (ε ^ i * (1 - ε) ^ (n - i)) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * (ε ^ i * (1 - ε) ^ (n - i)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          exact Finset.range_mono (Nat.succ_le_succ (Nat.cast_le.mp (le_trans hk (by nlinarith))))
      _ = (ε + (1 - ε)) ^ n := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = 1 := by simp
  have hinv_eq : (ε ^ (ε * (n : ℝ)) * (1 - ε) ^ ((1 - ε) * (n : ℝ)))⁻¹ =
      (ε ^ (-ε) * (1 - ε) ^ (-(1 - ε))) ^ n := by
    rw [mul_inv, ← Real.rpow_neg (le_of_lt hε0), ← Real.rpow_neg (le_of_lt h1ε)]
    rw [← Real.rpow_natCast (ε ^ (-ε) * (1 - ε) ^ (-(1 - ε))) n,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (le_of_lt hε0), ← Real.rpow_mul (le_of_lt h1ε)]
    ring_nf
  calc
    ∑ i ∈ Finset.range (k + 1), (Nat.choose n i : ℝ)
      ≤ 1 * (ε ^ (ε * (n : ℝ)) * (1 - ε) ^ ((1 - ε) * (n : ℝ)))⁻¹ := by
        exact (le_mul_inv_iff₀ (by positivity)).mpr hsum_le
    _ = (ε ^ (-ε) * (1 - ε) ^ (-(1 - ε))) ^ n := by rw [one_mul, hinv_eq]

/-! ## Section 2: Verified Exponent Bounds (`ζ = 1/5`, `α = 1/200`, `ε = 2α`) -/

/-- Exact exponent inequality for Sherstov's uniform modular-weight distribution:
with `ζ = 1/5`, `α = 1/200`, and `ε = 2 * α = 1/100`, we have
`-(1 - 2 * ζ) + binEntropy ε + α < -1 / (3 * Real.log 2)`. -/
theorem verified_exponent_lt_neg_inv_three_log2 :
    -(1 - 2 * (1 / 5 : ℝ)) + binEntropy (1 / 100) + (1 / 200 : ℝ) <
      -1 / (3 * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_bound : (100 / 99 : ℝ) ^ 99 < Real.exp 1 := by
    have h1 : (100 / 99 : ℝ) < Real.exp (1 / 99 : ℝ) := by
      have h := Real.add_one_lt_exp (by norm_num : (1 / 99 : ℝ) ≠ 0)
      linarith
    have hpow := pow_lt_pow_left₀ h1 (by positivity) (by norm_num : 99 ≠ 0)
    have hid : (Real.exp (1 / 99 : ℝ)) ^ 99 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith [hid, hpow]
  have hexp_lt : Real.exp 1 < (272 / 100 : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have h2pow_ent : (2 : ℝ) ^ (binEntropy (1 / 100) * 100) < 2 ^ 9 := by
    have hmul := two_rpow_binEntropy_mul (p := (1 / 100 : ℝ)) (by norm_num) (by norm_num) 100
    have h99 : (1 : ℝ) - 1 / 100 = 99 / 100 := by norm_num
    rw [h99] at hmul
    have hsimp : ((1 / 100 : ℝ) ^ (-(1 / 100 : ℝ)) * (99 / 100 : ℝ) ^ (-(99 / 100 : ℝ))) ^ 100 =
        100 * (100 / 99 : ℝ) ^ 99 := by
      rw [mul_pow]
      have ha : ((1 / 100 : ℝ) ^ (-(1 / 100 : ℝ))) ^ (100 : ℕ) = 100 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have hexp : -(1 / 100 : ℝ) * ((100 : ℕ) : ℝ) = -1 := by norm_num
        rw [hexp, Real.rpow_neg_one]
        norm_num
      have hb : ((99 / 100 : ℝ) ^ (-(99 / 100 : ℝ))) ^ (100 : ℕ) = (100 / 99 : ℝ) ^ 99 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have hexp : -(99 / 100 : ℝ) * ((100 : ℕ) : ℝ) = -((99 : ℕ) : ℝ) := by norm_num
        rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
        norm_num
      rw [ha, hb]
    have hcast : ((100 : ℕ) : ℝ) = 100 := by norm_num
    rw [hcast] at hmul
    rw [hmul, hsimp]
    linarith [hexp_bound, hexp_lt]
  have hexp200 : Real.exp 200 < (2 : ℝ) ^ 300 := by
    have hexp4 : Real.exp 1 ^ 4 < (2 : ℝ) ^ 6 := by
      have h4 : Real.exp 1 ^ 4 < (272 / 100 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ hexp_lt (by positivity) (by norm_num)
      linarith [h4, show (272 / 100 : ℝ) ^ 4 < (2 : ℝ) ^ 6 by norm_num]
    have hpow50 : (Real.exp 1 ^ 4) ^ 50 < ((2 : ℝ) ^ 6) ^ 50 :=
      pow_lt_pow_left₀ hexp4 (by positivity) (by norm_num)
    have hlhs : (Real.exp 1 ^ 4) ^ 50 = Real.exp 200 := by
      rw [← pow_mul, ← Real.exp_nat_mul]
      norm_num
    have hrhs : ((2 : ℝ) ^ 6) ^ 50 = (2 : ℝ) ^ 300 := by
      rw [← pow_mul, show (6 * 50 : ℕ) = 300 by norm_num]
    rw [hlhs, hrhs] at hpow50
    exact hpow50
  have hmain : (2 : ℝ) ^ (binEntropy (1 / 100) * 600) * Real.exp 200 < (2 : ℝ) ^ 357 := by
    have hpow6 : ((2 : ℝ) ^ (binEntropy (1 / 100) * 100)) ^ 6 < ((2 : ℝ) ^ 9) ^ 6 :=
      pow_lt_pow_left₀ h2pow_ent (by positivity) (by norm_num)
    have hlhs6 : ((2 : ℝ) ^ (binEntropy (1 / 100) * 100)) ^ 6 =
        (2 : ℝ) ^ (binEntropy (1 / 100) * 600) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [hlhs6] at hpow6
    have hprod := mul_lt_mul' (le_of_lt hpow6) hexp200 (by positivity) (by positivity)
    have hrhs_eq : ((2 : ℝ) ^ 9) ^ 6 * (2 : ℝ) ^ 300 = (2 : ℝ) ^ 354 := by
      rw [← pow_mul, show (9 * 6 : ℕ) = 54 by norm_num, ← pow_add,
        show (54 + 300 : ℕ) = 354 by norm_num]
    have hpow_lt : (2 : ℝ) ^ 354 < (2 : ℝ) ^ 357 :=
      pow_lt_pow_right₀ (by norm_num) (by norm_num)
    rw [hrhs_eq] at hprod
    exact lt_trans hprod hpow_lt
  have hlog := Real.log_lt_log (by positivity) hmain
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_rpow (by norm_num), Real.log_pow] at hlog
  have hclean : (binEntropy (1 / 100) * 600) * Real.log 2 + 200 < 357 * Real.log 2 := by
    linarith [hlog]
  rw [lt_div_iff₀ (by positivity)]
  linarith [hclean]

/-- Strict failure witness for `α = 1/100` (`ε = 2 * α = 1/50`, `ζ = 1/5`):
`-(1 - 2 * ζ) + binEntropy (1/50) + (1/100) > -1 / (3 * Real.log 2)`
(numerically `-0.44856... > -0.48090...`), explaining why `α = 1/100` does not achieve the `e^{-n/3}`
bound needed downstream. -/
theorem alpha_one_hundredth_fails_exponent :
    -1 / (3 * Real.log 2) <
      -(1 - 2 * (1 / 5 : ℝ)) + binEntropy (1 / 50) + (1 / 100 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_inv : (49 / 50 : ℝ) < Real.exp (-1 / 50 : ℝ) := by
    have h := Real.add_one_lt_exp (by norm_num : (-1 / 50 : ℝ) ≠ 0)
    linarith
  have hexp50 : Real.exp (1 / 50 : ℝ) < 50 / 49 := by
    have hid : Real.exp (1 / 50 : ℝ) = (Real.exp (-1 / 50 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; norm_num
    rw [hid]
    exact (inv_lt_iff_one_lt_mul₀ (by positivity)).mpr (by nlinarith)
  have h49pow : Real.exp (49 / 50 : ℝ) < (50 / 49 : ℝ) ^ 49 := by
    have h1 : Real.exp (1 / 50 : ℝ) < 50 / 49 := hexp50
    have hpow := pow_lt_pow_left₀ h1 (by positivity) (by norm_num : 49 ≠ 0)
    have hid : (Real.exp (1 / 50 : ℝ)) ^ 49 = Real.exp (49 / 50 : ℝ) := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hexp_gt : (2718 / 1000 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have h50_49 : Real.exp 1 * (49 / 50 : ℝ) < (50 / 49 : ℝ) ^ 49 := by
    have hsplit : Real.exp 1 * (49 / 50 : ℝ) < Real.exp 1 * Real.exp (-1 / 50 : ℝ) :=
      mul_lt_mul_of_pos_left hexp_inv (Real.exp_pos 1)
    have hid : Real.exp 1 * Real.exp (-1 / 50 : ℝ) = Real.exp (49 / 50 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    linarith
  have h2pow_ent : (2 : ℝ) ^ 7 < (2 : ℝ) ^ (binEntropy (1 / 50) * 50) := by
    have hmul := two_rpow_binEntropy_mul (p := (1 / 50 : ℝ)) (by norm_num) (by norm_num) 50
    have h49eq : (1 : ℝ) - 1 / 50 = 49 / 50 := by norm_num
    rw [h49eq] at hmul
    have hsimp : ((1 / 50 : ℝ) ^ (-(1 / 50 : ℝ)) * (49 / 50 : ℝ) ^ (-(49 / 50 : ℝ))) ^ 50 =
        50 * (50 / 49 : ℝ) ^ 49 := by
      rw [mul_pow]
      have ha : ((1 / 50 : ℝ) ^ (-(1 / 50 : ℝ))) ^ (50 : ℕ) = 50 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have hexp : -(1 / 50 : ℝ) * ((50 : ℕ) : ℝ) = -1 := by norm_num
        rw [hexp, Real.rpow_neg_one]
        norm_num
      have hb : ((49 / 50 : ℝ) ^ (-(49 / 50 : ℝ))) ^ (50 : ℕ) = (50 / 49 : ℝ) ^ 49 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have hexp : -(49 / 50 : ℝ) * ((50 : ℕ) : ℝ) = -((49 : ℕ) : ℝ) := by norm_num
        rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
        norm_num
      rw [ha, hb]
    have hcast : ((50 : ℕ) : ℝ) = 50 := by norm_num
    rw [hcast] at hmul
    rw [hmul, hsimp]
    nlinarith [h50_49, hexp_gt]
  have hexp100 : (2 : ℝ) ^ 142 < Real.exp 100 := by
    have hexp7 : (2 : ℝ) ^ 10 < Real.exp 1 ^ 7 := by
      have h7 : (2718 / 1000 : ℝ) ^ 7 < Real.exp 1 ^ 7 :=
        pow_lt_pow_left₀ hexp_gt (by positivity) (by norm_num)
      linarith [h7, show (2 : ℝ) ^ 10 < (2718 / 1000 : ℝ) ^ 7 by norm_num]
    have hpow14 : ((2 : ℝ) ^ 10) ^ 14 < (Real.exp 1 ^ 7) ^ 14 :=
      pow_lt_pow_left₀ hexp7 (by positivity) (by norm_num)
    have hexp2 : (2 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by
      have h2 : (2718 / 1000 : ℝ) ^ 2 < Real.exp 1 ^ 2 :=
        pow_lt_pow_left₀ hexp_gt (by positivity) (by norm_num)
      linarith [h2, show (2 : ℝ) ^ 2 < (2718 / 1000 : ℝ) ^ 2 by norm_num]
    have hprod := mul_lt_mul' (le_of_lt hpow14) hexp2 (by positivity) (by positivity)
    have hid : (Real.exp 1 ^ 7) ^ 14 * Real.exp 1 ^ 2 = Real.exp 100 := by
      rw [← pow_mul, ← pow_add, ← Real.exp_nat_mul]
      norm_num
    have hpow_eq : ((2 : ℝ) ^ 10) ^ 14 * (2 : ℝ) ^ 2 = (2 : ℝ) ^ 142 := by ring
    linarith [hprod, hid, hpow_eq]
  have hmain : (2 : ℝ) ^ 177 < (2 : ℝ) ^ (binEntropy (1 / 50) * 300) * Real.exp 100 := by
    have hpow6 : ((2 : ℝ) ^ 7) ^ 6 < ((2 : ℝ) ^ (binEntropy (1 / 50) * 50)) ^ 6 :=
      pow_lt_pow_left₀ h2pow_ent (by positivity) (by norm_num)
    have hrhs6 : ((2 : ℝ) ^ (binEntropy (1 / 50) * 50)) ^ 6 =
        (2 : ℝ) ^ (binEntropy (1 / 50) * 300) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [hrhs6] at hpow6
    have hprod := mul_lt_mul' (le_of_lt hpow6) hexp100 (by positivity) (by positivity)
    have hlhs_eq : ((2 : ℝ) ^ 7) ^ 6 * (2 : ℝ) ^ 142 = (2 : ℝ) ^ 184 := by ring
    have hpow_lt : (2 : ℝ) ^ 177 < (2 : ℝ) ^ 184 :=
      pow_lt_pow_right₀ (by norm_num) (by norm_num)
    linarith [hprod, hlhs_eq, hpow_lt]
  have hlog := Real.log_lt_log (by positivity) hmain
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_rpow (by norm_num), Real.log_pow] at hlog
  have hclean : 177 * Real.log 2 < (binEntropy (1 / 50) * 300) * Real.log 2 + 100 := by
    linarith [hlog]
  rw [div_lt_iff₀ (by positivity)]
  linarith [hclean]

/-! ## Section 3: Random XOR Lemma (*Combinatorica* '13, Theorem 3.1) -/

/-- Boolean-to-`{0, 1}` real indicator: `true ↦ 1`, `false ↦ 0`. -/
def bool01 (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Parity predicate on `S ⊆ Fin n` evaluated at `x : Fin n → Bool`. -/
def parityBool {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : Bool :=
  decide (Odd (S.filter (fun i => x i = true)).card)

/-- `sgn (parityBool S x)` equals the Walsh character `walshChi S x`. -/
theorem sgn_parityBool_eq_walshChi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    sgn (parityBool S x) = walshChi S x := by
  classical
  have hsplit : walshChi S x =
      (∏ i ∈ S.filter (fun i => x i = true), sgn (x i)) *
        (∏ i ∈ S.filter (fun i => x i ≠ true), sgn (x i)) := by
    rw [walshChi, ← Finset.prod_filter_mul_prod_filter_not S (fun i => x i = true)]
  have h1 : (∏ i ∈ S.filter (fun i => x i = true), sgn (x i)) =
      (-1 : ℝ) ^ (S.filter (fun i => x i = true)).card := by
    calc
      (∏ i ∈ S.filter (fun i => x i = true), sgn (x i))
        = ∏ _i ∈ S.filter (fun i => x i = true), (-1 : ℝ) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hxi : x i = true := (Finset.mem_filter.mp hi).2
            simp [sgn, hxi]
      _ = (-1 : ℝ) ^ (S.filter (fun i => x i = true)).card := Finset.prod_const _
  have h2 : (∏ i ∈ S.filter (fun i => x i ≠ true), sgn (x i)) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hxi : x i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
    simp [sgn, hxi]
  rw [hsplit, h1, h2, mul_one, parityBool]
  by_cases hodd : Odd (S.filter (fun i => x i = true)).card
  · simp [sgn, hodd, hodd.neg_one_pow]
  · have heven : Even (S.filter (fun i => x i = true)).card := Nat.not_odd_iff_even.mp hodd
    simp [sgn, hodd, heven.neg_one_pow]

/-- Random-XOR masked conjunction `F_S(x) = f(x) ∧ (g(x) ⊕ parity_S(x))`. -/
def randomXorFn {n : ℕ} (f g : (Fin n → Bool) → Bool) (S : Finset (Fin n))
    (x : Fin n → Bool) : Bool :=
  f x && xor (g x) (parityBool S x)

/-- Exact indicator expansion `F_S(x) = (1/2) f(x) + χ_S(x) (f(x) g(x) - (1/2) f(x))`. -/
theorem bool01_randomXorFn_eq {n : ℕ} (f g : (Fin n → Bool) → Bool) (S : Finset (Fin n))
    (x : Fin n → Bool) :
    bool01 (randomXorFn f g S x) =
      (1 / 2 : ℝ) * bool01 (f x) +
        walshChi S x * (bool01 (f x) * bool01 (g x) - (1 / 2 : ℝ) * bool01 (f x)) := by
  rw [← sgn_parityBool_eq_walshChi]
  cases hf : f x <;> cases hg : g x <;> cases hp : parityBool S x <;>
    simp [randomXorFn, bool01, sgn, hf, hg, hp] <;> norm_num

/-- Exact Fourier shift identity: `|(F_S)̂(T) - (1/2) f̂(T)| = |φ̂(S △ T)|` where
`φ(x) = f(x) g(x) - (1/2) f(x)`. -/
theorem abs_fourierCoeff_randomXorFn_sub {n : ℕ} (f g : (Fin n → Bool) → Bool)
    (S T : Finset (Fin n)) :
    |fourierCoeff (fun x => bool01 (randomXorFn f g S x)) T -
        (1 / 2 : ℝ) * fourierCoeff (fun x => bool01 (f x)) T| =
      |fourierCoeff (fun x => bool01 (f x) * bool01 (g x) - (1 / 2 : ℝ) * bool01 (f x))
        (symmDiff S T)| := by
  have hid : fourierCoeff (fun x => bool01 (randomXorFn f g S x)) T -
      (1 / 2 : ℝ) * fourierCoeff (fun x => bool01 (f x)) T =
      fourierCoeff (fun x => bool01 (f x) * bool01 (g x) - (1 / 2 : ℝ) * bool01 (f x))
        (symmDiff S T) := by
    simp only [fourierCoeff]
    have hsum : (∑ x : Fin n → Bool, bool01 (randomXorFn f g S x) * walshChi T x) -
        (1 / 2 : ℝ) * (∑ x : Fin n → Bool, bool01 (f x) * walshChi T x) =
        ∑ x : Fin n → Bool,
          (bool01 (f x) * bool01 (g x) - (1 / 2 : ℝ) * bool01 (f x)) *
            walshChi (symmDiff S T) x := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [bool01_randomXorFn_eq, ← walshChi_mul_walshChi]
      ring
    calc
      ((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ x, bool01 (randomXorFn f g S x) * walshChi T x -
          (1 / 2 : ℝ) * (((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ x, bool01 (f x) * walshChi T x)
        = ((2 ^ n : ℕ) : ℝ)⁻¹ * ((∑ x, bool01 (randomXorFn f g S x) * walshChi T x) -
            (1 / 2 : ℝ) * ∑ x, bool01 (f x) * walshChi T x) := by ring
      _ = ((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ x,
            (bool01 (f x) * bool01 (g x) - (1 / 2 : ℝ) * bool01 (f x)) *
              walshChi (symmDiff S T) x := by rw [hsum]
  rw [hid]

/-- Cardinality of all subsets of `Fin n` of size at most `k`. -/
theorem card_filter_card_le (n k : ℕ) :
    (Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ k)).card =
      ∑ i ∈ Finset.range (k + 1), Nat.choose n i := by
  have hfib : (Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ k)).card =
      ∑ i ∈ Finset.range (k + 1),
        ((Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ k)).filter
          (fun T => T.card = i)).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro T hT
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hT).2)
  rw [hfib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have heq : (Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ k)).filter
      (fun T => T.card = i) =
      (Finset.univ : Finset (Fin n)).powersetCard i := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hik, h⟩⟩
  rw [heq, Finset.card_powersetCard, Finset.card_fin]

/-- Count of large Fourier coefficients of `φ(x) = f(x) g(x) - (1/2) f(x)`: at most `4^(ζ n)` sets
`R` satisfy `2^(-ζ n - 1) ≤ |φ̂(R)|`. -/
theorem card_large_xor_residual_le {n : ℕ} (f g : (Fin n → Bool) → Bool) (ζ : ℝ) :
    ((Finset.univ.filter (fun R : Finset (Fin n) =>
      (2 : ℝ) ^ (-ζ * (n : ℝ) - 1) ≤
        |fourierCoeff (fun x => bool01 (f x) * bool01 (g x) - (1 / 2 : ℝ) * bool01 (f x)) R|)).card :
      ℝ) ≤ (4 : ℝ) ^ (ζ * (n : ℝ)) := by
  let φ : (Fin n → Bool) → ℝ := fun x =>
    bool01 (f x) * bool01 (g x) - (1 / 2 : ℝ) * bool01 (f x)
  let badR : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun R => (2 : ℝ) ^ (-ζ * (n : ℝ) - 1) ≤ |fourierCoeff φ R|)
  have hparseval : ∑ R : Finset (Fin n), fourierCoeff φ R ^ 2 ≤ (1 / 4 : ℝ) := by
    rw [← parseval_identity φ]
    have hpt : ∀ x : Fin n → Bool, φ x ^ 2 ≤ (1 / 4 : ℝ) := by
      intro x
      dsimp only [φ]
      cases f x <;> cases g x <;> norm_num [bool01]
    calc
      ((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ x : Fin n → Bool, φ x ^ 2
        ≤ ((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ _x : Fin n → Bool, (1 / 4 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum fun x _ => hpt x
      _ = 1 / 4 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi,
              Fintype.card_bool, Finset.prod_const, Finset.card_fin]
            have hpos : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
            rw [nsmul_eq_mul]
            push_cast
            field_simp [hpos]
  have hterm : ∀ R ∈ badR, ((2 : ℝ) ^ (-ζ * (n : ℝ) - 1)) ^ 2 ≤ fourierCoeff φ R ^ 2 := by
    intro R hR
    have hle := (Finset.mem_filter.mp hR).2
    simpa [sq_abs] using pow_le_pow_left₀ (by positivity) hle 2
  have hsum : (badR.card : ℝ) * ((2 : ℝ) ^ (-ζ * (n : ℝ) - 1)) ^ 2 ≤ 1 / 4 := by
    calc
      (badR.card : ℝ) * ((2 : ℝ) ^ (-ζ * (n : ℝ) - 1)) ^ 2
        = ∑ _R ∈ badR, ((2 : ℝ) ^ (-ζ * (n : ℝ) - 1)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ R ∈ badR, fourierCoeff φ R ^ 2 := Finset.sum_le_sum hterm
      _ ≤ ∑ R : Finset (Fin n), fourierCoeff φ R ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ 1 / 4 := hparseval
  have hthresh : ((2 : ℝ) ^ (-ζ * (n : ℝ) - 1)) ^ 2 = (1 / 4 : ℝ) * ((4 : ℝ) ^ (ζ * (n : ℝ)))⁻¹ := by
    have h4 : (4 : ℝ) ^ (ζ * (n : ℝ)) = (2 : ℝ) ^ (2 * (ζ * (n : ℝ))) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    rw [h4, ← Real.rpow_neg (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-ζ * (n : ℝ) - 1)) 2, ← Real.rpow_mul (by norm_num)]
    have h14 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by norm_num)]
      norm_num
    rw [h14, ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  rw [hthresh] at hsum
  have hpos4 : 0 < (4 : ℝ) ^ (ζ * (n : ℝ)) := by positivity
  calc
    (badR.card : ℝ) = (badR.card : ℝ) * ((1 / 4 : ℝ) * ((4 : ℝ) ^ (ζ * (n : ℝ)))⁻¹) *
        (4 * (4 : ℝ) ^ (ζ * (n : ℝ))) := by field_simp
    _ ≤ (1 / 4 : ℝ) * (4 * (4 : ℝ) ^ (ζ * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = (4 : ℝ) ^ (ζ * (n : ℝ)) := by ring

/-- **Random XOR Fourier Uniformity (*Combinatorica* '13, Theorem 3.1):**
Over uniformly random `S : Finset (Fin n)`, the number of bad `S` for which some `T` with
`|T| ≤ k` violates `|(F_S)̂(T) - (1/2) f̂(T)| ≤ 2^(-ζ n - 1)` is at most
`4^(ζ n) * ∑_{i ≤ k} choose n i`. When `k ≤ ε n` (`0 < ε ≤ 1/2`), this count is at most
`2^(binEntropy ε * n + 2 * ζ * n)`. -/
theorem randomXor_badCount_le {n k : ℕ} (f g : (Fin n → Bool) → Bool) (ζ : ℝ) :
    ((Finset.univ.filter (fun S : Finset (Fin n) =>
      ∃ T : Finset (Fin n), T.card ≤ k ∧
        (2 : ℝ) ^ (-ζ * (n : ℝ) - 1) <
          |fourierCoeff (fun x => bool01 (randomXorFn f g S x)) T -
            (1 / 2 : ℝ) * fourierCoeff (fun x => bool01 (f x)) T|)).card : ℝ) ≤
      (4 : ℝ) ^ (ζ * (n : ℝ)) * ∑ i ∈ Finset.range (k + 1), (Nat.choose n i : ℝ) := by
  let φ : (Fin n → Bool) → ℝ := fun x =>
    bool01 (f x) * bool01 (g x) - (1 / 2 : ℝ) * bool01 (f x)
  let badR : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun R => (2 : ℝ) ^ (-ζ * (n : ℝ) - 1) ≤ |fourierCoeff φ R|)
  let ballT : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun T => T.card ≤ k)
  let badS : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun S => ∃ T : Finset (Fin n), T.card ≤ k ∧
      (2 : ℝ) ^ (-ζ * (n : ℝ) - 1) <
        |fourierCoeff (fun x => bool01 (randomXorFn f g S x)) T -
          (1 / 2 : ℝ) * fourierCoeff (fun x => bool01 (f x)) T|)
  have hsub : badS ⊆ (badR ×ˢ ballT).image (fun p => symmDiff p.1 p.2) := by
    intro S hS
    obtain ⟨T, hTk, hgt⟩ := (Finset.mem_filter.mp hS).2
    rw [abs_fourierCoeff_randomXorFn_sub] at hgt
    refine Finset.mem_image.mpr ⟨(symmDiff S T, T), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hgt⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTk⟩
    · ext i; by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp [symmDiff, hiS, hiT]
  have hcard : badS.card ≤ badR.card * ballT.card := by
    calc
      badS.card ≤ ((badR ×ˢ ballT).image (fun p => symmDiff p.1 p.2)).card :=
        Finset.card_le_card hsub
      _ ≤ (badR ×ˢ ballT).card := Finset.card_image_le
      _ = badR.card * ballT.card := Finset.card_product badR ballT
  have hcast : (badS.card : ℝ) ≤ (badR.card : ℝ) * (ballT.card : ℝ) := by
    exact_mod_cast hcard
  have hTcard : (ballT.card : ℝ) = ∑ i ∈ Finset.range (k + 1), (Nat.choose n i : ℝ) := by
    dsimp only [ballT]
    rw [card_filter_card_le]
    push_cast
    rfl
  calc
    (badS.card : ℝ) ≤ (badR.card : ℝ) * (ballT.card : ℝ) := hcast
    _ ≤ (4 : ℝ) ^ (ζ * (n : ℝ)) * (ballT.card : ℝ) :=
        mul_le_mul_of_nonneg_right (card_large_xor_residual_le f g ζ) (Nat.cast_nonneg _)
    _ = (4 : ℝ) ^ (ζ * (n : ℝ)) * ∑ i ∈ Finset.range (k + 1), (Nat.choose n i : ℝ) := by
        rw [hTcard]

/-! ## Section 4: Inductive Modular Halving (*Combinatorica* '13, Theorem 3.2) -/

/-- Weighted bit-plane sum `∑_{i=0}^k 2^i ∑_{j ∈ S_i} x_j`. -/
def bitSetSum {n k : ℕ} (S : Fin (k + 1) → Finset (Fin n)) (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin (k + 1), 2 ^ (i : ℕ) * ((S i).filter (fun j => x j = true)).card

/-- Congruence indicator `modPow2Fn S s x = true` iff `bitSetSum S x ≡ s (mod 2^(k+1))`. -/
def modPow2Fn {n k : ℕ} (S : Fin (k + 1) → Finset (Fin n)) (s : ℤ)
    (x : Fin n → Bool) : Bool :=
  decide ((bitSetSum S x : ℤ) ≡ s [ZMOD (2 ^ (k + 1) : ℤ)])

/-- Splitting off the top bit plane turns `modPow2Fn` into `randomXorFn`. -/
theorem modPow2Fn_succ_eq_randomXor {n k : ℕ} (S : Fin (k + 1) → Finset (Fin n))
    (S_top : Finset (Fin n)) (s : ℤ) (x : Fin n → Bool) :
    modPow2Fn (Fin.snoc S S_top) s x =
      randomXorFn (modPow2Fn S s)
        (fun y => !(decide (Odd (((bitSetSum S y : ℤ) - s) / (2 ^ (k + 1) : ℤ)))))
        S_top x := by
  have hsum_split : bitSetSum (Fin.snoc S S_top) x =
      bitSetSum S x + 2 ^ (k + 1) * (S_top.filter (fun j => x j = true)).card := by
    simp only [bitSetSum]
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  have hdiv : ∀ a b : ℤ, a ≡ s [ZMOD (2 ^ (k + 1) : ℤ)] →
      (a + (2 ^ (k + 1) : ℤ) * b ≡ s [ZMOD (2 ^ (k + 2) : ℤ)] ↔
        (xor (!(decide (Odd ((a - s) / (2 ^ (k + 1) : ℤ)))))
          (decide (Odd b.natAbs)) = true)) := by
    intro a b ha
    have hpow_pos : (0 : ℤ) < 2 ^ (k + 1) := by positivity
    have hdvd : (2 ^ (k + 1) : ℤ) ∣ a - s := (Int.modEq_iff_dvd.mp ha.symm)
    obtain ⟨q, hq⟩ := hdvd
    have hq_eq : (a - s) / (2 ^ (k + 1) : ℤ) = q := by
      rw [hq, Int.mul_ediv_cancel_left _ (ne_of_gt hpow_pos)]
    have hmod_iff : a + (2 ^ (k + 1) : ℤ) * b ≡ s [ZMOD (2 ^ (k + 2) : ℤ)] ↔
        (2 : ℤ) ∣ q + b := by
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
      have hdiff : (a + (2 ^ (k + 1) : ℤ) * b) - s = (2 ^ (k + 1) : ℤ) * (q + b) := by
        linarith [hq]
      rw [hdiff, show (2 ^ (k + 2) : ℤ) = (2 ^ (k + 1) : ℤ) * 2 by ring,
        ← Int.dvd_iff_emod_eq_zero, mul_dvd_mul_iff_left (ne_of_gt hpow_pos)]
    rw [hmod_iff, hq_eq]
    have hb_eq : Odd b.natAbs ↔ ¬ (2 : ℤ) ∣ b := by
      rw [Int.natAbs_odd]
      constructor
      · intro hodd hd
        obtain ⟨c, hc⟩ := hd
        obtain ⟨d, hd2⟩ := hodd
        omega
      · intro hnd
        exact Int.not_even_iff_odd.mp (fun hev => hnd (even_iff_two_dvd.mp hev))
    have hq_odd : Odd q ↔ ¬ (2 : ℤ) ∣ q :=
      ⟨fun ⟨d, hd⟩ ⟨c, hc⟩ => by omega,
       fun hnd => Int.not_even_iff_odd.mp (fun hev => hnd (even_iff_two_dvd.mp hev))⟩
    by_cases h2q : (2 : ℤ) ∣ q <;> by_cases h2b : (2 : ℤ) ∣ b
    · have h1 : ¬ Odd q := fun ho => hq_odd.mp ho h2q
      have h2 : ¬ Odd b.natAbs := fun ho => hb_eq.mp ho h2b
      simp [h1, h2, dvd_add h2q h2b]
    · have h1 : ¬ Odd q := fun ho => hq_odd.mp ho h2q
      have h2 : Odd b.natAbs := hb_eq.mpr h2b
      have hnd : ¬ (2 : ℤ) ∣ q + b := fun h => h2b ((Int.dvd_add_right h2q).mp h)
      simp [h1, h2, hnd]
    · have h1 : Odd q := hq_odd.mpr h2q
      have h2 : ¬ Odd b.natAbs := fun ho => hb_eq.mp ho h2b
      have hnd : ¬ (2 : ℤ) ∣ q + b := fun h => h2q ((Int.dvd_add_left h2b).mp h)
      simp [h1, h2, hnd]
    · have h1 : Odd q := hq_odd.mpr h2q
      have h2 : Odd b.natAbs := hb_eq.mpr h2b
      obtain ⟨c, hc⟩ := Int.not_even_iff_odd.mp (fun hev => h2q (even_iff_two_dvd.mp hev))
      obtain ⟨d, hd⟩ := Int.not_even_iff_odd.mp (fun hev => h2b (even_iff_two_dvd.mp hev))
      have hdvd : (2 : ℤ) ∣ q + b := ⟨c + d + 1, by omega⟩
      simp [h1, h2, hdvd]
  by_cases hbase : (bitSetSum S x : ℤ) ≡ s [ZMOD (2 ^ (k + 1) : ℤ)]
  · have hm1 : modPow2Fn S s x = true := decide_eq_true hbase
    have hsplit_z : (bitSetSum (Fin.snoc S S_top) x : ℤ) =
        (bitSetSum S x : ℤ) +
          (2 ^ (k + 1) : ℤ) * ((S_top.filter (fun j => x j = true)).card : ℤ) := by
      exact_mod_cast hsum_split
    have hmain := hdiv (bitSetSum S x : ℤ) ((S_top.filter (fun j => x j = true)).card : ℤ) hbase
    dsimp only [randomXorFn]
    rw [hm1, Bool.true_and]
    simp only [modPow2Fn, parityBool, hsplit_z]
    by_cases htop : (bitSetSum S x : ℤ) +
        (2 ^ (k + 1) : ℤ) * ((S_top.filter (fun j => x j = true)).card : ℤ) ≡
        s [ZMOD (2 ^ (k + 2) : ℤ)]
    · have hxr := hmain.mp htop
      rw [decide_eq_true htop]
      symm
      simpa [Int.natAbs_natCast] using hxr
    · have hxr : ¬ (xor (!(decide (Odd (((bitSetSum S x : ℤ) - s) / (2 ^ (k + 1) : ℤ)))))
          (decide (Odd ((S_top.filter (fun j => x j = true)).card))) = true) := by
        intro h
        exact htop (hmain.mpr (by simpa [Int.natAbs_natCast] using h))
      rw [decide_eq_false htop]
      symm
      exact Bool.eq_false_iff.mpr hxr
  · have hm1 : modPow2Fn S s x = false := decide_eq_false hbase
    have hnot : ¬ ((bitSetSum (Fin.snoc S S_top) x : ℤ) ≡ s [ZMOD (2 ^ (k + 2) : ℤ)]) := by
      intro hmod
      apply hbase
      have hsplit_z : (bitSetSum (Fin.snoc S S_top) x : ℤ) =
          (bitSetSum S x : ℤ) +
            (2 ^ (k + 1) : ℤ) * ((S_top.filter (fun j => x j = true)).card : ℤ) := by
        exact_mod_cast hsum_split
      have hdvd2 : (2 ^ (k + 2) : ℤ) ∣ (bitSetSum (Fin.snoc S S_top) x : ℤ) - s :=
        Int.modEq_iff_dvd.mp hmod.symm
      have hdvd1 : (2 ^ (k + 1) : ℤ) ∣ (bitSetSum (Fin.snoc S S_top) x : ℤ) - s :=
        dvd_trans ⟨2, by ring⟩ hdvd2
      rw [hsplit_z] at hdvd1
      have hsub : (bitSetSum S x : ℤ) - s =
          ((bitSetSum S x : ℤ) +
            (2 ^ (k + 1) : ℤ) * ((S_top.filter (fun j => x j = true)).card : ℤ) - s) -
            (2 ^ (k + 1) : ℤ) * ((S_top.filter (fun j => x j = true)).card : ℤ) := by
        ring
      exact (Int.modEq_iff_dvd.mpr (by rw [hsub]; exact dvd_sub hdvd1 ⟨_, by ring⟩)).symm
    dsimp only [randomXorFn]
    rw [hm1, Bool.false_and]
    simp only [modPow2Fn, hnot, decide_false]

/-- Base case `k = 0`: `modPow2Fn` has `1/2` constant coefficient and `(-1)^s / 2 * χ_{S_0}`. -/
theorem bool01_modPow2Fn_zero {n : ℕ} (S : Fin 1 → Finset (Fin n)) (s : ℤ) (x : Fin n → Bool) :
    bool01 (modPow2Fn S s x) =
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * (if (2 : ℤ) ∣ s then 1 else -1) * walshChi (S 0) x := by
  have hsum : bitSetSum S x = ((S 0).filter (fun j => x j = true)).card := by
    simp [bitSetSum]
  rw [← sgn_parityBool_eq_walshChi]
  have heq : modPow2Fn S s x =
      if (2 : ℤ) ∣ s then !(parityBool (S 0) x) else parityBool (S 0) x := by
    simp only [modPow2Fn, hsum, parityBool]
    have hiff : (((S 0).filter (fun j => x j = true)).card : ℤ) ≡ s [ZMOD 2] ↔
        if (2 : ℤ) ∣ s then ¬ Odd ((S 0).filter (fun j => x j = true)).card
        else Odd ((S 0).filter (fun j => x j = true)).card := by
      let c := ((S 0).filter (fun j => x j = true)).card
      change (c : ℤ) ≡ s [ZMOD 2] ↔ if (2 : ℤ) ∣ s then ¬ Odd c else Odd c
      by_cases hs : (2 : ℤ) ∣ s
      · simp only [hs, ↓reduceIte]
        rw [Int.ModEq, Int.emod_eq_zero_of_dvd hs]
        rcases Nat.even_or_odd c with ⟨m, hm⟩ | ⟨m, hm⟩
        · constructor
          · intro; simp [hm]
          · intro; omega
        · constructor
          · intro; omega
          · intro h; exfalso; apply h; exact ⟨m, by omega⟩
      · simp only [hs, ↓reduceIte]
        have hs1 : s % 2 = 1 := by omega
        rw [Int.ModEq, hs1]
        rcases Nat.even_or_odd c with ⟨m, hm⟩ | ⟨m, hm⟩
        · constructor
          · intro; omega
          · intro h; exfalso; rcases h with ⟨t, ht⟩; omega
        · constructor
          · intro; exact ⟨m, by omega⟩
          · intro; omega
    by_cases hs : (2 : ℤ) ∣ s <;> by_cases hodd : Odd ((S 0).filter (fun j => x j = true)).card <;>
      simp_all
  rw [heq]
  by_cases hs : (2 : ℤ) ∣ s <;> cases hp : parityBool (S 0) x <;>
    simp [hs, bool01, sgn] <;> norm_num

/-- **Inductive Modular Fourier Uniformity (*Combinatorica* '13, Theorem 3.2):**
Over uniformly random `S : Fin (k + 1) → Finset (Fin n)`, for any fixed `s : ℤ`, `ζ > 0`, and
degree cap `d`, the count of tuples `S` failing `∀ |T| ≤ d, |f̂_S(T) - δ_{T,∅} / 2^(k+1)| ≤ 2^(-ζ n)`
is at most `(k + 1) * (2 ^ n) ^ k * 4 ^ (ζ n) * ∑_{i ≤ d} choose n i`. -/
theorem modularPow2_badCount_le {n : ℕ} (k d : ℕ) (s : ℤ) (ζ : ℝ) (hζ : 0 ≤ ζ) :
    ((Finset.univ.filter (fun S : Fin (k + 1) → Finset (Fin n) =>
      ∃ T : Finset (Fin n), T.card ≤ d ∧
        (2 : ℝ) ^ (-ζ * (n : ℝ)) <
          |fourierCoeff (fun x => bool01 (modPow2Fn S s x)) T -
            (if T = ∅ then ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ else 0)|)).card : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ k *
        ((4 : ℝ) ^ (ζ * (n : ℝ)) * ∑ i ∈ Finset.range (d + 1), (Nat.choose n i : ℝ)) := by
  induction k with
  | zero =>
    let bad0 : Finset (Fin 1 → Finset (Fin n)) :=
      Finset.univ.filter (fun S => ∃ T : Finset (Fin n), T.card ≤ d ∧
        (2 : ℝ) ^ (-ζ * (n : ℝ)) <
          |fourierCoeff (fun x => bool01 (modPow2Fn S s x)) T -
            (if T = ∅ then ((2 ^ 1 : ℕ) : ℝ)⁻¹ else 0)|)
    let ballD : Finset (Finset (Fin n)) := Finset.univ.filter (fun T => T.card ≤ d)
    have hsub : bad0 ⊆ ballD.image (fun T _ => T) := by
      intro S hS
      obtain ⟨T, hTd, hgt⟩ := (Finset.mem_filter.mp hS).2
      have hS0_le : (S 0).card ≤ d := by
        by_contra hlt
        push Not at hlt
        have hne : S 0 ≠ T := by intro h; rw [h] at hlt; omega
        have hne_empty : S 0 ≠ ∅ := by intro h; rw [h] at hlt; simp at hlt
        have hfc : fourierCoeff (fun x => bool01 (modPow2Fn S s x)) T =
            if T = ∅ then ((2 ^ 1 : ℕ) : ℝ)⁻¹ else 0 := by
          have heq : (fun x => bool01 (modPow2Fn S s x)) =
              (fun _ => (1 / 2 : ℝ)) +
                ((1 / 2 : ℝ) * (if (2 : ℤ) ∣ s then 1 else -1)) • walshChi (S 0) := by
            ext x
            simp only [bool01_modPow2Fn_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [heq, fourierCoeff_add, fourierCoeff_smul, fourierCoeff_walshChi]
          have hc : fourierCoeff (fun _ => (1 / 2 : ℝ)) T =
              fourierCoeff ((1 / 2 : ℝ) • walshChi ∅) T := by
            congr 1; ext x; simp
          rw [hc, fourierCoeff_smul, fourierCoeff_walshChi]
          simp only [hne, ite_false, mul_zero, add_zero]
          by_cases hT : T = ∅
          · subst hT; norm_num
          · have hTe : ¬ (∅ = T) := Ne.symm hT
            simp [hT, hTe]
        rw [hfc, sub_self, abs_zero] at hgt
        exact not_lt_of_ge (by positivity) hgt
      refine Finset.mem_image.mpr ⟨S 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS0_le⟩, ?_⟩
      ext i; fin_cases i; rfl
    have hcard : (bad0.card : ℝ) ≤ (ballD.card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hball : (ballD.card : ℝ) = ∑ i ∈ Finset.range (d + 1), (Nat.choose n i : ℝ) := by
      dsimp only [ballD]; rw [card_filter_card_le]; push_cast; rfl
    have h4ge : (1 : ℝ) ≤ (4 : ℝ) ^ (ζ * (n : ℝ)) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg hζ (Nat.cast_nonneg n))
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (d + 1), (Nat.choose n i : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    calc
      (bad0.card : ℝ) ≤ (ballD.card : ℝ) := hcard
      _ = 1 * ∑ i ∈ Finset.range (d + 1), (Nat.choose n i : ℝ) := by rw [one_mul, hball]
      _ ≤ (4 : ℝ) ^ (ζ * (n : ℝ)) * ∑ i ∈ Finset.range (d + 1), (Nat.choose n i : ℝ) :=
          mul_le_mul_of_nonneg_right h4ge hsum_nn
      _ = ((0 + 1 : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ 0 *
            ((4 : ℝ) ^ (ζ * (n : ℝ)) * ∑ i ∈ Finset.range (d + 1), (Nat.choose n i : ℝ)) := by
          norm_num
  | succ k ih =>
    let badPrev : Finset (Fin (k + 1) → Finset (Fin n)) :=
      Finset.univ.filter (fun S' => ∃ T : Finset (Fin n), T.card ≤ d ∧
        (2 : ℝ) ^ (-ζ * (n : ℝ)) <
          |fourierCoeff (fun x => bool01 (modPow2Fn S' s x)) T -
            (if T = ∅ then ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ else 0)|)
    let badNext : Finset (Fin (k + 2) → Finset (Fin n)) :=
      Finset.univ.filter (fun S => ∃ T : Finset (Fin n), T.card ≤ d ∧
        (2 : ℝ) ^ (-ζ * (n : ℝ)) <
          |fourierCoeff (fun x => bool01 (modPow2Fn S s x)) T -
            (if T = ∅ then ((2 ^ (k + 2) : ℕ) : ℝ)⁻¹ else 0)|)
    let gOf : (Fin (k + 1) → Finset (Fin n)) → (Fin n → Bool) → Bool := fun S' y =>
      !(decide (Odd (((bitSetSum S' y : ℤ) - s) / (2 ^ (k + 1) : ℤ))))
    let badTop (S' : Fin (k + 1) → Finset (Fin n)) : Finset (Finset (Fin n)) :=
      Finset.univ.filter (fun S_top => ∃ T : Finset (Fin n), T.card ≤ d ∧
        (2 : ℝ) ^ (-ζ * (n : ℝ) - 1) <
          |fourierCoeff (fun x => bool01 (randomXorFn (modPow2Fn S' s) (gOf S') S_top x)) T -
            (1 / 2 : ℝ) * fourierCoeff (fun x => bool01 (modPow2Fn S' s x)) T|)
    let A : Finset (Fin (k + 2) → Finset (Fin n)) :=
      (badPrev ×ˢ (Finset.univ : Finset (Finset (Fin n)))).image (fun p => Fin.snoc p.1 p.2)
    let snocS (S' : Fin (k + 1) → Finset (Fin n)) :
        Finset (Fin n) → (Fin (k + 2) → Finset (Fin n)) :=
      Fin.snoc (n := k + 1) (α := fun _ => Finset (Fin n)) S'
    let B : Finset (Fin (k + 2) → Finset (Fin n)) :=
      (Finset.univ : Finset (Fin (k + 1) → Finset (Fin n))).biUnion fun S' =>
        (badTop S').image (snocS S')
    have hsub : badNext ⊆ A ∪ B := by
      intro S hS
      rw [Finset.mem_union]
      by_cases hprev : Fin.init S ∈ badPrev
      · left
        refine Finset.mem_image.mpr
          ⟨(Fin.init S, S (Fin.last (k + 1))), Finset.mem_product.mpr ⟨hprev, Finset.mem_univ _⟩, ?_⟩
        exact Fin.snoc_init_self S
      · right
        obtain ⟨T, hTd, hgt⟩ := (Finset.mem_filter.mp hS).2
        have htop_mem : S (Fin.last (k + 1)) ∈ badTop (Fin.init S) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, T, hTd, ?_⟩
          by_contra hle
          push Not at hle
          have hprev_ok : |fourierCoeff (fun x => bool01 (modPow2Fn (Fin.init S) s x)) T -
              (if T = ∅ then ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ else 0)| ≤ (2 : ℝ) ^ (-ζ * (n : ℝ)) := by
            by_contra hgt_prev
            push Not at hgt_prev
            exact hprev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, T, hTd, hgt_prev⟩)
          have hS_eq : (fun x => bool01 (modPow2Fn S s x)) =
              (fun x => bool01 (randomXorFn (modPow2Fn (Fin.init S) s) (gOf (Fin.init S))
                (S (Fin.last (k + 1))) x)) := by
            ext x
            conv_lhs => rw [← Fin.snoc_init_self S]
            rw [modPow2Fn_succ_eq_randomXor]
          have hhalf : (1 / 2 : ℝ) * (if T = ∅ then ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ else 0) =
              (if T = ∅ then ((2 ^ (k + 2) : ℕ) : ℝ)⁻¹ else 0) := by
            split_ifs with hT
            · push_cast; ring
            · ring
          have htri : |fourierCoeff (fun x => bool01 (modPow2Fn S s x)) T -
              (if T = ∅ then ((2 ^ (k + 2) : ℕ) : ℝ)⁻¹ else 0)| ≤
              (2 : ℝ) ^ (-ζ * (n : ℝ)) := by
            rw [hS_eq, ← hhalf]
            calc
              |fourierCoeff (fun x => bool01 (randomXorFn (modPow2Fn (Fin.init S) s)
                  (gOf (Fin.init S)) (S (Fin.last (k + 1))) x)) T -
                  (1 / 2 : ℝ) * (if T = ∅ then ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ else 0)|
                = |(fourierCoeff (fun x => bool01 (randomXorFn (modPow2Fn (Fin.init S) s)
                    (gOf (Fin.init S)) (S (Fin.last (k + 1))) x)) T -
                    (1 / 2 : ℝ) * fourierCoeff (fun x => bool01 (modPow2Fn (Fin.init S) s x)) T) +
                    (1 / 2 : ℝ) * (fourierCoeff (fun x => bool01 (modPow2Fn (Fin.init S) s x)) T -
                    (if T = ∅ then ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ else 0))| := by
                      congr 1; ring
              _ ≤ |fourierCoeff (fun x => bool01 (randomXorFn (modPow2Fn (Fin.init S) s)
                    (gOf (Fin.init S)) (S (Fin.last (k + 1))) x)) T -
                    (1 / 2 : ℝ) * fourierCoeff (fun x => bool01 (modPow2Fn (Fin.init S) s x)) T| +
                    |(1 / 2 : ℝ) * (fourierCoeff (fun x => bool01 (modPow2Fn (Fin.init S) s x)) T -
                    (if T = ∅ then ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ else 0))| := abs_add_le _ _
              _ ≤ (2 : ℝ) ^ (-ζ * (n : ℝ) - 1) +
                    (1 / 2 : ℝ) * (2 : ℝ) ^ (-ζ * (n : ℝ)) := by
                  refine add_le_add hle ?_
                  rw [abs_mul, abs_of_nonneg (by norm_num)]
                  exact mul_le_mul_of_nonneg_left hprev_ok (by norm_num)
              _ = (2 : ℝ) ^ (-ζ * (n : ℝ)) := by
                  have hsplit : (2 : ℝ) ^ (-ζ * (n : ℝ) - 1) =
                      (1 / 2 : ℝ) * (2 : ℝ) ^ (-ζ * (n : ℝ)) := by
                    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg_one]
                    ring
                  linarith
          exact not_le_of_gt hgt htri
        refine Finset.mem_biUnion.mpr ⟨Fin.init S, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨S (Fin.last (k + 1)), htop_mem, Fin.snoc_init_self S⟩⟩
    have hcard_un : (badNext.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le A B)
    have hA : (A.card : ℝ) ≤ (badPrev.card : ℝ) * ((2 ^ n : ℕ) : ℝ) := by
      have h1 : A.card ≤ badPrev.card * (Finset.univ : Finset (Finset (Fin n))).card := by
        calc
          A.card ≤ (badPrev ×ˢ (Finset.univ : Finset (Finset (Fin n)))).card := Finset.card_image_le
          _ = badPrev.card * (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_product _ _
      have h2 : (Finset.univ : Finset (Finset (Fin n))).card = 2 ^ n := by
        rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      rw [h2] at h1
      exact_mod_cast h1
    have hB : (B.card : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) ^ (k + 1) *
        ((4 : ℝ) ^ (ζ * (n : ℝ)) * ∑ i ∈ Finset.range (d + 1), (Nat.choose n i : ℝ)) := by
      have h1 : (B.card : ℝ) ≤
          ∑ S' : Fin (k + 1) → Finset (Fin n), (badTop S').card := by
        have hle1 : B.card ≤ ∑ S' ∈ (Finset.univ : Finset (Fin (k + 1) → Finset (Fin n))),
            ((badTop S').image (snocS S')).card := by
          dsimp only [B]
          exact Finset.card_biUnion_le
        have hle2 : ∑ S' : Fin (k + 1) → Finset (Fin n),
            ((badTop S').image (snocS S')).card ≤
            ∑ S' : Fin (k + 1) → Finset (Fin n), (badTop S').card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
        exact_mod_cast le_trans hle1 hle2
      have h2 : ∑ S' : Fin (k + 1) → Finset (Fin n), ((badTop S').card : ℝ) ≤
          ∑ _S' : Fin (k + 1) → Finset (Fin n),
            ((4 : ℝ) ^ (ζ * (n : ℝ)) * ∑ i ∈ Finset.range (d + 1), (Nat.choose n i : ℝ)) :=
        Finset.sum_le_sum fun S' _ => randomXor_badCount_le (modPow2Fn S' s) (gOf S') ζ
      have hcard_dom : (Finset.univ : Finset (Fin (k + 1) → Finset (Fin n))).card =
          (2 ^ n) ^ (k + 1) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_finset, Fintype.card_fin,
          Fintype.card_fin]
      calc
        (B.card : ℝ) ≤ ∑ S' : Fin (k + 1) → Finset (Fin n), ((badTop S').card : ℝ) := by
            push_cast at h1; exact h1
        _ ≤ ∑ _S' : Fin (k + 1) → Finset (Fin n),
              ((4 : ℝ) ^ (ζ * (n : ℝ)) * ∑ i ∈ Finset.range (d + 1), (Nat.choose n i : ℝ)) := h2
        _ = ((2 ^ n : ℕ) : ℝ) ^ (k + 1) *
              ((4 : ℝ) ^ (ζ * (n : ℝ)) * ∑ i ∈ Finset.range (d + 1), (Nat.choose n i : ℝ)) := by
            rw [Finset.sum_const, hcard_dom, nsmul_eq_mul]
            push_cast; rfl
    have hA_ih : (A.card : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ k *
          ((4 : ℝ) ^ (ζ * (n : ℝ)) * ∑ i ∈ Finset.range (d + 1), (Nat.choose n i : ℝ)) *
          ((2 ^ n : ℕ) : ℝ) :=
      le_trans hA (mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg _))
    calc
      (badNext.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := hcard_un
      _ ≤ ((k + 1 : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ k *
            ((4 : ℝ) ^ (ζ * (n : ℝ)) * ∑ i ∈ Finset.range (d + 1), (Nat.choose n i : ℝ)) *
            ((2 ^ n : ℕ) : ℝ) +
            ((2 ^ n : ℕ) : ℝ) ^ (k + 1) *
            ((4 : ℝ) ^ (ζ * (n : ℝ)) * ∑ i ∈ Finset.range (d + 1), (Nat.choose n i : ℝ)) :=
          add_le_add hA_ih hB
      _ = ((k + 1 + 1 : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ (k + 1) *
            ((4 : ℝ) ^ (ζ * (n : ℝ)) * ∑ i ∈ Finset.range (d + 1), (Nat.choose n i : ℝ)) := by
          push_cast; ring

/-! ## Section 5: Random Modular Weights (*Combinatorica* '13, Theorem 3.3) -/

/-- Weighted modular congruence indicator `modWeightFn w k s x = true` iff
`∑ j, w j * x j ≡ s (mod 2^(k+1))`. -/
def modWeightFn {n k : ℕ} (w : Fin n → Fin (2 ^ (k + 1))) (s : ℤ) (x : Fin n → Bool) : Bool :=
  decide ((∑ j : Fin n, (w j).val * (if x j then 1 else 0) : ℤ) ≡ s [ZMOD (2 ^ (k + 1) : ℤ)])

/-- Bijection between `m < 2^(k+1)` and bit vectors `Fin (k + 1) → Bool`. -/
def finPow2ToBits {k : ℕ} (m : Fin (2 ^ (k + 1))) : Fin (k + 1) → Bool :=
  fun i => Nat.testBit m.val i.val

/-- Inverse bijection reconstructing a `Fin (2^(k+1))` value from its `k + 1` binary bits. -/
def bitsToFinPow2 {k : ℕ} (b : Fin (k + 1) → Bool) : Fin (2 ^ (k + 1)) :=
  ⟨∑ i : Fin (k + 1), 2 ^ (i : ℕ) * (if b i then 1 else 0), by
    induction k with
    | zero =>
      rw [Fin.sum_univ_one]
      cases b 0 <;> norm_num
    | succ k ih =>
      rw [Fin.sum_univ_succ]
      have hrest : ∑ i : Fin (k + 1), 2 ^ (i.succ : ℕ) * (if b i.succ then 1 else 0) =
          2 * ∑ i : Fin (k + 1), 2 ^ (i : ℕ) * (if b i.succ then 1 else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Fin.val_succ, pow_succ']
      rw [hrest]
      have hih := ih (fun i => b i.succ)
      have h0 : (if b 0 then 1 else 0) ≤ 1 := by cases b 0 <;> norm_num
      have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
      simp only [Fin.val_zero, pow_zero, one_mul]
      omega⟩

/-- Bit reconstruction preserves values of `Fin (2^(k+1))` and recovers bit tests. -/
theorem finPow2_bits_equiv_props (k : ℕ) :
    (∀ m : Fin (2 ^ (k + 1)), bitsToFinPow2 (finPow2ToBits m) = m) ∧
      (∀ b : Fin (k + 1) → Bool, finPow2ToBits (bitsToFinPow2 b) = b) := by
  induction k with
  | zero =>
    constructor
    · intro m
      ext
      dsimp only [bitsToFinPow2, finPow2ToBits]
      rw [Fin.sum_univ_one]
      have hm : m.val = 0 ∨ m.val = 1 := by have := m.isLt; omega
      rcases hm with h | h <;> simp [h]
    · intro b
      ext i; fin_cases i
      dsimp only [finPow2ToBits, bitsToFinPow2]
      rw [Fin.sum_univ_one]
      cases hb : b 0 <;> simp [hb]
  | succ k ih =>
    constructor
    · intro m
      let q : Fin (2 ^ (k + 1)) := ⟨m.val / 2, Nat.div_lt_of_lt_mul (by
        have hm := m.isLt
        simpa [pow_succ'] using hm)⟩
      have hq := (ih).1 q
      ext
      have htb : ∀ b₁ b₂ : Bool, b₁ = b₂ →
          (if b₁ = true then (1 : ℕ) else 0) = (if b₂ = true then 1 else 0) := by
        intro b₁ b₂ h; subst h; rfl
      have hLHS : (∑ i : Fin (k + 1 + 1), 2 ^ (i : ℕ) * (if finPow2ToBits m i then 1 else 0)) =
          (if Nat.testBit m.val 0 then 1 else 0) +
            ∑ i : Fin (k + 1), 2 ^ (i.succ : ℕ) * (if Nat.testBit m.val i.succ.val then 1 else 0) := by
        rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul]
        exact congrArg₂ (· + ·) (htb _ _ rfl)
          (Finset.sum_congr rfl fun i _ => congrArg _ (htb _ _ rfl))
      have hrest : ∑ i : Fin (k + 1), 2 ^ (i.succ : ℕ) * (if Nat.testBit m.val i.succ.val then 1 else 0) =
          2 * ∑ i : Fin (k + 1), 2 ^ (i : ℕ) * (if Nat.testBit q.val i.val then 1 else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.val_succ, pow_succ']
        have htb_i : Nat.testBit m.val (i.val + 1) = Nat.testBit q.val i.val := by
          simp [q, Nat.testBit_succ]
        rw [htb _ _ htb_i]
        ring
      have hqval : ∑ i : Fin (k + 1), 2 ^ (i : ℕ) * (if Nat.testBit q.val i.val then 1 else 0) = q.val := by
        have hq_raw : (∑ i : Fin (k + 1), 2 ^ (i : ℕ) * (if finPow2ToBits q i then 1 else 0)) = q.val :=
          congrArg Fin.val hq
        exact (Finset.sum_congr rfl fun i _ => congrArg _ (htb _ _ rfl)).symm.trans hq_raw
      have hb0 : (if Nat.testBit m.val 0 then 1 else 0) = m.val % 2 := by
        simp only [Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one m.val with h | h <;> simp [h]
      change (∑ i : Fin (k + 1 + 1), 2 ^ (i : ℕ) * (if finPow2ToBits m i then 1 else 0)) = m.val
      rw [hLHS, hrest, hqval, hb0]
      dsimp only [q]
      exact Nat.mod_add_div m.val 2
    · intro b
      let b' : Fin (k + 1) → Bool := fun i => b i.succ
      have hb' := (ih).2 b'
      let s0 : ℕ := if b 0 then 1 else 0
      let r : ℕ := ∑ i : Fin (k + 1), 2 ^ (i : ℕ) * (if b i.succ then 1 else 0)
      have hsum : (bitsToFinPow2 b).val = s0 + 2 * r := by
        simp only [bitsToFinPow2]
        rw [Fin.sum_univ_succ]
        have hrest : ∑ i : Fin (k + 1), 2 ^ (i.succ : ℕ) * (if b i.succ then 1 else 0) = 2 * r := by
          dsimp only [r]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Fin.val_succ, pow_succ']
        simp only [Fin.val_zero, pow_zero, one_mul, s0, hrest]
      ext i
      cases i using Fin.cases with
      | zero =>
        simp only [finPow2ToBits, Fin.val_zero, hsum, Nat.testBit_zero, Nat.add_mul_mod_self_left]
        cases hb0 : b 0 <;> simp [s0, hb0]
      | succ i =>
        simp only [finPow2ToBits, Fin.val_succ, hsum, Nat.testBit_succ]
        have hdiv : (s0 + 2 * r) / 2 = r := by
          have hs0 : s0 < 2 := by dsimp only [s0]; cases b 0 <;> norm_num
          omega
        rw [hdiv]
        exact congrFun hb' i

/-- Equivalence between modular weight vectors `Fin n → Fin (2^(k+1))` and tuples of `k + 1`
coordinate subsets `Fin (k + 1) → Finset (Fin n)`. -/
def weightsToSetsEquiv (n k : ℕ) :
    (Fin n → Fin (2 ^ (k + 1))) ≃ (Fin (k + 1) → Finset (Fin n)) where
  toFun w i := Finset.univ.filter (fun j => Nat.testBit (w j).val i.val)
  invFun S j := bitsToFinPow2 (fun i => decide (j ∈ S i))
  left_inv w := by
    ext j
    have h := (finPow2_bits_equiv_props k).1 (w j)
    have hbit : (fun i : Fin (k + 1) => decide (j ∈ Finset.univ.filter (fun j' =>
        Nat.testBit (w j').val i.val))) = finPow2ToBits (w j) := by
      ext i; simp [finPow2ToBits]
    dsimp only
    change (bitsToFinPow2 (fun i : Fin (k + 1) => decide (j ∈ Finset.univ.filter (fun j' =>
        Nat.testBit (w j').val i.val)))).val = (w j).val
    rw [hbit, h]
  right_inv S := by
    ext i j
    have h := (finPow2_bits_equiv_props k).2 (fun i' => decide (j ∈ S i'))
    have hval := congrFun h i
    simp only [finPow2ToBits, Finset.mem_filter, Finset.mem_univ, true_and] at hval ⊢
    exact hval ▸ by simp

/-- Equivalence commutes with the congruence indicator: `modWeightFn w s = modPow2Fn (equiv w) s`. -/
theorem modWeightFn_eq_modPow2Fn {n k : ℕ} (w : Fin n → Fin (2 ^ (k + 1))) (s : ℤ) :
    modWeightFn w s = modPow2Fn (weightsToSetsEquiv n k w) s := by
  ext x
  have hsum : ∑ j : Fin n, (w j).val * (if x j then 1 else 0) =
      bitSetSum (weightsToSetsEquiv n k w) x := by
    have hw_eq : ∀ j : Fin n, (w j).val =
        ∑ i : Fin (k + 1), 2 ^ (i : ℕ) * (if Nat.testBit (w j).val i.val then 1 else 0) :=
      fun j => congrArg Fin.val ((finPow2_bits_equiv_props k).1 (w j)).symm
    calc
      ∑ j : Fin n, (w j).val * (if x j then 1 else 0)
        = ∑ j : Fin n, (∑ i : Fin (k + 1), 2 ^ (i : ℕ) *
            (if Nat.testBit (w j).val i.val then 1 else 0)) * (if x j then 1 else 0) := by
            refine Finset.sum_congr rfl fun j _ => by conv_lhs => rw [hw_eq j]
      _ = ∑ j : Fin n, ∑ i : Fin (k + 1),
            2 ^ (i : ℕ) * ((if Nat.testBit (w j).val i.val then 1 else 0) *
              (if x j then 1 else 0)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin (k + 1), 2 ^ (i : ℕ) * ∑ j : Fin n,
            (if Nat.testBit (w j).val i.val ∧ x j = true then 1 else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hb : Nat.testBit (w j).val i.val <;> cases x j <;> simp [hb]
      _ = bitSetSum (weightsToSetsEquiv n k w) x := by
            simp only [bitSetSum, weightsToSetsEquiv, Equiv.coe_fn_mk]
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            rw [Finset.card_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hb : Nat.testBit (w j).val i.val <;> cases x j <;> simp [hb]
  have hsum_z : (∑ j : Fin n, ((w j).val : ℤ) * (if x j then 1 else 0)) =
      (bitSetSum (weightsToSetsEquiv n k w) x : ℤ) := by
    exact_mod_cast hsum
  simp only [modWeightFn, modPow2Fn, hsum_z]

/-- **Random Modular-Weight Fourier Uniformity (*Combinatorica* '13, Theorem 3.3):**
With respect to uniform choice of weights `w : Fin n → Fin (2 ^ (k + 1))`, the count of weight
vectors for which SOME modulus target `s : ℤ` and SOME low-degree set `|T| ≤ d` fails
`|f̂_s(T) - δ_{T,∅} / 2^(k+1)| ≤ 2^(-ζ n)` is at most
`(k + 1) * 2^(k + 1) * (2^n)^k * 4^(ζ n) * ∑_{i ≤ d} choose n i`. -/
theorem randomWeight_badCount_le {n : ℕ} (k d : ℕ) (ζ : ℝ) (hζ : 0 ≤ ζ) :
    ((@Finset.filter (Fin n → Fin (2 ^ (k + 1))) (fun w =>
      ∃ (s : ℤ) (T : Finset (Fin n)), T.card ≤ d ∧
        (2 : ℝ) ^ (-ζ * (n : ℝ)) <
          |fourierCoeff (fun x => bool01 (modWeightFn w s x)) T -
            (if T = ∅ then ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ else 0)|)
      (Classical.decPred _) Finset.univ).card : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ k *
        ((4 : ℝ) ^ (ζ * (n : ℝ)) * ∑ i ∈ Finset.range (d + 1), (Nat.choose n i : ℝ)) := by
  classical
  let e := weightsToSetsEquiv n k
  let M := 2 ^ (k + 1)
  have hM_pos : 0 < M := by positivity
  let badW : Finset (Fin n → Fin M) :=
    Finset.univ.filter (fun w => ∃ (s : ℤ) (T : Finset (Fin n)), T.card ≤ d ∧
      (2 : ℝ) ^ (-ζ * (n : ℝ)) <
        |fourierCoeff (fun x => bool01 (modWeightFn w s x)) T -
          (if T = ∅ then (M : ℝ)⁻¹ else 0)|)
  have hbadW_eq : (@Finset.filter (Fin n → Fin (2 ^ (k + 1))) (fun w =>
      ∃ (s : ℤ) (T : Finset (Fin n)), T.card ≤ d ∧
        (2 : ℝ) ^ (-ζ * (n : ℝ)) <
          |fourierCoeff (fun x => bool01 (modWeightFn w s x)) T -
            (if T = ∅ then ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ else 0)|)
      (Classical.decPred _) Finset.univ).card = badW.card :=
    congrArg Finset.card (by ext w; simp [badW, M])
  rw [hbadW_eq]
  let badS_of (s : Fin M) : Finset (Fin (k + 1) → Finset (Fin n)) :=
    Finset.univ.filter (fun S => ∃ T : Finset (Fin n), T.card ≤ d ∧
      (2 : ℝ) ^ (-ζ * (n : ℝ)) <
        |fourierCoeff (fun x => bool01 (modPow2Fn S (s.val : ℤ) x)) T -
          (if T = ∅ then (M : ℝ)⁻¹ else 0)|)
  have hsub : badW ⊆ (Finset.univ : Finset (Fin M)).biUnion fun s => (badS_of s).image e.symm := by
    intro w hw
    obtain ⟨s, T, hTd, hgt⟩ := (Finset.mem_filter.mp hw).2
    let s0 : Fin M := ⟨s.natMod M, Int.natMod_lt (by exact_mod_cast Nat.ne_of_gt hM_pos)⟩
    have hmod_eq : modWeightFn w s = modWeightFn w (s0.val : ℤ) := by
      ext x
      simp only [modWeightFn]
      congr 1
      have hs_eq : (s0.val : ℤ) ≡ s [ZMOD (2 ^ (k + 1) : ℤ)] := by
        have h1 : (s0.val : ℤ) = s % (M : ℤ) := by
          dsimp only [s0]
          exact Int.toNat_of_nonneg (Int.emod_nonneg s (by exact_mod_cast Nat.ne_of_gt hM_pos))
        have h2 : s % (M : ℤ) ≡ s [ZMOD (M : ℤ)] := Int.mod_modEq s (M : ℤ)
        rw [← h1] at h2
        have h3 : (M : ℤ) = (2 ^ (k + 1) : ℤ) := by dsimp only [M]; push_cast; rfl
        rwa [h3] at h2
      exact propext ⟨fun h => h.trans hs_eq.symm, fun h => h.trans hs_eq⟩
    rw [hmod_eq, modWeightFn_eq_modPow2Fn] at hgt
    refine Finset.mem_biUnion.mpr ⟨s0, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨e w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, T, hTd, hgt⟩,
        e.symm_apply_apply w⟩⟩
  have hcard : (badW.card : ℝ) ≤ ∑ s : Fin M, ((badS_of s).card : ℝ) := by
    have h1 : badW.card ≤ ∑ s : Fin M, ((badS_of s).image e.symm).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have h2 : ∑ s : Fin M, ((badS_of s).image e.symm).card ≤ ∑ s : Fin M, (badS_of s).card :=
      Finset.sum_le_sum fun _ _ => Finset.card_image_le
    exact_mod_cast le_trans h1 h2
  have hsum_le : ∑ s : Fin M, ((badS_of s).card : ℝ) ≤
      ∑ _s : Fin M, ((k + 1 : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ k *
        ((4 : ℝ) ^ (ζ * (n : ℝ)) * ∑ i ∈ Finset.range (d + 1), (Nat.choose n i : ℝ)) :=
    Finset.sum_le_sum fun s _ => modularPow2_badCount_le k d (s.val : ℤ) ζ hζ
  calc
    (badW.card : ℝ) ≤ ∑ s : Fin M, ((badS_of s).card : ℝ) := hcard
    _ ≤ ∑ _s : Fin M, ((k + 1 : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ k *
          ((4 : ℝ) ^ (ζ * (n : ℝ)) * ∑ i ∈ Finset.range (d + 1), (Nat.choose n i : ℝ)) := hsum_le
    _ = ((k + 1 : ℕ) : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ k *
          ((4 : ℝ) ^ (ζ * (n : ℝ)) * ∑ i ∈ Finset.range (d + 1), (Nat.choose n i : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [M]
        ring

/-- **Deterministic Existence with Explicit Failure Bound `< exp (-n / 3)`:**
For `n ≥ 1000`, `k = ⌊(1 / 200 : ℝ) * n⌋`, `d = ⌊(1 / 100 : ℝ) * n⌋`, and `ζ = 1 / 5`, the
bad weight-vector fraction is strictly less than `Real.exp (-((n : ℝ) / 3)) < 1`, yielding an
explicit modular weight vector `w : Fin n → Fin (2 ^ (k + 1))` with uniform `2^(-n/5)` Fourier
error across all `s : ℤ` and all `|T| ≤ ⌊n / 100⌋`. -/
theorem exists_uniform_modular_weights {n : ℕ} (hn : 1000 ≤ n) :
    let k := Nat.floor ((1 / 200 : ℝ) * (n : ℝ))
    let d := Nat.floor ((1 / 100 : ℝ) * (n : ℝ))
    ∃ w : Fin n → Fin (2 ^ (k + 1)),
      ∀ (s : ℤ) (T : Finset (Fin n)), T.card ≤ d →
        |fourierCoeff (fun x => bool01 (modWeightFn w s x)) T -
          (if T = ∅ then ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ else 0)| ≤
          (2 : ℝ) ^ (-(1 / 5 : ℝ) * (n : ℝ)) := by
  classical
  have _hn_pos : 0 < n := by omega
  intro k d
  have hbad := randomWeight_badCount_le (n := n) k d (1 / 5 : ℝ) (by norm_num)
  have hbin : ∑ i ∈ Finset.range (d + 1), (Nat.choose n i : ℝ) ≤
      (2 : ℝ) ^ (binEntropy (1 / 100) * (n : ℝ)) := by
    refine sum_choose_le_two_pow_binEntropy (by norm_num) (by norm_num) n d ?_
    exact Nat.floor_le (by positivity)
  have hk_le : (k : ℝ) ≤ (1 / 200 : ℝ) * (n : ℝ) := Nat.floor_le (by positivity)
  have htotal_pos : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) ^ n := by positivity
  have hcard_univ : ((Finset.univ : Finset (Fin n → Fin (2 ^ (k + 1)))).card : ℝ) =
      ((2 ^ (k + 1) : ℕ) : ℝ) ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast; rfl
  have hpref : ((k + 1 : ℕ) : ℝ) * 2 *
      (2 : ℝ) ^ ((-(1 - 2 * (1 / 5 : ℝ)) + binEntropy (1 / 100) + (1 / 200 : ℝ)) * (n : ℝ)) <
      Real.exp (-((n : ℝ) / 3)) := by
    have h600 : (2 : ℝ) ^ (binEntropy (1 / 100) * 600) * Real.exp 200 < (2 : ℝ) ^ 354 := by
      have hexp_bound : (100 / 99 : ℝ) ^ 99 < Real.exp 1 := by
        have h1 : (100 / 99 : ℝ) < Real.exp (1 / 99 : ℝ) := by
          have h := Real.add_one_lt_exp (by norm_num : (1 / 99 : ℝ) ≠ 0)
          linarith
        have hpow := pow_lt_pow_left₀ h1 (by positivity) (by norm_num : 99 ≠ 0)
        have hid : (Real.exp (1 / 99 : ℝ)) ^ 99 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        linarith
      have hexp_lt : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have h2pow_ent : (2 : ℝ) ^ (binEntropy (1 / 100) * 100) < 2 ^ 9 := by
        have hmul := two_rpow_binEntropy_mul (p := (1 / 100 : ℝ)) (by norm_num) (by norm_num) 100
        have h99 : (1 : ℝ) - 1 / 100 = 99 / 100 := by norm_num
        rw [h99] at hmul
        have hsimp : ((1 / 100 : ℝ) ^ (-(1 / 100 : ℝ)) * (99 / 100 : ℝ) ^ (-(99 / 100 : ℝ))) ^ 100 =
            100 * (100 / 99 : ℝ) ^ 99 := by
          rw [mul_pow]
          have ha : ((1 / 100 : ℝ) ^ (-(1 / 100 : ℝ))) ^ (100 : ℕ) = 100 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            have hexp : -(1 / 100 : ℝ) * ((100 : ℕ) : ℝ) = -1 := by norm_num
            rw [hexp, Real.rpow_neg_one]; norm_num
          have hb : ((99 / 100 : ℝ) ^ (-(99 / 100 : ℝ))) ^ (100 : ℕ) = (100 / 99 : ℝ) ^ 99 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            have hexp : -(99 / 100 : ℝ) * ((100 : ℕ) : ℝ) = -((99 : ℕ) : ℝ) := by norm_num
            rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]; norm_num
          rw [ha, hb]
        norm_num at hmul ⊢
        rw [hmul, hsimp]
        linarith [hexp_bound, hexp_lt]
      have hexp200 : Real.exp 200 < (2 : ℝ) ^ 300 := by
        have hexp4 : Real.exp 1 ^ 4 < (2 : ℝ) ^ 6 := by
          have h4 : Real.exp 1 ^ 4 < (272 / 100 : ℝ) ^ 4 :=
            pow_lt_pow_left₀ hexp_lt (by positivity) (by norm_num)
          linarith [h4, show (272 / 100 : ℝ) ^ 4 < (2 : ℝ) ^ 6 by norm_num]
        have hpow50 : (Real.exp 1 ^ 4) ^ 50 < ((2 : ℝ) ^ 6) ^ 50 :=
          pow_lt_pow_left₀ hexp4 (by positivity) (by norm_num)
        have hlhs : (Real.exp 1 ^ 4) ^ 50 = Real.exp 200 := by
          rw [← pow_mul, ← Real.exp_nat_mul]; norm_num
        have hrhs : ((2 : ℝ) ^ 6) ^ 50 = (2 : ℝ) ^ 300 := by rw [← pow_mul]
        rw [hlhs, hrhs] at hpow50; exact hpow50
      have hpow6 : (2 : ℝ) ^ (binEntropy (1 / 100) * 600) < ((2 : ℝ) ^ 9) ^ 6 := by
        have h := pow_lt_pow_left₀ h2pow_ent (by positivity) (by norm_num : 6 ≠ 0)
        have hid : ((2 : ℝ) ^ (binEntropy (1 / 100) * 100)) ^ 6 =
            (2 : ℝ) ^ (binEntropy (1 / 100) * 600) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        rw [hid] at h; exact h
      have hprod := mul_lt_mul' (le_of_lt hpow6) hexp200 (by positivity) (by positivity)
      have hrhs_eq : ((2 : ℝ) ^ 9) ^ 6 * (2 : ℝ) ^ 300 = (2 : ℝ) ^ 354 := by
        rw [← pow_mul, ← pow_add]
      rw [hrhs_eq] at hprod; exact hprod
    have hstep : (2 : ℝ) ^ ((-(1 - 2 * (1 / 5 : ℝ)) + binEntropy (1 / 100) + (1 / 200 : ℝ)) * 600) <
        (2 : ℝ) ^ (-3 : ℝ) * Real.exp (-200) := by
      have hexp_eq : (-(1 - 2 * (1 / 5 : ℝ)) + binEntropy (1 / 100) + (1 / 200 : ℝ)) * 600 =
          binEntropy (1 / 100) * 600 + (-357 : ℝ) := by ring
      rw [hexp_eq, Real.rpow_add (by norm_num), Real.exp_neg]
      have h357 : (2 : ℝ) ^ (-357 : ℝ) = ((2 : ℝ) ^ (357 : ℕ))⁻¹ := by
        rw [show (-357 : ℝ) = -((357 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]
      have hm3 : (2 : ℝ) ^ (-3 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]
      rw [h357, hm3]
      have hpos : 0 < (2 : ℝ) ^ 357 * Real.exp 200 := by positivity
      have hr : (2 : ℝ) ^ 354 * (2 : ℝ) ^ 3 = (2 : ℝ) ^ 357 := by rw [← pow_add]
      have hlt : (2 : ℝ) ^ (binEntropy (1 / 100) * 600) * ((2 : ℝ) ^ 3 * Real.exp 200) <
          (2 : ℝ) ^ 354 * (2 : ℝ) ^ 3 := by
        calc
          (2 : ℝ) ^ (binEntropy (1 / 100) * 600) * ((2 : ℝ) ^ 3 * Real.exp 200)
            = ((2 : ℝ) ^ (binEntropy (1 / 100) * 600) * Real.exp 200) * (2 : ℝ) ^ 3 := by ring
          _ < (2 : ℝ) ^ 354 * (2 : ℝ) ^ 3 :=
              mul_lt_mul_of_pos_right h600 (by positivity)
      rw [hr] at hlt
      calc
        (2 : ℝ) ^ (binEntropy (1 / 100) * 600) * ((2 : ℝ) ^ 357)⁻¹
          = ((2 : ℝ) ^ (binEntropy (1 / 100) * 600) * ((2 : ℝ) ^ 3 * Real.exp 200)) *
              (((2 : ℝ) ^ 3)⁻¹ * (Real.exp 200)⁻¹) * ((2 : ℝ) ^ 357)⁻¹ := by
              field_simp
        _ < (2 : ℝ) ^ 357 * (((2 : ℝ) ^ 3)⁻¹ * (Real.exp 200)⁻¹) * ((2 : ℝ) ^ 357)⁻¹ := by
              exact mul_lt_mul_of_pos_right
                (mul_lt_mul_of_pos_right hlt (by positivity)) (by positivity)
        _ = ((2 : ℝ) ^ 3)⁻¹ * (Real.exp 200)⁻¹ := by field_simp
    have hrpow_n := Real.rpow_lt_rpow (by positivity) hstep
      (show (0 : ℝ) < (n : ℝ) / 600 by
        have : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn
        positivity)
    have hlhs_rpow :
        ((2 : ℝ) ^ ((-(1 - 2 * (1 / 5 : ℝ)) + binEntropy (1 / 100) + (1 / 200 : ℝ)) * 600)) ^
          ((n : ℝ) / 600) =
        (2 : ℝ) ^ ((-(1 - 2 * (1 / 5 : ℝ)) + binEntropy (1 / 100) + (1 / 200 : ℝ)) * (n : ℝ)) := by
      rw [← Real.rpow_mul (by norm_num)]
      congr 1; field_simp
    have hrhs_rpow :
        ((2 : ℝ) ^ (-3 : ℝ) * Real.exp (-200)) ^ ((n : ℝ) / 600) =
        (2 : ℝ) ^ (-(n : ℝ) / 200) * Real.exp (-((n : ℝ) / 3)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
        ← Real.exp_mul]
      congr 1
      · congr 1; ring
      · congr 1; ring
    rw [hlhs_rpow, hrhs_rpow] at hrpow_n
    have hk_bound : ((k + 1 : ℕ) : ℝ) * 2 < (2 : ℝ) ^ ((n : ℝ) / 200) := by
      let m : ℕ := n / 200
      have hm_ge : 5 ≤ m := by omega
      have h2m_bound : ∀ t : ℕ, 5 ≤ t → 2 * (t + 1) < 2 ^ t := by
        intro t ht
        induction t with
        | zero => omega
        | succ t ih =>
          rcases Nat.eq_or_lt_of_le ht with h5 | hgt
          · have ht4 : t = 4 := by omega
            subst ht4; norm_num
          · have ih' := ih (by omega)
            rw [pow_succ']
            omega
      have hk_eq_m : k ≤ m := by
        have hk_le_real : (k : ℝ) ≤ (n : ℝ) / 200 := by linarith
        have hm_lt_nat : n < (m + 1) * 200 := by dsimp only [m]; omega
        have hm_lt_real : (n : ℝ) < ((m + 1 : ℕ) : ℝ) * 200 := by exact_mod_cast hm_lt_nat
        have hk_lt_real : (k : ℝ) < ((m + 1 : ℕ) : ℝ) := by linarith
        have hk_lt_nat : k < m + 1 := by exact_mod_cast hk_lt_real
        omega
      have hlt_nat : ((k + 1 : ℕ) : ℝ) * 2 < (2 ^ m : ℝ) := by
        have h1 : (k + 1) * 2 ≤ 2 * (m + 1) := by omega
        have h2 : 2 * (m + 1) < 2 ^ m := h2m_bound m hm_ge
        exact_mod_cast lt_of_le_of_lt h1 h2
      have hm_le_r : (m : ℝ) ≤ (n : ℝ) / 200 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self n 200
      have h2_le : ((2 ^ m : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 200) := by
        push_cast
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_le_r
      push_cast at hlt_nat h2_le ⊢
      exact lt_of_lt_of_le hlt_nat h2_le
    have hmul_lt := mul_lt_mul' (le_of_lt hk_bound) hrpow_n (by positivity) (by positivity)
    have hcancel : (2 : ℝ) ^ ((n : ℝ) / 200) *
        ((2 : ℝ) ^ (-(n : ℝ) / 200) * Real.exp (-((n : ℝ) / 3))) = Real.exp (-((n : ℝ) / 3)) := by
      have h1 : (2 : ℝ) ^ ((n : ℝ) / 200) * (2 : ℝ) ^ (-(n : ℝ) / 200) = 1 := by
        rw [← Real.rpow_add (by norm_num)]
        have hz : (n : ℝ) / 200 + -(n : ℝ) / 200 = 0 := by ring
        rw [hz, Real.rpow_zero]
      calc
        (2 : ℝ) ^ ((n : ℝ) / 200) * ((2 : ℝ) ^ (-(n : ℝ) / 200) * Real.exp (-((n : ℝ) / 3)))
          = ((2 : ℝ) ^ ((n : ℝ) / 200) * (2 : ℝ) ^ (-(n : ℝ) / 200)) *
              Real.exp (-((n : ℝ) / 3)) := by ring
        _ = Real.exp (-((n : ℝ) / 3)) := by rw [h1, one_mul]
    rw [hcancel] at hmul_lt
    -- `hmul_lt` already has `(k+1)*2 * LHS < ...`? Wait: `mul_lt_mul'` gave strict `<` since `hk_bound <`, `hrpow_n <`:
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (le_of_lt hk_bound) (by positivity))
      (by
        have := mul_lt_mul_of_pos_left hrpow_n (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 200))
        simpa [hcancel] using this)
  have hexp_lt_one : Real.exp (-((n : ℝ) / 3)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn
    linarith
  let badW : Finset (Fin n → Fin (2 ^ (k + 1))) :=
    Finset.univ.filter (fun w => ∃ (s : ℤ) (T : Finset (Fin n)), T.card ≤ d ∧
      (2 : ℝ) ^ (-(1 / 5 : ℝ) * (n : ℝ)) <
        |fourierCoeff (fun x => bool01 (modWeightFn w s x)) T -
          (if T = ∅ then ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ else 0)|)
  have hbad_lt : (badW.card : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) ^ n := by
    have h1 : (badW.card : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ k *
          ((4 : ℝ) ^ ((1 / 5 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ (binEntropy (1 / 100) * (n : ℝ))) :=
      le_trans hbad (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hbin (by positivity)) (by positivity))
    have hpow_eq : ((k + 1 : ℕ) : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ k *
        ((4 : ℝ) ^ ((1 / 5 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ (binEntropy (1 / 100) * (n : ℝ))) ≤
        ((2 ^ (k + 1) : ℕ) : ℝ) ^ n *
          (((k + 1 : ℕ) : ℝ) * 2 *
            (2 : ℝ) ^ ((-(1 - 2 * (1 / 5 : ℝ)) + binEntropy (1 / 100) + (1 / 200 : ℝ)) *
              (n : ℝ))) := by
      have htot : ((2 ^ (k + 1) : ℕ) : ℝ) ^ n =
          (2 : ℝ) ^ (((k : ℝ) + 1) * (n : ℝ)) := by
        push_cast
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (k + 1)) n,
          ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      have hL : ((2 ^ (k + 1) : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ k *
          (4 : ℝ) ^ ((1 / 5 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ (binEntropy (1 / 100) * (n : ℝ)) =
          (2 : ℝ) ^ (((k : ℝ) + 1) * (n : ℝ)) *
            (2 * (2 : ℝ) ^ ((-(1 - 2 * (1 / 5 : ℝ)) + binEntropy (1 / 100)) * (n : ℝ) + (k : ℝ))) := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        push_cast
        rw [h4, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_natCast ((2 : ℝ) ^ n) k,
          ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num)]
        have h2mul : (2 : ℝ) * (2 : ℝ) ^ ((-(1 - 2 * (1 / 5 : ℝ)) + binEntropy (1 / 100)) * (n : ℝ) + (k : ℝ)) =
            (2 : ℝ) ^ (1 + ((-(1 - 2 * (1 / 5 : ℝ)) + binEntropy (1 / 100)) * (n : ℝ) + (k : ℝ))) := by
          conv_rhs => rw [Real.rpow_add (by norm_num), Real.rpow_one]
        rw [h2mul, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      have hk_rpow : (2 : ℝ) ^ ((-(1 - 2 * (1 / 5 : ℝ)) + binEntropy (1 / 100)) * (n : ℝ) + (k : ℝ)) ≤
          (2 : ℝ) ^ ((-(1 - 2 * (1 / 5 : ℝ)) + binEntropy (1 / 100) + (1 / 200 : ℝ)) * (n : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        linarith
      calc
        ((k + 1 : ℕ) : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ k *
            ((4 : ℝ) ^ ((1 / 5 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ (binEntropy (1 / 100) * (n : ℝ)))
          = ((k + 1 : ℕ) : ℝ) * (((2 ^ (k + 1) : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ k *
              (4 : ℝ) ^ ((1 / 5 : ℝ) * (n : ℝ)) *
              (2 : ℝ) ^ (binEntropy (1 / 100) * (n : ℝ))) := by ring
        _ = ((2 : ℝ) ^ (((k : ℝ) + 1) * (n : ℝ))) * (((k + 1 : ℕ) : ℝ) * 2 *
              (2 : ℝ) ^ ((-(1 - 2 * (1 / 5 : ℝ)) + binEntropy (1 / 100)) * (n : ℝ) +
                (k : ℝ))) := by rw [hL]; ring
        _ ≤ ((2 ^ (k + 1) : ℕ) : ℝ) ^ n * (((k + 1 : ℕ) : ℝ) * 2 *
              (2 : ℝ) ^ ((-(1 - 2 * (1 / 5 : ℝ)) + binEntropy (1 / 100) + (1 / 200 : ℝ)) *
                (n : ℝ))) := by
              rw [htot]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hk_rpow (by positivity)) (by positivity)
    have hlt_tot : (badW.card : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) ^ n := by
      have hmul := mul_lt_mul_of_pos_left (lt_trans hpref hexp_lt_one) htotal_pos
      rw [mul_one] at hmul
      exact lt_of_le_of_lt (le_trans h1 hpow_eq) hmul
    exact hlt_tot
  have hlt_nat : badW.card < (Finset.univ : Finset (Fin n → Fin (2 ^ (k + 1)))).card := by
    rw [← Nat.cast_lt (α := ℝ), hcard_univ]
    exact hbad_lt
  have hnonempty : (Finset.univ \ badW).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact not_lt_of_ge (Finset.card_le_card h) hlt_nat
  obtain ⟨w, hw⟩ := hnonempty
  refine ⟨w, fun s T hTd => ?_⟩
  have hnotin : w ∉ badW := (Finset.mem_sdiff.mp hw).2
  by_contra hgt
  push Not at hgt
  exact hnotin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, T, hTd, hgt⟩)

end PNP.TwoHalfspaceModularFourierCore



