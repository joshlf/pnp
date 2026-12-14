/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MLS19PermRegexOptimalityCore
import PNP.MLS19StirlingRobbinsGrowthCore
import Mathlib.Tactic.IntervalCases

/-!
# Molina Lovett–Shallit (`2019`) Non-Asymptotic Bounds (Theorem 7), Lemma 1, and Optimality (Theorem 3)

This module completes Sections 3, 5, and 6 of Antonio Molina Lovett and Jeffrey Shallit, *Optimal
Regular Expressions for Permutations* (*ICALP 2019*, LIPIcs Vol. 132, Art. 121, pp. 121:1–121:12,
`https://doi.org/10.4230/LIPIcs.ICALP.2019.121`, `https://doi.org/10.48550/arXiv.1812.06347`):

1. **Exact values `f(12)..f(33)` and certified constant brackets (`Section 1`):** computes
   `permOptLen 12` through `permOptLen 33` using descending-factorial binomial verification and
   establishes certified rational brackets for `ln π`, `α_lo = 5/4 - (lg π)/2`,
   `α_hi = lg 5 - 3/4 - (lg π)/2`, `√5 / (4 - √10)`, `ln(195/1000)`, and `ln(5/4) > 17/96`.
2. **Theorem 7 and sharpness boundary controls (`Section 2`):** proves the matching power-of-two
   upper bound `f(2^m) ≤ (1/4) g_{α_lo}(2^m)`, the general upper bound `f(n) ≤ (1/4) g_{α_hi}(n)`
   (induction base `12 ≤ n ≤ 23` plus finite checks `1 ≤ n < 12`), and the general lower bound
   `0.195 g_{α_lo}(n) ≤ f(n)` (induction base `17 ≤ n ≤ 33` plus finite checks `1 ≤ n < 17`),
   alongside exact counterexamples proving why the lower base cannot start at `n = 16` and why
   `C = 196/1000` fails at `n = 32`.
3. **Unconditional Lemma 1, Lemma 2, and flagship Theorem 3 (`Section 3`):** discharges the
   `1 ≤ k < n / 6` case of Lemma 1 for `n ≥ 12` (together with the `n = 11` sharpness witness
   `0.195 · 11^{3 - lg 5} < 1`), proves full Lemma 1 including the exact `iff` equality
   characterization `k = ⌊n/2⌋ ∨ k = ⌈n/2⌉`, deduces unconditional Lemma 2 (both division-free `ℕ`
   and real `ℓ(n, k) / k ≥ ℓ(n, n!) / n! ≥ f(n) / n!`), and proves flagship Theorem 3
   (`mls19_perm_regex_optimal`): the divide-and-conquer regular expression `R_n` achieves exact
   minimum alphabetic length `f(n)` over all Kleene regular expressions for `P_n`.
-/

set_option autoImplicit false

namespace PNP.MLS19PermRegexBoundsAndOptTheorem

open PNP.MLS19PermRegexOptimalityCore
open PNP.MLS19StirlingRobbinsGrowthCore

/-! ## Section 1: Exact `f(12)..f(33)` Values and Certified Constant Brackets -/

/-- Fast descending-factorial helper for evaluating `Nat.choose n k` without Pascal blowup. -/
private theorem choose_eq_of_desc {n k c : ℕ}
    (h : k.factorial * c = n.descFactorial k) : n.choose k = c := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k)
  rw [← Nat.descFactorial_eq_factorial_mul_choose, h]

/-- Exact value `f(12) = 1108800`. -/
theorem permOptLen_12 : permOptLen 12 = 1108800 := by
  have hc : Nat.choose 12 6 = 924 :=
    choose_eq_of_desc (by norm_num [Nat.descFactorial, Nat.factorial])
  have h := permOptLen_even (m := 6) (by omega)
  rw [show 2 * 6 = 12 by norm_num, hc, permOptLen_6] at h; simpa using h

/-- Exact value `f(13) = 4813380`. -/
theorem permOptLen_13 : permOptLen 13 = 4813380 := by
  have hc : Nat.choose 13 6 = 1716 :=
    choose_eq_of_desc (by norm_num [Nat.descFactorial, Nat.factorial])
  have h := permOptLen_odd (m := 6) (by omega)
  rw [show 2 * 6 + 1 = 13 by norm_num, hc, permOptLen_6, permOptLen_7] at h; simpa using h

/-- Exact value `f(14) = 15135120`. -/
theorem permOptLen_14 : permOptLen 14 = 15135120 := by
  have hc : Nat.choose 14 7 = 3432 :=
    choose_eq_of_desc (by norm_num [Nat.descFactorial, Nat.factorial])
  have h := permOptLen_even (m := 7) (by omega)
  rw [show 2 * 7 = 14 by norm_num, hc, permOptLen_7] at h; simpa using h

/-- Exact value `f(15) = 57432375`. -/
theorem permOptLen_15 : permOptLen 15 = 57432375 := by
  have hc : Nat.choose 15 7 = 6435 :=
    choose_eq_of_desc (by norm_num [Nat.descFactorial, Nat.factorial])
  have h := permOptLen_odd (m := 7) (by omega)
  rw [show 2 * 7 + 1 = 15 by norm_num, hc, permOptLen_7, permOptLen_8] at h; simpa using h

/-- Exact value `f(16) = 172972800`. -/
theorem permOptLen_16 : permOptLen 16 = 172972800 := by
  have hc : Nat.choose 16 8 = 12870 :=
    choose_eq_of_desc (by norm_num [Nat.descFactorial, Nat.factorial])
  have h := permOptLen_even (m := 8) (by omega)
  rw [show 2 * 8 = 16 by norm_num, hc, permOptLen_8] at h; simpa using h

/-- Exact value `f(17) = 892371480`. -/
theorem permOptLen_17 : permOptLen 17 = 892371480 := by
  have hc : Nat.choose 17 8 = 24310 :=
    choose_eq_of_desc (by norm_num [Nat.descFactorial, Nat.factorial])
  have h := permOptLen_odd (m := 8) (by omega)
  rw [show 2 * 8 + 1 = 17 by norm_num, hc, permOptLen_8, permOptLen_9] at h; simpa using h

/-- Exact value `f(18) = 2916033120`. -/
theorem permOptLen_18 : permOptLen 18 = 2916033120 := by
  have hc : Nat.choose 18 9 = 48620 :=
    choose_eq_of_desc (by norm_num [Nat.descFactorial, Nat.factorial])
  have h := permOptLen_even (m := 9) (by omega)
  rw [show 2 * 9 = 18 by norm_num, hc, permOptLen_9] at h; simpa using h

/-- Exact value `f(19) = 11616348744`. -/
theorem permOptLen_19 : permOptLen 19 = 11616348744 := by
  have hc : Nat.choose 19 9 = 92378 :=
    choose_eq_of_desc (by norm_num [Nat.descFactorial, Nat.factorial])
  have h := permOptLen_odd (m := 9) (by omega)
  rw [show 2 * 9 + 1 = 19 by norm_num, hc, permOptLen_9, permOptLen_10] at h; simpa using h

/-- Exact value `f(20) = 35384469120`. -/
theorem permOptLen_20 : permOptLen 20 = 35384469120 := by
  have hc : Nat.choose 20 10 = 184756 :=
    choose_eq_of_desc (by norm_num [Nat.descFactorial, Nat.factorial])
  have h := permOptLen_even (m := 10) (by omega)
  rw [show 2 * 10 = 20 by norm_num, hc, permOptLen_10] at h; simpa using h

/-- Exact value `f(21) = 162510369840`. -/
theorem permOptLen_21 : permOptLen 21 = 162510369840 := by
  have hc : Nat.choose 21 10 = 352716 :=
    choose_eq_of_desc (by norm_num [Nat.descFactorial, Nat.factorial])
  have h := permOptLen_odd (m := 10) (by omega)
  rw [show 2 * 10 + 1 = 21 by norm_num, hc, permOptLen_10, permOptLen_11] at h; simpa using h

/-- Exact value `f(22) = 514937142720`. -/
theorem permOptLen_22 : permOptLen 22 = 514937142720 := by
  have hc : Nat.choose 22 11 = 705432 :=
    choose_eq_of_desc (by norm_num [Nat.descFactorial, Nat.factorial])
  have h := permOptLen_even (m := 11) (by omega)
  rw [show 2 * 11 = 22 by norm_num, hc, permOptLen_11] at h; simpa using h

/-- Exact value `f(23) = 1992665514840`. -/
theorem permOptLen_23 : permOptLen 23 = 1992665514840 := by
  have hc : Nat.choose 23 11 = 1352078 :=
    choose_eq_of_desc (by norm_num [Nat.descFactorial, Nat.factorial])
  have h := permOptLen_odd (m := 11) (by omega)
  rw [show 2 * 11 + 1 = 23 by norm_num, hc, permOptLen_11, permOptLen_12] at h; simpa using h

/-- Exact value `f(24) = 5996736345600`. -/
theorem permOptLen_24 : permOptLen 24 = 5996736345600 := by
  have hc : Nat.choose 24 12 = 2704156 :=
    choose_eq_of_desc (by norm_num [Nat.descFactorial, Nat.factorial])
  have h := permOptLen_even (m := 12) (by omega)
  rw [show 2 * 12 = 24 by norm_num, hc, permOptLen_12] at h; simpa using h

/-- Exact value `f(25) = 30797112654000`. -/
theorem permOptLen_25 : permOptLen 25 = 30797112654000 := by
  have hc : Nat.choose 25 12 = 5200300 :=
    choose_eq_of_desc (by norm_num [Nat.descFactorial, Nat.factorial])
  have h := permOptLen_odd (m := 12) (by omega)
  rw [show 2 * 12 + 1 = 25 by norm_num, hc, permOptLen_12, permOptLen_13] at h; simpa using h

/-- Exact value `f(26) = 100124080056000`. -/
theorem permOptLen_26 : permOptLen 26 = 100124080056000 := by
  have hc : Nat.choose 26 13 = 10400600 :=
    choose_eq_of_desc (by norm_num [Nat.descFactorial, Nat.factorial])
  have h := permOptLen_even (m := 13) (by omega)
  rw [show 2 * 13 = 26 by norm_num, hc, permOptLen_13] at h; simpa using h

/-- Exact value `f(27) = 400132997550000`. -/
theorem permOptLen_27 : permOptLen 27 = 400132997550000 := by
  have hc : Nat.choose 27 13 = 20058300 :=
    choose_eq_of_desc (by norm_num [Nat.descFactorial, Nat.factorial])
  have h := permOptLen_odd (m := 13) (by omega)
  rw [show 2 * 13 + 1 = 27 by norm_num, hc, permOptLen_13, permOptLen_14] at h; simpa using h

/-- Exact value `f(28) = 1214339109984000`. -/
theorem permOptLen_28 : permOptLen 28 = 1214339109984000 := by
  have hc : Nat.choose 28 14 = 40116600 :=
    choose_eq_of_desc (by norm_num [Nat.descFactorial, Nat.factorial])
  have h := permOptLen_even (m := 14) (by omega)
  rw [show 2 * 14 = 28 by norm_num, hc, permOptLen_14] at h; simpa using h

/-- Exact value `f(29) = 5628244928506200`. -/
theorem permOptLen_29 : permOptLen 29 = 5628244928506200 := by
  have hc : Nat.choose 29 14 = 77558760 :=
    choose_eq_of_desc (by norm_num [Nat.descFactorial, Nat.factorial])
  have h := permOptLen_odd (m := 14) (by omega)
  rw [show 2 * 14 + 1 = 29 by norm_num, hc, permOptLen_14, permOptLen_15] at h; simpa using h

/-- Exact value `f(30) = 17817535155420000`. -/
theorem permOptLen_30 : permOptLen 30 = 17817535155420000 := by
  have hc : Nat.choose 30 15 = 155117520 :=
    choose_eq_of_desc (by norm_num [Nat.descFactorial, Nat.factorial])
  have h := permOptLen_even (m := 15) (by omega)
  rw [show 2 * 15 = 30 by norm_num, hc, permOptLen_15] at h; simpa using h

/-- Exact value `f(31) = 69246016223509125`. -/
theorem permOptLen_31 : permOptLen 31 = 69246016223509125 := by
  have hc : Nat.choose 31 15 = 300540195 :=
    choose_eq_of_desc (by norm_num [Nat.descFactorial, Nat.factorial])
  have h := permOptLen_odd (m := 15) (by omega)
  rw [show 2 * 15 + 1 = 31 by norm_num, hc, permOptLen_15, permOptLen_16] at h; simpa using h

/-- Exact value `f(32) = 207941116166784000`. -/
theorem permOptLen_32 : permOptLen 32 = 207941116166784000 := by
  have hc : Nat.choose 32 16 = 601080390 :=
    choose_eq_of_desc (by norm_num [Nat.descFactorial, Nat.factorial])
  have h := permOptLen_even (m := 16) (by omega)
  rw [show 2 * 16 = 32 by norm_num, hc, permOptLen_16] at h; simpa using h

/-- Exact value `f(33) = 1243047019124710800`. -/
theorem permOptLen_33 : permOptLen 33 = 1243047019124710800 := by
  have hc : Nat.choose 33 16 = 1166803110 :=
    choose_eq_of_desc (by norm_num [Nat.descFactorial, Nat.factorial])
  have h := permOptLen_odd (m := 16) (by omega)
  rw [show 2 * 16 + 1 = 33 by norm_num, hc, permOptLen_16, permOptLen_17] at h; simpa using h

/-- Lower-bound exponent `α_lo = 5/4 - (lg π) / 2` (Theorem 7, β = 2). -/
noncomputable def alphaLo : ℝ := 5 / 4 - Real.logb 2 Real.pi / 2

/-- Upper-bound exponent `α_hi = lg 5 - 3/4 - (lg π) / 2` (Theorem 7, β = 5/2). -/
noncomputable def alphaHi : ℝ := Real.logb 2 5 - 3 / 4 - Real.logb 2 Real.pi / 2

/-- Constant `√5 / (4 - √10)` in the general upper-bound induction multiplier. -/
noncomputable def upperExpConst : ℝ := Real.sqrt 5 / (4 - Real.sqrt 10)

/-- Non-decreasing induction multiplier `r_n = (1/4) exp(-√5 / ((4 - √10) √n))` for the general
upper bound of Theorem 7. -/
noncomputable def upperCoeff (n : ℕ) : ℝ :=
  (1 / 4) * Real.exp (-upperExpConst / Real.sqrt (n : ℝ))

/-- Non-increasing induction multiplier `r_n = 0.195 exp(1 / (3n))` for the general lower bound
of Theorem 7. -/
noncomputable def lowerCoeff (n : ℕ) : ℝ :=
  (195 / 1000 : ℝ) * Real.exp (1 / (3 * (n : ℝ)))

/-- Certified log lower bound via `2^m * (1 + t) / (1 - t) ≤ x`. -/
private theorem log_ge_of_pow_two_ge {x : ℝ} {m : ℕ} {t lo : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hx : (2 : ℝ) ^ m * (1 + t) ≤ x * (1 - t))
    (hlo : lo ≤ (m : ℝ) * 0.6931471803 + (2 * t + 2 / 3 * t ^ 3)) :
    lo ≤ Real.log x := by
  have h1mt : 0 < 1 - t := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have hrat : (2 : ℝ) ^ m * ((1 + t) / (1 - t)) ≤ x := by
    rw [mul_div_assoc', div_le_iff₀ h1mt]; linarith
  have hlog := Real.log_le_log (by positivity) hrat
  rw [Real.log_mul (by positivity) (div_pos h1pt h1mt).ne', Real.log_pow] at hlog
  have hdeg := (log_one_add_div_one_sub_bounds_deg3 ht0 ht1).1
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hm_le : (m : ℝ) * 0.6931471803 ≤ (m : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2.le (Nat.cast_nonneg m)
  linarith

/-- Certified log upper bound via `x ≤ 2^m * (1 + t) / (1 - t)`. -/
private theorem log_le_of_pow_two_ge {x : ℝ} {m : ℕ} {t hi : ℝ}
    (hx0 : 0 < x) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hx : x * (1 - t) ≤ (2 : ℝ) ^ m * (1 + t))
    (hhi : (m : ℝ) * 0.6931471808 + (2 * t + 2 / 3 * t ^ 3 / (1 - t ^ 2)) ≤ hi) :
    Real.log x ≤ hi := by
  have h1mt : 0 < 1 - t := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have hrat : x ≤ (2 : ℝ) ^ m * ((1 + t) / (1 - t)) := by
    rw [mul_div_assoc', le_div_iff₀ h1mt]; linarith
  have hlog := Real.log_le_log hx0 hrat
  rw [Real.log_mul (by positivity) (div_pos h1pt h1mt).ne', Real.log_pow] at hlog
  have hdeg := (log_one_add_div_one_sub_bounds_deg3 ht0 ht1).2
  have hl2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hm_le : (m : ℝ) * Real.log 2 ≤ (m : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left hl2.le (Nat.cast_nonneg m)
  linarith

/-- Certified log lower bound via `2^m * (1 - t) / (1 + t) ≤ x`. -/
private theorem log_ge_of_pow_two_le {x : ℝ} {m : ℕ} {t lo : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hx : (2 : ℝ) ^ m * (1 - t) ≤ x * (1 + t))
    (hlo : lo ≤ (m : ℝ) * 0.6931471803 - (2 * t + 2 / 3 * t ^ 3 / (1 - t ^ 2))) :
    lo ≤ Real.log x := by
  have h1mt : 0 < 1 - t := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have hrat : (2 : ℝ) ^ m / ((1 + t) / (1 - t)) ≤ x := by
    rw [div_div_eq_mul_div, div_le_iff₀ h1pt]; linarith
  have hlog := Real.log_le_log (by positivity) hrat
  rw [Real.log_div (by positivity) (div_pos h1pt h1mt).ne', Real.log_pow] at hlog
  have hdeg := (log_one_add_div_one_sub_bounds_deg3 ht0 ht1).2
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hm_le : (m : ℝ) * 0.6931471803 ≤ (m : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2.le (Nat.cast_nonneg m)
  linarith

/-- Certified log upper bound via `x ≤ 2^m * (1 - t) / (1 + t)`. -/
private theorem log_le_of_pow_two_le {x : ℝ} {m : ℕ} {t hi : ℝ}
    (hx0 : 0 < x) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hx : x * (1 + t) ≤ (2 : ℝ) ^ m * (1 - t))
    (hhi : (m : ℝ) * 0.6931471808 - (2 * t + 2 / 3 * t ^ 3) ≤ hi) :
    Real.log x ≤ hi := by
  have h1mt : 0 < 1 - t := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have hrat : x ≤ (2 : ℝ) ^ m / ((1 + t) / (1 - t)) := by
    rw [div_div_eq_mul_div, le_div_iff₀ h1pt]; linarith
  have hlog := Real.log_le_log hx0 hrat
  rw [Real.log_div (by positivity) (div_pos h1pt h1mt).ne', Real.log_pow] at hlog
  have hdeg := (log_one_add_div_one_sub_bounds_deg3 ht0 ht1).1
  have hl2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hm_le : (m : ℝ) * Real.log 2 ≤ (m : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left hl2.le (Nat.cast_nonneg m)
  linarith

/-- Two-sided certified log bracket when `x ≥ 2^m`. -/
private theorem log_bracket_ge {x : ℝ} {m : ℕ} {tl th lo hi : ℝ}
    (hx0 : 0 < x) (htl0 : 0 ≤ tl) (htl1 : tl < 1) (hth0 : 0 ≤ th) (hth1 : th < 1)
    (h1 : (2 : ℝ) ^ m * (1 + tl) ≤ x * (1 - tl))
    (h2 : x * (1 - th) ≤ (2 : ℝ) ^ m * (1 + th))
    (hlo : lo ≤ (m : ℝ) * 0.6931471803 + (2 * tl + 2 / 3 * tl ^ 3))
    (hhi : (m : ℝ) * 0.6931471808 + (2 * th + 2 / 3 * th ^ 3 / (1 - th ^ 2)) ≤ hi) :
    lo ≤ Real.log x ∧ Real.log x ≤ hi :=
  ⟨log_ge_of_pow_two_ge htl0 htl1 h1 hlo, log_le_of_pow_two_ge hx0 hth0 hth1 h2 hhi⟩

/-- Two-sided certified log bracket when `x ≤ 2^m`. -/
private theorem log_bracket_le {x : ℝ} {m : ℕ} {tl th lo hi : ℝ}
    (hx0 : 0 < x) (htl0 : 0 ≤ tl) (htl1 : tl < 1) (hth0 : 0 ≤ th) (hth1 : th < 1)
    (h1 : (2 : ℝ) ^ m * (1 - th) ≤ x * (1 + th))
    (h2 : x * (1 + tl) ≤ (2 : ℝ) ^ m * (1 - tl))
    (hlo : lo ≤ (m : ℝ) * 0.6931471803 - (2 * th + 2 / 3 * th ^ 3 / (1 - th ^ 2)))
    (hhi : (m : ℝ) * 0.6931471808 - (2 * tl + 2 / 3 * tl ^ 3) ≤ hi) :
    lo ≤ Real.log x ∧ Real.log x ≤ hi :=
  ⟨log_ge_of_pow_two_le hth0 hth1 h1 hlo, log_le_of_pow_two_le hx0 htl0 htl1 h2 hhi⟩

/-- Certified rational bracket `1.144729 < ln π < 1.144731`. -/
theorem log_pi_bounds : (1.144729 : ℝ) < Real.log Real.pi ∧ Real.log Real.pi < 1.144731 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hl3_lo : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
  have hl3_hi : Real.log 3 < (1.0986122888 : ℝ) := Real.log_three_lt_d9
  have hpi_split : Real.log Real.pi = Real.log 3 + Real.log (Real.pi / 3) := by
    rw [← Real.log_mul (by norm_num) (div_pos Real.pi_pos (by norm_num)).ne']
    ring_nf
  rw [hpi_split]
  constructor
  · set t : ℝ := (3.141592 - 3) / (3.141592 + 3)
    have ht0 : 0 ≤ t := by norm_num [t]
    have ht1 : t < 1 := by norm_num [t]
    have hrat : (1 + t) / (1 - t) ≤ Real.pi / 3 := by
      have : (1 + t) / (1 - t) = 3.141592 / 3 := by norm_num [t]
      linarith
    have hlog := Real.log_le_log (by norm_num [t]) hrat
    have hdeg := (log_one_add_div_one_sub_bounds_deg3 ht0 ht1).1
    have hnum : (1.144729 : ℝ) < 1.0986122885 + (2 * t + 2 / 3 * t ^ 3) := by norm_num [t]
    linarith
  · set t : ℝ := (3.141593 - 3) / (3.141593 + 3)
    have ht0 : 0 ≤ t := by norm_num [t]
    have ht1 : t < 1 := by norm_num [t]
    have hrat : Real.pi / 3 ≤ (1 + t) / (1 - t) := by
      have : (1 + t) / (1 - t) = 3.141593 / 3 := by norm_num [t]
      linarith
    have hlog := Real.log_le_log (div_pos Real.pi_pos (by norm_num)) hrat
    have hdeg := (log_one_add_div_one_sub_bounds_deg3 ht0 ht1).2
    have hnum : (1.0986122888 : ℝ) + (2 * t + 2 / 3 * t ^ 3 / (1 - t ^ 2)) < 1.144731 := by
      norm_num [t]
    linarith

/-- Certified rational bracket `0.424251 < α_lo < 0.424253`. -/
theorem alphaLo_bounds : (0.424251 : ℝ) < alphaLo ∧ alphaLo < 0.424253 := by
  unfold alphaLo
  rw [Real.logb]
  have ⟨hpi_lo, hpi_hi⟩ := log_pi_bounds
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hq_lo : 1.144729 / 0.6931471808 < Real.log Real.pi / Real.log 2 := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; nlinarith
  have hq_hi : Real.log Real.pi / Real.log 2 < 1.144731 / 0.6931471803 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  constructor <;> linarith

/-- Certified rational bracket `0.746179 < α_hi < 0.746181`. -/
theorem alphaHi_bounds : (0.746179 : ℝ) < alphaHi ∧ alphaHi < 0.746181 := by
  unfold alphaHi
  rw [Real.logb, Real.logb]
  have ⟨hpi_lo, hpi_hi⟩ := log_pi_bounds
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hl5_lo : (1.6094379123 : ℝ) < Real.log 5 := Real.log_five_gt_d9
  have hl5_hi : Real.log 5 < (1.6094379126 : ℝ) := Real.log_five_lt_d9
  have hp_lo : 1.144729 / 0.6931471808 < Real.log Real.pi / Real.log 2 := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; nlinarith
  have hp_hi : Real.log Real.pi / Real.log 2 < 1.144731 / 0.6931471803 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have h5_lo : 1.6094379123 / 0.6931471808 < Real.log 5 / Real.log 2 := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; nlinarith
  have h5_hi : Real.log 5 / Real.log 2 < 1.6094379126 / 0.6931471803 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  constructor <;> linarith

/-- Threshold inequality `4^{α_lo} < 2`. -/
theorem four_rpow_alphaLo_lt_two : (4 : ℝ) ^ alphaLo < 2 := by
  have hα : alphaLo < 1 / 2 := by linarith [alphaLo_bounds.2]
  have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  calc (4 : ℝ) ^ alphaLo < (4 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hα
    _ = 2 := h4half

/-- Threshold inequality `4^{α_hi} < 4`. -/
theorem four_rpow_alphaHi_lt_four : (4 : ℝ) ^ alphaHi < 4 := by
  have hα : alphaHi < 1 := by linarith [alphaHi_bounds.2]
  calc (4 : ℝ) ^ alphaHi < (4 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hα
    _ = 4 := Real.rpow_one 4

/-- Certified bounds `0 < √5 / (4 - √10) < 267 / 100`. -/
theorem upperExpConst_bounds : 0 < upperExpConst ∧ upperExpConst < 267 / 100 := by
  unfold upperExpConst
  have h5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h10_lt : Real.sqrt 10 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hden_pos : 0 < 4 - Real.sqrt 10 := by linarith
  refine ⟨div_pos h5_pos hden_pos, ?_⟩
  rw [div_lt_iff₀ hden_pos]
  have hs5 : Real.sqrt 5 < 22361 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs10 : Real.sqrt 10 < 31623 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith

/-- Certified rational bracket `-1.634764 < ln(195/1000) < -1.634744`. -/
theorem log_195_div_1000_bounds :
    (-1.634764 : ℝ) < Real.log (195 / 1000 : ℝ) ∧ Real.log (195 / 1000 : ℝ) < -1.634744 := by
  have hsplit : Real.log (195 / 1000 : ℝ) = -2 * Real.log 2 - Real.log (50 / 39 : ℝ) := by
    rw [show (195 / 1000 : ℝ) = ((4 : ℝ) * (50 / 39 : ℝ))⁻¹ by norm_num, Real.log_inv,
        Real.log_mul (by norm_num) (by norm_num),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  rw [hsplit]
  have hrat : (50 / 39 : ℝ) = (1 + (11 / 89 : ℝ)) / (1 - (11 / 89 : ℝ)) := by norm_num
  rw [hrat]
  have ⟨hlo, hhi⟩ := log_one_add_div_one_sub_bounds_deg3 (t := 11 / 89) (by norm_num) (by norm_num)
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  constructor <;> linarith

/-- Key inequality `17 / 96 < ln(5 / 4)` from the lower-bound proof of Theorem 7. -/
theorem log_five_div_four_gt : (17 / 96 : ℝ) < Real.log (5 / 4 : ℝ) := by
  have hrat : (5 / 4 : ℝ) = (1 + (1 / 9 : ℝ)) / (1 - (1 / 9 : ℝ)) := by norm_num
  rw [hrat]
  have hlo := (log_one_add_div_one_sub_bounds_deg3 (t := 1 / 9) (by norm_num) (by norm_num)).1
  linarith

/-- Helper: log lower bound on `growthG alphaHi n` from a bracket `lo_n ≤ ln n ≤ hi_n`. -/
private theorem log_growthG_alphaHi_ge {n : ℕ} {lo_n hi_n : ℝ} (hn : 1 ≤ n)
    (hlo_nonneg : 0 ≤ lo_n) (hln_lo : lo_n ≤ Real.log (n : ℝ)) (hln_hi : Real.log (n : ℝ) ≤ hi_n) :
    (n : ℝ) * (2 * 0.6931471803) - hi_n ^ 2 / (4 * 0.6931471803) + 0.746179 * lo_n ≤
      Real.log (growthG alphaHi n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [log_growthG alphaHi hn_pos]
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hα := alphaHi_bounds.1
  have hsq : Real.log (n : ℝ) ^ 2 / (4 * Real.log 2) ≤ hi_n ^ 2 / (4 * 0.6931471803) := by
    have hnum : Real.log (n : ℝ) ^ 2 ≤ hi_n ^ 2 := by nlinarith
    have h1 : Real.log (n : ℝ) ^ 2 / (4 * Real.log 2) ≤ hi_n ^ 2 / (4 * Real.log 2) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    have h2 : hi_n ^ 2 / (4 * Real.log 2) ≤ hi_n ^ 2 / (4 * 0.6931471803) :=
      div_le_div_of_nonneg_left (sq_nonneg hi_n) (by norm_num) (by linarith)
    exact h1.trans h2
  have hmul_n : (n : ℝ) * (2 * 0.6931471803) ≤ (n : ℝ) * (2 * Real.log 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
  have hmul_α : (0.746179 : ℝ) * lo_n ≤ alphaHi * Real.log (n : ℝ) := by nlinarith
  rw [hlog4]
  linarith

/-- Helper: log upper bound on `growthG alphaLo n` from a bracket `lo_n ≤ ln n ≤ hi_n`. -/
private theorem log_growthG_alphaLo_le {n : ℕ} {lo_n hi_n : ℝ} (hn : 1 ≤ n)
    (hlo_nonneg : 0 ≤ lo_n) (hln_lo : lo_n ≤ Real.log (n : ℝ)) (hln_hi : Real.log (n : ℝ) ≤ hi_n) :
    Real.log (growthG alphaLo n) ≤
      (n : ℝ) * (2 * 0.6931471808) - lo_n ^ 2 / (4 * 0.6931471808) + 0.424253 * hi_n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [log_growthG alphaLo hn_pos]
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα := alphaLo_bounds.2
  have hsq : lo_n ^ 2 / (4 * 0.6931471808) ≤ Real.log (n : ℝ) ^ 2 / (4 * Real.log 2) := by
    have hnum : lo_n ^ 2 ≤ Real.log (n : ℝ) ^ 2 := by nlinarith
    have h1 : lo_n ^ 2 / (4 * 0.6931471808) ≤ lo_n ^ 2 / (4 * Real.log 2) :=
      div_le_div_of_nonneg_left (sq_nonneg lo_n) (by positivity) (by linarith)
    have h2 : lo_n ^ 2 / (4 * Real.log 2) ≤ Real.log (n : ℝ) ^ 2 / (4 * Real.log 2) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    exact h1.trans h2
  have hmul_n : (n : ℝ) * (2 * Real.log 2) ≤ (n : ℝ) * (2 * 0.6931471808) :=
    mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
  have hmul_α : alphaLo * Real.log (n : ℝ) ≤ 0.424253 * hi_n := by
    have hα0 : 0 ≤ alphaLo := by linarith [alphaLo_bounds.1]
    nlinarith
  rw [hlog4]
  linarith

/-- One-line checker for bare upper bound `f(n) ≤ (1/4) g_{α_hi}(n)`. -/
private theorem upper_bare_of_log_bounds {n : ℕ} {lo_n hi_n hi_f : ℝ} (hn : 1 ≤ n)
    (hlo_nonneg : 0 ≤ lo_n) (hln : lo_n ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ hi_n)
    (hlf_hi : Real.log (permOptLen n : ℝ) ≤ hi_f)
    (hcheck : hi_f ≤ -2 * 0.6931471808 + (n : ℝ) * (2 * 0.6931471803) -
      hi_n ^ 2 / (4 * 0.6931471803) + 0.746179 * lo_n) :
    (permOptLen n : ℝ) ≤ (1 / 4) * growthG alphaHi n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf_pos : (0 : ℝ) < (permOptLen n : ℝ) := Nat.cast_pos.mpr (permOptLen_pos hn)
  rw [← Real.log_le_log_iff hf_pos (mul_pos (by norm_num) (growthG_pos alphaHi hn_pos)),
      Real.log_mul (by norm_num) (growthG_pos alphaHi hn_pos).ne']
  have hlogq : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hg := log_growthG_alphaHi_ge hn hlo_nonneg hln.1 hln.2
  rw [hlogq]
  linarith

/-- One-line checker for inductive upper bound `f(n) ≤ upperCoeff n * g_{α_hi}(n)`. -/
private theorem upper_ind_of_log_bounds {n : ℕ} {lo_n hi_n hi_f s : ℝ} (hn : 1 ≤ n)
    (hs0 : 0 < s) (hs : s ^ 2 ≤ (n : ℝ))
    (hlo_nonneg : 0 ≤ lo_n) (hln : lo_n ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ hi_n)
    (hlf_hi : Real.log (permOptLen n : ℝ) ≤ hi_f)
    (hcheck : hi_f ≤ -2 * 0.6931471808 - (267 / 100) / s + (n : ℝ) * (2 * 0.6931471803) -
      hi_n ^ 2 / (4 * 0.6931471803) + 0.746179 * lo_n) :
    (permOptLen n : ℝ) ≤ upperCoeff n * growthG alphaHi n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf_pos : (0 : ℝ) < (permOptLen n : ℝ) := Nat.cast_pos.mpr (permOptLen_pos hn)
  have huc_pos : 0 < upperCoeff n := mul_pos (by norm_num) (Real.exp_pos _)
  rw [← Real.log_le_log_iff hf_pos (mul_pos huc_pos (growthG_pos alphaHi hn_pos)),
      Real.log_mul huc_pos.ne' (growthG_pos alphaHi hn_pos).ne']
  have hlog_uc : Real.log (upperCoeff n) = -2 * Real.log 2 - upperExpConst / Real.sqrt (n : ℝ) := by
    unfold upperCoeff
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
        one_div, Real.log_inv, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have hs_le_sq : s ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt hs0.le hn_pos.le]; exact hs
  have hc_ub : upperExpConst / Real.sqrt (n : ℝ) ≤ (267 / 100) / s := by
    have h1 : upperExpConst / Real.sqrt (n : ℝ) ≤ upperExpConst / s :=
      div_le_div_of_nonneg_left upperExpConst_bounds.1.le hs0 hs_le_sq
    have h2 : upperExpConst / s ≤ (267 / 100) / s :=
      div_le_div_of_nonneg_right upperExpConst_bounds.2.le hs0.le
    exact h1.trans h2
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hg := log_growthG_alphaHi_ge hn hlo_nonneg hln.1 hln.2
  rw [hlog_uc]
  linarith

/-- One-line checker for bare lower bound `0.195 * g_{α_lo}(n) ≤ f(n)`. -/
private theorem lower_bare_of_log_bounds {n : ℕ} {lo_n hi_n lo_f : ℝ} (hn : 1 ≤ n)
    (hlo_nonneg : 0 ≤ lo_n) (hln : lo_n ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ hi_n)
    (hlf_lo : lo_f ≤ Real.log (permOptLen n : ℝ))
    (hcheck : -1.634744 + (n : ℝ) * (2 * 0.6931471808) -
      lo_n ^ 2 / (4 * 0.6931471808) + 0.424253 * hi_n ≤ lo_f) :
    (195 / 1000 : ℝ) * growthG alphaLo n ≤ (permOptLen n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf_pos : (0 : ℝ) < (permOptLen n : ℝ) := Nat.cast_pos.mpr (permOptLen_pos hn)
  rw [← Real.log_le_log_iff (mul_pos (by norm_num) (growthG_pos alphaLo hn_pos)) hf_pos,
      Real.log_mul (by norm_num) (growthG_pos alphaLo hn_pos).ne']
  have h195 := log_195_div_1000_bounds.2
  have hg := log_growthG_alphaLo_le hn hlo_nonneg hln.1 hln.2
  linarith

/-- One-line checker for inductive lower bound `lowerCoeff n * g_{α_lo}(n) ≤ f(n)`. -/
private theorem lower_ind_of_log_bounds {n : ℕ} {lo_n hi_n lo_f : ℝ} (hn : 1 ≤ n)
    (hlo_nonneg : 0 ≤ lo_n) (hln : lo_n ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ hi_n)
    (hlf_lo : lo_f ≤ Real.log (permOptLen n : ℝ))
    (hcheck : -1.634744 + 1 / (3 * (n : ℝ)) + (n : ℝ) * (2 * 0.6931471808) -
      lo_n ^ 2 / (4 * 0.6931471808) + 0.424253 * hi_n ≤ lo_f) :
    lowerCoeff n * growthG alphaLo n ≤ (permOptLen n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf_pos : (0 : ℝ) < (permOptLen n : ℝ) := Nat.cast_pos.mpr (permOptLen_pos hn)
  have hlc_pos : 0 < lowerCoeff n := mul_pos (by norm_num) (Real.exp_pos _)
  rw [← Real.log_le_log_iff (mul_pos hlc_pos (growthG_pos alphaLo hn_pos)) hf_pos,
      Real.log_mul hlc_pos.ne' (growthG_pos alphaLo hn_pos).ne']
  have hlog_lc : Real.log (lowerCoeff n) = Real.log (195 / 1000 : ℝ) + 1 / (3 * (n : ℝ)) := by
    unfold lowerCoeff
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have h195 := log_195_div_1000_bounds.2
  have hg := log_growthG_alphaLo_le hn hlo_nonneg hln.1 hln.2
  rw [hlog_lc]
  linarith

/-! ## Section 2: Theorem 7 — Non-Asymptotic Two-Sided Bounds and Sharpness Witnesses -/

/-- Exact value `g_α(1) = 4` for every `α : ℝ`. -/
theorem growthG_one (α : ℝ) : growthG α 1 = 4 := by
  simp [growthG]

/-- Exact value `g_{α_lo}(16) = 2 * 4^16 / π^2`. -/
theorem growthG_alphaLo_16 : growthG alphaLo 16 = 2 * (4 : ℝ) ^ (16 : ℕ) / Real.pi ^ 2 := by
  have hpos1 : 0 < growthG alphaLo 16 := growthG_pos alphaLo (by norm_num)
  have hpos2 : 0 < 2 * (4 : ℝ) ^ (16 : ℕ) / Real.pi ^ 2 := by positivity
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr hpos1) (Set.mem_Ioi.mpr hpos2)
  rw [log_growthG alphaLo (by norm_num), Real.log_div (by positivity) (pow_pos Real.pi_pos 2).ne',
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
  have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  unfold alphaLo
  rw [Real.logb, h16, h4]
  push_cast
  field_simp [hl2]
  ring

/-- Exact value `g_{α_lo}(32) = 4^32 / (π^2 * √π)`. -/
theorem growthG_alphaLo_32 :
    growthG alphaLo 32 = (4 : ℝ) ^ (32 : ℕ) / (Real.pi ^ 2 * Real.sqrt Real.pi) := by
  have hpos1 : 0 < growthG alphaLo 32 := growthG_pos alphaLo (by norm_num)
  have hpos2 : 0 < (4 : ℝ) ^ (32 : ℕ) / (Real.pi ^ 2 * Real.sqrt Real.pi) := by positivity
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr hpos1) (Set.mem_Ioi.mpr hpos2)
  rw [log_growthG alphaLo (by norm_num),
      Real.log_div (by positivity) (mul_pos (pow_pos Real.pi_pos 2) (Real.sqrt_pos.mpr Real.pi_pos)).ne',
      Real.log_mul (pow_pos Real.pi_pos 2).ne' (Real.sqrt_pos.mpr Real.pi_pos).ne',
      Real.log_pow, Real.log_pow, Real.log_sqrt Real.pi_pos.le]
  have h32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  unfold alphaLo
  rw [Real.logb, h32, h4]
  push_cast
  field_simp [hl2]
  ring

/-- Even-step upper bound combining `f(2n) = 2 C(2n, n) f(n)` with Robbins' Stirling bounds. -/
private theorem upper_even_step {α r : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hfn : (permOptLen n : ℝ) ≤ r * growthG α n) :
    (permOptLen (2 * n) : ℝ) ≤
      2 * r * (stirlingApprox (2 * (n : ℝ)) / stirlingApprox n ^ 2) * growthG α n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_pos : (0 : ℝ) < (2 * n : ℕ) := Nat.cast_pos.mpr (by omega)
  have hSn_pos : 0 < stirlingApprox n := stirlingApprox_pos hn_pos
  have hS2n_pos : 0 < stirlingApprox (2 * (n : ℝ)) := stirlingApprox_pos (by positivity)
  have hch_eq : ((2 * n).choose n : ℝ) =
      ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) ^ 2) := by
    have hnat : (2 * n).choose n * n.factorial * n.factorial = (2 * n).factorial := by
      simpa [show 2 * n - n = n by omega] using
        Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    have hreal : ((2 * n).choose n : ℝ) * (n.factorial : ℝ) ^ 2 = ((2 * n).factorial : ℝ) := by
      have : ((2 * n).choose n * n.factorial * n.factorial : ℕ) = (2 * n).factorial := hnat
      exact_mod_cast (by simpa [sq, mul_assoc] using this)
    have hne : (n.factorial : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    rw [eq_div_iff hne]; exact hreal
  have hrob_top := (robbins_stirling_bounds (n := 2 * n) (by omega)).2
  have hrob_bot := (robbins_stirling_bounds (n := n) hn).1
  have hch_le : ((2 * n).choose n : ℝ) ≤
      stirlingApprox (2 * (n : ℝ)) / stirlingApprox n ^ 2 := by
    rw [hch_eq]
    have hbot_sq : Real.exp (2 / (12 * (n : ℝ) + 1)) * stirlingApprox n ^ 2 ≤
        (n.factorial : ℝ) ^ 2 := by
      have hsq := mul_self_le_mul_self (by positivity) hrob_bot
      have hexp : Real.exp (1 / (12 * (n : ℝ) + 1)) * Real.exp (1 / (12 * (n : ℝ) + 1)) =
          Real.exp (2 / (12 * (n : ℝ) + 1)) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith
    have hexp_le : Real.exp (1 / (12 * ((2 * n : ℕ) : ℝ))) ≤
        Real.exp (2 / (12 * (n : ℝ) + 1)) := by
      rw [Real.exp_le_exp]
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have htop : ((2 * n).factorial : ℝ) ≤
        Real.exp (2 / (12 * (n : ℝ) + 1)) * stirlingApprox (2 * (n : ℝ)) := by
      have hcast : stirlingApprox ((2 * n : ℕ) : ℝ) = stirlingApprox (2 * (n : ℝ)) := by push_cast; rfl
      rw [hcast] at hrob_top
      exact hrob_top.trans (mul_le_mul_of_nonneg_right hexp_le hS2n_pos.le)
    rw [div_le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) 2) (pow_pos hSn_pos 2)]
    have hmul := mul_le_mul htop hbot_sq (by positivity) (by positivity)
    have hcancel : Real.exp (2 / (12 * (n : ℝ) + 1)) *
        (((2 * n).factorial : ℝ) * stirlingApprox n ^ 2) ≤
        Real.exp (2 / (12 * (n : ℝ) + 1)) *
        (stirlingApprox (2 * (n : ℝ)) * (n.factorial : ℝ) ^ 2) := by
      calc
        Real.exp (2 / (12 * (n : ℝ) + 1)) * (((2 * n).factorial : ℝ) * stirlingApprox n ^ 2)
            = ((2 * n).factorial : ℝ) * (Real.exp (2 / (12 * (n : ℝ) + 1)) * stirlingApprox n ^ 2) := by
              ring
        _ ≤ ((2 * n).factorial : ℝ) * (n.factorial : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hbot_sq (by positivity)
        _ ≤ (Real.exp (2 / (12 * (n : ℝ) + 1)) * stirlingApprox (2 * (n : ℝ))) *
              (n.factorial : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right htop (by positivity)
        _ = Real.exp (2 / (12 * (n : ℝ) + 1)) *
              (stirlingApprox (2 * (n : ℝ)) * (n.factorial : ℝ) ^ 2) := by ring
    exact le_of_mul_le_mul_left hcancel (Real.exp_pos _)
  have hrec : (permOptLen (2 * n) : ℝ) = 2 * ((2 * n).choose n : ℝ) * (permOptLen n : ℝ) := by
    exact_mod_cast permOptLen_even hn
  rw [hrec]
  calc
    2 * ((2 * n).choose n : ℝ) * (permOptLen n : ℝ)
        ≤ 2 * (stirlingApprox (2 * (n : ℝ)) / stirlingApprox n ^ 2) * (r * growthG α n) := by
          refine mul_le_mul ?_ hfn (Nat.cast_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hch_le (by norm_num)
    _ = 2 * r * (stirlingApprox (2 * (n : ℝ)) / stirlingApprox n ^ 2) * growthG α n := by ring

/-- **Theorem 7 (Power-of-Two Upper Bound):** for every `m : ℕ`,
`f(2^m) ≤ (1 / 4) * g_{α_lo}(2^m)`, matching the general lower bound up to constant factors. -/
theorem mls19_thm7_pow_two_upper (m : ℕ) :
    (permOptLen (2 ^ m) : ℝ) ≤ (1 / 4) * growthG alphaLo (2 ^ m) := by
  induction m with
  | zero =>
    simp [growthG_one]
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hcast_m : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
    have hcast_s : (2 : ℝ) ^ (m + 1) = 2 * ((2 ^ m : ℕ) : ℝ) := by rw [hcast_m, pow_succ']
    have ih' : (permOptLen (2 ^ m) : ℝ) ≤ (1 / 4) * growthG alphaLo ((2 ^ m : ℕ) : ℝ) := by
      rwa [hcast_m]
    rw [hpow, hcast_s]
    have hstep := upper_even_step (α := alphaLo) (r := 1 / 4) (n := 2 ^ m)
      Nat.one_le_two_pow ih'
    have hlem6 := mls19_lemma6 (x := ((2 ^ m : ℕ) : ℝ)) (β := 2)
      (Nat.cast_pos.mpr Nat.one_le_two_pow) (by norm_num)
    have hα_eq : Real.logb 2 2 + 1 / 4 - Real.logb 2 Real.pi / 2 = alphaLo := by
      unfold alphaLo
      rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      ring
    rw [hα_eq] at hlem6
    calc
      (permOptLen (2 * 2 ^ m) : ℝ)
          ≤ 2 * (1 / 4) * (stirlingApprox (2 * ((2 ^ m : ℕ) : ℝ)) /
              stirlingApprox ((2 ^ m : ℕ) : ℝ) ^ 2) * growthG alphaLo ((2 ^ m : ℕ) : ℝ) := hstep
      _ = (1 / 4) * (2 * (stirlingApprox (2 * ((2 ^ m : ℕ) : ℝ)) /
              stirlingApprox ((2 ^ m : ℕ) : ℝ) ^ 2) * growthG alphaLo ((2 ^ m : ℕ) : ℝ)) := by ring
      _ = (1 / 4) * growthG alphaLo (2 * ((2 ^ m : ℕ) : ℝ)) := by rw [hlem6]

/-- Odd-step upper bound combining Robbins `(6)`, Lemma 4 (lower), and Lemma 5 (upper). -/
private theorem upper_odd_step {α r₁ r₂ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hα : 0 < α)
    (h4α : (4 : ℝ) ^ α ≤ (n : ℝ)) (hr12 : r₁ ≤ r₂) (hr2 : 0 < r₂)
    (hfn : (permOptLen n : ℝ) ≤ r₁ * growthG α n)
    (hfn1 : (permOptLen (n + 1) : ℝ) ≤ r₂ * growthG α ((n + 1 : ℕ) : ℝ)) :
    (permOptLen (2 * n + 1) : ℝ) ≤
      r₂ * Real.exp (1 / (2 * Real.sqrt (n : ℝ))) * (5 / 2) *
        (stirlingApprox (2 * ((n : ℝ) + 1 / 2)) / stirlingApprox ((n : ℝ) + 1 / 2) ^ 2) *
        growthG α ((n : ℝ) + 1 / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2n1_eq : 2 * ((n : ℝ) + 1 / 2) = ((2 * n + 1 : ℕ) : ℝ) := by push_cast; ring
  have hSn_pos : 0 < stirlingApprox n := stirlingApprox_pos hn_pos
  have hSn1_pos : 0 < stirlingApprox ((n : ℝ) + 1) := stirlingApprox_pos hn1_pos
  have hSh_pos : 0 < stirlingApprox ((n : ℝ) + 1 / 2) := stirlingApprox_pos (by positivity)
  have hS2n1_pos : 0 < stirlingApprox ((2 * n + 1 : ℕ) : ℝ) :=
    stirlingApprox_pos (Nat.cast_pos.mpr (by omega))
  have hch_eq : ((2 * n + 1).choose n : ℝ) =
      ((2 * n + 1).factorial : ℝ) / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) := by
    have hnat : (2 * n + 1).choose n * n.factorial * (n + 1).factorial = (2 * n + 1).factorial := by
      simpa [show 2 * n + 1 - n = n + 1 by omega] using
        Nat.choose_mul_factorial_mul_factorial (n := 2 * n + 1) (k := n) (by omega)
    have hreal : ((2 * n + 1).choose n : ℝ) * ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) =
        ((2 * n + 1).factorial : ℝ) := by
      have : ((2 * n + 1).choose n * n.factorial * (n + 1).factorial : ℕ) = (2 * n + 1).factorial :=
        hnat
      exact_mod_cast (by simpa [mul_assoc] using this)
    have hne : (n.factorial : ℝ) * ((n + 1).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1)))
    rw [eq_div_iff hne]; exact hreal
  have hrob_top := (robbins_stirling_bounds (n := 2 * n + 1) (by omega)).2
  have hrob_bot1 := (robbins_stirling_bounds (n := n) hn).1
  have hrob_bot2 := (robbins_stirling_bounds (n := n + 1) (by omega)).1
  have hlem4 := (mls19_lemma4 (x := (n : ℝ)) (by exact_mod_cast hn)).1
  have hch_le : ((2 * n + 1).choose n : ℝ) ≤
      stirlingApprox (2 * ((n : ℝ) + 1 / 2)) / stirlingApprox ((n : ℝ) + 1 / 2) ^ 2 := by
    rw [hch_eq, h2n1_eq]
    have hexp_le : Real.exp (1 / (12 * ((2 * n + 1 : ℕ) : ℝ))) ≤
        Real.exp (1 / (12 * (n : ℝ) + 1) + 1 / (12 * ((n + 1 : ℕ) : ℝ) + 1)) := by
      rw [Real.exp_le_exp]
      have h1 : 1 / (12 * ((2 * n + 1 : ℕ) : ℝ)) ≤ 1 / (12 * (n : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h2 : (0 : ℝ) ≤ 1 / (12 * ((n + 1 : ℕ) : ℝ) + 1) := by positivity
      linarith
    have hbot : Real.exp (1 / (12 * (n : ℝ) + 1) + 1 / (12 * ((n + 1 : ℕ) : ℝ) + 1)) *
        stirlingApprox ((n : ℝ) + 1 / 2) ^ 2 ≤
        (n.factorial : ℝ) * ((n + 1).factorial : ℝ) := by
      have hcast : stirlingApprox ((n + 1 : ℕ) : ℝ) = stirlingApprox ((n : ℝ) + 1) := by
        push_cast; rfl
      rw [hcast] at hrob_bot2
      have hmul := mul_le_mul hrob_bot1 hrob_bot2 (by positivity) (by positivity)
      rw [Real.exp_add]
      calc
        Real.exp (1 / (12 * (n : ℝ) + 1)) * Real.exp (1 / (12 * ((n + 1 : ℕ) : ℝ) + 1)) *
            stirlingApprox ((n : ℝ) + 1 / 2) ^ 2
            ≤ Real.exp (1 / (12 * (n : ℝ) + 1)) * Real.exp (1 / (12 * ((n + 1 : ℕ) : ℝ) + 1)) *
                (stirlingApprox n * stirlingApprox ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hlem4 (by positivity)
        _ = (Real.exp (1 / (12 * (n : ℝ) + 1)) * stirlingApprox n) *
              (Real.exp (1 / (12 * ((n + 1 : ℕ) : ℝ) + 1)) * stirlingApprox ((n : ℝ) + 1)) := by
              ring
        _ ≤ (n.factorial : ℝ) * ((n + 1).factorial : ℝ) := hmul
    have htop : ((2 * n + 1).factorial : ℝ) ≤
        Real.exp (1 / (12 * (n : ℝ) + 1) + 1 / (12 * ((n + 1 : ℕ) : ℝ) + 1)) *
          stirlingApprox ((2 * n + 1 : ℕ) : ℝ) :=
      hrob_top.trans (mul_le_mul_of_nonneg_right hexp_le hS2n1_pos.le)
    rw [div_le_div_iff₀
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))))
      (pow_pos hSh_pos 2)]
    set E := Real.exp (1 / (12 * (n : ℝ) + 1) + 1 / (12 * ((n + 1 : ℕ) : ℝ) + 1))
    have hcancel : E * (((2 * n + 1).factorial : ℝ) * stirlingApprox ((n : ℝ) + 1 / 2) ^ 2) ≤
        E * (stirlingApprox ((2 * n + 1 : ℕ) : ℝ) * ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) := by
      calc
        E * (((2 * n + 1).factorial : ℝ) * stirlingApprox ((n : ℝ) + 1 / 2) ^ 2)
            = ((2 * n + 1).factorial : ℝ) * (E * stirlingApprox ((n : ℝ) + 1 / 2) ^ 2) := by ring
        _ ≤ ((2 * n + 1).factorial : ℝ) * ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hbot (by positivity)
        _ ≤ (E * stirlingApprox ((2 * n + 1 : ℕ) : ℝ)) *
              ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_right htop (by positivity)
        _ = E * (stirlingApprox ((2 * n + 1 : ℕ) : ℝ) *
              ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) := by ring
    exact le_of_mul_le_mul_left hcancel (Real.exp_pos _)
  have hlem5 := (mls19_lemma5 hα h4α).2
  have hsum_le : (permOptLen n : ℝ) + (permOptLen (n + 1) : ℝ) ≤
      r₂ * (Real.exp (1 / (2 * Real.sqrt (n : ℝ))) * (5 / 2) * growthG α ((n : ℝ) + 1 / 2)) := by
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hfn1
    have h1 : (permOptLen n : ℝ) ≤ r₂ * growthG α n :=
      hfn.trans (mul_le_mul_of_nonneg_right hr12 (growthG_pos α hn_pos).le)
    calc
      (permOptLen n : ℝ) + (permOptLen (n + 1) : ℝ)
          ≤ r₂ * (growthG α n + growthG α ((n : ℝ) + 1)) := by linarith
      _ ≤ r₂ * (Real.exp (1 / (2 * Real.sqrt (n : ℝ))) * (5 / 2) * growthG α ((n : ℝ) + 1 / 2)) :=
            mul_le_mul_of_nonneg_left hlem5 hr2.le
  have hrec : (permOptLen (2 * n + 1) : ℝ) =
      ((2 * n + 1).choose n : ℝ) * ((permOptLen n : ℝ) + (permOptLen (n + 1) : ℝ)) := by
    exact_mod_cast permOptLen_odd hn
  have hS_ratio_pos : 0 < stirlingApprox (2 * ((n : ℝ) + 1 / 2)) / stirlingApprox ((n : ℝ) + 1 / 2) ^ 2 :=
    div_pos (stirlingApprox_pos (by positivity)) (pow_pos hSh_pos 2)
  rw [hrec]
  calc
    ((2 * n + 1).choose n : ℝ) * ((permOptLen n : ℝ) + (permOptLen (n + 1) : ℝ))
        ≤ (stirlingApprox (2 * ((n : ℝ) + 1 / 2)) / stirlingApprox ((n : ℝ) + 1 / 2) ^ 2) *
          (r₂ * (Real.exp (1 / (2 * Real.sqrt (n : ℝ))) * (5 / 2) * growthG α ((n : ℝ) + 1 / 2))) :=
          mul_le_mul hch_le hsum_le (by positivity) hS_ratio_pos.le
    _ = r₂ * Real.exp (1 / (2 * Real.sqrt (n : ℝ))) * (5 / 2) *
          (stirlingApprox (2 * ((n : ℝ) + 1 / 2)) / stirlingApprox ((n : ℝ) + 1 / 2) ^ 2) *
          growthG α ((n : ℝ) + 1 / 2) := by ring

/-- Monotonicity of `upperCoeff` on positive integers. -/
private theorem upperCoeff_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    upperCoeff m ≤ upperCoeff n := by
  unfold upperCoeff
  have hm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsq : Real.sqrt (m : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hmn)
  have hdiv : upperExpConst / Real.sqrt (n : ℝ) ≤ upperExpConst / Real.sqrt (m : ℝ) :=
    div_le_div_of_nonneg_left upperExpConst_bounds.1.le hm_pos hsq
  have hexp : Real.exp (-upperExpConst / Real.sqrt (m : ℝ)) ≤
      Real.exp (-upperExpConst / Real.sqrt (n : ℝ)) := by
    rw [Real.exp_le_exp]
    have h1 : -upperExpConst / Real.sqrt (m : ℝ) = -(upperExpConst / Real.sqrt (m : ℝ)) := by ring
    have h2 : -upperExpConst / Real.sqrt (n : ℝ) = -(upperExpConst / Real.sqrt (n : ℝ)) := by ring
    linarith
  linarith

/-- Odd-step multiplier inequality `upperCoeff (n + 1) * exp(1 / (2√n)) ≤ upperCoeff (2n + 1)`
for all `n ≥ 4`. -/
private theorem upperCoeff_odd_ind_step {n : ℕ} (hn : 4 ≤ n) :
    upperCoeff (n + 1) * Real.exp (1 / (2 * Real.sqrt (n : ℝ))) ≤ upperCoeff (2 * n + 1) := by
  unfold upperCoeff
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_n : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_n1 : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsq_2n : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hsq_2n1 : 0 < Real.sqrt ((2 * n + 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have h4n : ((n + 1 : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * (n : ℝ) := by
    push_cast
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsq_ratio : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ (Real.sqrt 5 / 2) * Real.sqrt (n : ℝ) := by
    have h := Real.sqrt_le_sqrt h4n
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num),
        show Real.sqrt (4 : ℝ) = 2 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num] at h
    exact h
  have h1 : upperExpConst / ((Real.sqrt 5 / 2) * Real.sqrt (n : ℝ)) ≤
      upperExpConst / Real.sqrt ((n + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left upperExpConst_bounds.1.le hsq_n1 hsq_ratio
  have h2 : upperExpConst / Real.sqrt ((2 * n + 1 : ℕ) : ℝ) ≤
      upperExpConst / Real.sqrt (2 * (n : ℝ)) := by
    apply div_le_div_of_nonneg_left upperExpConst_bounds.1.le hsq_2n
    apply Real.sqrt_le_sqrt
    push_cast; linarith
  have halg : 1 / (2 * Real.sqrt (n : ℝ)) -
      upperExpConst / ((Real.sqrt 5 / 2) * Real.sqrt (n : ℝ)) =
      -(upperExpConst / Real.sqrt (2 * (n : ℝ))) := by
    unfold upperExpConst
    have hsq5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h10 : Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have h2n_split : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
      Real.sqrt_mul (by norm_num) (n : ℝ)
    have hden : 4 - Real.sqrt 10 ≠ 0 := by
      have : Real.sqrt 10 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    rw [h2n_split]
    field_simp [hsq_n.ne', hsq5.ne', hsq2.ne', hden]
    rw [h10]
    have hsq2_eq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hneg1 : -upperExpConst / Real.sqrt ((n + 1 : ℕ) : ℝ) =
      -(upperExpConst / Real.sqrt ((n + 1 : ℕ) : ℝ)) := by ring
  have hneg2 : -upperExpConst / Real.sqrt ((2 * n + 1 : ℕ) : ℝ) =
      -(upperExpConst / Real.sqrt ((2 * n + 1 : ℕ) : ℝ)) := by ring
  linarith

/-- Certified log brackets for `n = 2..33` (excluding powers of 2 handled directly where exact). -/
private theorem log_nat_bracket_2_to_33 (n : ℕ) (hn2 : 2 ≤ n) (hn33 : n ≤ 33) :
    (n = 2 → (0.6931 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 0.6932) ∧
    (n = 3 → (1.0983 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 1.1004) ∧
    (n = 4 → (1.3862 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 1.3863) ∧
    (n = 5 → (1.6092 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 1.6113) ∧
    (n = 6 → (1.7914 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 1.7936) ∧
    (n = 7 → (1.9452 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 1.9473) ∧
    (n = 8 → (2.0794 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 2.0795) ∧
    (n = 9 → (2.1955 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 2.1976) ∧
    (n = 10 → (2.3023 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 2.3044) ∧
    (n = 11 → (2.3960 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 2.3982) ∧
    (n = 12 → (2.4845 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 2.4867) ∧
    (n = 13 → (2.5638 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 2.5659) ∧
    (n = 14 → (2.6383 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 2.6404) ∧
    (n = 15 → (2.7065 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 2.7086) ∧
    (n = 16 → (2.7725 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 2.7726) ∧
    (n = 17 → (2.8326 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 2.8347) ∧
    (n = 18 → (2.8887 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 2.8908) ∧
    (n = 19 → (2.9429 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 2.9451) ∧
    (n = 20 → (2.9955 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 2.9976) ∧
    (n = 21 → (3.0442 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 3.0463) ∧
    (n = 22 → (3.0891 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 3.0913) ∧
    (n = 23 → (3.1347 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 3.1369) ∧
    (n = 24 → (3.1777 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 3.1799) ∧
    (n = 25 → (3.2184 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 3.2206) ∧
    (n = 26 → (3.2569 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 3.2591) ∧
    (n = 27 → (3.2953 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 3.2974) ∧
    (n = 28 → (3.3315 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 3.3336) ∧
    (n = 29 → (3.3656 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 3.3677) ∧
    (n = 30 → (3.3997 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 3.4018) ∧
    (n = 31 → (3.4337 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 3.4358) ∧
    (n = 33 → (3.4957 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 3.4978) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> push_cast
  · exact log_bracket_ge (m := 1) (tl := 0) (th := 0) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_le (m := 2) (tl := 142/1000) (th := 143/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_ge (m := 2) (tl := 0) (th := 0) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_ge (m := 2) (tl := 111/1000) (th := 112/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_le (m := 3) (tl := 142/1000) (th := 143/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_le (m := 3) (tl := 66/1000) (th := 67/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_ge (m := 3) (tl := 0) (th := 0) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_ge (m := 3) (tl := 58/1000) (th := 59/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_ge (m := 3) (tl := 111/1000) (th := 112/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_ge (m := 3) (tl := 157/1000) (th := 158/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_le (m := 4) (tl := 142/1000) (th := 143/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_le (m := 4) (tl := 103/1000) (th := 104/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_le (m := 4) (tl := 66/1000) (th := 67/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_le (m := 4) (tl := 32/1000) (th := 33/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_ge (m := 4) (tl := 0) (th := 0) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_ge (m := 4) (tl := 30/1000) (th := 31/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_ge (m := 4) (tl := 58/1000) (th := 59/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_ge (m := 4) (tl := 85/1000) (th := 86/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_ge (m := 4) (tl := 111/1000) (th := 112/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_ge (m := 4) (tl := 135/1000) (th := 136/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_ge (m := 4) (tl := 157/1000) (th := 158/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_le (m := 5) (tl := 163/1000) (th := 164/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_le (m := 5) (tl := 142/1000) (th := 143/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_le (m := 5) (tl := 122/1000) (th := 123/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_le (m := 5) (tl := 103/1000) (th := 104/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_le (m := 5) (tl := 84/1000) (th := 85/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_le (m := 5) (tl := 66/1000) (th := 67/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_le (m := 5) (tl := 49/1000) (th := 50/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_le (m := 5) (tl := 32/1000) (th := 33/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_le (m := 5) (tl := 15/1000) (th := 16/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact log_bracket_ge (m := 5) (tl := 15/1000) (th := 16/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- General upper-bound induction base cases `12 ≤ n ≤ 23` for Theorem 7. -/
theorem mls19_thm7_upper_ind_base {n : ℕ} (hlo : 12 ≤ n) (hhi : n ≤ 23) :
    (permOptLen n : ℝ) ≤ upperCoeff n * growthG alphaHi n := by
  have hb := log_nat_bracket_2_to_33 n (by omega) (by omega)
  interval_cases n
  · exact upper_ind_of_log_bounds (n := 12) (s := 346/100) (hi_f := 13.9190) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (hb.2.2.2.2.2.2.2.2.2.2.1 rfl)
      (by
        rw [permOptLen_12]; push_cast
        exact log_le_of_pow_two_ge (m := 20) (t := 28/1000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · exact upper_ind_of_log_bounds (n := 13) (s := 360/100) (hi_f := 15.3875) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (hb.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
      (by
        rw [permOptLen_13]; push_cast
        exact log_le_of_pow_two_ge (m := 22) (t := 69/1000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · exact upper_ind_of_log_bounds (n := 14) (s := 374/100) (hi_f := 16.5335) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (hb.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
      (by
        rw [permOptLen_14]; push_cast
        exact log_le_of_pow_two_le (m := 24) (t := 51/1000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · exact upper_ind_of_log_bounds (n := 15) (s := 387/100) (hi_f := 17.8676) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
      (by
        rw [permOptLen_15]; push_cast
        exact log_le_of_pow_two_le (m := 26) (t := 77/1000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · exact upper_ind_of_log_bounds (n := 16) (s := 400/100) (hi_f := 18.9704) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
      (by
        rw [permOptLen_16]; push_cast
        exact log_le_of_pow_two_ge (m := 27) (t := 127/1000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · exact upper_ind_of_log_bounds (n := 17) (s := 412/100) (hi_f := 20.6099) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
      (by
        rw [permOptLen_17]; push_cast
        exact log_le_of_pow_two_le (m := 30) (t := 92/1000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · exact upper_ind_of_log_bounds (n := 18) (s := 424/100) (hi_f := 21.7940) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
      (by
        rw [permOptLen_18]; push_cast
        exact log_le_of_pow_two_ge (m := 31) (t := 152/1000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · exact upper_ind_of_log_bounds (n := 19) (s := 435/100) (hi_f := 23.1762) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
      (by
        rw [permOptLen_19]; push_cast
        exact log_le_of_pow_two_ge (m := 33) (t := 150/1000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · exact upper_ind_of_log_bounds (n := 20) (s := 447/100) (hi_f := 24.2902) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
      (by
        rw [permOptLen_20]; push_cast
        exact log_le_of_pow_two_ge (m := 35) (t := 15/1000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · exact upper_ind_of_log_bounds (n := 21) (s := 458/100) (hi_f := 25.8149) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
      (by
        rw [permOptLen_21]; push_cast
        exact log_le_of_pow_two_ge (m := 37) (t := 84/1000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · exact upper_ind_of_log_bounds (n := 22) (s := 469/100) (hi_f := 26.9688) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
      (by
        rw [permOptLen_22]; push_cast
        exact log_le_of_pow_two_le (m := 39) (t := 32/1000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · exact upper_ind_of_log_bounds (n := 23) (s := 479/100) (hi_f := 28.3210) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
      (by
        rw [permOptLen_23]; push_cast
        exact log_le_of_pow_two_le (m := 41) (t := 49/1000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

/-- General upper-bound induction `f(n) ≤ upperCoeff n * g_{α_hi}(n)` for all `n ≥ 12`. -/
theorem mls19_thm7_upper_ind :
    ∀ {n : ℕ}, 12 ≤ n → (permOptLen n : ℝ) ≤ upperCoeff n * growthG alphaHi n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hbase : n ≤ 23
    · exact mls19_thm7_upper_ind_base hn hbase
    · have hα_eq : Real.logb 2 (5 / 2 : ℝ) + 1 / 4 - Real.logb 2 Real.pi / 2 = alphaHi := by
        unfold alphaHi
        rw [Real.logb_div (by norm_num) (by norm_num),
            Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        ring
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm : 12 ≤ m := by omega
        have h2m : m + m = 2 * m := by omega
        rw [h2m]
        have hstep := upper_even_step (α := alphaHi) (r := upperCoeff m) (n := m)
          (by omega) (ih m (by omega) hm)
        have hlem6 := mls19_lemma6 (x := (m : ℝ)) (β := 5 / 2)
          (Nat.cast_pos.mpr (by omega)) (by norm_num)
        rw [hα_eq] at hlem6
        have hmono : 2 * upperCoeff m ≤ (5 / 2) * upperCoeff (2 * m) := by
          have h1 := upperCoeff_mono (by omega : 1 ≤ m) (by omega : m ≤ 2 * m)
          have hpos : 0 < upperCoeff (2 * m) := mul_pos (by norm_num) (Real.exp_pos _)
          linarith
        have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
        rw [hcast]
        have hSpos : 0 < stirlingApprox (2 * (m : ℝ)) / stirlingApprox m ^ 2 * growthG alphaHi m :=
          mul_pos (div_pos (stirlingApprox_pos (by positivity))
            (pow_pos (stirlingApprox_pos (Nat.cast_pos.mpr (by omega))) 2))
            (growthG_pos alphaHi (Nat.cast_pos.mpr (by omega)))
        calc
          (permOptLen (2 * m) : ℝ)
              ≤ (2 * upperCoeff m) *
                  (stirlingApprox (2 * (m : ℝ)) / stirlingApprox m ^ 2 * growthG alphaHi m) := by
                linarith
          _ ≤ ((5 / 2) * upperCoeff (2 * m)) *
                (stirlingApprox (2 * (m : ℝ)) / stirlingApprox m ^ 2 * growthG alphaHi m) :=
                mul_le_mul_of_nonneg_right hmono hSpos.le
          _ = upperCoeff (2 * m) * ((5 / 2) *
                (stirlingApprox (2 * (m : ℝ)) / stirlingApprox m ^ 2) * growthG alphaHi m) := by
                ring
          _ = upperCoeff (2 * m) * growthG alphaHi (2 * (m : ℝ)) := by rw [hlem6]
      · have hm : 12 ≤ m := by omega
        have h4α : (4 : ℝ) ^ alphaHi ≤ (m : ℝ) := by
          have h1 := four_rpow_alphaHi_lt_four
          have h2 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 4 ≤ m by omega)
          linarith
        have hstep := upper_odd_step (α := alphaHi) (r₁ := upperCoeff m) (r₂ := upperCoeff (m + 1))
          (n := m) (by omega) (by linarith [alphaHi_bounds.1]) h4α
          (upperCoeff_mono (by omega) (by omega)) (mul_pos (by norm_num) (Real.exp_pos _))
          (ih m (by omega) hm) (ih (m + 1) (by omega) (by omega))
        have hlem6 := mls19_lemma6 (x := (m : ℝ) + 1 / 2) (β := 5 / 2)
          (by positivity) (by norm_num)
        rw [hα_eq] at hlem6
        have hmult := upperCoeff_odd_ind_step (n := m) (by omega)
        have h2m1 : ((2 * m + 1 : ℕ) : ℝ) = 2 * ((m : ℝ) + 1 / 2) := by push_cast; ring
        have hSpos : 0 < (5 / 2) * (stirlingApprox (2 * ((m : ℝ) + 1 / 2)) /
            stirlingApprox ((m : ℝ) + 1 / 2) ^ 2) * growthG alphaHi ((m : ℝ) + 1 / 2) := by
          have h1 := stirlingApprox_pos (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1 / 2))
          have h2 := stirlingApprox_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1 / 2)
          have h3 := growthG_pos alphaHi (by positivity : (0 : ℝ) < (m : ℝ) + 1 / 2)
          positivity
        rw [h2m1]
        calc
          (permOptLen (2 * m + 1) : ℝ)
              ≤ (upperCoeff (m + 1) * Real.exp (1 / (2 * Real.sqrt (m : ℝ)))) *
                  ((5 / 2) * (stirlingApprox (2 * ((m : ℝ) + 1 / 2)) /
                    stirlingApprox ((m : ℝ) + 1 / 2) ^ 2) * growthG alphaHi ((m : ℝ) + 1 / 2)) := by
                linarith
          _ ≤ upperCoeff (2 * m + 1) *
                ((5 / 2) * (stirlingApprox (2 * ((m : ℝ) + 1 / 2)) /
                  stirlingApprox ((m : ℝ) + 1 / 2) ^ 2) * growthG alphaHi ((m : ℝ) + 1 / 2)) :=
                mul_le_mul_of_nonneg_right hmult hSpos.le
          _ = upperCoeff (2 * m + 1) * growthG alphaHi (2 * ((m : ℝ) + 1 / 2)) := by rw [hlem6]

/-- Bare general upper bound `f(n) ≤ (1 / 4) * g_{α_hi}(n)` for small `1 ≤ n < 12`. -/
theorem mls19_thm7_upper_small {n : ℕ} (hlo : 1 ≤ n) (hhi : n < 12) :
    (permOptLen n : ℝ) ≤ (1 / 4) * growthG alphaHi n := by
  by_cases h1 : n = 1
  · subst h1; simp [growthG_one]
  · have hn2 : 2 ≤ n := by omega
    have hb := log_nat_bracket_2_to_33 n hn2 (by omega)
    interval_cases n
    · exact upper_bare_of_log_bounds (n := 2) (hi_f := 1.3863) (by omega) (by norm_num) (hb.1 rfl)
        (by
          rw [permOptLen_2]; push_cast
          exact log_le_of_pow_two_ge (m := 2) (t := 0)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact upper_bare_of_log_bounds (n := 3) (hi_f := 2.7086) (by omega) (by norm_num) (hb.2.1 rfl)
        (by
          rw [permOptLen_3]; push_cast
          exact log_le_of_pow_two_le (m := 4) (t := 32/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact upper_bare_of_log_bounds (n := 4) (hi_f := 3.8730) (by omega) (by norm_num) (hb.2.2.1 rfl)
        (by
          rw [permOptLen_4]; push_cast
          exact log_le_of_pow_two_le (m := 6) (t := 142/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact upper_bare_of_log_bounds (n := 5) (hi_f := 5.2491) (by omega) (by norm_num)
        (hb.2.2.2.1 rfl)
        (by
          rw [permOptLen_5]; push_cast
          exact log_le_of_pow_two_le (m := 8) (t := 147/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact upper_bare_of_log_bounds (n := 6) (hi_f := 6.3987) (by omega) (by norm_num)
        (hb.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_6]; push_cast
          exact log_le_of_pow_two_ge (m := 9) (t := 80/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact upper_bare_of_log_bounds (n := 7) (hi_f := 7.6987) (by omega) (by norm_num)
        (hb.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_7]; push_cast
          exact log_le_of_pow_two_ge (m := 11) (t := 37/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact upper_bare_of_log_bounds (n := 8) (hi_f := 8.8143) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_8]; push_cast
          exact log_le_of_pow_two_le (m := 13) (t := 98/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact upper_bare_of_log_bounds (n := 9) (hi_f := 10.3092) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_9]; push_cast
          exact log_le_of_pow_two_le (m := 15) (t := 44/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact upper_bare_of_log_bounds (n := 10) (hi_f := 11.4711) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_10]; push_cast
          exact log_le_of_pow_two_le (m := 17) (t := 155/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact upper_bare_of_log_bounds (n := 11) (hi_f := 12.8077) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_11]; push_cast
          exact log_le_of_pow_two_ge (m := 18) (t := 164/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

/-- **Theorem 7 (General Upper Bound):** for every `n ≥ 1`,
`f(n) ≤ (1 / 4) * g_{α_hi}(n)`. -/
theorem mls19_thm7_upper {n : ℕ} (hn : 1 ≤ n) :
    (permOptLen n : ℝ) ≤ (1 / 4) * growthG alphaHi n := by
  by_cases h12 : n < 12
  · exact mls19_thm7_upper_small hn h12
  · have h := mls19_thm7_upper_ind (n := n) (by omega)
    have huc_le : upperCoeff n ≤ 1 / 4 := by
      unfold upperCoeff
      have hexp : Real.exp (-upperExpConst / Real.sqrt (n : ℝ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [upperExpConst_bounds.1])
          (Real.sqrt_nonneg _)
      linarith
    exact h.trans (mul_le_mul_of_nonneg_right huc_le
      (growthG_pos alphaHi (Nat.cast_pos.mpr (by omega))).le)

/-- Even-step lower bound combining `f(2n) = 2 C(2n, n) f(n)` with Robbins' Stirling bounds. -/
private theorem lower_even_step {α r : ℝ} {n : ℕ} (hn : 1 ≤ n) (hr : 0 < r)
    (hfn : r * growthG α n ≤ (permOptLen n : ℝ)) :
    2 * r * Real.exp (-1 / (6 * (n : ℝ))) *
      (stirlingApprox (2 * (n : ℝ)) / stirlingApprox n ^ 2) * growthG α n ≤
      (permOptLen (2 * n) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSn_pos : 0 < stirlingApprox n := stirlingApprox_pos hn_pos
  have hS2n_pos : 0 < stirlingApprox (2 * (n : ℝ)) := stirlingApprox_pos (by positivity)
  have hch_eq : ((2 * n).choose n : ℝ) =
      ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) ^ 2) := by
    have hnat : (2 * n).choose n * n.factorial * n.factorial = (2 * n).factorial := by
      simpa [show 2 * n - n = n by omega] using
        Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    have hreal : ((2 * n).choose n : ℝ) * (n.factorial : ℝ) ^ 2 = ((2 * n).factorial : ℝ) := by
      have : ((2 * n).choose n * n.factorial * n.factorial : ℕ) = (2 * n).factorial := hnat
      exact_mod_cast (by simpa [sq, mul_assoc] using this)
    have hne : (n.factorial : ℝ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    rw [eq_div_iff hne]; exact hreal
  have hrob_bot := (robbins_stirling_bounds (n := 2 * n) (by omega)).1
  have hrob_top := (robbins_stirling_bounds (n := n) hn).2
  have hch_ge : Real.exp (-1 / (6 * (n : ℝ))) *
      (stirlingApprox (2 * (n : ℝ)) / stirlingApprox n ^ 2) ≤ ((2 * n).choose n : ℝ) := by
    rw [hch_eq]
    have htop_sq : (n.factorial : ℝ) ^ 2 ≤ Real.exp (1 / (6 * (n : ℝ))) * stirlingApprox n ^ 2 := by
      have hsq := mul_self_le_mul_self (Nat.cast_nonneg _) hrob_top
      have hexp : Real.exp (1 / (12 * (n : ℝ))) * Real.exp (1 / (12 * (n : ℝ))) =
          Real.exp (1 / (6 * (n : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith
    have hcast : stirlingApprox ((2 * n : ℕ) : ℝ) = stirlingApprox (2 * (n : ℝ)) := by
      push_cast; rfl
    rw [hcast] at hrob_bot
    have hbot : stirlingApprox (2 * (n : ℝ)) ≤ ((2 * n).factorial : ℝ) := by
      have hge1 : 1 ≤ Real.exp (1 / (12 * ((2 * n : ℕ) : ℝ) + 1)) := by
        rw [Real.one_le_exp_iff]; positivity
      nlinarith
    rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hSn_pos 2)
      (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) 2)]
    have hexp_cancel : Real.exp (-1 / (6 * (n : ℝ))) * Real.exp (1 / (6 * (n : ℝ))) = 1 := by
      rw [← Real.exp_add]
      have : -1 / (6 * (n : ℝ)) + 1 / (6 * (n : ℝ)) = 0 := by ring
      rw [this, Real.exp_zero]
    calc
      Real.exp (-1 / (6 * (n : ℝ))) * stirlingApprox (2 * (n : ℝ)) * (n.factorial : ℝ) ^ 2
          ≤ Real.exp (-1 / (6 * (n : ℝ))) * stirlingApprox (2 * (n : ℝ)) *
              (Real.exp (1 / (6 * (n : ℝ))) * stirlingApprox n ^ 2) :=
            mul_le_mul_of_nonneg_left htop_sq (by positivity)
      _ = (Real.exp (-1 / (6 * (n : ℝ))) * Real.exp (1 / (6 * (n : ℝ)))) *
            (stirlingApprox (2 * (n : ℝ)) * stirlingApprox n ^ 2) := by ring
      _ = stirlingApprox (2 * (n : ℝ)) * stirlingApprox n ^ 2 := by rw [hexp_cancel, one_mul]
      _ ≤ ((2 * n).factorial : ℝ) * stirlingApprox n ^ 2 :=
            mul_le_mul_of_nonneg_right hbot (by positivity)
  have hG_pos : 0 < growthG α n := growthG_pos α hn_pos
  have hrec : (permOptLen (2 * n) : ℝ) = 2 * ((2 * n).choose n : ℝ) * (permOptLen n : ℝ) := by
    exact_mod_cast permOptLen_even hn
  rw [hrec]
  calc
    2 * r * Real.exp (-1 / (6 * (n : ℝ))) *
        (stirlingApprox (2 * (n : ℝ)) / stirlingApprox n ^ 2) * growthG α n
        = (2 * (Real.exp (-1 / (6 * (n : ℝ))) *
            (stirlingApprox (2 * (n : ℝ)) / stirlingApprox n ^ 2))) * (r * growthG α n) := by ring
    _ ≤ (2 * ((2 * n).choose n : ℝ)) * (permOptLen n : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hch_ge (by norm_num)) hfn (mul_pos hr hG_pos).le
            (by positivity)
    _ = 2 * ((2 * n).choose n : ℝ) * (permOptLen n : ℝ) := by ring

/-- Odd-step lower bound combining Robbins `(6)`, Lemma 4 (upper), and Lemma 5 (lower). -/
private theorem lower_odd_step {α r₁ r₂ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hα : 0 < α)
    (h4α : (4 : ℝ) ^ α ≤ (n : ℝ)) (hr21 : r₂ ≤ r₁) (hr2 : 0 < r₂)
    (hfn : r₁ * growthG α n ≤ (permOptLen n : ℝ))
    (hfn1 : r₂ * growthG α ((n + 1 : ℕ) : ℝ) ≤ (permOptLen (n + 1) : ℝ)) :
    r₂ * Real.exp (-1 / (2 * Real.sqrt (n : ℝ)) - 2 / (3 * (n : ℝ))) * (5 / 2) *
      (stirlingApprox (2 * ((n : ℝ) + 1 / 2)) / stirlingApprox ((n : ℝ) + 1 / 2) ^ 2) *
      growthG α ((n : ℝ) + 1 / 2) ≤
      (permOptLen (2 * n + 1) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2n1_eq : 2 * ((n : ℝ) + 1 / 2) = ((2 * n + 1 : ℕ) : ℝ) := by push_cast; ring
  have hSn_pos : 0 < stirlingApprox n := stirlingApprox_pos hn_pos
  have hSn1_pos : 0 < stirlingApprox ((n : ℝ) + 1) := stirlingApprox_pos hn1_pos
  have hSh_pos : 0 < stirlingApprox ((n : ℝ) + 1 / 2) := stirlingApprox_pos (by positivity)
  have hS2n1_pos : 0 < stirlingApprox ((2 * n + 1 : ℕ) : ℝ) :=
    stirlingApprox_pos (Nat.cast_pos.mpr (by omega))
  have hch_eq : ((2 * n + 1).choose n : ℝ) =
      ((2 * n + 1).factorial : ℝ) / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) := by
    have hnat : (2 * n + 1).choose n * n.factorial * (n + 1).factorial = (2 * n + 1).factorial := by
      simpa [show 2 * n + 1 - n = n + 1 by omega] using
        Nat.choose_mul_factorial_mul_factorial (n := 2 * n + 1) (k := n) (by omega)
    have hreal : ((2 * n + 1).choose n : ℝ) * ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) =
        ((2 * n + 1).factorial : ℝ) := by
      have : ((2 * n + 1).choose n * n.factorial * (n + 1).factorial : ℕ) = (2 * n + 1).factorial :=
        hnat
      exact_mod_cast (by simpa [mul_assoc] using this)
    have hne : (n.factorial : ℝ) * ((n + 1).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1)))
    rw [eq_div_iff hne]; exact hreal
  have hrob_bot := (robbins_stirling_bounds (n := 2 * n + 1) (by omega)).1
  have hrob_top1 := (robbins_stirling_bounds (n := n) hn).2
  have hrob_top2 := (robbins_stirling_bounds (n := n + 1) (by omega)).2
  have hlem4 := (mls19_lemma4 (x := (n : ℝ)) (by exact_mod_cast hn)).2
  have hch_ge : Real.exp (-2 / (3 * (n : ℝ))) *
      (stirlingApprox (2 * ((n : ℝ) + 1 / 2)) / stirlingApprox ((n : ℝ) + 1 / 2) ^ 2) ≤
      ((2 * n + 1).choose n : ℝ) := by
    rw [hch_eq, h2n1_eq]
    have hbot : stirlingApprox ((2 * n + 1 : ℕ) : ℝ) ≤ ((2 * n + 1).factorial : ℝ) := by
      have hge1 : 1 ≤ Real.exp (1 / (12 * ((2 * n + 1 : ℕ) : ℝ) + 1)) := by
        rw [Real.one_le_exp_iff]; positivity
      nlinarith
    have hcast : stirlingApprox ((n + 1 : ℕ) : ℝ) = stirlingApprox ((n : ℝ) + 1) := by
      push_cast; rfl
    rw [hcast] at hrob_top2
    have htop_prod : (n.factorial : ℝ) * ((n + 1).factorial : ℝ) ≤
        Real.exp (2 / (3 * (n : ℝ))) * stirlingApprox ((n : ℝ) + 1 / 2) ^ 2 := by
      have hexp_bound : 1 / (12 * (n : ℝ)) + 1 / (12 * ((n + 1 : ℕ) : ℝ)) + 1 / (2 * (n : ℝ)) ≤
          2 / (3 * (n : ℝ)) := by
        have h1 : 1 / (12 * ((n + 1 : ℕ) : ℝ)) ≤ 1 / (12 * (n : ℝ)) := by
          apply one_div_le_one_div_of_le (by positivity)
          push_cast; linarith
        have h2 : 1 / (12 * (n : ℝ)) + 1 / (12 * (n : ℝ)) + 1 / (2 * (n : ℝ)) =
            2 / (3 * (n : ℝ)) := by
          field_simp [hn_pos.ne']; ring
        linarith
      have hmul := mul_le_mul hrob_top1 hrob_top2 (Nat.cast_nonneg _) (by positivity)
      calc
        (n.factorial : ℝ) * ((n + 1).factorial : ℝ)
            ≤ (Real.exp (1 / (12 * (n : ℝ))) * Real.exp (1 / (12 * ((n + 1 : ℕ) : ℝ)))) *
                (stirlingApprox n * stirlingApprox ((n : ℝ) + 1)) := by linarith
        _ ≤ (Real.exp (1 / (12 * (n : ℝ))) * Real.exp (1 / (12 * ((n + 1 : ℕ) : ℝ)))) *
              (Real.exp (1 / (2 * (n : ℝ))) * stirlingApprox ((n : ℝ) + 1 / 2) ^ 2) :=
              mul_le_mul_of_nonneg_left hlem4 (by positivity)
        _ = Real.exp (1 / (12 * (n : ℝ)) + 1 / (12 * ((n + 1 : ℕ) : ℝ)) + 1 / (2 * (n : ℝ))) *
              stirlingApprox ((n : ℝ) + 1 / 2) ^ 2 := by
              rw [Real.exp_add, Real.exp_add]; ring
        _ ≤ Real.exp (2 / (3 * (n : ℝ))) * stirlingApprox ((n : ℝ) + 1 / 2) ^ 2 :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_bound) (by positivity)
    rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hSh_pos 2)
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
        (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))))]
    have hexp_cancel : Real.exp (-2 / (3 * (n : ℝ))) * Real.exp (2 / (3 * (n : ℝ))) = 1 := by
      rw [← Real.exp_add]
      have : -2 / (3 * (n : ℝ)) + 2 / (3 * (n : ℝ)) = 0 := by ring
      rw [this, Real.exp_zero]
    calc
      Real.exp (-2 / (3 * (n : ℝ))) * stirlingApprox ((2 * n + 1 : ℕ) : ℝ) *
          ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))
          ≤ Real.exp (-2 / (3 * (n : ℝ))) * stirlingApprox ((2 * n + 1 : ℕ) : ℝ) *
              (Real.exp (2 / (3 * (n : ℝ))) * stirlingApprox ((n : ℝ) + 1 / 2) ^ 2) :=
            mul_le_mul_of_nonneg_left htop_prod (by positivity)
      _ = (Real.exp (-2 / (3 * (n : ℝ))) * Real.exp (2 / (3 * (n : ℝ)))) *
            (stirlingApprox ((2 * n + 1 : ℕ) : ℝ) * stirlingApprox ((n : ℝ) + 1 / 2) ^ 2) := by ring
      _ = stirlingApprox ((2 * n + 1 : ℕ) : ℝ) * stirlingApprox ((n : ℝ) + 1 / 2) ^ 2 := by
            rw [hexp_cancel, one_mul]
      _ ≤ ((2 * n + 1).factorial : ℝ) * stirlingApprox ((n : ℝ) + 1 / 2) ^ 2 :=
            mul_le_mul_of_nonneg_right hbot (by positivity)
  have hlem5 := (mls19_lemma5 hα h4α).1
  have hsum_ge : r₂ * (Real.exp (-1 / (2 * Real.sqrt (n : ℝ))) * (5 / 2) *
      growthG α ((n : ℝ) + 1 / 2)) ≤ (permOptLen n : ℝ) + (permOptLen (n + 1) : ℝ) := by
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hfn1
    have h1 : r₂ * growthG α n ≤ (permOptLen n : ℝ) :=
      (mul_le_mul_of_nonneg_right hr21 (growthG_pos α hn_pos).le).trans hfn
    calc
      r₂ * (Real.exp (-1 / (2 * Real.sqrt (n : ℝ))) * (5 / 2) * growthG α ((n : ℝ) + 1 / 2))
          ≤ r₂ * (growthG α n + growthG α ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hlem5 hr2.le
      _ ≤ (permOptLen n : ℝ) + (permOptLen (n + 1) : ℝ) := by linarith
  have hrec : (permOptLen (2 * n + 1) : ℝ) =
      ((2 * n + 1).choose n : ℝ) * ((permOptLen n : ℝ) + (permOptLen (n + 1) : ℝ)) := by
    exact_mod_cast permOptLen_odd hn
  rw [hrec]
  have hexp_split : Real.exp (-1 / (2 * Real.sqrt (n : ℝ)) - 2 / (3 * (n : ℝ))) =
      Real.exp (-2 / (3 * (n : ℝ))) * Real.exp (-1 / (2 * Real.sqrt (n : ℝ))) := by
    rw [← Real.exp_add]; congr 1; ring
  have hGh_pos : 0 < growthG α ((n : ℝ) + 1 / 2) := growthG_pos α (by positivity)
  rw [hexp_split]
  calc
    r₂ * (Real.exp (-2 / (3 * (n : ℝ))) * Real.exp (-1 / (2 * Real.sqrt (n : ℝ)))) * (5 / 2) *
        (stirlingApprox (2 * ((n : ℝ) + 1 / 2)) / stirlingApprox ((n : ℝ) + 1 / 2) ^ 2) *
        growthG α ((n : ℝ) + 1 / 2)
        = (Real.exp (-2 / (3 * (n : ℝ))) * (stirlingApprox (2 * ((n : ℝ) + 1 / 2)) /
            stirlingApprox ((n : ℝ) + 1 / 2) ^ 2)) *
          (r₂ * (Real.exp (-1 / (2 * Real.sqrt (n : ℝ))) * (5 / 2) *
            growthG α ((n : ℝ) + 1 / 2))) := by ring
    _ ≤ ((2 * n + 1).choose n : ℝ) * ((permOptLen n : ℝ) + (permOptLen (n + 1) : ℝ)) :=
          mul_le_mul hch_ge hsum_ge (by positivity) (by positivity)

/-- Antitonicity of `lowerCoeff` on positive integers. -/
private theorem lowerCoeff_anti {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    lowerCoeff n ≤ lowerCoeff m := by
  unfold lowerCoeff
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  apply one_div_le_one_div_of_le (by positivity)
  have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  linarith

/-- Odd-step lower multiplier inequality for `n ≥ 16`:
`2 * lowerCoeff (2n + 1) ≤ (5/2) * lowerCoeff (n + 1) * exp(-1 / (2√n) - 2 / (3n))`. -/
private theorem lowerCoeff_odd_ind_step {n : ℕ} (hn : 16 ≤ n) :
    2 * lowerCoeff (2 * n + 1) ≤
      (5 / 2) * lowerCoeff (n + 1) * Real.exp (-1 / (2 * Real.sqrt (n : ℝ)) - 2 / (3 * (n : ℝ))) := by
  unfold lowerCoeff
  have hn_ge16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq4 : (4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have h1 : 1 / (2 * Real.sqrt (n : ℝ)) ≤ 1 / 8 := by
    rw [show (8 : ℝ) = 2 * 4 by norm_num]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2 : 5 / (6 * (n : ℝ)) ≤ 5 / 96 := by
    rw [show (96 : ℝ) = 6 * 16 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hlog54 := log_five_div_four_gt
  have h3 : 1 / (3 * ((2 * n + 1 : ℕ) : ℝ)) ≤ 1 / (6 * (n : ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    push_cast; linarith
  have h4 : (0 : ℝ) ≤ 1 / (3 * ((n + 1 : ℕ) : ℝ)) := by positivity
  have h54 : (5 / 2 : ℝ) = 2 * Real.exp (Real.log (5 / 4 : ℝ)) := by
    rw [Real.exp_log (by norm_num)]; norm_num
  have hexp_le : 1 / (3 * ((2 * n + 1 : ℕ) : ℝ)) ≤
      Real.log (5 / 4 : ℝ) + 1 / (3 * ((n + 1 : ℕ) : ℝ)) +
        (-1 / (2 * Real.sqrt (n : ℝ)) - 2 / (3 * (n : ℝ))) := by
    have hsplit : -1 / (2 * Real.sqrt (n : ℝ)) - 2 / (3 * (n : ℝ)) =
        -(1 / (2 * Real.sqrt (n : ℝ))) - 5 / (6 * (n : ℝ)) + 1 / (6 * (n : ℝ)) := by ring
    linarith
  have hE := Real.exp_le_exp.mpr hexp_le
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)] at hE
  linarith

/-- Sharp `n = 32` inductive lower bound proved directly from `g_{α_lo}(32) = 4^32 / (π^2 √π)`
with zero logarithms. -/
theorem mls19_thm7_lower_ind_32 :
    lowerCoeff 32 * growthG alphaLo 32 ≤ (permOptLen 32 : ℝ) := by
  unfold lowerCoeff
  rw [growthG_alphaLo_32, permOptLen_32]
  have hden : 0 < Real.pi ^ 2 * Real.sqrt Real.pi := by positivity
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  rw [mul_div_assoc', div_le_iff₀ hden]
  have hLHS_nonneg : 0 ≤ (195 / 1000 : ℝ) * Real.exp (1 / (3 * (32 : ℕ))) * (4 : ℝ) ^ (32 : ℕ) := by
    positivity
  have hRHS_nonneg : 0 ≤ ((207941116166784000 : ℕ) : ℝ) * (Real.pi ^ 2 * Real.sqrt Real.pi) := by
    positivity
  rw [← sq_le_sq₀ hLHS_nonneg hRHS_nonneg]
  have hexp_sq : Real.exp (1 / (3 * ((32 : ℕ) : ℝ))) ^ 2 = Real.exp (1 / 48) := by
    rw [sq, ← Real.exp_add]; congr 1; norm_num
  have hexp_ub : Real.exp (1 / 48 : ℝ) ≤ 1 + 1 / 48 + (1 / 48 : ℝ) ^ 2 :=
    exp_le_one_add_add_sq (by norm_num) (by norm_num)
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi5 : (3.141592 : ℝ) ^ 5 ≤ Real.pi ^ 5 :=
    pow_le_pow_left₀ (by norm_num) hpi_lo.le 5
  have hLHS_eq : ((195 / 1000 : ℝ) * Real.exp (1 / (3 * ((32 : ℕ) : ℝ))) * (4 : ℝ) ^ (32 : ℕ)) ^ 2 =
      (195 / 1000 : ℝ) ^ 2 * Real.exp (1 / 48) * ((4 : ℝ) ^ (32 : ℕ)) ^ 2 := by
    rw [mul_pow, mul_pow, hexp_sq]
  have hRHS_eq : (((207941116166784000 : ℕ) : ℝ) * (Real.pi ^ 2 * Real.sqrt Real.pi)) ^ 2 =
      ((207941116166784000 : ℕ) : ℝ) ^ 2 * Real.pi ^ 5 := by
    rw [mul_pow, mul_pow, hsq]; ring
  rw [hLHS_eq, hRHS_eq]
  have hnum : (195 / 1000 : ℝ) ^ 2 * (1 + 1 / 48 + (1 / 48 : ℝ) ^ 2) * ((4 : ℝ) ^ (32 : ℕ)) ^ 2 ≤
      ((207941116166784000 : ℕ) : ℝ) ^ 2 * (3.141592 : ℝ) ^ 5 := by norm_num
  have h1 : (195 / 1000 : ℝ) ^ 2 * Real.exp (1 / 48) * ((4 : ℝ) ^ (32 : ℕ)) ^ 2 ≤
      (195 / 1000 : ℝ) ^ 2 * (1 + 1 / 48 + (1 / 48 : ℝ) ^ 2) * ((4 : ℝ) ^ (32 : ℕ)) ^ 2 := by
    gcongr
  have h2 : ((207941116166784000 : ℕ) : ℝ) ^ 2 * (3.141592 : ℝ) ^ 5 ≤
      ((207941116166784000 : ℕ) : ℝ) ^ 2 * Real.pi ^ 5 := by
    gcongr
  linarith

/-- General lower-bound induction base cases `17 ≤ n ≤ 33` for Theorem 7. -/
theorem mls19_thm7_lower_ind_base {n : ℕ} (hlo : 17 ≤ n) (hhi : n ≤ 33) :
    lowerCoeff n * growthG alphaLo n ≤ (permOptLen n : ℝ) := by
  by_cases h32 : n = 32
  · subst h32; exact mls19_thm7_lower_ind_32
  · have hb := log_nat_bracket_2_to_33 n (by omega) (by omega)
    interval_cases n
    · exact lower_ind_of_log_bounds (n := 17) (lo_f := 20.6078) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_17]; push_cast
          exact log_ge_of_pow_two_le (m := 30) (t := 93/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_ind_of_log_bounds (n := 18) (lo_f := 21.7918) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_18]; push_cast
          exact log_ge_of_pow_two_ge (m := 31) (t := 151/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_ind_of_log_bounds (n := 19) (lo_f := 23.1740) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_19]; push_cast
          exact log_ge_of_pow_two_ge (m := 33) (t := 149/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_ind_of_log_bounds (n := 20) (lo_f := 24.2881) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_20]; push_cast
          exact log_ge_of_pow_two_ge (m := 35) (t := 14/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_ind_of_log_bounds (n := 21) (lo_f := 25.8128) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_21]; push_cast
          exact log_ge_of_pow_two_ge (m := 37) (t := 83/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_ind_of_log_bounds (n := 22) (lo_f := 26.9667) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_22]; push_cast
          exact log_ge_of_pow_two_le (m := 39) (t := 33/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_ind_of_log_bounds (n := 23) (lo_f := 28.3189) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_23]; push_cast
          exact log_ge_of_pow_two_le (m := 41) (t := 50/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_ind_of_log_bounds (n := 24) (lo_f := 29.4205) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_24]; push_cast
          exact log_ge_of_pow_two_ge (m := 42) (t := 153/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_ind_of_log_bounds (n := 25) (lo_f := 31.0574) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_25]; push_cast
          exact log_ge_of_pow_two_le (m := 45) (t := 67/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_ind_of_log_bounds (n := 26) (lo_f := 32.2366) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_26]; push_cast
          exact log_ge_of_pow_two_le (m := 47) (t := 169/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_ind_of_log_bounds (n := 27) (lo_f := 33.6208) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_27]; push_cast
          exact log_ge_of_pow_two_le (m := 49) (t := 170/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_ind_of_log_bounds (n := 28) (lo_f := 34.7313) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_28]; push_cast
          exact log_ge_of_pow_two_ge (m := 50) (t := 37/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_ind_of_log_bounds (n := 29) (lo_f := 36.2665) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_29]; push_cast
          exact log_ge_of_pow_two_ge (m := 52) (t := 111/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_ind_of_log_bounds (n := 30) (lo_f := 37.4179) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_30]; push_cast
          exact log_ge_of_pow_two_le (m := 54) (t := 6/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_ind_of_log_bounds (n := 31) (lo_f := 38.7762) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_31]; push_cast
          exact log_ge_of_pow_two_le (m := 56) (t := 20/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd rfl h32
    · exact lower_ind_of_log_bounds (n := 33) (lo_f := 41.6628) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl)
        (by
          rw [permOptLen_33]; push_cast
          exact log_ge_of_pow_two_ge (m := 60) (t := 37/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

/-- General lower-bound induction `lowerCoeff n * g_{α_lo}(n) ≤ f(n)` for all `n ≥ 17`. -/
theorem mls19_thm7_lower_ind :
    ∀ {n : ℕ}, 17 ≤ n → lowerCoeff n * growthG alphaLo n ≤ (permOptLen n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hbase : n ≤ 33
    · exact mls19_thm7_lower_ind_base hn hbase
    · have hα_eq : Real.logb 2 2 + 1 / 4 - Real.logb 2 Real.pi / 2 = alphaLo := by
        unfold alphaLo
        rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        ring
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm : 17 ≤ m := by omega
        have h2m : m + m = 2 * m := by omega
        rw [h2m]
        have hstep := lower_even_step (α := alphaLo) (r := lowerCoeff m) (n := m)
          (by omega) (mul_pos (by norm_num) (Real.exp_pos _)) (ih m (by omega) hm)
        have hlem6 := mls19_lemma6 (x := (m : ℝ)) (β := 2)
          (Nat.cast_pos.mpr (by omega)) (by norm_num)
        rw [hα_eq] at hlem6
        have hcoeff : lowerCoeff m * Real.exp (-1 / (6 * (m : ℝ))) = lowerCoeff (2 * m) := by
          unfold lowerCoeff
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hm_ne]; ring
        have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
        rw [hcast]
        calc
          lowerCoeff (2 * m) * growthG alphaLo (2 * (m : ℝ))
              = lowerCoeff (2 * m) * (2 * (stirlingApprox (2 * (m : ℝ)) /
                  stirlingApprox m ^ 2) * growthG alphaLo m) := by rw [← hlem6]
          _ = 2 * (lowerCoeff m * Real.exp (-1 / (6 * (m : ℝ)))) *
                (stirlingApprox (2 * (m : ℝ)) / stirlingApprox m ^ 2) * growthG alphaLo m := by
                rw [hcoeff]; ring
          _ ≤ (permOptLen (2 * m) : ℝ) := by linarith
      · have hm : 17 ≤ m := by omega
        have h4α : (4 : ℝ) ^ alphaLo ≤ (m : ℝ) := by
          have h1 := four_rpow_alphaLo_lt_two
          have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
          linarith
        have hstep := lower_odd_step (α := alphaLo) (r₁ := lowerCoeff m) (r₂ := lowerCoeff (m + 1))
          (n := m) (by omega) (by linarith [alphaLo_bounds.1]) h4α
          (lowerCoeff_anti (by omega) (by omega)) (mul_pos (by norm_num) (Real.exp_pos _))
          (ih m (by omega) hm) (ih (m + 1) (by omega) (by omega))
        have hlem6 := mls19_lemma6 (x := (m : ℝ) + 1 / 2) (β := 2)
          (by positivity) (by norm_num)
        rw [hα_eq] at hlem6
        have hmult := lowerCoeff_odd_ind_step (n := m) (by omega)
        have h2m1 : ((2 * m + 1 : ℕ) : ℝ) = 2 * ((m : ℝ) + 1 / 2) := by push_cast; ring
        have hSpos : 0 < (stirlingApprox (2 * ((m : ℝ) + 1 / 2)) /
            stirlingApprox ((m : ℝ) + 1 / 2) ^ 2) * growthG alphaLo ((m : ℝ) + 1 / 2) := by
          have h1 := stirlingApprox_pos (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1 / 2))
          have h2 := stirlingApprox_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1 / 2)
          have h3 := growthG_pos alphaLo (by positivity : (0 : ℝ) < (m : ℝ) + 1 / 2)
          positivity
        rw [h2m1]
        calc
          lowerCoeff (2 * m + 1) * growthG alphaLo (2 * ((m : ℝ) + 1 / 2))
              = (2 * lowerCoeff (2 * m + 1)) *
                  ((stirlingApprox (2 * ((m : ℝ) + 1 / 2)) /
                    stirlingApprox ((m : ℝ) + 1 / 2) ^ 2) * growthG alphaLo ((m : ℝ) + 1 / 2)) := by
                rw [← hlem6]; ring
          _ ≤ ((5 / 2) * lowerCoeff (m + 1) *
                  Real.exp (-1 / (2 * Real.sqrt (m : ℝ)) - 2 / (3 * (m : ℝ)))) *
                ((stirlingApprox (2 * ((m : ℝ) + 1 / 2)) /
                  stirlingApprox ((m : ℝ) + 1 / 2) ^ 2) * growthG alphaLo ((m : ℝ) + 1 / 2)) :=
                mul_le_mul_of_nonneg_right hmult hSpos.le
          _ ≤ (permOptLen (2 * m + 1) : ℝ) := by linarith

/-- Bare general lower bound `0.195 * g_{α_lo}(n) ≤ f(n)` for small `1 ≤ n < 17`. -/
theorem mls19_thm7_lower_small {n : ℕ} (hlo : 1 ≤ n) (hhi : n < 17) :
    (195 / 1000 : ℝ) * growthG alphaLo n ≤ (permOptLen n : ℝ) := by
  by_cases h1 : n = 1
  · subst h1; rw [Nat.cast_one, growthG_one, permOptLen_one]; norm_num
  · have hn2 : 2 ≤ n := by omega
    have hb := log_nat_bracket_2_to_33 n hn2 (by omega)
    interval_cases n
    · exact lower_bare_of_log_bounds (n := 2) (lo_f := 1.3862) (by omega) (by norm_num) (hb.1 rfl)
        (by
          rw [permOptLen_2]; push_cast
          exact log_ge_of_pow_two_ge (m := 2) (t := 0)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_bare_of_log_bounds (n := 3) (lo_f := 2.7065) (by omega) (by norm_num) (hb.2.1 rfl)
        (by
          rw [permOptLen_3]; push_cast
          exact log_ge_of_pow_two_le (m := 4) (t := 33/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_bare_of_log_bounds (n := 4) (lo_f := 3.8708) (by omega) (by norm_num) (hb.2.2.1 rfl)
        (by
          rw [permOptLen_4]; push_cast
          exact log_ge_of_pow_two_le (m := 6) (t := 143/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_bare_of_log_bounds (n := 5) (lo_f := 5.2469) (by omega) (by norm_num)
        (hb.2.2.2.1 rfl)
        (by
          rw [permOptLen_5]; push_cast
          exact log_ge_of_pow_two_le (m := 8) (t := 148/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_bare_of_log_bounds (n := 6) (lo_f := 6.3966) (by omega) (by norm_num)
        (hb.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_6]; push_cast
          exact log_ge_of_pow_two_ge (m := 9) (t := 79/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_bare_of_log_bounds (n := 7) (lo_f := 7.6966) (by omega) (by norm_num)
        (hb.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_7]; push_cast
          exact log_ge_of_pow_two_ge (m := 11) (t := 36/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_bare_of_log_bounds (n := 8) (lo_f := 8.8122) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_8]; push_cast
          exact log_ge_of_pow_two_le (m := 13) (t := 99/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_bare_of_log_bounds (n := 9) (lo_f := 10.3071) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_9]; push_cast
          exact log_ge_of_pow_two_le (m := 15) (t := 45/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_bare_of_log_bounds (n := 10) (lo_f := 11.4689) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_10]; push_cast
          exact log_ge_of_pow_two_le (m := 17) (t := 156/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_bare_of_log_bounds (n := 11) (lo_f := 12.8055) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_11]; push_cast
          exact log_ge_of_pow_two_ge (m := 18) (t := 163/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_bare_of_log_bounds (n := 12) (lo_f := 13.9169) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_12]; push_cast
          exact log_ge_of_pow_two_ge (m := 20) (t := 27/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_bare_of_log_bounds (n := 13) (lo_f := 15.3854) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_13]; push_cast
          exact log_ge_of_pow_two_ge (m := 22) (t := 68/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_bare_of_log_bounds (n := 14) (lo_f := 16.5314) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_14]; push_cast
          exact log_ge_of_pow_two_le (m := 24) (t := 52/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_bare_of_log_bounds (n := 15) (lo_f := 17.8655) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_15]; push_cast
          exact log_ge_of_pow_two_le (m := 26) (t := 78/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact lower_bare_of_log_bounds (n := 16) (lo_f := 18.9683) (by omega) (by norm_num)
        (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
        (by
          rw [permOptLen_16]; push_cast
          exact log_ge_of_pow_two_ge (m := 27) (t := 126/1000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

/-- **Theorem 7 (General Lower Bound):** for every `n ≥ 1`,
`0.195 * g_{α_lo}(n) ≤ f(n)`. -/
theorem mls19_thm7_lower {n : ℕ} (hn : 1 ≤ n) :
    (195 / 1000 : ℝ) * growthG alphaLo n ≤ (permOptLen n : ℝ) := by
  by_cases h17 : n < 17
  · exact mls19_thm7_lower_small hn h17
  · have h := mls19_thm7_lower_ind (n := n) (by omega)
    have hlc_ge : (195 / 1000 : ℝ) ≤ lowerCoeff n := by
      unfold lowerCoeff
      have hexp : 1 ≤ Real.exp (1 / (3 * (n : ℝ))) := by
        rw [Real.one_le_exp_iff]; positivity
      linarith
    exact (mul_le_mul_of_nonneg_right hlc_ge
      (growthG_pos alphaLo (Nat.cast_pos.mpr (by omega))).le).trans h

/-- **Theorem 7 (Molina Lovett–Shallit 2019, Section 5):** for every `n ≥ 1`,
`0.195 g_{α_lo}(n) ≤ f(n) ≤ (1/4) g_{α_hi}(n)`, and for every power of two `2^m`,
`f(2^m) ≤ (1/4) g_{α_lo}(2^m)`. -/
theorem mls19_thm7 :
    (∀ n : ℕ, 1 ≤ n →
      (195 / 1000 : ℝ) * growthG alphaLo n ≤ (permOptLen n : ℝ) ∧
      (permOptLen n : ℝ) ≤ (1 / 4) * growthG alphaHi n) ∧
    (∀ m : ℕ, (permOptLen (2 ^ m) : ℝ) ≤ (1 / 4) * growthG alphaLo (2 ^ m)) :=
  ⟨fun _ hn => ⟨mls19_thm7_lower hn, mls19_thm7_upper hn⟩, mls19_thm7_pow_two_upper⟩

/-- Sharpness counterexample (`n = 16` boundary): the lower induction inequality
`0.195 * e^{1/(3n)} * g_{α_lo}(n) ≤ f(n)` FAILS at `n = 16`, proving that starting the lower
induction base strictly at `17 ≤ n ≤ 33` is necessary. -/
theorem mls19_e3_n16_lower_base_fails :
    (permOptLen 16 : ℝ) < lowerCoeff 16 * growthG alphaLo 16 := by
  unfold lowerCoeff
  rw [growthG_alphaLo_16, permOptLen_16]
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi_sq : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
  have hexp_lb : 1 + 1 / 48 ≤ Real.exp (1 / (3 * ((16 : ℕ) : ℝ))) := by
    have h := Real.add_one_le_exp (1 / 48 : ℝ)
    convert h using 1
    · ring
    · congr 1; norm_num
  rw [mul_div_assoc', lt_div_iff₀ (pow_pos Real.pi_pos 2)]
  have h1 : ((172972800 : ℕ) : ℝ) * Real.pi ^ 2 <
      ((172972800 : ℕ) : ℝ) * (3.141593 : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_left hpi_sq (by norm_num)
  have h2 : ((172972800 : ℕ) : ℝ) * (3.141593 : ℝ) ^ 2 <
      (195 / 1000 : ℝ) * (1 + 1 / 48) * (2 * (4 : ℝ) ^ (16 : ℕ)) := by norm_num
  have h3 : (195 / 1000 : ℝ) * (1 + 1 / 48) * (2 * (4 : ℝ) ^ (16 : ℕ)) ≤
      (195 / 1000 : ℝ) * Real.exp (1 / (3 * ((16 : ℕ) : ℝ))) * (2 * (4 : ℝ) ^ (16 : ℕ)) := by
    gcongr
  linarith

/-- Sharpness counterexample (`C = 196/1000` at `n = 32`): tightening the constant from `0.195`
to `0.196` FAILS the lower induction base at `n = 32`. -/
theorem mls19_e3_c196_n32_fails :
    (permOptLen 32 : ℝ) <
      (196 / 1000 : ℝ) * Real.exp (1 / (3 * (32 : ℝ))) * growthG alphaLo 32 := by
  rw [growthG_alphaLo_32, permOptLen_32]
  have hden : 0 < Real.pi ^ 2 * Real.sqrt Real.pi := by positivity
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  rw [mul_div_assoc', lt_div_iff₀ hden]
  have hLHS_nonneg : 0 ≤ ((207941116166784000 : ℕ) : ℝ) * (Real.pi ^ 2 * Real.sqrt Real.pi) := by
    positivity
  have hRHS_nonneg : 0 ≤ (196 / 1000 : ℝ) * Real.exp (1 / (3 * (32 : ℝ))) * (4 : ℝ) ^ (32 : ℕ) := by
    positivity
  rw [← sq_lt_sq₀ hLHS_nonneg hRHS_nonneg]
  have hexp_sq : Real.exp (1 / (3 * (32 : ℝ))) ^ 2 = Real.exp (1 / 48) := by
    rw [sq, ← Real.exp_add]; congr 1; norm_num
  have hexp_lb : 1 + 1 / 48 ≤ Real.exp (1 / 48 : ℝ) := by
    have := Real.add_one_le_exp (1 / 48 : ℝ); linarith
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi5 : Real.pi ^ 5 < (3.141593 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by norm_num)
  have hLHS_eq : (((207941116166784000 : ℕ) : ℝ) * (Real.pi ^ 2 * Real.sqrt Real.pi)) ^ 2 =
      ((207941116166784000 : ℕ) : ℝ) ^ 2 * Real.pi ^ 5 := by
    rw [mul_pow, mul_pow, hsq]; ring
  have hRHS_eq : ((196 / 1000 : ℝ) * Real.exp (1 / (3 * (32 : ℝ))) * (4 : ℝ) ^ (32 : ℕ)) ^ 2 =
      (196 / 1000 : ℝ) ^ 2 * Real.exp (1 / 48) * ((4 : ℝ) ^ (32 : ℕ)) ^ 2 := by
    rw [mul_pow, mul_pow, hexp_sq]
  rw [hLHS_eq, hRHS_eq]
  have h1 : ((207941116166784000 : ℕ) : ℝ) ^ 2 * Real.pi ^ 5 <
      ((207941116166784000 : ℕ) : ℝ) ^ 2 * (3.141593 : ℝ) ^ 5 :=
    mul_lt_mul_of_pos_left hpi5 (by norm_num)
  have h2 : ((207941116166784000 : ℕ) : ℝ) ^ 2 * (3.141593 : ℝ) ^ 5 <
      (196 / 1000 : ℝ) ^ 2 * (1 + 1 / 48) * ((4 : ℝ) ^ (32 : ℕ)) ^ 2 := by norm_num
  have h3 : (196 / 1000 : ℝ) ^ 2 * (1 + 1 / 48) * ((4 : ℝ) ^ (32 : ℕ)) ^ 2 ≤
      (196 / 1000 : ℝ) ^ 2 * Real.exp (1 / 48) * ((4 : ℝ) ^ (32 : ℕ)) ^ 2 := by
    gcongr
  linarith

/-! ## Section 3: Unconditional Lemma 1, Lemma 2, and Flagship Theorem 3 -/

/-- Analytic threshold for Lemma 1 (`n ≥ 12`): `1 < 0.195 * n^{3 - lg 5}`. -/
theorem mls19_lemma1_const_ge_12 {n : ℕ} (hn : 12 ≤ n) :
    1 < (195 / 1000 : ℝ) * (n : ℝ) ^ (3 - Real.logb 2 5) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hl5_hi : Real.log 5 < (1.6094379126 : ℝ) := Real.log_five_lt_d9
  have hexp_lo : 3 - 1.6094379126 / 0.6931471803 < 3 - Real.logb 2 5 := by
    rw [Real.logb]
    have hq : Real.log 5 / Real.log 2 < 1.6094379126 / 0.6931471803 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    linarith
  have h12_le : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog12_le : Real.log 12 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h12_le
  have hlog12_gt : (2.4849 : ℝ) < Real.log 12 := by
    have h12 : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
      rw [show (12 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow]
      push_cast; ring
    have hl3 := Real.log_three_gt_d9
    linarith
  have h195 := log_195_div_1000_bounds.1
  rw [← Real.log_lt_log_iff (by norm_num) (mul_pos (by norm_num) (Real.rpow_pos_of_pos hn_pos _)),
      Real.log_one, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hn_pos _).ne',
      Real.log_rpow hn_pos]
  have hpos_e : (0 : ℝ) < 3 - 1.6094379126 / 0.6931471803 := by norm_num
  have hmul : (3 - 1.6094379126 / 0.6931471803) * 2.4849 < (3 - Real.logb 2 5) * Real.log (n : ℝ) := by
    nlinarith
  linarith

/-- Sharpness counterexample (`n = 11`): `0.195 * 11^{3 - lg 5} < 1`, confirming that the
`n ≥ 12` threshold in Lemma 1's analytic step is exact. -/
theorem mls19_p2_2_n11_counterexample :
    (195 / 1000 : ℝ) * (11 : ℝ) ^ (3 - Real.logb 2 5) < 1 := by
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hl5_lo : (1.6094379123 : ℝ) < Real.log 5 := Real.log_five_gt_d9
  have hexp_hi : 3 - Real.logb 2 5 < 3 - 1.6094379123 / 0.6931471808 := by
    rw [Real.logb]
    have hq : 1.6094379123 / 0.6931471808 < Real.log 5 / Real.log 2 := by
      rw [div_lt_div_iff₀ (by norm_num) (Real.log_pos (by norm_num))]; nlinarith
    linarith
  have hlog11 : Real.log (11 : ℝ) ≤ 2.3982 := by
    have hb := (log_nat_bracket_2_to_33 11 (by omega) (by omega)).2.2.2.2.2.2.2.2.2.1 rfl
    exact_mod_cast hb.2
  have hlog11_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num)
  have h195 := log_195_div_1000_bounds.2
  rw [← Real.log_lt_log_iff (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)) (by norm_num),
      Real.log_one, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_rpow (by norm_num)]
  have hexp_pos : (0 : ℝ) < 3 - 1.6094379123 / 0.6931471808 := by norm_num
  have hmul : (3 - Real.logb 2 5) * Real.log 11 < (3 - 1.6094379123 / 0.6931471808) * 2.3982 := by
    nlinarith
  linarith

/-- **Lemma 1 (Small-`k` Range `1 ≤ k < n / 6` for `n ≥ 12`):** strict inequality
`f(n) < C(n, k) * (f(k) + f(n - k))`. -/
theorem mls19_lemma1_small_k_strict {n k : ℕ} (hn : 12 ≤ n) (hk1 : 1 ≤ k) (hk : 6 * k < n) :
    permOptLen n < n.choose k * (permOptLen k + permOptLen (n - k)) := by
  suffices hreal : (permOptLen n : ℝ) <
      ((n.choose k * (permOptLen k + permOptLen (n - k)) : ℕ) : ℝ) by
    exact_mod_cast hreal
  have hnk_ge : 2 ≤ n - k := by omega
  have h4α_le : (4 : ℝ) ^ alphaLo ≤ ((n - k : ℕ) : ℝ) := by
    have h1 := four_rpow_alphaLo_lt_two
    have h2 : (2 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hnk_ge
    linarith
  have hratio := growthG_ratio_le_four_pow h4α_le
    (show ((n - k : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast Nat.sub_le n k)
  have hsub_eq : (n : ℝ) - ((n - k : ℕ) : ℝ) = (k : ℝ) := by
    rw [Nat.cast_sub (by omega)]; ring
  rw [hsub_eq, Real.rpow_natCast] at hratio
  have hchoose : (n : ℝ) * (4 : ℝ) ^ (k - 1) ≤ (n.choose k : ℝ) := by
    exact_mod_cast mls19_choose_ge_mul_four_pow hn hk1 hk
  have hlo := mls19_thm7_lower (n := n - k) (by omega)
  have hhi := mls19_thm7_upper (n := n) (by omega)
  have hconst := mls19_lemma1_const_ge_12 hn
  have hfn_pos : (0 : ℝ) < (permOptLen n : ℝ) := Nat.cast_pos.mpr (permOptLen_pos (by omega))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrel_g : growthG alphaLo n = (n : ℝ) ^ (2 - Real.logb 2 5) * growthG alphaHi n := by
    unfold growthG alphaLo alphaHi
    have hpow : (n : ℝ) ^ (5 / 4 - Real.logb 2 Real.pi / 2) =
        (n : ℝ) ^ (2 - Real.logb 2 5) * (n : ℝ) ^ (Real.logb 2 5 - 3 / 4 - Real.logb 2 Real.pi / 2) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [hpow]; ring
  have hpow_comb : (n : ℝ) * (n : ℝ) ^ (2 - Real.logb 2 5) = (n : ℝ) ^ (3 - Real.logb 2 5) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have h4pow : (4 : ℝ) ^ (k - 1) * (4 : ℝ) = (4 : ℝ) ^ k := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  have hge1 : (permOptLen (n - k) : ℝ) ≤ (permOptLen k : ℝ) + (permOptLen (n - k) : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (permOptLen k)]
  have hGnk_pos : 0 < growthG alphaLo ((n - k : ℕ) : ℝ) :=
    growthG_pos alphaLo (Nat.cast_pos.mpr (by omega))
  have hchain : (195 / 1000 : ℝ) * (n : ℝ) ^ (3 - Real.logb 2 5) * (permOptLen n : ℝ) ≤
      ((n.choose k * (permOptLen k + permOptLen (n - k)) : ℕ) : ℝ) := by
    push_cast
    calc
      (195 / 1000 : ℝ) * (n : ℝ) ^ (3 - Real.logb 2 5) * (permOptLen n : ℝ)
          ≤ (195 / 1000 : ℝ) * (n : ℝ) ^ (3 - Real.logb 2 5) * ((1 / 4) * growthG alphaHi n) :=
            mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = (195 / 1000 : ℝ) * (n : ℝ) * (1 / 4) *
            ((n : ℝ) ^ (2 - Real.logb 2 5) * growthG alphaHi n) := by
            rw [← hpow_comb]; ring
      _ = (195 / 1000 : ℝ) * (n : ℝ) * (1 / 4) * growthG alphaLo n := by rw [← hrel_g]
      _ ≤ (195 / 1000 : ℝ) * (n : ℝ) * (1 / 4) * ((4 : ℝ) ^ k * growthG alphaLo ((n - k : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = ((n : ℝ) * (4 : ℝ) ^ (k - 1)) * ((195 / 1000 : ℝ) * growthG alphaLo ((n - k : ℕ) : ℝ)) := by
            rw [← h4pow]; ring
      _ ≤ (n.choose k : ℝ) * (permOptLen (n - k) : ℝ) :=
            mul_le_mul hchoose hlo (by positivity) (by positivity)
      _ ≤ (n.choose k : ℝ) * ((permOptLen k : ℝ) + (permOptLen (n - k) : ℝ)) :=
            mul_le_mul_of_nonneg_left hge1 (by positivity)
  have hstrict : (permOptLen n : ℝ) <
      (195 / 1000 : ℝ) * (n : ℝ) ^ (3 - Real.logb 2 5) * (permOptLen n : ℝ) := by
    nlinarith
  linarith

/-- Strict inequality `f(n) < C(n, k) * (f(k) + f(n - k))` for all `1 ≤ k < ⌊n / 2⌋`. -/
theorem mls19_lemma1_strict_lt_half {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk : k < n / 2) :
    permOptLen n < n.choose k * (permOptLen k + permOptLen (n - k)) := by
  by_cases h12 : n < 12
  · exact mls19_lemma1_small_strict hn h12 hk1 hk
  · by_cases h6 : 6 * k < n
    · exact mls19_lemma1_small_k_strict (by omega) hk1 h6
    · exact mls19_lemma1_mid_strict (by omega) (by omega) hk

/-- **Lemma 1 (Molina Lovett–Shallit 2019, Sections 3 & 6 — Complete with Exact Equality
Characterization):** for every `n ≥ 1` and `0 < k < n`,
`C(n, k) * (f(k) + f(n - k)) ≥ f(n)`, with equality if and only if `k = ⌊n / 2⌋` or
`k = ⌈n / 2⌉`. -/
theorem mls19_lemma1 {n k : ℕ} (hn : 1 ≤ n) (hk0 : 0 < k) (hkn : k < n) :
    permOptLen n ≤ n.choose k * (permOptLen k + permOptLen (n - k)) ∧
    (n.choose k * (permOptLen k + permOptLen (n - k)) = permOptLen n ↔
      k = n / 2 ∨ k = (n + 1) / 2) := by
  have hn2 : 2 ≤ n := by omega
  have heq_floor : n.choose (n / 2) * (permOptLen (n / 2) + permOptLen (n - n / 2)) =
      permOptLen n := by
    rw [permOptLen_of_two_le hn2, show n - n / 2 = (n + 1) / 2 by omega]
  have heq_ceil : n.choose ((n + 1) / 2) *
      (permOptLen ((n + 1) / 2) + permOptLen (n - (n + 1) / 2)) = permOptLen n := by
    rw [show n - (n + 1) / 2 = n / 2 by omega,
        show n.choose ((n + 1) / 2) = n.choose (n / 2) by
          rw [← Nat.choose_symm (by omega : n / 2 ≤ n), show n - n / 2 = (n + 1) / 2 by omega],
        add_comm, permOptLen_of_two_le hn2]
  have hstrict : k ≠ n / 2 → k ≠ (n + 1) / 2 →
      permOptLen n < n.choose k * (permOptLen k + permOptLen (n - k)) := by
    intro hne1 hne2
    by_cases hlt : k < n / 2
    · exact mls19_lemma1_strict_lt_half hn hk0 hlt
    · have hgt : (n + 1) / 2 < k := by omega
      have hsym_lt : n - k < n / 2 := by omega
      have h := mls19_lemma1_strict_lt_half hn (k := n - k) (by omega) hsym_lt
      rw [Nat.choose_symm (by omega : k ≤ n), show n - (n - k) = k by omega, add_comm] at h
      exact h
  constructor
  · by_cases h1 : k = n / 2
    · subst h1; exact heq_floor.ge
    · by_cases h2 : k = (n + 1) / 2
      · subst h2; exact heq_ceil.ge
      · exact (hstrict h1 h2).le
  · constructor
    · intro heq
      by_contra hneither
      push Not at hneither
      exact (ne_of_lt (hstrict hneither.1 hneither.2)) heq.symm
    · rintro (rfl | rfl)
      · exact heq_floor
      · exact heq_ceil

/-- Unconditional balanced-split optimality property (`BalancedSplitOptimal`). -/
theorem mls19_balancedSplitOptimal : BalancedSplitOptimal :=
  fun _ _ hn hk0 hkn => (mls19_lemma1 hn hk0 hkn).1

/-- **Unconditional Lemma 2 (Pure-`ℕ` Form):** for all `n ≥ 1` and `k ≤ n!`,
`k * f(n) ≤ n! * ℓ(n, k)`. -/
theorem mls19_lemma2_nat {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n.factorial) :
    k * permOptLen n ≤ n.factorial * minPermAlphLen n k :=
  mls19_lemma2_conditional_nat mls19_balancedSplitOptimal hn hk

/-- Exact value of the full-language minimum alphabetic length: `ℓ(n, n!) = f(n)` for `n ≥ 1`. -/
theorem minPermAlphLen_full {n : ℕ} (hn : 1 ≤ n) :
    minPermAlphLen n n.factorial = permOptLen n := by
  have hle := minPermAlphLen_le_permOptLen hn le_rfl
  have hge := Nat.le_of_mul_le_mul_left (mls19_lemma2_nat hn le_rfl) (Nat.factorial_pos n)
  omega

/-- **Unconditional Lemma 2 (Molina Lovett–Shallit 2019, Section 3 — Exact Rational/Real Form):**
for every `n ≥ 1` and `1 ≤ k ≤ n!`,
`f(n) / n! ≤ ℓ(n, n!) / n! ≤ ℓ(n, k) / k`. -/
theorem mls19_lemma2 {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk : k ≤ n.factorial) :
    (permOptLen n : ℝ) / (n.factorial : ℝ) ≤
      (minPermAlphLen n n.factorial : ℝ) / (n.factorial : ℝ) ∧
    (minPermAlphLen n n.factorial : ℝ) / (n.factorial : ℝ) ≤
      (minPermAlphLen n k : ℝ) / (k : ℝ) := by
  rw [minPermAlphLen_full hn]
  refine ⟨le_rfl, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_le_div_iff₀ hfac_pos hk_pos]
  have hnat : (k : ℝ) * (permOptLen n : ℝ) ≤ (n.factorial : ℝ) * (minPermAlphLen n k : ℝ) := by
    exact_mod_cast mls19_lemma2_nat hn hk
  linarith

/-- **Flagship Theorem 3 (Molina Lovett–Shallit 2019, Section 3):** for every `n ≥ 1`,
the divide-and-conquer regular expression `R_n = permRegexFin n` specifies `P_n`, has alphabetic
length `f(n)`, and achieves the exact minimum alphabetic length over *all* Kleene regular
expressions specifying `P_n`. -/
theorem mls19_perm_regex_optimal {n : ℕ} (hn : 1 ≤ n) :
    (permRegexFin n).matches' = permLangFin n ∧
    alphLen (permRegexFin n) = permOptLen n ∧
    ∀ E : RegularExpression (Fin n), E.matches' = permLangFin n →
      alphLen (permRegexFin n) ≤ alphLen E := by
  refine ⟨permRegexFin_matches' hn, permRegexFin_alphLen hn, ?_⟩
  intro E hE
  rw [permRegexFin_alphLen hn]
  have h := mls19_thm3_conditional_finset mls19_balancedSplitOptimal
    (S := (Finset.univ : Finset (Fin n))) (by simp [hn]) E hE
  simpa using h

/-- General finite-alphabet Theorem 3: for any nonempty linearly ordered finite alphabet `S`,
`permRegex S` specifies `permLang S` and achieves the exact minimum alphabetic length `f(|S|)`
over all Kleene regular expressions specifying `permLang S`. -/
theorem mls19_perm_regex_optimal_finset {α : Type*} [LinearOrder α] {S : Finset α}
    (hS : S.Nonempty) :
    (permRegex S).matches' = permLang S ∧
    alphLen (permRegex S) = permOptLen S.card ∧
    ∀ E : RegularExpression α, E.matches' = permLang S →
      alphLen (permRegex S) ≤ alphLen E := by
  refine ⟨permRegex_matches' hS, permRegex_alphLen hS, ?_⟩
  intro E hE
  rw [permRegex_alphLen hS]
  exact mls19_thm3_conditional_finset mls19_balancedSplitOptimal
    (Finset.one_le_card.mpr hS) E hE

end PNP.MLS19PermRegexBoundsAndOptTheorem
