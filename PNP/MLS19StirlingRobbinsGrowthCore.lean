/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Molina Lovett–Shallit (`2019`) Zero-Measure-Theory Stirling–Robbins and Growth Function Core

This module establishes all real-analytic foundations of Section 4 and equation `(6)` of Antonio
Molina Lovett and Jeffrey Shallit, *Optimal Regular Expressions for Permutations* (*ICALP 2019*,
LIPIcs Vol. 132, Art. 121, pp. 121:1–121:12, `https://doi.org/10.4230/LIPIcs.ICALP.2019.121`,
`https://doi.org/10.48550/arXiv.1812.06347`), completely free of `MeasureTheory` and interval
integrals:

1. **Elementary MVT and certified log/exp bounds (`Section 1`):** mean-value monotonicity and slope
   wrappers, certified degree-3 and degree-7 rational brackets for `ln((1 + t) / (1 - t))`,
   `exp x ≤ 1 + x + x^2` on `[0, 1/2]`, and `ln x < √x` for all `x > 0`.
2. **Recursive-antiderivative Wallis product (`Section 2`):** defines the explicit antiderivative
   family `sinInt n` of `sin^n x` with `sinInt n 0 = 0`, proves `wallisI (n + 1) ≤ wallisI n` via
   mean-value monotonicity, and derives exact factorial brackets
   `π ≤ wallisA m ^ 2 / m ≤ (1 + 1 / (2m)) * π` for all `m ≥ 1`.
3. **Robbins' Stirling bounds (`Section 3`, equation `(6)`):** combines Robbins' elementary
   telescoping inequalities for `r_n = ln(n!) - (n + 1/2) ln n + n` with the Wallis product to
   prove `e^{1/(12n+1)} S(n) ≤ n! ≤ e^{1/(12n)} S(n)` for every `n ≥ 1`.
4. **Stirling convexity and growth function `g_α` (`Section 4`):** proves Lemma 4
   (`S(x + 1/2)^2 ≤ S(x) S(x + 1) ≤ e^{1/(2x)} S(x + 1/2)^2`), the general MVT ratio bound
   `g_α(b) ≤ 4^{b - a} g_α(a)` for `4^α ≤ a ≤ b`, Lemma 5 (`g_α(x) + g_α(x + 1)` bounds), and
   Lemma 6 (`β (S(2x) / S(x)^2) g_α(x) = g_α(2x)`).
-/

set_option autoImplicit false

namespace PNP.MLS19StirlingRobbinsGrowthCore

/-! ## Section 1: Elementary MVT Helpers and Certified Log/Exp Bounds -/

/-- If `f` has a nonnegative derivative `f' x ≥ 0` on `[a, b]`, then `f a ≤ f b`. -/
theorem le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) :
    f a ≤ f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn f (Set.Icc a b) :=
      fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    have hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x :=
      fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hd
    have h0 : 0 ≤ (f b - f a) / (b - a) := hslope ▸ hnonneg c hc
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hsub : 0 ≤ f b - f a := by
      have := mul_nonneg h0 hba.le
      rwa [div_mul_cancel₀ _ hba.ne'] at this
    linarith

/-- If `f' x ≤ M` on `(a, b)`, then `f b - f a ≤ M * (b - a)`. -/
theorem sub_le_mul_sub_of_hasDerivAt_le {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hle : ∀ x ∈ Set.Ioo a b, f' x ≤ M) :
    f b - f a ≤ M * (b - a) := by
  have h := le_of_hasDerivAt_nonneg (f := fun x => M * x - f x) (f' := fun x => M - f' x) hab
    (fun x hx => by
      have h1 : HasDerivAt (fun y : ℝ => M * y) M x := by
        simpa using (hasDerivAt_id x).const_mul M
      exact h1.sub (hderiv x hx))
    (fun x hx => sub_nonneg.mpr (hle x hx))
  linarith

/-- If `m ≤ f' x` on `(a, b)`, then `m * (b - a) ≤ f b - f a`. -/
theorem mul_sub_le_sub_of_le_hasDerivAt {f f' : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hle : ∀ x ∈ Set.Ioo a b, m ≤ f' x) :
    m * (b - a) ≤ f b - f a := by
  have h := le_of_hasDerivAt_nonneg (f := fun x => f x - m * x) (f' := fun x => f' x - m) hab
    (fun x hx => by
      have h1 : HasDerivAt (fun y : ℝ => m * y) m x := by
        simpa using (hasDerivAt_id x).const_mul m
      exact (hderiv x hx).sub h1)
    (fun x hx => sub_nonneg.mpr (hle x hx))
  linarith

/-- Derivative of `t ↦ Real.log ((1 + t) / (1 - t))` on `(-1, 1)` is `2 / (1 - t ^ 2)`. -/
theorem hasDerivAt_log_one_add_div_one_sub {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt (fun u => Real.log ((1 + u) / (1 - u))) (2 / (1 - t ^ 2)) t := by
  have hpos1 : 0 < 1 + t := by linarith
  have hpos2 : 0 < 1 - t := by linarith
  have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_id t).const_add 1
  have h2 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
    · rfl
    · ring
  have hq : HasDerivAt (fun u => (1 + u) / (1 - u))
      ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
    h1.div h2 hpos2.ne'
  have hlog := hq.log (div_pos hpos1 hpos2).ne'
  convert hlog using 1
  have hne : 1 - t ^ 2 ≠ 0 := by nlinarith
  field_simp [hpos1.ne', hpos2.ne', hne]
  ring

/-- Derivative of the rational remainder `u ↦ c * u ^ m / (1 - u ^ 2)` on `(-1, 1)`. -/
private theorem hasDerivAt_pow_div_one_sub_sq {c t : ℝ} {m : ℕ}
    (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt (fun u => c * u ^ m / (1 - u ^ 2))
      (c * ((m : ℝ) * t ^ (m - 1) * (1 - t ^ 2) + 2 * t ^ (m + 1)) / (1 - t ^ 2) ^ 2) t := by
  have hden : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hnum : HasDerivAt (fun u : ℝ => c * u ^ m) (c * ((m : ℝ) * t ^ (m - 1))) t :=
    (hasDerivAt_pow m t).const_mul c
  have hbot : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(2 * t)) t := by
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) ((2 : ℕ) * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
    convert (hasDerivAt_const t (1 : ℝ)).sub hsq using 1
    ring
  convert hnum.div hbot hden using 1
  have hpow : t ^ m * t = t ^ (m + 1) := by rw [pow_succ]
  rw [← hpow]
  ring

/-- Certified degree-3 brackets for `ln((1 + t) / (1 - t))` on `[0, 1)` (used for Robbins'
Stirling bounds):
`2t + (2/3) t^3 ≤ ln((1 + t) / (1 - t)) ≤ 2t + (2/3) t^3 / (1 - t^2)`. -/
theorem log_one_add_div_one_sub_bounds_deg3 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t + 2 / 3 * t ^ 3 ≤ Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤ 2 * t + 2 / 3 * t ^ 3 / (1 - t ^ 2) := by
  constructor
  · have h := le_of_hasDerivAt_nonneg
      (f := fun u => Real.log ((1 + u) / (1 - u)) - (2 * u + 2 / 3 * u ^ 3))
      (f' := fun u => 2 / (1 - u ^ 2) - (2 + 2 * u ^ 2)) ht0
      (fun u hu => by
        have hd1 := hasDerivAt_log_one_add_div_one_sub (t := u)
          (by linarith [hu.1]) (by linarith [hu.2])
        have hd2 : HasDerivAt (fun x : ℝ => 2 * x + 2 / 3 * x ^ 3) (2 + 2 * u ^ 2) u := by
          have ha : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
            simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
          have hb : HasDerivAt (fun x : ℝ => 2 / 3 * x ^ 3) (2 / 3 * ((3 : ℕ) * u ^ 2)) u :=
            (hasDerivAt_pow 3 u).const_mul (2 / 3 : ℝ)
          convert ha.add hb using 1
          push_cast; ring
        exact hd1.sub hd2)
      (fun u hu => by
        have hden : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hident : 2 / (1 - u ^ 2) - (2 + 2 * u ^ 2) = 2 * u ^ 4 / (1 - u ^ 2) := by
          field_simp [hden.ne']; ring
        rw [hident]
        positivity)
    simp only [add_zero, sub_zero, div_one, Real.log_one, mul_zero, zero_pow (by omega : 3 ≠ 0),
      sub_self] at h
    linarith
  · have h := le_of_hasDerivAt_nonneg
      (f := fun u => (2 * u + 2 / 3 * u ^ 3 / (1 - u ^ 2)) - Real.log ((1 + u) / (1 - u)))
      (f' := fun u => (2 + (2 / 3 : ℝ) * ((3 : ℝ) * u ^ 2 * (1 - u ^ 2) + 2 * u ^ 4) /
          (1 - u ^ 2) ^ 2) - 2 / (1 - u ^ 2)) ht0
      (fun u hu => by
        have ha : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
          simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
        have hb := hasDerivAt_pow_div_one_sub_sq (c := 2 / 3) (m := 3) (t := u)
          (by linarith [hu.1]) (by linarith [hu.2])
        have hc := hasDerivAt_log_one_add_div_one_sub (t := u)
          (by linarith [hu.1]) (by linarith [hu.2])
        exact (ha.add hb).sub hc)
      (fun u hu => by
        have hden : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hident :
            (2 + (2 / 3 : ℝ) * ((3 : ℝ) * u ^ 2 * (1 - u ^ 2) + 2 * u ^ 4) / (1 - u ^ 2) ^ 2) -
              2 / (1 - u ^ 2) = 4 / 3 * u ^ 4 / (1 - u ^ 2) ^ 2 := by
          field_simp [hden.ne']; ring
        rw [hident]
        positivity)
    simp only [add_zero, sub_zero, div_one, Real.log_one, mul_zero, zero_pow (by omega : 3 ≠ 0),
      zero_div, sub_self] at h
    linarith

/-- Certified degree-7 brackets for `ln((1 + t) / (1 - t))` on `[0, 1)` (gives `< 5e-8` width on
`[0, 0.172]`, sufficient for all base-case verifications of Theorem 7). -/
theorem log_one_add_div_one_sub_bounds_deg7 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t + 2 / 3 * t ^ 3 + 2 / 5 * t ^ 5 + 2 / 7 * t ^ 7 ≤ Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤
      2 * t + 2 / 3 * t ^ 3 + 2 / 5 * t ^ 5 + 2 / 7 * t ^ 7 / (1 - t ^ 2) := by
  constructor
  · have h := le_of_hasDerivAt_nonneg
      (f := fun u => Real.log ((1 + u) / (1 - u)) -
        (2 * u + 2 / 3 * u ^ 3 + 2 / 5 * u ^ 5 + 2 / 7 * u ^ 7))
      (f' := fun u => 2 / (1 - u ^ 2) - (2 + 2 * u ^ 2 + 2 * u ^ 4 + 2 * u ^ 6)) ht0
      (fun u hu => by
        have hd1 := hasDerivAt_log_one_add_div_one_sub (t := u)
          (by linarith [hu.1]) (by linarith [hu.2])
        have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
          simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
        have h3 : HasDerivAt (fun x : ℝ => 2 / 3 * x ^ 3) (2 / 3 * ((3 : ℕ) * u ^ 2)) u :=
          (hasDerivAt_pow 3 u).const_mul (2 / 3 : ℝ)
        have h5 : HasDerivAt (fun x : ℝ => 2 / 5 * x ^ 5) (2 / 5 * ((5 : ℕ) * u ^ 4)) u :=
          (hasDerivAt_pow 5 u).const_mul (2 / 5 : ℝ)
        have h7 : HasDerivAt (fun x : ℝ => 2 / 7 * x ^ 7) (2 / 7 * ((7 : ℕ) * u ^ 6)) u :=
          (hasDerivAt_pow 7 u).const_mul (2 / 7 : ℝ)
        have hpoly : HasDerivAt
            (fun x : ℝ => 2 * x + 2 / 3 * x ^ 3 + 2 / 5 * x ^ 5 + 2 / 7 * x ^ 7)
            (2 + 2 * u ^ 2 + 2 * u ^ 4 + 2 * u ^ 6) u := by
          convert ((h1.add h3).add h5).add h7 using 1
          push_cast; ring
        exact hd1.sub hpoly)
      (fun u hu => by
        have hden : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hident : 2 / (1 - u ^ 2) - (2 + 2 * u ^ 2 + 2 * u ^ 4 + 2 * u ^ 6) =
            2 * u ^ 8 / (1 - u ^ 2) := by
          field_simp [hden.ne']; ring
        rw [hident]
        positivity)
    simp only [add_zero, sub_zero, div_one, Real.log_one, mul_zero,
      zero_pow (by omega : 3 ≠ 0), zero_pow (by omega : 5 ≠ 0), zero_pow (by omega : 7 ≠ 0),
      sub_self] at h
    linarith
  · have h := le_of_hasDerivAt_nonneg
      (f := fun u => (2 * u + 2 / 3 * u ^ 3 + 2 / 5 * u ^ 5 + 2 / 7 * u ^ 7 / (1 - u ^ 2)) -
        Real.log ((1 + u) / (1 - u)))
      (f' := fun u => (2 + 2 * u ^ 2 + 2 * u ^ 4 +
          (2 / 7 : ℝ) * ((7 : ℝ) * u ^ 6 * (1 - u ^ 2) + 2 * u ^ 8) / (1 - u ^ 2) ^ 2) -
        2 / (1 - u ^ 2)) ht0
      (fun u hu => by
        have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
          simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
        have h3 : HasDerivAt (fun x : ℝ => 2 / 3 * x ^ 3) (2 / 3 * ((3 : ℕ) * u ^ 2)) u :=
          (hasDerivAt_pow 3 u).const_mul (2 / 3 : ℝ)
        have h5 : HasDerivAt (fun x : ℝ => 2 / 5 * x ^ 5) (2 / 5 * ((5 : ℕ) * u ^ 4)) u :=
          (hasDerivAt_pow 5 u).const_mul (2 / 5 : ℝ)
        have h7 := hasDerivAt_pow_div_one_sub_sq (c := 2 / 7) (m := 7) (t := u)
          (by linarith [hu.1]) (by linarith [hu.2])
        have hlog := hasDerivAt_log_one_add_div_one_sub (t := u)
          (by linarith [hu.1]) (by linarith [hu.2])
        have hpoly : HasDerivAt
            (fun x : ℝ => 2 * x + 2 / 3 * x ^ 3 + 2 / 5 * x ^ 5 + 2 / 7 * x ^ 7 / (1 - x ^ 2))
            (2 + 2 * u ^ 2 + 2 * u ^ 4 +
              (2 / 7 : ℝ) * ((7 : ℝ) * u ^ 6 * (1 - u ^ 2) + 2 * u ^ 8) / (1 - u ^ 2) ^ 2) u := by
          convert ((h1.add h3).add h5).add h7 using 1
          push_cast; ring
        exact hpoly.sub hlog)
      (fun u hu => by
        have hden : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hident :
            (2 + 2 * u ^ 2 + 2 * u ^ 4 +
              (2 / 7 : ℝ) * ((7 : ℝ) * u ^ 6 * (1 - u ^ 2) + 2 * u ^ 8) / (1 - u ^ 2) ^ 2) -
              2 / (1 - u ^ 2) = 4 / 7 * u ^ 8 / (1 - u ^ 2) ^ 2 := by
          field_simp [hden.ne']; ring
        rw [hident]
        positivity)
    simp only [add_zero, sub_zero, div_one, Real.log_one, mul_zero,
      zero_pow (by omega : 3 ≠ 0), zero_pow (by omega : 5 ≠ 0), zero_pow (by omega : 7 ≠ 0),
      zero_div, sub_self] at h
    linarith

/-- Quadratic upper bound `exp x ≤ 1 + x + x^2` for `0 ≤ x ≤ 1 / 2`. -/
theorem exp_le_one_add_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h1 : ∀ u ∈ Set.Icc (0 : ℝ) x, Real.exp u ≤ 1 + 2 * u := by
    intro u hu
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hsub := le_of_hasDerivAt_nonneg
      (f := fun t => 1 + 2 * t - Real.exp t)
      (f' := fun t => 2 - Real.exp t) hu.1
      (fun t _ => by
        have ha : HasDerivAt (fun s => 1 + 2 * s) 2 t := by
          simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_add (1 : ℝ)
        exact ha.sub (Real.hasDerivAt_exp t))
      (fun t ht => by
        have ht_le : t ≤ Real.log 2 := by linarith [ht.2, hu.2]
        have hexp : Real.exp t ≤ 2 := by
          calc Real.exp t ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr ht_le
            _ = 2 := Real.exp_log (by norm_num)
        linarith)
    simp only [mul_zero, add_zero, Real.exp_zero, sub_self] at hsub
    linarith
  have h2 := le_of_hasDerivAt_nonneg
    (f := fun u => 1 + u + u ^ 2 - Real.exp u)
    (f' := fun u => 1 + 2 * u - Real.exp u) hx0
    (fun u _ => by
      have ha : HasDerivAt (fun t => 1 + t) 1 u := (hasDerivAt_id u).const_add 1
      have hb : HasDerivAt (fun t : ℝ => t ^ 2) ((2 : ℕ) * u ^ (2 - 1)) u := hasDerivAt_pow 2 u
      convert (ha.add hb).sub (Real.hasDerivAt_exp u) using 1
      norm_num)
    (fun u hu => sub_nonneg.mpr (h1 u (Set.Ioo_subset_Icc_self hu)))
  simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero,
    sub_self] at h2
  linarith

/-- Elementary inequality `ln x < √x` for every `x > 0` (Section 4 of Molina Lovett–Shallit
2019). -/
theorem log_lt_sqrt {x : ℝ} (hx : 0 < x) : Real.log x < Real.sqrt x := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := Real.log_le_sub_one_of_pos (div_pos hsq (by norm_num : (0 : ℝ) < 2))
  rw [Real.log_div hsq.ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_sqrt hx.le] at h1
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  linarith

/-! ## Section 2: Zero-`MeasureTheory` Recursive-Antiderivative Wallis Product -/

/-- Explicit elementary antiderivative `sinInt n x` of `(sin x)^n` satisfying `sinInt n 0 = 0`,
constructed recursively without integrals or measure theory. -/
noncomputable def sinInt : ℕ → ℝ → ℝ
  | 0, x => x
  | 1, x => 1 - Real.cos x
  | n + 2, x =>
      ((n + 1 : ℝ) / (n + 2 : ℝ)) * sinInt n x -
        (1 / (n + 2 : ℝ)) * Real.cos x * Real.sin x ^ (n + 1)

/-- Every `sinInt n` vanishes at `x = 0`. -/
theorem sinInt_zero : ∀ n : ℕ, sinInt n 0 = 0
  | 0 => rfl
  | 1 => by simp [sinInt]
  | n + 2 => by
      simp [sinInt, sinInt_zero n]

/-- Exact derivative `d/dx (sinInt n x) = (sin x)^n` for every `n : ℕ` and `x : ℝ`. -/
theorem hasDerivAt_sinInt : ∀ (n : ℕ) (x : ℝ), HasDerivAt (sinInt n) (Real.sin x ^ n) x
  | 0, x => by
      convert hasDerivAt_id x using 1
      · rfl
      · simp
  | 1, x => by
      have h : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (0 - -Real.sin x) x :=
        (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)
      convert h using 1
      · rfl
      · simp
  | n + 2, x => by
      have ih := hasDerivAt_sinInt n x
      have hterm1 : HasDerivAt (fun t => ((n + 1 : ℝ) / (n + 2 : ℝ)) * sinInt n t)
          (((n + 1 : ℝ) / (n + 2 : ℝ)) * Real.sin x ^ n) x :=
        ih.const_mul _
      have hsin_pow : HasDerivAt (fun t : ℝ => Real.sin t ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * Real.sin x ^ n * Real.cos x) x := by
        convert (Real.hasDerivAt_sin x).pow (n + 1) using 1
        simp
      have hprod : HasDerivAt (fun t : ℝ => Real.cos t * Real.sin t ^ (n + 1))
          ((-Real.sin x) * Real.sin x ^ (n + 1) +
            Real.cos x * (((n + 1 : ℕ) : ℝ) * Real.sin x ^ n * Real.cos x)) x :=
        (Real.hasDerivAt_cos x).mul hsin_pow
      have hterm2 : HasDerivAt
          (fun t : ℝ => (1 / (n + 2 : ℝ)) * Real.cos t * Real.sin t ^ (n + 1))
          ((1 / (n + 2 : ℝ)) * ((-Real.sin x) * Real.sin x ^ (n + 1) +
            Real.cos x * (((n + 1 : ℕ) : ℝ) * Real.sin x ^ n * Real.cos x))) x := by
        have := hprod.const_mul (1 / (n + 2 : ℝ))
        convert this using 1
        funext t
        ring
      have hsub : HasDerivAt (sinInt (n + 2))
          (((n + 1 : ℝ) / (n + 2 : ℝ)) * Real.sin x ^ n -
            (1 / (n + 2 : ℝ)) * ((-Real.sin x) * Real.sin x ^ (n + 1) +
              Real.cos x * (((n + 1 : ℕ) : ℝ) * Real.sin x ^ n * Real.cos x))) x :=
        hterm1.sub hterm2
      convert hsub using 1
      have hne : (n + 2 : ℝ) ≠ 0 := by positivity
      have htrig : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq x]
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      field_simp [hne]
      have hsp1 : Real.sin x ^ (n + 2) = Real.sin x ^ n * Real.sin x ^ 2 := by rw [pow_add]
      have hsp2 : Real.sin x ^ (n + 1) = Real.sin x ^ n * Real.sin x := by rw [pow_succ]
      rw [hsp1, hsp2, htrig]
      ring

/-- Wallis integral values `I_n = sinInt n (π / 2)` (replacing `∫_0^{π/2} sin^n x dx` with zero
`MeasureTheory`). -/
noncomputable def wallisI (n : ℕ) : ℝ := sinInt n (Real.pi / 2)

/-- `I_0 = π / 2`. -/
@[simp] theorem wallisI_zero : wallisI 0 = Real.pi / 2 := rfl

/-- `I_1 = 1`. -/
@[simp] theorem wallisI_one : wallisI 1 = 1 := by
  simp [wallisI, sinInt]

/-- Two-step Wallis recurrence `I_{n + 2} = ((n + 1) / (n + 2)) * I_n`. -/
theorem wallisI_add_two (n : ℕ) :
    wallisI (n + 2) = ((n + 1 : ℝ) / (n + 2 : ℝ)) * wallisI n := by
  simp [wallisI, sinInt, Real.cos_pi_div_two]

/-- Monotonicity `I_{n + 1} ≤ I_n` proved purely via `le_of_hasDerivAt_nonneg` on `[0, π / 2]`. -/
theorem wallisI_antitone_step (n : ℕ) : wallisI (n + 1) ≤ wallisI n := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have h := le_of_hasDerivAt_nonneg
    (f := fun x => sinInt n x - sinInt (n + 1) x)
    (f' := fun x => Real.sin x ^ n - Real.sin x ^ (n + 1)) hpi
    (fun x _ => (hasDerivAt_sinInt n x).sub (hasDerivAt_sinInt (n + 1) x))
    (fun x hx => by
      have hsin0 : 0 ≤ Real.sin x :=
        Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, Real.pi_pos])
      have hsin1 : Real.sin x ≤ 1 := Real.sin_le_one x
      rw [pow_succ]
      have : Real.sin x ^ n - Real.sin x ^ n * Real.sin x =
          Real.sin x ^ n * (1 - Real.sin x) := by ring
      rw [this]
      exact mul_nonneg (pow_nonneg hsin0 n) (sub_nonneg.mpr hsin1))
  simp only [sinInt_zero, sub_self] at h
  change sinInt (n + 1) (Real.pi / 2) ≤ sinInt n (Real.pi / 2)
  linarith

/-- Closed form for even Wallis values `I_{2m} = ((2m)! / (4^m (m!)^2)) * (π / 2)`. -/
theorem wallisI_even : ∀ m : ℕ,
    wallisI (2 * m) = ((2 * m).factorial : ℝ) / (4 ^ m * (m.factorial : ℝ) ^ 2) * (Real.pi / 2)
  | 0 => by simp
  | m + 1 => by
      have hstep : 2 * (m + 1) = 2 * m + 2 := by ring
      rw [hstep, wallisI_add_two, wallisI_even m]
      have hfac1 : ((2 * m + 2).factorial : ℝ) =
          ((2 * m + 2 : ℝ) * (2 * m + 1 : ℝ)) * ((2 * m).factorial : ℝ) := by
        have : (2 * m + 2).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
          rw [Nat.factorial_succ, Nat.factorial_succ]; ring
        exact_mod_cast this
      have hfac2 : ((m + 1).factorial : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ m
      have hne1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hne2 : (2 * m + 2 : ℝ) ≠ 0 := by positivity
      have hne3 : ((m + 1 : ℝ)) ≠ 0 := by positivity
      rw [hfac1, hfac2, pow_succ]
      push_cast
      field_simp [hne1, hne2, hne3]
      ring

/-- Closed form for odd Wallis values `I_{2m + 1} = (4^m (m!)^2) / (2m + 1)!`. -/
theorem wallisI_odd : ∀ m : ℕ,
    wallisI (2 * m + 1) = (4 ^ m * (m.factorial : ℝ) ^ 2) / ((2 * m + 1).factorial : ℝ)
  | 0 => by simp
  | m + 1 => by
      have hstep : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by ring
      rw [hstep, wallisI_add_two, wallisI_odd m]
      have hfac1 : ((2 * m + 3).factorial : ℝ) =
          ((2 * m + 3 : ℝ) * (2 * m + 2 : ℝ)) * ((2 * m + 1).factorial : ℝ) := by
        have : (2 * m + 3).factorial = (2 * m + 3) * (2 * m + 2) * (2 * m + 1).factorial := by
          rw [Nat.factorial_succ, Nat.factorial_succ]; ring
        exact_mod_cast this
      have hfac2 : ((m + 1).factorial : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ m
      have hne1 : ((2 * m + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m + 1))
      have hne2 : (2 * m + 3 : ℝ) ≠ 0 := by positivity
      have hne3 : (2 * m + 2 : ℝ) ≠ 0 := by positivity
      have hstep2 : 2 * m + 1 + 2 = 2 * m + 3 := by ring
      rw [hstep2, hfac1, hfac2, pow_succ]
      push_cast
      field_simp [hne1, hne2, hne3]
      ring

/-- Central-binomial Wallis sequence `wallisA m = 4^m (m!)^2 / (2m)!`. -/
noncomputable def wallisA (m : ℕ) : ℝ :=
  (4 ^ m * (m.factorial : ℝ) ^ 2) / ((2 * m).factorial : ℝ)

/-- Positivity of `wallisA m`. -/
theorem wallisA_pos (m : ℕ) : 0 < wallisA m := by
  unfold wallisA
  have hf1 : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hf2 : (0 : ℝ) < ((2 * m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (2 * m))
  positivity

/-- Exact two-sided Wallis product bracket for every `m ≥ 1`:
`π ≤ wallisA m ^ 2 / m ≤ (1 + 1 / (2m)) * π`. -/
theorem wallisA_sq_div_bounds {m : ℕ} (hm : 1 ≤ m) :
    Real.pi ≤ wallisA m ^ 2 / (m : ℝ) ∧
    wallisA m ^ 2 / (m : ℝ) ≤ (1 + 1 / (2 * (m : ℝ))) * Real.pi := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_pos : 0 < wallisA m := wallisA_pos m
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have h2m2_pos : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
  have hI_even : wallisI (2 * m) = (Real.pi / 2) / wallisA m := by
    rw [wallisI_even m, wallisA]
    have hf1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hf2 : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
    field_simp [hf1, hf2]
  have hI_odd : wallisI (2 * m + 1) = wallisA m / (2 * (m : ℝ) + 1) := by
    rw [wallisI_odd m, wallisA]
    have hfac : ((2 * m + 1).factorial : ℝ) = (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (2 * m)
    have hf2 : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
    rw [hfac]
    field_simp [hf2, h2m1_pos.ne']
  have hI_next : wallisI (2 * m + 2) =
      ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * ((Real.pi / 2) / wallisA m) := by
    rw [wallisI_add_two (2 * m), hI_even]
    push_cast
    ring
  have hle1 : wallisI (2 * m + 2) ≤ wallisI (2 * m + 1) := wallisI_antitone_step (2 * m + 1)
  have hle2 : wallisI (2 * m + 1) ≤ wallisI (2 * m) := wallisI_antitone_step (2 * m)
  rw [hI_next, hI_odd] at hle1
  rw [hI_odd, hI_even] at hle2
  constructor
  · have hmul : ((2 * (m : ℝ) + 1) ^ 2 / (2 * (m : ℝ) + 2)) * (Real.pi / 2) ≤ wallisA m ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hle1 (mul_pos hA_pos h2m1_pos).le
      have hL : ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * (Real.pi / 2 / wallisA m) *
          (wallisA m * (2 * (m : ℝ) + 1)) =
          ((2 * (m : ℝ) + 1) ^ 2 / (2 * (m : ℝ) + 2)) * (Real.pi / 2) := by
        field_simp [hA_pos.ne', h2m2_pos.ne']
      have hR : wallisA m / (2 * (m : ℝ) + 1) * (wallisA m * (2 * (m : ℝ) + 1)) =
          wallisA m ^ 2 := by
        field_simp [h2m1_pos.ne']
      linarith
    have hcoeff : (m : ℝ) * Real.pi ≤
        ((2 * (m : ℝ) + 1) ^ 2 / (2 * (m : ℝ) + 2)) * (Real.pi / 2) := by
      have hratio : 2 * (m : ℝ) * (2 * (m : ℝ) + 2) ≤ (2 * (m : ℝ) + 1) ^ 2 := by nlinarith
      have hdiv : 2 * (m : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 2 / (2 * (m : ℝ) + 2) :=
        (le_div_iff₀ h2m2_pos).mpr hratio
      have := mul_le_mul_of_nonneg_right hdiv (by linarith [Real.pi_pos] : 0 ≤ Real.pi / 2)
      linarith
    exact (le_div_iff₀ hm_pos).mpr (by linarith)
  · have hmul : wallisA m ^ 2 ≤ (2 * (m : ℝ) + 1) * (Real.pi / 2) := by
      have h1 := mul_le_mul_of_nonneg_right hle2 (mul_pos hA_pos h2m1_pos).le
      have hL : wallisA m / (2 * (m : ℝ) + 1) * (wallisA m * (2 * (m : ℝ) + 1)) =
          wallisA m ^ 2 := by
        field_simp [h2m1_pos.ne']
      have hR : Real.pi / 2 / wallisA m * (wallisA m * (2 * (m : ℝ) + 1)) =
          (2 * (m : ℝ) + 1) * (Real.pi / 2) := by
        field_simp [hA_pos.ne']
      linarith
    have hdiv := div_le_div_of_nonneg_right hmul hm_pos.le
    have heq : (2 * (m : ℝ) + 1) * (Real.pi / 2) / (m : ℝ) =
        (1 + 1 / (2 * (m : ℝ))) * Real.pi := by
      field_simp [hm_pos.ne']
    linarith

/-! ## Section 3: Stirling Approximation `S(x)` and Robbins' Bounds (Equation `(6)`) -/

/-- Stirling approximation `S(x) = √(2πx) (x / e)^x` (Section 4 of Molina Lovett–Shallit 2019). -/
noncomputable def stirlingApprox (x : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x

/-- Positivity `S(x) > 0` for all `x > 0`. -/
theorem stirlingApprox_pos {x : ℝ} (hx : 0 < x) : 0 < stirlingApprox x := by
  unfold stirlingApprox
  have h1 : 0 < Real.sqrt (2 * Real.pi * x) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < (x / Real.exp 1) ^ x := Real.rpow_pos_of_pos (div_pos hx (Real.exp_pos 1)) x
  exact mul_pos h1 h2

/-- Logarithm identity `ln S(x) = (1/2) ln(2π) + (x + 1/2) ln x - x` for all `x > 0`. -/
theorem log_stirlingApprox {x : ℝ} (hx : 0 < x) :
    Real.log (stirlingApprox x) =
      1 / 2 * Real.log (2 * Real.pi) + (x + 1 / 2) * Real.log x - x := by
  unfold stirlingApprox
  have h1 : 0 < Real.sqrt (2 * Real.pi * x) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < (x / Real.exp 1) ^ x := Real.rpow_pos_of_pos (div_pos hx (Real.exp_pos 1)) x
  rw [Real.log_mul h1.ne' h2.ne', Real.log_sqrt (by positivity),
      Real.log_mul (by positivity) hx.ne', Real.log_rpow (div_pos hx (Real.exp_pos 1)),
      Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

/-- Robbins remainder `r_n = ln(n!) - (n + 1/2) ln n + n`. -/
noncomputable def robbinsR (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) - ((n : ℝ) + 1 / 2) * Real.log (n : ℝ) + (n : ℝ)

/-- Exact telescoping bounds on `r_n - r_{n+1}` from Robbins (1955) for all `n ≥ 1`. -/
theorem robbinsR_sub_succ_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * (n : ℝ) + 1) - 1 / (12 * ((n + 1 : ℕ) : ℝ) + 1) ≤ robbinsR n - robbinsR (n + 1) ∧
    robbinsR n - robbinsR (n + 1) ≤ 1 / (12 * (n : ℝ)) - 1 / (12 * ((n + 1 : ℕ) : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hf_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ n
  set t : ℝ := 1 / (2 * (n : ℝ) + 1)
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1)]
    linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  have hratio : ((n : ℝ) + 1) / (n : ℝ) = (1 + t) / (1 - t) := by
    have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have h1mt : 1 - t ≠ 0 := by linarith
    dsimp [t]
    field_simp [hn_pos.ne', h2n1, h1mt]
    ring
  have hdiff : robbinsR n - robbinsR (n + 1) =
      1 / (2 * t) * Real.log ((1 + t) / (1 - t)) - 1 := by
    unfold robbinsR
    rw [hfac, Real.log_mul hn1_pos.ne' hf_pos.ne', ← hratio, Real.log_div hn1_pos.ne' hn_pos.ne']
    push_cast
    have h2t : 1 / (2 * t) = (n : ℝ) + 1 / 2 := by
      dsimp [t]
      field_simp
    rw [h2t]
    ring
  obtain ⟨hlo, hhi⟩ := log_one_add_div_one_sub_bounds_deg3 ht0.le ht1
  have h1mt2 : 1 - t ^ 2 = (4 * (n : ℝ) * ((n : ℝ) + 1)) / (2 * (n : ℝ) + 1) ^ 2 := by
    dsimp [t]
    have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [h2n1]
    ring
  rw [hdiff]
  constructor
  · have hstep1 : t ^ 2 / 3 ≤ 1 / (2 * t) * Real.log ((1 + t) / (1 - t)) - 1 := by
      have hmul := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 1 / (2 * t))
      have hsimp : 1 / (2 * t) * (2 * t + 2 / 3 * t ^ 3) - 1 = t ^ 2 / 3 := by
        field_simp [ht0.ne']; ring
      linarith
    have hstep2 : 1 / (12 * (n : ℝ) + 1) - 1 / (12 * ((n + 1 : ℕ) : ℝ) + 1) ≤ t ^ 2 / 3 := by
      push_cast
      have hd1 : (0 : ℝ) < 12 * (n : ℝ) + 1 := by positivity
      have hd2 : (0 : ℝ) < 12 * ((n : ℝ) + 1) + 1 := by positivity
      have hd3 : (0 : ℝ) < 3 * (2 * (n : ℝ) + 1) ^ 2 := by positivity
      have hLHS : 1 / (12 * (n : ℝ) + 1) - 1 / (12 * ((n : ℝ) + 1) + 1) =
          12 / ((12 * (n : ℝ) + 1) * (12 * ((n : ℝ) + 1) + 1)) := by
        field_simp [hd1.ne', hd2.ne']; ring
      have hRHS : t ^ 2 / 3 = 1 / (3 * (2 * (n : ℝ) + 1) ^ 2) := by
        dsimp [t]; field_simp
      rw [hLHS, hRHS, div_le_div_iff₀ (mul_pos hd1 hd2) hd3]
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    linarith
  · have hstep1 : 1 / (2 * t) * Real.log ((1 + t) / (1 - t)) - 1 ≤ t ^ 2 / (3 * (1 - t ^ 2)) := by
      have hmul := mul_le_mul_of_nonneg_left hhi (by positivity : (0 : ℝ) ≤ 1 / (2 * t))
      have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith
      have hsimp : 1 / (2 * t) * (2 * t + 2 / 3 * t ^ 3 / (1 - t ^ 2)) - 1 =
          t ^ 2 / (3 * (1 - t ^ 2)) := by
        field_simp [ht0.ne', h1mt2_pos.ne']; ring
      linarith
    have hstep2 : t ^ 2 / (3 * (1 - t ^ 2)) =
        1 / (12 * (n : ℝ)) - 1 / (12 * ((n + 1 : ℕ) : ℝ)) := by
      push_cast
      rw [h1mt2]
      dsimp [t]
      have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn_pos.ne', hn1_pos.ne', h2n1]
      ring
    linarith

/-- Monotonicity of the Robbins lower sequence `n ↦ r_n - 1 / (12n)`. -/
private theorem robbins_lower_seq_mono {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    robbinsR n - 1 / (12 * (n : ℝ)) ≤ robbinsR m - 1 / (12 * (m : ℝ)) := by
  induction hnm with
  | refl => exact le_rfl
  | @step k hnk ih =>
    have hstep := (robbinsR_sub_succ_bounds (n := k) (le_trans hn hnk)).2
    linarith

/-- Antitonicity of the Robbins upper sequence `n ↦ r_n - 1 / (12n + 1)`. -/
private theorem robbins_upper_seq_anti {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    robbinsR m - 1 / (12 * (m : ℝ) + 1) ≤ robbinsR n - 1 / (12 * (n : ℝ) + 1) := by
  induction hnm with
  | refl => exact le_rfl
  | @step k hnk ih =>
    have hstep := (robbinsR_sub_succ_bounds (n := k) (le_trans hn hnk)).1
    linarith

/-- Antitonicity of `robbinsR` itself on positive integers. -/
private theorem robbinsR_anti {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    robbinsR m ≤ robbinsR n := by
  induction hnm with
  | refl => exact le_rfl
  | @step k hnk ih =>
    have hstep := (robbinsR_sub_succ_bounds (n := k) (le_trans hn hnk)).1
    have hd : (0 : ℝ) < 1 / (12 * (k : ℝ) + 1) - 1 / (12 * ((k + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      have h1 : (0 : ℝ) < 12 * (k : ℝ) + 1 := by positivity
      have h2 : (12 * (k : ℝ) + 1) < 12 * ((k : ℝ) + 1) + 1 := by linarith
      exact sub_pos.mpr (one_div_lt_one_div_of_lt h1 h2)
    linarith

/-- **Robbins' Stirling Bounds (1955; Equation `(6)` of Molina Lovett–Shallit 2019), zero
`MeasureTheory`:** for every `n ≥ 1`,
`e^{1/(12n + 1)} * S(n) ≤ n! ≤ e^{1/(12n)} * S(n)`. -/
theorem robbins_stirling_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (1 / (12 * (n : ℝ) + 1)) * stirlingApprox n ≤ (n.factorial : ℝ) ∧
    (n.factorial : ℝ) ≤ Real.exp (1 / (12 * (n : ℝ))) * stirlingApprox n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_eq : ∀ m : ℕ, 1 ≤ m →
      Real.log (wallisA m ^ 2 / (m : ℝ)) = 4 * robbinsR m - 2 * robbinsR (2 * m) - Real.log 2 := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hA_pos : 0 < wallisA m := wallisA_pos m
    have hf1 : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hf2 : (0 : ℝ) < ((2 * m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (2 * m))
    rw [Real.log_div (pow_pos hA_pos 2).ne' hm_pos.ne', Real.log_pow]
    unfold wallisA robbinsR
    rw [Real.log_div (by positivity) hf2.ne', Real.log_mul (by positivity) (pow_pos hf1 2).ne',
        Real.log_pow, Real.log_pow]
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hlog2m : Real.log ((2 * m : ℕ) : ℝ) = Real.log 2 + Real.log (m : ℝ) := by
      push_cast
      rw [Real.log_mul (by norm_num) hm_pos.ne']
    rw [hlog4, hlog2m]
    push_cast
    ring
  have hbound_u : 2 * (robbinsR n - 1 / (12 * (n : ℝ))) ≤ Real.log (2 * Real.pi) := by
    by_contra hlt
    push Not at hlt
    set δ := 2 * (robbinsR n - 1 / (12 * (n : ℝ))) - Real.log (2 * Real.pi)
    have hδ : 0 < δ := sub_pos.mpr hlt
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / (2 * δ))
    let m := max n (M + 1)
    have hm1 : 1 ≤ m := le_trans hn (le_max_left _ _)
    have hnm : n ≤ m := le_max_left _ _
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hu_le : robbinsR n - 1 / (12 * (n : ℝ)) ≤ robbinsR m := by
      have := robbins_lower_seq_mono hn hnm
      have hpos : (0 : ℝ) < 1 / (12 * (m : ℝ)) := by positivity
      linarith
    have hanti : robbinsR (2 * m) ≤ robbinsR m := robbinsR_anti hm1 (by omega)
    have hwallis := (wallisA_sq_div_bounds hm1).2
    have hlog_w : Real.log (wallisA m ^ 2 / (m : ℝ)) ≤
        Real.log Real.pi + 1 / (2 * (m : ℝ)) := by
      have h1 : Real.log (wallisA m ^ 2 / (m : ℝ)) ≤
          Real.log ((1 + 1 / (2 * (m : ℝ))) * Real.pi) :=
        Real.log_le_log (div_pos (pow_pos (wallisA_pos m) 2) hm_pos) hwallis
      rw [Real.log_mul (by positivity) Real.pi_pos.ne'] at h1
      have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (2 * (m : ℝ)))
      linarith
    rw [hlog_eq m hm1] at hlog_w
    have hlog2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
      Real.log_mul (by norm_num) Real.pi_pos.ne'
    have hδ_le : δ ≤ 1 / (2 * (m : ℝ)) := by linarith
    have hm_gt : 1 / (2 * δ) < (m : ℝ) := by
      have : (M : ℝ) < (m : ℝ) := by
        exact_mod_cast (Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_right n (M + 1)))
      linarith
    have hcontra : 1 / (2 * (m : ℝ)) < δ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp hm_gt
      linarith
    linarith
  have hbound_v : Real.log (2 * Real.pi) ≤ 2 * (robbinsR n - 1 / (12 * (n : ℝ) + 1)) := by
    by_contra hlt
    push Not at hlt
    set δ := Real.log (2 * Real.pi) - 2 * (robbinsR n - 1 / (12 * (n : ℝ) + 1))
    have hδ : 0 < δ := sub_pos.mpr hlt
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / (3 * δ))
    let m := max n (M + 1)
    have hm1 : 1 ≤ m := le_trans hn (le_max_left _ _)
    have hnm : n ≤ m := le_max_left _ _
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hv_le : robbinsR m - 1 / (12 * (m : ℝ) + 1) ≤ robbinsR n - 1 / (12 * (n : ℝ) + 1) :=
      robbins_upper_seq_anti hn hnm
    have hdiff_le : robbinsR m - robbinsR (2 * m) ≤ 1 / (12 * (m : ℝ)) := by
      have hmono := robbins_lower_seq_mono hm1 (m := 2 * m) (by omega)
      have hpos : (0 : ℝ) < 1 / (12 * ((2 * m : ℕ) : ℝ)) := by positivity
      linarith
    have hwallis := (wallisA_sq_div_bounds hm1).1
    have hlog_w : Real.log Real.pi ≤ Real.log (wallisA m ^ 2 / (m : ℝ)) :=
      Real.log_le_log Real.pi_pos hwallis
    rw [hlog_eq m hm1] at hlog_w
    have hlog2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
      Real.log_mul (by norm_num) Real.pi_pos.ne'
    have hinv_le : 2 * (1 / (12 * (m : ℝ) + 1)) + 2 * (1 / (12 * (m : ℝ))) ≤
        1 / (3 * (m : ℝ)) := by
      have h1 : 1 / (12 * (m : ℝ) + 1) ≤ 1 / (12 * (m : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h2 : 2 * (1 / (12 * (m : ℝ))) + 2 * (1 / (12 * (m : ℝ))) = 1 / (3 * (m : ℝ)) := by
        field_simp [hm_pos.ne']; ring
      linarith
    have hδ_le : δ ≤ 1 / (3 * (m : ℝ)) := by linarith
    have hm_gt : 1 / (3 * δ) < (m : ℝ) := by
      have : (M : ℝ) < (m : ℝ) := by
        exact_mod_cast (Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_right n (M + 1)))
      linarith
    have hcontra : 1 / (3 * (m : ℝ)) < δ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * (m : ℝ))]
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * δ)).mp hm_gt
      linarith
    linarith
  have hS_pos : 0 < stirlingApprox n := stirlingApprox_pos hn_pos
  have hf_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  constructor
  · rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos _) hS_pos) hf_pos,
        Real.log_mul (Real.exp_pos _).ne' hS_pos.ne', Real.log_exp, log_stirlingApprox hn_pos]
    unfold robbinsR at hbound_v
    linarith
  · rw [← Real.log_le_log_iff hf_pos (mul_pos (Real.exp_pos _) hS_pos),
        Real.log_mul (Real.exp_pos _).ne' hS_pos.ne', Real.log_exp, log_stirlingApprox hn_pos]
    unfold robbinsR at hbound_u
    linarith

/-! ## Section 4: Stirling Convexity (Lemma 4) and Growth Function `g_α` (Lemmas 5 and 6) -/

/-- First derivative of `ln S(x)` on `(0, ∞)`: `d/dx (ln S(x)) = 1 / (2x) + ln x`. -/
theorem hasDerivAt_log_stirlingApprox {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Real.log (stirlingApprox t)) (1 / (2 * x) + Real.log x) x := by
  have hfn : ∀ᶠ t in nhds x, Real.log (stirlingApprox t) =
      1 / 2 * Real.log (2 * Real.pi) + (t + 1 / 2) * Real.log t - t := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact log_stirlingApprox ht
  refine HasDerivAt.congr_of_eventuallyEq ?_ hfn
  have h1 : HasDerivAt (fun t : ℝ => t + 1 / 2) 1 x := (hasDerivAt_id x).add_const (1 / 2)
  have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hprod := h1.mul h2
  have hsum := (hprod.const_add (1 / 2 * Real.log (2 * Real.pi))).sub (hasDerivAt_id x)
  convert hsum using 1
  · funext t; rfl
  · field_simp [hx.ne']
    ring

/-- The derivative `x ↦ 1 / (2x) + ln x` is non-decreasing on `[1 / 2, ∞)`. -/
private theorem log_stirling_deriv_mono {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a ≤ b) :
    1 / (2 * a) + Real.log a ≤ 1 / (2 * b) + Real.log b := by
  refine le_of_hasDerivAt_nonneg
    (f := fun t => 1 / (2 * t) + Real.log t)
    (f' := fun t => -(1 / (2 * t ^ 2)) + 1 / t) hab ?_ ?_
  · intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ => 1 / (2 * s)) (-(1 / (2 * t ^ 2))) t := by
      have hbot : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have := (hasDerivAt_const t (1 : ℝ)).div hbot (by positivity)
      convert this using 1
      field_simp [ht_pos.ne']
      ring
    have hd2 : HasDerivAt Real.log (1 / t) t := by
      simpa [one_div] using Real.hasDerivAt_log ht_pos.ne'
    exact hd1.add hd2
  · intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hgt : 1 / 2 < t := lt_of_le_of_lt ha ht.1
    have hident : -(1 / (2 * t ^ 2)) + 1 / t = (2 * t - 1) / (2 * t ^ 2) := by
      field_simp [ht_pos.ne']; ring
    rw [hident]
    exact div_nonneg (by linarith) (by positivity)

/-- **Lemma 4 (Molina Lovett–Shallit 2019, Section 4):** for every `x ≥ 1`,
`S(x + 1/2)^2 ≤ S(x) * S(x + 1) ≤ e^{1 / (2x)} * S(x + 1/2)^2`. -/
theorem mls19_lemma4 {x : ℝ} (hx : 1 ≤ x) :
    stirlingApprox (x + 1 / 2) ^ 2 ≤ stirlingApprox x * stirlingApprox (x + 1) ∧
    stirlingApprox x * stirlingApprox (x + 1) ≤
      Real.exp (1 / (2 * x)) * stirlingApprox (x + 1 / 2) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hxh : 0 < x + 1 / 2 := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hhd : ∀ t ∈ Set.Icc x (x + 1),
      HasDerivAt (fun u => Real.log (stirlingApprox u)) (1 / (2 * t) + Real.log t) t :=
    fun t ht => hasDerivAt_log_stirlingApprox (by linarith [ht.1])
  have hcont1 : ContinuousOn (fun u => Real.log (stirlingApprox u)) (Set.Icc x (x + 1 / 2)) :=
    fun t ht => (hhd t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  have hcont2 : ContinuousOn (fun u => Real.log (stirlingApprox u)) (Set.Icc (x + 1 / 2) (x + 1)) :=
    fun t ht => (hhd t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope
    (fun u => Real.log (stirlingApprox u)) (fun t => 1 / (2 * t) + Real.log t)
    (by linarith : x < x + 1 / 2) hcont1
    (fun t ht => hhd t ⟨ht.1.le, by linarith [ht.2]⟩)
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope
    (fun u => Real.log (stirlingApprox u)) (fun t => 1 / (2 * t) + Real.log t)
    (by linarith : x + 1 / 2 < x + 1) hcont2
    (fun t ht => hhd t ⟨by linarith [ht.1], ht.2.le⟩)
  have hstep1 : Real.log (stirlingApprox (x + 1 / 2)) - Real.log (stirlingApprox x) =
      (1 / 2) * (1 / (2 * c₁) + Real.log c₁) := by
    have : x + 1 / 2 - x = 1 / 2 := by ring
    rw [this] at hs₁
    linarith
  have hstep2 : Real.log (stirlingApprox (x + 1)) - Real.log (stirlingApprox (x + 1 / 2)) =
      (1 / 2) * (1 / (2 * c₂) + Real.log c₂) := by
    have : x + 1 - (x + 1 / 2) = 1 / 2 := by ring
    rw [this] at hs₂
    linarith
  have hS0 : 0 < stirlingApprox x := stirlingApprox_pos hx0
  have hSh : 0 < stirlingApprox (x + 1 / 2) := stirlingApprox_pos hxh
  have hS1 : 0 < stirlingApprox (x + 1) := stirlingApprox_pos hx1
  constructor
  · have hmono : 1 / (2 * c₁) + Real.log c₁ ≤ 1 / (2 * c₂) + Real.log c₂ :=
      log_stirling_deriv_mono (by linarith [hc₁.1]) (by linarith [hc₁.2, hc₂.1])
    rw [← Real.log_le_log_iff (pow_pos hSh 2) (mul_pos hS0 hS1),
        Real.log_pow, Real.log_mul hS0.ne' hS1.ne']
    push_cast
    linarith
  · have hlo : 1 / (2 * x) + Real.log x ≤ 1 / (2 * c₁) + Real.log c₁ :=
      log_stirling_deriv_mono (by linarith) hc₁.1.le
    have hhi : 1 / (2 * c₂) + Real.log c₂ ≤ 1 / (2 * (x + 1)) + Real.log (x + 1) :=
      log_stirling_deriv_mono (by linarith [hc₂.1]) hc₂.2.le
    have hinv : 1 / (2 * (x + 1)) ≤ 1 / (2 * x) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hlog_sub : Real.log (x + 1) - Real.log x ≤ 1 / x := by
      rw [← Real.log_div hx1.ne' hx0.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos hx1 hx0)
      have heq : (x + 1) / x - 1 = 1 / x := by field_simp [hx0.ne']; ring
      linarith
    rw [← Real.log_le_log_iff (mul_pos hS0 hS1) (mul_pos (Real.exp_pos _) (pow_pos hSh 2)),
        Real.log_mul hS0.ne' hS1.ne', Real.log_mul (Real.exp_pos _).ne' (pow_pos hSh 2).ne',
        Real.log_exp, Real.log_pow]
    have hhalf : (1 / 2 : ℝ) * (1 / x) = 1 / (2 * x) := by ring
    push_cast
    linarith

/-- Growth approximation function `g_α(x) = 4^x / x^{(lg x) / 4} * x^α` (Section 4 of Molina
Lovett–Shallit 2019). -/
noncomputable def growthG (α x : ℝ) : ℝ :=
  (4 : ℝ) ^ x / x ^ (Real.logb 2 x / 4) * x ^ α

/-- Positivity `g_α(x) > 0` for all `α : ℝ` and `x > 0`. -/
theorem growthG_pos (α : ℝ) {x : ℝ} (hx : 0 < x) : 0 < growthG α x := by
  unfold growthG
  exact mul_pos
    (div_pos (Real.rpow_pos_of_pos (by norm_num) x) (Real.rpow_pos_of_pos hx _))
    (Real.rpow_pos_of_pos hx α)

/-- Logarithm identity for `growthG α x` on `x > 0`:
`ln g_α(x) = x ln 4 - (ln x)^2 / (4 ln 2) + α ln x`. -/
theorem log_growthG (α : ℝ) {x : ℝ} (hx : 0 < x) :
    Real.log (growthG α x) =
      x * Real.log 4 - Real.log x ^ 2 / (4 * Real.log 2) + α * Real.log x := by
  unfold growthG
  have h1 : 0 < (4 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
  have h2 : 0 < x ^ (Real.logb 2 x / 4) := Real.rpow_pos_of_pos hx _
  have h3 : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  rw [Real.log_mul (div_pos h1 h2).ne' h3.ne', Real.log_div h1.ne' h2.ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 4), Real.log_rpow hx, Real.log_rpow hx, Real.logb]
  ring

/-- Exact derivative of `ln g_α(x)` on `(0, ∞)`:
`d/dx (ln g_α(x)) = ln 4 + (α - (lg x) / 2) / x`. -/
theorem hasDerivAt_log_growthG (α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Real.log (growthG α t))
      (Real.log 4 + (α - Real.logb 2 x / 2) / x) x := by
  have hfn : ∀ᶠ t in nhds x, Real.log (growthG α t) =
      t * Real.log 4 - Real.log t ^ 2 / (4 * Real.log 2) + α * Real.log t := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact log_growthG α ht
  refine HasDerivAt.congr_of_eventuallyEq ?_ hfn
  have h1 : HasDerivAt (fun t : ℝ => t * Real.log 4) (Real.log 4) x := by
    simpa using (hasDerivAt_id x).mul_const (Real.log 4)
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hsq : HasDerivAt (fun t : ℝ => Real.log t ^ 2) (((2 : ℕ) : ℝ) * Real.log x ^ 1 * x⁻¹) x := by
    convert hlog.pow 2 using 1
  have h2 : HasDerivAt (fun t : ℝ => Real.log t ^ 2 / (4 * Real.log 2))
      (((2 : ℕ) : ℝ) * Real.log x ^ 1 * x⁻¹ / (4 * Real.log 2)) x :=
    hsq.div_const (4 * Real.log 2)
  have h3 : HasDerivAt (fun t : ℝ => α * Real.log t) (α * x⁻¹) x :=
    hlog.const_mul α
  convert (h1.sub h2).add h3 using 1
  rw [Real.logb]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  push_cast
  field_simp [hx.ne', hlog2]
  ring

/-- General MVT upper ratio bound on `g_α` above the threshold `4^α`:
for `4^α ≤ a ≤ b`, `g_α(b) ≤ 4^{b - a} * g_α(a)` (used in both Lemma 5 and Lemma 1). -/
theorem growthG_ratio_le_four_pow {α a b : ℝ} (ha : (4 : ℝ) ^ α ≤ a) (hab : a ≤ b) :
    growthG α b ≤ (4 : ℝ) ^ (b - a) * growthG α a := by
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have ha0 : 0 < a := lt_of_lt_of_le h4pos ha
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hsub := sub_le_mul_sub_of_hasDerivAt_le
    (f := fun t => Real.log (growthG α t))
    (f' := fun t => Real.log 4 + (α - Real.logb 2 t / 2) / t)
    (M := Real.log 4) hab
    (fun t ht => hasDerivAt_log_growthG α (lt_of_lt_of_le ha0 ht.1))
    (fun t ht => by
      have ht_pos : 0 < t := lt_of_lt_of_le ha0 ht.1.le
      have h4_le_t : (4 : ℝ) ^ α ≤ t := le_trans ha ht.1.le
      have hlog_le : α * Real.log 4 ≤ Real.log t := by
        have := Real.log_le_log h4pos h4_le_t
        rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 4)] at this
      have hnum : α - Real.logb 2 t / 2 ≤ 0 := by
        rw [Real.logb, sub_nonpos, le_div_iff₀ (by norm_num : (0 : ℝ) < 2),
            le_div_iff₀ hlog2_pos]
        rw [hlog4] at hlog_le
        linarith
      have hdiv : (α - Real.logb 2 t / 2) / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum ht_pos.le
      linarith)
  rw [← Real.log_le_log_iff (growthG_pos α hb0)
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) (b - a)) (growthG_pos α ha0)),
      Real.log_mul (Real.rpow_pos_of_pos (by norm_num) (b - a)).ne' (growthG_pos α ha0).ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 4)]
  linarith

/-- **Lemma 5 (Molina Lovett–Shallit 2019, Section 4):** for every `α > 0` and `x ≥ 4^α`,
`e^{-1/(2√x)} * (5/2) * g_α(x + 1/2) ≤ g_α(x) + g_α(x + 1) ≤ e^{1/(2√x)} * (5/2) * g_α(x + 1/2)`. -/
theorem mls19_lemma5 {α x : ℝ} (hα : 0 < α) (hx : (4 : ℝ) ^ α ≤ x) :
    Real.exp (-1 / (2 * Real.sqrt x)) * (5 / 2) * growthG α (x + 1 / 2) ≤
      growthG α x + growthG α (x + 1) ∧
    growthG α x + growthG α (x + 1) ≤
      Real.exp (1 / (2 * Real.sqrt x)) * (5 / 2) * growthG α (x + 1 / 2) := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) α) hx
  have hxh : 0 < x + 1 / 2 := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have h4half : (4 : ℝ) ^ ((1 / 2 : ℝ)) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  -- Equation (4): (1/2) g_α(x + 1) ≤ g_α(x + 1/2) ≤ 2 g_α(x).
  have h4a : growthG α (x + 1 / 2) ≤ 2 * growthG α x := by
    have h := growthG_ratio_le_four_pow hx (by linarith : x ≤ x + 1 / 2)
    have hsub : x + 1 / 2 - x = 1 / 2 := by ring
    rwa [hsub, h4half] at h
  have h4b : growthG α (x + 1) ≤ 2 * growthG α (x + 1 / 2) := by
    have h := growthG_ratio_le_four_pow (by linarith : (4 : ℝ) ^ α ≤ x + 1 / 2)
      (by linarith : x + 1 / 2 ≤ x + 1)
    have hsub : x + 1 - (x + 1 / 2) = 1 / 2 := by ring
    rwa [hsub, h4half] at h
  -- Lower bound on derivative of ln g_α on [x, x + 1]: ≥ ln 4 - 1 / √x.
  have hderiv_lb : ∀ t ∈ Set.Ioo x (x + 1),
      Real.log 4 - 1 / Real.sqrt x ≤ Real.log 4 + (α - Real.logb 2 t / 2) / t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlog2_gt : 1 ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hsq_t : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hsq_x : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hsq_le : Real.sqrt x ≤ Real.sqrt t := Real.sqrt_le_sqrt ht.1.le
    have hlog_lt : Real.log t < Real.sqrt t := log_lt_sqrt ht0
    have hbound1 : Real.logb 2 t / (2 * t) ≤ 1 / Real.sqrt t := by
      rw [Real.logb]
      have h1 : Real.log t / Real.log 2 / (2 * t) =
          Real.log t / ((2 * Real.log 2) * (Real.sqrt t * Real.sqrt t)) := by
        rw [Real.mul_self_sqrt ht0.le]; ring
      rw [h1, div_le_div_iff₀ (by positivity) hsq_t]
      have hmul1 : Real.log t * Real.sqrt t ≤ Real.sqrt t * Real.sqrt t :=
        mul_le_mul_of_nonneg_right hlog_lt.le hsq_t.le
      have hmul2 : 1 * (Real.sqrt t * Real.sqrt t) ≤
          (2 * Real.log 2) * (Real.sqrt t * Real.sqrt t) :=
        mul_le_mul_of_nonneg_right hlog2_gt (by positivity)
      linarith
    have hbound2 : 1 / Real.sqrt t ≤ 1 / Real.sqrt x :=
      one_div_le_one_div_of_le hsq_x hsq_le
    have hαt : 0 ≤ α / t := div_nonneg hα.le ht0.le
    have heq : (α - Real.logb 2 t / 2) / t = α / t - Real.logb 2 t / (2 * t) := by ring
    linarith
  -- Equation (5): 2 e^{-1/(2√x)} g_α(x) ≤ g_α(x + 1/2) ≤ (1/2) e^{1/(2√x)} g_α(x + 1).
  have h5a : 2 * Real.exp (-1 / (2 * Real.sqrt x)) * growthG α x ≤ growthG α (x + 1 / 2) := by
    have hmv := mul_sub_le_sub_of_le_hasDerivAt
      (f := fun t => Real.log (growthG α t))
      (f' := fun t => Real.log 4 + (α - Real.logb 2 t / 2) / t)
      (m := Real.log 4 - 1 / Real.sqrt x)
      (by linarith : x ≤ x + 1 / 2)
      (fun t ht => hasDerivAt_log_growthG α (by linarith [ht.1]))
      (fun t ht => hderiv_lb t ⟨ht.1, by linarith [ht.2]⟩)
    rw [← Real.log_le_log_iff
        (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (growthG_pos α hx0))
        (growthG_pos α hxh),
        Real.log_mul (mul_pos (by norm_num) (Real.exp_pos _)).ne' (growthG_pos α hx0).ne',
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hsub : x + 1 / 2 - x = 1 / 2 := by ring
    rw [hsub] at hmv
    have hdiv : -1 / (2 * Real.sqrt x) = -(1 / Real.sqrt x * (1 / 2)) := by ring
    linarith
  have h5b : 2 * Real.exp (-1 / (2 * Real.sqrt x)) * growthG α (x + 1 / 2) ≤
      growthG α (x + 1) := by
    have hmv := mul_sub_le_sub_of_le_hasDerivAt
      (f := fun t => Real.log (growthG α t))
      (f' := fun t => Real.log 4 + (α - Real.logb 2 t / 2) / t)
      (m := Real.log 4 - 1 / Real.sqrt x)
      (by linarith : x + 1 / 2 ≤ x + 1)
      (fun t ht => hasDerivAt_log_growthG α (by linarith [ht.1]))
      (fun t ht => hderiv_lb t ⟨by linarith [ht.1], ht.2⟩)
    rw [← Real.log_le_log_iff
        (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (growthG_pos α hxh))
        (growthG_pos α hx1),
        Real.log_mul (mul_pos (by norm_num) (Real.exp_pos _)).ne' (growthG_pos α hxh).ne',
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hsub : x + 1 - (x + 1 / 2) = 1 / 2 := by ring
    rw [hsub] at hmv
    have hdiv : -1 / (2 * Real.sqrt x) = -(1 / Real.sqrt x * (1 / 2)) := by ring
    linarith
  have hgh_pos : 0 < growthG α (x + 1 / 2) := growthG_pos α hxh
  have hexp_neg_le_one : Real.exp (-1 / (2 * Real.sqrt x)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have hone_le_exp_pos : 1 ≤ Real.exp (1 / (2 * Real.sqrt x)) := by
    rw [Real.one_le_exp_iff]
    positivity
  have h5a_inv : growthG α x ≤ (1 / 2) * Real.exp (1 / (2 * Real.sqrt x)) * growthG α (x + 1 / 2) := by
    have hmul := mul_le_mul_of_nonneg_left h5a
      (by positivity : (0 : ℝ) ≤ (1 / 2) * Real.exp (1 / (2 * Real.sqrt x)))
    have hcancel : (1 / 2) * Real.exp (1 / (2 * Real.sqrt x)) *
        (2 * Real.exp (-1 / (2 * Real.sqrt x)) * growthG α x) = growthG α x := by
      have : Real.exp (1 / (2 * Real.sqrt x)) * Real.exp (-1 / (2 * Real.sqrt x)) = 1 := by
        rw [← Real.exp_add]
        have : 1 / (2 * Real.sqrt x) + -1 / (2 * Real.sqrt x) = 0 := by ring
        rw [this, Real.exp_zero]
      calc
        (1 / 2) * Real.exp (1 / (2 * Real.sqrt x)) *
            (2 * Real.exp (-1 / (2 * Real.sqrt x)) * growthG α x)
            = (Real.exp (1 / (2 * Real.sqrt x)) * Real.exp (-1 / (2 * Real.sqrt x))) *
                growthG α x := by ring
        _ = growthG α x := by rw [this, one_mul]
    linarith
  constructor
  · calc
      Real.exp (-1 / (2 * Real.sqrt x)) * (5 / 2) * growthG α (x + 1 / 2)
          = (1 / 2) * Real.exp (-1 / (2 * Real.sqrt x)) * growthG α (x + 1 / 2) +
              2 * Real.exp (-1 / (2 * Real.sqrt x)) * growthG α (x + 1 / 2) := by ring
      _ ≤ (1 / 2) * 1 * growthG α (x + 1 / 2) + growthG α (x + 1) := by
            have : (1 / 2) * Real.exp (-1 / (2 * Real.sqrt x)) * growthG α (x + 1 / 2) ≤
                (1 / 2) * 1 * growthG α (x + 1 / 2) := by nlinarith
            linarith
      _ ≤ growthG α x + growthG α (x + 1) := by linarith
  · calc
      growthG α x + growthG α (x + 1)
          ≤ (1 / 2) * Real.exp (1 / (2 * Real.sqrt x)) * growthG α (x + 1 / 2) +
              2 * growthG α (x + 1 / 2) := by linarith
      _ ≤ (1 / 2) * Real.exp (1 / (2 * Real.sqrt x)) * growthG α (x + 1 / 2) +
            2 * Real.exp (1 / (2 * Real.sqrt x)) * growthG α (x + 1 / 2) := by nlinarith
      _ = Real.exp (1 / (2 * Real.sqrt x)) * (5 / 2) * growthG α (x + 1 / 2) := by ring

/-- **Lemma 6 (Molina Lovett–Shallit 2019, Section 4):** for `x > 0`, `β > 0`, and
`α = lg β + 1/4 - (lg π) / 2`,
`β * (S(2x) / S(x)^2) * g_α(x) = g_α(2x)`. -/
theorem mls19_lemma6 {x β : ℝ} (hx : 0 < x) (hβ : 0 < β) :
    let α := Real.logb 2 β + 1 / 4 - Real.logb 2 Real.pi / 2
    β * (stirlingApprox (2 * x) / stirlingApprox x ^ 2) * growthG α x = growthG α (2 * x) := by
  intro α
  have h2x : 0 < 2 * x := by linarith
  have hSx : 0 < stirlingApprox x := stirlingApprox_pos hx
  have hS2x : 0 < stirlingApprox (2 * x) := stirlingApprox_pos h2x
  have hGx : 0 < growthG α x := growthG_pos α hx
  have hG2x : 0 < growthG α (2 * x) := growthG_pos α h2x
  have hLHS_pos : 0 < β * (stirlingApprox (2 * x) / stirlingApprox x ^ 2) * growthG α x :=
    mul_pos (mul_pos hβ (div_pos hS2x (pow_pos hSx 2))) hGx
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr hLHS_pos) (Set.mem_Ioi.mpr hG2x)
  rw [Real.log_mul (mul_pos hβ (div_pos hS2x (pow_pos hSx 2))).ne' hGx.ne',
      Real.log_mul hβ.ne' (div_pos hS2x (pow_pos hSx 2)).ne',
      Real.log_div hS2x.ne' (pow_pos hSx 2).ne', Real.log_pow,
      log_stirlingApprox h2x, log_stirlingApprox hx, log_growthG α hx, log_growthG α h2x,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_pos.ne']
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [hlog4]
  dsimp only [α]
  rw [Real.logb, Real.logb]
  push_cast
  field_simp [hlog2]
  ring

end PNP.MLS19StirlingRobbinsGrowthCore
