/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import PNP.Bopp85ReadOnceAmpCore

/-!
# Amplification Bounds for Read-Once Monotone Formulas

This module proves the analytic inequalities behind the lower bounds of Ravi B. Boppana,
*Amplification of probabilistic boolean formulas*, FOCS 1985 (`doi:10.1109/sfcs.1985.5`),
for the read-once monotone formulas of `PNP.Bopp85ReadOnceAmpCore`. Throughout, `φ` is a
read-once formula with `k = φ.size` leaves, `f = probPoly φ p`, and `f' = probPolyDeriv φ p`.

## Main Results

1. **Length and width (`minTerm`, `minCut`).** Every formula has a shortest accepting set of
   `minTerm φ` leaves and a smallest rejecting set of `minCut φ` leaves, with
   `minTerm φ * minCut φ ≤ k` (`minTerm_mul_minCut_le_size`), `p ^ minTerm φ ≤ f`, and
   `(1 - p) ^ minCut φ ≤ 1 - f`. This is the Moore–Shannon length-times-width argument.
2. **Log-product inequality (`bopp85_log_product_bound`).** For `p ∈ (0, 1)`,
   `(log f / log p) * (log (1 - f) / log (1 - p)) ≤ k`, by structural induction, together
   with the factor-wise refinements `log f / log p ≤ minTerm φ` and
   `log (1 - f) / log (1 - p) ≤ minCut φ`.
3. **Moore–Shannon square-root slope bound (`bopp85_sqrt_derivative_bound`).**
   `f' / √(f (1 - f)) ≤ √k / √(p (1 - p))`, and its integrated form
   `arcsin (2 f(p₂) - 1) - arcsin (2 f(p₁) - 1) ≤ √k (arcsin (2 p₂ - 1) - arcsin (2 p₁ - 1))`
   (`bopp85_arcsin_bound`).
4. **Cubic slope bound (`bopp85_cubic_derivative_bound`).**
   `f' / (f (1 - f)) ^ (2/3) ≤ k ^ (1/3) / (p (1 - p)) ^ (2/3)`, from Hölder's inequality with
   exponents `(3, 3/2)` and the identity
   `1 - a² b² - (b (1 - a²) + a (1 - b²)) = (1 - a) (1 - b) (1 - a b)`.

Both slope bounds are also stated without roots (`bopp85_sqrt_derivative_sq_bound`,
`bopp85_cubic_derivative_cube_bound`), which is the form used by the lower-bound theorems.

## Scope

The cubic exponent is the best one obtainable from the symmetric weight `(f (1 - f)) ^ (2/3)`
used here. Boppana's paper obtains the sharper exponent `log 4 / log (4 (1 - τ)) ≈ 3.27`
with an asymmetric weight; that sharpening is not formalized in this module.
-/

set_option autoImplicit false

namespace PNP.Bopp85AmplificationBoundsCore

open PNP.Bopp85ReadOnceAmpCore

/-! ## Section 1: Length and width of a read-once formula -/

/-- Size of a smallest set of leaves whose truth forces acceptance (the *length*). -/
def minTerm : ROFormula → ℕ
  | .leaf => 1
  | .and a b => minTerm a + minTerm b
  | .or a b => min (minTerm a) (minTerm b)

/-- Size of a smallest set of leaves whose falsity forces rejection (the *width*). -/
def minCut : ROFormula → ℕ
  | .leaf => 1
  | .and a b => min (minCut a) (minCut b)
  | .or a b => minCut a + minCut b

/-- The length is at least one. -/
theorem minTerm_pos : ∀ φ : ROFormula, 1 ≤ minTerm φ
  | .leaf => le_refl 1
  | .and a _ => le_trans (minTerm_pos a) (Nat.le_add_right _ _)
  | .or a b => le_min (minTerm_pos a) (minTerm_pos b)

/-- The width is at least one. -/
theorem minCut_pos : ∀ φ : ROFormula, 1 ≤ minCut φ
  | .leaf => le_refl 1
  | .and a b => le_min (minCut_pos a) (minCut_pos b)
  | .or a _ => le_trans (minCut_pos a) (Nat.le_add_right _ _)

/-- Dualizing exchanges length and width. -/
theorem minTerm_dual (φ : ROFormula) : minTerm φ.dual = minCut φ := by
  induction φ with
  | leaf => rfl
  | and a b iha ihb => simp only [ROFormula.dual, minTerm, minCut, iha, ihb]
  | or a b iha ihb => simp only [ROFormula.dual, minTerm, minCut, iha, ihb]

/-- Dualizing exchanges width and length. -/
theorem minCut_dual (φ : ROFormula) : minCut φ.dual = minTerm φ := by
  induction φ with
  | leaf => rfl
  | and a b iha ihb => simp only [ROFormula.dual, minTerm, minCut, iha, ihb]
  | or a b iha ihb => simp only [ROFormula.dual, minTerm, minCut, iha, ihb]

/-- **Length times width is at most size** (Moore–Shannon). -/
theorem minTerm_mul_minCut_le_size (φ : ROFormula) : minTerm φ * minCut φ ≤ φ.size := by
  induction φ with
  | leaf => exact le_refl 1
  | and a b iha ihb =>
    simp only [minTerm, minCut, ROFormula.size, Nat.add_mul]
    exact Nat.add_le_add
      (le_trans (Nat.mul_le_mul_left _ (min_le_left _ _)) iha)
      (le_trans (Nat.mul_le_mul_left _ (min_le_right _ _)) ihb)
  | or a b iha ihb =>
    simp only [minTerm, minCut, ROFormula.size, Nat.mul_add]
    exact Nat.add_le_add
      (le_trans (Nat.mul_le_mul_right _ (min_le_left _ _)) iha)
      (le_trans (Nat.mul_le_mul_right _ (min_le_right _ _)) ihb)

/-- Length is multiplicative under composition. -/
theorem minTerm_compose (φ ψ : ROFormula) : minTerm (φ.compose ψ) = minTerm φ * minTerm ψ := by
  induction φ with
  | leaf => simp only [ROFormula.compose, minTerm, one_mul]
  | and a b iha ihb => simp only [ROFormula.compose, minTerm, iha, ihb, add_mul]
  | or a b iha ihb =>
    simp only [ROFormula.compose, minTerm, iha, ihb]
    rcases Nat.le_total (minTerm a) (minTerm b) with h | h
    · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_right _ h)]
    · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_right _ h)]

/-- Width is multiplicative under composition. -/
theorem minCut_compose (φ ψ : ROFormula) : minCut (φ.compose ψ) = minCut φ * minCut ψ := by
  induction φ with
  | leaf => simp only [ROFormula.compose, minCut, one_mul]
  | and a b iha ihb =>
    simp only [ROFormula.compose, minCut, iha, ihb]
    rcases Nat.le_total (minCut a) (minCut b) with h | h
    · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_right _ h)]
    · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_right _ h)]
  | or a b iha ihb => simp only [ROFormula.compose, minCut, iha, ihb, add_mul]

/-- Length of an iterated self-composition. -/
theorem minTerm_iterCompose (k : ℕ) (φ : ROFormula) :
    minTerm (ROFormula.iterCompose k φ) = minTerm φ ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ROFormula.iterCompose, minTerm_compose, ih, pow_succ, mul_comm]

/-- Width of an iterated self-composition. -/
theorem minCut_iterCompose (k : ℕ) (φ : ROFormula) :
    minCut (ROFormula.iterCompose k φ) = minCut φ ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ROFormula.iterCompose, minCut_compose, ih, pow_succ, mul_comm]

/-- A formula accepts at least as often as its shortest accepting set is all true. -/
theorem pow_minTerm_le_probPoly (φ : ROFormula) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    p ^ minTerm φ ≤ φ.probPoly p := by
  induction φ with
  | leaf => simp only [minTerm, pow_one, ROFormula.probPoly, le_refl]
  | and a b iha ihb =>
    simp only [minTerm, ROFormula.probPoly, pow_add]
    exact mul_le_mul iha ihb (pow_nonneg h0 _) (a.probPoly_mem_Icc h0 h1).1
  | or a b iha ihb =>
    obtain ⟨ha0, ha1⟩ := a.probPoly_mem_Icc h0 h1
    obtain ⟨hb0, hb1⟩ := b.probPoly_mem_Icc h0 h1
    have hfa : a.probPoly p ≤ 1 - (1 - a.probPoly p) * (1 - b.probPoly p) := by
      nlinarith [mul_nonneg (sub_nonneg.2 ha1) hb0]
    have hfb : b.probPoly p ≤ 1 - (1 - a.probPoly p) * (1 - b.probPoly p) := by
      nlinarith [mul_nonneg ha0 (sub_nonneg.2 hb1)]
    simp only [minTerm, ROFormula.probPoly]
    rcases Nat.le_total (minTerm a) (minTerm b) with h | h
    · rw [min_eq_left h]; exact iha.trans hfa
    · rw [min_eq_right h]; exact ihb.trans hfb

/-- A formula rejects at least as often as its smallest rejecting set is all false
(De Morgan dual of `pow_minTerm_le_probPoly`). -/
theorem pow_minCut_le_one_sub_probPoly (φ : ROFormula) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (1 - p) ^ minCut φ ≤ 1 - φ.probPoly p := by
  have h := pow_minTerm_le_probPoly φ.dual (sub_nonneg.2 h1) (sub_le_self 1 h0)
  rwa [minTerm_dual, ROFormula.probPoly_dual, sub_sub_cancel] at h

/-! ## Section 2: The log-product inequality -/

/-- Acceptance exponent `log f / log p`: the `ℓ` for which `f = p ^ ℓ`. -/
noncomputable def logRatioAcc (φ : ROFormula) (p : ℝ) : ℝ :=
  Real.log (φ.probPoly p) / Real.log p

/-- Rejection exponent `log (1 - f) / log (1 - p)`: the `w` for which `1 - f = (1 - p) ^ w`. -/
noncomputable def logRatioRej (φ : ROFormula) (p : ℝ) : ℝ :=
  Real.log (1 - φ.probPoly p) / Real.log (1 - p)

/-- The acceptance exponent is nonnegative on `(0, 1)`. -/
theorem logRatioAcc_nonneg (φ : ROFormula) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    0 ≤ logRatioAcc φ p :=
  div_nonneg_of_nonpos (Real.log_neg (φ.probPoly_pos h0 h1) (φ.probPoly_lt_one h0 h1)).le
    (Real.log_neg h0 h1).le

/-- The rejection exponent is nonnegative on `(0, 1)`. -/
theorem logRatioRej_nonneg (φ : ROFormula) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    0 ≤ logRatioRej φ p :=
  div_nonneg_of_nonpos
    (Real.log_neg (sub_pos.2 (φ.probPoly_lt_one h0 h1)) (by linarith [φ.probPoly_pos h0 h1])).le
    (Real.log_neg (sub_pos.2 h1) (by linarith)).le

private theorem log_div_anti {x y c : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hc : c < 0) :
    Real.log y / c ≤ Real.log x / c :=
  div_le_div_of_nonpos_of_le hc.le (Real.log_le_log hx hxy)

private theorem product_step {A₁ A₂ B₁ B₂ B k₁ k₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hB1 : B ≤ B₁) (hB2 : B ≤ B₂) (h1 : A₁ * B₁ ≤ k₁) (h2 : A₂ * B₂ ≤ k₂) :
    (A₁ + A₂) * B ≤ k₁ + k₂ := by
  nlinarith [mul_le_mul_of_nonneg_left hB1 hA₁, mul_le_mul_of_nonneg_left hB2 hA₂]

/-- The acceptance exponent of a conjunction is the sum of the exponents. -/
theorem logRatioAcc_and (a b : ROFormula) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    logRatioAcc (.and a b) p = logRatioAcc a p + logRatioAcc b p := by
  unfold logRatioAcc
  rw [show (ROFormula.and a b).probPoly p = a.probPoly p * b.probPoly p from rfl,
    Real.log_mul (a.probPoly_pos h0 h1).ne' (b.probPoly_pos h0 h1).ne', add_div]

/-- The rejection exponent of a disjunction is the sum of the exponents. -/
theorem logRatioRej_or (a b : ROFormula) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    logRatioRej (.or a b) p = logRatioRej a p + logRatioRej b p := by
  unfold logRatioRej
  have h : 1 - (ROFormula.or a b).probPoly p = (1 - a.probPoly p) * (1 - b.probPoly p) := by
    show 1 - (1 - (1 - a.probPoly p) * (1 - b.probPoly p)) = _
    ring
  rw [h, Real.log_mul (sub_pos.2 (a.probPoly_lt_one h0 h1)).ne'
    (sub_pos.2 (b.probPoly_lt_one h0 h1)).ne', add_div]

/-- **Boppana's log-product inequality.** For every read-once monotone formula `φ` and
every `p ∈ (0, 1)`, the acceptance exponent times the rejection exponent is at most the
number of leaves. Proved by structural induction: at an `and` gate the acceptance
exponents add while the rejection exponent is at most each child's, and dually for `or`. -/
theorem bopp85_log_product_bound (φ : ROFormula) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    (Real.log (φ.probPoly p) / Real.log p) * (Real.log (1 - φ.probPoly p) / Real.log (1 - p))
      ≤ φ.size := by
  have hlp : Real.log p < 0 := Real.log_neg h0 h1
  have hlq : Real.log (1 - p) < 0 := Real.log_neg (sub_pos.2 h1) (by linarith)
  induction φ with
  | leaf =>
    simp only [ROFormula.probPoly, ROFormula.size, Nat.cast_one]
    rw [div_self hlp.ne, div_self hlq.ne, one_mul]
  | and a b iha ihb =>
    obtain ⟨ha0, ha1⟩ := a.probPoly_mem_Ioo h0 h1
    obtain ⟨hb0, hb1⟩ := b.probPoly_mem_Ioo h0 h1
    have hsum := logRatioAcc_and a b h0 h1
    unfold logRatioAcc at hsum
    rw [hsum]
    have hf : (ROFormula.and a b).probPoly p = a.probPoly p * b.probPoly p := rfl
    have hBa : Real.log (1 - (ROFormula.and a b).probPoly p) / Real.log (1 - p)
        ≤ Real.log (1 - a.probPoly p) / Real.log (1 - p) :=
      log_div_anti (sub_pos.2 ha1) (by rw [hf]; nlinarith [mul_pos ha0 (sub_pos.2 hb1)]) hlq
    have hBb : Real.log (1 - (ROFormula.and a b).probPoly p) / Real.log (1 - p)
        ≤ Real.log (1 - b.probPoly p) / Real.log (1 - p) :=
      log_div_anti (sub_pos.2 hb1) (by rw [hf]; nlinarith [mul_pos hb0 (sub_pos.2 ha1)]) hlq
    have := product_step (logRatioAcc_nonneg a h0 h1) (logRatioAcc_nonneg b h0 h1) hBa hBb iha ihb
    unfold logRatioAcc at this
    simp only [ROFormula.size, Nat.cast_add]
    exact this
  | or a b iha ihb =>
    obtain ⟨ha0, ha1⟩ := a.probPoly_mem_Ioo h0 h1
    obtain ⟨hb0, hb1⟩ := b.probPoly_mem_Ioo h0 h1
    have hsum := logRatioRej_or a b h0 h1
    unfold logRatioRej at hsum
    rw [hsum]
    have hf : (ROFormula.or a b).probPoly p = 1 - (1 - a.probPoly p) * (1 - b.probPoly p) := rfl
    have hAa : Real.log ((ROFormula.or a b).probPoly p) / Real.log p
        ≤ Real.log (a.probPoly p) / Real.log p :=
      log_div_anti ha0 (by rw [hf]; nlinarith [mul_pos hb0 (sub_pos.2 ha1)]) hlp
    have hAb : Real.log ((ROFormula.or a b).probPoly p) / Real.log p
        ≤ Real.log (b.probPoly p) / Real.log p :=
      log_div_anti hb0 (by rw [hf]; nlinarith [mul_pos ha0 (sub_pos.2 hb1)]) hlp
    have iha' : Real.log (1 - a.probPoly p) / Real.log (1 - p)
        * (Real.log (a.probPoly p) / Real.log p) ≤ (a.size : ℝ) := by rw [mul_comm]; exact iha
    have ihb' : Real.log (1 - b.probPoly p) / Real.log (1 - p)
        * (Real.log (b.probPoly p) / Real.log p) ≤ (b.size : ℝ) := by rw [mul_comm]; exact ihb
    have := product_step (logRatioRej_nonneg a h0 h1) (logRatioRej_nonneg b h0 h1) hAa hAb
      iha' ihb'
    unfold logRatioRej at this
    simp only [ROFormula.size, Nat.cast_add]
    rw [mul_comm]
    exact this

/-- The acceptance exponent is at most the length. -/
theorem logRatioAcc_le_minTerm (φ : ROFormula) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    logRatioAcc φ p ≤ minTerm φ := by
  have hlp : Real.log p < 0 := Real.log_neg h0 h1
  have h := Real.log_le_log (pow_pos h0 _) (pow_minTerm_le_probPoly φ h0.le h1.le)
  rw [Real.log_pow] at h
  unfold logRatioAcc
  rw [div_le_iff_of_neg hlp]
  exact h

/-- The rejection exponent is at most the width. -/
theorem logRatioRej_le_minCut (φ : ROFormula) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    logRatioRej φ p ≤ minCut φ := by
  have hlq : Real.log (1 - p) < 0 := Real.log_neg (sub_pos.2 h1) (by linarith)
  have h := Real.log_le_log (pow_pos (sub_pos.2 h1) _)
    (pow_minCut_le_one_sub_probPoly φ h0.le h1.le)
  rw [Real.log_pow] at h
  unfold logRatioRej
  rw [div_le_iff_of_neg hlq]
  exact h

/-- The log-product inequality restated with the named exponents. -/
theorem logRatioAcc_mul_logRatioRej_le_size (φ : ROFormula) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    logRatioAcc φ p * logRatioRej φ p ≤ φ.size :=
  bopp85_log_product_bound φ h0 h1

/-! ## Section 3: The Moore–Shannon square-root slope bound -/

private theorem sq_and_step {a b a' b' P k₁ k₂ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) (hP : 0 ≤ P) (hk1 : 0 ≤ k₁) (hk2 : 0 ≤ k₂)
    (h1 : a' ^ 2 * P ≤ k₁ * (a * (1 - a))) (h2 : b' ^ 2 * P ≤ k₂ * (b * (1 - b))) :
    (a' * b + a * b') ^ 2 * P ≤ (k₁ + k₂) * (a * b * (1 - a * b)) := by
  have hU : 0 < b * (1 - a) := mul_pos hb0 (sub_pos.2 ha1)
  have hV : 0 < a * (1 - b) := mul_pos ha0 (sub_pos.2 hb1)
  have hUV : 0 < b * (1 - a) * (a * (1 - b)) := mul_pos hU hV
  have hab : 0 < a * b := mul_pos ha0 hb0
  -- Cauchy–Schwarz in the form `(s + t)² U V ≤ (U + V) (s² V + t² U)`.
  have cs : (a' * b + a * b') ^ 2 * (b * (1 - a) * (a * (1 - b)))
      ≤ (b * (1 - a) + a * (1 - b))
        * ((a' * b) ^ 2 * (a * (1 - b)) + (a * b') ^ 2 * (b * (1 - a))) := by
    nlinarith [sq_nonneg (a' * b * (a * (1 - b)) - a * b' * (b * (1 - a)))]
  have e1 : (a' * b) ^ 2 * (a * (1 - b)) * P ≤ k₁ * (a * b) * (b * (1 - a) * (a * (1 - b))) := by
    calc (a' * b) ^ 2 * (a * (1 - b)) * P = a' ^ 2 * P * (b ^ 2 * (a * (1 - b))) := by ring
      _ ≤ k₁ * (a * (1 - a)) * (b ^ 2 * (a * (1 - b))) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg b) hV.le)
      _ = k₁ * (a * b) * (b * (1 - a) * (a * (1 - b))) := by ring
  have e2 : (a * b') ^ 2 * (b * (1 - a)) * P ≤ k₂ * (a * b) * (b * (1 - a) * (a * (1 - b))) := by
    calc (a * b') ^ 2 * (b * (1 - a)) * P = b' ^ 2 * P * (a ^ 2 * (b * (1 - a))) := by ring
      _ ≤ k₂ * (b * (1 - b)) * (a ^ 2 * (b * (1 - a))) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg (sq_nonneg a) hU.le)
      _ = k₂ * (a * b) * (b * (1 - a) * (a * (1 - b))) := by ring
  have hsum : 0 ≤ b * (1 - a) + a * (1 - b) := (add_pos hU hV).le
  have hsum1 : b * (1 - a) + a * (1 - b) ≤ 1 - a * b := by
    nlinarith [mul_pos (sub_pos.2 ha1) (sub_pos.2 hb1)]
  have key : (a' * b + a * b') ^ 2 * P * (b * (1 - a) * (a * (1 - b)))
      ≤ (k₁ + k₂) * (a * b * (1 - a * b)) * (b * (1 - a) * (a * (1 - b))) := by
    calc (a' * b + a * b') ^ 2 * P * (b * (1 - a) * (a * (1 - b)))
        = (a' * b + a * b') ^ 2 * (b * (1 - a) * (a * (1 - b))) * P := by ring
      _ ≤ (b * (1 - a) + a * (1 - b))
            * ((a' * b) ^ 2 * (a * (1 - b)) + (a * b') ^ 2 * (b * (1 - a))) * P :=
          mul_le_mul_of_nonneg_right cs hP
      _ = (b * (1 - a) + a * (1 - b))
            * ((a' * b) ^ 2 * (a * (1 - b)) * P + (a * b') ^ 2 * (b * (1 - a)) * P) := by ring
      _ ≤ (b * (1 - a) + a * (1 - b))
            * (k₁ * (a * b) * (b * (1 - a) * (a * (1 - b)))
              + k₂ * (a * b) * (b * (1 - a) * (a * (1 - b)))) :=
          mul_le_mul_of_nonneg_left (add_le_add e1 e2) hsum
      _ = (b * (1 - a) + a * (1 - b))
            * ((k₁ + k₂) * (a * b) * (b * (1 - a) * (a * (1 - b)))) := by ring
      _ ≤ (1 - a * b) * ((k₁ + k₂) * (a * b) * (b * (1 - a) * (a * (1 - b)))) :=
          mul_le_mul_of_nonneg_right hsum1
            (mul_nonneg (mul_nonneg (add_nonneg hk1 hk2) hab.le) hUV.le)
      _ = (k₁ + k₂) * (a * b * (1 - a * b)) * (b * (1 - a) * (a * (1 - b))) := by ring
  exact le_of_mul_le_mul_right key hUV

/-- **Moore–Shannon slope bound, root-free form.** For a read-once formula with `k` leaves,
`f'² · p (1 - p) ≤ k · f (1 - f)` on `(0, 1)`. -/
theorem bopp85_sqrt_derivative_sq_bound (φ : ROFormula) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    φ.probPolyDeriv p ^ 2 * (p * (1 - p)) ≤ φ.size * (φ.probPoly p * (1 - φ.probPoly p)) := by
  have hP : 0 ≤ p * (1 - p) := (mul_pos h0 (sub_pos.2 h1)).le
  induction φ with
  | leaf => simp only [ROFormula.probPolyDeriv, ROFormula.probPoly, ROFormula.size, Nat.cast_one,
      one_pow, one_mul, le_refl]
  | and a b iha ihb =>
    obtain ⟨ha0, ha1⟩ := a.probPoly_mem_Ioo h0 h1
    obtain ⟨hb0, hb1⟩ := b.probPoly_mem_Ioo h0 h1
    have := sq_and_step ha0 ha1 hb0 hb1 hP (Nat.cast_nonneg a.size) (Nat.cast_nonneg b.size) iha ihb
    simp only [ROFormula.probPolyDeriv, ROFormula.probPoly, ROFormula.size, Nat.cast_add]
    exact this
  | or a b iha ihb =>
    obtain ⟨ha0, ha1⟩ := a.probPoly_mem_Ioo h0 h1
    obtain ⟨hb0, hb1⟩ := b.probPoly_mem_Ioo h0 h1
    have iha' : a.probPolyDeriv p ^ 2 * (p * (1 - p))
        ≤ (a.size : ℝ) * ((1 - a.probPoly p) * (1 - (1 - a.probPoly p))) := by
      rw [sub_sub_cancel, mul_comm (1 - a.probPoly p)]; exact iha
    have ihb' : b.probPolyDeriv p ^ 2 * (p * (1 - p))
        ≤ (b.size : ℝ) * ((1 - b.probPoly p) * (1 - (1 - b.probPoly p))) := by
      rw [sub_sub_cancel, mul_comm (1 - b.probPoly p)]; exact ihb
    have := sq_and_step (sub_pos.2 ha1) (by linarith) (sub_pos.2 hb1) (by linarith) hP
      (Nat.cast_nonneg a.size) (Nat.cast_nonneg b.size) iha' ihb'
    simp only [ROFormula.probPolyDeriv, ROFormula.probPoly, ROFormula.size, Nat.cast_add]
    calc (a.probPolyDeriv p * (1 - b.probPoly p) + (1 - a.probPoly p) * b.probPolyDeriv p) ^ 2
          * (p * (1 - p))
        ≤ ((a.size : ℝ) + b.size)
          * ((1 - a.probPoly p) * (1 - b.probPoly p)
            * (1 - (1 - a.probPoly p) * (1 - b.probPoly p))) := this
      _ = ((a.size : ℝ) + b.size) * ((1 - (1 - a.probPoly p) * (1 - b.probPoly p))
          * (1 - (1 - (1 - a.probPoly p) * (1 - b.probPoly p)))) := by ring

/-- **Moore–Shannon square-root slope bound.** For a read-once formula with `k` leaves,
`f' / √(f (1 - f)) ≤ √k / √(p (1 - p))` on `(0, 1)`. -/
theorem bopp85_sqrt_derivative_bound (φ : ROFormula) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    φ.probPolyDeriv p / Real.sqrt (φ.probPoly p * (1 - φ.probPoly p))
      ≤ Real.sqrt φ.size / Real.sqrt (p * (1 - p)) := by
  obtain ⟨hf0, hf1⟩ := φ.probPoly_mem_Ioo h0 h1
  have hF : 0 < φ.probPoly p * (1 - φ.probPoly p) := mul_pos hf0 (sub_pos.2 hf1)
  have hP : 0 < p * (1 - p) := mul_pos h0 (sub_pos.2 h1)
  have hD : 0 < φ.probPolyDeriv p := φ.probPolyDeriv_pos h0 h1
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 hF) (Real.sqrt_pos.2 hP)]
  have h := Real.sqrt_le_sqrt (bopp85_sqrt_derivative_sq_bound φ h0 h1)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hD.le, Real.sqrt_mul (Nat.cast_nonneg _)] at h
  exact h

/-- **Integrated Moore–Shannon bound.** In the variable `arcsin (2 x - 1)`, a read-once
formula with `k` leaves stretches distances by at most `√k`. -/
theorem bopp85_arcsin_bound (φ : ROFormula) {p₁ p₂ : ℝ} (h0 : 0 ≤ p₁) (h12 : p₁ ≤ p₂)
    (h1 : p₂ ≤ 1) :
    Real.arcsin (2 * φ.probPoly p₂ - 1) - Real.arcsin (2 * φ.probPoly p₁ - 1)
      ≤ Real.sqrt φ.size * (Real.arcsin (2 * p₂ - 1) - Real.arcsin (2 * p₁ - 1)) := by
  -- `G p = √k · arcsin (2p - 1) - arcsin (2 f(p) - 1)` is monotone on `[0, 1]`.
  have hcont : ContinuousOn (fun p : ℝ => Real.sqrt φ.size * Real.arcsin (2 * p - 1)
      - Real.arcsin (2 * φ.probPoly p - 1)) (Set.Icc 0 1) := by
    apply Continuous.continuousOn
    have hc := φ.continuous_probPoly
    exact (continuous_const.mul (Real.continuous_arcsin.comp (by continuity))).sub
      (Real.continuous_arcsin.comp ((continuous_const.mul hc).sub continuous_const))
  have hderiv : ∀ p ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun p : ℝ =>
      Real.sqrt φ.size * Real.arcsin (2 * p - 1) - Real.arcsin (2 * φ.probPoly p - 1))
      (Real.sqrt φ.size * (1 / Real.sqrt (1 - (2 * p - 1) ^ 2) * 2)
        - 1 / Real.sqrt (1 - (2 * φ.probPoly p - 1) ^ 2) * (2 * φ.probPolyDeriv p)) p := by
    intro p hp
    obtain ⟨hf0, hf1⟩ := φ.probPoly_mem_Ioo hp.1 hp.2
    have hin1 : HasDerivAt (fun p : ℝ => 2 * p - 1) 2 p := by
      simpa using ((hasDerivAt_id p).const_mul 2).sub_const 1
    have hin2 : HasDerivAt (fun p : ℝ => 2 * φ.probPoly p - 1) (2 * φ.probPolyDeriv p) p :=
      ((φ.hasDerivAt_probPoly p).const_mul 2).sub_const 1
    have ha1 := (Real.hasDerivAt_arcsin (x := 2 * p - 1) (by linarith [hp.1]) (by linarith [hp.2])).comp
      p hin1
    have ha2 := (Real.hasDerivAt_arcsin (x := 2 * φ.probPoly p - 1) (by linarith) (by linarith)).comp
      p hin2
    exact (ha1.const_mul _).sub ha2
  have hmono : MonotoneOn (fun p : ℝ => Real.sqrt φ.size * Real.arcsin (2 * p - 1)
      - Real.arcsin (2 * φ.probPoly p - 1)) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont ?_ ?_
    · intro p hp
      rw [interior_Icc] at hp
      exact (hderiv p hp).differentiableAt.differentiableWithinAt
    · intro p hp
      rw [interior_Icc] at hp
      rw [(hderiv p hp).deriv]
      obtain ⟨hf0, hf1⟩ := φ.probPoly_mem_Ioo hp.1 hp.2
      have hP : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.2 hp.2)
      have hF : 0 < φ.probPoly p * (1 - φ.probPoly p) := mul_pos hf0 (sub_pos.2 hf1)
      have e1 : Real.sqrt (1 - (2 * p - 1) ^ 2) = 2 * Real.sqrt (p * (1 - p)) := by
        rw [show 1 - (2 * p - 1) ^ 2 = 2 ^ 2 * (p * (1 - p)) by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      have e2 : Real.sqrt (1 - (2 * φ.probPoly p - 1) ^ 2)
          = 2 * Real.sqrt (φ.probPoly p * (1 - φ.probPoly p)) := by
        rw [show 1 - (2 * φ.probPoly p - 1) ^ 2 = 2 ^ 2 * (φ.probPoly p * (1 - φ.probPoly p)) by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [e1, e2]
      have hb := bopp85_sqrt_derivative_bound φ hp.1 hp.2
      have hsP := Real.sqrt_pos.2 hP
      have hsF := Real.sqrt_pos.2 hF
      have e3 : Real.sqrt φ.size * (1 / (2 * Real.sqrt (p * (1 - p))) * 2)
          = Real.sqrt φ.size / Real.sqrt (p * (1 - p)) := by
        field_simp
      have e4 : 1 / (2 * Real.sqrt (φ.probPoly p * (1 - φ.probPoly p))) * (2 * φ.probPolyDeriv p)
          = φ.probPolyDeriv p / Real.sqrt (φ.probPoly p * (1 - φ.probPoly p)) := by
        field_simp
      rw [e3, e4]
      linarith
  have := hmono ⟨h0, h12.trans h1⟩ ⟨h0.trans h12, h1⟩ h12
  simp only at this
  linarith

/-! ## Section 4: The cubic slope bound -/

/-- The polynomial identity behind the cubic bound:
`1 - a² b² - (b (1 - a²) + a (1 - b²)) = (1 - a) (1 - b) (1 - a b)`. -/
theorem cubic_weight_identity (a b : ℝ) :
    1 - a ^ 2 * b ^ 2 - (b * (1 - a ^ 2) + a * (1 - b ^ 2)) = (1 - a) * (1 - b) * (1 - a * b) := by
  ring

/-- Two-term Hölder inequality with exponents `(3, 3/2)` in root-free (Radon) form:
`(s + t)³ U² V² ≤ (U + V)² (s³ V² + t³ U²)` for nonnegative reals. -/
theorem holder_three_radon {s t U V : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    (s + t) ^ 3 * (U ^ 2 * V ^ 2) ≤ (U + V) ^ 2 * (s ^ 3 * V ^ 2 + t ^ 3 * U ^ 2) := by
  have h : (U + V) ^ 2 * (s ^ 3 * V ^ 2 + t ^ 3 * U ^ 2) - (s + t) ^ 3 * (U ^ 2 * V ^ 2)
      = (s * V - t * U) ^ 2 * (2 * (s + t) * U * V + U ^ 2 * t + V ^ 2 * s) := by ring
  have hnn : 0 ≤ (s * V - t * U) ^ 2 * (2 * (s + t) * U * V + U ^ 2 * t + V ^ 2 * s) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  linarith

private theorem cube_and_step {α β a' b' P k₁ k₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hP : 0 ≤ P) (hk1 : 0 ≤ k₁) (hk2 : 0 ≤ k₂)
    (h1 : a' ^ 3 * P ≤ k₁ * (α ^ 2 * (1 - α ^ 2)) ^ 2)
    (h2 : b' ^ 3 * P ≤ k₂ * (β ^ 2 * (1 - β ^ 2)) ^ 2) :
    (a' * β ^ 2 + α ^ 2 * b') ^ 3 * P
      ≤ (k₁ + k₂) * (α ^ 2 * β ^ 2 * (1 - α ^ 2 * β ^ 2)) ^ 2 := by
  have hα2 : 0 < 1 - α ^ 2 := by nlinarith
  have hβ2 : 0 < 1 - β ^ 2 := by nlinarith
  have hU : 0 < β * (1 - α ^ 2) := mul_pos hβ0 hα2
  have hV : 0 < α * (1 - β ^ 2) := mul_pos hα0 hβ2
  have hUV : 0 < (β * (1 - α ^ 2)) ^ 2 * (α * (1 - β ^ 2)) ^ 2 := by positivity
  have hab : 0 < α ^ 2 * β ^ 2 := by positivity
  have radon := holder_three_radon (mul_nonneg ha' (sq_nonneg β)) (mul_nonneg (sq_nonneg α) hb')
    hU.le hV.le
  have e1 : (a' * β ^ 2) ^ 3 * (α * (1 - β ^ 2)) ^ 2 * P
      ≤ k₁ * (α ^ 2 * β ^ 2) ^ 2 * ((β * (1 - α ^ 2)) ^ 2 * (α * (1 - β ^ 2)) ^ 2) := by
    calc (a' * β ^ 2) ^ 3 * (α * (1 - β ^ 2)) ^ 2 * P
        = a' ^ 3 * P * (β ^ 6 * (α * (1 - β ^ 2)) ^ 2) := by ring
      _ ≤ k₁ * (α ^ 2 * (1 - α ^ 2)) ^ 2 * (β ^ 6 * (α * (1 - β ^ 2)) ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = k₁ * (α ^ 2 * β ^ 2) ^ 2 * ((β * (1 - α ^ 2)) ^ 2 * (α * (1 - β ^ 2)) ^ 2) := by ring
  have e2 : (α ^ 2 * b') ^ 3 * (β * (1 - α ^ 2)) ^ 2 * P
      ≤ k₂ * (α ^ 2 * β ^ 2) ^ 2 * ((β * (1 - α ^ 2)) ^ 2 * (α * (1 - β ^ 2)) ^ 2) := by
    calc (α ^ 2 * b') ^ 3 * (β * (1 - α ^ 2)) ^ 2 * P
        = b' ^ 3 * P * (α ^ 6 * (β * (1 - α ^ 2)) ^ 2) := by ring
      _ ≤ k₂ * (β ^ 2 * (1 - β ^ 2)) ^ 2 * (α ^ 6 * (β * (1 - α ^ 2)) ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = k₂ * (α ^ 2 * β ^ 2) ^ 2 * ((β * (1 - α ^ 2)) ^ 2 * (α * (1 - β ^ 2)) ^ 2) := by ring
  have hsum0 : 0 ≤ β * (1 - α ^ 2) + α * (1 - β ^ 2) := (add_pos hU hV).le
  have hsum1 : β * (1 - α ^ 2) + α * (1 - β ^ 2) ≤ 1 - α ^ 2 * β ^ 2 := by
    have hid := cubic_weight_identity α β
    have hnn : 0 ≤ (1 - α) * (1 - β) * (1 - α * β) :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 hα1.le) (sub_nonneg.2 hβ1.le))
        (by nlinarith [mul_pos hα0 hβ0])
    linarith
  have hsq : (β * (1 - α ^ 2) + α * (1 - β ^ 2)) ^ 2 ≤ (1 - α ^ 2 * β ^ 2) ^ 2 :=
    pow_le_pow_left₀ hsum0 hsum1 2
  have key : (a' * β ^ 2 + α ^ 2 * b') ^ 3 * P * ((β * (1 - α ^ 2)) ^ 2 * (α * (1 - β ^ 2)) ^ 2)
      ≤ (k₁ + k₂) * (α ^ 2 * β ^ 2 * (1 - α ^ 2 * β ^ 2)) ^ 2
        * ((β * (1 - α ^ 2)) ^ 2 * (α * (1 - β ^ 2)) ^ 2) := by
    calc (a' * β ^ 2 + α ^ 2 * b') ^ 3 * P * ((β * (1 - α ^ 2)) ^ 2 * (α * (1 - β ^ 2)) ^ 2)
        = (a' * β ^ 2 + α ^ 2 * b') ^ 3 * ((β * (1 - α ^ 2)) ^ 2 * (α * (1 - β ^ 2)) ^ 2) * P := by
          ring
      _ ≤ (β * (1 - α ^ 2) + α * (1 - β ^ 2)) ^ 2
            * ((a' * β ^ 2) ^ 3 * (α * (1 - β ^ 2)) ^ 2 + (α ^ 2 * b') ^ 3 * (β * (1 - α ^ 2)) ^ 2)
            * P := mul_le_mul_of_nonneg_right radon hP
      _ = (β * (1 - α ^ 2) + α * (1 - β ^ 2)) ^ 2
            * ((a' * β ^ 2) ^ 3 * (α * (1 - β ^ 2)) ^ 2 * P
              + (α ^ 2 * b') ^ 3 * (β * (1 - α ^ 2)) ^ 2 * P) := by ring
      _ ≤ (β * (1 - α ^ 2) + α * (1 - β ^ 2)) ^ 2
            * (k₁ * (α ^ 2 * β ^ 2) ^ 2 * ((β * (1 - α ^ 2)) ^ 2 * (α * (1 - β ^ 2)) ^ 2)
              + k₂ * (α ^ 2 * β ^ 2) ^ 2 * ((β * (1 - α ^ 2)) ^ 2 * (α * (1 - β ^ 2)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add e1 e2) (sq_nonneg _)
      _ = (β * (1 - α ^ 2) + α * (1 - β ^ 2)) ^ 2
            * ((k₁ + k₂) * (α ^ 2 * β ^ 2) ^ 2
              * ((β * (1 - α ^ 2)) ^ 2 * (α * (1 - β ^ 2)) ^ 2)) := by ring
      _ ≤ (1 - α ^ 2 * β ^ 2) ^ 2
            * ((k₁ + k₂) * (α ^ 2 * β ^ 2) ^ 2
              * ((β * (1 - α ^ 2)) ^ 2 * (α * (1 - β ^ 2)) ^ 2)) :=
          mul_le_mul_of_nonneg_right hsq
            (mul_nonneg (mul_nonneg (add_nonneg hk1 hk2) (sq_nonneg _)) hUV.le)
      _ = (k₁ + k₂) * (α ^ 2 * β ^ 2 * (1 - α ^ 2 * β ^ 2)) ^ 2
            * ((β * (1 - α ^ 2)) ^ 2 * (α * (1 - β ^ 2)) ^ 2) := by ring
  exact le_of_mul_le_mul_right key hUV

private theorem cube_and_step' {a b a' b' P k₁ k₂ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hP : 0 ≤ P) (hk1 : 0 ≤ k₁) (hk2 : 0 ≤ k₂)
    (h1 : a' ^ 3 * P ≤ k₁ * (a * (1 - a)) ^ 2) (h2 : b' ^ 3 * P ≤ k₂ * (b * (1 - b)) ^ 2) :
    (a' * b + a * b') ^ 3 * P ≤ (k₁ + k₂) * (a * b * (1 - a * b)) ^ 2 := by
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0.le
  have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb0.le
  have hα0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
  have hβ0 : 0 < Real.sqrt b := Real.sqrt_pos.2 hb0
  have hα1 : Real.sqrt a < 1 := by nlinarith
  have hβ1 : Real.sqrt b < 1 := by nlinarith
  have := cube_and_step (α := Real.sqrt a) (β := Real.sqrt b) (a' := a') (b' := b') (P := P)
    (k₁ := k₁) (k₂ := k₂) hα0 hα1 hβ0 hβ1 ha' hb' hP hk1 hk2 (by rw [hsa]; exact h1)
    (by rw [hsb]; exact h2)
  rw [hsa, hsb] at this
  exact this

/-- **Cubic slope bound, root-free form.** For a read-once formula with `k` leaves,
`f'³ · (p (1 - p))² ≤ k · (f (1 - f))²` on `(0, 1)`. -/
theorem bopp85_cubic_derivative_cube_bound (φ : ROFormula) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    φ.probPolyDeriv p ^ 3 * (p * (1 - p)) ^ 2
      ≤ φ.size * (φ.probPoly p * (1 - φ.probPoly p)) ^ 2 := by
  have hP : 0 ≤ (p * (1 - p)) ^ 2 := sq_nonneg _
  induction φ with
  | leaf => simp only [ROFormula.probPolyDeriv, ROFormula.probPoly, ROFormula.size, Nat.cast_one,
      one_pow, one_mul, le_refl]
  | and a b iha ihb =>
    obtain ⟨ha0, ha1⟩ := a.probPoly_mem_Ioo h0 h1
    obtain ⟨hb0, hb1⟩ := b.probPoly_mem_Ioo h0 h1
    have := cube_and_step' ha0 ha1 hb0 hb1 (a.probPolyDeriv_pos h0 h1).le
      (b.probPolyDeriv_pos h0 h1).le hP (Nat.cast_nonneg a.size) (Nat.cast_nonneg b.size) iha ihb
    simp only [ROFormula.probPolyDeriv, ROFormula.probPoly, ROFormula.size, Nat.cast_add]
    exact this
  | or a b iha ihb =>
    obtain ⟨ha0, ha1⟩ := a.probPoly_mem_Ioo h0 h1
    obtain ⟨hb0, hb1⟩ := b.probPoly_mem_Ioo h0 h1
    have iha' : a.probPolyDeriv p ^ 3 * (p * (1 - p)) ^ 2
        ≤ (a.size : ℝ) * ((1 - a.probPoly p) * (1 - (1 - a.probPoly p))) ^ 2 := by
      rw [sub_sub_cancel, mul_comm (1 - a.probPoly p)]; exact iha
    have ihb' : b.probPolyDeriv p ^ 3 * (p * (1 - p)) ^ 2
        ≤ (b.size : ℝ) * ((1 - b.probPoly p) * (1 - (1 - b.probPoly p))) ^ 2 := by
      rw [sub_sub_cancel, mul_comm (1 - b.probPoly p)]; exact ihb
    have := cube_and_step' (sub_pos.2 ha1) (by linarith) (sub_pos.2 hb1) (by linarith)
      (a.probPolyDeriv_pos h0 h1).le (b.probPolyDeriv_pos h0 h1).le hP
      (Nat.cast_nonneg a.size) (Nat.cast_nonneg b.size) iha' ihb'
    simp only [ROFormula.probPolyDeriv, ROFormula.probPoly, ROFormula.size, Nat.cast_add]
    calc (a.probPolyDeriv p * (1 - b.probPoly p) + (1 - a.probPoly p) * b.probPolyDeriv p) ^ 3
          * (p * (1 - p)) ^ 2
        ≤ ((a.size : ℝ) + b.size)
          * ((1 - a.probPoly p) * (1 - b.probPoly p)
            * (1 - (1 - a.probPoly p) * (1 - b.probPoly p))) ^ 2 := this
      _ = ((a.size : ℝ) + b.size) * ((1 - (1 - a.probPoly p) * (1 - b.probPoly p))
          * (1 - (1 - (1 - a.probPoly p) * (1 - b.probPoly p)))) ^ 2 := by ring

/-- **Boppana-style cubic slope bound.** For every read-once monotone formula `φ` with `k`
leaves and every `p ∈ (0, 1)`,
`f' / (f (1 - f)) ^ (2/3) ≤ k ^ (1/3) / (p (1 - p)) ^ (2/3)`. -/
theorem bopp85_cubic_derivative_bound (φ : ROFormula) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    φ.probPolyDeriv p / (φ.probPoly p * (1 - φ.probPoly p)) ^ (2 / 3 : ℝ)
      ≤ (φ.size : ℝ) ^ (1 / 3 : ℝ) / (p * (1 - p)) ^ (2 / 3 : ℝ) := by
  obtain ⟨hf0, hf1⟩ := φ.probPoly_mem_Ioo h0 h1
  have hF : 0 < φ.probPoly p * (1 - φ.probPoly p) := mul_pos hf0 (sub_pos.2 hf1)
  have hP : 0 < p * (1 - p) := mul_pos h0 (sub_pos.2 h1)
  have hD : 0 < φ.probPolyDeriv p := φ.probPolyDeriv_pos h0 h1
  have hk : (0 : ℝ) ≤ φ.size := Nat.cast_nonneg _
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hF _) (Real.rpow_pos_of_pos hP _)]
  have h := Real.rpow_le_rpow (by positivity) (bopp85_cubic_derivative_cube_bound φ h0 h1)
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have cube_root : ∀ x : ℝ, 0 ≤ x → (x ^ 3) ^ (1 / 3 : ℝ) = x := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have sq_root : ∀ x : ℝ, 0 ≤ x → (x ^ 2) ^ (1 / 3 : ℝ) = x ^ (2 / 3 : ℝ) := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  rw [Real.mul_rpow (by positivity) (by positivity), cube_root _ hD.le, sq_root _ hP.le,
    Real.mul_rpow hk (by positivity), sq_root _ hF.le] at h
  exact h

end PNP.Bopp85AmplificationBoundsCore
