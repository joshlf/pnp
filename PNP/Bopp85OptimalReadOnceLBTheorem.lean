/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import PNP.Bopp85ReadOnceAmpCore
import PNP.Bopp85AmplificationBoundsCore

/-!
# Lower Bounds for Read-Once Amplification and Valiant's Matching Construction

This module turns the inequalities of `PNP.Bopp85AmplificationBoundsCore` into size lower
bounds for read-once monotone formulas that amplify probabilities, in the spirit of
Ravi B. Boppana, *Amplification of probabilistic boolean formulas*, FOCS 1985
(`doi:10.1109/sfcs.1985.5`), and formalizes the matching construction of Leslie Valiant,
*Short monotone formulae for the majority function*, J. Algorithms 5(3):363–366, 1984
(`doi:10.1016/0196-6774(84)90016-6`).

## Main Results

1. **Tail amplification needs `Ω(n²)` leaves.** `bopp85_two_point_tail_lb`: if
   `f(p₀) ≤ ε₀` and `f(p₁) ≥ 1 - ε₁` then
   `(log (1/ε₀) / log (1/p₀)) * (log (1/ε₁) / log (1/(1 - p₁))) ≤ size`.
   `bopp85_tail_amplification_lb` is the symmetric case `p₀ = p`, `p₁ = 1 - p`, and
   `bopp85_tail_quadratic_lb` gives `n² ≤ 4 · size` for amplifying `(1/4, 3/4)` to
   `(2⁻ⁿ, 1 - 2⁻ⁿ)`.
2. **Central amplification needs `Ω(δ⁻³)` leaves.**
   `bopp85_central_amplification_cubic_lb`: amplifying `(1/2 - δ, 1/2 + δ)` to `(1/4, 3/4)`
   needs `(1 - 4δ²)² / (64 δ³)` leaves, beating the Moore–Shannon bound
   `(1 - 4δ²) / (16 δ²)` (`moore_shannon_central_quadratic_lb`). The same holds around any
   threshold (`bopp85_threshold_amplification_cubic_lb`).
3. **Valiant's construction.** `bopp85_valiant_matching_upper_bound`: the iterated gadget
   `iterCompose K valiant4` amplifies `(τ - δ, τ + δ)` to `(2⁻⁽ⁿ⁺¹⁾, 1 - 2⁻⁽ⁿ⁺¹⁾)` with at
   most `1024 · (1/δ)^α · n²` leaves, where `α = log 4 / log (4 (1 - τ)) ∈ (3.27, 3.28)`.
4. **Majority.** Random leaf sampling plus a union bound
   (`exists_labeling_of_amplifier`) yields monotone formulas for `MAJ_n` with
   `O(n^(α + 2)) ⊆ O(n^5.3)` leaves and depth `O(log n)`
   (`valiant_majority_formula_exists`, `bopp85_valiant_majority_n53`).
5. **Sharpness and witnesses.** Length times width equals size on `and`/`or` chains and on
   the iterated gadget; exact rational evaluations; three-input majority violates the
   read-once cubic bound for three leaves.

## Scope

The central lower bound proved here has exponent `3`; Valiant's construction has exponent
`α ≈ 3.27`. Boppana's paper closes this gap with an asymmetric weight function, which is
not formalized here. A two-point tail bound whose second denominator is `log (1/(1 - p))`
would be false (`bopp85_tail_lb_denominator_caveat`); the correct denominator for the
point `1 - p` is `log (1/p)`.
-/

set_option autoImplicit false

namespace PNP.Bopp85OptimalReadOnceLBTheorem

open PNP.Bopp85ReadOnceAmpCore PNP.Bopp85AmplificationBoundsCore Finset

/-! ## Section 1: Tail amplification requires quadratically many leaves -/

private theorem log_one_div_ratio_le {x ε : ℝ} {m : ℕ} (hx0 : 0 < x) (hx1 : x < 1)
    (h : x ^ m ≤ ε) : Real.log (1 / ε) / Real.log (1 / x) ≤ m := by
  have hε : 0 < ε := lt_of_lt_of_le (pow_pos hx0 m) h
  have hl := Real.log_le_log (pow_pos hx0 m) h
  rw [Real.log_pow] at hl
  have hlx : Real.log x < 0 := Real.log_neg hx0 hx1
  rw [one_div, one_div, Real.log_inv, Real.log_inv, div_le_iff₀ (by linarith)]
  linarith

private theorem log_one_div_ratio_nonneg {x ε : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) : 0 ≤ Real.log (1 / ε) / Real.log (1 / x) := by
  have hlx : Real.log x < 0 := Real.log_neg hx0 hx1
  have hle : Real.log ε ≤ 0 := Real.log_nonpos hε0.le hε1
  rw [one_div, one_div, Real.log_inv, Real.log_inv]
  exact div_nonneg (by linarith) (by linarith)

/-- **Two-point tail lower bound.** If a read-once monotone formula accepts with
probability at most `ε₀` at `p₀` and at least `1 - ε₁` at `p₁`, then its size is at least
`(log (1/ε₀) / log (1/p₀)) * (log (1/ε₁) / log (1/(1 - p₁)))`. -/
theorem bopp85_two_point_tail_lb (φ : ROFormula) {p₀ p₁ ε₀ ε₁ : ℝ}
    (hp₀ : 0 < p₀) (hp₀' : p₀ < 1) (hp₁ : 0 < p₁) (hp₁' : p₁ < 1) (hε₁ : ε₁ ≤ 1)
    (hrej : φ.probPoly p₀ ≤ ε₀) (hacc : 1 - ε₁ ≤ φ.probPoly p₁) :
    (Real.log (1 / ε₀) / Real.log (1 / p₀)) * (Real.log (1 / ε₁) / Real.log (1 / (1 - p₁)))
      ≤ φ.size := by
  have h1 : p₀ ^ minTerm φ ≤ ε₀ := (pow_minTerm_le_probPoly φ hp₀.le hp₀'.le).trans hrej
  have h2 : (1 - p₁) ^ minCut φ ≤ ε₁ :=
    (pow_minCut_le_one_sub_probPoly φ hp₁.le hp₁'.le).trans (by linarith)
  have hq0 : 0 < 1 - p₁ := sub_pos.2 hp₁'
  have hq1 : 1 - p₁ < 1 := by linarith
  have hA := log_one_div_ratio_le hp₀ hp₀' h1
  have hB := log_one_div_ratio_le hq0 hq1 h2
  have hB0 := log_one_div_ratio_nonneg hq0 hq1 (lt_of_lt_of_le (pow_pos hq0 _) h2) hε₁
  calc (Real.log (1 / ε₀) / Real.log (1 / p₀)) * (Real.log (1 / ε₁) / Real.log (1 / (1 - p₁)))
      ≤ (minTerm φ : ℝ) * (minCut φ : ℝ) := mul_le_mul hA hB hB0 (Nat.cast_nonneg _)
    _ ≤ φ.size := by exact_mod_cast minTerm_mul_minCut_le_size φ

/-- **Tail amplification lower bound.** A read-once monotone formula that amplifies
`(p, 1 - p)` to `(≤ ε₀, ≥ 1 - ε₁)` has at least
`(log (1/ε₀) / log (1/p)) * (log (1/ε₁) / log (1/p))` leaves. -/
theorem bopp85_tail_amplification_lb (φ : ROFormula) {p ε₀ ε₁ : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2)
    (hε₁ : ε₁ ≤ 1) (hrej : φ.probPoly p ≤ ε₀) (hacc : 1 - ε₁ ≤ φ.probPoly (1 - p)) :
    (Real.log (1 / ε₀) / Real.log (1 / p)) * (Real.log (1 / ε₁) / Real.log (1 / p)) ≤ φ.size := by
  have h := bopp85_two_point_tail_lb φ hp (by linarith) (p₁ := 1 - p) (by linarith) (by linarith)
    hε₁ hrej hacc
  rwa [sub_sub_cancel] at h

/-- **Single-point form.** If `ε₀` bounds the acceptance probability and `ε₁` the rejection
probability at the *same* point `p`, the size is at least
`(log (1/ε₀) / log (1/p)) * (log (1/ε₁) / log (1/(1 - p)))`. -/
theorem bopp85_single_point_tail_lb (φ : ROFormula) {p ε₀ ε₁ : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hε₁ : ε₁ ≤ 1) (hrej : φ.probPoly p ≤ ε₀) (hacc : 1 - ε₁ ≤ φ.probPoly p) :
    (Real.log (1 / ε₀) / Real.log (1 / p)) * (Real.log (1 / ε₁) / Real.log (1 / (1 - p)))
      ≤ φ.size :=
  bopp85_two_point_tail_lb φ hp hp' hp hp' hε₁ hrej hacc

/-- **Caveat on denominators.** For amplification from `(p, 1 - p)` the second denominator
must be `log (1/p)`, not `log (1/(1 - p))`: a single leaf sends `(1/4, 3/4)` to `(1/4, 3/4)`,
so `ε₀ = ε₁ = p = 1/4`, yet `(log 4 / log 4) * (log 4 / log (4/3)) > 1` leaf. -/
theorem bopp85_tail_lb_denominator_caveat :
    ROFormula.leaf.probPoly (1 / 4) ≤ 1 / 4 ∧ 1 - 1 / 4 ≤ ROFormula.leaf.probPoly (1 - 1 / 4) ∧
      (ROFormula.leaf.size : ℝ)
        < (Real.log 4 / Real.log 4) * (Real.log 4 / Real.log (4 / 3)) := by
  refine ⟨le_refl _, le_refl _, ?_⟩
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hlt : Real.log (4 / 3) < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  rw [div_self h4.ne', one_mul]
  simp only [ROFormula.size, Nat.cast_one]
  exact (one_lt_div h43).2 hlt

/-- **Quadratic tail lower bound.** A read-once monotone formula that amplifies
`(1/4, 3/4)` to `(2⁻ⁿ, 1 - 2⁻ⁿ)` has at least `n² / 4` leaves. -/
theorem bopp85_tail_quadratic_lb (φ : ROFormula) (n : ℕ)
    (hrej : φ.probPoly (1 / 4) ≤ (1 / 2) ^ n) (hacc : 1 - (1 / 2) ^ n ≤ φ.probPoly (3 / 4)) :
    n ^ 2 ≤ 4 * φ.size := by
  have hquarter : ∀ m : ℕ, ((1 : ℝ) / 4) ^ m = (1 / 2) ^ (2 * m) := by
    intro m; rw [pow_mul]; norm_num
  have key : ∀ m : ℕ, ((1 : ℝ) / 4) ^ m ≤ (1 / 2) ^ n → n ≤ 2 * m := by
    intro m hm
    by_contra hlt
    rw [not_le] at hlt
    have : ((1 : ℝ) / 2) ^ n < (1 / 2) ^ (2 * m) :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt
    rw [hquarter] at hm
    linarith
  have h1 : n ≤ 2 * minTerm φ :=
    key _ ((pow_minTerm_le_probPoly φ (by norm_num) (by norm_num)).trans hrej)
  have h2 : n ≤ 2 * minCut φ := by
    apply key
    have h := pow_minCut_le_one_sub_probPoly φ (p := 3 / 4) (by norm_num) (by norm_num)
    norm_num at h ⊢
    linarith
  have h3 := minTerm_mul_minCut_le_size φ
  calc n ^ 2 = n * n := sq n
    _ ≤ (2 * minTerm φ) * (2 * minCut φ) := Nat.mul_le_mul h1 h2
    _ = 4 * (minTerm φ * minCut φ) := by ring
    _ ≤ 4 * φ.size := Nat.mul_le_mul_left 4 h3

/-- **Quadratic tail lower bound from any constant bias.** Amplifying `(p, 1 - p)` to
`(2⁻ⁿ, 1 - 2⁻ⁿ)` needs at least `(n log 2 / log (1/p))²` leaves. -/
theorem bopp85_tail_quadratic_lb_general (φ : ROFormula) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2)
    (n : ℕ) (hrej : φ.probPoly p ≤ (1 / 2) ^ n) (hacc : 1 - (1 / 2) ^ n ≤ φ.probPoly (1 - p)) :
    ((n : ℝ) * Real.log 2 / Real.log (1 / p)) ^ 2 ≤ φ.size := by
  have hε : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h := bopp85_tail_amplification_lb φ hp hp' hε hrej hacc
  have h2 : (1 : ℝ) / (1 / 2) ^ n = 2 ^ n := by rw [div_pow, one_pow, one_div_one_div]
  rw [h2, Real.log_pow] at h
  rw [sq]
  exact h

/-! ## Section 2: Central amplification requires cubically many leaves -/

private theorem mul_one_sub_ge_of_mem {ξ p₁ p₂ m : ℝ} (h1 : p₁ ≤ ξ) (h2 : ξ ≤ p₂)
    (hm1 : m ≤ p₁ * (1 - p₁)) (hm2 : m ≤ p₂ * (1 - p₂)) : m ≤ ξ * (1 - ξ) := by
  rcases le_total ξ (1 - p₁) with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h2) (by linarith : (0 : ℝ) ≤ ξ + p₂ - 1)]

/-- **Cubic stretching bound on an interval.** If `m ≤ x (1 - x)` at both endpoints of
`[p₁, p₂] ⊆ (0, 1)`, then `16 m² (f(p₂) - f(p₁))³ ≤ size · (p₂ - p₁)³`. -/
theorem bopp85_cubic_interval_bound (φ : ROFormula) {p₁ p₂ m : ℝ} (h0 : 0 < p₁) (h12 : p₁ < p₂)
    (h1 : p₂ < 1) (hm0 : 0 ≤ m) (hm1 : m ≤ p₁ * (1 - p₁)) (hm2 : m ≤ p₂ * (1 - p₂)) :
    16 * m ^ 2 * (φ.probPoly p₂ - φ.probPoly p₁) ^ 3 ≤ φ.size * (p₂ - p₁) ^ 3 := by
  obtain ⟨ξ, ⟨hξ1, hξ2⟩, hξ⟩ := exists_deriv_eq_slope (φ.probPoly) h12
    φ.continuous_probPoly.continuousOn φ.differentiable_probPoly.differentiableOn
  rw [ROFormula.deriv_probPoly] at hξ
  have hξ0 : 0 < ξ := h0.trans hξ1
  have hξ1' : ξ < 1 := hξ2.trans h1
  have hΔ : 0 < p₂ - p₁ := sub_pos.2 h12
  have hD : 0 < φ.probPolyDeriv ξ := φ.probPolyDeriv_pos hξ0 hξ1'
  have hdiff : φ.probPoly p₂ - φ.probPoly p₁ = φ.probPolyDeriv ξ * (p₂ - p₁) := by
    rw [hξ]; field_simp
  have hcube := bopp85_cubic_derivative_cube_bound φ hξ0 hξ1'
  obtain ⟨hf0, hf1⟩ := φ.probPoly_mem_Ioo hξ0 hξ1'
  have hF0 : 0 ≤ φ.probPoly ξ * (1 - φ.probPoly ξ) := (mul_pos hf0 (sub_pos.2 hf1)).le
  have hF1 : φ.probPoly ξ * (1 - φ.probPoly ξ) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (φ.probPoly ξ - 1 / 2)]
  have hF2 : (φ.probPoly ξ * (1 - φ.probPoly ξ)) ^ 2 ≤ 1 / 16 := by
    calc (φ.probPoly ξ * (1 - φ.probPoly ξ)) ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hF0 hF1 2
      _ = 1 / 16 := by norm_num
  have hmξ : m ≤ ξ * (1 - ξ) := mul_one_sub_ge_of_mem hξ1.le hξ2.le hm1 hm2
  have hm2' : m ^ 2 ≤ (ξ * (1 - ξ)) ^ 2 := pow_le_pow_left₀ hm0 hmξ 2
  have hk : (0 : ℝ) ≤ φ.size := Nat.cast_nonneg _
  have hD3 : 0 < φ.probPolyDeriv ξ ^ 3 := pow_pos hD 3
  have hmain : 16 * m ^ 2 * φ.probPolyDeriv ξ ^ 3 ≤ φ.size := by
    have e1 : φ.probPolyDeriv ξ ^ 3 * m ^ 2 ≤ φ.probPolyDeriv ξ ^ 3 * (ξ * (1 - ξ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hm2' hD3.le
    have e2 : (φ.size : ℝ) * (φ.probPoly ξ * (1 - φ.probPoly ξ)) ^ 2 ≤ φ.size * (1 / 16) :=
      mul_le_mul_of_nonneg_left hF2 hk
    linarith
  rw [hdiff, mul_pow]
  calc 16 * m ^ 2 * (φ.probPolyDeriv ξ ^ 3 * (p₂ - p₁) ^ 3)
      = 16 * m ^ 2 * φ.probPolyDeriv ξ ^ 3 * (p₂ - p₁) ^ 3 := by ring
    _ ≤ φ.size * (p₂ - p₁) ^ 3 := mul_le_mul_of_nonneg_right hmain (pow_pos hΔ 3).le

/-- **Quadratic (Moore–Shannon) stretching bound on an interval:**
`4 m (f(p₂) - f(p₁))² ≤ size · (p₂ - p₁)²`. -/
theorem moore_shannon_interval_bound (φ : ROFormula) {p₁ p₂ m : ℝ} (h0 : 0 < p₁) (h12 : p₁ < p₂)
    (h1 : p₂ < 1) (hm1 : m ≤ p₁ * (1 - p₁)) (hm2 : m ≤ p₂ * (1 - p₂)) :
    4 * m * (φ.probPoly p₂ - φ.probPoly p₁) ^ 2 ≤ φ.size * (p₂ - p₁) ^ 2 := by
  obtain ⟨ξ, ⟨hξ1, hξ2⟩, hξ⟩ := exists_deriv_eq_slope (φ.probPoly) h12
    φ.continuous_probPoly.continuousOn φ.differentiable_probPoly.differentiableOn
  rw [ROFormula.deriv_probPoly] at hξ
  have hξ0 : 0 < ξ := h0.trans hξ1
  have hξ1' : ξ < 1 := hξ2.trans h1
  have hΔ : 0 < p₂ - p₁ := sub_pos.2 h12
  have hdiff : φ.probPoly p₂ - φ.probPoly p₁ = φ.probPolyDeriv ξ * (p₂ - p₁) := by
    rw [hξ]; field_simp
  have hsq := bopp85_sqrt_derivative_sq_bound φ hξ0 hξ1'
  have hF1 : φ.probPoly ξ * (1 - φ.probPoly ξ) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (φ.probPoly ξ - 1 / 2)]
  have hmξ : m ≤ ξ * (1 - ξ) := mul_one_sub_ge_of_mem hξ1.le hξ2.le hm1 hm2
  have hk : (0 : ℝ) ≤ φ.size := Nat.cast_nonneg _
  have hmain : 4 * m * φ.probPolyDeriv ξ ^ 2 ≤ φ.size := by
    have e1 : φ.probPolyDeriv ξ ^ 2 * m ≤ φ.probPolyDeriv ξ ^ 2 * (ξ * (1 - ξ)) :=
      mul_le_mul_of_nonneg_left hmξ (sq_nonneg _)
    have e2 : (φ.size : ℝ) * (φ.probPoly ξ * (1 - φ.probPoly ξ)) ≤ φ.size * (1 / 4) :=
      mul_le_mul_of_nonneg_left hF1 hk
    linarith
  rw [hdiff, mul_pow]
  calc 4 * m * (φ.probPolyDeriv ξ ^ 2 * (p₂ - p₁) ^ 2)
      = 4 * m * φ.probPolyDeriv ξ ^ 2 * (p₂ - p₁) ^ 2 := by ring
    _ ≤ φ.size * (p₂ - p₁) ^ 2 := mul_le_mul_of_nonneg_right hmain (sq_nonneg _)

/-- **Cubic lower bound around any threshold.** Amplifying `(θ - δ, θ + δ)` to `(1/4, 3/4)`
needs at least `m² / (4 δ³)` leaves, where `m` is the smaller of `x (1 - x)` at the two
endpoints. For a fixed threshold this is `Ω(δ⁻³)`. -/
theorem bopp85_threshold_amplification_cubic_lb (φ : ROFormula) {θ δ : ℝ} (hδ0 : 0 < δ)
    (hlo0 : 0 < θ - δ) (hhi1 : θ + δ < 1) (hlo : φ.probPoly (θ - δ) ≤ 1 / 4)
    (hhi : 3 / 4 ≤ φ.probPoly (θ + δ)) :
    (min ((θ - δ) * (1 - (θ - δ))) ((θ + δ) * (1 - (θ + δ)))) ^ 2 / (4 * δ ^ 3) ≤ φ.size := by
  have hm0 : 0 ≤ min ((θ - δ) * (1 - (θ - δ))) ((θ + δ) * (1 - (θ + δ))) :=
    le_min (mul_nonneg hlo0.le (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have h := bopp85_cubic_interval_bound φ hlo0 (by linarith : θ - δ < θ + δ) hhi1 hm0
    (min_le_left _ _) (min_le_right _ _)
  have hgap : (1 : ℝ) / 2 ≤ φ.probPoly (θ + δ) - φ.probPoly (θ - δ) := by linarith
  have hgap3 : ((1 : ℝ) / 2) ^ 3 ≤ (φ.probPoly (θ + δ) - φ.probPoly (θ - δ)) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hgap 3
  rw [div_le_iff₀ (by positivity)]
  have hm2 : 0 ≤ (min ((θ - δ) * (1 - (θ - δ))) ((θ + δ) * (1 - (θ + δ)))) ^ 2 := sq_nonneg _
  have e : θ + δ - (θ - δ) = 2 * δ := by ring
  rw [e] at h
  nlinarith [mul_le_mul_of_nonneg_left hgap3 hm2]

/-- **Flagship central lower bound.** A read-once monotone formula that amplifies
`(1/2 - δ, 1/2 + δ)` to `(1/4, 3/4)` has at least `(1 - 4δ²)² / (64 δ³)` leaves. -/
theorem bopp85_central_amplification_cubic_lb (φ : ROFormula) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) (hlo : φ.probPoly (1 / 2 - δ) ≤ 1 / 4)
    (hhi : 3 / 4 ≤ φ.probPoly (1 / 2 + δ)) :
    (1 - 4 * δ ^ 2) ^ 2 / (64 * δ ^ 3) ≤ φ.size := by
  have hm : (0 : ℝ) ≤ 1 / 4 - δ ^ 2 := by nlinarith
  have h := bopp85_cubic_interval_bound φ (by linarith : (0 : ℝ) < 1 / 2 - δ)
    (by linarith : 1 / 2 - δ < 1 / 2 + δ) (by linarith) hm
    (by nlinarith) (by nlinarith)
  have hgap : (1 : ℝ) / 2 ≤ φ.probPoly (1 / 2 + δ) - φ.probPoly (1 / 2 - δ) := by linarith
  have hgap3 : ((1 : ℝ) / 2) ^ 3 ≤ (φ.probPoly (1 / 2 + δ) - φ.probPoly (1 / 2 - δ)) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hgap 3
  rw [div_le_iff₀ (by positivity)]
  have e : (1 : ℝ) / 2 + δ - (1 / 2 - δ) = 2 * δ := by ring
  rw [e] at h
  nlinarith [mul_le_mul_of_nonneg_left hgap3 (sq_nonneg (1 / 4 - δ ^ 2))]

/-- For `δ ≤ 1/4` the central lower bound reads `size ≥ (9/1024) · (1/δ)³`. -/
theorem bopp85_central_amplification_cubic_lb' (φ : ROFormula) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 4) (hlo : φ.probPoly (1 / 2 - δ) ≤ 1 / 4)
    (hhi : 3 / 4 ≤ φ.probPoly (1 / 2 + δ)) :
    (9 / 1024 : ℝ) * (1 / δ) ^ 3 ≤ φ.size := by
  have h := bopp85_central_amplification_cubic_lb φ hδ0 (by linarith) hlo hhi
  have h34 : (3 : ℝ) / 4 ≤ 1 - 4 * δ ^ 2 := by nlinarith
  have hsq : ((3 : ℝ) / 4) ^ 2 ≤ (1 - 4 * δ ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) h34 2
  have hδ3 : 0 < 64 * δ ^ 3 := by positivity
  calc (9 / 1024 : ℝ) * (1 / δ) ^ 3 = (3 / 4) ^ 2 / (64 * δ ^ 3) := by
        field_simp; ring
    _ ≤ (1 - 4 * δ ^ 2) ^ 2 / (64 * δ ^ 3) := div_le_div_of_nonneg_right hsq hδ3.le
    _ ≤ φ.size := h

/-- **`Ω(n³)` for the majority gap.** A read-once monotone formula that amplifies the gap
`(1/2 - 1/n, 1/2 + 1/n)` to `(1/4, 3/4)` has at least `9 n³ / 1024` leaves. -/
theorem bopp85_majority_gap_cubic_lb (φ : ROFormula) (n : ℕ) (hn : 4 ≤ n)
    (hlo : φ.probPoly (1 / 2 - 1 / n) ≤ 1 / 4) (hhi : 3 / 4 ≤ φ.probPoly (1 / 2 + 1 / n)) :
    (9 / 1024 : ℝ) * (n : ℝ) ^ 3 ≤ φ.size := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hδ1 : (1 : ℝ) / n ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
  have h := bopp85_central_amplification_cubic_lb' φ (by positivity) hδ1 hlo hhi
  rwa [one_div_one_div] at h

/-- **Moore–Shannon central lower bound.** The square-root slope bound only gives
`(1 - 4δ²) / (16 δ²)` leaves for the same amplification task. -/
theorem moore_shannon_central_quadratic_lb (φ : ROFormula) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) (hlo : φ.probPoly (1 / 2 - δ) ≤ 1 / 4)
    (hhi : 3 / 4 ≤ φ.probPoly (1 / 2 + δ)) :
    (1 - 4 * δ ^ 2) / (16 * δ ^ 2) ≤ φ.size := by
  have hm : (0 : ℝ) ≤ 1 / 4 - δ ^ 2 := by nlinarith
  have h := moore_shannon_interval_bound φ (m := 1 / 4 - δ ^ 2) (by linarith : (0 : ℝ) < 1 / 2 - δ)
    (by linarith : 1 / 2 - δ < 1 / 2 + δ) (by linarith) (by nlinarith) (by nlinarith)
  have hgap : (1 : ℝ) / 2 ≤ φ.probPoly (1 / 2 + δ) - φ.probPoly (1 / 2 - δ) := by linarith
  have hgap2 : ((1 : ℝ) / 2) ^ 2 ≤ (φ.probPoly (1 / 2 + δ) - φ.probPoly (1 / 2 - δ)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hgap 2
  rw [div_le_iff₀ (by positivity)]
  have e : (1 : ℝ) / 2 + δ - (1 / 2 - δ) = 2 * δ := by ring
  rw [e] at h
  nlinarith [mul_le_mul_of_nonneg_left hgap2 hm]

/-- For `δ ≤ 1/5` the cubic bound is strictly larger than the Moore–Shannon bound. -/
theorem bopp85_cubic_beats_quadratic {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 5) :
    (1 - 4 * δ ^ 2) / (16 * δ ^ 2) < (1 - 4 * δ ^ 2) ^ 2 / (64 * δ ^ 3) := by
  have h1 : 0 < 1 - 4 * δ ^ 2 := by nlinarith
  have h2 : 0 < 1 - 4 * δ ^ 2 - 4 * δ := by nlinarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h3 : 0 < 16 * δ ^ 2 * (1 - 4 * δ ^ 2) * (1 - 4 * δ ^ 2 - 4 * δ) :=
    mul_pos (mul_pos (by positivity) h1) h2
  nlinarith

/-! ## Section 3: Valiant's iterated gadget — the central phase -/

/-- The slope `λ = 4 (1 - τ) ≈ 1.528` of Valiant's map at its fixed point. -/
noncomputable def valiantSlope : ℝ := 4 * (1 - goldenTau)

/-- Rational bounds `1.52784 < λ < 1.52788`. -/
theorem valiantSlope_bounds :
    (152784 : ℝ) / 100000 < valiantSlope ∧ valiantSlope < 152788 / 100000 := by
  obtain ⟨h1, h2⟩ := goldenTau_bounds
  unfold valiantSlope
  constructor <;> linarith

/-- Valiant's exponent `α = log 4 / log (4 (1 - τ)) ≈ 3.27`: each iteration multiplies the
size by `4` and the gap by about `λ`, and `4 = λ ^ α`. -/
noncomputable def valiantExponent : ℝ := Real.log 4 / Real.log valiantSlope

/-- `λ ^ α = 4`. -/
theorem valiantSlope_rpow_exponent : valiantSlope ^ valiantExponent = 4 := by
  have hsl : 0 < valiantSlope := by linarith [valiantSlope_bounds.1]
  have hlog : 0 < Real.log valiantSlope := Real.log_pos (by linarith [valiantSlope_bounds.1])
  have h : Real.log valiantSlope * valiantExponent = Real.log 4 := by
    unfold valiantExponent; field_simp
  rw [Real.rpow_def_of_pos hsl, h, Real.exp_log (by norm_num)]

/-- **Valiant's exponent lies strictly between `3.27` and `3.28`.** In particular it is
strictly larger than the exponent `3` of the cubic lower bound. -/
theorem valiantExponent_bounds :
    (327 : ℝ) / 100 < valiantExponent ∧ valiantExponent < 328 / 100 := by
  obtain ⟨h1, h2⟩ := valiantSlope_bounds
  have hsl : 0 < valiantSlope := by linarith
  have hlog : 0 < Real.log valiantSlope := Real.log_pos (by linarith)
  unfold valiantExponent
  constructor
  · rw [lt_div_iff₀ hlog]
    have hpow : valiantSlope ^ 327 < (4 : ℝ) ^ 100 := by
      have h109 : valiantSlope ^ 109 < 2 ^ 66 * (1587 / 1000) := by
        calc valiantSlope ^ 109 ≤ ((38197 : ℝ) / 25000) ^ 109 :=
              pow_le_pow_left₀ hsl.le (by linarith) 109
          _ < 2 ^ 66 * (1587 / 1000) := by norm_num
      calc valiantSlope ^ 327 = (valiantSlope ^ 109) ^ 3 := by rw [← pow_mul]
        _ < (2 ^ 66 * (1587 / 1000)) ^ 3 :=
            pow_lt_pow_left₀ h109 (pow_pos hsl 109).le (by norm_num)
        _ < 4 ^ 100 := by norm_num
    have h := Real.log_lt_log (pow_pos hsl 327) hpow
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  · rw [div_lt_iff₀ hlog]
    have hpow : (4 : ℝ) ^ 25 < valiantSlope ^ 82 := by
      calc (4 : ℝ) ^ 25 < ((1527 : ℝ) / 1000) ^ 82 := by norm_num
        _ ≤ valiantSlope ^ 82 := pow_le_pow_left₀ (by norm_num) (by linarith) 82
    have h := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith

/-- Valiant's exponent is positive. -/
theorem valiantExponent_pos : 0 < valiantExponent := by
  linarith [valiantExponent_bounds.1]

/-- Iterates of Valiant's map stay in the unit interval. -/
theorem valiantStep_iterate_mem (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ valiantStep^[k] p ∧ valiantStep^[k] p ≤ 1 := by
  rw [← probPoly_iterCompose_valiant4]
  exact ROFormula.probPoly_mem_Icc _ hp0 hp1

/-- Iterates of Valiant's map are monotone on the unit interval. -/
theorem valiantStep_iterate_mono (k : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    valiantStep^[k] p ≤ valiantStep^[k] q := by
  rw [← probPoly_iterCompose_valiant4, ← probPoly_iterCompose_valiant4]
  exact ROFormula.probPoly_le_of_le _ hp hpq hq

/-- Valiant's map is monotone on the unit interval. -/
theorem valiantStep_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    valiantStep p ≤ valiantStep q := valiantStep_iterate_mono 1 hp hpq hq

/-- Valiant's map is strictly monotone on the unit interval. -/
theorem valiantStep_strictMono {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) :
    valiantStep p < valiantStep q := by
  rw [← probPoly_valiant4, ← probPoly_valiant4]
  exact valiant4.strictMonoOn_probPoly ⟨hp, hpq.le.trans hq⟩ ⟨hp.trans hpq.le, hq⟩ hpq

/-- Taylor expansion of Valiant's map around its fixed point `τ`:
`v(τ + y) - τ = λ y - (4 - 6τ) y² - 4τ y³ - y⁴`. -/
theorem valiantStep_goldenTau_add (y : ℝ) :
    valiantStep (goldenTau + y) - goldenTau
      = (4 - 4 * goldenTau) * y - (4 - 6 * goldenTau) * y ^ 2 - 4 * goldenTau * y ^ 3 - y ^ 4 := by
  have h := goldenTau_sq
  unfold valiantStep
  linear_combination ((-(goldenTau ^ 2) + goldenTau) + (-4 * goldenTau + 4) * y - 6 * y ^ 2) * h

private theorem slope_product_lb :
    (8 : ℝ) / 10 ≤ (4 - 4 * goldenTau) * (3 - 4 * goldenTau) := by
  obtain ⟨ht1, ht2⟩ := goldenTau_bounds
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - 4 * goldenTau - 152784 / 100000)
    (by linarith : (0 : ℝ) ≤ 3 - 4 * goldenTau - 52784 / 100000)]

/-- One step above the fixed point: with `y = u - τ` and `g = v(u) - τ`, the potential
`x / (1 - x)` grows by at least the factor `λ`, in the cross-multiplied form
`λ y (1 - g) ≤ g (1 - y)`. -/
private theorem upper_step {y : ℝ} (hy0 : 0 < y) (hy1 : goldenTau + y < 3 / 4) :
    (4 - 4 * goldenTau) * y * (1 - (valiantStep (goldenTau + y) - goldenTau))
      ≤ (valiantStep (goldenTau + y) - goldenTau) * (1 - y) := by
  obtain ⟨ht1, ht2⟩ := goldenTau_bounds
  have hg := valiantStep_goldenTau_add y
  have hyb : 0 ≤ 13197 / 100000 - y := by linarith
  have hA : (4 - 6 * goldenTau) + 4 * goldenTau * y + y ^ 2 ≤ 64 / 100 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ goldenTau) hyb, mul_nonneg hy0.le hyb]
  have hB0 : 0 ≤ 1 + (3 - 4 * goldenTau) * y := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 - 4 * goldenTau) hy0.le]
  have hB : 1 + (3 - 4 * goldenTau) * y ≤ 107 / 100 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ goldenTau - 61803 / 100000) hy0.le]
  have hAB : ((4 - 6 * goldenTau) + 4 * goldenTau * y + y ^ 2) * (1 + (3 - 4 * goldenTau) * y)
      ≤ 64 / 100 * (107 / 100) :=
    (mul_le_mul_of_nonneg_right hA hB0).trans (mul_le_mul_of_nonneg_left hB (by norm_num))
  have hL := slope_product_lb
  have key : (valiantStep (goldenTau + y) - goldenTau) * (1 - y)
      - (4 - 4 * goldenTau) * y * (1 - (valiantStep (goldenTau + y) - goldenTau))
      = y ^ 2 * ((4 - 4 * goldenTau) * (3 - 4 * goldenTau)
        - ((4 - 6 * goldenTau) + 4 * goldenTau * y + y ^ 2) * (1 + (3 - 4 * goldenTau) * y)) := by
    rw [hg]; ring
  have hnn : 0 ≤ y ^ 2 * ((4 - 4 * goldenTau) * (3 - 4 * goldenTau)
      - ((4 - 6 * goldenTau) + 4 * goldenTau * y + y ^ 2) * (1 + (3 - 4 * goldenTau) * y)) :=
    mul_nonneg (sq_nonneg y) (by linarith)
  linarith

/-- One step below the fixed point: with `y = τ - l` and `g = τ - v(l)`, again
`λ y (1 - g) ≤ g (1 - y)`. -/
private theorem lower_step {y : ℝ} (hy0 : 0 < y) (hy1 : 1 / 4 < goldenTau - y) :
    (4 - 4 * goldenTau) * y * (1 - (goldenTau - valiantStep (goldenTau - y)))
      ≤ (goldenTau - valiantStep (goldenTau - y)) * (1 - y) := by
  obtain ⟨ht1, ht2⟩ := goldenTau_bounds
  have hg : goldenTau - valiantStep (goldenTau - y)
      = (4 - 4 * goldenTau) * y + (4 - 6 * goldenTau) * y ^ 2 - 4 * goldenTau * y ^ 3 + y ^ 4 := by
    have h := valiantStep_goldenTau_add (-y)
    rw [← sub_eq_add_neg] at h
    linear_combination -h
  have hyb : 0 ≤ 36804 / 100000 - y := by linarith
  have hA : -(4 - 6 * goldenTau) + 4 * goldenTau * y - y ^ 2 ≤ 62 / 100 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ goldenTau) hyb, sq_nonneg y]
  have hB0 : 0 ≤ 1 + (3 - 4 * goldenTau) * y := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 - 4 * goldenTau) hy0.le]
  have hB : 1 + (3 - 4 * goldenTau) * y ≤ 120 / 100 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ goldenTau - 61803 / 100000) hy0.le]
  have hAB : (-(4 - 6 * goldenTau) + 4 * goldenTau * y - y ^ 2) * (1 + (3 - 4 * goldenTau) * y)
      ≤ 62 / 100 * (120 / 100) :=
    (mul_le_mul_of_nonneg_right hA hB0).trans (mul_le_mul_of_nonneg_left hB (by norm_num))
  have hL := slope_product_lb
  have key : (goldenTau - valiantStep (goldenTau - y)) * (1 - y)
      - (4 - 4 * goldenTau) * y * (1 - (goldenTau - valiantStep (goldenTau - y)))
      = y ^ 2 * ((4 - 4 * goldenTau) * (3 - 4 * goldenTau)
        - (-(4 - 6 * goldenTau) + 4 * goldenTau * y - y ^ 2) * (1 + (3 - 4 * goldenTau) * y)) := by
    rw [hg]; ring
  have hnn : 0 ≤ y ^ 2 * ((4 - 4 * goldenTau) * (3 - 4 * goldenTau)
      - (-(4 - 6 * goldenTau) + 4 * goldenTau * y - y ^ 2) * (1 + (3 - 4 * goldenTau) * y)) :=
    mul_nonneg (sq_nonneg y) (by linarith)
  linarith

private theorem valiantStep_three_quarters : valiantStep (3 / 4) = 207 / 256 := by
  norm_num [valiantStep]

private theorem valiantStep_one_quarter : valiantStep (1 / 4) = 31 / 256 := by
  norm_num [valiantStep]

/-- Invariant for the orbit of `τ + δ`: either it has reached `3/4`, or its gap `y_j` above
`τ` satisfies `δ λ^j ≤ y_j / (1 - y_j)`. -/
private theorem upper_invariant {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : goldenTau + δ ≤ 1) (j : ℕ) :
    3 / 4 ≤ valiantStep^[j] (goldenTau + δ) ∨
      (goldenTau < valiantStep^[j] (goldenTau + δ) ∧ valiantStep^[j] (goldenTau + δ) < 3 / 4 ∧
        δ * (4 - 4 * goldenTau) ^ j * (1 - (valiantStep^[j] (goldenTau + δ) - goldenTau))
          ≤ valiantStep^[j] (goldenTau + δ) - goldenTau) := by
  obtain ⟨ht1, ht2⟩ := goldenTau_bounds
  induction j with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
    by_cases h : 3 / 4 ≤ goldenTau + δ
    · exact Or.inl h
    · right
      refine ⟨by linarith, by linarith, ?_⟩
      nlinarith
  | succ j ih =>
    have hmem := valiantStep_iterate_mem j (p := goldenTau + δ) (by linarith) hδ1
    rw [Function.iterate_succ_apply']
    obtain ⟨u, hu⟩ : ∃ u, u = valiantStep^[j] (goldenTau + δ) := ⟨_, rfl⟩
    rw [← hu] at ih hmem ⊢
    rcases ih with h | ⟨h1, h2, h3⟩
    · left
      have := valiantStep_mono (by norm_num : (0 : ℝ) ≤ 3 / 4) h hmem.2
      rw [valiantStep_three_quarters] at this
      linarith
    · by_cases h : 3 / 4 ≤ valiantStep u
      · exact Or.inl h
      · right
        have hvτ : goldenTau < valiantStep u := by
          have := valiantStep_strictMono (by linarith : (0 : ℝ) ≤ goldenTau) h1 hmem.2
          rwa [valiantStep_goldenTau] at this
        refine ⟨hvτ, by linarith, ?_⟩
        have hy0 : 0 < u - goldenTau := sub_pos.2 h1
        have e : goldenTau + (u - goldenTau) = u := by ring
        have hstep := upper_step hy0 (by rw [e]; exact h2)
        rw [e] at hstep
        have hv1 : valiantStep u ≤ 1 := (valiantStep_iterate_mem 1 hmem.1 hmem.2).2
        have hg1 : 0 ≤ 1 - (valiantStep u - goldenTau) := by linarith
        have hsl : 0 ≤ 4 - 4 * goldenTau := by linarith
        have hy1 : 0 < 1 - (u - goldenTau) := by linarith
        have hmul : δ * (4 - 4 * goldenTau) ^ (j + 1) * (1 - (valiantStep u - goldenTau))
            * (1 - (u - goldenTau)) ≤ (valiantStep u - goldenTau) * (1 - (u - goldenTau)) := by
          calc δ * (4 - 4 * goldenTau) ^ (j + 1) * (1 - (valiantStep u - goldenTau))
                * (1 - (u - goldenTau))
              = (δ * (4 - 4 * goldenTau) ^ j * (1 - (u - goldenTau)))
                * ((4 - 4 * goldenTau) * (1 - (valiantStep u - goldenTau))) := by ring
            _ ≤ (u - goldenTau) * ((4 - 4 * goldenTau) * (1 - (valiantStep u - goldenTau))) :=
                mul_le_mul_of_nonneg_right h3 (mul_nonneg hsl hg1)
            _ = (4 - 4 * goldenTau) * (u - goldenTau) * (1 - (valiantStep u - goldenTau)) := by
                ring
            _ ≤ (valiantStep u - goldenTau) * (1 - (u - goldenTau)) := hstep
        exact le_of_mul_le_mul_right hmul hy1

/-- Invariant for the orbit of `τ - δ`: either it has dropped to `1/4`, or its gap `y_j`
below `τ` satisfies `δ λ^j ≤ y_j / (1 - y_j)`. -/
private theorem lower_invariant {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : 0 ≤ goldenTau - δ) (j : ℕ) :
    valiantStep^[j] (goldenTau - δ) ≤ 1 / 4 ∨
      (1 / 4 < valiantStep^[j] (goldenTau - δ) ∧ valiantStep^[j] (goldenTau - δ) < goldenTau ∧
        δ * (4 - 4 * goldenTau) ^ j * (1 - (goldenTau - valiantStep^[j] (goldenTau - δ)))
          ≤ goldenTau - valiantStep^[j] (goldenTau - δ)) := by
  obtain ⟨ht1, ht2⟩ := goldenTau_bounds
  induction j with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
    by_cases h : goldenTau - δ ≤ 1 / 4
    · exact Or.inl h
    · right
      refine ⟨by linarith, by linarith, ?_⟩
      nlinarith
  | succ j ih =>
    have hmem := valiantStep_iterate_mem j (p := goldenTau - δ) hδ1 (by linarith)
    rw [Function.iterate_succ_apply']
    obtain ⟨u, hu⟩ : ∃ u, u = valiantStep^[j] (goldenTau - δ) := ⟨_, rfl⟩
    rw [← hu] at ih hmem ⊢
    rcases ih with h | ⟨h1, h2, h3⟩
    · left
      have := valiantStep_mono hmem.1 h (by norm_num : (1 : ℝ) / 4 ≤ 1)
      rw [valiantStep_one_quarter] at this
      linarith
    · by_cases h : valiantStep u ≤ 1 / 4
      · exact Or.inl h
      · right
        have hvτ : valiantStep u < goldenTau := by
          have := valiantStep_strictMono hmem.1 h2 (by linarith : goldenTau ≤ 1)
          rwa [valiantStep_goldenTau] at this
        refine ⟨by linarith, hvτ, ?_⟩
        have hy0 : 0 < goldenTau - u := sub_pos.2 h2
        have e : goldenTau - (goldenTau - u) = u := by ring
        have hstep := lower_step hy0 (by rw [e]; exact h1)
        rw [e] at hstep
        have hv0 : 0 ≤ valiantStep u := (valiantStep_iterate_mem 1 hmem.1 hmem.2).1
        have hg1 : 0 ≤ 1 - (goldenTau - valiantStep u) := by linarith
        have hsl : 0 ≤ 4 - 4 * goldenTau := by linarith
        have hy1 : 0 < 1 - (goldenTau - u) := by linarith
        have hmul : δ * (4 - 4 * goldenTau) ^ (j + 1) * (1 - (goldenTau - valiantStep u))
            * (1 - (goldenTau - u)) ≤ (goldenTau - valiantStep u) * (1 - (goldenTau - u)) := by
          calc δ * (4 - 4 * goldenTau) ^ (j + 1) * (1 - (goldenTau - valiantStep u))
                * (1 - (goldenTau - u))
              = (δ * (4 - 4 * goldenTau) ^ j * (1 - (goldenTau - u)))
                * ((4 - 4 * goldenTau) * (1 - (goldenTau - valiantStep u))) := by ring
            _ ≤ (goldenTau - u) * ((4 - 4 * goldenTau) * (1 - (goldenTau - valiantStep u))) :=
                mul_le_mul_of_nonneg_right h3 (mul_nonneg hsl hg1)
            _ = (4 - 4 * goldenTau) * (goldenTau - u) * (1 - (goldenTau - valiantStep u)) := by
                ring
            _ ≤ (goldenTau - valiantStep u) * (1 - (goldenTau - u)) := hstep
        exact le_of_mul_le_mul_right hmul hy1

private theorem exists_pow_sandwich {b B : ℝ} (hb : 1 < b) (hB : 1 ≤ B) :
    ∃ k : ℕ, B < b ^ k ∧ b ^ k ≤ b * B := by
  classical
  have hex : ∃ k : ℕ, B < b ^ k := pow_unbounded_of_one_lt B hb
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · have h := Nat.find_spec hex
    rw [h0, pow_zero] at h
    linarith
  · obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin : ¬ B < b ^ m := Nat.find_min hex (by omega)
    rw [hm, pow_succ]
    nlinarith [not_lt.1 hmin]

/-- **Central phase.** For every gap `δ ∈ (0, 1/4]` there is an iteration count `k` with
`4^k ≤ 4 · (1/δ)^α` such that `k` iterations of Valiant's map send every `p ≤ τ - δ` below
`1/4` and every `p ≥ τ + δ` above `3/4`. -/
theorem valiant_central_amplification {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ k : ℕ, (4 : ℝ) ^ k ≤ 4 * (1 / δ) ^ valiantExponent ∧
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
        (p ≤ goldenTau - δ → valiantStep^[k] p ≤ 1 / 4) ∧
        (goldenTau + δ ≤ p → 3 / 4 ≤ valiantStep^[k] p) := by
  obtain ⟨ht1, ht2⟩ := goldenTau_bounds
  obtain ⟨hs1, hs2⟩ := valiantSlope_bounds
  have hsl0 : 0 < valiantSlope := by linarith
  have hB : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  obtain ⟨k, hk1, hk2⟩ := exists_pow_sandwich (by linarith : 1 < valiantSlope) hB
  have hδk : 1 < δ * valiantSlope ^ k := by
    have := (div_lt_iff₀ hδ0).1 hk1
    linarith
  have hslope : valiantSlope = 4 - 4 * goldenTau := by unfold valiantSlope; ring
  refine ⟨k, ?_, ?_⟩
  · have h4 : (4 : ℝ) ^ k = (valiantSlope ^ k) ^ valiantExponent := by
      rw [← Real.rpow_natCast_mul hsl0.le, mul_comm, Real.rpow_mul_natCast hsl0.le,
        valiantSlope_rpow_exponent]
    rw [h4]
    calc (valiantSlope ^ k) ^ valiantExponent ≤ (valiantSlope * (1 / δ)) ^ valiantExponent :=
          Real.rpow_le_rpow (pow_pos hsl0 k).le hk2 valiantExponent_pos.le
      _ = 4 * (1 / δ) ^ valiantExponent := by
          rw [Real.mul_rpow hsl0.le (by positivity), valiantSlope_rpow_exponent]
  · intro p hp0 hp1
    constructor
    · intro hp
      have hmono := valiantStep_iterate_mono k hp0 hp (by linarith : goldenTau - δ ≤ 1)
      rcases lower_invariant hδ0 (by linarith : 0 ≤ goldenTau - δ) k with h | ⟨h1, h2, h3⟩
      · exact hmono.trans h
      · exfalso
        rw [← hslope] at h3
        have hy : 0 < 1 - (goldenTau - valiantStep^[k] (goldenTau - δ)) := by linarith
        nlinarith [mul_pos (by linarith : (0 : ℝ) < δ * valiantSlope ^ k - 1) hy]
    · intro hp
      have hmono := valiantStep_iterate_mono k (by linarith : (0 : ℝ) ≤ goldenTau + δ) hp hp1
      rcases upper_invariant hδ0 (by linarith : goldenTau + δ ≤ 1) k with h | ⟨h1, h2, h3⟩
      · exact h.trans hmono
      · exfalso
        rw [← hslope] at h3
        have hy : 0 < 1 - (valiantStep^[k] (goldenTau + δ) - goldenTau) := by linarith
        nlinarith [mul_pos (by linarith : (0 : ℝ) < δ * valiantSlope ^ k - 1) hy]

/-! ## Section 4: Valiant's iterated gadget — the tail phase -/

private theorem lower_tail (j : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 4) :
    0 ≤ valiantStep^[j] p ∧ 2 * valiantStep^[j] p ≤ (1 / 2) ^ (2 ^ j) := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, pow_one]
    constructor <;> linarith
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨x, hx⟩ : ∃ x, x = valiantStep^[j] p := ⟨_, rfl⟩
    rw [← hx] at ih ⊢
    obtain ⟨h0, h2⟩ := ih
    have he : ((1 : ℝ) / 2) ^ (2 ^ j) ≤ 1 / 2 := by
      calc ((1 : ℝ) / 2) ^ (2 ^ j) ≤ (1 / 2) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.one_le_two_pow
        _ = 1 / 2 := pow_one _
    have hsq : (2 * x) ^ 2 ≤ (((1 : ℝ) / 2) ^ (2 ^ j)) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    have hpow : (((1 : ℝ) / 2) ^ (2 ^ j)) ^ 2 = (1 / 2) ^ (2 ^ (j + 1)) := by
      rw [← pow_mul, pow_succ]
    have hv : valiantStep x = x ^ 2 * (2 - x ^ 2) := by unfold valiantStep; ring
    constructor
    · rw [hv]
      exact mul_nonneg (sq_nonneg x) (by nlinarith)
    · rw [← hpow, hv]
      nlinarith [sq_nonneg (x ^ 2)]

private theorem one_sub_valiantStep (p : ℝ) : 1 - valiantStep p = ((1 - p) * (1 + p)) ^ 2 := by
  unfold valiantStep; ring

private theorem upper_warmup {p : ℝ} (hp : 3 / 4 ≤ p) (hp1 : p ≤ 1) :
    7 / 8 ≤ valiantStep^[3] p ∧ valiantStep^[3] p ≤ 1 := by
  have step : ∀ {x c : ℝ}, 0 ≤ x → x ≤ 1 → 1 - x ≤ c → 1 - valiantStep x ≤ 4 * c ^ 2 := by
    intro x c hx0 hx1 hc
    rw [one_sub_valiantStep]
    have h1 : 0 ≤ (1 - x) * (1 + x) := mul_nonneg (by linarith) (by linarith)
    have h2 : (1 - x) * (1 + x) ≤ 2 * c := by nlinarith
    calc ((1 - x) * (1 + x)) ^ 2 ≤ (2 * c) ^ 2 := pow_le_pow_left₀ h1 h2 2
      _ = 4 * c ^ 2 := by ring
  have le_one : ∀ x : ℝ, valiantStep x ≤ 1 := by
    intro x
    have := one_sub_valiantStep x
    nlinarith [sq_nonneg ((1 - x) * (1 + x))]
  -- First step, sharply: `1 - v(p) ≤ (7/16)² ≤ 1/5`.
  have h1 : 4 / 5 ≤ valiantStep p := by
    have hid := one_sub_valiantStep p
    have hnn : 0 ≤ (1 - p) * (1 + p) := mul_nonneg (by linarith) (by linarith)
    have hle : (1 - p) * (1 + p) ≤ 7 / 16 := by nlinarith
    have : ((1 - p) * (1 + p)) ^ 2 ≤ (7 / 16) ^ 2 := pow_le_pow_left₀ hnn hle 2
    norm_num at this
    linarith
  have h2 : 21 / 25 ≤ valiantStep (valiantStep p) := by
    have := step (x := valiantStep p) (c := 1 / 5) (by linarith) (le_one p) (by linarith)
    norm_num at this
    linarith
  have h3 : 7 / 8 ≤ valiantStep (valiantStep (valiantStep p)) := by
    have := step (x := valiantStep (valiantStep p)) (c := 4 / 25) (by linarith) (le_one _)
      (by linarith)
    norm_num at this
    linarith
  exact ⟨h3, le_one _⟩

private theorem upper_tail (j : ℕ) {x : ℝ} (hx : 7 / 8 ≤ x) (hx1 : x ≤ 1) :
    valiantStep^[j] x ≤ 1 ∧ 4 * (1 - valiantStep^[j] x) ≤ (1 / 2) ^ (2 ^ j) := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, pow_one]
    constructor <;> linarith
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨u, hu⟩ : ∃ u, u = valiantStep^[j] x := ⟨_, rfl⟩
    rw [← hu] at ih ⊢
    obtain ⟨h1, h2⟩ := ih
    have he : ((1 : ℝ) / 2) ^ (2 ^ j) ≤ 1 / 2 := by
      calc ((1 : ℝ) / 2) ^ (2 ^ j) ≤ (1 / 2) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.one_le_two_pow
        _ = 1 / 2 := pow_one _
    have hu0 : 0 ≤ u := by linarith
    have hsq : (4 * (1 - u)) ^ 2 ≤ (((1 : ℝ) / 2) ^ (2 ^ j)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h2 2
    have hpow : (((1 : ℝ) / 2) ^ (2 ^ j)) ^ 2 = (1 / 2) ^ (2 ^ (j + 1)) := by
      rw [← pow_mul, pow_succ]
    have hid := one_sub_valiantStep u
    have hnn : 0 ≤ (1 - u) * (1 + u) := mul_nonneg (by linarith) (by linarith)
    have hle : (1 - u) * (1 + u) ≤ 2 * (1 - u) := by nlinarith
    have hsq2 : ((1 - u) * (1 + u)) ^ 2 ≤ (2 * (1 - u)) ^ 2 := pow_le_pow_left₀ hnn hle 2
    constructor
    · nlinarith [sq_nonneg ((1 - u) * (1 + u))]
    · rw [← hpow]
      nlinarith

/-- **Tail phase.** For every `n ≥ 1` there is an iteration count `k` with `4^k ≤ 256 n²`
such that `k` iterations of Valiant's map send every `p ≤ 1/4` below `2⁻⁽ⁿ⁺¹⁾` and every
`p ≥ 3/4` above `1 - 2⁻⁽ⁿ⁺¹⁾`. -/
theorem valiant_tail_amplification (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, 4 ^ k ≤ 256 * n ^ 2 ∧
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
        (p ≤ 1 / 4 → valiantStep^[k] p ≤ (1 / 2) ^ (n + 1)) ∧
        (3 / 4 ≤ p → 1 - (1 / 2) ^ (n + 1) ≤ valiantStep^[k] p) := by
  have hj1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hj2 : 2 ^ (Nat.log 2 n + 1) ≤ 2 * n := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.log 2 n + 1 := ⟨_, rfl⟩
  rw [← hj] at hj1 hj2
  have hhalf : ∀ m : ℕ, n ≤ m → ((1 : ℝ) / 2) ^ m ≤ (1 / 2) ^ n := fun m hm =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  refine ⟨j + 3, ?_, ?_⟩
  · have h4 : 4 ^ (j + 3) = (2 ^ j) ^ 2 * 64 := by
      rw [pow_add, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
    rw [h4]
    calc (2 ^ j) ^ 2 * 64 ≤ (2 * n) ^ 2 * 64 :=
          Nat.mul_le_mul_right 64 (Nat.pow_le_pow_left hj2 2)
      _ = 256 * n ^ 2 := by ring
  · intro p hp0 hp1
    constructor
    · intro hp
      obtain ⟨_, h2⟩ := lower_tail (j + 3) hp0 hp
      have hle : n ≤ 2 ^ (j + 3) := by
        have : 2 ^ j ≤ 2 ^ (j + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have := hhalf _ hle
      rw [pow_succ]
      linarith
    · intro hp
      rw [Function.iterate_add_apply]
      obtain ⟨hw1, hw2⟩ := upper_warmup hp hp1
      obtain ⟨_, h2⟩ := upper_tail j hw1 hw2
      have := hhalf _ hj1.le
      have hpos : (0 : ℝ) < (1 / 2) ^ n := by positivity
      rw [pow_succ]
      linarith

/-- **Valiant's matching upper bound.** For every gap `δ ∈ (0, 1/4]` and every `n ≥ 1` the
iterated four-leaf gadget `iterCompose K valiant4` (alternating layers of `or` and `and`
gates) has at most `1024 · (1/δ)^α · n²` leaves, with `α = log 4 / log (4 (1 - τ)) < 3.28`,
and amplifies `(τ - δ, τ + δ)` to `(2⁻⁽ⁿ⁺¹⁾, 1 - 2⁻⁽ⁿ⁺¹⁾)`: a central phase of
`O((1/δ)^α)` leaves followed by a tail phase of `O(n²)` leaves. -/
theorem bopp85_valiant_matching_upper_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (n : ℕ)
    (hn : 1 ≤ n) :
    ∃ K : ℕ, ((ROFormula.iterCompose K valiant4).size : ℝ)
        ≤ 1024 * (1 / δ) ^ valiantExponent * (n : ℝ) ^ 2 ∧
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
        (p ≤ goldenTau - δ → (ROFormula.iterCompose K valiant4).probPoly p ≤ (1 / 2) ^ (n + 1)) ∧
        (goldenTau + δ ≤ p
          → 1 - (1 / 2) ^ (n + 1) ≤ (ROFormula.iterCompose K valiant4).probPoly p) := by
  obtain ⟨k₁, hsize₁, hamp₁⟩ := valiant_central_amplification hδ0 hδ1
  obtain ⟨k₂, hsize₂, hamp₂⟩ := valiant_tail_amplification n hn
  refine ⟨k₂ + k₁, ?_, ?_⟩
  · rw [size_iterCompose_valiant4]
    push_cast
    have h2 : (4 : ℝ) ^ k₂ ≤ 256 * (n : ℝ) ^ 2 := by exact_mod_cast hsize₂
    have hpos : (0 : ℝ) ≤ (1 / δ) ^ valiantExponent := by positivity
    calc (4 : ℝ) ^ (k₂ + k₁) = 4 ^ k₂ * 4 ^ k₁ := pow_add _ _ _
      _ ≤ (256 * (n : ℝ) ^ 2) * (4 * (1 / δ) ^ valiantExponent) :=
          mul_le_mul h2 hsize₁ (by positivity) (by positivity)
      _ = 1024 * (1 / δ) ^ valiantExponent * (n : ℝ) ^ 2 := by ring
  · intro p hp0 hp1
    rw [probPoly_iterCompose_valiant4, Function.iterate_add_apply]
    obtain ⟨hm0, hm1⟩ := valiantStep_iterate_mem k₁ hp0 hp1
    obtain ⟨hlo, hhi⟩ := hamp₁ p hp0 hp1
    obtain ⟨hlo', hhi'⟩ := hamp₂ _ hm0 hm1
    exact ⟨fun h => hlo' (hlo h), fun h => hhi' (hhi h)⟩

/-! ## Section 5: Random leaf sampling and the union bound -/

private theorem card_ne_true_add_card_true {α : Type} [Fintype α] (g : α → Bool) :
    (univ.filter fun a => g a ≠ true).card + (univ.filter fun a => g a = true).card
      = Fintype.card α := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.card_univ,
    Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases g a <;> simp

private theorem filter_ne_false_eq {α : Type} [Fintype α] (g : α → Bool) :
    (univ.filter fun a => g a ≠ false) = univ.filter fun a => g a = true := by
  refine Finset.filter_congr fun a _ => ?_
  cases g a <;> simp

/-- **Derandomization by the union bound.** Let every leaf of the shape `φ` draw a label
uniformly from the pool `L`, and let `val x l` be the truth value of label `l` on input `x`.
If for every input the amplified acceptance probability is on the correct side with error
below `ε`, and `ε` times the number of inputs is at most `1`, then some fixed labeling
computes `target` on every input. -/
theorem exists_labeling_of_amplifier {L X : Type} [Fintype L] [Nonempty L] [Fintype X]
    [Nonempty X] (φ : ROFormula) (val : X → L → Bool) (target : X → Bool) (ε : ℝ)
    (hcard : ε * Fintype.card X ≤ 1)
    (hacc : ∀ x, target x = true →
      1 - ε < φ.probPoly ((univ.filter fun l : L => val x l = true).card / (Fintype.card L : ℝ)))
    (hrej : ∀ x, target x = false →
      φ.probPoly ((univ.filter fun l : L => val x l = true).card / (Fintype.card L : ℝ)) < ε) :
    ∃ ℓ : Labeling L φ, ∀ x, Labeling.eval (val x) φ ℓ = target x := by
  by_contra hne
  have hne' : ∀ ℓ : Labeling L φ, ∃ x, Labeling.eval (val x) φ ℓ ≠ target x := by
    intro ℓ
    by_contra h
    exact hne ⟨ℓ, fun x => by_contra fun hx => h ⟨x, hx⟩⟩
  have hN : (0 : ℝ) < (Fintype.card L : ℝ) ^ φ.size :=
    pow_pos (by exact_mod_cast Fintype.card_pos) _
  have htotal : (Fintype.card (Labeling L φ) : ℝ) = (Fintype.card L : ℝ) ^ φ.size := by
    rw [Labeling.card_labelings]; push_cast; rfl
  -- Each input is computed incorrectly by fewer than `ε · N^size` labelings.
  have hbad : ∀ x, ((univ.filter fun ℓ : Labeling L φ =>
      Labeling.eval (val x) φ ℓ ≠ target x).card : ℝ) < ε * (Fintype.card L : ℝ) ^ φ.size := by
    intro x
    have hc := Labeling.card_accepting_labelings (val x) φ
    obtain ⟨P, hP⟩ : ∃ P, P = φ.probPoly
        ((univ.filter fun l : L => val x l = true).card / (Fintype.card L : ℝ)) := ⟨_, rfl⟩
    rw [← hP] at hc
    rcases Bool.eq_false_or_eq_true (target x) with ht | ht
    · have h1 := hacc x ht
      rw [← hP] at h1
      have hsum := card_ne_true_add_card_true (fun ℓ : Labeling L φ => Labeling.eval (val x) φ ℓ)
      have hsum' : ((univ.filter fun ℓ : Labeling L φ =>
          Labeling.eval (val x) φ ℓ ≠ true).card : ℝ)
          = (Fintype.card L : ℝ) ^ φ.size - (Fintype.card L : ℝ) ^ φ.size * P := by
        rw [← hc, ← htotal, ← hsum]; push_cast; ring
      rw [ht, hsum']
      nlinarith [mul_pos hN (by linarith : 0 < P - (1 - ε))]
    · have h1 := hrej x ht
      rw [← hP] at h1
      rw [ht, filter_ne_false_eq, hc]
      nlinarith [mul_pos hN (by linarith : 0 < ε - P)]
  -- Every labeling is incorrect on some input, so the bad sets cover all labelings.
  have hcover : (Fintype.card (Labeling L φ) : ℝ) ≤ ∑ x : X,
      ((univ.filter fun ℓ : Labeling L φ => Labeling.eval (val x) φ ℓ ≠ target x).card : ℝ) := by
    have e : ∀ x : X, ((univ.filter fun ℓ : Labeling L φ =>
        Labeling.eval (val x) φ ℓ ≠ target x).card : ℝ)
        = ∑ ℓ : Labeling L φ, (if Labeling.eval (val x) φ ℓ ≠ target x then (1 : ℝ) else 0) := by
      intro x
      rw [Finset.card_filter]; push_cast; rfl
    simp only [e]
    rw [Finset.sum_comm, ← Finset.card_univ, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    obtain ⟨x, hx⟩ := hne' ℓ
    have hsingle := Finset.single_le_sum (s := univ)
      (f := fun x' : X => if Labeling.eval (val x') φ ℓ ≠ target x' then (1 : ℝ) else 0)
      (fun x' _ => by split_ifs <;> norm_num) (Finset.mem_univ x)
    simp only [hx, ne_eq, not_false_eq_true, ite_true] at hsingle
    simpa using hsingle
  have hlt : ∑ x : X, ((univ.filter fun ℓ : Labeling L φ =>
      Labeling.eval (val x) φ ℓ ≠ target x).card : ℝ)
      < ∑ _x : X, ε * (Fintype.card L : ℝ) ^ φ.size :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => hbad x
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  rw [htotal] at hcover
  nlinarith [mul_le_mul_of_nonneg_right hcard hN.le]

/-! ## Section 6: Monotone formulas for majority -/

/-- Number of true inputs. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ := (univ.filter fun i => x i = true).card

/-- Strict majority of `n` bits: more than half of the inputs are true. -/
def majority {n : ℕ} (x : Fin n → Bool) : Bool := decide (n < 2 * hammingWeight x)

/-- At most `n` inputs are true. -/
theorem hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  unfold hammingWeight
  calc (univ.filter fun i => x i = true).card ≤ (univ : Finset (Fin n)).card :=
        Finset.card_filter_le _ _
    _ = n := by rw [Finset.card_univ, Fintype.card_fin]

/-- The label pool for majority: `c` constant-true labels and two copies of each of the `n`
input variables. Drawing a label uniformly makes a leaf true with probability
`(c + 2 |x|) / (c + 2 n)`. -/
abbrev MajLabel (n c : ℕ) : Type := Fin c ⊕ (Fin n × Fin 2)

/-- The literal named by a pool label: `none` stands for the constant `true`. -/
def majLabelVar {n c : ℕ} : MajLabel n c → Option (Fin n)
  | .inl _ => none
  | .inr q => some q.1

/-- The pool has `c + 2 n` labels. -/
theorem card_majLabel (n c : ℕ) : Fintype.card (MajLabel n c) = c + 2 * n := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- On input `x`, exactly `c + 2 |x|` pool labels are true. -/
theorem card_true_majLabel {n c : ℕ} (x : Fin n → Bool) :
    (univ.filter fun l : MajLabel n c => (majLabelVar l).elim true x = true).card
      = c + 2 * hammingWeight x := by
  rw [Finset.card_filter, Fintype.sum_sum_type]
  have h1 : (∑ a : Fin c,
      if (majLabelVar (Sum.inl a : MajLabel n c)).elim true x = true then 1 else 0) = c := by
    simp [majLabelVar]
  have h2 : (∑ q : Fin n × Fin 2,
      if (majLabelVar (Sum.inr q : MajLabel n c)).elim true x = true then 1 else 0)
      = 2 * hammingWeight x := by
    simp only [majLabelVar, Option.elim_some, Fintype.sum_prod_type]
    rw [hammingWeight, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two]
    by_cases h : x i = true <;> simp [h]
  rw [h1, h2]

private theorem exists_pool_constant (n : ℕ) (hn : 2 ≤ n) :
    ∃ c : ℕ, c ≤ n ∧ (c : ℝ) + n + 1 / 4 ≤ goldenTau * (c + 2 * n)
      ∧ goldenTau * (c + 2 * n) ≤ c + n + 3 / 4 := by
  obtain ⟨ht1, ht2⟩ := goldenTau_bounds
  have hr : 0 < 1 - goldenTau := by linarith
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((2 * goldenTau - 1) * n - 1 / 4) / (1 - goldenTau) := ⟨_, rfl⟩
  have hae : a * (1 - goldenTau) = (2 * goldenTau - 1) * n - 1 / 4 := by
    rw [ha]; field_simp
  have ha0 : 0 ≤ a := by
    rw [ha]; exact div_nonneg (by nlinarith) hr.le
  have h1 : (⌊a⌋₊ : ℝ) * (1 - goldenTau) ≤ a * (1 - goldenTau) :=
    mul_le_mul_of_nonneg_right (Nat.floor_le ha0) hr.le
  have h2 : a * (1 - goldenTau) < ((⌊a⌋₊ : ℝ) + 1) * (1 - goldenTau) :=
    mul_lt_mul_of_pos_right (Nat.lt_floor_add_one a) hr
  rw [hae] at h1 h2
  refine ⟨⌊a⌋₊, ?_, ?_, ?_⟩
  · have hc : (⌊a⌋₊ : ℝ) ≤ n := by
      by_contra hc
      rw [not_le] at hc
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (⌊a⌋₊ : ℝ) - n) hr.le,
        mul_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ)) (by linarith : (0 : ℝ) ≤ 2 - 3 * goldenTau)]
    exact_mod_cast hc
  · nlinarith
  · nlinarith

/-- **Valiant's theorem with explicit bounds.** For every `n ≥ 2` there is a monotone
formula over the variables `x₀, …, x₍ₙ₋₁₎` alone (no constants) that computes strict
majority, has at most `1024 · (12 n)^α · n²` leaves with `α = log 4 / log (4 (1 - τ))`,
and has depth logarithmic in that bound. The formula is a relabeling of Valiant's
iterated gadget obtained by random leaf sampling and the union bound. -/
theorem valiant_majority_formula_exists (n : ℕ) (hn : 2 ≤ n) :
    ∃ F : LFormula (Fin n),
      (F.size : ℝ) ≤ 1024 * (12 * (n : ℝ)) ^ valiantExponent * (n : ℝ) ^ 2 ∧
      (2 : ℝ) ^ F.depth ≤ 1024 * (12 * (n : ℝ)) ^ valiantExponent * (n : ℝ) ^ 2 ∧
      ∀ x : Fin n → Bool, F.eval x = majority x := by
  obtain ⟨ht1, ht2⟩ := goldenTau_bounds
  obtain ⟨c, hcn, hc1, hc2⟩ := exists_pool_constant n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcn' : (c : ℝ) ≤ n := by exact_mod_cast hcn
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hNpos : (0 : ℝ) < (c : ℝ) + 2 * n := by linarith
  -- The gap parameter `δ = 1 / (4 N)` with `N = c + 2 n` the pool size.
  have hδ0 : (0 : ℝ) < 1 / (4 * ((c : ℝ) + 2 * n)) := by positivity
  have hδ1 : 1 / (4 * ((c : ℝ) + 2 * n)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨K, hsize, hamp⟩ := bopp85_valiant_matching_upper_bound hδ0 hδ1 n (by omega)
  have hbound : 1024 * (1 / (1 / (4 * ((c : ℝ) + 2 * n)))) ^ valiantExponent * (n : ℝ) ^ 2
      ≤ 1024 * (12 * (n : ℝ)) ^ valiantExponent * (n : ℝ) ^ 2 := by
    rw [one_div_one_div]
    have h := Real.rpow_le_rpow (by positivity) (by linarith : 4 * ((c : ℝ) + 2 * n) ≤ 12 * n)
      valiantExponent_pos.le
    have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h hn2]
  have hsize' := hsize.trans hbound
  have : Nonempty (MajLabel n c) := ⟨Sum.inr (⟨0, by omega⟩, 0)⟩
  have : Nonempty (Fin n → Bool) := ⟨fun _ => false⟩
  have hcardL : (Fintype.card (MajLabel n c) : ℝ) = (c : ℝ) + 2 * n := by
    rw [card_majLabel]; push_cast; ring
  -- Acceptance probability of a single leaf on input `x`.
  have hfrac : ∀ x : Fin n → Bool,
      ((univ.filter fun l : MajLabel n c => (majLabelVar l).elim true x = true).card : ℝ)
        / (Fintype.card (MajLabel n c) : ℝ)
      = ((c : ℝ) + 2 * hammingWeight x) / ((c : ℝ) + 2 * n) := by
    intro x
    rw [card_true_majLabel, hcardL]; push_cast; ring
  have hfrac_mem : ∀ x : Fin n → Bool,
      0 ≤ ((c : ℝ) + 2 * hammingWeight x) / ((c : ℝ) + 2 * n)
        ∧ ((c : ℝ) + 2 * hammingWeight x) / ((c : ℝ) + 2 * n) ≤ 1 := by
    intro x
    have hw : (hammingWeight x : ℝ) ≤ n := by exact_mod_cast hammingWeight_le x
    have hw0 : (0 : ℝ) ≤ hammingWeight x := Nat.cast_nonneg _
    exact ⟨div_nonneg (by linarith) hNpos.le, by rw [div_le_one hNpos]; linarith⟩
  have hhalf : ((1 : ℝ) / 2) ^ (n + 1) < (1 / 2) ^ n := by
    rw [pow_succ]
    have : (0 : ℝ) < (1 / 2) ^ n := by positivity
    linarith
  obtain ⟨ℓ, hℓ⟩ := exists_labeling_of_amplifier (L := MajLabel n c) (X := Fin n → Bool)
    (ROFormula.iterCompose K valiant4) (fun x l => (majLabelVar l).elim true x) majority
    ((1 / 2) ^ n)
    (by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast
      rw [← mul_pow]; norm_num)
    (by
      intro x hx
      rw [hfrac]
      have hmaj : n < 2 * hammingWeight x := by simpa [majority] using hx
      have hmaj' : (n : ℝ) + 1 ≤ 2 * (hammingWeight x : ℝ) := by exact_mod_cast hmaj
      obtain ⟨hm0, hm1⟩ := hfrac_mem x
      have hge : goldenTau + 1 / (4 * ((c : ℝ) + 2 * n))
          ≤ ((c : ℝ) + 2 * hammingWeight x) / ((c : ℝ) + 2 * n) := by
        rw [le_div_iff₀ hNpos]
        have e : (goldenTau + 1 / (4 * ((c : ℝ) + 2 * n))) * ((c : ℝ) + 2 * n)
            = goldenTau * ((c : ℝ) + 2 * n) + 1 / 4 := by field_simp
        rw [e]; linarith
      have := (hamp _ hm0 hm1).2 hge
      linarith)
    (by
      intro x hx
      rw [hfrac]
      have hmaj : 2 * hammingWeight x ≤ n := by
        have : ¬ n < 2 * hammingWeight x := by simpa [majority] using hx
        omega
      have hmaj' : 2 * (hammingWeight x : ℝ) ≤ n := by exact_mod_cast hmaj
      obtain ⟨hm0, hm1⟩ := hfrac_mem x
      have hle : ((c : ℝ) + 2 * hammingWeight x) / ((c : ℝ) + 2 * n)
          ≤ goldenTau - 1 / (4 * ((c : ℝ) + 2 * n)) := by
        rw [div_le_iff₀ hNpos]
        have e : (goldenTau - 1 / (4 * ((c : ℝ) + 2 * n))) * ((c : ℝ) + 2 * n)
            = goldenTau * ((c : ℝ) + 2 * n) - 1 / 4 := by field_simp
        rw [e]; linarith
      have := (hamp _ hm0 hm1).1 hle
      linarith)
  -- Turn the labeling into a formula over variables and the constant `true`, then
  -- eliminate the constant.
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : LFormula (Option (Fin n)),
      F₀ = (Labeling.toFormula (ROFormula.iterCompose K valiant4) ℓ).map majLabelVar := ⟨_, rfl⟩
  have heval₀ : ∀ x : Fin n → Bool, F₀.eval (fun o => o.elim true x) = majority x := by
    intro x
    rw [hF₀, LFormula.eval_map, Labeling.eval_toFormula]
    exact hℓ x
  have hsize₀ : F₀.size = (ROFormula.iterCompose K valiant4).size := by
    rw [hF₀, LFormula.size_map, Labeling.size_toFormula]
  have hdepth₀ : F₀.depth = 2 * K := by
    rw [hF₀, LFormula.depth_map, Labeling.depth_toFormula, depth_iterCompose_valiant4]
  have helim := LFormula.eval_elimTop (α := Fin n) (F := F₀)
  cases hG : LFormula.elimTop F₀ with
  | none =>
    exfalso
    have h := helim (fun _ => false)
    rw [hG, heval₀] at h
    have hw : hammingWeight (fun _ : Fin n => false) = 0 := by simp [hammingWeight]
    simp [majority, hw] at h
  | some G =>
    refine ⟨G, ?_, ?_, ?_⟩
    · have h1 : (G.size : ℝ) ≤ (F₀.size : ℝ) := by
        exact_mod_cast LFormula.size_elimTop_le F₀ G hG
      rw [hsize₀] at h1
      exact h1.trans hsize'
    · have h1 : G.depth ≤ 2 * K := hdepth₀ ▸ LFormula.depth_elimTop_le F₀ G hG
      have h2 : (2 : ℝ) ^ G.depth ≤ 2 ^ (2 * K) :=
        pow_le_pow_right₀ (by norm_num) h1
      have h3 : (2 : ℝ) ^ (2 * K) = ((ROFormula.iterCompose K valiant4).size : ℝ) := by
        rw [size_iterCompose_valiant4, pow_mul]; push_cast; norm_num
      rw [h3] at h2
      exact h2.trans hsize'
    · intro x
      have h := helim x
      rw [hG, heval₀] at h
      exact h

/-- **Monotone formulas of size `O(n^5.3)` for majority.** For every `n ≥ 1` there is a
monotone formula over the `n` input variables with at most `21233664 · n^5.3` leaves that
computes strict majority. -/
theorem bopp85_valiant_majority_n53 (n : ℕ) (hn : 1 ≤ n) :
    ∃ F : LFormula (Fin n), (F.size : ℝ) ≤ 21233664 * (n : ℝ) ^ (5.3 : ℝ) ∧
      ∀ x : Fin n → Bool, F.eval x = majority x := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · -- `n = 1`: majority of one bit is the bit itself.
    have h1 : n = 1 := by omega
    subst h1
    refine ⟨.leaf 0, ?_, ?_⟩
    · simp [LFormula.size]
    · intro x
      have hw : hammingWeight x = if x 0 = true then 1 else 0 := by
        rw [hammingWeight, Finset.card_filter, Fin.sum_univ_one]
      cases h0 : x 0 <;> simp [LFormula.eval, majority, hw, h0]
  · obtain ⟨F, hsize, _, heval⟩ := valiant_majority_formula_exists n hge
    refine ⟨F, hsize.trans ?_, heval⟩
    obtain ⟨_, hα2⟩ := valiantExponent_bounds
    have hn0 : (0 : ℝ) < n := by linarith
    have e1 : (12 * (n : ℝ)) ^ valiantExponent
        = (12 : ℝ) ^ valiantExponent * (n : ℝ) ^ valiantExponent :=
      Real.mul_rpow (by norm_num) hn0.le
    have e2 : (12 : ℝ) ^ valiantExponent ≤ 20736 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 12)
        (by push_cast; linarith : valiantExponent ≤ ((4 : ℕ) : ℝ))
      rw [Real.rpow_natCast] at h
      norm_num at h
      exact h
    have e3 : (n : ℝ) ^ valiantExponent * (n : ℝ) ^ 2 = (n : ℝ) ^ (valiantExponent + 2) := by
      rw [Real.rpow_add hn0, ← Real.rpow_natCast (n : ℝ) 2]; norm_num
    have e4 : (n : ℝ) ^ (valiantExponent + 2) ≤ (n : ℝ) ^ (5.3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hpos : (0 : ℝ) ≤ (n : ℝ) ^ (valiantExponent + 2) := by positivity
    calc 1024 * (12 * (n : ℝ)) ^ valiantExponent * (n : ℝ) ^ 2
        = 1024 * (12 : ℝ) ^ valiantExponent * ((n : ℝ) ^ valiantExponent * (n : ℝ) ^ 2) := by
          rw [e1]; ring
      _ = 1024 * (12 : ℝ) ^ valiantExponent * (n : ℝ) ^ (valiantExponent + 2) := by rw [e3]
      _ ≤ 1024 * 20736 * (n : ℝ) ^ (valiantExponent + 2) := by
          apply mul_le_mul_of_nonneg_right _ hpos
          linarith
      _ ≤ 1024 * 20736 * (n : ℝ) ^ (5.3 : ℝ) := mul_le_mul_of_nonneg_left e4 (by norm_num)
      _ = 21233664 * (n : ℝ) ^ (5.3 : ℝ) := by norm_num

/-! ## Section 7: Sharpness and concrete witnesses -/

/-- Conjunction of `k + 1` leaves. -/
def andChain : ℕ → ROFormula
  | 0 => .leaf
  | k + 1 => .and .leaf (andChain k)

/-- Disjunction of `k + 1` leaves. -/
def orChain : ℕ → ROFormula
  | 0 => .leaf
  | k + 1 => .or .leaf (orChain k)

/-- The conjunction of `k + 1` leaves has `k + 1` leaves. -/
theorem size_andChain (k : ℕ) : (andChain k).size = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [andChain, ROFormula.size, ih]; ring

/-- The disjunction of `k + 1` leaves has `k + 1` leaves. -/
theorem size_orChain (k : ℕ) : (orChain k).size = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [orChain, ROFormula.size, ih]; ring

/-- The conjunction of `k + 1` leaves accepts with probability `p ^ (k + 1)`. -/
theorem probPoly_andChain (k : ℕ) (p : ℝ) : (andChain k).probPoly p = p ^ (k + 1) := by
  induction k with
  | zero => simp only [andChain, ROFormula.probPoly, zero_add, pow_one]
  | succ k ih => simp only [andChain, ROFormula.probPoly, ih]; ring

/-- The disjunction of `k + 1` leaves accepts with probability `1 - (1 - p) ^ (k + 1)`. -/
theorem probPoly_orChain (k : ℕ) (p : ℝ) : (orChain k).probPoly p = 1 - (1 - p) ^ (k + 1) := by
  induction k with
  | zero => simp only [orChain, ROFormula.probPoly, zero_add, pow_one, sub_sub_cancel]
  | succ k ih => simp only [orChain, ROFormula.probPoly, ih]; ring

/-- Length and width of a conjunction chain: `k + 1` and `1`. -/
theorem minTerm_minCut_andChain (k : ℕ) :
    minTerm (andChain k) = k + 1 ∧ minCut (andChain k) = 1 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [andChain, minTerm, minCut, h1, h2, min_self]
    exact ⟨by ring, trivial⟩

/-- Length and width of a disjunction chain: `1` and `k + 1`. -/
theorem minTerm_minCut_orChain (k : ℕ) :
    minTerm (orChain k) = 1 ∧ minCut (orChain k) = k + 1 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [orChain, minTerm, minCut, h1, h2, min_self]
    exact ⟨trivial, by ring⟩

/-- **Length times width equals size on chains**, so `minTerm_mul_minCut_le_size` is tight
for every size. -/
theorem length_width_tight_chains (k : ℕ) :
    minTerm (andChain k) * minCut (andChain k) = (andChain k).size
      ∧ minTerm (orChain k) * minCut (orChain k) = (orChain k).size := by
  obtain ⟨h1, h2⟩ := minTerm_minCut_andChain k
  obtain ⟨h3, h4⟩ := minTerm_minCut_orChain k
  rw [h1, h2, h3, h4, size_andChain, size_orChain]
  exact ⟨mul_one _, one_mul _⟩

/-- **Valiant's iterated gadget is a perfect square grid:** length `2^k`, width `2^k`, and
size `4^k`, so length times width equals size. -/
theorem length_width_tight_valiant (k : ℕ) :
    minTerm (ROFormula.iterCompose k valiant4) = 2 ^ k
      ∧ minCut (ROFormula.iterCompose k valiant4) = 2 ^ k
      ∧ minTerm (ROFormula.iterCompose k valiant4) * minCut (ROFormula.iterCompose k valiant4)
        = (ROFormula.iterCompose k valiant4).size := by
  have h1 : minTerm valiant4 = 2 := rfl
  have h2 : minCut valiant4 = 2 := rfl
  rw [minTerm_iterCompose, minCut_iterCompose, h1, h2, size_iterCompose_valiant4]
  refine ⟨rfl, rfl, ?_⟩
  rw [← mul_pow]
  norm_num

/-- The acceptance exponent of a conjunction chain equals its size at every `p`: the
first factor of the log-product inequality is attained exactly. -/
theorem logRatioAcc_andChain (k : ℕ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    logRatioAcc (andChain k) p = (andChain k).size := by
  have hlp : Real.log p ≠ 0 := (Real.log_neg h0 h1).ne
  unfold logRatioAcc
  rw [probPoly_andChain, Real.log_pow, size_andChain, mul_div_assoc, div_self hlp, mul_one]

/-- The rejection exponent of a disjunction chain equals its size at every `p`. -/
theorem logRatioRej_orChain (k : ℕ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    logRatioRej (orChain k) p = (orChain k).size := by
  have hlq : Real.log (1 - p) ≠ 0 := (Real.log_neg (sub_pos.2 h1) (by linarith)).ne
  unfold logRatioRej
  rw [probPoly_orChain, sub_sub_cancel, Real.log_pow, size_orChain, mul_div_assoc, div_self hlq,
    mul_one]

/-- For a single leaf the log-product inequality is an equality at every `p`. -/
theorem bopp85_log_product_eq_leaf {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    logRatioAcc .leaf p * logRatioRej .leaf p = (ROFormula.leaf.size : ℝ) := by
  have hlp : Real.log p ≠ 0 := (Real.log_neg h0 h1).ne
  have hlq : Real.log (1 - p) ≠ 0 := (Real.log_neg (sub_pos.2 h1) (by linarith)).ne
  simp only [logRatioAcc, logRatioRej, ROFormula.probPoly, ROFormula.size, Nat.cast_one]
  rw [div_self hlp, div_self hlq, one_mul]

/-- The pointwise log-product inequality is strict on the two-leaf conjunction: equality
between length times width and size does not transfer to a single point `p`. -/
theorem bopp85_log_product_strict_and2 {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    logRatioAcc (andChain 1) p * logRatioRej (andChain 1) p < ((andChain 1).size : ℝ) := by
  have hlq : Real.log (1 - p) < 0 := Real.log_neg (sub_pos.2 h1) (by linarith)
  have hA := logRatioAcc_andChain 1 h0 h1
  have hsz : ((andChain 1).size : ℝ) = 2 := by rw [size_andChain]; norm_num
  have hB : logRatioRej (andChain 1) p < 1 := by
    unfold logRatioRej
    rw [probPoly_andChain, div_lt_one_of_neg hlq]
    have hpp : p ^ (1 + 1) = p * p := by ring
    rw [hpp]
    exact Real.log_lt_log (sub_pos.2 h1) (by nlinarith [mul_pos h0 (sub_pos.2 h1)])
  rw [hA, hsz]
  linarith

/-- **The tail phase is optimal up to a constant.** For every `n ≥ 1` some read-once
formula with at most `256 n²` leaves amplifies `(1/4, 3/4)` to `(2⁻ⁿ, 1 - 2⁻ⁿ)`, and every
read-once formula doing so has at least `n² / 4` leaves. -/
theorem tail_phase_tight_up_to_constant (n : ℕ) (hn : 1 ≤ n) :
    (∃ φ : ROFormula, φ.size ≤ 256 * n ^ 2 ∧ φ.probPoly (1 / 4) ≤ (1 / 2) ^ n
        ∧ 1 - (1 / 2) ^ n ≤ φ.probPoly (3 / 4))
      ∧ ∀ φ : ROFormula, φ.probPoly (1 / 4) ≤ (1 / 2) ^ n → 1 - (1 / 2) ^ n ≤ φ.probPoly (3 / 4)
        → n ^ 2 ≤ 4 * φ.size := by
  refine ⟨?_, fun φ h1 h2 => bopp85_tail_quadratic_lb φ n h1 h2⟩
  obtain ⟨k, hk, hamp⟩ := valiant_tail_amplification n hn
  have hhalf : ((1 : ℝ) / 2) ^ (n + 1) ≤ (1 / 2) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  refine ⟨ROFormula.iterCompose k valiant4, ?_, ?_, ?_⟩
  · rw [size_iterCompose_valiant4]; exact hk
  · rw [probPoly_iterCompose_valiant4]
    exact ((hamp (1 / 4) (by norm_num) (by norm_num)).1 (le_refl _)).trans hhalf
  · rw [probPoly_iterCompose_valiant4]
    have := (hamp (3 / 4) (by norm_num) (by norm_num)).2 (le_refl _)
    linarith

/-- Exact rational value of Valiant's gadget at `1/2`. -/
theorem probPolyQ_valiant4_half : valiant4.probPolyQ (1 / 2) = 7 / 16 := by
  norm_num [valiant4, ROFormula.probPolyQ]

/-- Exact rational value of the twice-iterated gadget (sixteen leaves) at `1/2`. -/
theorem probPolyQ_iterCompose_two_valiant4_half :
    (ROFormula.iterCompose 2 valiant4).probPolyQ (1 / 2) = 22687 / 65536 := by
  have h : ROFormula.iterCompose 2 valiant4
      = valiant4.compose (valiant4.compose .leaf) := rfl
  rw [h, ROFormula.probPolyQ_compose, ROFormula.probPolyQ_compose]
  norm_num [valiant4, ROFormula.probPolyQ]

/-- Exact rational evaluation of the twice-iterated gadget at `1/4` and `3/4`: sixteen
leaves already push `(1/4, 3/4)` out to below `3/100` and above `22/25`. -/
theorem probPolyQ_iterCompose_two_valiant4_quarters :
    (ROFormula.iterCompose 2 valiant4).probPolyQ (1 / 4) ≤ 3 / 100
      ∧ 22 / 25 ≤ (ROFormula.iterCompose 2 valiant4).probPolyQ (3 / 4) := by
  have h : ROFormula.iterCompose 2 valiant4
      = valiant4.compose (valiant4.compose .leaf) := rfl
  rw [h, ROFormula.probPolyQ_compose, ROFormula.probPolyQ_compose, ROFormula.probPolyQ_compose,
    ROFormula.probPolyQ_compose]
  constructor <;> norm_num [valiant4, ROFormula.probPolyQ]

/-- **Three-input majority is not read-once on three leaves.** Any read-once monotone
formula whose amplification polynomial is `3p² - 2p³` would need at least four leaves by
the cubic slope bound, because the slope `3/2` at `1/2` exceeds `3^(1/3)`. -/
theorem maj3_violates_read_once_cubic_bound (φ : ROFormula)
    (h : ∀ p, φ.probPoly p = maj3Poly p) : 4 ≤ φ.size := by
  have hfun : φ.probPoly = maj3Poly := funext h
  have hd : φ.probPolyDeriv (1 / 2) = 3 / 2 := by
    have h1 := φ.hasDerivAt_probPoly (1 / 2)
    rw [hfun] at h1
    rw [h1.unique (hasDerivAt_maj3Poly (1 / 2))]
    norm_num
  have hb := bopp85_cubic_derivative_cube_bound φ (p := 1 / 2) (by norm_num) (by norm_num)
  rw [hd, h, maj3Poly_half.1] at hb
  have h3 : (3 : ℝ) < φ.size := by
    norm_num at hb
    linarith
  exact_mod_cast h3

/-- The slope cube of Valiant's four-leaf gadget, `(4 (1 - τ))³ ≈ 3.567`, nearly exhausts
the budget `4` allowed by the cubic bound for four leaves. -/
theorem valiantSlope_cube_bounds : (356 : ℝ) / 100 < valiantSlope ^ 3 ∧ valiantSlope ^ 3 < 4 := by
  obtain ⟨h1, h2⟩ := valiantSlope_bounds
  constructor
  · calc (356 : ℝ) / 100 < (152784 / 100000) ^ 3 := by norm_num
      _ ≤ valiantSlope ^ 3 := pow_le_pow_left₀ (by norm_num) h1.le 3
  · calc valiantSlope ^ 3 ≤ (152788 / 100000) ^ 3 := pow_le_pow_left₀ (by linarith) h2.le 3
      _ < 4 := by norm_num

end PNP.Bopp85OptimalReadOnceLBTheorem
