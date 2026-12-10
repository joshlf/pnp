/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Shannon Entropy, Conditional Entropy, Mutual Information, and Binary Entropy Bounds

This module formalizes the finite discrete Shannon information-theoretic foundations for
Victor Lecomte, Prasanna Ramakrishnan, and Li-Yang Tan, *"The Composition Complexity of Majority"*,
*37th Computational Complexity Conference (CCC 2022)*, LIPIcs Vol. 234, Art. 19, pp. 19:1–19:26,
`https://doi.org/10.4230/LIPIcs.CCC.2022.19` and `https://doi.org/10.48550/arXiv.2205.02374`.

## Main Components

1. **Base-2 Logarithm and Binary Entropy (`Section 1`):**
   - `log2`, `negMulLog2`, and `binEntropy` (`H₂(p) = -p log₂ p - (1 - p) log₂(1 - p)`).
   - Elementary proof of `binEntropy_half_sub_le` (`H₂(1/2 - x) ≤ 1 - 2x²` for `0 ≤ x ≤ 1/2`)
     and `binEntropy_le_of_le_half_sub` via monotonicity of `(1 - t) ln(1 - t) + (1 + t) ln(1 + t) - t²`
     on `[0, 1)` together with `ln 2 < 1`.
2. **Finite Probability Distributions and Conditioning (`Section 2`):**
   - `FinDist α`, `FinDist.uniform`, `FinDist.map`, `FinDist.probEvent`, `FinDist.condOn`,
     and `FinDist.markov_good_prob` (the Markov good-fiber weight bound).
3. **Shannon Entropy, Conditional Entropy, and Mutual Information (`Section 3`):**
   - `entropyOf`, `entropy`, `condEntropy`, and `mutualInfo`, plus the chain rule
     `condEntropy_eq_entropy_pair_sub` and Gibbs' inequality `kl_div_nonneg`.
   - Complete verification of all five preliminary information-theoretic facts:
     `condEntropy_nonneg`, `condEntropy_le_entropy`, `entropy_le_log2_card`, `entropy_uniform`,
     `entropy_pair_le_add`, `entropy_pi_le_sum`, `condEntropy_pair_le_add`,
     `condEntropy_pi_le_sum`, `condEntropy_eq_zero_of_det`, `condEntropy_le_of_det`,
     `mutualInfo_symm`, and conditioning partition identities (`condEntropy_pair_partition_eq` and
     `condEntropy_bool_eq_sum`).
-/

set_option autoImplicit false

namespace PNP.LRT22EntropyAndInfoTheoryCore

open scoped BigOperators
open Finset

/-! ## Section 1: Base-2 Logarithm and Binary Entropy -/

/-- Base-2 logarithm `log₂(x) = ln(x) / ln(2)`. -/
noncomputable def log2 (x : ℝ) : ℝ :=
  Real.log x / Real.log 2

/-- `Real.log 2` is strictly positive. -/
theorem log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

/-- `Real.log 2` is nonzero. -/
theorem log_two_ne_zero : Real.log 2 ≠ 0 :=
  ne_of_gt log_two_pos

/-- `Real.log 2 < 1`. -/
theorem log_two_lt_one : Real.log 2 < 1 :=
  lt_trans Real.log_two_lt_d9 (by norm_num)

/-- `log₂(1) = 0`. -/
@[simp] theorem log2_one : log2 1 = 0 := by
  simp [log2]

/-- `log₂(2) = 1`. -/
@[simp] theorem log2_two : log2 2 = 1 := by
  simp [log2, div_self log_two_ne_zero]

/-- `log₂(x * y) = log₂(x) + log₂(y)` for positive `x, y`. -/
theorem log2_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x * y) = log2 x + log2 y := by
  simp only [log2, Real.log_mul hx hy, add_div]

/-- `log₂(x / y) = log₂(x) - log₂(y)` for nonzero `x, y`. -/
theorem log2_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x / y) = log2 x - log2 y := by
  simp only [log2, Real.log_div hx hy, sub_div]

/-- `log₂(x⁻¹) = - log₂(x)`. -/
theorem log2_inv (x : ℝ) : log2 x⁻¹ = -log2 x := by
  simp only [log2, Real.log_inv, neg_div]

/-- `log₂(x ^ k) = k * log₂(x)` for `k : ℕ`. -/
theorem log2_pow (x : ℝ) (k : ℕ) : log2 (x ^ k) = (k : ℝ) * log2 x := by
  simp only [log2, Real.log_pow, mul_div_assoc]

/-- `log₂((2 : ℝ) ^ (k : ℤ)) = k` for integer `k`. -/
theorem log2_two_zpow (k : ℤ) : log2 ((2 : ℝ) ^ k) = (k : ℝ) := by
  simp only [log2, Real.log_zpow]
  have hne : Real.log 2 ≠ 0 := log_two_ne_zero
  field_simp [hne]

/-- `log₂` is monotone on `(0, ∞)`. -/
theorem log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (le_of_lt log_two_pos)

/-- `0 ≤ log₂(x)` whenever `1 ≤ x`. -/
theorem log2_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ log2 x :=
  div_nonneg (Real.log_nonneg hx) (le_of_lt log_two_pos)

/-- Signed entropy summand `-p * log₂(p)` extended continuously by `0` for `p ≤ 0`. -/
noncomputable def negMulLog2 (p : ℝ) : ℝ :=
  if p ≤ 0 then 0 else -p * log2 p

/-- `negMulLog2 0 = 0`. -/
@[simp] theorem negMulLog2_zero : negMulLog2 0 = 0 := by
  simp [negMulLog2]

/-- `negMulLog2 1 = 0`. -/
@[simp] theorem negMulLog2_one : negMulLog2 1 = 0 := by
  simp [negMulLog2]

/-- `negMulLog2 p ≥ 0` for `0 ≤ p ≤ 1`. -/
theorem negMulLog2_nonneg {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ negMulLog2 p := by
  unfold negMulLog2
  split_ifs with h
  · exact le_rfl
  · have hp_pos : 0 < p := lt_of_not_ge h
    have hlog : log2 p ≤ 0 := by
      have := log2_le_log2 hp_pos hp1
      simpa using this
    nlinarith

/-- Binary entropy function `H₂(p) = -p log₂ p - (1 - p) log₂(1 - p)`. -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  negMulLog2 p + negMulLog2 (1 - p)

/-- Symmetry `H₂(1 - p) = H₂(p)`. -/
theorem binEntropy_symm (p : ℝ) : binEntropy (1 - p) = binEntropy p := by
  simp [binEntropy, add_comm]

/-- `H₂(0) = 0`. -/
@[simp] theorem binEntropy_zero : binEntropy 0 = 0 := by
  simp [binEntropy]

/-- `H₂(1) = 0`. -/
@[simp] theorem binEntropy_one : binEntropy 1 = 0 := by
  simp [binEntropy]

/-- `H₂(1 / 2) = 1`. -/
@[simp] theorem binEntropy_half : binEntropy (1 / 2) = 1 := by
  unfold binEntropy negMulLog2
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [hhalf]
  have hpos : ¬ ((1 / 2 : ℝ) ≤ 0) := by norm_num
  simp only [hpos, ite_false]
  have hinv : log2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, log2_inv, log2_two]
  rw [hinv]
  ring

/-- `0 ≤ H₂(p)` for `0 ≤ p ≤ 1`. -/
theorem binEntropy_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEntropy p :=
  add_nonneg (negMulLog2_nonneg hp0 hp1) (negMulLog2_nonneg (by linarith) (by linarith))

/-- `H₂(p) ≤ 1` for `0 ≤ p ≤ 1`. -/
theorem binEntropy_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : binEntropy p ≤ 1 := by
  by_cases h0 : p = 0
  · subst h0; norm_num
  by_cases h1 : p = 1
  · subst h1; norm_num
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
  have hq_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 h1)
  have hlogp : Real.log (1 / (2 * p)) ≤ 1 / (2 * p) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlogq : Real.log (1 / (2 * (1 - p))) ≤ 1 / (2 * (1 - p)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hp_term : p * Real.log (1 / (2 * p)) ≤ 1 / 2 - p := by
    calc p * Real.log (1 / (2 * p))
        ≤ p * (1 / (2 * p) - 1) := mul_le_mul_of_nonneg_left hlogp hp0
      _ = 1 / 2 - p := by field_simp [ne_of_gt hp_pos]
  have hq_term : (1 - p) * Real.log (1 / (2 * (1 - p))) ≤ 1 / 2 - (1 - p) := by
    calc (1 - p) * Real.log (1 / (2 * (1 - p)))
        ≤ (1 - p) * (1 / (2 * (1 - p)) - 1) := mul_le_mul_of_nonneg_left hlogq (le_of_lt hq_pos)
      _ = 1 / 2 - (1 - p) := by field_simp [ne_of_gt hq_pos]
  have hsum : p * Real.log (1 / (2 * p)) + (1 - p) * Real.log (1 / (2 * (1 - p))) ≤ 0 := by
    linarith
  have hexp_p : Real.log (1 / (2 * p)) = -Real.log 2 - Real.log p := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hp_pos)]
    ring
  have hexp_q : Real.log (1 / (2 * (1 - p))) = -Real.log 2 - Real.log (1 - p) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hq_pos)]
    ring
  rw [hexp_p, hexp_q] at hsum
  have hlog_bound : -p * Real.log p - (1 - p) * Real.log (1 - p) ≤ Real.log 2 := by linarith
  unfold binEntropy negMulLog2
  simp only [not_le.mpr hp_pos, not_le.mpr hq_pos, ite_false]
  simp only [log2]
  have hdiv : (-p * Real.log p - (1 - p) * Real.log (1 - p)) / Real.log 2 ≤ 1 :=
    (div_le_one log_two_pos).mpr hlog_bound
  have hrew : -p * (Real.log p / Real.log 2) + -(1 - p) * (Real.log (1 - p) / Real.log 2) =
      (-p * Real.log p - (1 - p) * Real.log (1 - p)) / Real.log 2 := by ring
  linarith

private lemma deriv_helper_h_nonneg :
    ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ Real.log (1 + t) - Real.log (1 - t) - 2 * t := by
  let h : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hcont : ContinuousOn h (Set.Ico 0 1) := by
    intro t ht
    have h1p : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have h1m : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    exact ContinuousAt.continuousWithinAt <|
      ((Real.continuousAt_log h1p).comp (continuousAt_const.add continuousAt_id)).sub
        ((Real.continuousAt_log h1m).comp (continuousAt_const.sub continuousAt_id))
        |>.sub (continuousAt_const.mul continuousAt_id)
  have hdiff : DifferentiableOn ℝ h (interior (Set.Ico 0 1)) := by
    intro t ht
    rw [interior_Ico] at ht
    have h1p : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have h1m : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    exact (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1p |>.sub
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1m) |>.sub
      ((hasDerivAt_const t (2 : ℝ)).mul (hasDerivAt_id t))).differentiableAt.differentiableWithinAt
  have hderiv : ∀ t ∈ interior (Set.Ico 0 1), 0 ≤ deriv h t := by
    intro t ht
    rw [interior_Ico] at ht
    have h1p : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have h1m : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have hd : HasDerivAt h ((0 + 1) / (1 + t) - (0 - 1) / (1 - t) - (0 * t + 2 * 1)) t :=
      (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1p |>.sub
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1m) |>.sub
        ((hasDerivAt_const t (2 : ℝ)).mul (hasDerivAt_id t)))
    rw [hd.deriv]
    have hpos1 : 0 < 1 + t := by linarith [ht.1]
    have hpos2 : 0 < 1 - t := by linarith [ht.2]
    have hsq : 0 ≤ 2 * t ^ 2 := by positivity
    have heq : (0 + 1) / (1 + t) - (0 - 1) / (1 - t) - (0 * t + 2 * 1) =
        2 * t ^ 2 / ((1 + t) * (1 - t)) := by
      field_simp [h1p, h1m]
      ring
    rw [heq]
    exact div_nonneg hsq (le_of_lt (mul_pos hpos1 hpos2))
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hcont hdiff hderiv
  intro t ht
  have h0 := hmono (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Set.Ico 0 1) ht ht.1
  have hz : h 0 = 0 := by simp [h]
  linarith

/-- Elementary logarithmic-quadratic inequality:
`t² ≤ (1 - t) ln(1 - t) + (1 + t) ln(1 + t)` for `0 ≤ t < 1`. -/
theorem sq_le_one_sub_mul_log_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t ^ 2 ≤ (1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t) := by
  let g : ℝ → ℝ := fun u => (1 - u) * Real.log (1 - u) + (1 + u) * Real.log (1 + u) - u ^ 2
  have gcont : ContinuousOn g (Set.Ico 0 1) := by
    intro u hu
    have h1p : (1 : ℝ) + u ≠ 0 := by linarith [hu.1]
    have h1m : (1 : ℝ) - u ≠ 0 := by linarith [hu.2]
    exact ContinuousAt.continuousWithinAt <|
      (((continuousAt_const.sub continuousAt_id).mul
          ((Real.continuousAt_log h1m).comp (continuousAt_const.sub continuousAt_id))).add
        ((continuousAt_const.add continuousAt_id).mul
          ((Real.continuousAt_log h1p).comp (continuousAt_const.add continuousAt_id)))).sub
        (continuousAt_id.pow 2)
  have gdiff : DifferentiableOn ℝ g (interior (Set.Ico 0 1)) := by
    intro u hu
    rw [interior_Ico] at hu
    have h1p : (1 : ℝ) + u ≠ 0 := by linarith [hu.1]
    have h1m : (1 : ℝ) - u ≠ 0 := by linarith [hu.2]
    have d1 : HasDerivAt (fun x => (1 - x) * Real.log (1 - x))
        ((0 - 1) * Real.log (1 - u) + (1 - u) * ((0 - 1) / (1 - u))) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).mul
        (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).log h1m)
    have d2 : HasDerivAt (fun x => (1 + x) * Real.log (1 + x))
        ((0 + 1) * Real.log (1 + u) + (1 + u) * ((0 + 1) / (1 + u))) u :=
      ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).mul
        (((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).log h1p)
    exact ((d1.add d2).sub (hasDerivAt_pow 2 u)).differentiableAt.differentiableWithinAt
  have gderiv : ∀ u ∈ interior (Set.Ico 0 1), 0 ≤ deriv g u := by
    intro u hu
    rw [interior_Ico] at hu
    have h1p : (1 : ℝ) + u ≠ 0 := by linarith [hu.1]
    have h1m : (1 : ℝ) - u ≠ 0 := by linarith [hu.2]
    have d1 : HasDerivAt (fun x => (1 - x) * Real.log (1 - x))
        ((0 - 1) * Real.log (1 - u) + (1 - u) * ((0 - 1) / (1 - u))) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).mul
        (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).log h1m)
    have d2 : HasDerivAt (fun x => (1 + x) * Real.log (1 + x))
        ((0 + 1) * Real.log (1 + u) + (1 + u) * ((0 + 1) / (1 + u))) u :=
      ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).mul
        (((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).log h1p)
    have hd : HasDerivAt g ((0 - 1) * Real.log (1 - u) + (1 - u) * ((0 - 1) / (1 - u)) +
        ((0 + 1) * Real.log (1 + u) + (1 + u) * ((0 + 1) / (1 + u))) - ↑2 * u ^ (2 - 1)) u :=
      (d1.add d2).sub (hasDerivAt_pow 2 u)
    rw [hd.deriv]
    have heq : ((0 - 1) * Real.log (1 - u) + (1 - u) * ((0 - 1) / (1 - u))) +
        ((0 + 1) * Real.log (1 + u) + (1 + u) * ((0 + 1) / (1 + u))) - ↑2 * u ^ (2 - 1) =
        Real.log (1 + u) - Real.log (1 - u) - 2 * u := by
      field_simp [h1p, h1m]
      ring
    rw [heq]
    exact deriv_helper_h_nonneg u ⟨le_of_lt hu.1, hu.2⟩
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ico 0 1) gcont gdiff gderiv
  have h0 := hmono (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Set.Ico 0 1) ⟨ht0, ht1⟩ ht0
  have gz : g 0 = 0 := by simp [g]
  linarith

/-- Quadratic upper bound on binary entropy near `1/2`:
`H₂(1/2 - x) ≤ 1 - 2x²` for all `0 ≤ x ≤ 1/2`. -/
theorem binEntropy_half_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    binEntropy (1 / 2 - x) ≤ 1 - 2 * x ^ 2 := by
  by_cases hhalf : x = 1 / 2
  · subst hhalf; norm_num
  have hx_lt : x < 1 / 2 := lt_of_le_of_ne hx1 hhalf
  have hp_pos : 0 < 1 / 2 - x := by linarith
  have hq_pos : 0 < 1 - (1 / 2 - x) := by linarith
  have h2x0 : 0 ≤ 2 * x := by linarith
  have h2x1 : 2 * x < 1 := by linarith
  have hineq := sq_le_one_sub_mul_log_add h2x0 h2x1
  have h1m : 1 - 2 * x = 2 * (1 / 2 - x) := by ring
  have h1p : 1 + 2 * x = 2 * (1 / 2 + x) := by ring
  rw [h1m, h1p, Real.log_mul (by norm_num) (ne_of_gt hp_pos),
    Real.log_mul (by norm_num) (by linarith)] at hineq
  have hexp : 2 * ((1 / 2 - x) * Real.log (1 / 2 - x) + (1 / 2 + x) * Real.log (1 / 2 + x) +
      Real.log 2) ≥ 4 * x ^ 2 := by linarith
  have hln : -((1 / 2 - x) * Real.log (1 / 2 - x)) - (1 / 2 + x) * Real.log (1 / 2 + x) ≤
      Real.log 2 - 2 * x ^ 2 := by linarith
  have hdiv : (-((1 / 2 - x) * Real.log (1 / 2 - x)) - (1 / 2 + x) * Real.log (1 / 2 + x)) /
      Real.log 2 ≤ 1 - 2 * x ^ 2 / Real.log 2 := by
    have hdiv0 := div_le_div_of_nonneg_right hln (le_of_lt log_two_pos)
    have hrhs : (Real.log 2 - 2 * x ^ 2) / Real.log 2 = 1 - 2 * x ^ 2 / Real.log 2 := by
      field_simp [log_two_ne_zero]
    linarith [hdiv0, hrhs]
  have hdiv_sq : 2 * x ^ 2 ≤ 2 * x ^ 2 / Real.log 2 := by
    have h1 : 1 ≤ (Real.log 2)⁻¹ := (one_le_inv₀ log_two_pos).mpr (le_of_lt log_two_lt_one)
    have hnn : 0 ≤ 2 * x ^ 2 := by positivity
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h1 hnn
  unfold binEntropy negMulLog2
  have hq_eq : 1 - (1 / 2 - x) = 1 / 2 + x := by ring
  rw [hq_eq]
  simp only [not_le.mpr hp_pos, not_le.mpr (by linarith : 0 < 1 / 2 + x), ite_false]
  simp only [log2]
  have hrew : -(1 / 2 - x) * (Real.log (1 / 2 - x) / Real.log 2) +
      -(1 / 2 + x) * (Real.log (1 / 2 + x) / Real.log 2) =
      (-((1 / 2 - x) * Real.log (1 / 2 - x)) - (1 / 2 + x) * Real.log (1 / 2 + x)) /
        Real.log 2 := by ring
  linarith

/-- If `0 ≤ p ≤ 1/2 - δ` with `0 ≤ δ`, then `H₂(p) ≤ 1 - 2δ²`. -/
theorem binEntropy_le_of_le_half_sub {p δ : ℝ} (hp0 : 0 ≤ p) (hδ0 : 0 ≤ δ)
    (hpδ : p ≤ 1 / 2 - δ) : binEntropy p ≤ 1 - 2 * δ ^ 2 := by
  let x : ℝ := 1 / 2 - p
  have hx0 : 0 ≤ x := by dsimp [x]; linarith
  have hx1 : x ≤ 1 / 2 := by dsimp [x]; linarith
  have hpx : p = 1 / 2 - x := by dsimp [x]; ring
  have hδx : δ ≤ x := by dsimp [x]; linarith
  have hsq : δ ^ 2 ≤ x ^ 2 := by nlinarith
  calc binEntropy p = binEntropy (1 / 2 - x) := by rw [hpx]
    _ ≤ 1 - 2 * x ^ 2 := binEntropy_half_sub_le hx0 hx1
    _ ≤ 1 - 2 * δ ^ 2 := by linarith

/-! ## Section 2: Finite Probability Distributions and Conditioning -/

/-- A finite probability distribution over a finite type `α`. -/
@[ext] structure FinDist (α : Type*) [Fintype α] where
  -- Probability mass assigned to each outcome.
  prob : α → ℝ
  -- Nonnegativity of every outcome probability.
  nonneg : ∀ a, 0 ≤ prob a
  -- Total probability sums to `1`.
  sum_one : ∑ a : α, prob a = 1

namespace FinDist

/-- Every individual outcome probability is at most `1`. -/
theorem le_one {α : Type*} [Fintype α] (μ : FinDist α) (a : α) : μ.prob a ≤ 1 := by
  have h := Finset.single_le_sum (fun x _ => μ.nonneg x) (Finset.mem_univ a)
  linarith [μ.sum_one]

/-- Uniform distribution on a nonempty `Finset S`. -/
noncomputable def uniform {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) : FinDist α where
  prob a := if a ∈ S then (S.card : ℝ)⁻¹ else 0
  nonneg a := by split_ifs <;> positivity
  sum_one := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
    exact mul_inv_cancel₀ (ne_of_gt hpos)

/-- Pushforward distribution `μ.map X` of a function `X : Ω → α`. -/
noncomputable def map {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (μ : FinDist Ω) (X : Ω → α) : FinDist α where
  prob a := ∑ ω : Ω, if X ω = a then μ.prob ω else 0
  nonneg a := Finset.sum_nonneg fun ω _ => by split_ifs; exact μ.nonneg ω; exact le_rfl
  sum_one := by
    rw [Finset.sum_comm]
    simp [μ.sum_one]

/-- Probability of an event `p : Ω → Prop` under `μ`. -/
noncomputable def probEvent {Ω : Type*} [Fintype Ω]
    (μ : FinDist Ω) (p : Ω → Prop) [DecidablePred p] : ℝ :=
  ∑ ω : Ω, if p ω then μ.prob ω else 0

/-- Event probability is nonnegative. -/
theorem probEvent_nonneg {Ω : Type*} [Fintype Ω]
    (μ : FinDist Ω) (p : Ω → Prop) [DecidablePred p] : 0 ≤ μ.probEvent p :=
  Finset.sum_nonneg fun ω _ => by split_ifs; exact μ.nonneg ω; exact le_rfl

/-- Event probability is at most `1`. -/
theorem probEvent_le_one {Ω : Type*} [Fintype Ω]
    (μ : FinDist Ω) (p : Ω → Prop) [DecidablePred p] : μ.probEvent p ≤ 1 := by
  calc μ.probEvent p ≤ ∑ ω : Ω, μ.prob ω :=
        Finset.sum_le_sum fun ω _ => by split_ifs; exact le_rfl; exact μ.nonneg ω
    _ = 1 := μ.sum_one

/-- Monotonicity of event probabilities under implication. -/
theorem probEvent_mono {Ω : Type*} [Fintype Ω]
    (μ : FinDist Ω) {p q : Ω → Prop} [DecidablePred p] [DecidablePred q]
    (hpq : ∀ ω, μ.prob ω > 0 → p ω → q ω) : μ.probEvent p ≤ μ.probEvent q := by
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hpos : 0 < μ.prob ω
  · by_cases hp : p ω
    · simp [hp, hpq ω hpos hp]
    · simp only [hp, ite_false]; split_ifs <;> [exact μ.nonneg ω; exact le_rfl]
  · have hz : μ.prob ω = 0 := le_antisymm (not_lt.mp hpos) (μ.nonneg ω)
    simp [hz]

/-- Event probability plus its complement equals `1`. -/
theorem probEvent_add_not {Ω : Type*} [Fintype Ω]
    (μ : FinDist Ω) (p : Ω → Prop) [DecidablePred p] :
    μ.probEvent p + μ.probEvent (fun ω => ¬ p ω) = 1 := by
  unfold probEvent
  rw [← Finset.sum_add_distrib]
  have hpt : ∀ ω : Ω, (if p ω then μ.prob ω else 0) + (if ¬ p ω then μ.prob ω else 0) =
      μ.prob ω := fun ω => by by_cases h : p ω <;> simp [h]
  simp_rw [hpt]
  exact μ.sum_one

/-- Event probability under `FinDist.uniform S hS` equals `#{ω ∈ S | p ω} / S.card`. -/
theorem probEvent_uniform {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : Finset Ω) (hS : S.Nonempty) (p : Ω → Prop) [DecidablePred p] :
    (FinDist.uniform S hS).probEvent p = ((S.filter p).card : ℝ) / (S.card : ℝ) := by
  unfold probEvent FinDist.uniform
  have hpt : ∀ ω : Ω, (if p ω then (if ω ∈ S then (S.card : ℝ)⁻¹ else 0) else 0) =
      if ω ∈ S.filter p then (S.card : ℝ)⁻¹ else 0 := fun ω => by
    simp only [Finset.mem_filter]
    by_cases hp : p ω <;> by_cases hω : ω ∈ S <;> simp [hp, hω]
  simp only [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]

/-- Marginal probability of `(μ.map (fun ω => (X ω, Y ω)))` summed over `Y` equals `(μ.map X).prob`. -/
theorem map_pair_fst {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (a : α) :
    ∑ b : β, (μ.map (fun ω => (X ω, Y ω))).prob (a, b) = (μ.map X).prob a := by
  unfold FinDist.map
  dsimp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hX : X ω = a
  · simp [hX]
  · simp [hX]

/-- Marginal probability of `(μ.map (fun ω => (X ω, Y ω)))` summed over `X` equals `(μ.map Y).prob`. -/
theorem map_pair_snd {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (b : β) :
    ∑ a : α, (μ.map (fun ω => (X ω, Y ω))).prob (a, b) = (μ.map Y).prob b := by
  unfold FinDist.map
  dsimp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hY : Y ω = b
  · simp [hY]
  · simp [hY]

/-- Joint pair probability is bounded by each marginal probability. -/
theorem map_pair_le_fst {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β)
    (a : α) (b : β) :
    (μ.map (fun ω => (X ω, Y ω))).prob (a, b) ≤ (μ.map X).prob a := by
  rw [← map_pair_fst μ X Y a]
  exact Finset.single_le_sum (fun b' _ => (μ.map _).nonneg (a, b')) (Finset.mem_univ b)

/-- Joint pair probability is bounded by the second marginal probability. -/
theorem map_pair_le_snd {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β)
    (a : α) (b : β) :
    (μ.map (fun ω => (X ω, Y ω))).prob (a, b) ≤ (μ.map Y).prob b := by
  rw [← map_pair_snd μ X Y b]
  exact Finset.single_le_sum (fun a' _ => (μ.map _).nonneg (a', b)) (Finset.mem_univ a)

/-- Conditional probability distribution given `Y ω = b` when `0 < (μ.map Y).prob b`. -/
noncomputable def condOn {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    (μ : FinDist Ω) (Y : Ω → β) (b : β) (hb : 0 < (μ.map Y).prob b) : FinDist Ω where
  prob ω := if Y ω = b then μ.prob ω / (μ.map Y).prob b else 0
  nonneg ω := by
    split_ifs
    · exact div_nonneg (μ.nonneg ω) (le_of_lt hb)
    · exact le_rfl
  sum_one := by
    have hrew : (∑ ω : Ω, if Y ω = b then μ.prob ω / (μ.map Y).prob b else 0) =
        (∑ ω : Ω, if Y ω = b then μ.prob ω else 0) / (μ.map Y).prob b := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs <;> simp
    rw [hrew]
    exact div_self (ne_of_gt hb)

/-- Pushforward of `X` under `μ.condOn Y b hb` has probability `P_{X,Y}(a, b) / P_Y(b)`. -/
theorem map_condOn_prob {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (b : β)
    (hb : 0 < (μ.map Y).prob b) (a : α) :
    ((μ.condOn Y b hb).map X).prob a =
      (μ.map (fun ω => (X ω, Y ω))).prob (a, b) / (μ.map Y).prob b := by
  simp only [FinDist.map, FinDist.condOn, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hX : X ω = a <;> by_cases hY : Y ω = b <;> simp [hX, hY]

/-- Conditioning `FinDist.uniform D hD` on `Y ω = b` yields `FinDist.uniform (D.filter (Y · = b))`. -/
theorem condOn_uniform {Ω β : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype β] [DecidableEq β]
    (D : Finset Ω) (hD : D.Nonempty) (Y : Ω → β) (b : β)
    (hb : 0 < ((FinDist.uniform D hD).map Y).prob b)
    (hDb : (D.filter fun ω => Y ω = b).Nonempty) :
    (FinDist.uniform D hD).condOn Y b hb = FinDist.uniform (D.filter fun ω => Y ω = b) hDb := by
  ext ω
  have hpy : ((FinDist.uniform D hD).map Y).prob b =
      ((D.filter fun ω' => Y ω' = b).card : ℝ) / (D.card : ℝ) := by
    simpa [FinDist.map, FinDist.probEvent] using
      probEvent_uniform D hD (fun ω' => Y ω' = b)
  change (if Y ω = b then (if ω ∈ D then (D.card : ℝ)⁻¹ else 0) /
      ((FinDist.uniform D hD).map Y).prob b else 0) =
    if ω ∈ D.filter (fun ω' => Y ω' = b) then ((D.filter fun ω' => Y ω' = b).card : ℝ)⁻¹ else 0
  rw [hpy]
  by_cases hω : ω ∈ D <;> by_cases hY : Y ω = b
  · simp [Finset.mem_filter, hω, hY]
    have hDpos : (D.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.card_pos.ne'
    have hDbpos : ((D.filter fun ω' => Y ω' = b).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hDb.card_pos.ne'
    field_simp [hDpos, hDbpos]
  · simp [Finset.mem_filter, hω, hY]
  · simp [Finset.mem_filter, hω, hY]
  · simp [Finset.mem_filter, hω, hY]

/-- Law of total probability for an event `p` across fibers of `Y`. -/
theorem probEvent_eq_sum_condOn {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    (μ : FinDist Ω) (Y : Ω → β) (p : Ω → Prop) [DecidablePred p] :
    μ.probEvent p = ∑ b : β,
      if hb : 0 < (μ.map Y).prob b then (μ.map Y).prob b * (μ.condOn Y b hb).probEvent p else 0 := by
  unfold probEvent condOn
  have hleft : (∑ ω : Ω, if p ω then μ.prob ω else 0) =
      ∑ b : β, ∑ ω : Ω, if p ω ∧ Y ω = b then μ.prob ω else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hp : p ω <;> simp [hp]
  rw [hleft]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hb
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hp : p ω <;> by_cases hY : Y ω = b <;> simp [hp, hY, mul_div_cancel₀ _ (ne_of_gt hb)]
  · have hzb : (μ.map Y).prob b = 0 := le_antisymm (not_lt.mp hb) ((μ.map Y).nonneg b)
    have hzero : ∀ ω : Ω, Y ω = b → μ.prob ω = 0 := by
      intro ω hY
      have hle : (if Y ω = b then μ.prob ω else 0) ≤ (μ.map Y).prob b :=
        Finset.single_le_sum (f := fun ω' => if Y ω' = b then μ.prob ω' else 0)
          (fun ω' _ => by split_ifs <;> [exact μ.nonneg ω'; exact le_rfl]) (Finset.mem_univ ω)
      simp only [hY, ite_true, hzb] at hle
      exact le_antisymm hle (μ.nonneg ω)
    exact Finset.sum_eq_zero fun ω _ => by
      split_ifs with h
      · exact hzero ω h.2
      · rfl

/-- Markov's inequality on fibers `Y : Ω → β`: if `0 ≤ bad b` and `∑ b, P_Y b * bad b ≤ p`,
then the fibers `b` with `bad b ≤ 2 * p` carry total probability at least `1 / 2`. -/
theorem markov_good_prob {β : Type*} [Fintype β]
    (P_Y : β → ℝ) (hPnn : ∀ b, 0 ≤ P_Y b) (hPsum : ∑ b : β, P_Y b = 1)
    (bad : β → ℝ) (hbad_nn : ∀ b, 0 ≤ bad b) (p : ℝ) (hp : ∑ b : β, P_Y b * bad b ≤ p) :
    1 / 2 ≤ ∑ b : β, if bad b ≤ 2 * p then P_Y b else 0 := by
  by_cases hp0 : p ≤ 0
  · have hpz : p = 0 := le_antisymm hp0 (le_trans (Finset.sum_nonneg fun b _ =>
      mul_nonneg (hPnn b) (hbad_nn b)) hp)
    have hsum0 : ∑ b : β, P_Y b * bad b = 0 :=
      le_antisymm (hpz ▸ hp) (Finset.sum_nonneg fun b _ => mul_nonneg (hPnn b) (hbad_nn b))
    have hterm : ∀ b : β, (if bad b ≤ 2 * p then P_Y b else 0) = P_Y b := by
      intro b
      by_cases hb : P_Y b = 0
      · split_ifs <;> simp [hb]
      · have hpos : 0 < P_Y b := lt_of_le_of_ne (hPnn b) (Ne.symm hb)
        have hmul0 : P_Y b * bad b = 0 := by
          have := Finset.single_le_sum (fun b' _ => mul_nonneg (hPnn b') (hbad_nn b'))
            (Finset.mem_univ b)
          linarith [hbad_nn b, mul_nonneg (hPnn b) (hbad_nn b)]
        have hbz : bad b = 0 := (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hpos)
        simp [hbz, hpz]
    simp_rw [hterm, hPsum]
    norm_num
  · have hp_pos : 0 < p := not_le.mp hp0
    have hbad_bound : ∑ b : β, (if ¬ (bad b ≤ 2 * p) then P_Y b else 0) * (2 * p) ≤
        ∑ b : β, P_Y b * bad b := by
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hg : bad b ≤ 2 * p
      · simp [hg, mul_nonneg (hPnn b) (hbad_nn b)]
      · have hlt : 2 * p ≤ bad b := le_of_lt (not_le.mp hg)
        simp only [hg, ↓reduceIte, not_false_eq_true]
        exact mul_le_mul_of_nonneg_left hlt (hPnn b)
    have hbad_mass : (∑ b : β, if ¬ (bad b ≤ 2 * p) then P_Y b else 0) * (2 * p) ≤ p := by
      rw [Finset.sum_mul]
      exact le_trans hbad_bound hp
    have hbad_half : (∑ b : β, if ¬ (bad b ≤ 2 * p) then P_Y b else 0) ≤ 1 / 2 := by
      nlinarith
    have hsplit : (∑ b : β, if bad b ≤ 2 * p then P_Y b else 0) +
        (∑ b : β, if ¬ (bad b ≤ 2 * p) then P_Y b else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ b : β, (if bad b ≤ 2 * p then P_Y b else 0) +
          (if ¬ (bad b ≤ 2 * p) then P_Y b else 0) = P_Y b := fun b => by
        by_cases hg : bad b ≤ 2 * p <;> simp [hg]
      simp_rw [hpt]
      exact hPsum
    linarith

end FinDist

/-! ## Section 3: Shannon Entropy, Conditional Entropy, and Mutual Information -/

/-- Shannon entropy (in bits) of a finite probability distribution `μ`. -/
noncomputable def entropyOf {α : Type*} [Fintype α] (μ : FinDist α) : ℝ :=
  ∑ a : α, negMulLog2 (μ.prob a)

/-- Shannon entropy `H[X]` of a random variable `X : Ω → α` under distribution `μ`. -/
noncomputable def entropy {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (μ : FinDist Ω) (X : Ω → α) : ℝ :=
  entropyOf (μ.map X)

/-- Conditional Shannon entropy `H[X | Y]` of `X : Ω → α` given `Y : Ω → β` under `μ`. -/
noncomputable def condEntropy {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  ∑ b : β, (μ.map Y).prob b *
    ∑ a : α, negMulLog2 ((μ.map (fun ω => (X ω, Y ω))).prob (a, b) / (μ.map Y).prob b)

/-- Mutual information `I[X : Y] := H[X] - H[X | Y]`. -/
noncomputable def mutualInfo {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  entropy μ X - condEntropy μ X Y

/-- `entropyOf` is nonnegative. -/
theorem entropyOf_nonneg {α : Type*} [Fintype α] (μ : FinDist α) : 0 ≤ entropyOf μ :=
  Finset.sum_nonneg fun a _ => negMulLog2_nonneg (μ.nonneg a) (μ.le_one a)

/-- `entropy` is nonnegative. -/
theorem entropy_nonneg {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (μ : FinDist Ω) (X : Ω → α) : 0 ≤ entropy μ X :=
  entropyOf_nonneg (μ.map X)

/-- `condEntropy` is nonnegative (`Fact 2.12`, lower bound). -/
theorem condEntropy_nonneg {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) :
    0 ≤ condEntropy μ X Y := by
  refine Finset.sum_nonneg fun b _ => mul_nonneg ((μ.map Y).nonneg b) ?_
  refine Finset.sum_nonneg fun a _ => ?_
  by_cases hb : 0 < (μ.map Y).prob b
  · apply negMulLog2_nonneg
    · exact div_nonneg ((μ.map _).nonneg (a, b)) (le_of_lt hb)
    · exact (div_le_one hb).mpr (FinDist.map_pair_le_snd μ X Y a b)
  · have hzb : (μ.map Y).prob b = 0 := le_antisymm (not_lt.mp hb) ((μ.map Y).nonneg b)
    simp [hzb]

/-- Express `condEntropy μ X Y` as an expectation over conditional distributions `μ.condOn Y b hb`. -/
theorem condEntropy_eq_sum_condOn {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropy μ X Y = ∑ b : β,
      if hb : 0 < (μ.map Y).prob b then (μ.map Y).prob b * entropy (μ.condOn Y b hb) X else 0 := by
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hb
  · congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [FinDist.map_condOn_prob μ X Y b hb a]
  · have hzb : (μ.map Y).prob b = 0 := le_antisymm (not_lt.mp hb) ((μ.map Y).nonneg b)
    simp [hzb]

/-- **Chain Rule (`H[X | Y] = H[X, Y] - H[Y]`):** conditional entropy equals joint entropy minus
conditioning entropy. -/
theorem condEntropy_eq_entropy_pair_sub {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropy μ X Y = entropy μ (fun ω => (X ω, Y ω)) - entropy μ Y := by
  let P_XY := (μ.map (fun ω => (X ω, Y ω))).prob
  let P_Y := (μ.map Y).prob
  have hterm : ∀ b : β,
      P_Y b * ∑ a : α, negMulLog2 (P_XY (a, b) / P_Y b) =
        (∑ a : α, negMulLog2 (P_XY (a, b))) - negMulLog2 (P_Y b) := by
    intro b
    by_cases hb : 0 < P_Y b
    · have hpt : ∀ a : α, P_Y b * negMulLog2 (P_XY (a, b) / P_Y b) =
          negMulLog2 (P_XY (a, b)) + P_XY (a, b) * log2 (P_Y b) := by
        intro a
        by_cases ha : 0 < P_XY (a, b)
        · have hdiv_pos : 0 < P_XY (a, b) / P_Y b := div_pos ha hb
          unfold negMulLog2
          simp only [not_le.mpr hdiv_pos, not_le.mpr ha, ite_false]
          rw [log2_div (ne_of_gt ha) (ne_of_gt hb)]
          have hne : P_Y b ≠ 0 := ne_of_gt hb
          field_simp [hne]
          ring
        · have hza : P_XY (a, b) = 0 := le_antisymm (not_lt.mp ha) ((μ.map _).nonneg (a, b))
          simp [hza]
      rw [Finset.mul_sum]
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hmarg : ∑ a : α, P_XY (a, b) = P_Y b := FinDist.map_pair_snd μ X Y b
      rw [hmarg]
      unfold negMulLog2
      simp only [not_le.mpr hb, ite_false]
      ring
    · have hzb : P_Y b = 0 := le_antisymm (not_lt.mp hb) ((μ.map Y).nonneg b)
      have hza : ∀ a : α, P_XY (a, b) = 0 := fun a => by
        have := FinDist.map_pair_le_snd μ X Y a b
        have hnn := (μ.map (fun ω => (X ω, Y ω))).nonneg (a, b)
        change P_XY (a, b) ≤ P_Y b at this
        linarith
      simp [hzb, hza]
  change (∑ b : β, P_Y b * ∑ a : α, negMulLog2 (P_XY (a, b) / P_Y b)) =
    entropy μ (fun ω => (X ω, Y ω)) - entropy μ Y
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  congr 1
  unfold entropy entropyOf
  change (∑ b : β, ∑ a : α, negMulLog2 (P_XY (a, b))) =
    ∑ p : α × β, negMulLog2 (P_XY p)
  rw [Finset.sum_comm, Fintype.sum_prod_type]

/-- Entropy is invariant under post-composition by an equivalence `e : α ≃ γ`. -/
theorem entropy_comp_equiv {Ω α γ : Type*} [Fintype Ω] [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] (μ : FinDist Ω) (X : Ω → α) (e : α ≃ γ) :
    entropy μ (e ∘ X) = entropy μ X := by
  unfold entropy entropyOf
  symm
  refine Fintype.sum_equiv e _ _ fun a => ?_
  congr 1
  unfold FinDist.map
  dsimp only [Function.comp_apply]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Equiv.apply_eq_iff_eq]

/-- Conditional entropy is invariant under applying an equivalence to the conditioning variable. -/
theorem condEntropy_comp_equiv_right {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (e : β ≃ γ) :
    condEntropy μ X (e ∘ Y) = condEntropy μ X Y := by
  rw [condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub]
  have h1 : entropy μ (e ∘ Y) = entropy μ Y := entropy_comp_equiv μ Y e
  have h2 : entropy μ (fun ω => (X ω, (e ∘ Y) ω)) = entropy μ (fun ω => (X ω, Y ω)) := by
    let e' : α × β ≃ α × γ := Equiv.prodCongr (Equiv.refl α) e
    have hfun : (fun ω => (X ω, (e ∘ Y) ω)) = e' ∘ fun ω => (X ω, Y ω) := rfl
    rw [hfun]
    exact entropy_comp_equiv μ (fun ω => (X ω, Y ω)) e'
  rw [h1, h2]

/-- Joint entropy is symmetric: `H[X, Y] = H[Y, X]`. -/
theorem entropy_pair_comm {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) :
    entropy μ (fun ω => (X ω, Y ω)) = entropy μ (fun ω => (Y ω, X ω)) := by
  have hfun : (fun ω => (Y ω, X ω)) = Equiv.prodComm α β ∘ fun ω => (X ω, Y ω) := rfl
  rw [hfun]
  exact (entropy_comp_equiv μ (fun ω => (X ω, Y ω)) (Equiv.prodComm α β)).symm

/-- **Fact 2.16 (Symmetry of Mutual Information):** `I[X : Y] = I[Y : X]`. -/
theorem mutualInfo_symm {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) :
    mutualInfo μ X Y = mutualInfo μ Y X := by
  unfold mutualInfo
  rw [condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub, entropy_pair_comm μ X Y]
  ring

/-- **Gibbs' Inequality (`KL(P ‖ Q) ≥ 0`):** for any distribution `P` and nonnegative sub-distribution
`Q` positive on the support of `P`, `∑ c, P c * log₂(P c / Q c) ≥ 0`. -/
theorem kl_div_nonneg {γ : Type*} [Fintype γ] (P Q : γ → ℝ)
    (hPnn : ∀ c, 0 ≤ P c) (hPsum : ∑ c : γ, P c = 1)
    (hQnn : ∀ c, 0 ≤ Q c) (hQpos : ∀ c, 0 < P c → 0 < Q c) (hQsum : ∑ c : γ, Q c ≤ 1) :
    0 ≤ ∑ c : γ, if P c ≤ 0 then 0 else P c * log2 (P c / Q c) := by
  have hpt : ∀ c : γ,
      (if P c ≤ 0 then 0 else P c - Q c) ≤
        if P c ≤ 0 then 0 else P c * Real.log (P c / Q c) := by
    intro c
    split_ifs with hc
    · exact le_rfl
    · have hPc : 0 < P c := not_le.mp hc
      have hQc : 0 < Q c := hQpos c hPc
      have hlog : Real.log (Q c / P c) ≤ Q c / P c - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hQc hPc)
      have hmul : P c * Real.log (Q c / P c) ≤ P c * (Q c / P c - 1) :=
        mul_le_mul_of_nonneg_left hlog (le_of_lt hPc)
      have heq1 : P c * (Q c / P c - 1) = Q c - P c := by
        field_simp [ne_of_gt hPc]
      have heq2 : Real.log (Q c / P c) = -Real.log (P c / Q c) := by
        rw [← Real.log_inv (P c / Q c), inv_div]
      rw [heq1, heq2, mul_neg] at hmul
      linarith
  have hsum_pq : 0 ≤ ∑ c : γ, (if P c ≤ 0 then 0 else P c - Q c) := by
    have hP_pos : ∑ c : γ, (if P c ≤ 0 then 0 else P c) = 1 := by
      have hptP : ∀ c : γ, (if P c ≤ 0 then 0 else P c) = P c := fun c => by
        split_ifs with hc
        · exact (le_antisymm hc (hPnn c)).symm
        · rfl
      simp_rw [hptP]
      exact hPsum
    have hQ_pos : ∑ c : γ, (if P c ≤ 0 then 0 else Q c) ≤ 1 := by
      refine le_trans (Finset.sum_le_sum fun c _ => ?_) hQsum
      split_ifs
      · exact hQnn c
      · exact le_rfl
    have hsplit : (∑ c : γ, if P c ≤ 0 then 0 else P c - Q c) =
        (∑ c : γ, if P c ≤ 0 then 0 else P c) - ∑ c : γ, if P c ≤ 0 then 0 else Q c := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> ring
    linarith
  have hln_nonneg : 0 ≤ ∑ c : γ, (if P c ≤ 0 then 0 else P c * Real.log (P c / Q c)) :=
    le_trans hsum_pq (Finset.sum_le_sum fun c _ => hpt c)
  have hrew : (∑ c : γ, if P c ≤ 0 then 0 else P c * log2 (P c / Q c)) =
      (∑ c : γ, if P c ≤ 0 then 0 else P c * Real.log (P c / Q c)) / Real.log 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp [log2, mul_div_assoc]
  rw [hrew]
  exact div_nonneg hln_nonneg (le_of_lt log_two_pos)

/-- **Fact 2.12 (Support Cardinality Upper Bound):** `H[X] ≤ log₂ |S|` whenever `X` takes values
in `S` on the support of `μ`. -/
theorem entropy_le_log2_card {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (μ : FinDist Ω) (X : Ω → α) (S : Finset α) (hS : S.Nonempty)
    (hsupp : ∀ ω, 0 < μ.prob ω → X ω ∈ S) :
    entropy μ X ≤ log2 (S.card : ℝ) := by
  let P := (μ.map X).prob
  let Q : α → ℝ := fun a => if a ∈ S then (S.card : ℝ)⁻¹ else 0
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hQnn : ∀ a, 0 ≤ Q a := fun a => by dsimp [Q]; split_ifs <;> positivity
  have hQpos : ∀ a, 0 < P a → 0 < Q a := by
    intro a ha
    have haS : a ∈ S := by
      by_contra hnot
      have h0 : P a = 0 := Finset.sum_eq_zero fun ω _ => by
        by_cases hX : X ω = a
        · have hω0 : μ.prob ω = 0 := by
            by_contra hne
            exact hnot (hX ▸ hsupp ω (lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hne)))
          simp [hX, hω0]
        · simp [hX]
      linarith
    dsimp [Q]; simp only [haS, ite_true]; exact inv_pos.mpr hSpos
  have hQsum : ∑ a : α, Q a ≤ 1 := by
    have hsumQ : ∑ a : α, Q a = 1 := by
      dsimp [Q]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (ne_of_gt hSpos)
    exact hsumQ.le
  have hkl := kl_div_nonneg P Q (μ.map X).nonneg (μ.map X).sum_one hQnn hQpos hQsum
  have hrew : (∑ a : α, if P a ≤ 0 then 0 else P a * log2 (P a / Q a)) =
      log2 (S.card : ℝ) - entropy μ X := by
    have hpt : ∀ a : α,
        (if P a ≤ 0 then 0 else P a * log2 (P a / Q a)) =
          P a * log2 (S.card : ℝ) - negMulLog2 (P a) := by
      intro a
      by_cases ha : 0 < P a
      · have hQ_eq : Q a = (S.card : ℝ)⁻¹ := by
          have := hQpos a ha
          dsimp [Q] at this ⊢
          split_ifs at this ⊢ <;> [rfl; linarith]
        simp only [not_le.mpr ha, ite_false, hQ_eq, div_inv_eq_mul,
          log2_mul (ne_of_gt ha) (ne_of_gt hSpos)]
        unfold negMulLog2
        simp only [not_le.mpr ha, ite_false]
        ring
      · have hza : P a = 0 := le_antisymm (not_lt.mp ha) ((μ.map X).nonneg a)
        simp [hza]
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (μ.map X).sum_one, one_mul]
    rfl
  linarith

/-- **Fact 2.12 (Alphabet Cardinality Upper Bound):** `H[X] ≤ log₂ |α|` for nonempty `α`. -/
theorem entropy_le_log2_fintype_card {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    [Nonempty α] (μ : FinDist Ω) (X : Ω → α) :
    entropy μ X ≤ log2 (Fintype.card α : ℝ) := by
  simpa [Finset.card_univ] using
    entropy_le_log2_card μ X Finset.univ Finset.univ_nonempty (fun _ _ => Finset.mem_univ _)

/-- Every Boolean random variable has entropy at most `1` bit. -/
theorem entropy_bool_le_one {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (X : Ω → Bool) :
    entropy μ X ≤ 1 := by
  have h := entropy_le_log2_fintype_card μ X
  simpa [Fintype.card_bool] using h

/-- Uniform distribution on `D` has exact entropy `log₂ |D|`. -/
theorem entropyOf_uniform {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (D : Finset Ω) (hD : D.Nonempty) :
    entropyOf (FinDist.uniform D hD) = log2 (D.card : ℝ) := by
  unfold entropyOf FinDist.uniform
  have hDpos : (0 : ℝ) < D.card := Nat.cast_pos.mpr hD.card_pos
  have hpt : ∀ ω : Ω,
      negMulLog2 (if ω ∈ D then (D.card : ℝ)⁻¹ else 0) =
        if ω ∈ D then (D.card : ℝ)⁻¹ * log2 (D.card : ℝ) else 0 := by
    intro ω
    by_cases hω : ω ∈ D
    · simp only [hω, ite_true]
      unfold negMulLog2
      simp only [not_le.mpr (inv_pos.mpr hDpos), ite_false, log2_inv]
      ring
    · simp [hω]
  simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hDpos), one_mul]

/-- The pushforward of `id` under `μ` equals `μ`. -/
@[simp] theorem FinDist.map_id {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (μ : FinDist Ω) :
    μ.map id = μ := by
  ext ω
  simp [FinDist.map]

/-- Uniform random variable `id` on `D` has exact entropy `log₂ |D|`. -/
theorem entropy_id_uniform {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (D : Finset Ω) (hD : D.Nonempty) :
    entropy (FinDist.uniform D hD) id = log2 (D.card : ℝ) := by
  rw [entropy, FinDist.map_id, entropyOf_uniform]

/-- **Fact 2.13 (Subadditivity of Entropy):** `H[X₁, X₂] ≤ H[X₁] + H[X₂]`. -/
theorem entropy_pair_le_add {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (X₁ : Ω → α) (X₂ : Ω → β) :
    entropy μ (fun ω => (X₁ ω, X₂ ω)) ≤ entropy μ X₁ + entropy μ X₂ := by
  let P := (μ.map (fun ω => (X₁ ω, X₂ ω))).prob
  let P₁ := (μ.map X₁).prob
  let P₂ := (μ.map X₂).prob
  let Q : α × β → ℝ := fun p => P₁ p.1 * P₂ p.2
  have hQnn : ∀ p, 0 ≤ Q p := fun p => mul_nonneg ((μ.map X₁).nonneg p.1) ((μ.map X₂).nonneg p.2)
  have hQpos : ∀ p, 0 < P p → 0 < Q p := fun p hp =>
    mul_pos (lt_of_lt_of_le hp (FinDist.map_pair_le_fst μ X₁ X₂ p.1 p.2))
      (lt_of_lt_of_le hp (FinDist.map_pair_le_snd μ X₁ X₂ p.1 p.2))
  have hQsum : ∑ p : α × β, Q p ≤ 1 := by
    rw [Fintype.sum_prod_type]
    have hmul : (∑ a : α, ∑ b : β, P₁ a * P₂ b) = (∑ a : α, P₁ a) * ∑ b : β, P₂ b := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum]
    rw [hmul, (μ.map X₁).sum_one, (μ.map X₂).sum_one, one_mul]
  have hkl := kl_div_nonneg P Q (μ.map _).nonneg (μ.map _).sum_one hQnn hQpos hQsum
  have hrew : (∑ p : α × β, if P p ≤ 0 then 0 else P p * log2 (P p / Q p)) =
      (∑ p : α × β, -P p * log2 (P₁ p.1)) + (∑ p : α × β, -P p * log2 (P₂ p.2)) -
        entropy μ (fun ω => (X₁ ω, X₂ ω)) := by
    have hpt : ∀ p : α × β,
        (if P p ≤ 0 then 0 else P p * log2 (P p / Q p)) =
          (-P p * log2 (P₁ p.1)) + (-P p * log2 (P₂ p.2)) - negMulLog2 (P p) := by
      intro p
      by_cases hp : 0 < P p
      · have h1 : 0 < P₁ p.1 := lt_of_lt_of_le hp (FinDist.map_pair_le_fst μ X₁ X₂ p.1 p.2)
        have h2 : 0 < P₂ p.2 := lt_of_lt_of_le hp (FinDist.map_pair_le_snd μ X₁ X₂ p.1 p.2)
        have hQne : Q p ≠ 0 := ne_of_gt (mul_pos h1 h2)
        simp only [not_le.mpr hp, ite_false, log2_div (ne_of_gt hp) hQne]
        dsimp [Q]
        rw [log2_mul (ne_of_gt h1) (ne_of_gt h2)]
        unfold negMulLog2
        simp only [not_le.mpr hp, ite_false]
        ring
      · have hzp : P p = 0 := le_antisymm (not_lt.mp hp) ((μ.map _).nonneg p)
        simp [hzp]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rfl
  have hsum1 : (∑ p : α × β, -P p * log2 (P₁ p.1)) = entropy μ X₁ := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : α, (∑ b : β, -P (a, b) * log2 (P₁ a)) = negMulLog2 (P₁ a) := by
      intro a
      rw [← Finset.sum_mul]
      have hm : (∑ b : β, -P (a, b)) = -P₁ a := by
        rw [Finset.sum_neg_distrib, FinDist.map_pair_fst μ X₁ X₂ a]
      rw [hm]
      by_cases ha : P₁ a ≤ 0
      · have ha0 : P₁ a = 0 := le_antisymm ha ((μ.map X₁).nonneg a)
        simp [ha0]
      · unfold negMulLog2; simp only [ha, ite_false]
    simp_rw [hinner]
    rfl
  have hsum2 : (∑ p : α × β, -P p * log2 (P₂ p.2)) = entropy μ X₂ := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ b : β, (∑ a : α, -P (a, b) * log2 (P₂ b)) = negMulLog2 (P₂ b) := by
      intro b
      rw [← Finset.sum_mul]
      have hm : (∑ a : α, -P (a, b)) = -P₂ b := by
        rw [Finset.sum_neg_distrib, FinDist.map_pair_snd μ X₁ X₂ b]
      rw [hm]
      by_cases hb : P₂ b ≤ 0
      · have hb0 : P₂ b = 0 := le_antisymm hb ((μ.map X₂).nonneg b)
        simp [hb0]
      · unfold negMulLog2; simp only [hb, ite_false]
    simp_rw [hinner]
    rfl
  linarith

/-- **Fact 2.12 (Conditioning Reduces Entropy):** `H[X | Y] ≤ H[X]`. -/
theorem condEntropy_le_entropy {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropy μ X Y ≤ entropy μ X := by
  rw [condEntropy_eq_entropy_pair_sub]
  linarith [entropy_pair_le_add μ X Y]

/-- Mutual information is always nonnegative: `0 ≤ I[X : Y]`. -/
theorem mutualInfo_nonneg {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) :
    0 ≤ mutualInfo μ X Y :=
  sub_nonneg.mpr (condEntropy_le_entropy μ X Y)

private def finSuccEquiv (m : ℕ) (α : Type*) : (Fin (m + 1) → α) ≃ α × (Fin m → α) where
  toFun f := (f 0, fun j => f j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by ext i; exact Fin.cases rfl (fun _ => rfl) i
  right_inv p := by ext <;> simp

/-- **Tuple Subadditivity:** `H[(G · 0), ..., (G · (m-1))] ≤ ∑ j, H[G · j]`. -/
theorem entropy_pi_le_sum {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] :
    ∀ (m : ℕ) (μ : FinDist Ω) (G : Ω → Fin m → α),
      entropy μ G ≤ ∑ j : Fin m, entropy μ (fun ω => G ω j)
  | 0, μ, G => by
      have hcard : Fintype.card (Fin 0 → α) = 1 := by simp
      have hle := entropy_le_log2_fintype_card μ G
      rw [hcard] at hle
      simp only [Nat.cast_one, log2_one, Finset.univ_eq_empty, Finset.sum_empty] at hle ⊢
      exact hle
  | m + 1, μ, G => by
      have hfun : (fun ω => (G ω 0, fun j : Fin m => G ω j.succ)) = finSuccEquiv m α ∘ G := rfl
      have heq : entropy μ G = entropy μ (fun ω => (G ω 0, fun j : Fin m => G ω j.succ)) := by
        rw [hfun, entropy_comp_equiv]
      rw [heq]
      have hpair := entropy_pair_le_add μ (fun ω => G ω 0) (fun ω (j : Fin m) => G ω j.succ)
      have hih := entropy_pi_le_sum m μ (fun ω (j : Fin m) => G ω j.succ)
      rw [Fin.sum_univ_succ]
      linarith

/-- **Fact 2.13 (Conditional Subadditivity):** `H[X₁, X₂ | Y] ≤ H[X₁ | Y] + H[X₂ | Y]`. -/
theorem condEntropy_pair_le_add {Ω α₁ α₂ β : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₂]
    [Fintype β] [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β]
    (μ : FinDist Ω) (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) :
    condEntropy μ (fun ω => (X₁ ω, X₂ ω)) Y ≤ condEntropy μ X₁ Y + condEntropy μ X₂ Y := by
  rw [condEntropy_eq_sum_condOn, condEntropy_eq_sum_condOn, condEntropy_eq_sum_condOn]
  have hsum : (∑ b : β,
        if hb : 0 < (μ.map Y).prob b then
          (μ.map Y).prob b * entropy (μ.condOn Y b hb) (fun ω => (X₁ ω, X₂ ω))
        else 0) ≤
      ∑ b : β,
        ((if hb : 0 < (μ.map Y).prob b then (μ.map Y).prob b * entropy (μ.condOn Y b hb) X₁ else 0) +
          (if hb : 0 < (μ.map Y).prob b then (μ.map Y).prob b * entropy (μ.condOn Y b hb) X₂ else 0)) := by
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs with hb
    · rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (entropy_pair_le_add (μ.condOn Y b hb) X₁ X₂) (le_of_lt hb)
    · norm_num
  simpa only [Finset.sum_add_distrib] using hsum

/-- **Tuple Conditional Subadditivity:** `H[X | Y] ≤ ∑ i, H[X_i | Y]`. -/
theorem condEntropy_pi_le_sum {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    {β : Type*} [Fintype β] [DecidableEq β] (n : ℕ) (μ : FinDist Ω)
    (X : Ω → Fin n → α) (Y : Ω → β) :
    condEntropy μ X Y ≤ ∑ i : Fin n, condEntropy μ (fun ω => X ω i) Y := by
  rw [condEntropy_eq_sum_condOn]
  simp_rw [condEntropy_eq_sum_condOn]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => ?_
  split_ifs with hb
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (entropy_pi_le_sum n (μ.condOn Y b hb) X) (le_of_lt hb)
  · simp

/-- Conditioning on more variables never increases conditional entropy: `H[W | X, Y] ≤ H[W | Y]`. -/
theorem condEntropy_pair_right_le {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (W : Ω → γ) (X : Ω → α) (Y : Ω → β) :
    condEntropy μ W (fun ω => (X ω, Y ω)) ≤ condEntropy μ W Y := by
  have hpart : condEntropy μ W (fun ω => (Y ω, X ω)) = ∑ v : β,
      if hv : 0 < (μ.map Y).prob v then (μ.map Y).prob v * condEntropy (μ.condOn Y v hv) W X
      else 0 := by
    rw [condEntropy_eq_entropy_pair_sub]
    have hleft : entropy μ (fun ω => (W ω, (Y ω, X ω))) - entropy μ Y =
        condEntropy μ (fun ω => (W ω, X ω)) Y := by
      rw [condEntropy_eq_entropy_pair_sub]
      let e : γ × β × α ≃ (γ × α) × β :=
        { toFun := fun p => ((p.1, p.2.2), p.2.1)
          invFun := fun q => (q.1.1, (q.2, q.1.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hfun : (fun ω => ((W ω, X ω), Y ω)) = e ∘ fun ω => (W ω, (Y ω, X ω)) := rfl
      rw [hfun, entropy_comp_equiv]
    have hright : entropy μ (fun ω => (Y ω, X ω)) - entropy μ Y = condEntropy μ X Y := by
      rw [entropy_pair_comm, condEntropy_eq_entropy_pair_sub]
    have hdiff : entropy μ (fun ω => (W ω, (Y ω, X ω))) - entropy μ (fun ω => (Y ω, X ω)) =
        condEntropy μ (fun ω => (W ω, X ω)) Y - condEntropy μ X Y := by linarith
    rw [hdiff, condEntropy_eq_sum_condOn, condEntropy_eq_sum_condOn, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · rw [← mul_sub, condEntropy_eq_entropy_pair_sub]
    · norm_num
  have hcomm : condEntropy μ W (fun ω => (X ω, Y ω)) =
      condEntropy μ W (fun ω => (Y ω, X ω)) := by
    have hfun : (fun ω => (Y ω, X ω)) = Equiv.prodComm α β ∘ fun ω => (X ω, Y ω) := rfl
    rw [hfun]
    exact (condEntropy_comp_equiv_right μ W (fun ω => (X ω, Y ω)) (Equiv.prodComm α β)).symm
  rw [hcomm, hpart, condEntropy_eq_sum_condOn]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with hv
  · exact mul_le_mul_of_nonneg_left (condEntropy_le_entropy (μ.condOn Y v hv) W X) (le_of_lt hv)
  · exact le_rfl

/-- **Fact 2.14 (Part 1 — Deterministic Conditioning):** if `X₂ = f ∘ X₁` on the support of `μ`,
then `H[X₂ | X₁] = 0`. -/
theorem condEntropy_eq_zero_of_det {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (X₁ : Ω → α) (X₂ : Ω → β)
    (hdet : ∃ f : α → β, ∀ ω, 0 < μ.prob ω → X₂ ω = f (X₁ ω)) :
    condEntropy μ X₂ X₁ = 0 := by
  obtain ⟨f, hf⟩ := hdet
  rw [condEntropy_eq_sum_condOn]
  refine Finset.sum_eq_zero fun a _ => ?_
  split_ifs with ha
  · have hent : entropy (μ.condOn X₁ a ha) X₂ ≤ log2 (({f a} : Finset β).card : ℝ) := by
      refine entropy_le_log2_card (μ.condOn X₁ a ha) X₂ {f a} (Finset.singleton_nonempty _) ?_
      intro ω hω
      unfold FinDist.condOn at hω
      dsimp only at hω
      split_ifs at hω with hX1
      · have hpos : 0 < μ.prob ω := by
          by_contra hle
          have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hle) (μ.nonneg ω)
          rw [h0, zero_div] at hω
          exact lt_irrefl _ hω
        rw [Finset.mem_singleton, hf ω hpos, hX1]
      · exact absurd hω (lt_irrefl _)
    simp only [Finset.card_singleton, Nat.cast_one, log2_one] at hent
    have h0 : entropy (μ.condOn X₁ a ha) X₂ = 0 :=
      le_antisymm hent (entropy_nonneg _ _)
    rw [h0, mul_zero]
  · rfl

/-- **Fact 2.14 (Part 2 — Deterministic Coarsening):** if `X₂ = f ∘ X₁` on the support of `μ`,
then `H[Y | X₁] ≤ H[Y | X₂]`. -/
theorem condEntropy_le_of_det {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (Y : Ω → γ) (X₁ : Ω → α) (X₂ : Ω → β)
    (hdet : ∃ f : α → β, ∀ ω, 0 < μ.prob ω → X₂ ω = f (X₁ ω)) :
    condEntropy μ Y X₁ ≤ condEntropy μ Y X₂ := by
  obtain ⟨f, hf⟩ := hdet
  have h1 : entropy μ (fun ω => (X₁ ω, X₂ ω)) = entropy μ X₁ := by
    have h0 := condEntropy_eq_zero_of_det μ X₁ X₂ ⟨f, hf⟩
    rw [condEntropy_eq_entropy_pair_sub, entropy_pair_comm] at h0
    linarith
  have h2 : entropy μ (fun ω => (Y ω, (X₁ ω, X₂ ω))) = entropy μ (fun ω => (Y ω, X₁ ω)) := by
    have hdet' : ∃ g : γ × α → β, ∀ ω, 0 < μ.prob ω → X₂ ω = g (Y ω, X₁ ω) :=
      ⟨fun p => f p.2, fun ω hω => hf ω hω⟩
    have h0 := condEntropy_eq_zero_of_det μ (fun ω => (Y ω, X₁ ω)) X₂ hdet'
    rw [condEntropy_eq_entropy_pair_sub, entropy_pair_comm] at h0
    let e : γ × α × β ≃ (γ × α) × β :=
      { toFun := fun p => ((p.1, p.2.1), p.2.2)
        invFun := fun q => (q.1.1, (q.1.2, q.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hfun : (fun ω => ((Y ω, X₁ ω), X₂ ω)) = e ∘ fun ω => (Y ω, (X₁ ω, X₂ ω)) := rfl
    have heq := entropy_comp_equiv μ (fun ω => (Y ω, (X₁ ω, X₂ ω))) e
    rw [← hfun] at heq
    linarith
  have hcond_eq : condEntropy μ Y X₁ = condEntropy μ Y (fun ω => (X₁ ω, X₂ ω)) := by
    rw [condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub, h1, h2]
  rw [hcond_eq]
  exact condEntropy_pair_right_le μ Y X₁ X₂

/-- **Partition Conditioning Identity:** `H[X | Y, W]` decomposes as the `P_Y`-weighted average
of conditional entropies `H_{μ | Y = v}[X | W]`. -/
theorem condEntropy_pair_partition_eq {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (W : Ω → γ) :
    condEntropy μ X (fun ω => (Y ω, W ω)) = ∑ v : β,
      if hv : 0 < (μ.map Y).prob v then (μ.map Y).prob v * condEntropy (μ.condOn Y v hv) X W
      else 0 := by
  rw [condEntropy_eq_entropy_pair_sub]
  have hleft : entropy μ (fun ω => (X ω, (Y ω, W ω))) - entropy μ Y =
      condEntropy μ (fun ω => (X ω, W ω)) Y := by
    rw [condEntropy_eq_entropy_pair_sub]
    let e : α × β × γ ≃ (α × γ) × β :=
      { toFun := fun p => ((p.1, p.2.2), p.2.1)
        invFun := fun q => (q.1.1, (q.2, q.1.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hfun : (fun ω => ((X ω, W ω), Y ω)) = e ∘ fun ω => (X ω, (Y ω, W ω)) := rfl
    rw [hfun, entropy_comp_equiv]
  have hright : entropy μ (fun ω => (Y ω, W ω)) - entropy μ Y = condEntropy μ W Y := by
    rw [entropy_pair_comm, condEntropy_eq_entropy_pair_sub]
  have hdiff : entropy μ (fun ω => (X ω, (Y ω, W ω))) - entropy μ (fun ω => (Y ω, W ω)) =
      condEntropy μ (fun ω => (X ω, W ω)) Y - condEntropy μ W Y := by linarith
  rw [hdiff, condEntropy_eq_sum_condOn, condEntropy_eq_sum_condOn, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · rw [← mul_sub, condEntropy_eq_entropy_pair_sub]
  · norm_num

/-- Entropy of a Boolean variable `X : Ω → Bool` equals `binEntropy (Pr[X = true])`. -/
theorem entropy_bool_eq_binEntropy {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (X : Ω → Bool) :
    entropy μ X = binEntropy (μ.probEvent (fun ω => X ω = true)) := by
  unfold entropy entropyOf binEntropy
  rw [Fintype.sum_bool]
  have ht : (μ.map X).prob true = μ.probEvent (fun ω => X ω = true) := by
    unfold FinDist.map FinDist.probEvent
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases hX : X ω <;> simp [hX]
  have hf : (μ.map X).prob false = 1 - μ.probEvent (fun ω => X ω = true) := by
    have hsum := (μ.map X).sum_one
    rw [Fintype.sum_bool] at hsum
    linarith [ht]
  rw [ht, hf]

/-- Conditional entropy of a Boolean variable `X : Ω → Bool` given `W : Ω → γ` equals
`∑ w, P_W w * H₂(Pr[X = true | W = w])`. -/
theorem condEntropy_bool_eq_sum {Ω γ : Type*} [Fintype Ω] [Fintype γ] [DecidableEq γ]
    (μ : FinDist Ω) (X : Ω → Bool) (W : Ω → γ) :
    condEntropy μ X W = ∑ w : γ,
      if hw : 0 < (μ.map W).prob w then
        (μ.map W).prob w * binEntropy ((μ.condOn W w hw).probEvent (fun ω => X ω = true))
      else 0 := by
  rw [condEntropy_eq_sum_condOn]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs with hw
  · rw [entropy_bool_eq_binEntropy]
  · rfl

end PNP.LRT22EntropyAndInfoTheoryCore

