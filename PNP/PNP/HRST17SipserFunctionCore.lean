/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced Depth-`d` Read-Once Sipser Trees and Base-Case Incorrelation

This module develops the foundational rational probability calculus, the calibrated depth-`d`
alternating read-once Sipser tree family `Sipser_d`, and base-case average-case incorrelation
theorems underlying the average-case `AC⁰` depth hierarchy theorem of Håstad, Rossman, Servedio,
and Tan (*Journal of the ACM* 64(5):Article 35, 2017, `doi:10.1145/3095799`; preliminary *FOCS
2015*, `doi:10.1109/focs.2015.67`).

## Main Results

1. **Elementary Rational Probability & Product Bounds (`Section 1`):**
   - `bernoulli_one_sub_le`, `one_sub_pow_le_inv_add`, `one_sub_pow_le_two_pow_neg`: pure `ℚ`
     Bernoulli inequalities with zero real analysis or measure theory.
   - `prod_one_add_le_one_add_two_sum`: rational product-to-sum bound
     `∏ (1 + u i) ≤ 1 + 2 * ∑ u i` whenever `∑ u i ≤ 1 / 2`.
   - `abs_le_half_add_sq_div`: rational AM-GM inequality `|x| ≤ δ / 2 + x ^ 2 / (2 * δ)` for
     converting rational variance bounds directly into `L¹` bounds without square roots.
2. **Product Bernoulli Spaces & Block Factorization (`Section 2`):**
   - `bernWeight`, `prodWeight`, `prodProb`, `prodExpect`, `uniformWeight`, `uniformProb`, and
     `uniformAgree` over finite Boolean cubes `Fin n → Bool`.
   - Exact normalization (`sum_prodWeight_eq_one`), block factorization (`prodWeight_block_factor`),
     and exact evaluation probabilities for `AND` and `OR` gates (`prodProb_allTrue`,
     `prodProb_anyTrue`).
3. **Calibrated Depth-`d` Read-Once `Sipser_d` Family (`Section 3`):**
   - `calibratedFanIn`: exact minimal fan-in `w` satisfying `(1 - p) * τ < (1 - p) ^ w ≤ τ`.
   - `hrst17FanIns d m`: explicit calibrated depth-`d` fan-in schedule (`d ≥ 2`, `m ≥ 1`) with
     bottom fan-in `w₁ = 8 * m`, internal layers keeping exact rare-event bias in
     `[2 ^ (-(8 * m + 1)), 2 ^ (-(8 * m))]`, and top layer balanced within `2 ^ (-(8 * m))` of
     `1 / 2`.
   - `sipserEval`, `sipserGateCount`, `sipser_linear_size`, and `hrst17Sipser_balanced`: exact
     linear-size (`≤ N` gates) depth-`d` read-once upper bound and exact uniform balance
     `|uniformProb (hrst17Sipser d m) - 1 / 2| ≤ (1 / 2 : ℚ) ^ (8 * m)`.
4. **Base-Case Incorrelation Theorems (`Section 4`):**
   - `dt_allTrue_agree_le` and `dt_anyTrue_agree_le`: any depth-`t` decision tree on independent
     `Bern(1 - q i)` variables (`q i ≤ qMax`) agrees with `AND` (or `OR`) on at most
     `max P (1 - P) + t * qMax` of inputs.
   - `tribes_vs_depth1_avg_sep`: unconditional `d = 2` vs depth-`1` average-case separation showing
     that no single literal, `AND`, or `OR` gate of any fan-in agrees with balanced `Tribes`
     (`hrst17Sipser 2 m`) on more than `1 / 2 + (8 * m + 2) * (1 / 2) ^ (4 * m)` of uniform inputs.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.HRST17SipserFunctionCore

open Finset

/-! ## Section 1: Elementary Rational Probability & Product Inequalities -/

/-- Rational Bernoulli lower bound: `1 - n * x ≤ (1 - x) ^ n` for `0 ≤ x ≤ 1`. -/
theorem bernoulli_one_sub_le (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℚ) * x ≤ (1 - x) ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := bernoulli_one_sub_le x hx0 hx1 n
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
      have hmul : (1 - (n : ℚ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
        mul_le_mul_of_nonneg_right ih h1x
      have hsq : 0 ≤ (n : ℚ) * x * x := by positivity
      rw [pow_succ]
      push_cast
      nlinarith

/-- Rational Bernoulli lower bound for `1 + x`: `1 + n * x ≤ (1 + x) ^ n` for `0 ≤ x`. -/
theorem bernoulli_one_add_le (x : ℚ) (hx0 : 0 ≤ x) :
    ∀ n : ℕ, 1 + (n : ℚ) * x ≤ (1 + x) ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := bernoulli_one_add_le x hx0 n
      have h1x : 0 ≤ 1 + x := by linarith
      have hmul : (1 + (n : ℚ) * x) * (1 + x) ≤ (1 + x) ^ n * (1 + x) :=
        mul_le_mul_of_nonneg_right ih h1x
      have hsq : 0 ≤ (n : ℚ) * x * x := by positivity
      rw [pow_succ]
      push_cast
      nlinarith

/-- Rational upper bound `(1 - x) ^ n * (1 + n * x) ≤ 1` for `0 ≤ x ≤ 1`. -/
theorem one_sub_pow_mul_one_add_le_one (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1 - x) ^ n * (1 + (n : ℚ) * x) ≤ 1 := by
  have h1 : 0 ≤ (1 - x) ^ n := pow_nonneg (sub_nonneg.mpr hx1) n
  have h2 : 1 + (n : ℚ) * x ≤ (1 + x) ^ n := bernoulli_one_add_le x hx0 n
  have h3 : (1 - x) ^ n * (1 + x) ^ n = (1 - x ^ 2) ^ n := by
    rw [← mul_pow]
    ring_nf
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hle1 : 1 - x ^ 2 ≤ 1 := by linarith
  have hnn : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hpow : (1 - x ^ 2) ^ n ≤ 1 := pow_le_one₀ hnn hle1
  calc (1 - x) ^ n * (1 + (n : ℚ) * x)
      ≤ (1 - x) ^ n * (1 + x) ^ n := mul_le_mul_of_nonneg_left h2 h1
    _ = (1 - x ^ 2) ^ n := h3
    _ ≤ 1 := hpow

/-- Exponential decay over `ℚ`: if `0 ≤ p ≤ 1` and `1 ≤ M * p`, then
`(1 - p) ^ (a * M) ≤ (1 / 2) ^ a`. -/
theorem one_sub_pow_le_two_pow_neg (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a M : ℕ)
    (hMp : 1 ≤ (M : ℚ) * p) :
    (1 - p) ^ (a * M) ≤ (1 / 2 : ℚ) ^ a := by
  have hbase : (1 - p) ^ M ≤ 1 / 2 := by
    have hmul := one_sub_pow_mul_one_add_le_one p hp0 hp1 M
    have hnn : 0 ≤ (1 - p) ^ M := pow_nonneg (sub_nonneg.mpr hp1) M
    nlinarith
  rw [mul_comm, pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hp1) M) hbase a

/-- Helper for the rational product-to-sum bound: `(1 - ∑ u) * ∏ (1 + u) ≤ 1`. -/
theorem one_sub_sum_mul_prod_one_add_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (u : ι → ℚ) (hu : ∀ i ∈ s, 0 ≤ u i) :
    (1 - ∑ i ∈ s, u i) * ∏ i ∈ s, (1 + u i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      have hua : 0 ≤ u a := hu a (Finset.mem_insert_self a t)
      have hut : ∀ i ∈ t, 0 ≤ u i := fun i hi => hu i (Finset.mem_insert_of_mem hi)
      have hih := ih hut
      have hsum_nn : 0 ≤ ∑ i ∈ t, u i := Finset.sum_nonneg hut
      have hprod_nn : 0 ≤ ∏ i ∈ t, (1 + u i) :=
        Finset.prod_nonneg (fun i hi => by linarith [hut i hi])
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hstep : (1 - (u a + ∑ i ∈ t, u i)) * (1 + u a) ≤ 1 - ∑ i ∈ t, u i := by
        nlinarith
      calc (1 - (u a + ∑ i ∈ t, u i)) * ((1 + u a) * ∏ i ∈ t, (1 + u i))
          = ((1 - (u a + ∑ i ∈ t, u i)) * (1 + u a)) * ∏ i ∈ t, (1 + u i) := by ring
        _ ≤ (1 - ∑ i ∈ t, u i) * ∏ i ∈ t, (1 + u i) :=
            mul_le_mul_of_nonneg_right hstep hprod_nn
        _ ≤ 1 := hih

/-- Pure rational product-to-sum upper bound: if `u i ≥ 0` and `∑ u i ≤ 1 / 2`, then
`∏ (1 + u i) ≤ 1 + 2 * ∑ u i`. -/
theorem prod_one_add_le_one_add_two_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (u : ι → ℚ) (hu : ∀ i ∈ s, 0 ≤ u i) (hsum : ∑ i ∈ s, u i ≤ 1 / 2) :
    ∏ i ∈ s, (1 + u i) ≤ 1 + 2 * ∑ i ∈ s, u i := by
  set S := ∑ i ∈ s, u i
  set P := ∏ i ∈ s, (1 + u i)
  have hS0 : 0 ≤ S := Finset.sum_nonneg hu
  have h1S : 0 < 1 - S := by linarith
  have hmain : (1 - S) * P ≤ 1 := one_sub_sum_mul_prod_one_add_le_one s u hu
  have hquad : 1 ≤ (1 - S) * (1 + 2 * S) := by nlinarith
  have hmul : (1 - S) * P ≤ (1 - S) * (1 + 2 * S) := le_trans hmain hquad
  exact le_of_mul_le_mul_left hmul h1S

/-- Rational AM-GM inequality converting squared error to absolute error without square roots:
`|x| ≤ δ / 2 + x ^ 2 / (2 * δ)` for every `δ > 0`. -/
theorem abs_le_half_add_sq_div (x δ : ℚ) (hδ : 0 < δ) :
    |x| ≤ δ / 2 + x ^ 2 / (2 * δ) := by
  have h2δ : 0 < 2 * δ := by linarith
  have hsq : 0 ≤ (|x| - δ) ^ 2 := sq_nonneg _
  have habs_sq : |x| ^ 2 = x ^ 2 := sq_abs x
  rw [div_add_div _ _ (by norm_num : (2 : ℚ) ≠ 0) (ne_of_gt h2δ)]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-! ## Section 2: Finite Product Bernoulli Distributions over `ℚ` -/

/-- Single-bit Bernoulli weight: `q` on `true`, `1 - q` on `false`. -/
def bernWeight (q : ℚ) (b : Bool) : ℚ :=
  if b then q else 1 - q

/-- `bernWeight q b` is non-negative when `0 ≤ q ≤ 1`. -/
theorem bernWeight_nonneg {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) :
    0 ≤ bernWeight q b := by
  cases b <;> simp [bernWeight] <;> linarith

/-- Sum of `bernWeight q b` over `b : Bool` is `1`. -/
@[simp] theorem sum_bernWeight (q : ℚ) : ∑ b : Bool, bernWeight q b = 1 := by
  simp [bernWeight]

/-- Product Bernoulli weight on `Fin n → Bool` with per-coordinate probabilities `qs`. -/
def prodWeight {n : ℕ} (qs : Fin n → ℚ) (x : Fin n → Bool) : ℚ :=
  ∏ i : Fin n, bernWeight (qs i) (x i)

/-- Uniform weight on `Fin n → Bool` (every bit has bias `1 / 2`). -/
def uniformWeight {n : ℕ} (x : Fin n → Bool) : ℚ :=
  prodWeight (fun _ => (1 / 2 : ℚ)) x

/-- `prodWeight` is non-negative whenever all coordinate biases lie in `[0, 1]`. -/
theorem prodWeight_nonneg {n : ℕ} {qs : Fin n → ℚ}
    (hqs : ∀ i, 0 ≤ qs i ∧ qs i ≤ 1) (x : Fin n → Bool) :
    0 ≤ prodWeight qs x :=
  Finset.prod_nonneg (fun i _ => bernWeight_nonneg (hqs i).1 (hqs i).2 (x i))

/-- `uniformWeight` equals `(1 / 2 : ℚ) ^ n` on every input `x`. -/
theorem uniformWeight_eq {n : ℕ} (x : Fin n → Bool) :
    uniformWeight x = (1 / 2 : ℚ) ^ n := by
  unfold uniformWeight prodWeight
  have h : ∀ i : Fin n, bernWeight (1 / 2 : ℚ) (x i) = (1 / 2 : ℚ) := by
    intro i; cases x i <;> norm_num [bernWeight]
  simp_rw [h]
  simp

/-- Exact normalization: the sum of `prodWeight qs x` over all `x : Fin n → Bool` is `1`. -/
@[simp] theorem sum_prodWeight_eq_one {n : ℕ} (qs : Fin n → ℚ) :
    ∑ x : Fin n → Bool, prodWeight qs x = 1 := by
  unfold prodWeight
  rw [← Fintype.prod_sum]
  simp_rw [sum_bernWeight]
  simp

/-- Probability of a Boolean event `f` under product Bernoulli distribution `qs`. -/
def prodProb {n : ℕ} (qs : Fin n → ℚ) (f : (Fin n → Bool) → Bool) : ℚ :=
  ∑ x : Fin n → Bool, if f x then prodWeight qs x else 0

/-- Expectation of a rational random variable `g` under product Bernoulli distribution `qs`. -/
def prodExpect {n : ℕ} (qs : Fin n → ℚ) (g : (Fin n → Bool) → ℚ) : ℚ :=
  ∑ x : Fin n → Bool, prodWeight qs x * g x

/-- Uniform acceptance probability of a Boolean function `f : (Fin n → Bool) → Bool`. -/
def uniformProb {n : ℕ} (f : (Fin n → Bool) → Bool) : ℚ :=
  prodProb (fun _ => (1 / 2 : ℚ)) f

/-- Uniform agreement probability `Pr_{x ~ U_n}[f x = g x]`. -/
def uniformAgree {n : ℕ} (f g : (Fin n → Bool) → Bool) : ℚ :=
  uniformProb (fun x => f x == g x)

/-- `prodProb qs f` is non-negative when biases lie in `[0, 1]`. -/
theorem prodProb_nonneg {n : ℕ} {qs : Fin n → ℚ}
    (hqs : ∀ i, 0 ≤ qs i ∧ qs i ≤ 1) (f : (Fin n → Bool) → Bool) :
    0 ≤ prodProb qs f :=
  Finset.sum_nonneg (fun x _ => by split_ifs <;> [exact prodWeight_nonneg hqs x; exact le_rfl])

/-- `prodProb qs f ≤ 1` when biases lie in `[0, 1]`. -/
theorem prodProb_le_one {n : ℕ} {qs : Fin n → ℚ}
    (hqs : ∀ i, 0 ≤ qs i ∧ qs i ≤ 1) (f : (Fin n → Bool) → Bool) :
    prodProb qs f ≤ 1 := by
  calc prodProb qs f
      ≤ ∑ x : Fin n → Bool, prodWeight qs x := by
        apply Finset.sum_le_sum
        intro x _
        split_ifs
        · exact le_rfl
        · exact prodWeight_nonneg hqs x
    _ = 1 := sum_prodWeight_eq_one qs

/-- Complement identity `prodProb qs (fun x => !f x) = 1 - prodProb qs f`. -/
theorem prodProb_not {n : ℕ} (qs : Fin n → ℚ) (f : (Fin n → Bool) → Bool) :
    prodProb qs (fun x => !(f x)) = 1 - prodProb qs f := by
  have hsum : prodProb qs f + prodProb qs (fun x => !(f x)) = 1 := by
    unfold prodProb
    rw [← Finset.sum_add_distrib]
    have hpoint : ∀ x : Fin n → Bool,
        (if f x = true then prodWeight qs x else 0) +
        (if (!f x) = true then prodWeight qs x else 0) = prodWeight qs x := by
      intro x; cases f x <;> simp
    simp_rw [hpoint]
    exact sum_prodWeight_eq_one qs
  linarith

/-- Monotonicity of `prodProb`: if `f x = true → g x = true`, then `prodProb qs f ≤ prodProb qs g`. -/
theorem prodProb_mono {n : ℕ} {qs : Fin n → ℚ}
    (hqs : ∀ i, 0 ≤ qs i ∧ qs i ≤ 1) {f g : (Fin n → Bool) → Bool}
    (himp : ∀ x, f x = true → g x = true) :
    prodProb qs f ≤ prodProb qs g := by
  unfold prodProb
  apply Finset.sum_le_sum
  intro x _
  cases hf : f x
  · cases hg : g x
    · simp
    · simp [prodWeight_nonneg hqs x]
  · simp [himp x hf]

/-- Union bound for `prodProb`: `prodProb qs (f || g) ≤ prodProb qs f + prodProb qs g`. -/
theorem prodProb_or_le {n : ℕ} {qs : Fin n → ℚ}
    (hqs : ∀ i, 0 ≤ qs i ∧ qs i ≤ 1) (f g : (Fin n → Bool) → Bool) :
    prodProb qs (fun x => f x || g x) ≤ prodProb qs f + prodProb qs g := by
  unfold prodProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have hw := prodWeight_nonneg hqs x
  cases hf : f x <;> cases hg : g x <;> simp [hf, hg, hw]

/-- Triangle inequality for `prodProb` of disagreement:
`prodProb qs (f != h) ≤ prodProb qs (f != g) + prodProb qs (g != h)`. -/
theorem prodProb_disagree_triangle {n : ℕ} {qs : Fin n → ℚ}
    (hqs : ∀ i, 0 ≤ qs i ∧ qs i ≤ 1) (f g h : (Fin n → Bool) → Bool) :
    prodProb qs (fun x => f x != h x) ≤
      prodProb qs (fun x => f x != g x) + prodProb qs (fun x => g x != h x) := by
  calc prodProb qs (fun x => f x != h x)
      ≤ prodProb qs (fun x => (f x != g x) || (g x != h x)) := by
        apply prodProb_mono hqs
        intro x hx
        cases hf : f x <;> cases hg : g x <;> cases hh : h x <;> simp_all
    _ ≤ prodProb qs (fun x => f x != g x) + prodProb qs (fun x => g x != h x) :=
        prodProb_or_le hqs _ _

/-- Agreement shift by approximation: if `f` and `g` disagree with probability `≤ ε`, then
`uniformAgree f h ≤ uniformAgree g h + ε`. -/
theorem uniformAgree_le_of_approx {n : ℕ} {f g h : (Fin n → Bool) → Bool} {ε : ℚ}
    (happrox : uniformProb (fun x => f x != g x) ≤ ε) :
    uniformAgree f h ≤ uniformAgree g h + ε := by
  have hqs : ∀ _ : Fin n, 0 ≤ (1 / 2 : ℚ) ∧ (1 / 2 : ℚ) ≤ 1 := fun _ => by norm_num
  unfold uniformAgree uniformProb at *
  have hsub : prodProb (fun _ => (1 / 2 : ℚ)) (fun x => f x == h x) ≤
      prodProb (fun _ => (1 / 2 : ℚ)) (fun x => (g x == h x) || (f x != g x)) := by
    apply prodProb_mono hqs
    intro x hx
    cases hf : f x <;> cases hg : g x <;> cases hh : h x <;> simp_all
  have hor := prodProb_or_le hqs (fun x => g x == h x) (fun x => f x != g x)
  linarith

/-- Exact probability of the all-`true` conjunction `∀ i, x i = true`. -/
theorem prodProb_allTrue {n : ℕ} (qs : Fin n → ℚ) :
    prodProb qs (fun x => decide (∀ i : Fin n, x i = true)) = ∏ i : Fin n, qs i := by
  unfold prodProb
  rw [Finset.sum_eq_single (fun _ => true)]
  · simp [prodWeight, bernWeight]
  · intro x _ hx
    have hnot : ¬ (∀ i : Fin n, x i = true) := fun hall => hx (funext hall)
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact probability of the all-`false` conjunction `∀ i, x i = false`. -/
theorem prodProb_allFalse {n : ℕ} (qs : Fin n → ℚ) :
    prodProb qs (fun x => decide (∀ i : Fin n, x i = false)) = ∏ i : Fin n, (1 - qs i) := by
  unfold prodProb
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [prodWeight, bernWeight]
  · intro x _ hx
    have hnot : ¬ (∀ i : Fin n, x i = false) := fun hall => hx (funext hall)
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact probability of the disjunction `∃ i, x i = true`. -/
theorem prodProb_anyTrue {n : ℕ} (qs : Fin n → ℚ) :
    prodProb qs (fun x => decide (∃ i : Fin n, x i = true)) = 1 - ∏ i : Fin n, (1 - qs i) := by
  have heq : (fun x : Fin n → Bool => decide (∃ i : Fin n, x i = true)) =
      (fun x => !(decide (∀ i : Fin n, x i = false))) := by
    funext x
    by_cases h : ∃ i : Fin n, x i = true
    · obtain ⟨i, hi⟩ := h
      have hna : ¬ ∀ j : Fin n, x j = false := fun hall => by rw [hall i] at hi; cases hi
      simp [hna, show ∃ i : Fin n, x i = true from ⟨i, hi⟩]
    · have hall : ∀ j : Fin n, x j = false := by
        intro j
        cases hxj : x j
        · rfl
        · exact absurd ⟨j, hxj⟩ h
      simp [h, hall]
  rw [heq, prodProb_not, prodProb_allFalse]

/-- Block index decomposition `Fin (m * k) ≃ Fin m × Fin k` for `0 < k`. -/
def splitIdx {m k : ℕ} (hk : 0 < k) (i : Fin (m * k)) : Fin m × Fin k :=
  (⟨i.1 / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.2 (Nat.mul_comm m k))⟩,
   ⟨i.1 % k, Nat.mod_lt i.1 hk⟩)

/-- Inverse of `splitIdx`: packs `(b, j) : Fin m × Fin k` into `Fin (m * k)`. -/
def joinIdx {m k : ℕ} (b : Fin m) (j : Fin k) : Fin (m * k) :=
  ⟨b.1 * k + j.1, by
    have h1 : b.1 + 1 ≤ m := b.2
    calc b.1 * k + j.1 < b.1 * k + k := Nat.add_lt_add_left j.2 _
      _ = (b.1 + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ m * k := Nat.mul_le_mul_right k h1⟩

/-- Equivalence `Fin (m * k) ≃ Fin m × Fin k` when `0 < k`. -/
def blockIdxEquiv {m k : ℕ} (hk : 0 < k) : Fin (m * k) ≃ Fin m × Fin k where
  toFun := splitIdx hk
  invFun := fun p => joinIdx p.1 p.2
  left_inv := fun i => by
    apply Fin.ext
    simp only [splitIdx, joinIdx]
    rw [Nat.mul_comm, Nat.div_add_mod]
  right_inv := fun ⟨b, j⟩ => by
    apply Prod.ext
    · apply Fin.ext
      simp only [splitIdx, joinIdx]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt j.2, Nat.zero_add]
    · apply Fin.ext
      simp only [splitIdx, joinIdx]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]

/-- Extract block `b : Fin m` of length `k` from a flat input `x : Fin (m * k) → Bool`. -/
def sliceBlock {m k : ℕ} (b : Fin m) (x : Fin (m * k) → Bool) : Fin k → Bool :=
  fun j => x (joinIdx b j)

/-- Equivalence between flat assignments `Fin (m * k) → Bool` and block-indexed assignments
`Fin m → Fin k → Bool` when `0 < k`. -/
def blockFunEquiv {m k : ℕ} (hk : 0 < k) : (Fin (m * k) → Bool) ≃ (Fin m → Fin k → Bool) where
  toFun := fun x b => sliceBlock b x
  invFun := fun f i => f (splitIdx hk i).1 (splitIdx hk i).2
  left_inv := fun x => by
    funext i
    simp only [sliceBlock]
    exact congrArg x ((blockIdxEquiv hk).left_inv i)
  right_inv := fun f => by
    funext b j
    simp only [sliceBlock]
    have h := (blockIdxEquiv hk).right_inv (b, j)
    change splitIdx hk (joinIdx b j) = (b, j) at h
    rw [h]

/-- Exact factorization of `prodWeight` across blocks `Fin m × Fin k`. -/
theorem prodWeight_block_factor {m k : ℕ} (hk : 0 < k) (qs : Fin (m * k) → ℚ)
    (x : Fin (m * k) → Bool) :
    prodWeight qs x = ∏ b : Fin m, prodWeight (fun j => qs (joinIdx b j)) (sliceBlock b x) := by
  unfold prodWeight sliceBlock
  rw [Fintype.prod_equiv (blockIdxEquiv hk) _ (fun p => bernWeight (qs (joinIdx p.1 p.2))
    (x (joinIdx p.1 p.2)))]
  · rw [Fintype.prod_prod_type]
  · intro i
    have h := (blockIdxEquiv hk).left_inv i
    change joinIdx (splitIdx hk i).1 (splitIdx hk i).2 = i at h
    simp [blockIdxEquiv, h]

/-- Exact factorization of `prodProb` for a conjunction of block-disjoint Boolean functions. -/
theorem prodProb_block_all {m k : ℕ} (hk : 0 < k) (qs : Fin (m * k) → ℚ)
    (fs : Fin m → (Fin k → Bool) → Bool) :
    prodProb qs (fun x => decide (∀ b : Fin m, fs b (sliceBlock b x) = true)) =
      ∏ b : Fin m, prodProb (fun j => qs (joinIdx b j)) (fs b) := by
  unfold prodProb
  have hrew : ∀ x : Fin (m * k) → Bool,
      (if decide (∀ b : Fin m, fs b (sliceBlock b x) = true) = true then prodWeight qs x else 0) =
      ∏ b : Fin m, (if fs b (sliceBlock b x) = true then
        prodWeight (fun j => qs (joinIdx b j)) (sliceBlock b x) else 0) := by
    intro x
    by_cases h : ∀ b : Fin m, fs b (sliceBlock b x) = true
    · have hdec : decide (∀ b : Fin m, fs b (sliceBlock b x) = true) = true := decide_eq_true h
      rw [hdec]
      simp only [↓reduceIte, h]
      exact prodWeight_block_factor hk qs x
    · have hdec : decide (∀ b : Fin m, fs b (sliceBlock b x) = true) = false := decide_eq_false h
      rw [hdec]
      simp only [Bool.false_eq_true, ↓reduceIte]
      push Not at h
      obtain ⟨b₀, hb₀⟩ := h
      have hfb : fs b₀ (sliceBlock b₀ x) = false := Bool.eq_false_iff.mpr hb₀
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ b₀)
      simp [hfb]
  simp_rw [hrew]
  rw [Fintype.sum_equiv (blockFunEquiv hk) _ (fun f =>
    ∏ b : Fin m, if fs b (f b) = true then prodWeight (fun j => qs (joinIdx b j)) (f b) else 0)]
  · rw [Fintype.prod_sum]
  · intro x; rfl

/-- Exact factorization of `prodProb` for a disjunction of block-disjoint Boolean functions. -/
theorem prodProb_block_any {m k : ℕ} (hk : 0 < k) (qs : Fin (m * k) → ℚ)
    (fs : Fin m → (Fin k → Bool) → Bool) :
    prodProb qs (fun x => decide (∃ b : Fin m, fs b (sliceBlock b x) = true)) =
      1 - ∏ b : Fin m, (1 - prodProb (fun j => qs (joinIdx b j)) (fs b)) := by
  have heq : (fun x : Fin (m * k) → Bool => decide (∃ b : Fin m, fs b (sliceBlock b x) = true)) =
      (fun x => !(decide (∀ b : Fin m, (!(fs b (sliceBlock b x))) = true))) := by
    funext x
    by_cases h : ∃ b : Fin m, fs b (sliceBlock b x) = true
    · obtain ⟨b, hb⟩ := h
      have hna : ¬ ∀ b' : Fin m, (!(fs b' (sliceBlock b' x))) = true := fun hall => by
        have := hall b; rw [hb] at this; cases this
      rw [decide_eq_true (show ∃ b : Fin m, fs b (sliceBlock b x) = true from ⟨b, hb⟩),
        decide_eq_false hna]
      rfl
    · have hall : ∀ b' : Fin m, (!(fs b' (sliceBlock b' x))) = true := by
        intro b'
        cases hfb : fs b' (sliceBlock b' x)
        · rfl
        · exact absurd ⟨b', hfb⟩ h
      rw [decide_eq_false h, decide_eq_true hall]
      rfl
  rw [heq, prodProb_not]
  have hall := prodProb_block_all hk qs (fun b y => !(fs b y))
  rw [hall]
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  exact prodProb_not _ _

/-- Rational AM-GM bound on `prodExpect qs (fun x => |g x|)` from the second moment
`prodExpect qs (fun x => (g x) ^ 2)`. -/
theorem prodExpect_abs_le {n : ℕ} {qs : Fin n → ℚ}
    (hqs : ∀ i, 0 ≤ qs i ∧ qs i ≤ 1) (g : (Fin n → Bool) → ℚ) {δ : ℚ} (hδ : 0 < δ) :
    prodExpect qs (fun x => |g x|) ≤ δ / 2 + prodExpect qs (fun x => (g x) ^ 2) / (2 * δ) := by
  unfold prodExpect
  have hle : ∑ x : Fin n → Bool, prodWeight qs x * |g x| ≤
      ∑ x : Fin n → Bool, prodWeight qs x * (δ / 2 + (g x) ^ 2 / (2 * δ)) := by
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (abs_le_half_add_sq_div (g x) δ hδ) (prodWeight_nonneg hqs x)
  calc ∑ x : Fin n → Bool, prodWeight qs x * |g x|
      ≤ ∑ x : Fin n → Bool, prodWeight qs x * (δ / 2 + (g x) ^ 2 / (2 * δ)) := hle
    _ = ∑ x : Fin n → Bool, (prodWeight qs x * (δ / 2) +
          prodWeight qs x * (g x) ^ 2 / (2 * δ)) := by
        apply Finset.sum_congr rfl; intro x _; ring
    _ = (∑ x : Fin n → Bool, prodWeight qs x) * (δ / 2) +
        (∑ x : Fin n → Bool, prodWeight qs x * (g x) ^ 2) / (2 * δ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    _ = δ / 2 + (∑ x : Fin n → Bool, prodWeight qs x * (g x) ^ 2) / (2 * δ) := by
        rw [sum_prodWeight_eq_one, one_mul]

/-! ## Section 3: Calibrated Fan-Ins and the Alternating Read-Once `Sipser_d` Family -/

/-- Helper: casting a `Fin` index along an equality of bounds preserves `.val`. -/
theorem val_cast_fin {a b : ℕ} (h : a = b) (x : Fin a) : (cast (congrArg Fin h) x).1 = x.1 := by
  subst h; rfl

/-- Existence of a natural fan-in `w` satisfying `(1 - p) ^ w ≤ τ` for `0 < p ≤ 1` and `0 < τ`. -/
theorem exists_one_sub_pow_le {p τ : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hτ : 0 < τ) :
    ∃ w : ℕ, (1 - p) ^ w ≤ τ := by
  let q : ℚ := 1 / (p * τ)
  let w : ℕ := q.num.natAbs + 1
  have hw : q < (w : ℚ) := by
    have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hden_ge : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.den_pos
    have hnum_le : (q.num : ℚ) ≤ (q.num.natAbs : ℚ) := by
      have hz : (q.num : ℚ) ≤ ((q.num.natAbs : ℤ) : ℚ) := Int.cast_le.mpr Int.le_natAbs
      simpa using hz
    have hdiv_le : (q.num : ℚ) / (q.den : ℚ) ≤ (q.num.natAbs : ℚ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℚ) < (q.den : ℚ))]
      have hnn : (0 : ℚ) ≤ (q.num.natAbs : ℚ) := Nat.cast_nonneg _
      nlinarith
    have hw_cast : (w : ℚ) = (q.num.natAbs : ℚ) + 1 := by simp [w]
    linarith
  refine ⟨w, ?_⟩
  have h1 := one_sub_pow_mul_one_add_le_one p (le_of_lt hp0) hp1 w
  have hpos : 0 < 1 + (w : ℚ) * p := by positivity
  have hinv : 1 ≤ τ * (1 + (w : ℚ) * p) := by
    have hpt : 0 < p * τ := mul_pos hp0 hτ
    have hgt : 1 < (w : ℚ) * (p * τ) := by
      dsimp only [q] at hw
      rwa [div_lt_iff₀ hpt] at hw
    nlinarith
  have hmul : (1 - p) ^ w * (1 + (w : ℚ) * p) ≤ τ * (1 + (w : ℚ) * p) :=
    le_trans h1 hinv
  exact le_of_mul_le_mul_right hmul hpos

/-- Minimal calibrated fan-in `w` such that `(1 - p) ^ w ≤ τ` (choice-free via `Nat.find`). -/
def calibratedFanIn (p τ : ℚ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hτ : 0 < τ) : ℕ :=
  Nat.find (exists_one_sub_pow_le hp0 hp1 hτ)

/-- Upper bound: `(1 - p) ^ (calibratedFanIn p τ ...) ≤ τ`. -/
theorem calibratedFanIn_le (p τ : ℚ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hτ : 0 < τ) :
    (1 - p) ^ calibratedFanIn p τ hp0 hp1 hτ ≤ τ :=
  Nat.find_spec (exists_one_sub_pow_le hp0 hp1 hτ)

/-- Minimal-fan-in positivity: when `τ < 1`, `calibratedFanIn p τ ... ≥ 1`. -/
theorem calibratedFanIn_pos (p τ : ℚ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hτ : 0 < τ) (hτ1 : τ < 1) :
    1 ≤ calibratedFanIn p τ hp0 hp1 hτ := by
  by_contra h
  have hz : calibratedFanIn p τ hp0 hp1 hτ = 0 := by omega
  have hspec := calibratedFanIn_le p τ hp0 hp1 hτ
  rw [hz, pow_zero] at hspec
  linarith

/-- Sharp lower bound: `(1 - p) * τ < (1 - p) ^ (calibratedFanIn p τ ...)` when `p < 1` and
`τ < 1`. -/
theorem calibratedFanIn_gt_mul (p τ : ℚ) (hp0 : 0 < p) (hp1 : p < 1) (hτ : 0 < τ) (hτ1 : τ < 1) :
    (1 - p) * τ < (1 - p) ^ calibratedFanIn p τ hp0 (le_of_lt hp1) hτ := by
  have hpos := calibratedFanIn_pos p τ hp0 (le_of_lt hp1) hτ hτ1
  set w := calibratedFanIn p τ hp0 (le_of_lt hp1) hτ
  have hlt : w - 1 < w := by omega
  have hnot : ¬ (1 - p) ^ (w - 1) ≤ τ :=
    Nat.find_min (exists_one_sub_pow_le hp0 (le_of_lt hp1) hτ) hlt
  have hgt : τ < (1 - p) ^ (w - 1) := lt_of_not_ge hnot
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hpow : (1 - p) ^ w = (1 - p) * (1 - p) ^ (w - 1) := by
    conv_lhs => rw [show w = (w - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hpow]
  exact mul_lt_mul_of_pos_left hgt h1p_pos

/-- Upper bound on `calibratedFanIn`: if `1 ≤ M * p` and `(1 / 2) ^ a ≤ τ`, then
`calibratedFanIn p τ ≤ a * M`. -/
theorem calibratedFanIn_le_mul (p τ : ℚ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hτ : 0 < τ)
    (a M : ℕ) (hMp : 1 ≤ (M : ℚ) * p) (ha : (1 / 2 : ℚ) ^ a ≤ τ) :
    calibratedFanIn p τ hp0 hp1 hτ ≤ a * M :=
  Nat.find_min' (exists_one_sub_pow_le hp0 hp1 hτ)
    (le_trans (one_sub_pow_le_two_pow_neg p (le_of_lt hp0) hp1 a M hMp) ha)

/-- Number of leaves of a homogeneous layered read-once tree with top-to-bottom fan-in list `ws`. -/
def leafCount : List ℕ → ℕ
  | [] => 1
  | w :: rest => w * leafCount rest

/-- `leafCount` is positive whenever every fan-in in `ws` is positive. -/
theorem leafCount_pos : ∀ ws : List ℕ, (∀ w ∈ ws, 0 < w) → 0 < leafCount ws
  | [], _ => Nat.zero_lt_one
  | w :: rest, h => by
      simp only [leafCount]
      exact Nat.mul_pos (h w List.mem_cons_self)
        (leafCount_pos rest (fun u hu => h u (List.mem_cons_of_mem _ hu)))

/-- `leafCount` distributes multiplicatively over list append. -/
theorem leafCount_append : ∀ ws₁ ws₂ : List ℕ,
    leafCount (ws₁ ++ ws₂) = leafCount ws₁ * leafCount ws₂
  | [], ws₂ => by simp [leafCount]
  | w :: rest, ws₂ => by simp [leafCount, leafCount_append rest ws₂, Nat.mul_assoc]

/-- `leafCount` of `ws ++ [w₁]` equals `leafCount ws * w₁`. -/
theorem leafCount_append_singleton (ws : List ℕ) (w₁ : ℕ) :
    leafCount (ws ++ [w₁]) = leafCount ws * w₁ := by
  rw [leafCount_append, leafCount, leafCount, Nat.mul_one]

/-- Number of internal gates in a read-once layered tree with top-to-bottom fan-ins `ws`. -/
def sipserGateCount : List ℕ → ℕ
  | [] => 0
  | w :: rest => 1 + w * sipserGateCount rest

/-- Linear-size gate upper bound: if every fan-in in `ws` is at least `2`, then
`sipserGateCount ws ≤ leafCount ws`. -/
theorem sipserGateCount_le_leafCount :
    ∀ ws : List ℕ, (∀ w ∈ ws, 2 ≤ w) → sipserGateCount ws ≤ leafCount ws
  | [], _ => Nat.zero_le 1
  | w :: rest, h => by
      have hw : 2 ≤ w := h w List.mem_cons_self
      simp only [sipserGateCount, leafCount]
      cases rest with
      | nil => simp only [sipserGateCount, leafCount, Nat.mul_zero, Nat.add_zero, Nat.mul_one]; omega
      | cons w' rest' =>
          have hstrict : sipserGateCount (w' :: rest') + 1 ≤ leafCount (w' :: rest') := by
            have aux : ∀ zs : List ℕ, zs ≠ [] → (∀ u ∈ zs, 2 ≤ u) →
                sipserGateCount zs + 1 ≤ leafCount zs := by
              intro zs
              induction zs with
              | nil => intro hne; exact absurd rfl hne
              | cons z zs ih =>
                  intro _ hz
                  have hz2 : 2 ≤ z := hz z List.mem_cons_self
                  cases zs with
                  | nil =>
                      simp only [sipserGateCount, leafCount, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
                      omega
                  | cons z' zs' =>
                      have ih' := ih (by simp) (fun u hu => hz u (List.mem_cons_of_mem _ hu))
                      simp only [sipserGateCount, leafCount]
                      have h1 : z * (sipserGateCount (z' :: zs') + 1) ≤ z * leafCount (z' :: zs') :=
                        Nat.mul_le_mul_left z ih'
                      rw [Nat.mul_add, Nat.mul_one] at h1
                      have h2 : 1 + z * sipserGateCount (z' :: zs') + 1 ≤
                          z * sipserGateCount (z' :: zs') + z := by omega
                      exact Nat.le_trans h2 h1
            exact aux (w' :: rest') (by simp) (fun u hu => h u (List.mem_cons_of_mem _ hu))
          have h1 : w * (sipserGateCount (w' :: rest') + 1) ≤ w * leafCount (w' :: rest') :=
            Nat.mul_le_mul_left w hstrict
          rw [Nat.mul_add, Nat.mul_one] at h1
          omega

/-- Evaluate an alternating read-once `Sipser` tree with top gate polarity `topIsOr` (`true` = `OR`,
`false` = `AND`) and top-to-bottom fan-in list `ws` on input `x : Fin (leafCount ws) → Bool`. -/
def sipserEval (topIsOr : Bool) : (ws : List ℕ) → (Fin (leafCount ws) → Bool) → Bool
  | [], x => x ⟨0, Nat.zero_lt_one⟩
  | w :: rest, x =>
      if topIsOr then
        decide (∃ i : Fin w, sipserEval false rest (sliceBlock i x) = true)
      else
        decide (∀ i : Fin w, sipserEval true rest (sliceBlock i x) = true)

/-- Exact closed-form recursive acceptance probability of `sipserEval topIsOr ws` under i.i.d.
`Bern(q)` leaf inputs. -/
def sipserProb (topIsOr : Bool) : List ℕ → ℚ → ℚ
  | [], q => q
  | w :: rest, q =>
      if topIsOr then
        1 - (1 - sipserProb false rest q) ^ w
      else
        (sipserProb true rest q) ^ w

/-- Exact acceptance probability theorem: under i.i.d. `Bern(q)` inputs, `sipserEval topIsOr ws`
accepts with exact rational probability `sipserProb topIsOr ws q`. -/
theorem prodProb_sipserEval :
    ∀ (ws : List ℕ) (topIsOr : Bool) (q : ℚ),
      (∀ w ∈ ws, 0 < w) →
      prodProb (fun _ => q) (sipserEval topIsOr ws) = sipserProb topIsOr ws q
  | [], topIsOr, q, _ => by
      simp only [sipserEval, sipserProb, prodProb, leafCount]
      rw [Finset.sum_eq_single (fun _ => true)]
      · simp [prodWeight, bernWeight]
      · intro x _ hx
        have h0 : x ⟨0, Nat.zero_lt_one⟩ = false := by
          cases hx0 : x ⟨0, Nat.zero_lt_one⟩
          · rfl
          · exfalso; apply hx; funext i
            have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
            rw [hi]; exact hx0
        have hz : (0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := rfl
        rw [← hz] at h0
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
  | w :: rest, topIsOr, q, hpos => by
      have hrest_pos : 0 < leafCount rest :=
        leafCount_pos rest (fun u hu => hpos u (List.mem_cons_of_mem _ hu))
      have hrest : ∀ u ∈ rest, 0 < u := fun u hu => hpos u (List.mem_cons_of_mem _ hu)
      cases topIsOr with
      | true =>
          change prodProb (fun _ : Fin (w * leafCount rest) => q)
            (fun x => decide (∃ i : Fin w, sipserEval false rest (sliceBlock i x) = true)) =
            1 - (1 - sipserProb false rest q) ^ w
          rw [prodProb_block_any hrest_pos (fun _ => q) (fun _ y => sipserEval false rest y)]
          have hih := prodProb_sipserEval rest false q hrest
          simp_rw [hih]
          simp
      | false =>
          change prodProb (fun _ : Fin (w * leafCount rest) => q)
            (fun x => decide (∀ i : Fin w, sipserEval true rest (sliceBlock i x) = true)) =
            (sipserProb true rest q) ^ w
          rw [prodProb_block_all hrest_pos (fun _ => q) (fun _ y => sipserEval true rest y)]
          have hih := prodProb_sipserEval rest true q hrest
          simp_rw [hih]
          simp

/-- Exact self-reduction when peeling off the bottom layer `w₁` of a `Sipser` tree:
evaluating `sipserEval topIsOr (ws ++ [w₁])` equals evaluating `sipserEval topIsOr ws` on the
blockwise bottom-gate outputs. -/
theorem sipserEval_append_singleton (w₁ : ℕ) (hw₁ : 0 < w₁) :
    ∀ (ws : List ℕ) (topIsOr : Bool) (x : Fin (leafCount (ws ++ [w₁])) → Bool),
      sipserEval topIsOr (ws ++ [w₁]) x =
        sipserEval topIsOr ws (fun b =>
          let bottomIsOr := if ws.length % 2 = 0 then topIsOr else !topIsOr
          if bottomIsOr then
            decide (∃ j : Fin w₁, x (cast (congrArg Fin (leafCount_append_singleton ws w₁).symm)
              (joinIdx b j)) = true)
          else
            decide (∀ j : Fin w₁, x (cast (congrArg Fin (leafCount_append_singleton ws w₁).symm)
              (joinIdx b j)) = true))
  | [], topIsOr, x => by
      have hidx : ∀ i : Fin w₁,
          sliceBlock i x ⟨0, Nat.zero_lt_one⟩ =
          x (cast (congrArg Fin (leafCount_append_singleton [] w₁).symm)
            (joinIdx ⟨0, Nat.zero_lt_one⟩ i)) := by
        intro i
        unfold sliceBlock
        congr 1
        apply Fin.ext
        rw [val_cast_fin (leafCount_append_singleton [] w₁).symm]
        simp only [joinIdx, leafCount, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      cases topIsOr with
      | true =>
          simp only [List.nil_append, List.length_nil, Nat.zero_mod, ↓reduceIte, sipserEval]
          simp_rw [hidx]
      | false =>
          simp only [List.nil_append, List.length_nil, Nat.zero_mod, ↓reduceIte, sipserEval,
            Bool.false_eq_true]
          simp_rw [hidx]
  | w :: rest, topIsOr, x => by
      have hbot_eq : ∀ b : Bool,
          (if (w :: rest).length % 2 = 0 then b else !b) =
          (if rest.length % 2 = 0 then !b else b) := by
        intro b
        by_cases hr : rest.length % 2 = 0
        · have hne : (w :: rest).length % 2 ≠ 0 := by simp [List.length_cons]; omega
          simp only [hne, hr, ↓reduceIte]
        · have heq : (w :: rest).length % 2 = 0 := by simp [List.length_cons]; omega
          simp only [heq, hr, ↓reduceIte]
      have hcast : ∀ (i : Fin w) (b : Fin (leafCount rest)) (j : Fin w₁),
          sliceBlock i x (cast (congrArg Fin (leafCount_append_singleton rest w₁).symm)
            (joinIdx b j)) =
          x (cast (congrArg Fin (leafCount_append_singleton (w :: rest) w₁).symm)
            (joinIdx (joinIdx i b) j)) := by
        intro i b j
        unfold sliceBlock
        congr 1
        apply Fin.ext
        rw [val_cast_fin (leafCount_append_singleton (w :: rest) w₁).symm]
        simp only [joinIdx]
        rw [val_cast_fin (leafCount_append_singleton rest w₁).symm]
        have happ : rest.append [w₁] = rest ++ [w₁] := rfl
        rw [happ, leafCount_append_singleton]
        simp only [joinIdx, leafCount]
        ring
      cases topIsOr with
      | true =>
          simp only [List.cons_append, sipserEval, ↓reduceIte]
          congr 1; apply propext
          constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩
          · rw [sipserEval_append_singleton w₁ hw₁ rest false (sliceBlock i x)] at hi
            convert hi using 2
            funext b
            rw [hbot_eq true]
            simp_rw [hcast i b]
            rfl
          · rw [sipserEval_append_singleton w₁ hw₁ rest false (sliceBlock i x)]
            convert hi using 2
            funext b
            rw [hbot_eq true]
            simp_rw [hcast i b]
            rfl
      | false =>
          simp only [List.cons_append, sipserEval, Bool.false_eq_true, ↓reduceIte]
          congr 1; apply propext
          constructor <;> intro h i
          · have hi := h i
            rw [sipserEval_append_singleton w₁ hw₁ rest true (sliceBlock i x)] at hi
            convert hi using 2
            funext b
            rw [hbot_eq false]
            simp_rw [hcast i b]
            rfl
          · have hi := h i
            rw [sipserEval_append_singleton w₁ hw₁ rest true (sliceBlock i x)]
            convert hi using 2
            funext b
            rw [hbot_eq false]
            simp_rw [hcast i b]
            rfl

/-! ### Calibrated HRST17 Fan-In Schedule for Arbitrary Depth `d ≥ 2` -/

/-- Nominal target rare-event probability `2 ^ (-(8 * m))` for scale parameter `m ≥ 1`. -/
def targetBias (m : ℕ) : ℚ := (1 / 2 : ℚ) ^ (8 * m)

/-- `targetBias m` is strictly positive. -/
theorem targetBias_pos (m : ℕ) : 0 < targetBias m := by
  unfold targetBias; positivity

/-- For `m ≥ 1`, `targetBias m ≤ 1 / 256`. -/
theorem targetBias_le_inv256 {m : ℕ} (hm : 1 ≤ m) : targetBias m ≤ 1 / 256 := by
  unfold targetBias
  have h8 : 8 ≤ 8 * m := by omega
  calc (1 / 2 : ℚ) ^ (8 * m) ≤ (1 / 2 : ℚ) ^ 8 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h8
    _ = 1 / 256 := by norm_num

/-- Auxiliary bottom-up builder producing `(ws, p_rare)` for `k` internal layers above the bottom
`AND_{8 * m}` layer, maintaining `ws.length = k + 1` and
`targetBias m / 2 < p_rare ≤ targetBias m`. -/
def buildInternalLayers (m : ℕ) (hm : 1 ≤ m) :
    (k : ℕ) → { res : List ℕ × ℚ //
      res.1.length = k + 1 ∧ 0 < res.2 ∧ res.2 ≤ targetBias m ∧
        targetBias m / 2 < res.2 ∧ ∀ w ∈ res.1, 2 ≤ w ∧ w ≤ 16 * m * 2 ^ (8 * m) }
  | 0 =>
      ⟨([8 * m], targetBias m), ⟨rfl, targetBias_pos m, le_rfl, by
        have h := targetBias_pos m; linarith, by
        intro w hw
        simp only [List.mem_singleton] at hw
        subst hw
        refine ⟨by omega, ?_⟩
        have hpow : 1 ≤ 2 ^ (8 * m) := Nat.one_le_two_pow
        have h1 : 8 * m ≤ 16 * m := by omega
        exact Nat.le_trans h1 (Nat.le_mul_of_pos_right (16 * m) hpow)⟩⟩
  | k + 1 =>
      let prev := buildInternalLayers m hm k
      have hlen : prev.1.1.length = k + 1 := prev.2.1
      have hp0 : 0 < prev.1.2 := prev.2.2.1
      have hple : prev.1.2 ≤ targetBias m := prev.2.2.2.1
      have hpgt : targetBias m / 2 < prev.1.2 := prev.2.2.2.2.1
      have hp_lt1 : prev.1.2 < 1 := lt_of_le_of_lt hple (lt_of_le_of_lt (targetBias_le_inv256 hm) (by norm_num))
      have hp1 : prev.1.2 ≤ 1 := le_of_lt hp_lt1
      have hτ0 : 0 < targetBias m := targetBias_pos m
      have hτ1 : targetBias m < 1 := lt_of_le_of_lt (targetBias_le_inv256 hm) (by norm_num)
      let w := calibratedFanIn prev.1.2 (targetBias m) hp0 hp1 hτ0
      have hw_le : (1 - prev.1.2) ^ w ≤ targetBias m := calibratedFanIn_le _ _ _ _ _
      have hw_gt : (1 - prev.1.2) * targetBias m < (1 - prev.1.2) ^ w :=
        calibratedFanIn_gt_mul _ _ hp0 hp_lt1 hτ0 hτ1
      have hw_ge2 : 2 ≤ w := by
        by_contra hlt
        have hle1 : w ≤ 1 := by omega
        have h1m : 1 - prev.1.2 ≤ (1 - prev.1.2) ^ w := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hw0 | hw1
          · rw [hw0, pow_zero]; linarith
          · rw [hw1, pow_one]
        have h256 := targetBias_le_inv256 hm
        linarith
      have hw_ub : w ≤ 16 * m * 2 ^ (8 * m) := by
        have hMp : 1 ≤ ((2 * 2 ^ (8 * m) : ℕ) : ℚ) * prev.1.2 := by
          have hmul : ((2 * 2 ^ (8 * m) : ℕ) : ℚ) * (targetBias m / 2) = 1 := by
            unfold targetBias
            have hne : ((2 : ℚ) ^ (8 * m)) ≠ 0 := by positivity
            rw [one_div, inv_pow]
            push_cast
            field_simp [hne]
          nlinarith
        have hle := calibratedFanIn_le_mul prev.1.2 (targetBias m) hp0 hp1 hτ0
          (8 * m) (2 * 2 ^ (8 * m)) hMp le_rfl
        calc w ≤ 8 * m * (2 * 2 ^ (8 * m)) := hle
          _ = 16 * m * 2 ^ (8 * m) := by ring
      ⟨(w :: prev.1.1, (1 - prev.1.2) ^ w), ⟨by simp [hlen], by
        have h1p : 0 < 1 - prev.1.2 := by linarith
        exact pow_pos h1p w, hw_le, by
        have htb : 0 < targetBias m := targetBias_pos m
        have h256 := targetBias_le_inv256 hm
        have h1 : targetBias m / 2 ≤ (1 - prev.1.2) * targetBias m := by nlinarith
        linarith, by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact ⟨hw_ge2, hw_ub⟩
        · exact prev.2.2.2.2.2 u hu'⟩⟩

/-- Length of `buildInternalLayers m hm k` is `k + 1`. -/
theorem buildInternalLayers_length (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    (buildInternalLayers m hm k).1.1.length = k + 1 :=
  (buildInternalLayers m hm k).2.1

/-- Rare-event invariant for `buildInternalLayers m hm k`:
`targetBias m / 2 < p_rare ≤ targetBias m`, and every fan-in lies in `[2, 16 * m * 2 ^ (8 * m)]`. -/
theorem buildInternalLayers_inv (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    let res := (buildInternalLayers m hm k).1
    0 < res.2 ∧ res.2 ≤ targetBias m ∧ targetBias m / 2 < res.2 ∧
      ∀ w ∈ res.1, 2 ≤ w ∧ w ≤ 16 * m * 2 ^ (8 * m) :=
  (buildInternalLayers m hm k).2.2

/-- Top-level polarity of `hrst17Sipser d m`: `true` (`OR`) for even `d`, `false` (`AND`) for odd `d`,
so that the bottom layer (level `1`) is always `AND_{8 * m}`. -/
def hrst17TopIsOr (d : ℕ) : Bool := decide (d % 2 = 0)

/-- Exact rare-event probability equals `sipserProb` (for odd depth `AND` top) or `1 - sipserProb`
(for even depth `OR` top) on `buildInternalLayers`. -/
theorem buildInternalLayers_prob_eq (m : ℕ) (hm : 1 ≤ m) :
    ∀ k : ℕ,
      let ws := (buildInternalLayers m hm k).1.1
      let p := (buildInternalLayers m hm k).1.2
      (if (k + 1) % 2 = 0 then 1 - sipserProb true ws (1 / 2) else sipserProb false ws (1 / 2)) = p
  | 0 => by
      simp only [buildInternalLayers, sipserProb, targetBias, Bool.false_eq_true, ↓reduceIte]
      norm_num
  | k + 1 => by
      have ih := buildInternalLayers_prob_eq m hm k
      dsimp only at ih
      dsimp only [buildInternalLayers]
      by_cases hk : (k + 1) % 2 = 0
      · have hk' : (k + 1 + 1) % 2 ≠ 0 := by omega
        simp only [hk, ↓reduceIte] at ih
        simp only [hk', ↓reduceIte, sipserProb, Bool.false_eq_true]
        have h1 : sipserProb true (buildInternalLayers m hm k).1.1 (1 / 2) =
            1 - (buildInternalLayers m hm k).1.2 := by linarith
        rw [h1]
      · have hk' : (k + 1 + 1) % 2 = 0 := by omega
        simp only [hk, ↓reduceIte] at ih
        simp only [hk', ↓reduceIte, sipserProb]
        rw [ih]
        ring

/-- Full calibrated top-to-bottom fan-in list `hrst17FanIns d m` for depth `d ≥ 2` and scale `m ≥ 1`:
`d - 1` internal layers with rare-event probability `≈ 2 ^ (-(8 * m))`, topped by a balanced gate
calibrated to `1 / 2`. -/
def hrst17FanIns (d m : ℕ) (_hd : 2 ≤ d) (hm : 1 ≤ m) : List ℕ :=
  let inner := (buildInternalLayers m hm (d - 2)).1
  have hinv := buildInternalLayers_inv m hm (d - 2)
  have hp0 : 0 < inner.2 := hinv.1
  have hp1 : inner.2 ≤ 1 := le_trans hinv.2.1 (le_trans (targetBias_le_inv256 hm) (by norm_num))
  let wTop := calibratedFanIn inner.2 (1 / 2) hp0 hp1 (by norm_num)
  wTop :: inner.1

/-- `hrst17FanIns d m hd hm` has exact length `d`. -/
theorem hrst17FanIns_length (d m : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m) :
    (hrst17FanIns d m hd hm).length = d := by
  unfold hrst17FanIns
  simp only [List.length_cons]
  rw [buildInternalLayers_length m hm (d - 2)]
  omega

/-- Every fan-in in `hrst17FanIns d m hd hm` is at least `2` and at most `16 * m * 2 ^ (8 * m)`. -/
theorem hrst17FanIns_bounds (d m : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m) :
    ∀ w ∈ hrst17FanIns d m hd hm, 2 ≤ w ∧ w ≤ 16 * m * 2 ^ (8 * m) := by
  unfold hrst17FanIns
  intro w hw
  have hinv := buildInternalLayers_inv m hm (d - 2)
  rcases List.mem_cons.mp hw with rfl | hw'
  · set p := (buildInternalLayers m hm (d - 2)).1.2
    have hp0 : 0 < p := hinv.1
    have hp1 : p ≤ 1 := le_trans hinv.2.1 (le_trans (targetBias_le_inv256 hm) (by norm_num))
    set wTop := calibratedFanIn p (1 / 2) hp0 hp1 (by norm_num)
    have hge2 : 2 ≤ wTop := by
      by_contra hlt
      have hle1 : wTop ≤ 1 := by omega
      have hspec : (1 - p) ^ wTop ≤ 1 / 2 := calibratedFanIn_le p (1 / 2) hp0 hp1 (by norm_num)
      have h1m : 1 - p ≤ (1 - p) ^ wTop := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hw0 | hw1
        · rw [hw0, pow_zero]; linarith
        · rw [hw1, pow_one]
      linarith [hinv.2.1, targetBias_le_inv256 hm]
    have hub : wTop ≤ 2 * 2 ^ (8 * m) := by
      have hMp : 1 ≤ ((2 * 2 ^ (8 * m) : ℕ) : ℚ) * p := by
        have hgt : targetBias m / 2 < p := hinv.2.2.1
        have hmul : ((2 * 2 ^ (8 * m) : ℕ) : ℚ) * (targetBias m / 2) = 1 := by
          unfold targetBias
          have hne : ((2 : ℚ) ^ (8 * m)) ≠ 0 := by positivity
          rw [one_div, inv_pow]
          push_cast
          field_simp [hne]
        nlinarith
      have hle := calibratedFanIn_le_mul p (1 / 2) hp0 hp1 (by norm_num) 1 (2 * 2 ^ (8 * m))
        hMp (by norm_num)
      rw [one_mul] at hle
      exact hle
    refine ⟨hge2, Nat.le_trans hub ?_⟩
    have h2 : 2 ≤ 16 * m := by omega
    exact Nat.mul_le_mul_right _ h2
  · exact hinv.2.2.2 w hw'

/-- Explicit input size `hrst17VarCount d m` of `Sipser_d` at scale `m`. -/
def hrst17VarCount (d m : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m) : ℕ :=
  leafCount (hrst17FanIns d m hd hm)

/-- Explicit upper bound on `hrst17VarCount d m`:
`N ≤ (16 * m) ^ d * 2 ^ (8 * m * (d - 1))`. -/
theorem hrst17VarCount_le (d m : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m) :
    hrst17VarCount d m hd hm ≤ (16 * m) ^ d * 2 ^ (8 * m * (d - 1)) := by
  unfold hrst17VarCount hrst17FanIns
  have hinv := buildInternalLayers_inv m hm (d - 2)
  have htop_ub : calibratedFanIn (buildInternalLayers m hm (d - 2)).1.2 (1 / 2) hinv.1
      (le_trans hinv.2.1 (le_trans (targetBias_le_inv256 hm) (by norm_num)))
      (by norm_num) ≤ 16 * m * 2 ^ (8 * m) :=
    (hrst17FanIns_bounds d m hd hm _ List.mem_cons_self).2
  have hinner_ub : ∀ k : ℕ,
      leafCount (buildInternalLayers m hm k).1.1 ≤
        (16 * m) ^ (k + 1) * 2 ^ (8 * m * k) := by
    intro k
    induction k with
    | zero =>
        simp only [buildInternalLayers, leafCount, Nat.zero_add, pow_one, Nat.mul_zero,
          pow_zero, Nat.mul_one]
        omega
    | succ k ih =>
        have hmem_head : (buildInternalLayers m hm (k + 1)).1.1 =
            calibratedFanIn (buildInternalLayers m hm k).1.2 (targetBias m)
              (buildInternalLayers m hm k).2.2.1
              (le_of_lt (lt_of_le_of_lt (buildInternalLayers m hm k).2.2.2.1
                (lt_of_le_of_lt (targetBias_le_inv256 hm) (by norm_num))))
              (targetBias_pos m) :: (buildInternalLayers m hm k).1.1 := rfl
        set wStep := calibratedFanIn (buildInternalLayers m hm k).1.2 (targetBias m)
          (buildInternalLayers m hm k).2.2.1
          (le_of_lt (lt_of_le_of_lt (buildInternalLayers m hm k).2.2.2.1
            (lt_of_le_of_lt (targetBias_le_inv256 hm) (by norm_num))))
          (targetBias_pos m)
        have hw : wStep ≤ 16 * m * 2 ^ (8 * m) := by
          have h := (buildInternalLayers_inv m hm (k + 1)).2.2.2 wStep
            (by rw [hmem_head]; exact List.mem_cons_self)
          exact h.2
        rw [hmem_head]
        simp only [leafCount]
        have hstep := Nat.mul_le_mul hw ih
        have heq_rhs : (16 * m * 2 ^ (8 * m)) * ((16 * m) ^ (k + 1) * 2 ^ (8 * m * k)) =
            (16 * m) ^ (k + 1 + 1) * 2 ^ (8 * m * (k + 1)) := by
          rw [Nat.mul_add, Nat.mul_one, pow_add, pow_succ]
          ring
        linarith [hstep, heq_rhs]
  have hi := hinner_ub (d - 2)
  simp only [leafCount]
  calc _ * leafCount (buildInternalLayers m hm (d - 2)).1.1
      ≤ (16 * m * 2 ^ (8 * m)) * ((16 * m) ^ (d - 2 + 1) * 2 ^ (8 * m * (d - 2))) :=
        Nat.mul_le_mul htop_ub hi
    _ = (16 * m) ^ d * 2 ^ (8 * m * (d - 1)) := by
        have hd1 : d - 2 + 1 + 1 = d := by omega
        have hd2 : d - 2 + 1 = d - 1 := by omega
        calc (16 * m * 2 ^ (8 * m)) * ((16 * m) ^ (d - 2 + 1) * 2 ^ (8 * m * (d - 2)))
            = (16 * m) ^ (d - 2 + 1 + 1) * (2 ^ (8 * m * (d - 2)) * 2 ^ (8 * m)) := by
              rw [pow_succ]; ring
          _ = (16 * m) ^ d * 2 ^ (8 * m * (d - 1)) := by
              rw [hd1, ← pow_add, ← Nat.mul_add_one, hd2]

/-- The calibrated depth-`d` balanced read-once Sipser Boolean function `Sipser_d` at scale `m`. -/
def hrst17Sipser (d m : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m) :
    (Fin (hrst17VarCount d m hd hm) → Bool) → Bool :=
  sipserEval (hrst17TopIsOr d) (hrst17FanIns d m hd hm)

/-- **Linear-Size Depth-`d` Upper Bound (`sipser_in_ac0_depth_d`):**
`hrst17Sipser d m` has exact depth `d` and at most `N = hrst17VarCount d m` internal gates. -/
theorem sipser_in_ac0_depth_d (d m : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m) :
    (hrst17FanIns d m hd hm).length = d ∧
    sipserGateCount (hrst17FanIns d m hd hm) ≤ hrst17VarCount d m hd hm :=
  ⟨hrst17FanIns_length d m hd hm,
   sipserGateCount_le_leafCount _ (fun w hw => (hrst17FanIns_bounds d m hd hm w hw).1)⟩

/-- **Exact Uniform Balance Theorem (`hrst17Sipser_balanced`):**
For every depth `d ≥ 2` and scale `m ≥ 1`, `hrst17Sipser d m` is genuinely balanced under the
uniform distribution `U_N`: `|Pr_{x ~ U_N}[Sipser_d(x) = 1] - 1 / 2| ≤ 2 ^ (-(8 * m))`. -/
theorem hrst17Sipser_balanced (d m : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m) :
    |uniformProb (hrst17Sipser d m hd hm) - 1 / 2| ≤ targetBias m := by
  unfold uniformProb hrst17Sipser hrst17VarCount
  have hpos : ∀ w ∈ hrst17FanIns d m hd hm, 0 < w :=
    fun w hw => lt_of_lt_of_le (by norm_num) (hrst17FanIns_bounds d m hd hm w hw).1
  rw [prodProb_sipserEval (hrst17FanIns d m hd hm) (hrst17TopIsOr d) (1 / 2) hpos]
  unfold hrst17FanIns hrst17TopIsOr
  set inner := (buildInternalLayers m hm (d - 2)).1
  have hinv := buildInternalLayers_inv m hm (d - 2)
  have hprob := buildInternalLayers_prob_eq m hm (d - 2)
  dsimp only at hprob
  have hp0 : 0 < inner.2 := hinv.1
  have hp_lt1 : inner.2 < 1 :=
    lt_of_le_of_lt hinv.2.1 (lt_of_le_of_lt (targetBias_le_inv256 hm) (by norm_num))
  have hp1 : inner.2 ≤ 1 := le_of_lt hp_lt1
  set wTop := calibratedFanIn inner.2 (1 / 2) hp0 hp1 (by norm_num)
  have hw_le : (1 - inner.2) ^ wTop ≤ 1 / 2 := calibratedFanIn_le _ _ _ _ _
  have hw_gt : (1 - inner.2) * (1 / 2) < (1 - inner.2) ^ wTop :=
    calibratedFanIn_gt_mul _ _ hp0 hp_lt1 (by norm_num) (by norm_num)
  by_cases hde : d % 2 = 0
  · have hodd : (d - 2 + 1) % 2 ≠ 0 := by omega
    simp only [hodd, ↓reduceIte] at hprob
    simp only [hde, decide_true, sipserProb, ↓reduceIte]
    rw [hprob]
    rw [abs_le]
    constructor <;> linarith [hinv.2.1]
  · have heven : (d - 2 + 1) % 2 = 0 := by omega
    simp only [heven, ↓reduceIte] at hprob
    simp only [hde, decide_false, sipserProb, Bool.false_eq_true, ↓reduceIte]
    have hsip : sipserProb true inner.1 (1 / 2) = 1 - inner.2 := by linarith
    rw [hsip, abs_le]
    constructor <;> linarith [hinv.2.1]

/-! ## Section 4: Base-Case Incorrelation (Shallow Decision Trees & Depth-`1` vs `Tribes`) -/

/-- Binary Boolean decision tree over `Fin n`. -/
inductive BoolDT (n : ℕ) : Type
  | leaf (val : Bool) : BoolDT n
  | branch (var : Fin n) (lo hi : BoolDT n) : BoolDT n
  deriving DecidableEq

/-- Evaluate a `BoolDT n` on Boolean input `y : Fin n → Bool`. -/
def BoolDT.eval {n : ℕ} (y : Fin n → Bool) : BoolDT n → Bool
  | .leaf b => b
  | .branch i lo hi => if y i then hi.eval y else lo.eval y

/-- Maximum query depth of a `BoolDT n`. -/
def BoolDT.depth {n : ℕ} : BoolDT n → ℕ
  | .leaf _ => 0
  | .branch _ lo hi => 1 + max lo.depth hi.depth

/-- Follow the unique all-`true` branch of a `BoolDT n`, returning the leaf label and the list of
queried coordinates along that path. -/
def BoolDT.allTruePath {n : ℕ} : BoolDT n → Bool × List (Fin n)
  | .leaf b => (b, [])
  | .branch i _ hi =>
      let res := hi.allTruePath
      (res.1, i :: res.2)

/-- Length of `dt.allTruePath.2` is bounded by `dt.depth`. -/
theorem BoolDT.allTruePath_length_le {n : ℕ} :
    ∀ dt : BoolDT n, dt.allTruePath.2.length ≤ dt.depth
  | .leaf _ => Nat.le_refl 0
  | .branch _ _ hi => by
      simp only [BoolDT.allTruePath, List.length_cons, BoolDT.depth]
      have ih := hi.allTruePath_length_le
      omega

/-- Whenever every variable on `dt.allTruePath.2` evaluates to `true`, `dt.eval y` equals the
fixed leaf constant `dt.allTruePath.1`. -/
theorem BoolDT.eval_eq_allTruePath {n : ℕ} (y : Fin n → Bool) :
    ∀ dt : BoolDT n,
      (∀ i ∈ dt.allTruePath.2, y i = true) → dt.eval y = dt.allTruePath.1
  | .leaf _, _ => rfl
  | .branch i _ hi, hall => by
      have hyi : y i = true := hall i List.mem_cons_self
      simp only [BoolDT.eval, hyi, ↓reduceIte, BoolDT.allTruePath]
      exact hi.eval_eq_allTruePath y (fun j hj => hall j (List.mem_cons_of_mem _ hj))

/-- Probability that some variable in a list `L` is `false` under `Bern(1 - q i)` is at most
`L.length * qMax` whenever `q i ≤ qMax`. -/
theorem prodProb_exists_false_in_list_le {n : ℕ} {q : Fin n → ℚ} {qMax : ℚ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hqMax : ∀ i, q i ≤ qMax) (hqMax0 : 0 ≤ qMax) :
    ∀ L : List (Fin n),
      prodProb (fun i => 1 - q i) (fun y => decide (∃ i ∈ L, y i = false)) ≤
        (L.length : ℚ) * qMax
  | [] => by
      simp [prodProb]
  | i :: rest => by
      have hqs : ∀ j, 0 ≤ 1 - q j ∧ 1 - q j ≤ 1 := fun j => by
        have := hq j; constructor <;> linarith
      have hsplit : (fun y : Fin n → Bool => decide (∃ j ∈ i :: rest, y j = false)) =
          (fun y => !(y i) || decide (∃ j ∈ rest, y j = false)) := by
        funext y
        by_cases hy : y i = false
        · simp [hy]
        · have hyt : y i = true := Bool.eq_true_of_not_eq_false hy
          simp [hyt]
      rw [hsplit]
      have hor := prodProb_or_le hqs (fun y => !(y i)) (fun y => decide (∃ j ∈ rest, y j = false))
      have hsingle : prodProb (fun j => 1 - q j) (fun y => !(y i)) = q i := by
        unfold prodProb
        let factor : Fin n → Bool → ℚ := fun j v =>
          if j = i then (if v = false then q i else 0) else bernWeight (1 - q j) v
        have hfac : ∑ y : Fin n → Bool,
            (if (!y i) = true then prodWeight (fun j => 1 - q j) y else 0) =
            ∑ y : Fin n → Bool, ∏ j : Fin n, factor j (y j) := by
          apply Finset.sum_congr rfl
          intro y _
          by_cases hy : y i = false
          · simp only [hy, Bool.not_false, ↓reduceIte, prodWeight]
            apply Finset.prod_congr rfl
            intro j _
            by_cases hj : j = i
            · subst hj; simp [factor, hy, bernWeight]
            · simp [factor, hj]
          · have hyt : y i = true := Bool.eq_true_of_not_eq_false hy
            simp only [hyt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            symm
            apply Finset.prod_eq_zero (Finset.mem_univ i)
            simp [factor, hyt]
        rw [hfac, ← Fintype.prod_sum factor]
        rw [Finset.prod_eq_single i]
        · simp [factor]
        · intro j _ hji
          have heq : (fun v : Bool => factor j v) = fun v => bernWeight (1 - q j) v := by
            funext v; simp [factor, hji]
          rw [heq, sum_bernWeight]
        · intro h; exact absurd (Finset.mem_univ i) h
      have ih := prodProb_exists_false_in_list_le hq hqMax hqMax0 rest
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [hqMax i]

/-- **Base-Case Decision-Tree vs. `AND` Incorrelation Lemma (`dt_allTrue_agree_le`):**
Under any independent product distribution `y_i ~ Bern(1 - q_i)` with `q_i ≤ qMax`, letting
`P = ∏ i, (1 - q i)` be the acceptance probability of `AND_n`, every decision tree `dt` agrees
with `AND_n` on at most `max P (1 - P) + dt.depth * qMax`. -/
theorem dt_allTrue_agree_le {n : ℕ} (q : Fin n → ℚ) (qMax : ℚ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hqMax : ∀ i, q i ≤ qMax) (hqMax0 : 0 ≤ qMax)
    (dt : BoolDT n) :
    let qs := fun i => 1 - q i
    let allT := fun y : Fin n → Bool => decide (∀ i : Fin n, y i = true)
    let P := ∏ i : Fin n, (1 - q i)
    prodProb qs (fun y => dt.eval y == allT y) ≤ max P (1 - P) + (dt.depth : ℚ) * qMax := by
  intro qs allT P
  have hqs : ∀ i, 0 ≤ qs i ∧ qs i ≤ 1 := fun i => by
    have := hq i; constructor <;> linarith
  set c := dt.allTruePath.1
  set L := dt.allTruePath.2
  have hbad : prodProb qs (fun y => decide (∃ i ∈ L, y i = false)) ≤ (dt.depth : ℚ) * qMax := by
    have h1 := prodProb_exists_false_in_list_le hq hqMax hqMax0 L
    have h2 : (L.length : ℚ) ≤ (dt.depth : ℚ) := Nat.cast_le.mpr dt.allTruePath_length_le
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hqMax0)
  have hconst_agree : prodProb qs (fun y => c == allT y) ≤ max P (1 - P) := by
    cases c with
    | true =>
        have heq : (fun y : Fin n → Bool => true == allT y) = allT := by
          funext y; cases allT y <;> rfl
        rw [heq]
        have hp : prodProb qs allT = P := prodProb_allTrue qs
        rw [hp]
        exact le_max_left _ _
    | false =>
        have heq : (fun y : Fin n → Bool => false == allT y) = (fun y => !(allT y)) := by
          funext y; cases allT y <;> rfl
        rw [heq, prodProb_not, prodProb_allTrue qs]
        exact le_max_right _ _
  have hpoint : ∀ y : Fin n → Bool,
      (dt.eval y == allT y) = true →
      ((c == allT y) || decide (∃ i ∈ L, y i = false)) = true := by
    intro y hy
    by_cases hE : ∀ i ∈ L, y i = true
    · have hev : dt.eval y = c := dt.eval_eq_allTruePath y hE
      rw [hev] at hy
      simp [hy]
    · push Not at hE
      obtain ⟨i, hiL, hyi⟩ := hE
      have hyf : y i = false := Bool.eq_false_iff.mpr hyi
      have hex : ∃ i ∈ L, y i = false := ⟨i, hiL, hyf⟩
      simp [hex]
  have hmono := prodProb_mono hqs hpoint
  have hor := prodProb_or_le hqs (fun y => c == allT y)
    (fun y => decide (∃ i ∈ L, y i = false))
  linarith

/-- Negate both inputs and output of a `BoolDT n` (De Morgan dual tree). -/
def BoolDT.dual {n : ℕ} : BoolDT n → BoolDT n
  | .leaf b => .leaf (!b)
  | .branch i lo hi => .branch i hi.dual lo.dual

/-- Evaluation of `BoolDT.dual`. -/
theorem BoolDT.eval_dual {n : ℕ} (y : Fin n → Bool) :
    ∀ dt : BoolDT n, dt.dual.eval y = !(dt.eval (fun i => !(y i)))
  | .leaf _ => rfl
  | .branch i lo hi => by
      simp only [BoolDT.dual, BoolDT.eval, BoolDT.eval_dual]
      by_cases hy : y i = true
      · simp [hy]
      · have hyf : y i = false := Bool.eq_false_iff.mpr hy
        simp [hyf]

/-- `BoolDT.dual` preserves decision-tree depth. -/
theorem BoolDT.depth_dual {n : ℕ} : ∀ dt : BoolDT n, dt.dual.depth = dt.depth
  | .leaf _ => rfl
  | .branch _ lo hi => by
      simp only [BoolDT.dual, BoolDT.depth, BoolDT.depth_dual, max_comm]

/-- Dual base-case incorrelation lemma for `OR_n` under `y_i ~ Bern(q_i)` with `q_i ≤ qMax`:
every decision tree `dt` agrees with `OR_n` on at most `max P (1 - P) + dt.depth * qMax`, where
`P = ∏ i, (1 - q i) = Pr[OR_n = false]`. -/
theorem dt_anyTrue_agree_le {n : ℕ} (q : Fin n → ℚ) (qMax : ℚ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hqMax : ∀ i, q i ≤ qMax) (hqMax0 : 0 ≤ qMax)
    (dt : BoolDT n) :
    let anyT := fun y : Fin n → Bool => decide (∃ i : Fin n, y i = true)
    let P := ∏ i : Fin n, (1 - q i)
    prodProb q (fun y => dt.eval y == anyT y) ≤ max P (1 - P) + (dt.depth : ℚ) * qMax := by
  intro anyT P
  have hbij : prodProb q (fun y => dt.eval y == anyT y) =
      prodProb (fun i => 1 - q i)
        (fun y => dt.dual.eval y == decide (∀ i : Fin n, y i = true)) := by
    unfold prodProb
    let inv : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun y i => !(y i)
        invFun := fun y i => !(y i)
        left_inv := fun y => by funext i; simp
        right_inv := fun y => by funext i; simp }
    rw [Fintype.sum_equiv inv]
    intro y
    have hw : prodWeight q y = prodWeight (fun i => 1 - q i) (inv y) := by
      unfold prodWeight
      apply Finset.prod_congr rfl
      intro i _
      cases hy : y i <;> simp [inv, bernWeight, hy]
    have hcond : (dt.eval y == anyT y) =
        (dt.dual.eval (inv y) == decide (∀ i : Fin n, inv y i = true)) := by
      rw [BoolDT.eval_dual]
      have hinv2 : (fun i => !(inv y i)) = y := by funext i; simp [inv]
      rw [hinv2]
      have hany : anyT y = !(decide (∀ i : Fin n, inv y i = true)) := by
        simp only [anyT, inv, Equiv.coe_fn_mk]
        by_cases h : ∃ i : Fin n, y i = true
        · obtain ⟨i, hi⟩ := h
          have hna : ¬ ∀ j : Fin n, (!y j) = true := fun hall => by
            have := hall i; rw [hi] at this; cases this
          rw [decide_eq_true (show ∃ i : Fin n, y i = true from ⟨i, hi⟩), decide_eq_false hna]
          rfl
        · have hall : ∀ j : Fin n, (!y j) = true := by
            intro j
            cases hyj : y j
            · rfl
            · exact absurd ⟨j, hyj⟩ h
          rw [decide_eq_false h, decide_eq_true hall]
          rfl
      rw [hany]
      cases dt.eval y <;> cases decide (∀ i : Fin n, inv y i = true) <;> rfl
    rw [hw]
    simp only [hcond]
  rw [hbij]
  have hmain := dt_allTrue_agree_le q qMax hq hqMax hqMax0 dt.dual
  rwa [BoolDT.depth_dual] at hmain

/-! ### Base-Case `d = 2` (`Tribes`) vs. Arbitrary Depth-`1` Gates -/

/-- A single depth-`1` unbounded fan-in gate over `n` Boolean inputs: either an `OR` (`isOr = true`)
or an `AND` (`isOr = false`) of a list of literals `(var : Fin n, pos : Bool)`. -/
structure Depth1Gate (n : ℕ) where
  -- `true` for an `OR` gate, `false` for an `AND` gate.
  isOr : Bool
  -- Input literals `(var, pos)` where `pos = true` denotes `x_var` and `false` denotes `¬x_var`.
  lits : List (Fin n × Bool)
  deriving DecidableEq

/-- Evaluate a `Depth1Gate n` on input `x : Fin n → Bool`. -/
def Depth1Gate.eval {n : ℕ} (g : Depth1Gate n) (x : Fin n → Bool) : Bool :=
  if g.isOr then
    g.lits.any (fun l => if l.2 then x l.1 else !(x l.1))
  else
    g.lits.all (fun l => if l.2 then x l.1 else !(x l.1))

/-- Convert a list of literals into a conjunction `AND` evaluation. -/
private def evalConjunction {n : ℕ} (lits : List (Fin n × Bool)) (x : Fin n → Bool) : Bool :=
  lits.all (fun l => if l.2 then x l.1 else !(x l.1))

/-- Deduplicate a list of literals by variable index; returns `none` if contradictory
(`x_i` and `¬x_i` both appear). -/
private def normalizeLits {n : ℕ} : List (Fin n × Bool) → Option (List (Fin n × Bool))
  | [] => some []
  | (i, b) :: rest =>
      match normalizeLits rest with
      | none => none
      | some acc =>
          match acc.find? (fun p => decide (p.1 = i)) with
          | none => some ((i, b) :: acc)
          | some (_, b') => if b = b' then some acc else none

private theorem normalizeLits_spec {n : ℕ} :
    ∀ lits : List (Fin n × Bool),
      match normalizeLits lits with
      | none => ∀ x, evalConjunction lits x = false
      | some acc =>
          (acc.map Prod.fst).Nodup ∧
          ∀ x, evalConjunction lits x = evalConjunction acc x
  | [] => ⟨List.nodup_nil, fun _ => rfl⟩
  | (i, b) :: rest => by
      have ih := normalizeLits_spec rest
      cases hnorm : normalizeLits rest with
      | none =>
          rw [hnorm] at ih
          simp only [normalizeLits, hnorm]
          intro x
          unfold evalConjunction at ih ⊢
          simp only [List.all_cons, ih x, Bool.and_false]
      | some acc =>
          rw [hnorm] at ih
          obtain ⟨hnd, heq⟩ := ih
          cases hf : acc.find? (fun p => decide (p.1 = i)) with
          | none =>
              simp only [normalizeLits, hnorm, hf]
              have hnot : i ∉ acc.map Prod.fst := by
                intro hm
                obtain ⟨p, hp, hpi⟩ := List.mem_map.mp hm
                have hne := List.find?_eq_none.mp hf p hp
                simp [hpi] at hne
              refine ⟨List.nodup_cons.mpr ⟨hnot, hnd⟩, fun x => ?_⟩
              unfold evalConjunction at heq ⊢
              simp only [List.all_cons, heq x]
          | some p =>
              have hmem : p ∈ acc := List.mem_of_find?_eq_some hf
              have hpi : p.1 = i := of_decide_eq_true
                (List.find?_some (p := fun (q : Fin n × Bool) => decide (q.1 = i)) hf)
              rcases p with ⟨i₀, b'⟩
              dsimp only at hpi; subst hpi
              by_cases hbb : b = b'
              · subst hbb
                simp only [normalizeLits, hnorm, hf, ↓reduceIte]
                refine ⟨hnd, fun x => ?_⟩
                unfold evalConjunction at heq ⊢
                rw [List.all_cons, heq x]
                cases hacc : acc.all (fun l => if l.2 then x l.1 else !x l.1)
                · simp
                · have hl := (List.all_eq_true.mp hacc) (i₀, b) hmem
                  simp [hl]
              · simp only [normalizeLits, hnorm, hf, hbb, ↓reduceIte]
                intro x
                unfold evalConjunction at heq ⊢
                rw [List.all_cons, heq x]
                cases hacc : acc.all (fun l => if l.2 then x l.1 else !x l.1)
                · simp
                · have hl := (List.all_eq_true.mp hacc) (i₀, b') hmem
                  cases b <;> cases b' <;> simp_all

/-- Exact uniform probability of a variable-disjoint conjunction of `r` literals is `(1 / 2) ^ r`. -/
private theorem uniformProb_nodup_conj {n : ℕ} (lits : List (Fin n × Bool))
    (hnd : (lits.map Prod.fst).Nodup) :
    uniformProb (evalConjunction lits) = (1 / 2 : ℚ) ^ lits.length := by
  unfold uniformProb prodProb
  let factor : Fin n → Bool → ℚ := fun i v =>
    match lits.find? (fun p => decide (p.1 = i)) with
    | none => bernWeight (1 / 2 : ℚ) v
    | some (_, b) => if v = b then (1 / 2 : ℚ) else 0
  have hfac : ∀ x : Fin n → Bool,
      (if evalConjunction lits x = true then prodWeight (fun _ => (1 / 2 : ℚ)) x else 0) =
      ∏ i : Fin n, factor i (x i) := by
    intro x
    by_cases h : evalConjunction lits x = true
    · simp only [h, ↓reduceIte, prodWeight]
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [factor]
      cases hf : lits.find? (fun p => decide (p.1 = i)) with
      | none => rfl
      | some p =>
          have hmem := List.mem_of_find?_eq_some hf
          have hpi : p.1 = i := of_decide_eq_true
            (List.find?_some (p := fun (q : Fin n × Bool) => decide (q.1 = i)) hf)
          have hsat := List.all_eq_true.mp h p hmem
          rcases p with ⟨i₀, b⟩
          dsimp only at hpi; subst hpi
          have hxb : x i₀ = b := by cases b <;> cases hx : x i₀ <;> simp_all
          simp only [hxb, ↓reduceIte]
          cases hx2 : b <;> norm_num [bernWeight]
    · simp only [h, ↓reduceIte]
      have hfail : ∃ p ∈ lits, (if p.2 then x p.1 else !(x p.1)) = false := by
        have h' : evalConjunction lits x = false := Bool.eq_false_iff.mpr h
        unfold evalConjunction at h'
        rw [List.all_eq_false] at h'
        obtain ⟨p, hp, hpf⟩ := h'
        exact ⟨p, hp, Bool.eq_false_iff.mpr hpf⟩
      obtain ⟨p, hp, hpf⟩ := hfail
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ p.1)
      have hf : lits.find? (fun q => decide (q.1 = p.1)) = some p := by
        have hfind : ∃ q, lits.find? (fun q => decide (q.1 = p.1)) = some q := by
          cases hres : lits.find? (fun q => decide (q.1 = p.1)) with
          | none =>
              exfalso
              have hne := List.find?_eq_none.mp hres p hp
              simp at hne
          | some q => exact ⟨q, rfl⟩
        obtain ⟨q, hq⟩ := hfind
        have hqmem := List.mem_of_find?_eq_some hq
        have hqi : q.1 = p.1 := of_decide_eq_true
          (List.find?_some (p := fun (r : Fin n × Bool) => decide (r.1 = p.1)) hq)
        have hqp : q = p := by
          have h1 : ∀ l : List (Fin n × Bool), (l.map Prod.fst).Nodup →
              ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a = b := by
            intro l
            induction l with
            | nil => intro _ _ h; cases h
            | cons c cs ih =>
                intro hnd' a ha b hb hab
                rcases List.nodup_cons.mp hnd' with ⟨hc, hcs⟩
                rcases List.mem_cons.mp ha with rfl | ha' <;>
                rcases List.mem_cons.mp hb with rfl | hb'
                · rfl
                · exfalso; exact hc (hab ▸ List.mem_map.mpr ⟨b, hb', rfl⟩)
                · exfalso; exact hc (hab.symm ▸ List.mem_map.mpr ⟨a, ha', rfl⟩)
                · exact ih hcs a ha' b hb' hab
          exact h1 lits hnd q hqmem p hp hqi
        rwa [hqp] at hq
      dsimp only [factor]
      rw [hf]
      have hne : x p.1 ≠ p.2 := by cases hp2 : p.2 <;> cases hx : x p.1 <;> simp_all
      simp [hne]
  simp_rw [hfac]
  rw [← Fintype.prod_sum factor]
  have hterm : ∀ i : Fin n,
      ∑ v : Bool, factor i v =
      if i ∈ (lits.map Prod.fst).toFinset then (1 / 2 : ℚ) else 1 := by
    intro i
    dsimp only [factor]
    cases hf : lits.find? (fun p => decide (p.1 = i)) with
    | none =>
        have hnot : i ∉ (lits.map Prod.fst).toFinset := by
          simp only [List.mem_toFinset, List.mem_map]
          rintro ⟨p, hp, hpi⟩
          have := List.find?_eq_none.mp hf p hp
          simp [hpi] at this
        simp only [hnot, ↓reduceIte]
        exact sum_bernWeight (1 / 2 : ℚ)
    | some p =>
        have hmem := List.mem_of_find?_eq_some hf
        have hpi : p.1 = i := of_decide_eq_true
          (List.find?_some (p := fun (q : Fin n × Bool) => decide (q.1 = i)) hf)
        have hin : i ∈ (lits.map Prod.fst).toFinset := by
          simp only [List.mem_toFinset, List.mem_map]
          exact ⟨p, hmem, hpi⟩
        simp only [hin, ↓reduceIte]
        cases p.2 <;> simp
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hcard : (Finset.univ.filter (fun i : Fin n => i ∈ (lits.map Prod.fst).toFinset)).card =
      lits.length := by
    have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ (lits.map Prod.fst).toFinset) =
        (lits.map Prod.fst).toFinset := by
      ext i; simp
    rw [hfilt, List.toFinset_card_of_nodup hnd, List.length_map]
  rw [hcard]

/-- **Base-Case `d = 2` (`Tribes`) vs. Arbitrary Depth-`1` Gate (`tribes_vs_depth1_avg_sep`):**
Unconditionally for every scale `m ≥ 1`, every depth-`1` gate `g` of arbitrary fan-in agrees with
balanced `Tribes` (`hrst17Sipser 2 m`) on at most `1 / 2 + (8 * m + 2) * (1 / 2) ^ (4 * m)` of
uniform inputs. -/
theorem tribes_vs_depth1_avg_sep (m : ℕ) (hm : 1 ≤ m)
    (g : Depth1Gate (hrst17VarCount 2 m (le_refl 2) hm)) :
    uniformAgree g.eval (hrst17Sipser 2 m (le_refl 2) hm) ≤
      1 / 2 + (8 * m + 2 : ℚ) * (1 / 2 : ℚ) ^ (4 * m) := by
  let N := hrst17VarCount 2 m (le_refl 2) hm
  let f := hrst17Sipser 2 m (le_refl 2) hm
  have hbal := hrst17Sipser_balanced 2 m (le_refl 2) hm
  have hP_lo : 1 / 2 - targetBias m ≤ uniformProb f := by linarith [(abs_le.mp hbal).1]
  have hP_hi : uniformProb f ≤ 1 / 2 + targetBias m := by linarith [(abs_le.mp hbal).2]
  have htb_le : targetBias m ≤ (1 / 2 : ℚ) ^ (4 * m) := by
    unfold targetBias
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  suffices hconj : ∀ (lits : List (Fin N × Bool)) (flip : Bool),
      uniformAgree (fun x => if flip then !(evalConjunction lits x) else evalConjunction lits x) f ≤
        1 / 2 + (8 * m + 2 : ℚ) * (1 / 2 : ℚ) ^ (4 * m) by
    cases hOr : g.isOr with
    | false =>
        have heq : g.eval = evalConjunction g.lits := by
          funext x; simp [Depth1Gate.eval, evalConjunction, hOr]
        have h0 := hconj g.lits false
        simpa [heq] using h0
    | true =>
        let negLits := g.lits.map (fun p => (p.1, !p.2))
        have heq : g.eval = fun x => !(evalConjunction negLits x) := by
          funext x
          simp only [Depth1Gate.eval, evalConjunction, negLits, hOr, ↓reduceIte]
          induction g.lits with
          | nil => rfl
          | cons l ls ih =>
              simp only [List.any_cons, List.map_cons, List.all_cons, Bool.not_and, ih]
              cases l.2 <;> cases x l.1 <;> rfl
        have h0 := hconj negLits true
        simpa [heq] using h0
  intro lits flip
  have hspec := normalizeLits_spec lits
  cases hnorm : normalizeLits lits with
  | none =>
      rw [hnorm] at hspec
      have hconst : (fun x => if flip then !(evalConjunction lits x) else evalConjunction lits x) =
          fun _ => flip := by funext x; simp [hspec x]
      rw [hconst]
      unfold uniformAgree
      cases flip with
      | true =>
          have heq : (fun x => true == f x) = f := by funext x; cases f x <;> rfl
          rw [heq]
          have hpow_pos : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (4 * m) := by positivity
          nlinarith
      | false =>
          have heq : (fun x => false == f x) = fun x => !(f x) := by funext x; cases f x <;> rfl
          rw [heq, uniformProb, prodProb_not]
          have hpow_pos : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (4 * m) := by positivity
          change 1 - uniformProb f ≤ _
          nlinarith
  | some acc =>
      rw [hnorm] at hspec
      obtain ⟨hnd, heq_acc⟩ := hspec
      have heq_fn : (fun x => if flip then !(evalConjunction lits x) else evalConjunction lits x) =
          (fun x => if flip then !(evalConjunction acc x) else evalConjunction acc x) := by
        funext x; rw [heq_acc x]
      rw [heq_fn]
      by_cases hlen : 4 * m ≤ acc.length
      · have hsmall : uniformProb (evalConjunction acc) ≤ (1 / 2 : ℚ) ^ (4 * m) := by
          rw [uniformProb_nodup_conj acc hnd]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hlen
        have happrox : uniformProb (fun x =>
            (if flip then !(evalConjunction acc x) else evalConjunction acc x) != flip) ≤
            (1 / 2 : ℚ) ^ (4 * m) := by
          have heq' : (fun x =>
              (if flip then !(evalConjunction acc x) else evalConjunction acc x) != flip) =
              evalConjunction acc := by
            funext x; cases flip <;> cases evalConjunction acc x <;> rfl
          rwa [heq']
        have htri := uniformAgree_le_of_approx (h := f) happrox
        have hcf : uniformAgree (fun _ => flip) f ≤ 1 / 2 + targetBias m := by
          unfold uniformAgree
          cases flip with
          | true =>
              have h1 : (fun x => true == f x) = f := by funext x; cases f x <;> rfl
              rw [h1]; exact hP_hi
          | false =>
              have h1 : (fun x => false == f x) = fun x => !(f x) := by
                funext x; cases f x <;> rfl
              rw [h1, uniformProb, prodProb_not]
              change 1 - uniformProb f ≤ _; linarith
        have hpow_pos : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (4 * m) := by positivity
        nlinarith
      · have hr_lt : acc.length < 4 * m := by omega
        set w₂ := calibratedFanIn (targetBias m) (1 / 2) (targetBias_pos m)
          (le_trans (targetBias_le_inv256 hm) (by norm_num)) (by norm_num)
        have hfan : hrst17FanIns 2 m (le_refl 2) hm = [w₂, 8 * m] := by
          simp [hrst17FanIns, buildInternalLayers, w₂]
        have hN_eq : N = w₂ * (8 * m) := by
          change leafCount (hrst17FanIns 2 m (le_refl 2) hm) = w₂ * (8 * m)
          rw [hfan]; simp [leafCount]
        have hw1_pos : 0 < 8 * m := by omega
        let touched : Finset (Fin w₂) :=
          (acc.map (fun p => (splitIdx hw1_pos (cast (congrArg Fin hN_eq) p.1)).1)).toFinset
        have htouched_card : touched.card ≤ acc.length := by
          calc touched.card ≤ (acc.map (fun p =>
                (splitIdx hw1_pos (cast (congrArg Fin hN_eq) p.1)).1)).length :=
                List.toFinset_card_le _
            _ = acc.length := List.length_map _
        let f' : (Fin N → Bool) → Bool := fun x =>
          decide (∃ b : Fin w₂, b ∉ touched ∧
            ∀ j : Fin (8 * m), x (cast (congrArg Fin hN_eq.symm) (joinIdx b j)) = true)
        have hdiff_le : uniformProb (fun x => f x != f' x) ≤
            (acc.length : ℚ) * targetBias m := by
          have hsub : ∀ x : Fin N → Bool, (f x != f' x) = true →
              decide (∃ b ∈ touched, ∀ j : Fin (8 * m),
                x (cast (congrArg Fin hN_eq.symm) (joinIdx b j)) = true) = true := by
            intro x hne
            have hf_eq : f x = decide (∃ b : Fin w₂,
                ∀ j : Fin (8 * m), x (cast (congrArg Fin hN_eq.symm) (joinIdx b j)) = true) := by
              change sipserEval true (hrst17FanIns 2 m (le_refl 2) hm) x = _
              have hcast_eval : ∀ (ws₁ ws₂ : List ℕ) (hws : ws₁ = ws₂)
                  (x₁ : Fin (leafCount ws₁) → Bool),
                  sipserEval true ws₁ x₁ =
                  sipserEval true ws₂ (fun i =>
                    x₁ (cast (congrArg Fin (congrArg leafCount hws.symm)) i)) := by
                intro ws₁ ws₂ hws x₁; subst hws; rfl
              rw [hcast_eval _ _ hfan x]
              simp only [sipserEval, Bool.false_eq_true, ↓reduceIte, sliceBlock]
              congr 1; apply propext
              constructor
              · rintro ⟨b, hb⟩
                refine ⟨b, fun j => ?_⟩
                have hbj := of_decide_eq_true hb j
                rw [← hbj]
                congr 1
                apply Fin.ext
                rw [val_cast_fin hN_eq.symm]
                erw [val_cast_fin (congrArg leafCount hfan.symm)]
                simp only [joinIdx, leafCount, Nat.mul_one, Nat.add_zero]
              · rintro ⟨b, hb⟩
                refine ⟨b, decide_eq_true (fun j => ?_)⟩
                have hbj := hb j
                rw [← hbj]
                congr 1
                apply Fin.ext
                rw [val_cast_fin hN_eq.symm]
                erw [val_cast_fin (congrArg leafCount hfan.symm)]
                simp only [joinIdx, leafCount, Nat.mul_one, Nat.add_zero]
            rw [hf_eq] at hne
            by_cases h1 : ∃ b : Fin w₂,
                ∀ j : Fin (8 * m), x (cast (congrArg Fin hN_eq.symm) (joinIdx b j)) = true
            · obtain ⟨b, hb⟩ := h1
              by_cases hbt : b ∈ touched
              · simp [show ∃ b ∈ touched, ∀ j : Fin (8 * m),
                  x (cast (congrArg Fin hN_eq.symm) (joinIdx b j)) = true from ⟨b, hbt, hb⟩]
              · have hf'1 : f' x = true := by
                  simp only [f', decide_eq_true_eq]
                  exact ⟨b, hbt, hb⟩
                simp [hf'1, show ∃ b : Fin w₂, ∀ j : Fin (8 * m),
                  x (cast (congrArg Fin hN_eq.symm) (joinIdx b j)) = true from ⟨b, hb⟩] at hne
            · have hf'0 : f' x = false := by
                simp only [f', decide_eq_false_iff_not]
                rintro ⟨b, _, hb⟩; exact h1 ⟨b, hb⟩
              simp [h1, hf'0] at hne
          have hqs : ∀ _ : Fin N, 0 ≤ (1 / 2 : ℚ) ∧ (1 / 2 : ℚ) ≤ 1 := fun _ => by norm_num
          have hmono := prodProb_mono hqs hsub
          have hunion : ∀ s : Finset (Fin w₂),
              uniformProb (fun x => decide (∃ b ∈ s, ∀ j : Fin (8 * m),
                x (cast (congrArg Fin hN_eq.symm) (joinIdx b j)) = true)) ≤
              (s.card : ℚ) * targetBias m := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp [uniformProb, prodProb]
            | insert b₀ s' hb₀ ih =>
                have hsplit : (fun x : Fin N → Bool =>
                    decide (∃ b ∈ insert b₀ s', ∀ j : Fin (8 * m),
                      x (cast (congrArg Fin hN_eq.symm) (joinIdx b j)) = true)) =
                    (fun x =>
                      decide (∀ j : Fin (8 * m),
                        x (cast (congrArg Fin hN_eq.symm) (joinIdx b₀ j)) = true) ||
                      decide (∃ b ∈ s', ∀ j : Fin (8 * m),
                        x (cast (congrArg Fin hN_eq.symm) (joinIdx b j)) = true)) := by
                  funext x
                  by_cases h0 : ∀ j : Fin (8 * m),
                      x (cast (congrArg Fin hN_eq.symm) (joinIdx b₀ j)) = true
                  · simp [h0]
                  · simp [h0]
                rw [hsplit]
                have hor := prodProb_or_le hqs
                  (fun x => decide (∀ j : Fin (8 * m),
                    x (cast (congrArg Fin hN_eq.symm) (joinIdx b₀ j)) = true))
                  (fun x => decide (∃ b ∈ s', ∀ j : Fin (8 * m),
                    x (cast (congrArg Fin hN_eq.symm) (joinIdx b j)) = true))
                have hsingle : uniformProb (fun x => decide (∀ j : Fin (8 * m),
                    x (cast (congrArg Fin hN_eq.symm) (joinIdx b₀ j)) = true)) = targetBias m := by
                  let blits : List (Fin N × Bool) :=
                    (List.finRange (8 * m)).map (fun j =>
                      (cast (congrArg Fin hN_eq.symm) (joinIdx b₀ j), true))
                  have hblits_nd : (blits.map Prod.fst).Nodup := by
                    rw [List.map_map]
                    apply (List.nodup_finRange (8 * m)).map
                    intro j₁ j₂ heq
                    have h1 : (joinIdx b₀ j₁).1 = (joinIdx b₀ j₂).1 := by
                      have hval := congrArg Fin.val heq
                      dsimp only [Function.comp_def] at hval
                      rwa [val_cast_fin hN_eq.symm, val_cast_fin hN_eq.symm] at hval
                    simp only [joinIdx] at h1
                    exact Fin.ext (by omega)
                  have hev : (fun x : Fin N → Bool => decide (∀ j : Fin (8 * m),
                      x (cast (congrArg Fin hN_eq.symm) (joinIdx b₀ j)) = true)) =
                      evalConjunction blits := by
                    funext x
                    apply Bool.eq_iff_iff.mpr
                    simp [evalConjunction, blits, List.all_eq_true]
                  rw [hev, uniformProb_nodup_conj blits hblits_nd]
                  simp [blits, targetBias]
                rw [Finset.card_insert_of_notMem hb₀, Nat.cast_add, Nat.cast_one]
                unfold uniformProb at hsingle ih ⊢
                linarith
          have hu := hunion touched
          have hcard_q : (touched.card : ℚ) ≤ (acc.length : ℚ) := Nat.cast_le.mpr htouched_card
          have htb0 : 0 ≤ targetBias m := le_of_lt (targetBias_pos m)
          exact le_trans hmono (le_trans hu (mul_le_mul_of_nonneg_right hcard_q htb0))
        have hindep :
            uniformProb (fun x => evalConjunction acc x && f' x) =
              uniformProb (evalConjunction acc) * uniformProb f' := by
          have heq_N : ∀ (h : (Fin N → Bool) → Bool),
              uniformProb h = prodProb (fun _ : Fin (w₂ * (8 * m)) => (1 / 2 : ℚ))
                (fun y => h (fun i => y (cast (congrArg Fin hN_eq) i))) := by
            intro h
            unfold uniformProb prodProb
            let e : (Fin N → Bool) ≃ (Fin (w₂ * (8 * m)) → Bool) :=
              Equiv.arrowCongr (Equiv.cast (congrArg Fin hN_eq)) (Equiv.refl Bool)
            rw [Fintype.sum_equiv e]
            intro x
            have hw : prodWeight (fun _ : Fin N => (1 / 2 : ℚ)) x =
                prodWeight (fun _ : Fin (w₂ * (8 * m)) => (1 / 2 : ℚ)) (e x) := by
              change uniformWeight x = uniformWeight (e x)
              rw [uniformWeight_eq, uniformWeight_eq, hN_eq]
            have hx : (fun i => e x (cast (congrArg Fin hN_eq) i)) = x := by
              funext i
              simp [e, Equiv.arrowCongr, Equiv.cast]
            rw [hw]
            simp only [hx]
          rw [heq_N, heq_N, heq_N]
          let splitSpace : (Fin (w₂ * (8 * m)) → Bool) ≃
              ((b : {b : Fin w₂ // b ∈ touched}) → Fin (8 * m) → Bool) ×
              ((b : {b : Fin w₂ // b ∉ touched}) → Fin (8 * m) → Bool) :=
            (blockFunEquiv hw1_pos).trans
              (Equiv.piEquivPiSubtypeProd (fun b => b ∈ touched) (fun _ => Fin (8 * m) → Bool))
          let gL : ((b : {b : Fin w₂ // b ∈ touched}) → Fin (8 * m) → Bool) → Bool :=
            fun xL => acc.all (fun l =>
              let p := splitIdx hw1_pos (cast (congrArg Fin hN_eq) l.1)
              if hp : p.1 ∈ touched then
                if l.2 then xL ⟨p.1, hp⟩ p.2 else !(xL ⟨p.1, hp⟩ p.2)
              else true)
          let gR : ((b : {b : Fin w₂ // b ∉ touched}) → Fin (8 * m) → Bool) → Bool :=
            fun xR => decide (∃ b : {b : Fin w₂ // b ∉ touched}, ∀ j : Fin (8 * m), xR b j = true)
          have hA : ∀ y : Fin (w₂ * (8 * m)) → Bool,
              evalConjunction acc (fun i => y (cast (congrArg Fin hN_eq) i)) = gL (splitSpace y).1 := by
            intro y
            unfold evalConjunction gL
            apply Bool.eq_iff_iff.mpr
            simp only [List.all_eq_true]
            constructor <;> intro hall l hl <;> have hmem_t :
                (splitIdx hw1_pos (cast (congrArg Fin hN_eq) l.1)).1 ∈ touched := by
                  simp only [touched, List.mem_toFinset, List.mem_map]; exact ⟨l, hl, rfl⟩
            · simp only [hmem_t, ↓reduceDIte]
              have hy : (splitSpace y).1 ⟨(splitIdx hw1_pos (cast (congrArg Fin hN_eq) l.1)).1, hmem_t⟩
                  (splitIdx hw1_pos (cast (congrArg Fin hN_eq) l.1)).2 =
                  y (cast (congrArg Fin hN_eq) l.1) := by
                simp only [splitSpace, Equiv.trans_apply, Equiv.piEquivPiSubtypeProd_apply,
                  blockFunEquiv, Equiv.coe_fn_mk, sliceBlock]
                congr 1
                exact (blockIdxEquiv hw1_pos).left_inv _
              rw [hy]; exact hall l hl
            · have h1 := hall l hl
              simp only [hmem_t, ↓reduceDIte] at h1
              have hy : (splitSpace y).1 ⟨(splitIdx hw1_pos (cast (congrArg Fin hN_eq) l.1)).1, hmem_t⟩
                  (splitIdx hw1_pos (cast (congrArg Fin hN_eq) l.1)).2 =
                  y (cast (congrArg Fin hN_eq) l.1) := by
                simp only [splitSpace, Equiv.trans_apply, Equiv.piEquivPiSubtypeProd_apply,
                  blockFunEquiv, Equiv.coe_fn_mk, sliceBlock]
                congr 1
                exact (blockIdxEquiv hw1_pos).left_inv _
              rwa [hy] at h1
          have hB : ∀ y : Fin (w₂ * (8 * m)) → Bool,
              f' (fun i => y (cast (congrArg Fin hN_eq) i)) = gR (splitSpace y).2 := by
            intro y
            unfold f' gR
            congr 1; apply propext
            constructor
            · rintro ⟨b, hbt, hb⟩
              refine ⟨⟨b, hbt⟩, fun j => ?_⟩
              simpa [splitSpace, blockFunEquiv, sliceBlock] using hb j
            · rintro ⟨⟨b, hbt⟩, hb⟩
              refine ⟨b, hbt, fun j => ?_⟩
              simpa [splitSpace, blockFunEquiv, sliceBlock] using hb j
          have hweight : ∀ y : Fin (w₂ * (8 * m)) → Bool,
              prodWeight (fun _ => (1 / 2 : ℚ)) y =
                ((1 / 2 : ℚ) ^ (touched.card * (8 * m))) *
                ((1 / 2 : ℚ) ^ ((w₂ - touched.card) * (8 * m))) := by
            intro y
            change uniformWeight y = _
            rw [uniformWeight_eq, ← pow_add, ← Nat.add_mul]
            have hle : touched.card ≤ w₂ := by
              simpa using Finset.card_le_univ touched
            rw [Nat.add_sub_of_le hle]
          unfold prodProb
          simp_rw [hA, hB, hweight]
          set wL := (1 / 2 : ℚ) ^ (touched.card * (8 * m))
          set wR := (1 / 2 : ℚ) ^ ((w₂ - touched.card) * (8 * m))
          have hsumL : (∑ _xL : (b : {b : Fin w₂ // b ∈ touched}) → Fin (8 * m) → Bool, wL) = 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
            simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              Finset.prod_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, wL]
            rw [← pow_mul, mul_comm (8 * m) touched.card]
            have hne : ((2 : ℚ) ^ (touched.card * (8 * m))) ≠ 0 := by positivity
            rw [one_div, inv_pow]
            push_cast
            exact mul_inv_cancel₀ hne
          have hsumR : (∑ _xR : (b : {b : Fin w₂ // b ∉ touched}) → Fin (8 * m) → Bool, wR) = 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
            simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
              Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, wR]
            rw [← pow_mul, mul_comm (8 * m) (w₂ - touched.card)]
            have hne : ((2 : ℚ) ^ ((w₂ - touched.card) * (8 * m))) ≠ 0 := by positivity
            rw [one_div, inv_pow]
            push_cast
            exact mul_inv_cancel₀ hne
          let LType := (b : {b : Fin w₂ // b ∈ touched}) → Fin (8 * m) → Bool
          let RType := (b : {b : Fin w₂ // b ∉ touched}) → Fin (8 * m) → Bool
          have hE1 : ∑ y : Fin (w₂ * (8 * m)) → Bool,
              (if (gL (splitSpace y).1 && gR (splitSpace y).2) = true then wL * wR else 0) =
              ∑ p : LType × RType, (if (gL p.1 && gR p.2) = true then wL * wR else 0) :=
            Fintype.sum_equiv splitSpace _ (fun p : LType × RType =>
              if (gL p.1 && gR p.2) = true then wL * wR else 0) (fun _ => rfl)
          have hE2 : ∑ y : Fin (w₂ * (8 * m)) → Bool,
              (if gL (splitSpace y).1 = true then wL * wR else 0) =
              ∑ p : LType × RType, (if gL p.1 = true then wL * wR else 0) :=
            Fintype.sum_equiv splitSpace _ (fun p : LType × RType =>
              if gL p.1 = true then wL * wR else 0) (fun _ => rfl)
          have hE3 : ∑ y : Fin (w₂ * (8 * m)) → Bool,
              (if gR (splitSpace y).2 = true then wL * wR else 0) =
              ∑ p : LType × RType, (if gR p.2 = true then wL * wR else 0) :=
            Fintype.sum_equiv splitSpace _ (fun p : LType × RType =>
              if gR p.2 = true then wL * wR else 0) (fun _ => rfl)
          rw [hE1, hE2, hE3, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
          have hLHS : ∑ xL : LType, ∑ xR : RType, (if (gL xL && gR xR) = true then wL * wR else 0) =
              (∑ xL : LType, if gL xL = true then wL else 0) *
                (∑ xR : RType, if gR xR = true then wR else 0) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro xL _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro xR _
            cases gL xL <;> cases gR xR <;> simp
          have hM1 : ∑ xL : LType, ∑ _xR : RType, (if gL xL = true then wL * wR else 0) =
              (∑ xL : LType, if gL xL = true then wL else 0) := by
            apply Finset.sum_congr rfl
            intro xL _
            cases hgL : gL xL
            · simp
            · simp only [↓reduceIte, ← Finset.mul_sum]
              rw [show (∑ _i : RType, wR) = 1 from hsumR, mul_one]
          have hM2 : ∑ _xL : LType, ∑ xR : RType, (if gR xR = true then wL * wR else 0) =
              (∑ xR : RType, if gR xR = true then wR else 0) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro xR _
            cases hgR : gR xR
            · simp
            · simp only [↓reduceIte, ← Finset.sum_mul]
              rw [show (∑ _i : LType, wL) = 1 from hsumL, one_mul]
          rw [hLHS, hM1, hM2]
        set a := uniformProb (evalConjunction acc)
        set P' := uniformProb f'
        have hqs : ∀ _ : Fin N, 0 ≤ (1 / 2 : ℚ) ∧ (1 / 2 : ℚ) ≤ 1 := fun _ => by norm_num
        have hagree_indep : ∀ (gfn : (Fin N → Bool) → Bool),
            (gfn = evalConjunction acc ∨ gfn = fun x => !(evalConjunction acc x)) →
            uniformAgree gfn f' ≤ max P' (1 - P') := by
          intro gfn hgfn
          have hind_g : uniformProb (fun x => gfn x && f' x) = uniformProb gfn * P' := by
            rcases hgfn with rfl | rfl
            · exact hindep
            · have hsplit : uniformProb (fun x => evalConjunction acc x && f' x) +
                  uniformProb (fun x => !(evalConjunction acc x) && f' x) = P' := by
                unfold uniformProb prodProb P'
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro x _
                cases h1 : evalConjunction acc x <;> cases h2 : f' x <;> simp [h1, h2]
              have hnot : uniformProb (fun x => !(evalConjunction acc x)) = 1 - a :=
                prodProb_not _ _
              rw [hnot]; linarith [hindep]
          have hagree_eq : uniformAgree gfn f' =
              uniformProb gfn * P' + (1 - uniformProb gfn) * (1 - P') := by
            have h1 : uniformAgree gfn f' =
                uniformProb (fun x => gfn x && f' x) +
                uniformProb (fun x => !(gfn x) && !(f' x)) := by
              unfold uniformAgree uniformProb prodProb
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro x _
              cases hg1 : gfn x <;> cases hf1 : f' x <;> simp [hg1, hf1]
            have h2 : uniformProb (fun x => gfn x && f' x) +
                uniformProb (fun x => gfn x && !(f' x)) = uniformProb gfn := by
              unfold uniformProb prodProb
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro x _
              cases hg1 : gfn x <;> cases hf1 : f' x <;> simp [hg1, hf1]
            have h3 : uniformProb (fun x => gfn x && !(f' x)) +
                uniformProb (fun x => !(gfn x) && !(f' x)) = 1 - P' := by
              have hnotf : uniformProb (fun x => !(f' x)) = 1 - P' := prodProb_not _ _
              rw [← hnotf]
              unfold uniformProb prodProb
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro x _
              cases hg1 : gfn x <;> cases hf1 : f' x <;> simp [hg1, hf1]
            linarith [hind_g]
          rw [hagree_eq]
          have hg0 : 0 ≤ uniformProb gfn := prodProb_nonneg hqs _
          have hg1 : uniformProb gfn ≤ 1 := prodProb_le_one hqs _
          have h1 : P' ≤ max P' (1 - P') := le_max_left _ _
          have h2 : 1 - P' ≤ max P' (1 - P') := le_max_right _ _
          nlinarith
        have hg_f' : uniformAgree (fun x => if flip then !(evalConjunction acc x)
            else evalConjunction acc x) f' ≤ max P' (1 - P') := by
          apply hagree_indep
          cases flip <;> simp
        have hP'_diff : |P' - uniformProb f| ≤ (acc.length : ℚ) * targetBias m := by
          have hle1 : P' ≤ uniformProb f + uniformProb (fun x => f x != f' x) := by
            have hm : uniformProb f' ≤ uniformProb (fun x => f x || (f x != f' x)) := by
              apply prodProb_mono hqs
              intro x hx; cases hf' : f x <;> simp_all
            exact le_trans hm (prodProb_or_le hqs _ _)
          have hle2 : uniformProb f ≤ P' + uniformProb (fun x => f x != f' x) := by
            have hm : uniformProb f ≤ uniformProb (fun x => f' x || (f x != f' x)) := by
              apply prodProb_mono hqs
              intro x hx; cases hf' : f' x <;> simp_all
            exact le_trans hm (prodProb_or_le hqs _ _)
          rw [abs_le]; constructor <;> linarith
        have hmaxP' : max P' (1 - P') ≤ 1 / 2 + targetBias m + (acc.length : ℚ) * targetBias m := by
          rw [max_le_iff]
          have h1 := (abs_le.mp hP'_diff).1
          have h2 := (abs_le.mp hP'_diff).2
          constructor <;> linarith
        have hshift : uniformAgree (fun x => if flip then !(evalConjunction acc x)
            else evalConjunction acc x) f ≤
            uniformAgree (fun x => if flip then !(evalConjunction acc x)
              else evalConjunction acc x) f' + uniformProb (fun x => f x != f' x) := by
          have hm : uniformProb (fun x => (if flip then !(evalConjunction acc x)
              else evalConjunction acc x) == f x) ≤
              uniformProb (fun x => ((if flip then !(evalConjunction acc x)
                else evalConjunction acc x) == f' x) || (f x != f' x)) := by
            apply prodProb_mono hqs
            intro x hx
            cases h1 : (if flip then !(evalConjunction acc x) else evalConjunction acc x) <;>
            cases h2 : f x <;> cases h3 : f' x <;> simp_all
          exact le_trans hm (prodProb_or_le hqs _ _)
        have hacc_q : (acc.length : ℚ) ≤ (4 * m : ℚ) := by
          exact_mod_cast le_of_lt hr_lt
        have htb0 : 0 ≤ targetBias m := le_of_lt (targetBias_pos m)
        have hpow_pos : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (4 * m) := by positivity
        nlinarith

end PNP.HRST17SipserFunctionCore
