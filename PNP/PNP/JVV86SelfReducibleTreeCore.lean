/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Self-Reducible Witness Trees, Rational Distributions, and Concentration (`JVV86SelfReducibleTreeCore`)

This module establishes the foundational combinatorial and finite-probability infrastructure for
Mark R. Jerrum, Leslie G. Valiant, and Vijay V. Vazirani, *Random generation of combinatorial
structures from a uniform distribution* (*Theoretical Computer Science* 43:169–188, 1986,
`doi:10.1016/0304-3975(86)90174-x`).

## Contents

1. **Exact `ℚ`-Valued Finite Distributions (`Section 1`):**
   - `RatDist α`, `probEvent`, `expect`, `variance`, `unifDist`, `unifOn`, `diracDist`, `mapDist`,
     `prodDist`, `bindDist`, `mixDist`, and i.i.d. product distributions `iidDist D N`.
   - Event calculus (nonnegativity, monotonicity, complement, binary and finite union bounds),
     expectation linearity, variance identities, Markov's inequality (`markov_ineq`), and
     Chebyshev's inequality (`chebyshev_ineq`).
2. **Statistical Distance & Multiplicative Closeness (`Section 2`):**
   - Total variation distance `tvDist` with metric properties, event-advantage bound
     (`abs_probEvent_sub_le_tvDist`), mixture convexity (`tvDist_mixDist_le`), and kernel distance
     (`tvDist_bindDist_left`, `tvDist_bindDist_right`).
   - Multiplicative closeness `MultClose ε p q` (`(1 - ε) * p ≤ q ≤ (1 + ε) * p`) and pointwise
     distribution closeness `DistMultClose`, including reciprocal stability (`multClose_inv`),
     ratio stability (`multClose_div`), and `tvDist_le_of_distMultClose`.
3. **Product Error Accumulation & I.I.D. Concentration (`Section 3`):**
   - Exact rational product bounds: Bernoulli's inequality (`one_sub_pow_ge`), the hyperbolic
     upper bound `(1 + η) ^ d ≤ 1 / (1 - d * η)` (`one_add_pow_le_inv`), and the linear upper
     bound `(1 + η) ^ d ≤ 1 + 2 * d * η` for `d * η ≤ 1 / 2` (`one_add_pow_le`), plus
     telescoping multiplicative product stability (`prod_multClose`).
   - Exact i.i.d. empirical-mean expectation (`expect_iid_sampleMean`), variance
     (`variance_iid_sampleMean`), Bernoulli Chebyshev concentration (`iid_bernoulli_chebyshev`),
     and exact rational exponential-moment Chernoff bounds (`iid_bernoulli_exp_moment`,
     `iid_bernoulli_chernoff_upper`, `iid_bernoulli_majority_tail`).
4. **Self-Reducible Combinatorial Trees & Oracle Specifications (`Section 4`):**
   - `SelfReducibleTree Node Witness`: finite witness sets `witnesses x`, bounded depth `depth x`,
     bounded branching `branch`, decidable base leaves (`leafWitness`), and disjoint child
     partitioning (`witnesses x = ⋃_j witnesses (child x j)`).
   - Exact additive count recurrence (`count_eq_sum_children`), pigeonhole heavy-child existence
     (`exists_heavy_child`), and the fundamental telescoping-product identity along every valid
     root-to-leaf path (`telescoping_prod_branchProb`, `telescoping_count_eq_prod_inv`).
   - Core definitions for oracle `AlmostUniformSampler` (`FPAUS`), `MultUniformSampler`,
     `ApproxCounter` (`FPRAS`), polynomial growth bounds (`PolyBound`), and polynomially balanced
     self-reducible families (`PolyBalancedSelfReducible`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.JVV86SelfReducibleTreeCore

open scoped BigOperators

/-! ## Section 1: Exact `ℚ`-Valued Finite Distributions -/

section Distributions

/-- Exact `ℚ`-valued finite probability distribution on a finite type `α`. -/
structure RatDist (α : Type) [Fintype α] where
  -- Point mass function `α → ℚ`.
  p : α → ℚ
  -- Every point mass is nonnegative.
  nonneg : ∀ x : α, 0 ≤ p x
  -- Point masses sum to `1`.
  sum_one : ∑ x : α, p x = 1

/-- Extensionality for `RatDist α`. -/
@[ext] theorem RatDist.ext {α : Type} [Fintype α] {P Q : RatDist α}
    (h : ∀ x, P.p x = Q.p x) : P = Q := by
  cases P; cases Q; simp only [RatDist.mk.injEq]; exact funext h

/-- Every point mass of `D : RatDist α` is at most `1`. -/
theorem RatDist.le_one {α : Type} [Fintype α] (D : RatDist α) (x : α) : D.p x ≤ 1 := by
  have hle : D.p x ≤ ∑ y : α, D.p y :=
    Finset.single_le_sum (fun y _ => D.nonneg y) (Finset.mem_univ x)
  linarith [D.sum_one]

/-- Probability of a Boolean event `E : α → Bool` under `D : RatDist α`. -/
def probEvent {α : Type} [Fintype α] (D : RatDist α) (E : α → Bool) : ℚ :=
  ∑ x : α, if E x = true then D.p x else 0

/-- Expectation of `f : α → ℚ` under `D : RatDist α`. -/
def expect {α : Type} [Fintype α] (D : RatDist α) (f : α → ℚ) : ℚ :=
  ∑ x : α, D.p x * f x

/-- Variance of `f : α → ℚ` under `D : RatDist α`. -/
def variance {α : Type} [Fintype α] (D : RatDist α) (f : α → ℚ) : ℚ :=
  expect D (fun x => (f x - expect D f) ^ 2)

/-- `probEvent` is nonnegative. -/
theorem probEvent_nonneg {α : Type} [Fintype α] (D : RatDist α) (E : α → Bool) :
    0 ≤ probEvent D E := by
  unfold probEvent
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs
  · exact D.nonneg x
  · exact le_rfl

/-- `probEvent` is at most `1`. -/
theorem probEvent_le_one {α : Type} [Fintype α] (D : RatDist α) (E : α → Bool) :
    probEvent D E ≤ 1 := by
  unfold probEvent
  calc
    ∑ x : α, (if E x = true then D.p x else 0)
        ≤ ∑ x : α, D.p x := by
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs
          · exact le_rfl
          · exact D.nonneg x
    _ = 1 := D.sum_one

/-- `probEvent` of the constant `false` event is `0`. -/
@[simp] theorem probEvent_false {α : Type} [Fintype α] (D : RatDist α) :
    probEvent D (fun _ => false) = 0 := by
  simp [probEvent]

/-- `probEvent` of the constant `true` event is `1`. -/
@[simp] theorem probEvent_true {α : Type} [Fintype α] (D : RatDist α) :
    probEvent D (fun _ => true) = 1 := by
  simp [probEvent, D.sum_one]

/-- `probEvent` is monotone under pointwise Boolean implication. -/
theorem probEvent_mono {α : Type} [Fintype α] (D : RatDist α) {E₁ E₂ : α → Bool}
    (h : ∀ x, E₁ x = true → E₂ x = true) :
    probEvent D E₁ ≤ probEvent D E₂ := by
  unfold probEvent
  refine Finset.sum_le_sum fun x _ => ?_
  cases h1 : E₁ x
  · cases h2 : E₂ x
    · simp [h1, h2]
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact D.nonneg x
  · have h2 : E₂ x = true := h x h1
    simp [h1, h2]

/-- Complement probability identity `probEvent D (fun x => !E x) = 1 - probEvent D E`. -/
theorem probEvent_compl {α : Type} [Fintype α] (D : RatDist α) (E : α → Bool) :
    probEvent D (fun x => !E x) = 1 - probEvent D E := by
  unfold probEvent
  have hsum :
      (∑ x : α, if (!E x) = true then D.p x else 0) +
        (∑ x : α, if E x = true then D.p x else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← D.sum_one]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases E x <;> simp
  linarith

/-- Binary union bound `probEvent D (E₁ || E₂) ≤ probEvent D E₁ + probEvent D E₂`. -/
theorem probEvent_or_le {α : Type} [Fintype α] (D : RatDist α) (E₁ E₂ : α → Bool) :
    probEvent D (fun x => E₁ x || E₂ x) ≤ probEvent D E₁ + probEvent D E₂ := by
  unfold probEvent
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  cases h1 : E₁ x <;> cases h2 : E₂ x <;> simp [h1, h2, D.nonneg x]

/-- Finite union bound over an indexed family of Boolean events `E : ι → α → Bool`. -/
theorem probEvent_exists_le_sum {α ι : Type} [Fintype α] [Fintype ι]
    (D : RatDist α) (E : ι → α → Bool) :
    probEvent D (fun x => decide (∃ i : ι, E i x = true)) ≤
      ∑ i : ι, probEvent D (E i) := by
  unfold probEvent
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h : ∃ i : ι, E i x = true
  · obtain ⟨i₀, hi₀⟩ := h
    have hd : decide (∃ i : ι, E i x = true) = true := decide_eq_true ⟨i₀, hi₀⟩
    simp only [hd, ↓reduceIte]
    calc
      D.p x = (if E i₀ x = true then D.p x else 0) := by simp [hi₀]
      _ ≤ ∑ i : ι, (if E i x = true then D.p x else 0) :=
            Finset.single_le_sum (f := fun i => if E i x = true then D.p x else 0)
              (fun i _ => by split_ifs <;> [exact D.nonneg x; exact le_rfl])
              (Finset.mem_univ i₀)
  · have hd : decide (∃ i : ι, E i x = true) = false := decide_eq_false h
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact D.nonneg x; exact le_rfl]

/-- Expectation of a constant function equals that constant. -/
@[simp] theorem expect_const {α : Type} [Fintype α] (D : RatDist α) (c : ℚ) :
    expect D (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, D.sum_one, one_mul]

/-- Expectation is additive. -/
theorem expect_add {α : Type} [Fintype α] (D : RatDist α) (f g : α → ℚ) :
    expect D (fun x => f x + g x) = expect D f + expect D g := by
  unfold expect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Expectation preserves subtraction. -/
theorem expect_sub {α : Type} [Fintype α] (D : RatDist α) (f g : α → ℚ) :
    expect D (fun x => f x - g x) = expect D f - expect D g := by
  unfold expect
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Expectation scales by a constant factor on the left. -/
theorem expect_mul_left {α : Type} [Fintype α] (D : RatDist α) (c : ℚ) (f : α → ℚ) :
    expect D (fun x => c * f x) = c * expect D f := by
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Expectation scales by a constant factor on the right. -/
theorem expect_mul_right {α : Type} [Fintype α] (D : RatDist α) (f : α → ℚ) (c : ℚ) :
    expect D (fun x => f x * c) = expect D f * c := by
  unfold expect
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Expectation commutes with finite sums. -/
theorem expect_sum {α ι : Type} [Fintype α] (D : RatDist α) (s : Finset ι)
    (f : ι → α → ℚ) :
    expect D (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, expect D (f i) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Expectation is monotone in the integrand. -/
theorem expect_mono {α : Type} [Fintype α] (D : RatDist α) {f g : α → ℚ}
    (h : ∀ x, f x ≤ g x) : expect D f ≤ expect D g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (D.nonneg x)

/-- Expectation of a nonnegative function is nonnegative. -/
theorem expect_nonneg {α : Type} [Fintype α] (D : RatDist α) {f : α → ℚ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ expect D f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (D.nonneg x) (hf x)

/-- Indicator function `1` on `E x = true` and `0` on `E x = false`. -/
def indBool {α : Type} (E : α → Bool) (x : α) : ℚ :=
  if E x = true then 1 else 0

/-- Expectation of `indBool E` equals `probEvent D E`. -/
@[simp] theorem expect_indBool {α : Type} [Fintype α] (D : RatDist α) (E : α → Bool) :
    expect D (indBool E) = probEvent D E := by
  unfold expect probEvent indBool
  refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring

/-- Variance is always nonnegative. -/
theorem variance_nonneg {α : Type} [Fintype α] (D : RatDist α) (f : α → ℚ) :
    0 ≤ variance D f :=
  expect_nonneg D fun _ => sq_nonneg _

/-- Exact algebraic variance identity `variance D f = expect D (f ^ 2) - (expect D f) ^ 2`. -/
theorem variance_eq_expect_sq_sub_sq {α : Type} [Fintype α] (D : RatDist α) (f : α → ℚ) :
    variance D f = expect D (fun x => f x ^ 2) - (expect D f) ^ 2 := by
  unfold variance
  have hexp : ∀ x, (f x - expect D f) ^ 2 =
      f x ^ 2 + ((-2 * expect D f) * f x + (expect D f) ^ 2) := fun x => by ring
  simp_rw [hexp]
  rw [expect_add, expect_add, expect_mul_left, expect_const]
  ring

/-- Exact variance of a Bernoulli indicator: `variance D (indBool E) = p * (1 - p)`. -/
theorem variance_indBool {α : Type} [Fintype α] (D : RatDist α) (E : α → Bool) :
    variance D (indBool E) = probEvent D E * (1 - probEvent D E) := by
  rw [variance_eq_expect_sq_sub_sq, expect_indBool]
  have hsq : (fun x => indBool E x ^ 2) = indBool E := by
    funext x; unfold indBool; split_ifs <;> norm_num
  rw [hsq, expect_indBool]
  ring

/-- Markov's inequality for nonnegative `f : α → ℚ`: `c * Pr[c ≤ f] ≤ E[f]`. -/
theorem markov_ineq {α : Type} [Fintype α] (D : RatDist α) (f : α → ℚ)
    (hf : ∀ x, 0 ≤ f x) (c : ℚ) :
    c * probEvent D (fun x => decide (c ≤ f x)) ≤ expect D f := by
  unfold probEvent expect
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h : c ≤ f x
  · have hd : decide (c ≤ f x) = true := decide_eq_true h
    simp only [hd, ↓reduceIte, mul_comm c (D.p x)]
    exact mul_le_mul_of_nonneg_left h (D.nonneg x)
  · have hd : decide (c ≤ f x) = false := decide_eq_false h
    simp only [hd, Bool.false_eq_true, ↓reduceIte, mul_zero]
    exact mul_nonneg (D.nonneg x) (hf x)

/-- Division form of Markov's inequality for `0 < c`. -/
theorem markov_ineq_div {α : Type} [Fintype α] (D : RatDist α) (f : α → ℚ)
    (hf : ∀ x, 0 ≤ f x) {c : ℚ} (hc : 0 < c) :
    probEvent D (fun x => decide (c ≤ f x)) ≤ expect D f / c := by
  rw [le_div_iff₀ hc, mul_comm]
  exact markov_ineq D f hf c

/-- Chebyshev's inequality: `t ^ 2 * Pr[t ≤ |f - E[f]|] ≤ Var[f]` for `0 ≤ t`. -/
theorem chebyshev_ineq {α : Type} [Fintype α] (D : RatDist α) (f : α → ℚ)
    {t : ℚ} (ht : 0 ≤ t) :
    t ^ 2 * probEvent D (fun x => decide (t ≤ |f x - expect D f|)) ≤ variance D f := by
  have hmono :
      probEvent D (fun x => decide (t ≤ |f x - expect D f|)) ≤
        probEvent D (fun x => decide (t ^ 2 ≤ (f x - expect D f) ^ 2)) := by
    refine probEvent_mono D fun x hx => ?_
    have habs : t ≤ |f x - expect D f| := of_decide_eq_true hx
    have hsq : t ^ 2 ≤ |f x - expect D f| ^ 2 := by nlinarith [abs_nonneg (f x - expect D f)]
    rw [sq_abs] at hsq
    exact decide_eq_true hsq
  calc
    t ^ 2 * probEvent D (fun x => decide (t ≤ |f x - expect D f|))
        ≤ t ^ 2 * probEvent D (fun x => decide (t ^ 2 ≤ (f x - expect D f) ^ 2)) :=
          mul_le_mul_of_nonneg_left hmono (sq_nonneg t)
    _ ≤ expect D (fun x => (f x - expect D f) ^ 2) :=
          markov_ineq D (fun x => (f x - expect D f) ^ 2) (fun _ => sq_nonneg _) (t ^ 2)

/-- Division form of Chebyshev's inequality for `0 < t`. -/
theorem chebyshev_ineq_div {α : Type} [Fintype α] (D : RatDist α) (f : α → ℚ)
    {t : ℚ} (ht : 0 < t) :
    probEvent D (fun x => decide (t ≤ |f x - expect D f|)) ≤ variance D f / t ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos ht), mul_comm]
  exact chebyshev_ineq D f (le_of_lt ht)

/-- Uniform distribution on a nonempty finite type `α`. -/
def unifDist (α : Type) [Fintype α] [Nonempty α] : RatDist α where
  p _ := (Fintype.card α : ℚ)⁻¹
  nonneg _ := by positivity
  sum_one := by
    have hc : (Fintype.card α : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]

/-- Point mass of `unifDist α`. -/
@[simp] theorem unifDist_apply (α : Type) [Fintype α] [Nonempty α] (x : α) :
    (unifDist α).p x = (Fintype.card α : ℚ)⁻¹ := rfl

/-- Uniform distribution supported on a nonempty finite subset `S : Finset α`. -/
def unifOn {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) (hS : S.Nonempty) :
    RatDist α where
  p x := if x ∈ S then (S.card : ℚ)⁻¹ else 0
  nonneg x := by
    split_ifs
    · positivity
    · exact le_rfl
  sum_one := by
    have hcard : 0 < S.card := Finset.card_pos.mpr hS
    have hne : (S.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard)
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun x : α => x ∈ S) = S := by
      ext x; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hne]

/-- Point mass of `unifOn S hS` at `x`. -/
@[simp] theorem unifOn_apply {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) (x : α) :
    (unifOn S hS).p x = if x ∈ S then (S.card : ℚ)⁻¹ else 0 := rfl

/-- `unifOn Finset.univ` coincides with `unifDist α`. -/
theorem unifOn_univ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] :
    unifOn (Finset.univ : Finset α) Finset.univ_nonempty = unifDist α := by
  ext x
  simp [unifOn, unifDist]

/-- Probability of a subset `A ⊆ S` under `unifOn S hS` equals `A.card / S.card`. -/
theorem probEvent_unifOn_subset {α : Type} [Fintype α] [DecidableEq α]
    (S A : Finset α) (hS : S.Nonempty) (hsub : A ⊆ S) :
    probEvent (unifOn S hS) (fun x => decide (x ∈ A)) = (A.card : ℚ) / (S.card : ℚ) := by
  unfold probEvent unifOn
  have h1 : ∀ x : α,
      (if decide (x ∈ A) = true then (if x ∈ S then (S.card : ℚ)⁻¹ else 0) else 0) =
      if x ∈ A then (S.card : ℚ)⁻¹ else 0 := fun x => by
    by_cases hx : x ∈ A
    · simp [hx, hsub hx]
    · simp [hx]
  simp_rw [h1, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun x : α => x ∈ A) = A := by ext x; simp
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Dirac distribution concentrated at `a : α`. -/
def diracDist {α : Type} [Fintype α] [DecidableEq α] (a : α) : RatDist α where
  p x := if x = a then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_one := by simp [Finset.sum_ite_eq']

/-- Expectation under `diracDist a` evaluates `f` at `a`. -/
@[simp] theorem expect_diracDist {α : Type} [Fintype α] [DecidableEq α]
    (a : α) (f : α → ℚ) : expect (diracDist a) f = f a := by
  unfold expect diracDist
  have h : ∀ x : α, (if x = a then (1 : ℚ) else 0) * f x = if x = a then f x else 0 :=
    fun x => by split_ifs <;> ring
  simp_rw [h]
  simp [Finset.sum_ite_eq']

/-- Event probability under `diracDist a`. -/
@[simp] theorem probEvent_diracDist {α : Type} [Fintype α] [DecidableEq α]
    (a : α) (E : α → Bool) :
    probEvent (diracDist a) E = if E a = true then 1 else 0 := by
  rw [← expect_indBool, expect_diracDist]; rfl

/-- Pushforward distribution `mapDist f D` along `f : α → β`. -/
def mapDist {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (D : RatDist α) : RatDist β where
  p b := ∑ a : α, if f a = b then D.p a else 0
  nonneg b := Finset.sum_nonneg fun a _ => by split_ifs <;> [exact D.nonneg a; exact le_rfl]
  sum_one := by
    rw [Finset.sum_comm]
    calc
      ∑ a : α, ∑ b : β, (if f a = b then D.p a else 0)
          = ∑ a : α, D.p a := Finset.sum_congr rfl fun a _ => by simp [Finset.sum_ite_eq']
      _ = 1 := D.sum_one

/-- Independent product distribution on `α × β`. -/
def prodDist {α β : Type} [Fintype α] [Fintype β]
    (D₁ : RatDist α) (D₂ : RatDist β) : RatDist (α × β) where
  p xy := D₁.p xy.1 * D₂.p xy.2
  nonneg xy := mul_nonneg (D₁.nonneg xy.1) (D₂.nonneg xy.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, D₂.sum_one, mul_one, D₁.sum_one]

/-- Point mass of `prodDist`. -/
@[simp] theorem prodDist_apply {α β : Type} [Fintype α] [Fintype β]
    (D₁ : RatDist α) (D₂ : RatDist β) (a : α) (b : β) :
    (prodDist D₁ D₂).p (a, b) = D₁.p a * D₂.p b := rfl

/-- Joint distribution formed from `D : RatDist α` and Markov kernel `K : α → RatDist β`. -/
def bindDist {α β : Type} [Fintype α] [Fintype β]
    (D : RatDist α) (K : α → RatDist β) : RatDist (α × β) where
  p xy := D.p xy.1 * (K xy.1).p xy.2
  nonneg xy := mul_nonneg (D.nonneg xy.1) ((K xy.1).nonneg xy.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ a : α, (∑ b : β, D.p a * (K a).p b) = D.p a := fun a => by
      rw [← Finset.mul_sum, (K a).sum_one, mul_one]
    simp_rw [h1]
    exact D.sum_one

/-- Point mass of `bindDist`. -/
@[simp] theorem bindDist_apply {α β : Type} [Fintype α] [Fintype β]
    (D : RatDist α) (K : α → RatDist β) (a : α) (b : β) :
    (bindDist D K).p (a, b) = D.p a * (K a).p b := rfl

/-- Law of iterated expectation for `bindDist`. -/
theorem expect_bindDist {α β : Type} [Fintype α] [Fintype β]
    (D : RatDist α) (K : α → RatDist β) (f : α × β → ℚ) :
    expect (bindDist D K) f = expect D (fun a => expect (K a) (fun b => f (a, b))) := by
  unfold expect bindDist
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

/-- Law of total probability for `bindDist`. -/
theorem probEvent_bindDist {α β : Type} [Fintype α] [Fintype β]
    (D : RatDist α) (K : α → RatDist β) (E : α × β → Bool) :
    probEvent (bindDist D K) E =
      expect D (fun a => probEvent (K a) (fun b => E (a, b))) := by
  rw [← expect_indBool, expect_bindDist]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  exact expect_indBool (K a) (fun b => E (a, b))

/-- Finite convex mixture of distributions `K : ι → RatDist α` weighted by `w : RatDist ι`. -/
def mixDist {ι α : Type} [Fintype ι] [Fintype α]
    (w : RatDist ι) (K : ι → RatDist α) : RatDist α where
  p x := ∑ i : ι, w.p i * (K i).p x
  nonneg x := Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) ((K i).nonneg x)
  sum_one := by
    rw [Finset.sum_comm]
    have h1 : ∀ i : ι, (∑ x : α, w.p i * (K i).p x) = w.p i := fun i => by
      rw [← Finset.mul_sum, (K i).sum_one, mul_one]
    simp_rw [h1]
    exact w.sum_one

/-- Point mass of `mixDist`. -/
@[simp] theorem mixDist_apply {ι α : Type} [Fintype ι] [Fintype α]
    (w : RatDist ι) (K : ι → RatDist α) (x : α) :
    (mixDist w K).p x = ∑ i : ι, w.p i * (K i).p x := rfl

/-- `N`-fold independent identically distributed product `iidDist D N : RatDist (Fin N → α)`. -/
def iidDist {α : Type} [Fintype α] (D : RatDist α) (N : Nat) : RatDist (Fin N → α) where
  p v := ∏ i : Fin N, D.p (v i)
  nonneg v := Finset.prod_nonneg fun i _ => D.nonneg (v i)
  sum_one := by
    have hps := (Fintype.prod_sum (fun (_ : Fin N) (a : α) => D.p a)).symm
    rw [hps]
    simp [D.sum_one]

/-- Point mass of `iidDist D N`. -/
@[simp] theorem iidDist_apply {α : Type} [Fintype α] (D : RatDist α) (N : Nat)
    (v : Fin N → α) : (iidDist D N).p v = ∏ i : Fin N, D.p (v i) := rfl

/-- Product expectation identity under `iidDist D N`: `E[∏ i, f i (v i)] = ∏ i, E[f i]`. -/
theorem expect_iid_prod {α : Type} [Fintype α] (D : RatDist α) (N : Nat)
    (f : Fin N → α → ℚ) :
    expect (iidDist D N) (fun v => ∏ i : Fin N, f i (v i)) =
      ∏ i : Fin N, expect D (f i) := by
  unfold expect iidDist
  have hmul : ∀ v : Fin N → α,
      (∏ i : Fin N, D.p (v i)) * (∏ i : Fin N, f i (v i)) =
        ∏ i : Fin N, (D.p (v i) * f i (v i)) := fun v => by
    rw [← Finset.prod_mul_distrib]
  simp_rw [hmul]
  exact (Fintype.prod_sum (fun (i : Fin N) (a : α) => D.p a * f i a)).symm

/-- Single-coordinate expectation under `iidDist D N`. -/
theorem expect_iid_coord {α : Type} [Fintype α] (D : RatDist α) {N : Nat}
    (i₀ : Fin N) (f : α → ℚ) :
    expect (iidDist D N) (fun v => f (v i₀)) = expect D f := by
  have hfun : (fun v : Fin N → α => f (v i₀)) =
      fun v => ∏ i : Fin N, (if i = i₀ then f (v i) else 1) := by
    funext v
    rw [Finset.prod_ite_eq']
    simp
  rw [hfun, expect_iid_prod D N (fun i a => if i = i₀ then f a else 1)]
  have hterm : ∀ i : Fin N,
      expect D (fun a => if i = i₀ then f a else 1) =
        if i = i₀ then expect D f else 1 := fun i => by
    by_cases hi : i = i₀
    · simp [hi]
    · simp [hi]
  simp_rw [hterm, Finset.prod_ite_eq']
  simp

/-- Pairwise product expectation of distinct coordinates under `iidDist D N`. -/
theorem expect_iid_mul_ne {α : Type} [Fintype α] (D : RatDist α) {N : Nat}
    {i j : Fin N} (hij : i ≠ j) (f g : α → ℚ) :
    expect (iidDist D N) (fun v => f (v i) * g (v j)) = expect D f * expect D g := by
  let h : Fin N → α → ℚ := fun k a =>
    if k = i then f a else if k = j then g a else 1
  have hfun : (fun v : Fin N → α => f (v i) * g (v j)) = fun v => ∏ k : Fin N, h k (v k) := by
    funext v
    have hsplit : (Finset.univ : Finset (Fin N)) = insert i (insert j ((Finset.univ.erase i).erase j)) := by
      ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_and]
      tauto
    have hi_not : i ∉ insert j ((Finset.univ.erase i).erase j) := by
      simp [hij]
    have hj_not : j ∉ (Finset.univ.erase i).erase j := by simp
    conv_rhs => rw [hsplit, Finset.prod_insert hi_not, Finset.prod_insert hj_not]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, h k (v k) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      simp only [Finset.mem_erase] at hk
      simp [h, hk.2.1, hk.1]
    rw [hrest, mul_one]
    simp [h, hij.symm]
  rw [hfun, expect_iid_prod]
  have hsplit : (Finset.univ : Finset (Fin N)) = insert i (insert j ((Finset.univ.erase i).erase j)) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_and]; tauto
  have hi_not : i ∉ insert j ((Finset.univ.erase i).erase j) := by simp [hij]
  have hj_not : j ∉ (Finset.univ.erase i).erase j := by simp
  rw [hsplit, Finset.prod_insert hi_not, Finset.prod_insert hj_not]
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, expect D (h k) = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    simp only [Finset.mem_erase] at hk
    have hhk : h k = fun _ => 1 := by funext a; simp [h, hk.2.1, hk.1]
    rw [hhk, expect_const]
  rw [hrest, mul_one]
  have hi_eq : h i = f := by funext a; simp [h]
  have hj_eq : h j = g := by funext a; simp [h, hij.symm]
  rw [hi_eq, hj_eq]

end Distributions

/-! ## Section 2: Total Variation Distance and Multiplicative Closeness -/

section StatisticalDistance

/-- `L₁` distance `∑ x, |P.p x - Q.p x|` between finite distributions `P` and `Q`. -/
def l1Dist {α : Type} [Fintype α] (P Q : RatDist α) : ℚ :=
  ∑ x : α, |P.p x - Q.p x|

/-- Total variation (statistical) distance `(1 / 2) * ∑ x, |P.p x - Q.p x|`. -/
def tvDist {α : Type} [Fintype α] (P Q : RatDist α) : ℚ :=
  (1 / 2 : ℚ) * l1Dist P Q

/-- `l1Dist` is nonnegative. -/
theorem l1Dist_nonneg {α : Type} [Fintype α] (P Q : RatDist α) : 0 ≤ l1Dist P Q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- `tvDist` is nonnegative. -/
theorem tvDist_nonneg {α : Type} [Fintype α] (P Q : RatDist α) : 0 ≤ tvDist P Q :=
  mul_nonneg (by norm_num) (l1Dist_nonneg P Q)

/-- `tvDist P P = 0`. -/
@[simp] theorem tvDist_self {α : Type} [Fintype α] (P : RatDist α) : tvDist P P = 0 := by
  simp [tvDist, l1Dist]

/-- `tvDist P Q = 0` iff `P = Q`. -/
theorem tvDist_eq_zero_iff {α : Type} [Fintype α] (P Q : RatDist α) :
    tvDist P Q = 0 ↔ P = Q := by
  constructor
  · intro h
    have hl1 : l1Dist P Q = 0 := by unfold tvDist at h; linarith
    have hterm : ∀ x ∈ (Finset.univ : Finset α), |P.p x - Q.p x| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp hl1
    ext x
    exact sub_eq_zero.mp (abs_eq_zero.mp (hterm x (Finset.mem_univ x)))
  · intro h; subst h; exact tvDist_self P

/-- Symmetry of `tvDist`. -/
theorem tvDist_symm {α : Type} [Fintype α] (P Q : RatDist α) : tvDist P Q = tvDist Q P := by
  unfold tvDist l1Dist
  congr 1
  exact Finset.sum_congr rfl fun x _ => abs_sub_comm (P.p x) (Q.p x)

/-- Triangle inequality for `l1Dist`. -/
theorem l1Dist_triangle {α : Type} [Fintype α] (P Q R : RatDist α) :
    l1Dist P R ≤ l1Dist P Q + l1Dist Q R := by
  unfold l1Dist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => abs_sub_le (P.p x) (Q.p x) (R.p x)

/-- Triangle inequality for `tvDist`. -/
theorem tvDist_triangle {α : Type} [Fintype α] (P Q R : RatDist α) :
    tvDist P R ≤ tvDist P Q + tvDist Q R := by
  unfold tvDist
  linarith [l1Dist_triangle P Q R]

/-- `tvDist P Q ≤ 1` for all finite distributions `P, Q`. -/
theorem tvDist_le_one {α : Type} [Fintype α] (P Q : RatDist α) : tvDist P Q ≤ 1 := by
  have hl1 : l1Dist P Q ≤ 2 := by
    unfold l1Dist
    calc
      ∑ x : α, |P.p x - Q.p x|
          ≤ ∑ x : α, (P.p x + Q.p x) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hp := P.nonneg x; have hq := Q.nonneg x
            rcases le_total (P.p x) (Q.p x) with h | h
            · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith
            · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
      _ = (∑ x : α, P.p x) + (∑ x : α, Q.p x) := Finset.sum_add_distrib
      _ = 2 := by rw [P.sum_one, Q.sum_one]; norm_num
  unfold tvDist
  linarith

private theorem abs_eq_pos_add_neg (a : ℚ) : |a| = max a 0 + max (-a) 0 := by
  rcases le_total a 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add]
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]

private theorem sub_eq_pos_sub_neg (a : ℚ) : a = max a 0 - max (-a) 0 := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

/-- Exact positive-part identity: `∑ x, max (P.p x - Q.p x) 0 = tvDist P Q`. -/
theorem posPartSum_eq_tvDist {α : Type} [Fintype α] (P Q : RatDist α) :
    (∑ x : α, max (P.p x - Q.p x) 0) = tvDist P Q := by
  have hdiff : ∑ x : α, (P.p x - Q.p x) = 0 := by
    rw [Finset.sum_sub_distrib, P.sum_one, Q.sum_one, sub_self]
  have hsub :
      (∑ x : α, max (P.p x - Q.p x) 0) - (∑ x : α, max (Q.p x - P.p x) 0) = 0 := by
    rw [← Finset.sum_sub_distrib]
    calc
      ∑ x : α, (max (P.p x - Q.p x) 0 - max (Q.p x - P.p x) 0)
          = ∑ x : α, (P.p x - Q.p x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hs := sub_eq_pos_sub_neg (P.p x - Q.p x)
            rw [show -(P.p x - Q.p x) = Q.p x - P.p x by ring] at hs
            exact hs.symm
      _ = 0 := hdiff
  have hadd :
      (∑ x : α, max (P.p x - Q.p x) 0) + (∑ x : α, max (Q.p x - P.p x) 0) = l1Dist P Q := by
    rw [← Finset.sum_add_distrib]
    unfold l1Dist
    refine Finset.sum_congr rfl fun x _ => ?_
    have ha := abs_eq_pos_add_neg (P.p x - Q.p x)
    rw [show -(P.p x - Q.p x) = Q.p x - P.p x by ring] at ha
    exact ha.symm
  unfold tvDist
  linarith

/-- Event advantage bound: `|probEvent P E - probEvent Q E| ≤ tvDist P Q`. -/
theorem abs_probEvent_sub_le_tvDist {α : Type} [Fintype α] (P Q : RatDist α) (E : α → Bool) :
    |probEvent P E - probEvent Q E| ≤ tvDist P Q := by
  have hdiff :
      probEvent P E - probEvent Q E = ∑ x : α, if E x = true then P.p x - Q.p x else 0 := by
    unfold probEvent
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  have hupper : probEvent P E - probEvent Q E ≤ tvDist P Q := by
    rw [hdiff, ← posPartSum_eq_tvDist P Q]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hlower : probEvent Q E - probEvent P E ≤ tvDist P Q := by
    have hdiff' :
        probEvent Q E - probEvent P E = ∑ x : α, if E x = true then Q.p x - P.p x else 0 := by
      unfold probEvent
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hdiff', tvDist_symm P Q, ← posPartSum_eq_tvDist Q P]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact abs_le.mpr ⟨by linarith, hupper⟩

/-- Convexity of `tvDist` under finite mixtures with a shared mixing distribution `w`. -/
theorem tvDist_mixDist_right_le {ι α : Type} [Fintype ι] [Fintype α]
    (w : RatDist ι) (K₁ K₂ : ι → RatDist α) :
    tvDist (mixDist w K₁) (mixDist w K₂) ≤ ∑ i : ι, w.p i * tvDist (K₁ i) (K₂ i) := by
  unfold tvDist l1Dist
  have hrhs : ∑ i : ι, w.p i * ((1 / 2 : ℚ) * ∑ x : α, |(K₁ i).p x - (K₂ i).p x|) =
      (1 / 2 : ℚ) * ∑ i : ι, ∑ x : α, w.p i * |(K₁ i).p x - (K₂ i).p x| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    ring
  rw [hrhs]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  dsimp only [mixDist]
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i : ι, (w.p i * (K₁ i).p x - w.p i * (K₂ i).p x)|
        ≤ ∑ i : ι, |w.p i * (K₁ i).p x - w.p i * (K₂ i).p x| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, w.p i * |(K₁ i).p x - (K₂ i).p x| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (w.nonneg i)]

/-- Mixture distance bound when varying the mixing distribution under a shared kernel `K`. -/
theorem tvDist_mixDist_left_le {ι α : Type} [Fintype ι] [Fintype α]
    (w₁ w₂ : RatDist ι) (K : ι → RatDist α) :
    tvDist (mixDist w₁ K) (mixDist w₂ K) ≤ tvDist w₁ w₂ := by
  unfold tvDist l1Dist
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    ∑ x : α, |(mixDist w₁ K).p x - (mixDist w₂ K).p x|
        = ∑ x : α, |∑ i : ι, (w₁.p i - w₂.p i) * (K i).p x| := by
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only [mixDist]
          rw [← Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ x : α, ∑ i : ι, |(w₁.p i - w₂.p i) * (K i).p x| :=
          Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, ∑ x : α, |w₁.p i - w₂.p i| * (K i).p x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
          rw [abs_mul, abs_of_nonneg ((K i).nonneg x)]
    _ = ∑ i : ι, |w₁.p i - w₂.p i| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, (K i).sum_one, mul_one]

/-- Combined mixture distance bound when both weights and kernels differ. -/
theorem tvDist_mixDist_le {ι α : Type} [Fintype ι] [Fintype α]
    (w₁ w₂ : RatDist ι) (K₁ K₂ : ι → RatDist α) :
    tvDist (mixDist w₁ K₁) (mixDist w₂ K₂) ≤
      tvDist w₁ w₂ + ∑ i : ι, w₂.p i * tvDist (K₁ i) (K₂ i) := by
  calc
    tvDist (mixDist w₁ K₁) (mixDist w₂ K₂)
        ≤ tvDist (mixDist w₁ K₁) (mixDist w₂ K₁) + tvDist (mixDist w₂ K₁) (mixDist w₂ K₂) :=
          tvDist_triangle _ _ _
    _ ≤ tvDist w₁ w₂ + ∑ i : ι, w₂.p i * tvDist (K₁ i) (K₂ i) :=
          add_le_add (tvDist_mixDist_left_le w₁ w₂ K₁) (tvDist_mixDist_right_le w₂ K₁ K₂)

/-- Multiplicative `ε`-closeness: `(1 - ε) * target ≤ approx ≤ (1 + ε) * target`. -/
def MultClose (ε target approx : ℚ) : Prop :=
  (1 - ε) * target ≤ approx ∧ approx ≤ (1 + ε) * target

/-- Decidability of `MultClose`. -/
instance instDecidableMultClose (ε target approx : ℚ) : Decidable (MultClose ε target approx) :=
  inferInstanceAs (Decidable ((1 - ε) * target ≤ approx ∧ approx ≤ (1 + ε) * target))

/-- Reflexivity of `MultClose` for `0 ≤ ε` and `0 ≤ target`. -/
theorem multClose_refl {ε target : ℚ} (hε : 0 ≤ ε) (ht : 0 ≤ target) :
    MultClose ε target target := by
  constructor <;> nlinarith

/-- Monotonicity of `MultClose` in the tolerance `ε`. -/
theorem multClose_mono {ε₁ ε₂ target approx : ℚ} (hε : ε₁ ≤ ε₂) (ht : 0 ≤ target)
    (h : MultClose ε₁ target approx) : MultClose ε₂ target approx := by
  rcases h with ⟨hl, hu⟩
  constructor <;> nlinarith

/-- `MultClose ε 0 approx` holds iff `approx = 0`. -/
@[simp] theorem multClose_zero_iff (ε approx : ℚ) : MultClose ε 0 approx ↔ approx = 0 := by
  unfold MultClose
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro h; subst h; simp

/-- Equivalence of `MultClose ε target approx` with `|approx - target| ≤ ε * target`. -/
theorem multClose_iff_abs {ε target approx : ℚ} :
    MultClose ε target approx ↔ |approx - target| ≤ ε * target := by
  unfold MultClose
  rw [abs_le]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- Reciprocal stability: if `MultClose ε p q` with `0 ≤ ε ≤ 1 / 2` and `0 < p`,
then `0 < q` and `MultClose (2 * ε) (1 / p) (1 / q)`. -/
theorem multClose_inv {ε p q : ℚ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hp : 0 < p)
    (h : MultClose ε p q) : 0 < q ∧ MultClose (2 * ε) (1 / p) (1 / q) := by
  rcases h with ⟨hl, hu⟩
  have h1m : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hq : 0 < q := lt_of_lt_of_le (mul_pos h1m hp) hl
  refine ⟨hq, ?_, ?_⟩
  · have hstep1 : (1 - 2 * ε) * (1 + ε) ≤ 1 := by nlinarith
    have hmul : (1 - 2 * ε) * (1 / p) * q ≤ 1 := by
      have hqp : q / p ≤ 1 + ε := (div_le_iff₀ hp).mpr (by linarith)
      calc
        (1 - 2 * ε) * (1 / p) * q = (1 - 2 * ε) * (q / p) := by ring
        _ ≤ (1 - 2 * ε) * (1 + ε) := by
              refine mul_le_mul_of_nonneg_left hqp (by linarith)
        _ ≤ 1 := hstep1
    exact (le_div_iff₀ hq).mpr hmul
  · have hstep2 : 1 ≤ (1 + 2 * ε) * (1 - ε) := by nlinarith
    have hmul : 1 ≤ (1 + 2 * ε) * (1 / p) * q := by
      have hqp : 1 - ε ≤ q / p := (le_div_iff₀ hp).mpr (by linarith)
      calc
        1 ≤ (1 + 2 * ε) * (1 - ε) := hstep2
        _ ≤ (1 + 2 * ε) * (q / p) := mul_le_mul_of_nonneg_left hqp (by linarith)
        _ = (1 + 2 * ε) * (1 / p) * q := by ring
    exact (div_le_iff₀ hq).mpr hmul

/-- Ratio stability: if `MultClose η a a'` and `MultClose η b b'` with `0 ≤ η ≤ 1 / 3`,
`0 ≤ a`, and `0 < b`, then `0 < b'` and `MultClose (3 * η) (a / b) (a' / b')`. -/
theorem multClose_div {η a a' b b' : ℚ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 3)
    (ha : 0 ≤ a) (hb : 0 < b) (hA : MultClose η a a') (hB : MultClose η b b') :
    0 < b' ∧ MultClose (3 * η) (a / b) (a' / b') := by
  rcases hA with ⟨haL, haU⟩
  rcases hB with ⟨hbL, hbU⟩
  have h1m : 0 < 1 - η := by linarith
  have h1p : 0 < 1 + η := by linarith
  have hb' : 0 < b' := lt_of_lt_of_le (mul_pos h1m hb) hbL
  refine ⟨hb', ?_, ?_⟩
  · have hlow : (1 - 3 * η) * (1 + η) ≤ 1 - η := by nlinarith
    have h1 : (1 - 3 * η) * (a / b) * b' ≤ a' := by
      have hbb : b' / b ≤ 1 + η := (div_le_iff₀ hb).mpr (by linarith)
      calc
        (1 - 3 * η) * (a / b) * b' = a * ((1 - 3 * η) * (b' / b)) := by ring
        _ ≤ a * ((1 - 3 * η) * (1 + η)) := by
              refine mul_le_mul_of_nonneg_left ?_ ha
              exact mul_le_mul_of_nonneg_left hbb (by linarith)
        _ ≤ a * (1 - η) := mul_le_mul_of_nonneg_left hlow ha
        _ ≤ a' := by linarith
    exact (le_div_iff₀ hb').mpr h1
  · have hhi : 1 + η ≤ (1 + 3 * η) * (1 - η) := by nlinarith
    have h2 : a' ≤ (1 + 3 * η) * (a / b) * b' := by
      have hbb : 1 - η ≤ b' / b := (le_div_iff₀ hb).mpr (by linarith)
      calc
        a' ≤ (1 + η) * a := haU
        _ ≤ ((1 + 3 * η) * (1 - η)) * a := mul_le_mul_of_nonneg_right hhi ha
        _ ≤ ((1 + 3 * η) * (b' / b)) * a := by
              refine mul_le_mul_of_nonneg_right ?_ ha
              exact mul_le_mul_of_nonneg_left hbb (by linarith)
        _ = (1 + 3 * η) * (a / b) * b' := by ring
    exact (div_le_iff₀ hb').mpr h2

/-- Pointwise multiplicative `ε`-closeness between finite distributions `P` and target `Q`. -/
def DistMultClose {α : Type} [Fintype α] (ε : ℚ) (P Q : RatDist α) : Prop :=
  ∀ x : α, MultClose ε (Q.p x) (P.p x)

/-- Multiplicative closeness of distributions implies TV distance at most `ε / 2` (hence `≤ ε`). -/
theorem tvDist_le_of_distMultClose {α : Type} [Fintype α] {ε : ℚ}
    {P Q : RatDist α} (h : DistMultClose ε P Q) :
    tvDist P Q ≤ ε / 2 := by
  unfold tvDist l1Dist
  have hl1 : ∑ x : α, |P.p x - Q.p x| ≤ ε := by
    calc
      ∑ x : α, |P.p x - Q.p x|
          ≤ ∑ x : α, ε * Q.p x :=
            Finset.sum_le_sum fun x _ => multClose_iff_abs.mp (h x)
      _ = ε * ∑ x : α, Q.p x := (Finset.mul_sum _ _ _).symm
      _ = ε := by rw [Q.sum_one, mul_one]
  linarith

end StatisticalDistance

/-! ## Section 3: Product Error Accumulation & I.I.D. Concentration -/

section Concentration

/-- Bernoulli's inequality over `ℚ`: `1 - d * η ≤ (1 - η) ^ d` for `η ≤ 1`. -/
theorem one_sub_pow_ge {η : ℚ} (h1 : η ≤ 1) (d : Nat) :
    1 - (d : ℚ) * η ≤ (1 - η) ^ d := by
  induction d with
  | zero => simp
  | succ k ih =>
    have h1m : 0 ≤ 1 - η := by linarith
    calc
      1 - ((k + 1 : Nat) : ℚ) * η = 1 - ((k : ℚ) + 1) * η := by push_cast; ring
      _ ≤ (1 - (k : ℚ) * η) * (1 - η) := by
            have hkη : 0 ≤ (k : ℚ) * η ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg η)
            nlinarith
      _ ≤ (1 - η) ^ k * (1 - η) := mul_le_mul_of_nonneg_right ih h1m
      _ = (1 - η) ^ (k + 1) := by rw [pow_succ]

/-- Hyperbolic upper bound `(1 + η) ^ d ≤ 1 / (1 - d * η)` for `0 ≤ η` and `d * η < 1`. -/
theorem one_add_pow_le_inv {η : ℚ} (h0 : 0 ≤ η) :
    ∀ (d : Nat), (d : ℚ) * η < 1 → (1 + η) ^ d ≤ 1 / (1 - (d : ℚ) * η) := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ k ih =>
    intro hlt
    have hlt_k : (k : ℚ) * η < 1 := by
      have : ((k + 1 : Nat) : ℚ) * η = (k : ℚ) * η + η := by push_cast; ring
      linarith
    have hpos_k : 0 < 1 - (k : ℚ) * η := by linarith
    have hpos_s : 0 < 1 - ((k + 1 : Nat) : ℚ) * η := by linarith
    have hih := ih hlt_k
    have hstep : (1 + η) * (1 - ((k + 1 : Nat) : ℚ) * η) ≤ 1 - (k : ℚ) * η := by
      have : ((k + 1 : Nat) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
      rw [this]
      nlinarith [sq_nonneg η, Nat.cast_nonneg (α := ℚ) k]
    have hdiv : (1 + η) / (1 - (k : ℚ) * η) ≤ 1 / (1 - ((k + 1 : Nat) : ℚ) * η) := by
      rw [div_le_div_iff₀ hpos_k hpos_s, one_mul]
      exact hstep
    calc
      (1 + η) ^ (k + 1) = (1 + η) ^ k * (1 + η) := pow_succ _ _
      _ ≤ (1 / (1 - (k : ℚ) * η)) * (1 + η) := mul_le_mul_of_nonneg_right hih (by linarith)
      _ = (1 + η) / (1 - (k : ℚ) * η) := by ring
      _ ≤ 1 / (1 - ((k + 1 : Nat) : ℚ) * η) := hdiv

/-- Linearized product error upper bound: `(1 + η) ^ d ≤ 1 + 2 * d * η` whenever `d * η ≤ 1 / 2`. -/
theorem one_add_pow_le {η : ℚ} (h0 : 0 ≤ η) (d : Nat) (hsmall : (d : ℚ) * η ≤ 1 / 2) :
    (1 + η) ^ d ≤ 1 + 2 * (d : ℚ) * η := by
  have hlt : (d : ℚ) * η < 1 := by linarith
  have hpos : 0 < 1 - (d : ℚ) * η := by linarith
  calc
    (1 + η) ^ d ≤ 1 / (1 - (d : ℚ) * η) := one_add_pow_le_inv h0 d hlt
    _ ≤ 1 + 2 * (d : ℚ) * η := by
          rw [div_le_iff₀ hpos]
          have hd0 : 0 ≤ (d : ℚ) * η := mul_nonneg (Nat.cast_nonneg d) h0
          nlinarith

private theorem prod_le_prod_rat {ι : Type} (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hgt : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga (ih hft hgt) (Finset.prod_nonneg hft) (le_trans hfa hga)

/-- Product of `MultClose η` approximations over a finite set `s` is `MultClose (2 * s.card * η)`
whenever `0 ≤ η ≤ 1` and `s.card * η ≤ 1 / 2`. -/
theorem prod_multClose {ι : Type} (s : Finset ι) (a b : ι → ℚ) {η : ℚ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1) (hsmall : (s.card : ℚ) * η ≤ 1 / 2)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hclose : ∀ i ∈ s, MultClose η (a i) (b i)) :
    MultClose (2 * (s.card : ℚ) * η) (∏ i ∈ s, a i) (∏ i ∈ s, b i) := by
  have h1m : 0 ≤ 1 - η := by linarith
  have hprod_nonneg : 0 ≤ ∏ i ∈ s, a i := Finset.prod_nonneg ha
  have hlow_pow : (1 - η) ^ s.card * (∏ i ∈ s, a i) ≤ ∏ i ∈ s, b i := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact prod_le_prod_rat s (fun i => (1 - η) * a i) b
      (fun i hi => mul_nonneg h1m (ha i hi)) (fun i hi => (hclose i hi).1)
  have hhi_pow : ∏ i ∈ s, b i ≤ (1 + η) ^ s.card * (∏ i ∈ s, a i) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact prod_le_prod_rat s b (fun i => (1 + η) * a i)
      (fun i hi => le_trans (mul_nonneg h1m (ha i hi)) (hclose i hi).1)
      (fun i hi => (hclose i hi).2)
  have hbern := one_sub_pow_ge h1 s.card
  have hlin := one_add_pow_le h0 s.card hsmall
  have hsc0 : 0 ≤ (s.card : ℚ) * η := mul_nonneg (Nat.cast_nonneg _) h0
  constructor
  · calc
      (1 - 2 * (s.card : ℚ) * η) * (∏ i ∈ s, a i)
          ≤ (1 - (s.card : ℚ) * η) * (∏ i ∈ s, a i) :=
            mul_le_mul_of_nonneg_right (by linarith) hprod_nonneg
      _ ≤ (1 - η) ^ s.card * (∏ i ∈ s, a i) := mul_le_mul_of_nonneg_right hbern hprod_nonneg
      _ ≤ ∏ i ∈ s, b i := hlow_pow
  · calc
      ∏ i ∈ s, b i ≤ (1 + η) ^ s.card * (∏ i ∈ s, a i) := hhi_pow
      _ ≤ (1 + 2 * (s.card : ℚ) * η) * (∏ i ∈ s, a i) :=
            mul_le_mul_of_nonneg_right hlin hprod_nonneg

/-- Empirical mean of `f : α → ℚ` over `N` samples `v : Fin N → α`. -/
def sampleMean {α : Type} (f : α → ℚ) (N : Nat) (v : Fin N → α) : ℚ :=
  (∑ i : Fin N, f (v i)) / (N : ℚ)

/-- Expectation of `sampleMean f N` under `iidDist D N` equals `expect D f` for `0 < N`. -/
theorem expect_iid_sampleMean {α : Type} [Fintype α] (D : RatDist α) (f : α → ℚ)
    {N : Nat} (hN : 0 < N) :
    expect (iidDist D N) (sampleMean f N) = expect D f := by
  have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  unfold sampleMean
  simp_rw [div_eq_mul_inv]
  rw [expect_mul_right, expect_sum]
  have hcoord : ∀ i : Fin N, expect (iidDist D N) (fun v => f (v i)) = expect D f :=
    fun i => expect_iid_coord D i f
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]

/-- Exact variance of `sampleMean f N` under `iidDist D N` equals `variance D f / N` for `0 < N`. -/
theorem variance_iid_sampleMean {α : Type} [Fintype α] (D : RatDist α) (f : α → ℚ)
    {N : Nat} (hN : 0 < N) :
    variance (iidDist D N) (sampleMean f N) = variance D f / (N : ℚ) := by
  have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  let μ := expect D f
  let g : α → ℚ := fun a => f a - μ
  have hg_mean : expect D g = 0 := by
    change expect D (fun a => f a - μ) = 0
    rw [expect_sub, expect_const, sub_self]
  have hdiff : ∀ v : Fin N → α,
      sampleMean f N v - expect (iidDist D N) (sampleMean f N) =
        (∑ i : Fin N, g (v i)) * (N : ℚ)⁻¹ := fun v => by
    rw [expect_iid_sampleMean D f hN]
    unfold sampleMean
    have hsum : ∑ i : Fin N, g (v i) = (∑ i : Fin N, f (v i)) - (N : ℚ) * μ := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsum]
    change (∑ i : Fin N, f (v i)) / (N : ℚ) - μ = ((∑ i : Fin N, f (v i)) - (N : ℚ) * μ) * (N : ℚ)⁻¹
    field_simp [hN_ne]
  unfold variance
  simp_rw [hdiff]
  have hsq : ∀ v : Fin N → α,
      ((∑ i : Fin N, g (v i)) * (N : ℚ)⁻¹) ^ 2 =
        ((N : ℚ)⁻¹ ^ 2) * ∑ i : Fin N, ∑ j : Fin N, g (v i) * g (v j) := fun v => by
    rw [mul_pow, mul_comm _ ((N : ℚ)⁻¹ ^ 2)]
    congr 1
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [hsq]
  rw [expect_mul_left, expect_sum]
  have hinner : ∀ i : Fin N,
      expect (iidDist D N) (fun v => ∑ j : Fin N, g (v i) * g (v j)) =
        expect D (fun a => g a ^ 2) := fun i => by
    rw [expect_sum]
    have hterm : ∀ j : Fin N,
        expect (iidDist D N) (fun v => g (v i) * g (v j)) =
          if j = i then expect D (fun a => g a ^ 2) else 0 := fun j => by
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte]
        have hsq' : (fun v : Fin N → α => g (v j) * g (v j)) = fun v => g (v j) ^ 2 := by
          funext v; ring
        rw [hsq']
        exact expect_iid_coord D j (fun a => g a ^ 2)
      · simp only [hji, ↓reduceIte]
        rw [expect_iid_mul_ne D (Ne.symm hji) g g, hg_mean, zero_mul]
    simp_rw [hterm, Finset.sum_ite_eq']
    simp
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (N : ℚ)⁻¹ ^ 2 * ((N : ℚ) * expect D (fun a => g a ^ 2)) =
      expect D (fun a => g a ^ 2) / (N : ℚ)
  field_simp [hN_ne]

/-- Exact Chebyshev concentration for empirical Bernoulli frequencies under `iidDist D N`:
`Pr[t ≤ |sampleMean (indBool E) N - p|] ≤ p * (1 - p) / (N * t ^ 2)`. -/
theorem iid_bernoulli_chebyshev {α : Type} [Fintype α] (D : RatDist α) (E : α → Bool)
    {N : Nat} (hN : 0 < N) {t : ℚ} (ht : 0 < t) :
    probEvent (iidDist D N) (fun v => decide (t ≤ |sampleMean (indBool E) N v - probEvent D E|)) ≤
      probEvent D E * (1 - probEvent D E) / ((N : ℚ) * t ^ 2) := by
  have hcheb := chebyshev_ineq_div (iidDist D N) (sampleMean (indBool E) N) ht
  rw [expect_iid_sampleMean D (indBool E) hN, expect_indBool,
      variance_iid_sampleMean D (indBool E) hN, variance_indBool] at hcheb
  rw [div_div] at hcheb
  exact hcheb

/-- Simplified upper bound for empirical Bernoulli frequencies:
`Pr[t ≤ |sampleMean (indBool E) N - p|] ≤ p / (N * t ^ 2)`. -/
theorem iid_bernoulli_chebyshev_le_prob {α : Type} [Fintype α] (D : RatDist α) (E : α → Bool)
    {N : Nat} (hN : 0 < N) {t : ℚ} (ht : 0 < t) :
    probEvent (iidDist D N) (fun v => decide (t ≤ |sampleMean (indBool E) N v - probEvent D E|)) ≤
      probEvent D E / ((N : ℚ) * t ^ 2) := by
  have h1 := iid_bernoulli_chebyshev D E hN ht
  have hp0 : 0 ≤ probEvent D E := probEvent_nonneg D E
  have hden : 0 < (N : ℚ) * t ^ 2 := mul_pos (Nat.cast_pos.mpr hN) (sq_pos_of_pos ht)
  have hnum : probEvent D E * (1 - probEvent D E) ≤ probEvent D E := by nlinarith
  exact le_trans h1 (div_le_div_of_nonneg_right hnum (le_of_lt hden))

/-- Count of hits of event `E` across `N` samples `v : Fin N → α`. -/
def hitCount {α : Type} (E : α → Bool) (N : Nat) (v : Fin N → α) : Nat :=
  (Finset.univ.filter (fun i : Fin N => E (v i) = true)).card

/-- `sampleMean (indBool E) N v = hitCount E N v / N`. -/
theorem sampleMean_indBool_eq_hitCount_div {α : Type} (E : α → Bool) (N : Nat)
    (v : Fin N → α) :
    sampleMean (indBool E) N v = (hitCount E N v : ℚ) / (N : ℚ) := by
  unfold sampleMean hitCount indBool
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Exact rational exponential moment of `hitCount E N` under `iidDist D N`:
`E[r ^ hitCount E N] = (1 + (r - 1) * probEvent D E) ^ N`. -/
theorem iid_bernoulli_exp_moment {α : Type} [Fintype α] (D : RatDist α) (E : α → Bool)
    (N : Nat) (r : ℚ) :
    expect (iidDist D N) (fun v => r ^ hitCount E N v) =
      (1 + (r - 1) * probEvent D E) ^ N := by
  have hprod : ∀ v : Fin N → α,
      r ^ hitCount E N v = ∏ i : Fin N, (if E (v i) = true then r else 1) := fun v => by
    unfold hitCount
    rw [← Finset.prod_filter, Finset.prod_const]
  simp_rw [hprod]
  rw [expect_iid_prod D N (fun _ a => if E a = true then r else 1)]
  have hsingle : expect D (fun a => if E a = true then r else 1) =
      1 + (r - 1) * probEvent D E := by
    have hsplit : (fun a => if E a = true then r else 1) =
        fun a => (1 : ℚ) + (r - 1) * indBool E a := by
      funext a; unfold indBool; split_ifs <;> ring
    rw [hsplit, expect_add, expect_const, expect_mul_left, expect_indBool]
  simp_rw [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact rational upper Chernoff tail bound: for `1 < r`,
`Pr[K ≤ hitCount E N] ≤ (1 + (r - 1) * probEvent D E) ^ N / r ^ K`. -/
theorem iid_bernoulli_chernoff_upper {α : Type} [Fintype α] (D : RatDist α) (E : α → Bool)
    (N K : Nat) {r : ℚ} (hr : 1 < r) :
    probEvent (iidDist D N) (fun v => decide (K ≤ hitCount E N v)) ≤
      (1 + (r - 1) * probEvent D E) ^ N / r ^ K := by
  have hr0 : 0 < r := by linarith
  have hmono :
      probEvent (iidDist D N) (fun v => decide (K ≤ hitCount E N v)) ≤
        probEvent (iidDist D N) (fun v => decide (r ^ K ≤ r ^ hitCount E N v)) := by
    refine probEvent_mono (iidDist D N) fun v hv => ?_
    have hk : K ≤ hitCount E N v := of_decide_eq_true hv
    exact decide_eq_true (pow_le_pow_right₀ (le_of_lt hr) hk)
  have hmark := markov_ineq_div (iidDist D N) (fun v => r ^ hitCount E N v)
    (fun v => pow_nonneg (le_of_lt hr0) _) (pow_pos hr0 K)
  rw [iid_bernoulli_exp_moment] at hmark
  exact le_trans hmono hmark

/-- Exponential majority-failure decay for median-of-means amplification: if `probEvent D E ≤ 1 / 4`,
then in `2 * m + 1` independent trials, `Pr[m + 1 ≤ hitCount E (2 * m + 1)] ≤ (1 / 2) * (3 / 4) ^ m`. -/
theorem iid_bernoulli_majority_tail {α : Type} [Fintype α] (D : RatDist α) (E : α → Bool)
    (m : Nat) (hfail : probEvent D E ≤ 1 / 4) :
    probEvent (iidDist D (2 * m + 1)) (fun v => decide (m + 1 ≤ hitCount E (2 * m + 1) v)) ≤
      (1 / 2 : ℚ) * (3 / 4 : ℚ) ^ m := by
  have hch := iid_bernoulli_chernoff_upper D E (2 * m + 1) (m + 1) (r := 3) (by norm_num)
  have hbase : 1 + ((3 : ℚ) - 1) * probEvent D E ≤ 3 / 2 := by linarith
  have hbase0 : 0 ≤ 1 + ((3 : ℚ) - 1) * probEvent D E := by
    have := probEvent_nonneg D E; linarith
  have hpow : (1 + ((3 : ℚ) - 1) * probEvent D E) ^ (2 * m + 1) ≤ (3 / 2 : ℚ) ^ (2 * m + 1) :=
    pow_le_pow_left₀ hbase0 hbase (2 * m + 1)
  have hdiv : (1 + ((3 : ℚ) - 1) * probEvent D E) ^ (2 * m + 1) / (3 : ℚ) ^ (m + 1) ≤
      (3 / 2 : ℚ) ^ (2 * m + 1) / (3 : ℚ) ^ (m + 1) :=
    div_le_div_of_nonneg_right hpow (by positivity)
  have hsimp : (3 / 2 : ℚ) ^ (2 * m + 1) / (3 : ℚ) ^ (m + 1) = (1 / 2 : ℚ) * (3 / 4 : ℚ) ^ m := by
    rw [pow_succ, pow_succ, pow_mul]
    have hsq : ((3 / 2 : ℚ) ^ 2) ^ m = (9 / 4 : ℚ) ^ m := by norm_num
    rw [hsq]
    have h9 : (9 / 4 : ℚ) ^ m = (3 : ℚ) ^ m * (3 / 4 : ℚ) ^ m := by
      rw [← mul_pow]; norm_num
    rw [h9]
    have h3ne : (3 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp [h3ne]
  exact le_trans hch (hsimp ▸ hdiv)

end Concentration

/-! ## Section 4: Self-Reducible Combinatorial Trees and Oracle Specifications -/

section SelfReducibleTrees

/-- A finite self-reducible combinatorial witness tree with bounded branching `branch`.

Every node `x` owns a finite witness set `witnesses x ⊆ Witness` and a nonnegative depth `depth x`.
At a leaf (`depth x = 0`), `witnesses x` contains at most one witness, decided directly by
`leafWitness x`. At every internal node (`0 < depth x`), `witnesses x` is the pairwise-disjoint
union of `witnesses (child x j)` across `j : Fin branch`, with every child strictly shallower. -/
structure SelfReducibleTree (Node Witness : Type) [Fintype Witness] [DecidableEq Witness] where
  -- Maximum branching factor (number of child slots per internal node).
  branch : Nat
  -- Branching factor is positive (`branch ≥ 1`).
  branch_pos : 0 < branch
  -- Depth upper bound for each node (`0` at leaves).
  depth : Node → Nat
  -- Finite witness set `W(x)` associated with node `x`.
  witnesses : Node → Finset Witness
  -- `O(1)` leaf witness decider (`some w` iff `witnesses x = {w}` at a leaf).
  leafWitness : Node → Option Witness
  -- Child transition map for internal nodes.
  child : Node → Fin branch → Node
  -- Leaf characterization: at `depth x = 0`, `witnesses x` equals `(leafWitness x).toFinset`.
  leaf_spec : ∀ x, depth x = 0 → witnesses x = (leafWitness x).toFinset
  -- Strict depth decrease on every child of an internal node.
  child_depth : ∀ x, 0 < depth x → ∀ j : Fin branch, depth (child x j) < depth x
  -- Pairwise disjointness of child witness sets at every internal node.
  child_disjoint : ∀ x, 0 < depth x → ∀ j₁ j₂ : Fin branch, j₁ ≠ j₂ →
    Disjoint (witnesses (child x j₁)) (witnesses (child x j₂))
  -- Exhaustive partitioning of `witnesses x` across its children at every internal node.
  child_biUnion : ∀ x, 0 < depth x →
    witnesses x = Finset.univ.biUnion (fun j : Fin branch => witnesses (child x j))

variable {Node Witness : Type} [Fintype Witness] [DecidableEq Witness]

/-- Witness count `|W(x)|` at node `x`. -/
def SelfReducibleTree.count (T : SelfReducibleTree Node Witness) (x : Node) : Nat :=
  (T.witnesses x).card

/-- Exact branch probability `|W(child x j)| / |W(x)|` at node `x` and child index `j`. -/
def SelfReducibleTree.branchProb (T : SelfReducibleTree Node Witness)
    (x : Node) (j : Fin T.branch) : ℚ :=
  (T.count (T.child x j) : ℚ) / (T.count x : ℚ)

/-- Uniform distribution `Unif(W(x))` on the nonempty witness set of node `x`. -/
def SelfReducibleTree.unifWitness (T : SelfReducibleTree Node Witness)
    (x : Node) (hpos : 0 < T.count x) : RatDist Witness :=
  unifOn (T.witnesses x) (Finset.card_pos.mp hpos)

/-- Decidable indicator testing whether `w` belongs to child `j`'s witness set at node `x`. -/
def SelfReducibleTree.inChild (T : SelfReducibleTree Node Witness)
    (x : Node) (j : Fin T.branch) (w : Witness) : Bool :=
  decide (w ∈ T.witnesses (T.child x j))

/-- At a leaf (`depth x = 0`), `count x` equals `1` if `leafWitness x` is `some`, else `0`. -/
theorem SelfReducibleTree.count_leaf (T : SelfReducibleTree Node Witness) {x : Node}
    (hleaf : T.depth x = 0) :
    T.count x = if (T.leafWitness x).isSome then 1 else 0 := by
  unfold SelfReducibleTree.count
  rw [T.leaf_spec x hleaf]
  cases h : T.leafWitness x <;> simp

/-- At a leaf (`depth x = 0`), `count x ≤ 1`. -/
theorem SelfReducibleTree.count_leaf_le_one (T : SelfReducibleTree Node Witness) {x : Node}
    (hleaf : T.depth x = 0) : T.count x ≤ 1 := by
  rw [T.count_leaf hleaf]
  split_ifs <;> omega

/-- At a leaf with positive count, `count x = 1` and `leafWitness x` gives the unique witness. -/
theorem SelfReducibleTree.leaf_unique_of_pos (T : SelfReducibleTree Node Witness) {x : Node}
    (hleaf : T.depth x = 0) (hpos : 0 < T.count x) :
    ∃ w : Witness, T.leafWitness x = some w ∧ T.witnesses x = {w} ∧ T.count x = 1 := by
  have hw := T.leaf_spec x hleaf
  cases h : T.leafWitness x with
  | none =>
    exfalso
    have h0 : T.count x = 0 := by unfold SelfReducibleTree.count; rw [hw, h]; simp
    omega
  | some w =>
    refine ⟨w, rfl, ?_, ?_⟩
    · rw [hw, h]; simp
    · unfold SelfReducibleTree.count; rw [hw, h]; simp

/-- Every child witness set is a subset of the parent's witness set. -/
theorem SelfReducibleTree.child_witnesses_subset (T : SelfReducibleTree Node Witness)
    {x : Node} (hpos : 0 < T.depth x) (j : Fin T.branch) :
    T.witnesses (T.child x j) ⊆ T.witnesses x := by
  rw [T.child_biUnion x hpos]
  exact Finset.subset_biUnion_of_mem (fun r : Fin T.branch => T.witnesses (T.child x r))
    (Finset.mem_univ j)

/-- Fundamental additive counting identity: `|W(x)| = ∑ j, |W(child x j)|` at internal nodes. -/
theorem SelfReducibleTree.count_eq_sum_children (T : SelfReducibleTree Node Witness)
    {x : Node} (hpos : 0 < T.depth x) :
    T.count x = ∑ j : Fin T.branch, T.count (T.child x j) := by
  unfold SelfReducibleTree.count
  rw [T.child_biUnion x hpos, Finset.card_biUnion]
  intro j₁ _ j₂ _ hne
  exact T.child_disjoint x hpos j₁ j₂ hne

/-- Branch probabilities are nonnegative. -/
theorem SelfReducibleTree.branchProb_nonneg (T : SelfReducibleTree Node Witness)
    (x : Node) (j : Fin T.branch) : 0 ≤ T.branchProb x j := by
  unfold SelfReducibleTree.branchProb
  positivity

/-- Branch probabilities sum to `1` at every nonempty internal node. -/
theorem SelfReducibleTree.sum_branchProb (T : SelfReducibleTree Node Witness)
    {x : Node} (hd : 0 < T.depth x) (hc : 0 < T.count x) :
    ∑ j : Fin T.branch, T.branchProb x j = 1 := by
  unfold SelfReducibleTree.branchProb
  rw [← Finset.sum_div]
  have hsum : (∑ j : Fin T.branch, (T.count (T.child x j) : ℚ)) = (T.count x : ℚ) := by
    rw [← Nat.cast_sum, ← T.count_eq_sum_children hd]
  rw [hsum]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc))

/-- Under `unifWitness T x`, the probability of landing in child `j` equals `branchProb T x j`. -/
theorem SelfReducibleTree.probEvent_unifWitness_inChild (T : SelfReducibleTree Node Witness)
    {x : Node} (hd : 0 < T.depth x) (hc : 0 < T.count x) (j : Fin T.branch) :
    probEvent (T.unifWitness x hc) (T.inChild x j) = T.branchProb x j := by
  unfold SelfReducibleTree.unifWitness SelfReducibleTree.inChild
    SelfReducibleTree.branchProb SelfReducibleTree.count
  exact probEvent_unifOn_subset (T.witnesses x) (T.witnesses (T.child x j))
    (Finset.card_pos.mp hc) (T.child_witnesses_subset hd j)

/-- Exact branch probability distribution on `Fin T.branch` at a nonempty internal node. -/
def SelfReducibleTree.branchDist (T : SelfReducibleTree Node Witness)
    (x : Node) (hd : 0 < T.depth x) (hc : 0 < T.count x) : RatDist (Fin T.branch) where
  p j := T.branchProb x j
  nonneg j := T.branchProb_nonneg x j
  sum_one := T.sum_branchProb hd hc

/-- Pigeonhole heavy-child lemma: at every nonempty internal node `x`, there exists a child `j*`
with `branchProb T x j* ≥ 1 / branch` (equivalently `count x ≤ branch * count (child x j*)`). -/
theorem SelfReducibleTree.exists_heavy_child (T : SelfReducibleTree Node Witness)
    {x : Node} (hd : 0 < T.depth x) (hc : 0 < T.count x) :
    ∃ j : Fin T.branch, (1 : ℚ) / (T.branch : ℚ) ≤ T.branchProb x j := by
  by_contra hnone
  have hlt : ∀ j : Fin T.branch, T.branchProb x j < (1 : ℚ) / (T.branch : ℚ) :=
    fun j => lt_of_not_ge (fun h => hnone ⟨j, h⟩)
  have hsum_lt : ∑ j : Fin T.branch, T.branchProb x j <
      ∑ _j : Fin T.branch, ((1 : ℚ) / (T.branch : ℚ)) := by
    refine Finset.sum_lt_sum_of_nonempty ?_ fun j _ => hlt j
    exact Finset.univ_nonempty_iff.mpr ⟨⟨0, T.branch_pos⟩⟩
  have hne : (T.branch : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt T.branch_pos)
  rw [T.sum_branchProb hd hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one_div_cancel hne] at hsum_lt
  exact lt_irrefl 1 hsum_lt

/-- Node reached from `x` by following a sequence of child indices `path : List (Fin T.branch)`. -/
def SelfReducibleTree.followPath (T : SelfReducibleTree Node Witness) :
    Node → List (Fin T.branch) → Node
  | x, [] => x
  | x, j :: js => T.followPath (T.child x j) js

/-- Product of branch probabilities along a path `js : List (Fin T.branch)` starting at `x`. -/
def SelfReducibleTree.pathBranchProd (T : SelfReducibleTree Node Witness) :
    Node → List (Fin T.branch) → ℚ
  | _, [] => 1
  | x, j :: js => T.branchProb x j * T.pathBranchProd (T.child x j) js

/-- Product of reciprocal branch probabilities `∏ (1 / p_i)` along a path starting at `x`. -/
def SelfReducibleTree.pathInvBranchProd (T : SelfReducibleTree Node Witness) :
    Node → List (Fin T.branch) → ℚ
  | _, [] => 1
  | x, j :: js => (1 / T.branchProb x j) * T.pathInvBranchProd (T.child x j) js

/-- Predicate that every step along `js` from `x` descends from an internal node to a nonempty child
and ends at a leaf of count `1`. -/
def SelfReducibleTree.ValidWitnessPath (T : SelfReducibleTree Node Witness) :
    Node → List (Fin T.branch) → Prop
  | x, [] => T.depth x = 0 ∧ T.count x = 1
  | x, j :: js =>
      0 < T.depth x ∧ 0 < T.count x ∧ 0 < T.count (T.child x j) ∧
        T.ValidWitnessPath (T.child x j) js

/-- **Fundamental Telescoping Identity (Forward):** Along any valid root-to-leaf witness path
`x = x_0 → x_1 → … → x_L`, the product of branch probabilities equals `1 / |W(x)|`. -/
theorem SelfReducibleTree.telescoping_prod_branchProb (T : SelfReducibleTree Node Witness)
    (x : Node) (js : List (Fin T.branch)) (hvalid : T.ValidWitnessPath x js) :
    T.pathBranchProd x js = 1 / (T.count x : ℚ) := by
  induction js generalizing x with
  | nil =>
    rcases hvalid with ⟨_, hc1⟩
    simp [SelfReducibleTree.pathBranchProd, hc1]
  | cons j js ih =>
    rcases hvalid with ⟨_, hcx, hcc, hrest⟩
    simp only [SelfReducibleTree.pathBranchProd, SelfReducibleTree.branchProb]
    rw [ih (T.child x j) hrest]
    have hcx_ne : (T.count x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcx)
    have hcc_ne : (T.count (T.child x j) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcc)
    field_simp [hcx_ne, hcc_ne]

/-- **Fundamental Telescoping Identity (Reciprocal):** Along any valid root-to-leaf witness path
`x = x_0 → x_1 → … → x_L`, `|W(x)| = ∏ (1 / p_i)`. -/
theorem SelfReducibleTree.telescoping_count_eq_prod_inv (T : SelfReducibleTree Node Witness)
    (x : Node) (js : List (Fin T.branch)) (hvalid : T.ValidWitnessPath x js) :
    (T.count x : ℚ) = T.pathInvBranchProd x js := by
  induction js generalizing x with
  | nil =>
    rcases hvalid with ⟨_, hc1⟩
    simp [SelfReducibleTree.pathInvBranchProd, hc1]
  | cons j js ih =>
    rcases hvalid with ⟨_, hcx, hcc, hrest⟩
    simp only [SelfReducibleTree.pathInvBranchProd, SelfReducibleTree.branchProb]
    rw [← ih (T.child x j) hrest]
    have hcx_ne : (T.count x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcx)
    have hcc_ne : (T.count (T.child x j) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcc)
    field_simp [hcx_ne, hcc_ne]

/-- Every witness `w ∈ W(x)` has a valid root-to-leaf path of length at most `depth x` whose
endpoint leaf holds `{w}`. -/
theorem SelfReducibleTree.exists_valid_path_of_mem (T : SelfReducibleTree Node Witness)
    (x : Node) {w : Witness} (hw : w ∈ T.witnesses x) :
    ∃ js : List (Fin T.branch),
      js.length ≤ T.depth x ∧
      T.ValidWitnessPath x js ∧
      T.witnesses (T.followPath x js) = {w} := by
  generalize hd : T.depth x = k
  induction k using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    by_cases h0 : k = 0
    · subst h0
      have hpos : 0 < T.count x := Finset.card_pos.mpr ⟨w, hw⟩
      obtain ⟨w', _, hsing, hc1⟩ := T.leaf_unique_of_pos hd hpos
      have heq : w = w' := by
        rw [hsing, Finset.mem_singleton] at hw
        exact hw
      subst heq
      exact ⟨[], Nat.zero_le _, ⟨hd, hc1⟩, hsing⟩
    · have hdk : 0 < T.depth x := by omega
      have hbi := T.child_biUnion x hdk
      rw [hbi, Finset.mem_biUnion] at hw
      obtain ⟨j, _, hwj⟩ := hw
      have hlt : T.depth (T.child x j) < k := by rw [← hd]; exact T.child_depth x hdk j
      obtain ⟨js, hlen, hval, hleaf⟩ := ih (T.depth (T.child x j)) hlt (T.child x j) hwj rfl
      refine ⟨j :: js, ?_, ?_, hleaf⟩
      · simp only [List.length_cons]; omega
      · refine ⟨hdk, ?_, ?_, hval⟩
        · exact Finset.card_pos.mpr ⟨w, T.child_witnesses_subset hdk j hwj⟩
        · exact Finset.card_pos.mpr ⟨w, hwj⟩

/-- Oracle interface for an `ε`-almost-uniform sampler (`FPAUS` oracle) on `T`: for every
nonempty node `x`, returns a distribution within total-variation distance `ε` of `Unif(W(x))`. -/
structure AlmostUniformSampler (T : SelfReducibleTree Node Witness) (ε : ℚ) where
  -- Sampling distribution returned for each nonempty node `x`.
  sample : (x : Node) → 0 < T.count x → RatDist Witness
  -- Total-variation guarantee `tvDist (sample x _) (unifWitness T x _) ≤ ε`.
  tv_le : ∀ (x : Node) (hpos : 0 < T.count x), tvDist (sample x hpos) (T.unifWitness x hpos) ≤ ε

/-- Oracle interface for a multiplicative `ε`-uniform sampler on `T`: for every nonempty node `x`,
returns a distribution pointwise `MultClose ε` to `Unif(W(x))`. -/
structure MultUniformSampler (T : SelfReducibleTree Node Witness) (ε : ℚ) where
  -- Sampling distribution returned for each nonempty node `x`.
  sample : (x : Node) → 0 < T.count x → RatDist Witness
  -- Multiplicative pointwise uniformity guarantee.
  mult_close : ∀ (x : Node) (hpos : 0 < T.count x),
    DistMultClose ε (sample x hpos) (T.unifWitness x hpos)

/-- Every multiplicative `ε`-uniform sampler is also an `(ε / 2)`-TV almost-uniform sampler. -/
def MultUniformSampler.toAlmostUniform {T : SelfReducibleTree Node Witness} {ε : ℚ}
    (S : MultUniformSampler T ε) : AlmostUniformSampler T (ε / 2) where
  sample := S.sample
  tv_le x hpos := tvDist_le_of_distMultClose (S.mult_close x hpos)

/-- Oracle interface for a randomized `(ε, δ)`-approximate counter (`FPRAS` oracle) on `T`:
at every node `x`, provides a finite probability space `(Ω x, dist x)` and rational estimator
`est x` lying in `[(1 - ε) |W(x)|, (1 + ε) |W(x)|]` with probability at least `1 - δ`. -/
structure ApproxCounter (T : SelfReducibleTree Node Witness) (ε δ : ℚ) where
  -- Finite sample space of internal coin tosses at node `x`.
  Ω : Node → Type
  -- Fintype instance for `Ω x`.
  fintypeΩ : ∀ x, Fintype (Ω x)
  -- Distribution over internal randomness at node `x`.
  dist : ∀ x, @RatDist (Ω x) (fintypeΩ x)
  -- Rational count estimate produced at node `x`.
  est : ∀ x, Ω x → ℚ
  -- Nonnegativity of estimates.
  est_nonneg : ∀ x ω, 0 ≤ est x ω
  -- Success probability guarantee `Pr[MultClose ε |W(x)| (est x)] ≥ 1 - δ`.
  prob_good : ∀ x,
    1 - δ ≤ @probEvent (Ω x) (fintypeΩ x) (dist x)
      (fun ω => decide (MultClose ε (T.count x : ℚ) (est x ω)))

/-- Failure-probability form of `ApproxCounter.prob_good`: `Pr[¬MultClose] ≤ δ`. -/
theorem ApproxCounter.prob_bad_le {T : SelfReducibleTree Node Witness} {ε δ : ℚ}
    (C : ApproxCounter T ε δ) (x : Node) :
    @probEvent (C.Ω x) (C.fintypeΩ x) (C.dist x)
      (fun ω => !decide (MultClose ε (T.count x : ℚ) (C.est x ω))) ≤ δ := by
  have hcompl := @probEvent_compl (C.Ω x) (C.fintypeΩ x) (C.dist x)
    (fun ω => decide (MultClose ε (T.count x : ℚ) (C.est x ω)))
  linarith [C.prob_good x]

/-- A concrete univariate polynomial growth bound `c * (n + 1) ^ k`. -/
structure PolyBound where
  -- Multiplicative constant `c`.
  coeff : Nat
  -- Degree `k`.
  deg : Nat

/-- Evaluation of a `PolyBound` at input size `n`. -/
def PolyBound.eval (P : PolyBound) (n : Nat) : Nat :=
  P.coeff * (n + 1) ^ P.deg

/-- A polynomially balanced family of self-reducible combinatorial relations indexed by `Inst`. -/
structure PolyBalancedSelfReducible where
  -- Instance type.
  Inst : Type
  -- Input size `|x|` of an instance.
  size : Inst → Nat
  -- Node type of the self-reduction tree for each instance.
  Node : Inst → Type
  -- Ambient witness type for each instance.
  Witness : Inst → Type
  -- Fintype instance on witnesses.
  fintypeW : ∀ x, Fintype (Witness x)
  -- DecidableEq instance on witnesses.
  decEqW : ∀ x, DecidableEq (Witness x)
  -- Self-reduction tree associated with instance `x`.
  tree : ∀ x, @SelfReducibleTree (Node x) (Witness x) (fintypeW x) (decEqW x)
  -- Designated root node for instance `x`.
  root : ∀ x, Node x
  -- Polynomial upper bound on root depth `d(x)`.
  depthBound : PolyBound
  -- Polynomial upper bound on branching factor `b(x)`.
  branchBound : PolyBound
  -- Root depth satisfies the polynomial bound.
  depth_le : ∀ x, (tree x).depth (root x) ≤ depthBound.eval (size x)
  -- Branching factor satisfies the polynomial bound.
  branch_le : ∀ x, (tree x).branch ≤ branchBound.eval (size x)

end SelfReducibleTrees

end PNP.JVV86SelfReducibleTreeCore
