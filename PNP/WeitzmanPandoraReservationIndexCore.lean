/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Weitzman (1979) Pandora's Box Reservation-Price Index & Fair-Cap Optimality Core

This module formalizes Martin L. Weitzman's foundational sequential search theorem
(*Econometrica* **47**(3):641–654, 1979, `doi:10.2307/1910412`) for heterogeneous `n`-box
obligatory-inspection Pandora's Box instances over arbitrary finite-support distributions:

1. **Discrete Box Model & Call-Option Surplus (`Section 1`):**
   Defines `DiscreteBox` (nonempty finite support `Fin k`, strictly positive outcome probabilities
   summing to `1`, nonnegative inspection cost `c ≥ 0`), the expected upside surplus
   `upside b σ = ∑ s, b.prob s * max (b.val s - σ) 0`, and its continuity, convexity,
   monotonicity, and exact asymptotic behavior (`upside b σ = b.mean - σ` below `minVal b`,
   `upside b σ = 0` above `maxVal b`).
2. **Existence, Uniqueness, & Comparative Statics of Reservation Price `σ_i` (`Section 2`):**
   Proves `weitzman_reservation_price_exists_unique`: for every `DiscreteBox` with `0 < b.cost`,
   there is a **unique** reservation price `σ_i ∈ ℝ` solving `𝔼[max(X_i - σ_i, 0)] = c_i`,
   together with its exact capped-value identity `𝔼[min(X_i, σ_i)] = 𝔼[X_i] - c_i`, strict
   monotonicity in `c_i`, additive shift equivariance, and risk-loving monotonicity under
   mean-preserving spreads.
3. **Adaptive Obligatory Decision Trees & Exact Fair-Cap Amortization (`Section 3`):**
   Formalizes arbitrary adaptive obligatory-inspection decision trees (`ObligatoryTree`) over
   `n` independent `DiscreteBox`es (`Outcome`, `prodProb`), proves the non-anticipating Wald
   factorization `expected_opened_mul_fn_eq`, and derives the **exact fair-cap amortization
   identity** (`weitzman_fair_cap_amortization`):
   `𝔼[A₀ v₀ + ∑ (A_i X_i - I_i c_i)] = 𝔼[A₀ v₀ + ∑ A_i min(X_i, σ_i)] - ∑ 𝔼[(I_i - A_i) max(X_i - σ_i, 0)]`.
   Concludes the universal adaptive upper bound `expectedUtility t ≤ expectedMaxCap` for every
   valid adaptive decision tree `t`.
4. **Global Adaptive Optimality of Descending-`σ_i` Inspection (`Section 4`):**
   Constructs Weitzman's descending-`σ_i` threshold policy (`weitzmanTree`) for arbitrary `n`
   heterogeneous boxes, proves pointwise zero slack `(I_i - A_i) max(X_i - σ_i, 0) = 0` and
   pointwise max-cap attainment `acceptedCap = max(v₀, max_i min(X_i, σ_i))` on every outcome
   `ω`, establishing **global adaptive decision-tree optimality** (`weitzman_policy_optimal`).
5. **Exhaustive `244`-Tree Rational Witness (`Section 5`):**
   Enumerates all `244` adaptive obligatory decision trees on a `3`-box binary instance
   (`σ = (8, 4, 2)`), verifying by kernel reduction (`decide`/`norm_num`) that Weitzman's rule
   achieves `Utility(Weitzman) = 𝔼[max κ_i] = 21/4`, strictly beating every non-Weitzman-root
   tree (`≤ 39/8 < 21/4`, exact slack `3/8`).

## External Prior-Art Attribution

This formalization treats heterogeneous `n`-box undiscounted terminating Pandora's Box search
and explicitly deducts adjacent single-stream and discounted-MDP formalizations in:
- https://github.com/google-deepmind/formal-papers
  (`PaperLib/Probability/OptimalStopping/ReservationThreshold.lean`: single homogeneous i.i.d.
  renewal-reward stream only);
- https://github.com/facebookresearch/atlas-lean
  (`CSLibExt/Algorithms/Lean/MDP/GittinsIndex.lean`: infinite-horizon discounted Markov bandit
  Gittins index / Weber prevailing-charge proof only). -/

set_option autoImplicit false

namespace PNP.WeitzmanPandoraReservationIndexCore

open scoped BigOperators
open Finset

/-! ## Section 1: Finite-Support Box Model & Expected Upside Surplus -/

/-- A single Pandora's Box with nonempty finite outcome space `Fin k`, real prize values `val`,
strictly positive outcome probabilities `prob` summing to `1`, and nonnegative inspection cost
`cost`. -/
structure DiscreteBox where
  -- Number of distinct outcomes in the support.
  k : ℕ
  -- The support is nonempty.
  hk : 0 < k
  -- Prize value realized at each support outcome.
  val : Fin k → ℝ
  -- Probability mass of each support outcome.
  prob : Fin k → ℝ
  -- Every listed outcome carries strictly positive probability mass.
  prob_pos : ∀ s : Fin k, 0 < prob s
  -- Outcome probabilities sum to `1`.
  prob_sum : ∑ s : Fin k, prob s = 1
  -- Nonnegative inspection cost paid when opening the box.
  cost : ℝ
  -- Inspection cost is nonnegative.
  cost_nonneg : 0 ≤ cost

/-- Canonical nonempty witness for the support index type `Fin b.k`. -/
theorem DiscreteBox.nonemptyFin (b : DiscreteBox) : Nonempty (Fin b.k) :=
  ⟨⟨0, b.hk⟩⟩

/-- Expected prize value `𝔼[X] = ∑ s, p_s · x_s` of a `DiscreteBox`. -/
def DiscreteBox.mean (b : DiscreteBox) : ℝ :=
  ∑ s : Fin b.k, b.prob s * b.val s

/-- Expected call-option / upside surplus `g(σ) = 𝔼[max(X - σ, 0)]` above threshold `σ`. -/
def DiscreteBox.upside (b : DiscreteBox) (σ : ℝ) : ℝ :=
  ∑ s : Fin b.k, b.prob s * max (b.val s - σ) 0

/-- Expected downside / backup surplus `h(σ) = 𝔼[max(σ - X, 0)]` below threshold `σ`. -/
def DiscreteBox.downside (b : DiscreteBox) (σ : ℝ) : ℝ :=
  ∑ s : Fin b.k, b.prob s * max (σ - b.val s) 0

/-- Fair-cap (truncated) value `κ(s, σ) = min(X_s, σ)` at outcome `s` and threshold `σ`. -/
def DiscreteBox.cappedVal (b : DiscreteBox) (σ : ℝ) (s : Fin b.k) : ℝ :=
  min (b.val s) σ

/-- Expected fair-cap value `𝔼[min(X, σ)]` at threshold `σ`. -/
def DiscreteBox.expectedCap (b : DiscreteBox) (σ : ℝ) : ℝ :=
  ∑ s : Fin b.k, b.prob s * b.cappedVal σ s

/-- Maximum prize value attained on the finite support of `b`. -/
noncomputable def DiscreteBox.maxVal (b : DiscreteBox) : ℝ :=
  haveI : Nonempty (Fin b.k) := b.nonemptyFin
  Finset.univ.sup' Finset.univ_nonempty b.val

/-- Minimum prize value attained on the finite support of `b`. -/
noncomputable def DiscreteBox.minVal (b : DiscreteBox) : ℝ :=
  haveI : Nonempty (Fin b.k) := b.nonemptyFin
  Finset.univ.inf' Finset.univ_nonempty b.val

/-- Every support value is bounded above by `b.maxVal`. -/
theorem DiscreteBox.val_le_maxVal (b : DiscreteBox) (s : Fin b.k) : b.val s ≤ b.maxVal := by
  have : Nonempty (Fin b.k) := b.nonemptyFin
  exact Finset.le_sup' b.val (Finset.mem_univ s)

/-- Some support outcome achieves `b.maxVal`. -/
theorem DiscreteBox.exists_val_eq_maxVal (b : DiscreteBox) : ∃ s : Fin b.k, b.val s = b.maxVal := by
  have : Nonempty (Fin b.k) := b.nonemptyFin
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty b.val
  exact ⟨s, hs.symm⟩

/-- Every support value is bounded below by `b.minVal`. -/
theorem DiscreteBox.minVal_le_val (b : DiscreteBox) (s : Fin b.k) : b.minVal ≤ b.val s := by
  have : Nonempty (Fin b.k) := b.nonemptyFin
  exact Finset.inf'_le b.val (Finset.mem_univ s)

/-- Some support outcome achieves `b.minVal`. -/
theorem DiscreteBox.exists_val_eq_minVal (b : DiscreteBox) : ∃ s : Fin b.k, b.val s = b.minVal := by
  have : Nonempty (Fin b.k) := b.nonemptyFin
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty b.val
  exact ⟨s, hs.symm⟩

/-- Pointwise decomposition `x - max(x - σ, 0) = min(x, σ)`. -/
theorem sub_max_sub_zero_eq_min (x σ : ℝ) : x - max (x - σ) 0 = min x σ := by
  rcases le_total x σ with h | h
  · have h1 : x - σ ≤ 0 := by linarith
    rw [max_eq_right h1, min_eq_left h]; ring
  · have h1 : 0 ≤ x - σ := by linarith
    rw [max_eq_left h1, min_eq_right h]; ring

/-- Pointwise put-call parity identity `max(x - σ, 0) - max(σ - x, 0) = x - σ`. -/
theorem upside_sub_downside_pointwise (x σ : ℝ) :
    max (x - σ) 0 - max (σ - x) 0 = x - σ := by
  rcases le_total x σ with h | h
  · have h1 : x - σ ≤ 0 := by linarith
    have h2 : 0 ≤ σ - x := by linarith
    rw [max_eq_right h1, max_eq_left h2]; ring
  · have h1 : 0 ≤ x - σ := by linarith
    have h2 : σ - x ≤ 0 := by linarith
    rw [max_eq_left h1, max_eq_right h2]; ring

/-- Put-call parity in expectation: `𝔼[max(X - σ, 0)] - 𝔼[max(σ - X, 0)] = 𝔼[X] - σ`. -/
theorem DiscreteBox.upside_sub_downside (b : DiscreteBox) (σ : ℝ) :
    b.upside σ - b.downside σ = b.mean - σ := by
  unfold DiscreteBox.upside DiscreteBox.downside DiscreteBox.mean
  rw [← Finset.sum_sub_distrib]
  have h1 : ∀ s : Fin b.k,
      b.prob s * max (b.val s - σ) 0 - b.prob s * max (σ - b.val s) 0 =
        b.prob s * b.val s - b.prob s * σ := fun s => by
    rw [← mul_sub, upside_sub_downside_pointwise, mul_sub]
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, b.prob_sum, one_mul]

/-- Exact capped-value decomposition: `𝔼[min(X, σ)] = 𝔼[X] - 𝔼[max(X - σ, 0)]`. -/
theorem DiscreteBox.expectedCap_eq_mean_sub_upside (b : DiscreteBox) (σ : ℝ) :
    b.expectedCap σ = b.mean - b.upside σ := by
  unfold DiscreteBox.expectedCap DiscreteBox.cappedVal DiscreteBox.mean DiscreteBox.upside
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_sub, sub_max_sub_zero_eq_min]

/-- Expected upside surplus is always nonnegative. -/
theorem DiscreteBox.upside_nonneg (b : DiscreteBox) (σ : ℝ) : 0 ≤ b.upside σ :=
  Finset.sum_nonneg fun s _ => mul_nonneg (le_of_lt (b.prob_pos s)) (le_max_right _ _)

/-- Expected upside surplus vanishes for every `σ ≥ b.maxVal`. -/
theorem DiscreteBox.upside_eq_zero_of_ge_maxVal (b : DiscreteBox) {σ : ℝ}
    (hσ : b.maxVal ≤ σ) : b.upside σ = 0 := by
  unfold DiscreteBox.upside
  refine Finset.sum_eq_zero fun s _ => ?_
  have hle : b.val s - σ ≤ 0 := by linarith [b.val_le_maxVal s]
  rw [max_eq_right hle, mul_zero]

/-- Expected upside surplus equals `b.mean - σ` for every `σ ≤ b.minVal`. -/
theorem DiscreteBox.upside_eq_mean_sub_of_le_minVal (b : DiscreteBox) {σ : ℝ}
    (hσ : σ ≤ b.minVal) : b.upside σ = b.mean - σ := by
  unfold DiscreteBox.upside DiscreteBox.mean
  have h1 : ∀ s : Fin b.k, b.prob s * max (b.val s - σ) 0 = b.prob s * b.val s - b.prob s * σ := by
    intro s
    have hge : 0 ≤ b.val s - σ := by linarith [b.minVal_le_val s]
    rw [max_eq_left hge, mul_sub]
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, b.prob_sum, one_mul]

/-- `b.upside` is antitone (non-increasing) in the threshold `σ`. -/
theorem DiscreteBox.upside_antitone (b : DiscreteBox) {σ₁ σ₂ : ℝ} (h : σ₁ ≤ σ₂) :
    b.upside σ₂ ≤ b.upside σ₁ := by
  unfold DiscreteBox.upside
  refine Finset.sum_le_sum fun s _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (b.prob_pos s))
  exact max_le_max_right 0 (by linarith)

/-- `b.upside` is strictly decreasing whenever `σ₁ < σ₂` and `σ₁ < b.maxVal`. -/
theorem DiscreteBox.upside_strictAnti_of_lt_maxVal (b : DiscreteBox) {σ₁ σ₂ : ℝ}
    (h12 : σ₁ < σ₂) (h1m : σ₁ < b.maxVal) : b.upside σ₂ < b.upside σ₁ := by
  unfold DiscreteBox.upside
  obtain ⟨s₀, hs₀⟩ := b.exists_val_eq_maxVal
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, Finset.mem_univ s₀, ?_⟩
  · exact mul_le_mul_of_nonneg_left (max_le_max_right 0 (by linarith)) (le_of_lt (b.prob_pos s))
  · refine mul_lt_mul_of_pos_left ?_ (b.prob_pos s₀)
    have hpos : 0 < b.val s₀ - σ₁ := by linarith
    rw [max_eq_left (le_of_lt hpos)]
    exact max_lt (by linarith) hpos

/-- `b.upside` is `1`-Lipschitz in `σ`: `|b.upside σ₁ - b.upside σ₂| ≤ |σ₁ - σ₂|`. -/
theorem DiscreteBox.upside_lipschitz (b : DiscreteBox) (σ₁ σ₂ : ℝ) :
    |b.upside σ₁ - b.upside σ₂| ≤ |σ₁ - σ₂| := by
  unfold DiscreteBox.upside
  rw [← Finset.sum_sub_distrib]
  have h1 : ∀ s : Fin b.k,
      |b.prob s * max (b.val s - σ₁) 0 - b.prob s * max (b.val s - σ₂) 0| ≤
        b.prob s * |σ₁ - σ₂| := fun s => by
    rw [← mul_sub, abs_mul, abs_of_pos (b.prob_pos s)]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (b.prob_pos s))
    rw [abs_le]
    constructor
    · have hle : σ₁ - σ₂ ≤ |σ₁ - σ₂| := le_abs_self _
      have h1 : b.val s - σ₂ - (b.val s - σ₁) = σ₁ - σ₂ := by ring
      rcases le_total (b.val s - σ₂) 0 with h2 | h2
      · rw [max_eq_right h2]
        have : (0 : ℝ) ≤ max (b.val s - σ₁) 0 := le_max_right _ _
        have : (0 : ℝ) ≤ |σ₁ - σ₂| := abs_nonneg _
        linarith
      · rw [max_eq_left h2]
        have : b.val s - σ₁ ≤ max (b.val s - σ₁) 0 := le_max_left _ _
        linarith
    · have hle : σ₂ - σ₁ ≤ |σ₁ - σ₂| := by
        rw [abs_sub_comm]; exact le_abs_self _
      rcases le_total (b.val s - σ₁) 0 with h1 | h1
      · rw [max_eq_right h1]
        have : (0 : ℝ) ≤ max (b.val s - σ₂) 0 := le_max_right _ _
        have : (0 : ℝ) ≤ |σ₁ - σ₂| := abs_nonneg _
        linarith
      · rw [max_eq_left h1]
        have : b.val s - σ₂ ≤ max (b.val s - σ₂) 0 := le_max_left _ _
        linarith
  calc
    |∑ s : Fin b.k, (b.prob s * max (b.val s - σ₁) 0 - b.prob s * max (b.val s - σ₂) 0)|
        ≤ ∑ s : Fin b.k, |b.prob s * max (b.val s - σ₁) 0 - b.prob s * max (b.val s - σ₂) 0| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : Fin b.k, b.prob s * |σ₁ - σ₂| := Finset.sum_le_sum fun s _ => h1 s
    _ = (∑ s : Fin b.k, b.prob s) * |σ₁ - σ₂| := (Finset.sum_mul _ _ _).symm
    _ = |σ₁ - σ₂| := by rw [b.prob_sum, one_mul]

/-- `b.upside` is convex in `σ : ℝ`: for any `t ∈ [0, 1]`,
`g(t σ₁ + (1 - t) σ₂) ≤ t g(σ₁) + (1 - t) g(σ₂)`. -/
theorem DiscreteBox.upside_convex (b : DiscreteBox) {σ₁ σ₂ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    b.upside (t * σ₁ + (1 - t) * σ₂) ≤ t * b.upside σ₁ + (1 - t) * b.upside σ₂ := by
  unfold DiscreteBox.upside
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have hp : 0 ≤ b.prob s := le_of_lt (b.prob_pos s)
  have h1t : 0 ≤ 1 - t := by linarith
  have hpt : max (b.val s - (t * σ₁ + (1 - t) * σ₂)) 0 ≤
      t * max (b.val s - σ₁) 0 + (1 - t) * max (b.val s - σ₂) 0 := by
    apply max_le
    · have ha : b.val s - σ₁ ≤ max (b.val s - σ₁) 0 := le_max_left _ _
      have hb : b.val s - σ₂ ≤ max (b.val s - σ₂) 0 := le_max_left _ _
      nlinarith
    · exact add_nonneg (mul_nonneg ht0 (le_max_right _ _)) (mul_nonneg h1t (le_max_right _ _))
  calc
    b.prob s * max (b.val s - (t * σ₁ + (1 - t) * σ₂)) 0
        ≤ b.prob s * (t * max (b.val s - σ₁) 0 + (1 - t) * max (b.val s - σ₂) 0) :=
          mul_le_mul_of_nonneg_left hpt hp
    _ = t * (b.prob s * max (b.val s - σ₁) 0) + (1 - t) * (b.prob s * max (b.val s - σ₂) 0) := by
          ring

/-- `b.upside σ ≥ b.mean - σ` for every `σ : ℝ`. -/
theorem DiscreteBox.mean_sub_le_upside (b : DiscreteBox) (σ : ℝ) : b.mean - σ ≤ b.upside σ := by
  have h := b.upside_sub_downside σ
  have hd : 0 ≤ b.downside σ :=
    Finset.sum_nonneg fun s _ => mul_nonneg (le_of_lt (b.prob_pos s)) (le_max_right _ _)
  linarith

/-! ## Section 2: Existence, Uniqueness, & Comparative Statics of Weitzman's `σ_i` -/

/-- Characterization predicate: `σ` is Weitzman's reservation price of box `b` when
`𝔼[max(X - σ, 0)] = c` (and for the degenerate zero-cost case `c = 0`, `σ = b.maxVal`). -/
def DiscreteBox.IsReservationPrice (b : DiscreteBox) (σ : ℝ) : Prop :=
  if b.cost = 0 then σ = b.maxVal else b.upside σ = b.cost

/-- **Weitzman (1979) Existence & Uniqueness Theorem (`weitzman_reservation_price_exists_unique`):**
For every finite-support `DiscreteBox` `b` with strictly positive inspection cost `0 < b.cost`,
there exists a **unique** real reservation price `σ` solving `𝔼[max(X - σ, 0)] = b.cost`.
Moreover, `σ < b.maxVal` and `b.mean - b.cost ≤ σ`. -/
theorem weitzman_reservation_price_exists_unique (b : DiscreteBox) (hc : 0 < b.cost) :
    ∃! σ : ℝ, b.upside σ = b.cost := by
  classical
  let vals : Finset ℝ := Finset.univ.image b.val
  let V : Finset ℝ := vals.filter (fun v => b.upside v ≤ b.cost)
  have hV_ne : V.Nonempty := by
    obtain ⟨s₀, hs₀⟩ := b.exists_val_eq_maxVal
    refine ⟨b.maxVal, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨s₀, Finset.mem_univ _, hs₀⟩, ?_⟩⟩
    rw [b.upside_eq_zero_of_ge_maxVal le_rfl]
    exact le_of_lt hc
  let vHi : ℝ := V.min' hV_ne
  have hvHi_mem : vHi ∈ V := Finset.min'_mem V hV_ne
  have hvHi_up : b.upside vHi ≤ b.cost := (Finset.mem_filter.mp hvHi_mem).2
  have hvHi_in_vals : vHi ∈ vals := (Finset.mem_filter.mp hvHi_mem).1
  have hvHi_min : ∀ v ∈ vals, b.upside v ≤ b.cost → vHi ≤ v := fun v hv hup =>
    Finset.min'_le V v (Finset.mem_filter.mpr ⟨hv, hup⟩)
  let Sabove : Finset (Fin b.k) := Finset.univ.filter (fun s => vHi ≤ b.val s)
  have hSabove_ne : Sabove.Nonempty := by
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hvHi_in_vals
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs ▸ le_rfl⟩⟩
  let P : ℝ := ∑ s ∈ Sabove, b.prob s
  have hP_pos : 0 < P :=
    Finset.sum_pos (fun s _ => b.prob_pos s) hSabove_ne
  let σ : ℝ := ((∑ s ∈ Sabove, b.prob s * b.val s) - b.cost) / P
  have hup_vHi_eq : b.upside vHi = (∑ s ∈ Sabove, b.prob s * b.val s) - P * vHi := by
    unfold DiscreteBox.upside
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s => vHi ≤ b.val s)]
    have hlow : ∑ s ∈ Finset.univ.filter (fun s => ¬ vHi ≤ b.val s),
        b.prob s * max (b.val s - vHi) 0 = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      have hlt : b.val s < vHi := not_le.mp (Finset.mem_filter.mp hs).2
      rw [max_eq_right (by linarith), mul_zero]
    have hhigh : ∑ s ∈ Sabove, b.prob s * max (b.val s - vHi) 0 =
        (∑ s ∈ Sabove, b.prob s * b.val s) - P * vHi := by
      have h1 : ∀ s ∈ Sabove,
          b.prob s * max (b.val s - vHi) 0 = b.prob s * b.val s - b.prob s * vHi := fun s hs => by
        have hge : vHi ≤ b.val s := (Finset.mem_filter.mp hs).2
        rw [max_eq_left (by linarith), mul_sub]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hhigh, hlow, add_zero]
  have hσ_le_vHi : σ ≤ vHi := by
    dsimp only [σ]
    rw [div_le_iff₀ hP_pos]
    linarith
  have hbelow_lt_σ : ∀ s : Fin b.k, ¬ vHi ≤ b.val s → b.val s < σ := by
    intro s hnot
    let B : Finset ℝ := vals.filter (fun v => v < vHi)
    have hB_ne : B.Nonempty :=
      ⟨b.val s, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩,
        not_le.mp hnot⟩⟩
    let vLo : ℝ := B.max' hB_ne
    have hvLo_mem : vLo ∈ B := Finset.max'_mem B hB_ne
    have hvLo_lt : vLo < vHi := (Finset.mem_filter.mp hvLo_mem).2
    have hvLo_vals : vLo ∈ vals := (Finset.mem_filter.mp hvLo_mem).1
    have hvs_le_vLo : b.val s ≤ vLo :=
      Finset.le_max' B (b.val s)
        (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩, not_le.mp hnot⟩)
    have hup_vLo_gt : b.cost < b.upside vLo := by
      by_contra hle
      push Not at hle
      have := hvHi_min vLo hvLo_vals hle
      linarith
    have hup_vLo_eq : b.upside vLo = (∑ t ∈ Sabove, b.prob t * b.val t) - P * vLo := by
      unfold DiscreteBox.upside
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t => vHi ≤ b.val t)]
      have hlow : ∑ t ∈ Finset.univ.filter (fun t => ¬ vHi ≤ b.val t),
          b.prob t * max (b.val t - vLo) 0 = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have ht_lt : b.val t < vHi := not_le.mp (Finset.mem_filter.mp ht).2
        have ht_le : b.val t ≤ vLo :=
          Finset.le_max' B (b.val t)
            (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩, ht_lt⟩)
        rw [max_eq_right (by linarith), mul_zero]
      have hhigh : ∑ t ∈ Sabove, b.prob t * max (b.val t - vLo) 0 =
          (∑ t ∈ Sabove, b.prob t * b.val t) - P * vLo := by
        have h1 : ∀ t ∈ Sabove,
            b.prob t * max (b.val t - vLo) 0 = b.prob t * b.val t - b.prob t * vLo := fun t ht => by
          have hge : vHi ≤ b.val t := (Finset.mem_filter.mp ht).2
          rw [max_eq_left (by linarith), mul_sub]
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hhigh, hlow, add_zero]
    have hvLo_lt_σ : vLo < σ := by
      dsimp only [σ]
      rw [lt_div_iff₀ hP_pos]
      linarith
    exact lt_of_le_of_lt hvs_le_vLo hvLo_lt_σ
  have hσ_solves : b.upside σ = b.cost := by
    unfold DiscreteBox.upside
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s => vHi ≤ b.val s)]
    have hlow : ∑ s ∈ Finset.univ.filter (fun s => ¬ vHi ≤ b.val s),
        b.prob s * max (b.val s - σ) 0 = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      have hlt : b.val s < σ := hbelow_lt_σ s (Finset.mem_filter.mp hs).2
      rw [max_eq_right (by linarith), mul_zero]
    have hhigh : ∑ s ∈ Sabove, b.prob s * max (b.val s - σ) 0 =
        (∑ s ∈ Sabove, b.prob s * b.val s) - P * σ := by
      have h1 : ∀ s ∈ Sabove,
          b.prob s * max (b.val s - σ) 0 = b.prob s * b.val s - b.prob s * σ := fun s hs => by
        have hge : vHi ≤ b.val s := (Finset.mem_filter.mp hs).2
        rw [max_eq_left (by linarith), mul_sub]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hhigh, hlow, add_zero]
    dsimp only [σ]
    have hP_ne : P ≠ 0 := ne_of_gt hP_pos
    field_simp [hP_ne]
    ring
  refine ⟨σ, hσ_solves, fun σ' hσ' => ?_⟩
  have hσ_lt : σ < b.maxVal := by
    by_contra hge
    push Not at hge
    have hz := b.upside_eq_zero_of_ge_maxVal hge
    linarith
  have hσ'_lt : σ' < b.maxVal := by
    by_contra hge
    push Not at hge
    have hz := b.upside_eq_zero_of_ge_maxVal hge
    linarith
  rcases lt_trichotomy σ' σ with hlt | heq | hgt
  · have := b.upside_strictAnti_of_lt_maxVal hlt hσ'_lt
    linarith
  · exact heq
  · have := b.upside_strictAnti_of_lt_maxVal hgt hσ_lt
    linarith

/-- Existence and uniqueness of `IsReservationPrice` for every `DiscreteBox` (including `c = 0`). -/
theorem DiscreteBox.existsUnique_isReservationPrice (b : DiscreteBox) :
    ∃! σ : ℝ, b.IsReservationPrice σ := by
  by_cases hc : b.cost = 0
  · refine ⟨b.maxVal, ?_, fun σ' hσ' => ?_⟩
    · simp [DiscreteBox.IsReservationPrice, hc]
    · simpa [DiscreteBox.IsReservationPrice, hc] using hσ'
  · have hpos : 0 < b.cost := lt_of_le_of_ne b.cost_nonneg (Ne.symm hc)
    obtain ⟨σ, hσ, huniq⟩ := weitzman_reservation_price_exists_unique b hpos
    refine ⟨σ, ?_, fun σ' hσ' => ?_⟩
    · simpa [DiscreteBox.IsReservationPrice, hc] using hσ
    · exact huniq σ' (by simpa [DiscreteBox.IsReservationPrice, hc] using hσ')

/-- Canonical Weitzman reservation price `σ_i` of a `DiscreteBox` (defined for all `c ≥ 0`). -/
noncomputable def DiscreteBox.reservationPrice (b : DiscreteBox) : ℝ :=
  Classical.choose b.existsUnique_isReservationPrice

/-- `b.reservationPrice` satisfies `b.IsReservationPrice`. -/
theorem DiscreteBox.isReservationPrice_reservationPrice (b : DiscreteBox) :
    b.IsReservationPrice b.reservationPrice :=
  (Classical.choose_spec b.existsUnique_isReservationPrice).1

/-- `b.reservationPrice` satisfies the defining reservation-price equation `𝔼[max(X - σ, 0)] = c`
for every `DiscreteBox` (both `c > 0` and `c = 0`). -/
theorem DiscreteBox.upside_reservationPrice (b : DiscreteBox) :
    b.upside b.reservationPrice = b.cost := by
  have h := b.isReservationPrice_reservationPrice
  unfold DiscreteBox.IsReservationPrice at h
  by_cases hc : b.cost = 0
  · simp only [hc, ↓reduceIte] at h
    rw [h, hc]
    exact b.upside_eq_zero_of_ge_maxVal le_rfl
  · simp only [hc, ↓reduceIte] at h
    exact h

/-- For `b.cost > 0`, any `σ` solving `b.upside σ = b.cost` equals `b.reservationPrice`. -/
theorem DiscreteBox.eq_reservationPrice_of_upside (b : DiscreteBox) (hc : 0 < b.cost) {σ : ℝ}
    (hσ : b.upside σ = b.cost) : σ = b.reservationPrice := by
  have hspec := (Classical.choose_spec b.existsUnique_isReservationPrice).2
  apply hspec σ
  unfold DiscreteBox.IsReservationPrice
  have hne : b.cost ≠ 0 := ne_of_gt hc
  simp [hne, hσ]

/-- When `b.cost = 0`, `b.reservationPrice = b.maxVal`. -/
theorem DiscreteBox.reservationPrice_of_cost_zero (b : DiscreteBox) (hc : b.cost = 0) :
    b.reservationPrice = b.maxVal := by
  have h := b.isReservationPrice_reservationPrice
  simpa [DiscreteBox.IsReservationPrice, hc] using h

/-- For every `DiscreteBox`, `b.reservationPrice ≤ b.maxVal` (strictly `<` when `0 < b.cost`). -/
theorem DiscreteBox.reservationPrice_le_maxVal (b : DiscreteBox) :
    b.reservationPrice ≤ b.maxVal := by
  by_cases hc : b.cost = 0
  · rw [b.reservationPrice_of_cost_zero hc]
  · have hpos : 0 < b.cost := lt_of_le_of_ne b.cost_nonneg (Ne.symm hc)
    by_contra hgt
    push Not at hgt
    have hz := b.upside_eq_zero_of_ge_maxVal (le_of_lt hgt)
    have hu := b.upside_reservationPrice
    linarith

/-- For `0 < b.cost`, `b.reservationPrice < b.maxVal`. -/
theorem DiscreteBox.reservationPrice_lt_maxVal (b : DiscreteBox) (hc : 0 < b.cost) :
    b.reservationPrice < b.maxVal := by
  by_contra hge
  push Not at hge
  have hz := b.upside_eq_zero_of_ge_maxVal hge
  have hu := b.upside_reservationPrice
  linarith

/-- **Expected Fair-Cap Identity:** `𝔼[min(X, σ)] = 𝔼[X] - c` at `σ = b.reservationPrice`. -/
theorem DiscreteBox.expectedCap_reservationPrice (b : DiscreteBox) :
    b.expectedCap b.reservationPrice = b.mean - b.cost := by
  rw [b.expectedCap_eq_mean_sub_upside, b.upside_reservationPrice]

/-- Lower bound on reservation price: `𝔼[X] - c ≤ σ`. -/
theorem DiscreteBox.mean_sub_cost_le_reservationPrice (b : DiscreteBox) :
    b.mean - b.cost ≤ b.reservationPrice := by
  have h1 := b.mean_sub_le_upside b.reservationPrice
  rw [b.upside_reservationPrice] at h1
  linarith

/-- **Comparative Statics — Cost Monotonicity:** Raising inspection cost strictly lowers the
reservation price `σ`. -/
theorem reservationPrice_strictAnti_in_cost (b₁ b₂ : DiscreteBox)
    (hk : b₁.k = b₂.k)
    (hval : ∀ s : Fin b₁.k, b₁.val s = b₂.val (s.cast hk))
    (hprob : ∀ s : Fin b₁.k, b₁.prob s = b₂.prob (s.cast hk))
    (hcost : b₁.cost < b₂.cost) :
    b₂.reservationPrice < b₁.reservationPrice := by
  have hup_eq : ∀ σ : ℝ, b₁.upside σ = b₂.upside σ := fun σ => by
    unfold DiscreteBox.upside
    refine Finset.sum_equiv (Fin.castOrderIso hk).toEquiv (fun _ => by simp) fun s _ => ?_
    simp [hval s, hprob s]
  have hc2 : 0 < b₂.cost := lt_of_le_of_lt b₁.cost_nonneg hcost
  by_contra hge
  push Not at hge
  have hanti := b₂.upside_antitone hge
  rw [← hup_eq b₁.reservationPrice, b₁.upside_reservationPrice, b₂.upside_reservationPrice] at hanti
  linarith

/-- Shift every prize value of box `b` by a constant `a : ℝ` (preserving probabilities and cost). -/
def DiscreteBox.shift (b : DiscreteBox) (a : ℝ) : DiscreteBox where
  k := b.k
  hk := b.hk
  val s := b.val s + a
  prob := b.prob
  prob_pos := b.prob_pos
  prob_sum := b.prob_sum
  cost := b.cost
  cost_nonneg := b.cost_nonneg

/-- **Comparative Statics — Shift Equivariance:** Shifting all prize values by `+a` shifts the
reservation price by `+a`. -/
theorem DiscreteBox.reservationPrice_shift (b : DiscreteBox) (a : ℝ) :
    (b.shift a).reservationPrice = b.reservationPrice + a := by
  by_cases hc : b.cost = 0
  · have hmax : (b.shift a).maxVal = b.maxVal + a := by
      have : Nonempty (Fin b.k) := b.nonemptyFin
      apply le_antisymm
      · obtain ⟨s, hs⟩ := (b.shift a).exists_val_eq_maxVal
        rw [← hs]
        have hle : b.val s ≤ b.maxVal := b.val_le_maxVal s
        change b.val s + a ≤ b.maxVal + a
        linarith
      · obtain ⟨s, hs⟩ := b.exists_val_eq_maxVal
        rw [← hs]
        exact (b.shift a).val_le_maxVal s
    rw [(b.shift a).reservationPrice_of_cost_zero hc, b.reservationPrice_of_cost_zero hc, hmax]
  · have hpos : 0 < b.cost := lt_of_le_of_ne b.cost_nonneg (Ne.symm hc)
    symm
    apply (b.shift a).eq_reservationPrice_of_upside hpos
    have heq : (b.shift a).upside (b.reservationPrice + a) = b.upside b.reservationPrice := by
      unfold DiscreteBox.upside DiscreteBox.shift
      refine Finset.sum_congr rfl fun s _ => ?_
      have hsub : b.val s + a - (b.reservationPrice + a) = b.val s - b.reservationPrice := by ring
      rw [hsub]
    rw [heq, b.upside_reservationPrice]
    rfl

/-- **Comparative Statics — Risk-Loving (Mean-Preserving Spread) Monotonicity:**
If box `b₂` dominates box `b₁` in convex-call order (`∀ σ, b₁.upside σ ≤ b₂.upside σ`, which
holds for every mean-preserving spread / second-order stochastically dominated shift) at the same
cost `0 < c`, then `b₁.reservationPrice ≤ b₂.reservationPrice`. -/
theorem reservationPrice_le_of_upside_le (b₁ b₂ : DiscreteBox) (hc : b₁.cost = b₂.cost)
    (hpos : 0 < b₁.cost) (hdom : ∀ σ : ℝ, b₁.upside σ ≤ b₂.upside σ) :
    b₁.reservationPrice ≤ b₂.reservationPrice := by
  by_contra hgt
  push Not at hgt
  have hlt2 : b₂.reservationPrice < b₂.maxVal :=
    b₂.reservationPrice_lt_maxVal (hc ▸ hpos)
  have hstrict := b₂.upside_strictAnti_of_lt_maxVal hgt hlt2
  have hle := hdom b₁.reservationPrice
  rw [b₁.upside_reservationPrice] at hle
  rw [b₂.upside_reservationPrice] at hstrict
  linarith

/-! ## Section 3: Adaptive Obligatory Decision Trees & Exact Fair-Cap Amortization -/

/-- Joint realization space `Ω = ∏ i, Fin (boxes i).k` for `n` independent `DiscreteBox`es. -/
abbrev Outcome {n : ℕ} (boxes : Fin n → DiscreteBox) :=
  (i : Fin n) → Fin (boxes i).k

/-- Product probability mass `∏ i, (boxes i).prob (ω i)` on the joint outcome space `Outcome`. -/
def prodProb {n : ℕ} (boxes : Fin n → DiscreteBox) (ω : Outcome boxes) : ℝ :=
  ∏ i : Fin n, (boxes i).prob (ω i)

/-- Every joint outcome has strictly positive product probability. -/
theorem prodProb_pos {n : ℕ} (boxes : Fin n → DiscreteBox) (ω : Outcome boxes) :
    0 < prodProb boxes ω :=
  Finset.prod_pos fun i _ => (boxes i).prob_pos (ω i)

/-- Product probabilities sum to `1` over the entire joint outcome space. -/
theorem sum_prodProb {n : ℕ} (boxes : Fin n → DiscreteBox) :
    ∑ ω : Outcome boxes, prodProb boxes ω = 1 := by
  unfold prodProb
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => (boxes i).prob_sum

/-- Marginal expectation of a single-coordinate function `f (ω i)` equals the box expectation. -/
theorem sum_prodProb_coord {n : ℕ} (boxes : Fin n → DiscreteBox) (i : Fin n)
    (f : Fin (boxes i).k → ℝ) :
    ∑ ω : Outcome boxes, prodProb boxes ω * f (ω i) =
      ∑ s : Fin (boxes i).k, (boxes i).prob s * f s := by
  classical
  let g : (j : Fin n) → Fin (boxes j).k → ℝ := fun j s =>
    if h : j = i then (boxes j).prob s * f (h ▸ s) else (boxes j).prob s
  have hterm : ∀ ω : Outcome boxes,
      prodProb boxes ω * f (ω i) = ∏ j : Fin n, g j (ω j) := fun ω => by
    unfold prodProb
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (boxes j).prob (ω j)) (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => g j (ω j)) (Finset.mem_univ i)]
    have hi : g i (ω i) = (boxes i).prob (ω i) * f (ω i) := by simp [g]
    have hrest : ∏ j ∈ Finset.univ.erase i, g j (ω j) =
        ∏ j ∈ Finset.univ.erase i, (boxes j).prob (ω j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [g, hne]
    rw [hi, hrest]; ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => ∑ s : Fin (boxes j).k, g j s)
    (Finset.mem_univ i)]
  have hi : (∑ s : Fin (boxes i).k, g i s) = ∑ s : Fin (boxes i).k, (boxes i).prob s * f s := by
    refine Finset.sum_congr rfl fun s _ => by simp [g]
  have hrest : ∏ j ∈ Finset.univ.erase i, ∑ s : Fin (boxes j).k, g j s = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hgj : ∀ s, g j s = (boxes j).prob s := fun s => by simp [g, hne]
    simp_rw [hgj]
    exact (boxes j).prob_sum
  rw [hi, hrest, mul_one]

/-- Factorizing an expectation over `Outcome boxes` when a function `h` does not depend on
coordinate `j` (for any fixed `s₀ : Fin (boxes j).k`). -/
theorem sum_prodProb_of_indep_coord {n : ℕ} (boxes : Fin n → DiscreteBox) (j : Fin n)
    (h : Outcome boxes → ℝ) (p : Fin (boxes j).k → ℝ)
    (hindep : ∀ ω s, h (Function.update ω j s) = h ω) :
    ∑ ω : Outcome boxes, prodProb boxes ω * p (ω j) * h ω =
      (∑ s : Fin (boxes j).k, (boxes j).prob s * p s) *
        (∑ ω : Outcome boxes, prodProb boxes ω * h ω) := by
  classical
  let e : Outcome boxes ≃ Fin (boxes j).k × ((i : {x : Fin n // x ≠ j}) → Fin (boxes i.1).k) :=
    Equiv.piSplitAt j (fun i => Fin (boxes i).k)
  have hprob_split : ∀ (s : Fin (boxes j).k)
      (r : (i : {x : Fin n // x ≠ j}) → Fin (boxes i.1).k),
      prodProb boxes (e.symm (s, r)) =
        (boxes j).prob s * ∏ i : {x : Fin n // x ≠ j}, (boxes i.1).prob (r i) := fun s r => by
    unfold prodProb
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => (boxes i).prob (e.symm (s, r) i)) (Finset.mem_univ j)]
    have hj : e.symm (s, r) j = s := by simp [e]
    rw [hj]
    congr 1
    refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun b _ => ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
      fun i hi => ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    have hval : e.symm (s, r) i = r ⟨i, hne⟩ := by
      simp [e, Equiv.piSplitAt_symm_apply, hne]
    rw [hval]
  let s₀ : Fin (boxes j).k := ⟨0, (boxes j).hk⟩
  have hh_eq : ∀ (s : Fin (boxes j).k)
      (r : (i : {x : Fin n // x ≠ j}) → Fin (boxes i.1).k),
      h (e.symm (s, r)) = h (e.symm (s₀, r)) := fun s r => by
    have hupd : Function.update (e.symm (s₀, r)) j s = e.symm (s, r) := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [e]
      · simp only [Function.update_of_ne hi, e, Equiv.piSplitAt_symm_apply]
        split_ifs
        rfl
    rw [← hupd, hindep]
  have hrewrite : ∀ (q : Fin (boxes j).k → ℝ),
      ∑ ω : Outcome boxes, prodProb boxes ω * q (ω j) * h ω =
        (∑ s : Fin (boxes j).k, (boxes j).prob s * q s) *
          (∑ r : (i : {x : Fin n // x ≠ j}) → Fin (boxes i.1).k,
            (∏ i : {x : Fin n // x ≠ j}, (boxes i.1).prob (r i)) * h (e.symm (s₀, r))) := fun q => by
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type]
    simp_rw [hprob_split]
    have hcoord : ∀ s r, e.symm (s, r) j = s := fun s r => by simp [e]
    simp_rw [hcoord, hh_eq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  have h1 := hrewrite p
  have h2 := hrewrite (fun _ => 1)
  simp only [mul_one, (boxes j).prob_sum, one_mul] at h2
  rw [h1, h2]

/-- An adaptive obligatory-inspection decision tree over `n` boxes with outcome spaces `k i`:
either stop and claim the highest revealed prize (or outside option `v₀`), or inspect box `i`
and branch adaptively on the observed outcome `s : Fin (k i)`. -/
inductive ObligatoryTree (n : ℕ) (k : Fin n → ℕ) where
  -- Terminate search and claim the best observed value (or outside option).
  | stop
  -- Pay cost `c_i`, observe `X_i = s`, and follow subtree `cont s`.
  | openBox (i : Fin n) (cont : Fin (k i) → ObligatoryTree n k)

/-- Validity predicate: `t.Valid S` holds when `t` only opens boxes in `S` and never re-opens
an already inspected box along any execution path. -/
def ObligatoryTree.Valid {n : ℕ} {k : Fin n → ℕ} :
    Finset (Fin n) → ObligatoryTree n k → Prop
  | _, .stop => True
  | S, .openBox i cont => i ∈ S ∧ ∀ s, ObligatoryTree.Valid (S.erase i) (cont s)

/-- Inspection indicator `I_i(t, ω) ∈ {0, 1}`: `1` iff tree `t` opens box `i` on outcome `ω`. -/
def ObligatoryTree.openedInd {n : ℕ} {boxes : Fin n → DiscreteBox} :
    ObligatoryTree n (fun i => (boxes i).k) → Outcome boxes → Fin n → ℝ
  | .stop, _, _ => 0
  | .openBox j cont, ω, i =>
      if i = j then 1 else ObligatoryTree.openedInd (cont (ω j)) ω i

/-- Boolean flag: does tree `t` open box `i` along outcome `ω`? -/
def ObligatoryTree.isOpened {n : ℕ} {boxes : Fin n → DiscreteBox} :
    ObligatoryTree n (fun i => (boxes i).k) → Outcome boxes → Fin n → Bool
  | .stop, _, _ => false
  | .openBox j cont, ω, i =>
      decide (i = j) || ObligatoryTree.isOpened (cont (ω j)) ω i

/-- Equivalence between `openedInd` and `isOpened`. -/
theorem ObligatoryTree.openedInd_eq_ite {n : ℕ} {boxes : Fin n → DiscreteBox}
    (t : ObligatoryTree n (fun i => (boxes i).k)) (ω : Outcome boxes) (i : Fin n) :
    t.openedInd ω i = if t.isOpened ω i then 1 else 0 := by
  induction t with
  | stop => simp [ObligatoryTree.openedInd, ObligatoryTree.isOpened]
  | openBox j cont ih =>
      unfold ObligatoryTree.openedInd ObligatoryTree.isOpened
      by_cases h : i = j
      · simp [h]
      · simp [h, ih (ω j)]

/-- `Valid S t` guarantees `t.openedInd ω i = 0` for any box `i ∉ S`. -/
theorem ObligatoryTree.openedInd_eq_zero_of_not_mem {n : ℕ} {boxes : Fin n → DiscreteBox}
    {S : Finset (Fin n)} {t : ObligatoryTree n (fun i => (boxes i).k)}
    (hv : t.Valid S) (ω : Outcome boxes) {i : Fin n} (hi : i ∉ S) :
    t.openedInd ω i = 0 := by
  induction t generalizing S with
  | stop => rfl
  | openBox j cont ih =>
      rcases hv with ⟨hj, hcont⟩
      have hne : i ≠ j := fun heq => hi (heq ▸ hj)
      simp only [ObligatoryTree.openedInd, hne, ↓reduceIte]
      exact ih (ω j) (hcont (ω j)) (fun hmem => hi (Finset.mem_erase.mp hmem).2)

/-- `Valid S t` guarantees `t.openedInd ω i` is completely independent of `ω j` whenever `j ∉ S`. -/
theorem ObligatoryTree.openedInd_update_of_not_mem {n : ℕ} {boxes : Fin n → DiscreteBox}
    {S : Finset (Fin n)} {t : ObligatoryTree n (fun i => (boxes i).k)}
    (hv : t.Valid S) (ω : Outcome boxes) (i j : Fin n) (s : Fin (boxes j).k) (hj : j ∉ S) :
    t.openedInd (Function.update ω j s) i = t.openedInd ω i := by
  induction t generalizing S with
  | stop => rfl
  | openBox m cont ih =>
      rcases hv with ⟨hm, hcont⟩
      have hmj : m ≠ j := fun heq => hj (heq ▸ hm)
      simp only [ObligatoryTree.openedInd, Function.update_of_ne hmj]
      by_cases him : i = m
      · simp [him]
      · simp only [him, ↓reduceIte]
        exact ih (ω m) (hcont (ω m)) (fun hmem => hj (Finset.mem_erase.mp hmem).2)

/-- **Non-Anticipating Wald Factorization (`expected_opened_mul_fn_eq`):**
For every valid adaptive decision tree `t`, every box `i`, and every function `f` of box `i`'s
realization, the inspection indicator `I_i(t, ω)` is independent of `ω i`:
`𝔼[I_i · f(X_i)] = 𝔼[I_i] · 𝔼[f(X_i)]`. -/
theorem expected_opened_mul_fn_eq {n : ℕ} (boxes : Fin n → DiscreteBox)
    {S : Finset (Fin n)} {t : ObligatoryTree n (fun j => (boxes j).k)}
    (hv : t.Valid S) (i : Fin n) (f : Fin (boxes i).k → ℝ) :
    ∑ ω : Outcome boxes, prodProb boxes ω * t.openedInd ω i * f (ω i) =
      (∑ ω : Outcome boxes, prodProb boxes ω * t.openedInd ω i) *
        (∑ s : Fin (boxes i).k, (boxes i).prob s * f s) := by
  classical
  induction t generalizing S with
  | stop =>
      simp [ObligatoryTree.openedInd]
  | openBox j cont ih =>
      rcases hv with ⟨hj, hcont⟩
      by_cases hij : i = j
      · subst hij
        have h1 : ∀ ω : Outcome boxes,
            ObligatoryTree.openedInd (.openBox i cont) ω i = 1 := fun _ => by
          simp [ObligatoryTree.openedInd]
        simp_rw [h1, mul_one]
        rw [sum_prodProb, one_mul]
        exact sum_prodProb_coord boxes i f
      · have hsplit : ∀ ω : Outcome boxes,
            ObligatoryTree.openedInd (.openBox j cont) ω i =
              ∑ s : Fin (boxes j).k, (if ω j = s then (1 : ℝ) else 0) *
                (cont s).openedInd ω i := fun ω => by
          simp only [ObligatoryTree.openedInd, hij, ↓reduceIte]
          rw [Finset.sum_eq_single (ω j)]
          · simp
          · intro s _ hs; simp [Ne.symm hs]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        have hL : ∑ ω : Outcome boxes,
              prodProb boxes ω * ObligatoryTree.openedInd (.openBox j cont) ω i * f (ω i) =
            ∑ s : Fin (boxes j).k,
              (boxes j).prob s *
                (∑ ω : Outcome boxes, prodProb boxes ω * (cont s).openedInd ω i * f (ω i)) := by
          simp_rw [hsplit, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hind : ∀ ω u,
              ((cont s).openedInd (Function.update ω j u) i * f (Function.update ω j u i)) =
                ((cont s).openedInd ω i * f (ω i)) := fun ω u => by
            rw [ObligatoryTree.openedInd_update_of_not_mem (hcont s) ω i j u
                  (Finset.notMem_erase j S),
                Function.update_of_ne hij]
          have hfac := sum_prodProb_of_indep_coord boxes j
            (fun ω => (cont s).openedInd ω i * f (ω i))
            (fun u => if u = s then 1 else 0) hind
          have hp_s : (∑ u : Fin (boxes j).k, (boxes j).prob u * (if u = s then (1 : ℝ) else 0)) =
              (boxes j).prob s := by
            rw [Finset.sum_eq_single s]
            · simp
            · intro u _ hu; simp [hu]
            · intro habs; exact absurd (Finset.mem_univ _) habs
          rw [hp_s] at hfac
          have hlhs : ∑ ω : Outcome boxes,
              prodProb boxes ω * ((if ω j = s then (1 : ℝ) else 0) * (cont s).openedInd ω i) *
                f (ω i) =
              ∑ ω : Outcome boxes,
                prodProb boxes ω * (if ω j = s then (1 : ℝ) else 0) *
                  ((cont s).openedInd ω i * f (ω i)) := by
            refine Finset.sum_congr rfl fun ω _ => by ring
          have hrhs : ∑ ω : Outcome boxes,
              prodProb boxes ω * ((cont s).openedInd ω i * f (ω i)) =
              ∑ ω : Outcome boxes, prodProb boxes ω * (cont s).openedInd ω i * f (ω i) := by
            refine Finset.sum_congr rfl fun ω _ => by ring
          rw [hlhs, hfac, hrhs, Finset.mul_sum]
        have hR : ∑ ω : Outcome boxes,
              prodProb boxes ω * ObligatoryTree.openedInd (.openBox j cont) ω i =
            ∑ s : Fin (boxes j).k,
              (boxes j).prob s *
                (∑ ω : Outcome boxes, prodProb boxes ω * (cont s).openedInd ω i) := by
          simp_rw [hsplit, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hind : ∀ ω u,
              (cont s).openedInd (Function.update ω j u) i = (cont s).openedInd ω i :=
            fun ω u => ObligatoryTree.openedInd_update_of_not_mem (hcont s) ω i j u
              (Finset.notMem_erase j S)
          have hfac := sum_prodProb_of_indep_coord boxes j
            (fun ω => (cont s).openedInd ω i) (fun u => if u = s then 1 else 0) hind
          have hp_s : (∑ u : Fin (boxes j).k, (boxes j).prob u * (if u = s then (1 : ℝ) else 0)) =
              (boxes j).prob s := by
            rw [Finset.sum_eq_single s]
            · simp
            · intro u _ hu; simp [hu]
            · intro habs; exact absurd (Finset.mem_univ _) habs
          rw [hp_s] at hfac
          have hlhs : ∑ ω : Outcome boxes,
              prodProb boxes ω * ((if ω j = s then (1 : ℝ) else 0) * (cont s).openedInd ω i) =
              ∑ ω : Outcome boxes,
                prodProb boxes ω * (if ω j = s then (1 : ℝ) else 0) * (cont s).openedInd ω i := by
            refine Finset.sum_congr rfl fun ω _ => by ring
          rw [hlhs, hfac, Finset.mul_sum]
        rw [hL, hR, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [ih s (hcont s), mul_assoc]

/-- Running winner state `(curBest, curWinner)`: `curWinner = none` means outside option `v₀` is
currently best; `curWinner = some i` means opened box `i` is currently best. -/
noncomputable def ObligatoryTree.runWinner {n : ℕ} (boxes : Fin n → DiscreteBox)
    (t : ObligatoryTree n (fun i => (boxes i).k)) (ω : Outcome boxes)
    (curBest : ℝ) (curWin : Option (Fin n)) : ℝ × Option (Fin n) :=
  match t with
  | .stop => (curBest, curWin)
  | .openBox j cont =>
      let v := (boxes j).val (ω j)
      if curBest < v then
        ObligatoryTree.runWinner boxes (cont (ω j)) ω v (some j)
      else
        ObligatoryTree.runWinner boxes (cont (ω j)) ω curBest curWin

/-- Winning prize value achieved by tree `t` on outcome `ω` starting from outside option `v₀`. -/
noncomputable def ObligatoryTree.claimedVal {n : ℕ} (boxes : Fin n → DiscreteBox)
    (t : ObligatoryTree n (fun i => (boxes i).k)) (ω : Outcome boxes) (v₀ : ℝ) : ℝ :=
  (t.runWinner boxes ω v₀ none).1

/-- Winning box (if any) accepted by tree `t` on outcome `ω` starting from outside option `v₀`. -/
noncomputable def ObligatoryTree.acceptedBox {n : ℕ} (boxes : Fin n → DiscreteBox)
    (t : ObligatoryTree n (fun i => (boxes i).k)) (ω : Outcome boxes) (v₀ : ℝ) : Option (Fin n) :=
  (t.runWinner boxes ω v₀ none).2

/-- Acceptance indicator `A_i(t, ω, v₀) ∈ {0, 1}`: `1` iff box `i` is the accepted winner. -/
noncomputable def ObligatoryTree.acceptedInd {n : ℕ} (boxes : Fin n → DiscreteBox)
    (t : ObligatoryTree n (fun i => (boxes i).k)) (ω : Outcome boxes) (v₀ : ℝ) (i : Fin n) : ℝ :=
  if t.acceptedBox boxes ω v₀ = some i then 1 else 0

/-- Outside-option acceptance indicator `A₀(t, ω, v₀) ∈ {0, 1}`: `1` iff `v₀` is claimed. -/
noncomputable def ObligatoryTree.outsideInd {n : ℕ} (boxes : Fin n → DiscreteBox)
    (t : ObligatoryTree n (fun i => (boxes i).k)) (ω : Outcome boxes) (v₀ : ℝ) : ℝ :=
  if t.acceptedBox boxes ω v₀ = none then 1 else 0

/-- Total inspection cost paid by tree `t` on outcome `ω`: `∑ i, I_i(t, ω) · c_i`. -/
def ObligatoryTree.totalCost {n : ℕ} (boxes : Fin n → DiscreteBox)
    (t : ObligatoryTree n (fun i => (boxes i).k)) (ω : Outcome boxes) : ℝ :=
  ∑ i : Fin n, t.openedInd ω i * (boxes i).cost

/-- Expected net utility `𝔼[claimedVal - totalCost]` of tree `t` from outside option `v₀`. -/
noncomputable def ObligatoryTree.expectedUtility {n : ℕ} (boxes : Fin n → DiscreteBox)
    (t : ObligatoryTree n (fun i => (boxes i).k)) (v₀ : ℝ) : ℝ :=
  ∑ ω : Outcome boxes, prodProb boxes ω * (t.claimedVal boxes ω v₀ - t.totalCost boxes ω)

/-- Invariant of `runWinner`: if the initial winner is `none` with value `v₀` (or `some i` with
value `X_i` and `i` already opened), then the final winner matches its value and is opened. -/
private theorem runWinner_invariant {n : ℕ} (boxes : Fin n → DiscreteBox)
    (t : ObligatoryTree n (fun i => (boxes i).k)) (ω : Outcome boxes)
    (curBest : ℝ) (curWin : Option (Fin n)) (v₀ : ℝ)
    (hinit : match curWin with
      | none => curBest = v₀
      | some i => curBest = (boxes i).val (ω i)) :
    (match (t.runWinner boxes ω curBest curWin).2 with
      | none => (t.runWinner boxes ω curBest curWin).1 = v₀
      | some i => (t.runWinner boxes ω curBest curWin).1 = (boxes i).val (ω i)) ∧
    (∀ i, (t.runWinner boxes ω curBest curWin).2 = some i →
      curWin = some i ∨ t.openedInd ω i = 1) := by
  induction t generalizing curBest curWin with
  | stop =>
      exact ⟨hinit, fun i hi => Or.inl hi⟩
  | openBox j cont ih =>
      dsimp only [ObligatoryTree.runWinner]
      split_ifs with hlt
      · have hsub := ih (ω j) ((boxes j).val (ω j)) (some j) rfl
        refine ⟨hsub.1, fun i hi => ?_⟩
        rcases hsub.2 i hi with heq | hopen
        · injection heq with heqi
          subst heqi
          exact Or.inr (by simp [ObligatoryTree.openedInd])
        · right
          by_cases hij : i = j
          · simp [ObligatoryTree.openedInd, hij]
          · simp [ObligatoryTree.openedInd, hij, hopen]
      · have hsub := ih (ω j) curBest curWin hinit
        refine ⟨hsub.1, fun i hi => ?_⟩
        rcases hsub.2 i hi with heq | hopen
        · exact Or.inl heq
        · right
          by_cases hij : i = j
          · simp [ObligatoryTree.openedInd, hij]
          · simp [ObligatoryTree.openedInd, hij, hopen]

/-- Obligatory feasibility: whenever box `i` is accepted (`A_i = 1`), box `i` was inspected
(`I_i = 1`), so `A_i ≤ I_i`. -/
theorem ObligatoryTree.acceptedInd_le_openedInd {n : ℕ} (boxes : Fin n → DiscreteBox)
    (t : ObligatoryTree n (fun i => (boxes i).k)) (ω : Outcome boxes) (v₀ : ℝ) (i : Fin n) :
    t.acceptedInd boxes ω v₀ i ≤ t.openedInd ω i := by
  unfold ObligatoryTree.acceptedInd ObligatoryTree.acceptedBox
  split_ifs with hacc
  · have hinv := (runWinner_invariant boxes t ω v₀ none v₀ rfl).2 i hacc
    rcases hinv with hnone | hopen
    · cases hnone
    · linarith
  · rw [ObligatoryTree.openedInd_eq_ite]
    split_ifs <;> norm_num

/-- Exact pointwise decomposition of `claimedVal` in terms of `outsideInd` and `acceptedInd`:
`claimedVal = A₀ · v₀ + ∑ i, A_i · X_i`. -/
theorem ObligatoryTree.claimedVal_eq_sum {n : ℕ} (boxes : Fin n → DiscreteBox)
    (t : ObligatoryTree n (fun i => (boxes i).k)) (ω : Outcome boxes) (v₀ : ℝ) :
    t.claimedVal boxes ω v₀ =
      t.outsideInd boxes ω v₀ * v₀ +
        ∑ i : Fin n, t.acceptedInd boxes ω v₀ i * (boxes i).val (ω i) := by
  have hinv := (runWinner_invariant boxes t ω v₀ none v₀ rfl).1
  unfold ObligatoryTree.claimedVal ObligatoryTree.outsideInd ObligatoryTree.acceptedInd
    ObligatoryTree.acceptedBox
  cases hwin : (t.runWinner boxes ω v₀ none).2 with
  | none =>
      rw [hwin] at hinv
      simp [hinv]
  | some j =>
      rw [hwin] at hinv
      simp only [reduceCtorEq, ↓reduceIte, zero_mul, zero_add, Option.some.injEq]
      rw [Finset.sum_eq_single j]
      · simp [hinv]
      · intro i _ hij; simp [Ne.symm hij]
      · intro habs; exact absurd (Finset.mem_univ j) habs

/-- Pointwise fair-cap payoff `A₀ · v₀ + ∑ i, A_i · min(X_i, σ_i)`. -/
noncomputable def ObligatoryTree.acceptedCap {n : ℕ} (boxes : Fin n → DiscreteBox)
    (t : ObligatoryTree n (fun i => (boxes i).k)) (σ : Fin n → ℝ)
    (ω : Outcome boxes) (v₀ : ℝ) : ℝ :=
  t.outsideInd boxes ω v₀ * v₀ +
    ∑ i : Fin n, t.acceptedInd boxes ω v₀ i * min ((boxes i).val (ω i)) (σ i)

/-- Pointwise Weitzman/KWW amortization slack `∑ i, (I_i - A_i) · max(X_i - σ_i, 0) ≥ 0`. -/
noncomputable def ObligatoryTree.amortizationSlack {n : ℕ} (boxes : Fin n → DiscreteBox)
    (t : ObligatoryTree n (fun i => (boxes i).k)) (σ : Fin n → ℝ)
    (ω : Outcome boxes) (v₀ : ℝ) : ℝ :=
  ∑ i : Fin n,
    (t.openedInd ω i - t.acceptedInd boxes ω v₀ i) * max ((boxes i).val (ω i) - σ i) 0

/-- Amortization slack is pointwise nonnegative for every obligatory tree `t`. -/
theorem ObligatoryTree.amortizationSlack_nonneg {n : ℕ} (boxes : Fin n → DiscreteBox)
    (t : ObligatoryTree n (fun i => (boxes i).k)) (σ : Fin n → ℝ)
    (ω : Outcome boxes) (v₀ : ℝ) :
    0 ≤ t.amortizationSlack boxes σ ω v₀ := by
  unfold ObligatoryTree.amortizationSlack
  refine Finset.sum_nonneg fun i _ => ?_
  have hle := t.acceptedInd_le_openedInd boxes ω v₀ i
  exact mul_nonneg (by linarith) (le_max_right _ _)

/-- **Exact Fair-Cap Amortization Identity (`weitzman_fair_cap_amortization`):**
For every valid adaptive obligatory decision tree `t` over `n` independent `DiscreteBox`es and
every `σ` solving `𝔼[max(X_i - σ_i, 0)] = c_i`:
`𝔼[A₀ v₀ + ∑ (A_i X_i - I_i c_i)] = 𝔼[A₀ v₀ + ∑ A_i min(X_i, σ_i)] - 𝔼[∑ (I_i - A_i) max(X_i - σ_i, 0)]`. -/
theorem weitzman_fair_cap_amortization {n : ℕ} (boxes : Fin n → DiscreteBox)
    {t : ObligatoryTree n (fun i => (boxes i).k)} (hv : t.Valid Finset.univ)
    (σ : Fin n → ℝ) (hσ : ∀ i, (boxes i).upside (σ i) = (boxes i).cost) (v₀ : ℝ) :
    t.expectedUtility boxes v₀ =
      (∑ ω : Outcome boxes, prodProb boxes ω * t.acceptedCap boxes σ ω v₀) -
        (∑ ω : Outcome boxes, prodProb boxes ω * t.amortizationSlack boxes σ ω v₀) := by
  have hcost_eq :
      ∑ ω : Outcome boxes, prodProb boxes ω * t.totalCost boxes ω =
        ∑ ω : Outcome boxes, prodProb boxes ω *
          (∑ i : Fin n, t.openedInd ω i * max ((boxes i).val (ω i) - σ i) 0) := by
    unfold ObligatoryTree.totalCost
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hwald := expected_opened_mul_fn_eq boxes hv i (fun s => max ((boxes i).val s - σ i) 0)
    have hu : (∑ s : Fin (boxes i).k, (boxes i).prob s * max ((boxes i).val s - σ i) 0) =
        (boxes i).cost := hσ i
    rw [hu] at hwald
    calc
      ∑ ω : Outcome boxes, prodProb boxes ω * (t.openedInd ω i * (boxes i).cost)
          = (∑ ω : Outcome boxes, prodProb boxes ω * t.openedInd ω i) * (boxes i).cost := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun ω _ => by ring
      _ = ∑ ω : Outcome boxes,
            prodProb boxes ω * t.openedInd ω i * max ((boxes i).val (ω i) - σ i) 0 := hwald.symm
      _ = ∑ ω : Outcome boxes,
            prodProb boxes ω * (t.openedInd ω i * max ((boxes i).val (ω i) - σ i) 0) := by
              refine Finset.sum_congr rfl fun ω _ => by ring
  unfold ObligatoryTree.expectedUtility
  have hsplit : ∑ ω : Outcome boxes, prodProb boxes ω * (t.claimedVal boxes ω v₀ - t.totalCost boxes ω) =
      (∑ ω : Outcome boxes, prodProb boxes ω * t.claimedVal boxes ω v₀) -
        (∑ ω : Outcome boxes, prodProb boxes ω * t.totalCost boxes ω) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hsplit, hcost_eq, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← mul_sub, ← mul_sub]
  congr 1
  rw [t.claimedVal_eq_sum boxes ω v₀]
  unfold ObligatoryTree.acceptedCap ObligatoryTree.amortizationSlack
  have hsum :
      (∑ i : Fin n, t.acceptedInd boxes ω v₀ i * (boxes i).val (ω i)) -
        (∑ i : Fin n, t.openedInd ω i * max ((boxes i).val (ω i) - σ i) 0) =
      (∑ i : Fin n, t.acceptedInd boxes ω v₀ i * min ((boxes i).val (ω i)) (σ i)) -
        (∑ i : Fin n,
          (t.openedInd ω i - t.acceptedInd boxes ω v₀ i) * max ((boxes i).val (ω i) - σ i) 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_max_sub_zero_eq_min ((boxes i).val (ω i)) (σ i)]
    ring
  linarith

/-- Pointwise maximum fair cap `max(v₀, max_i min(X_i(ω), σ_i))`. -/
def maxCapVal {n : ℕ} (boxes : Fin n → DiscreteBox) (σ : Fin n → ℝ)
    (ω : Outcome boxes) (v₀ : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n)).fold max v₀ (fun i => min ((boxes i).val (ω i)) (σ i))

/-- `v₀ ≤ maxCapVal`. -/
theorem le_maxCapVal_base {n : ℕ} (boxes : Fin n → DiscreteBox) (σ : Fin n → ℝ)
    (ω : Outcome boxes) (v₀ : ℝ) : v₀ ≤ maxCapVal boxes σ ω v₀ := by
  unfold maxCapVal
  have haux : ∀ (S : Finset (Fin n)),
      v₀ ≤ S.fold max v₀ (fun i => min ((boxes i).val (ω i)) (σ i)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        exact le_trans ih (le_max_right _ _)
  exact haux Finset.univ

/-- For every box `i`, `min(X_i(ω), σ_i) ≤ maxCapVal`. -/
theorem cap_le_maxCapVal {n : ℕ} (boxes : Fin n → DiscreteBox) (σ : Fin n → ℝ)
    (ω : Outcome boxes) (v₀ : ℝ) (i : Fin n) :
    min ((boxes i).val (ω i)) (σ i) ≤ maxCapVal boxes σ ω v₀ := by
  unfold maxCapVal
  have haux : ∀ (S : Finset (Fin n)), i ∈ S →
      min ((boxes i).val (ω i)) (σ i) ≤
        S.fold max v₀ (fun j => min ((boxes j).val (ω j)) (σ j)) := by
    intro S hmem
    induction S using Finset.induction_on with
    | empty => cases hmem
    | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hmem with rfl | hms
        · exact le_max_left _ _
        · exact le_trans (ih hms) (le_max_right _ _)
  exact haux Finset.univ (Finset.mem_univ i)

/-- If `v₀ ≤ M` and every `min(X_i(ω), σ_i) ≤ M`, then `maxCapVal ≤ M`. -/
theorem maxCapVal_le {n : ℕ} (boxes : Fin n → DiscreteBox) (σ : Fin n → ℝ)
    (ω : Outcome boxes) (v₀ M : ℝ) (hv : v₀ ≤ M)
    (hcap : ∀ i : Fin n, min ((boxes i).val (ω i)) (σ i) ≤ M) :
    maxCapVal boxes σ ω v₀ ≤ M := by
  unfold maxCapVal
  have haux : ∀ (S : Finset (Fin n)),
      S.fold max v₀ (fun i => min ((boxes i).val (ω i)) (σ i)) ≤ M := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hv
    | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        exact max_le (hcap a) ih
  exact haux Finset.univ

/-- Pointwise accepted-cap bound: `acceptedCap t ≤ maxCapVal` on every outcome `ω`. -/
theorem ObligatoryTree.acceptedCap_le_maxCapVal {n : ℕ} (boxes : Fin n → DiscreteBox)
    (t : ObligatoryTree n (fun i => (boxes i).k)) (σ : Fin n → ℝ)
    (ω : Outcome boxes) (v₀ : ℝ) :
    t.acceptedCap boxes σ ω v₀ ≤ maxCapVal boxes σ ω v₀ := by
  unfold ObligatoryTree.acceptedCap ObligatoryTree.outsideInd ObligatoryTree.acceptedInd
    ObligatoryTree.acceptedBox
  cases hwin : (t.runWinner boxes ω v₀ none).2 with
  | none =>
      simp only [↓reduceIte, one_mul, reduceCtorEq, zero_mul, Finset.sum_const_zero, add_zero]
      exact le_maxCapVal_base boxes σ ω v₀
  | some j =>
      simp only [reduceCtorEq, ↓reduceIte, zero_mul, zero_add, Option.some.injEq]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, one_mul]
        exact cap_le_maxCapVal boxes σ ω v₀ j
      · intro i _ hij; simp [Ne.symm hij]
      · intro habs; exact absurd (Finset.mem_univ j) habs

/-- Expected maximum fair cap `𝔼[max(v₀, max_i min(X_i, σ_i))]` (the Weitzman upper benchmark). -/
def expectedMaxCap {n : ℕ} (boxes : Fin n → DiscreteBox) (σ : Fin n → ℝ) (v₀ : ℝ) : ℝ :=
  ∑ ω : Outcome boxes, prodProb boxes ω * maxCapVal boxes σ ω v₀

/-- **Universal Adaptive Upper Bound (`weitzman_upper_bound`):**
Every valid adaptive obligatory-inspection decision tree `t` has expected net utility at most
`𝔼[max(v₀, max_i min(X_i, σ_i))]`. -/
theorem weitzman_upper_bound {n : ℕ} (boxes : Fin n → DiscreteBox)
    {t : ObligatoryTree n (fun i => (boxes i).k)} (hv : t.Valid Finset.univ)
    (σ : Fin n → ℝ) (hσ : ∀ i, (boxes i).upside (σ i) = (boxes i).cost) (v₀ : ℝ) :
    t.expectedUtility boxes v₀ ≤ expectedMaxCap boxes σ v₀ := by
  rw [weitzman_fair_cap_amortization boxes hv σ hσ v₀]
  have hslack : 0 ≤ ∑ ω : Outcome boxes, prodProb boxes ω * t.amortizationSlack boxes σ ω v₀ :=
    Finset.sum_nonneg fun ω _ =>
      mul_nonneg (le_of_lt (prodProb_pos boxes ω)) (t.amortizationSlack_nonneg boxes σ ω v₀)
  have hcap : ∑ ω : Outcome boxes, prodProb boxes ω * t.acceptedCap boxes σ ω v₀ ≤
      expectedMaxCap boxes σ v₀ :=
    Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (t.acceptedCap_le_maxCapVal boxes σ ω v₀)
        (le_of_lt (prodProb_pos boxes ω))
  linarith

/-! ## Section 4: Global Adaptive Optimality of Weitzman's Descending-`σ_i` Rule -/

/-- Construct Weitzman's descending-`σ` threshold decision tree along a remaining ordered list
`rem` of boxes, starting from current best revealed value `curBest`. At each box `i` in `rem`:
if `curBest < σ i`, inspect `i` and continue with `max curBest X_i`; otherwise stop immediately. -/
noncomputable def weitzmanTreeFrom {n : ℕ} (boxes : Fin n → DiscreteBox) (σ : Fin n → ℝ) :
    List (Fin n) → ℝ → ObligatoryTree n (fun i => (boxes i).k)
  | [], _ => .stop
  | i :: rest, curBest =>
      if curBest < σ i then
        .openBox i fun s => weitzmanTreeFrom boxes σ rest (max curBest ((boxes i).val s))
      else
        .stop

/-- `weitzmanTreeFrom` is valid on any `S` containing the duplicate-free list `rem`. -/
theorem weitzmanTreeFrom_valid {n : ℕ} (boxes : Fin n → DiscreteBox) (σ : Fin n → ℝ) :
    ∀ (rem : List (Fin n)) (S : Finset (Fin n)) (curBest : ℝ),
      rem.Nodup → (∀ j ∈ rem, j ∈ S) →
        (weitzmanTreeFrom boxes σ rem curBest).Valid S
  | [], _, _, _, _ => trivial
  | i :: rest, S, curBest, hnd, hsub => by
      dsimp only [weitzmanTreeFrom]
      split_ifs with hlt
      · rcases List.nodup_cons.mp hnd with ⟨hni, hnd_rest⟩
        refine ⟨hsub i List.mem_cons_self, fun s => ?_⟩
        exact weitzmanTreeFrom_valid boxes σ rest (S.erase i) _ hnd_rest fun j hj =>
          Finset.mem_erase.mpr ⟨fun heq => hni (heq ▸ hj), hsub j (List.mem_cons_of_mem i hj)⟩
      · trivial

/-- Exact trace invariant of `weitzmanTreeFrom` with predecessor-index ordering
`∀ j ∈ rem, σ j ≤ σ w` when `curWin = some w`:
when `rem` is sorted in non-increasing order of `σ`, along every outcome `ω`:
1. Every remaining box `i ∈ rem` opened with `σ i < X_i` is immediately accepted (`final.2 = some i`),
   ensuring pointwise zero amortization slack;
2. The final accepted fair cap dominates both the current incumbent cap and `min(X_j, σ_j)` for
   every `j ∈ rem`. -/
theorem weitzmanTreeFrom_trace_exact {n : ℕ} (boxes : Fin n → DiscreteBox)
    (σ : Fin n → ℝ) (ω : Outcome boxes) :
    ∀ (rem : List (Fin n)) (curBest : ℝ) (curWin : Option (Fin n)),
      rem.Nodup →
      rem.Pairwise (fun a b => σ b ≤ σ a) →
      (match curWin with
        | none => True
        | some w => curBest = (boxes w).val (ω w) ∧ ∀ j ∈ rem, σ j ≤ σ w) →
      let t := weitzmanTreeFrom boxes σ rem curBest
      let final := t.runWinner boxes ω curBest curWin
      let finalCap : ℝ := match final.2 with
        | none => final.1
        | some w => min ((boxes w).val (ω w)) (σ w)
      (∀ i ∈ rem, t.openedInd ω i = 1 → σ i < (boxes i).val (ω i) → final.2 = some i) ∧
      (match curWin with
        | none => curBest
        | some w => min ((boxes w).val (ω w)) (σ w)) ≤ finalCap ∧
      (∀ j ∈ rem, min ((boxes j).val (ω j)) (σ j) ≤ finalCap) := by
  intro rem
  induction rem with
  | nil =>
      intro curBest curWin _ _ _
      dsimp only [weitzmanTreeFrom, ObligatoryTree.runWinner]
      exact ⟨fun _ hi => (by cases hi), le_rfl, fun _ hj => (by cases hj)⟩
  | cons i rest ih =>
      intro curBest curWin hnd hpw hcur
      rcases List.nodup_cons.mp hnd with ⟨hni, hnd_rest⟩
      rcases List.pairwise_cons.mp hpw with ⟨hi_ge, hpw_rest⟩
      dsimp only [weitzmanTreeFrom]
      by_cases hlt : curBest < σ i
      · simp only [hlt, ↓reduceIte, ObligatoryTree.runWinner]
        by_cases hx : curBest < (boxes i).val (ω i)
        · have hmax_eq : max curBest ((boxes i).val (ω i)) = (boxes i).val (ω i) :=
            max_eq_right (le_of_lt hx)
          simp only [hx, ↓reduceIte, hmax_eq]
          have hcur' : (boxes i).val (ω i) = (boxes i).val (ω i) ∧ ∀ j ∈ rest, σ j ≤ σ i :=
            ⟨rfl, hi_ge⟩
          have hih := ih ((boxes i).val (ω i)) (some i) hnd_rest hpw_rest hcur'
          refine ⟨?_, ?_, ?_⟩
          · intro m hm hopen hgt
            rcases List.mem_cons.mp hm with hmi | hmr
            · subst hmi
              cases rest with
              | nil => rfl
              | cons j rs =>
                  have hj_le : σ j ≤ σ m := hi_ge j List.mem_cons_self
                  have hnot : ¬ (boxes m).val (ω m) < σ j :=
                    not_lt.mpr (le_trans hj_le (le_of_lt hgt))
                  simp [weitzmanTreeFrom, hnot, ObligatoryTree.runWinner]
            · have hne : m ≠ i := fun heq => hni (heq ▸ hmr)
              simp only [ObligatoryTree.openedInd, hne, ↓reduceIte, hmax_eq] at hopen
              exact hih.1 m hmr hopen hgt
          · cases curWin with
            | none => exact le_trans (le_min (le_of_lt hx) (le_of_lt hlt)) hih.2.1
            | some w =>
                have hstep : min ((boxes w).val (ω w)) (σ w) ≤ min ((boxes i).val (ω i)) (σ i) := by
                  rw [← hcur.1]
                  exact le_trans (min_le_left _ _) (le_min (le_of_lt hx) (le_of_lt hlt))
                exact le_trans hstep hih.2.1
          · intro j hj
            rcases List.mem_cons.mp hj with rfl | hjr
            · exact hih.2.1
            · exact hih.2.2 j hjr
        · have hle_x : (boxes i).val (ω i) ≤ curBest := not_lt.mp hx
          have hmax_eq : max curBest ((boxes i).val (ω i)) = curBest := max_eq_left hle_x
          simp only [hx, ↓reduceIte, hmax_eq]
          cases curWin with
          | none =>
              have hih := ih curBest none hnd_rest hpw_rest trivial
              refine ⟨?_, hih.2.1, ?_⟩
              · intro m hm hopen hgt
                rcases List.mem_cons.mp hm with rfl | hmr
                · linarith
                · have hne : m ≠ i := fun heq => hni (heq ▸ hmr)
                  simp only [ObligatoryTree.openedInd, hne, ↓reduceIte, hmax_eq] at hopen
                  exact hih.1 m hmr hopen hgt
              · intro j hj
                rcases List.mem_cons.mp hj with hji | hjr
                · subst hji
                  exact le_trans (le_trans (min_le_left _ _) hle_x) hih.2.1
                · exact hih.2.2 j hjr
          | some w =>
              have hcur' : curBest = (boxes w).val (ω w) ∧ ∀ j ∈ rest, σ j ≤ σ w :=
                ⟨hcur.1, fun j hj => hcur.2 j (List.mem_cons_of_mem i hj)⟩
              have hih := ih curBest (some w) hnd_rest hpw_rest hcur'
              refine ⟨?_, hih.2.1, ?_⟩
              · intro m hm hopen hgt
                rcases List.mem_cons.mp hm with rfl | hmr
                · linarith
                · have hne : m ≠ i := fun heq => hni (heq ▸ hmr)
                  simp only [ObligatoryTree.openedInd, hne, ↓reduceIte, hmax_eq] at hopen
                  exact hih.1 m hmr hopen hgt
              · intro j hj
                rcases List.mem_cons.mp hj with hji | hjr
                · subst hji
                  have hσj_le_w : σ j ≤ σ w := hcur.2 j List.mem_cons_self
                  have hcw_le : curBest ≤ σ w := le_trans (le_of_lt hlt) hσj_le_w
                  have hxi_le_cap : min ((boxes j).val (ω j)) (σ j) ≤
                      min ((boxes w).val (ω w)) (σ w) := by
                    rw [← hcur.1, min_eq_left hcw_le]
                    exact le_trans (min_le_left _ _) hle_x
                  exact le_trans hxi_le_cap hih.2.1
                · exact hih.2.2 j hjr
      · simp only [hlt, ↓reduceIte, ObligatoryTree.runWinner]
        have hge : σ i ≤ curBest := not_lt.mp hlt
        refine ⟨fun m _ hopen => by simp [ObligatoryTree.openedInd] at hopen, le_rfl, fun j hj => ?_⟩
        have hσj_le : σ j ≤ σ i := by
          rcases List.mem_cons.mp hj with rfl | hjr
          · exact le_rfl
          · exact hi_ge j hjr
        cases curWin with
        | none =>
            exact le_trans (min_le_right _ _) (le_trans hσj_le hge)
        | some w =>
            have hσj_le_w : σ j ≤ σ w := hcur.2 j hj
            have hσj_le_val : σ j ≤ (boxes w).val (ω w) := by
              rw [← hcur.1]; exact le_trans hσj_le hge
            exact le_trans (min_le_right _ _) (le_min hσj_le_val hσj_le_w)

/-- Canonical list of all `Fin n` indices sorted in non-increasing order of `σ : Fin n → ℝ`. -/
noncomputable def descendingOrder {n : ℕ} (σ : Fin n → ℝ) : List (Fin n) :=
  (List.finRange n).mergeSort (fun a b => decide (σ b ≤ σ a))

/-- `descendingOrder σ` is a permutation of `List.finRange n`. -/
theorem descendingOrder_perm {n : ℕ} (σ : Fin n → ℝ) :
    (descendingOrder σ).Perm (List.finRange n) :=
  List.mergeSort_perm (List.finRange n) (fun a b => decide (σ b ≤ σ a))

/-- `descendingOrder σ` is duplicate-free. -/
theorem descendingOrder_nodup {n : ℕ} (σ : Fin n → ℝ) : (descendingOrder σ).Nodup :=
  (descendingOrder_perm σ).nodup_iff.mpr (List.nodup_finRange n)

/-- Every `i : Fin n` belongs to `descendingOrder σ`. -/
theorem mem_descendingOrder {n : ℕ} (σ : Fin n → ℝ) (i : Fin n) : i ∈ descendingOrder σ :=
  (descendingOrder_perm σ).mem_iff.mpr (List.mem_finRange i)

/-- `descendingOrder σ` is sorted in non-increasing order of `σ`. -/
theorem descendingOrder_pairwise {n : ℕ} (σ : Fin n → ℝ) :
    (descendingOrder σ).Pairwise (fun a b => σ b ≤ σ a) := by
  have h := List.pairwise_mergeSort
    (le := fun a b : Fin n => decide (σ b ≤ σ a))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hbc hab)
    (fun a b => by
      simp [Bool.or_eq_true, le_total])
    (List.finRange n)
  exact h.imp (fun hab => by simpa using hab)

/-- **Weitzman's Descending-`σ` Index Policy (`weitzmanTree`):**
Inspects boxes in non-increasing order of their reservation prices `σ i = (boxes i).reservationPrice`,
stopping as soon as the current best revealed prize `≥` the next unopened box's reservation price. -/
noncomputable def weitzmanTree {n : ℕ} (boxes : Fin n → DiscreteBox) (v₀ : ℝ) :
    ObligatoryTree n (fun i => (boxes i).k) :=
  weitzmanTreeFrom boxes (fun i => (boxes i).reservationPrice)
    (descendingOrder (fun i => (boxes i).reservationPrice)) v₀

/-- `weitzmanTree` is a valid adaptive obligatory decision tree on `Finset.univ`. -/
theorem weitzmanTree_valid {n : ℕ} (boxes : Fin n → DiscreteBox) (v₀ : ℝ) :
    (weitzmanTree boxes v₀).Valid Finset.univ :=
  weitzmanTreeFrom_valid boxes _ _ Finset.univ v₀
    (descendingOrder_nodup _) (fun j _ => Finset.mem_univ j)

/-- **Exact Utility Identity for Weitzman's Policy (`weitzmanTree_expectedUtility_eq_maxCap`):**
Weitzman's descending-`σ` rule achieves pointwise zero slack and pointwise maximum fair cap on
every outcome `ω`, so its expected net utility equals `𝔼[max(v₀, max_i min(X_i, σ_i))]`. -/
theorem weitzmanTree_expectedUtility_eq_maxCap {n : ℕ} (boxes : Fin n → DiscreteBox) (v₀ : ℝ) :
    (weitzmanTree boxes v₀).expectedUtility boxes v₀ =
      expectedMaxCap boxes (fun i => (boxes i).reservationPrice) v₀ := by
  let σ : Fin n → ℝ := fun i => (boxes i).reservationPrice
  have hσ : ∀ i, (boxes i).upside (σ i) = (boxes i).cost :=
    fun i => (boxes i).upside_reservationPrice
  rw [weitzman_fair_cap_amortization boxes (weitzmanTree_valid boxes v₀) σ hσ v₀]
  have hzero_slack : ∀ ω : Outcome boxes,
      (weitzmanTree boxes v₀).amortizationSlack boxes σ ω v₀ = 0 := fun ω => by
    unfold ObligatoryTree.amortizationSlack
    refine Finset.sum_eq_zero fun i _ => ?_
    have htr := (weitzmanTreeFrom_trace_exact boxes σ ω (descendingOrder σ) v₀ none
      (descendingOrder_nodup σ) (descendingOrder_pairwise σ) trivial).1
    by_cases hgt : σ i < (boxes i).val (ω i)
    · rw [ObligatoryTree.openedInd_eq_ite]
      by_cases hop : (weitzmanTree boxes v₀).isOpened ω i = true
      · simp only [hop, ↓reduceIte]
        have hop1 : (weitzmanTree boxes v₀).openedInd ω i = 1 := by
          rw [ObligatoryTree.openedInd_eq_ite]; simp [hop]
        have hacc : (weitzmanTree boxes v₀).acceptedBox boxes ω v₀ = some i :=
          htr i (mem_descendingOrder σ i) hop1 hgt
        simp [ObligatoryTree.acceptedInd, hacc]
      · simp only [hop, Bool.false_eq_true, ↓reduceIte]
        have hle := (weitzmanTree boxes v₀).acceptedInd_le_openedInd boxes ω v₀ i
        rw [ObligatoryTree.openedInd_eq_ite] at hle
        simp only [hop, Bool.false_eq_true, ↓reduceIte] at hle
        have hacc_nn : 0 ≤ (weitzmanTree boxes v₀).acceptedInd boxes ω v₀ i := by
          unfold ObligatoryTree.acceptedInd; split_ifs <;> norm_num
        have hacc0 : (weitzmanTree boxes v₀).acceptedInd boxes ω v₀ i = 0 := le_antisymm hle hacc_nn
        simp [hacc0]
    · have hle : (boxes i).val (ω i) - σ i ≤ 0 := by linarith
      rw [max_eq_right hle, mul_zero]
  have hcap_eq : ∀ ω : Outcome boxes,
      (weitzmanTree boxes v₀).acceptedCap boxes σ ω v₀ = maxCapVal boxes σ ω v₀ := fun ω => by
    apply le_antisymm
    · exact (weitzmanTree boxes v₀).acceptedCap_le_maxCapVal boxes σ ω v₀
    · have htr := (weitzmanTreeFrom_trace_exact boxes σ ω (descendingOrder σ) v₀ none
        (descendingOrder_nodup σ) (descendingOrder_pairwise σ) trivial).2
      have hcap_is_final :
          (weitzmanTree boxes v₀).acceptedCap boxes σ ω v₀ =
            match ((weitzmanTree boxes v₀).runWinner boxes ω v₀ none).2 with
            | none => ((weitzmanTree boxes v₀).runWinner boxes ω v₀ none).1
            | some w => min ((boxes w).val (ω w)) (σ w) := by
        have hinv := (runWinner_invariant boxes (weitzmanTree boxes v₀) ω v₀ none v₀ rfl).1
        unfold ObligatoryTree.acceptedCap ObligatoryTree.outsideInd ObligatoryTree.acceptedInd
          ObligatoryTree.acceptedBox
        cases hwin : ((weitzmanTree boxes v₀).runWinner boxes ω v₀ none).2 with
        | none =>
            rw [hwin] at hinv
            simp [hinv]
        | some j =>
            simp only [reduceCtorEq, ↓reduceIte, zero_mul, zero_add, Option.some.injEq]
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [Ne.symm hij]
            · intro habs; exact absurd (Finset.mem_univ j) habs
      rw [hcap_is_final]
      exact maxCapVal_le boxes σ ω v₀ _ htr.1 (fun i => htr.2 i (mem_descendingOrder σ i))
  simp_rw [hzero_slack, hcap_eq, mul_zero, Finset.sum_const_zero, sub_zero]
  rfl

/-- **Weitzman (1979) Global Adaptive Decision-Tree Optimality Theorem (`weitzman_policy_optimal`):**
For any `n` independent finite-support `DiscreteBox`es and any outside option `v₀ ∈ ℝ`, Weitzman's
descending-`σ_i` threshold policy achieves expected net utility `𝔼[max(v₀, max_i min(X_i, σ_i))]`,
which dominates **every** valid adaptive obligatory-inspection decision tree `t`. -/
theorem weitzman_policy_optimal {n : ℕ} (boxes : Fin n → DiscreteBox) (v₀ : ℝ)
    {t : ObligatoryTree n (fun i => (boxes i).k)} (hv : t.Valid Finset.univ) :
    t.expectedUtility boxes v₀ ≤ (weitzmanTree boxes v₀).expectedUtility boxes v₀ := by
  rw [weitzmanTree_expectedUtility_eq_maxCap]
  exact weitzman_upper_bound boxes hv (fun i => (boxes i).reservationPrice)
    (fun i => (boxes i).upside_reservationPrice) v₀

/-! ## Section 5: Computable `244`-Tree Exhaustive Rational Witness (`21/4 > 39/8`) -/

/-- Rational binary box (`{0, hi}` with probability `p` for `hi` and `1 - p` for `0`, cost `c`). -/
structure RatBinBox where
  -- High prize value (low value is `0`).
  hi : ℚ
  -- Probability of realizing `hi`.
  p : ℚ
  -- Inspection cost.
  cost : ℚ
  deriving DecidableEq, Repr

/-- Exact Weitzman reservation price `σ = hi - cost / p` for a binary `{0, hi}` box with
`0 < cost < p * hi`. -/
def RatBinBox.sigma (b : RatBinBox) : ℚ :=
  b.hi - b.cost / b.p

/-- Concrete `3`-box rational binary instance for the exhaustive `244`-tree witness:
- Box `0`: `{0, 10}` w.p. `(1/2, 1/2)`, cost `1` (`σ₀ = 8`),
- Box `1`: `{0, 6}` w.p. `(1/2, 1/2)`, cost `1` (`σ₁ = 4`),
- Box `2`: `{0, 3}` w.p. `(1/2, 1/2)`, cost `1/2` (`σ₂ = 2`). -/
def witness3Boxes : Fin 3 → RatBinBox
  | ⟨0, _⟩ => ⟨10, 1 / 2, 1⟩
  | ⟨1, _⟩ => ⟨6, 1 / 2, 1⟩
  | ⟨2, _⟩ => ⟨3, 1 / 2, 1 / 2⟩

/-- Computable adaptive binary decision tree over `Fin 3` boxes (for exact `decide` enumeration). -/
inductive BinTree3 where
  -- Stop and claim current best observed value.
  | stop
  -- Open box `i`, branching to `lo` on `0` and `hi` on `hi_i`.
  | openBox (i : Fin 3) (lo hi : BinTree3)
  deriving DecidableEq, Repr

/-- Exhaustive list of all valid adaptive obligatory decision trees over an available box list
`avail : List (Fin 3)` (total count `1 + 3 · (1 + 2 · 2²)² = 244` on `[0, 1, 2]`). -/
def allBinTrees3Aux : ℕ → List (Fin 3) → List BinTree3
  | 0, _ => [.stop]
  | fuel + 1, avail =>
      .stop :: avail.flatMap fun i =>
        let rem := avail.filter (· ≠ i)
        let sub := allBinTrees3Aux fuel rem
        sub.flatMap fun tLo => sub.map fun tHi => BinTree3.openBox i tLo tHi

/-- Complete list of all `244` valid adaptive obligatory decision trees on `3` binary boxes. -/
def allBinTrees3 : List BinTree3 :=
  allBinTrees3Aux 3 [0, 1, 2]

/-- Exact rational expected utility of a `BinTree3` policy on `boxes` from outside option `best`. -/
def BinTree3.evalRat (boxes : Fin 3 → RatBinBox) : BinTree3 → ℚ → ℚ
  | .stop, best => best
  | .openBox i tLo tHi, best =>
      -(boxes i).cost + (1 - (boxes i).p) * tLo.evalRat boxes best +
        (boxes i).p * tHi.evalRat boxes (max best (boxes i).hi)

/-- Integer high prize value of box `i` in `witness3Boxes`. -/
def witness3Hi : Fin 3 → ℤ
  | ⟨0, _⟩ => 10
  | ⟨1, _⟩ => 6
  | ⟨2, _⟩ => 3

/-- Doubled integer inspection cost `2 · c_i` of box `i` in `witness3Boxes`. -/
def witness3Cost2 : Fin 3 → ℤ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

/-- Exact depth-weighted integer utility (`8 · evalRat` at depth `0`, halving weight `w = 2^d` at
each level) for `witness3Boxes`, avoiding rational GCD normalization during exhaustive `244`-tree
kernel verification. -/
def BinTree3.evalWeighted3 : ℕ → BinTree3 → ℤ → ℤ
  | d, .stop, best => ((2 ^ d : ℕ) : ℤ) * best
  | 0, .openBox _ _ _, best => best
  | d + 1, .openBox i tLo tHi, best =>
      -((2 ^ d : ℕ) : ℤ) * witness3Cost2 i + tLo.evalWeighted3 d best +
        tHi.evalWeighted3 d (max best (witness3Hi i))

/-- Depth bound predicate for `BinTree3` trees (every tree in `allBinTrees3Aux d _` has depth
`≤ d`). -/
def BinTree3.depthLe : ℕ → BinTree3 → Prop
  | _, .stop => True
  | 0, .openBox _ _ _ => False
  | d + 1, .openBox _ tLo tHi => tLo.depthLe d ∧ tHi.depthLe d

/-- Every tree produced by `allBinTrees3Aux d avail` satisfies `depthLe d`. -/
theorem allBinTrees3Aux_depthLe :
    ∀ (d : ℕ) (avail : List (Fin 3)) (t : BinTree3),
      t ∈ allBinTrees3Aux d avail → t.depthLe d
  | 0, _, t, ht => by
      simp only [allBinTrees3Aux, List.mem_singleton] at ht
      subst ht; trivial
  | d + 1, avail, t, ht => by
      simp only [allBinTrees3Aux, List.mem_cons, List.mem_flatMap, List.mem_map] at ht
      rcases ht with rfl | ⟨i, _, tLo, hLo, tHi, hHi, rfl⟩
      · trivial
      · exact ⟨allBinTrees3Aux_depthLe d _ tLo hLo, allBinTrees3Aux_depthLe d _ tHi hHi⟩

/-- Exact bridge between `evalWeighted3 d` and rational `evalRat witness3Boxes`:
for every tree `t` with `t.depthLe d` and integer `best`, `(t.evalWeighted3 d best : ℚ) =
(2 ^ d : ℚ) * t.evalRat witness3Boxes best`. -/
theorem BinTree3.evalWeighted3_eq_rat :
    ∀ (d : ℕ) (t : BinTree3) (_hd : t.depthLe d) (best : ℤ),
      (t.evalWeighted3 d best : ℚ) = ((2 ^ d : ℕ) : ℚ) * t.evalRat witness3Boxes (best : ℚ)
  | d, .stop, _, best => by
      simp [BinTree3.evalWeighted3, BinTree3.evalRat]
  | 0, .openBox _ _ _, hd, _ => False.elim hd
  | d + 1, .openBox i tLo tHi, ⟨hLo, hHi⟩, best => by
      have ihLo := BinTree3.evalWeighted3_eq_rat d tLo hLo best
      fin_cases i
      · have ihHi := BinTree3.evalWeighted3_eq_rat d tHi hHi (max best 10)
        dsimp only [BinTree3.evalWeighted3, BinTree3.evalRat, witness3Boxes,
          witness3Hi, witness3Cost2] at ihLo ihHi ⊢
        push_cast at ihLo ihHi ⊢
        rw [ihLo, ihHi]; ring
      · have ihHi := BinTree3.evalWeighted3_eq_rat d tHi hHi (max best 6)
        dsimp only [BinTree3.evalWeighted3, BinTree3.evalRat, witness3Boxes,
          witness3Hi, witness3Cost2] at ihLo ihHi ⊢
        push_cast at ihLo ihHi ⊢
        rw [ihLo, ihHi]; ring
      · have ihHi := BinTree3.evalWeighted3_eq_rat d tHi hHi (max best 3)
        dsimp only [BinTree3.evalWeighted3, BinTree3.evalRat, witness3Boxes,
          witness3Hi, witness3Cost2] at ihLo ihHi ⊢
        push_cast at ihLo ihHi ⊢
        rw [ihLo, ihHi]; ring

/-- Weitzman's optimal descending-`σ` tree (`0 → 1 → 2`, stopping on any high hit) on
`witness3Boxes`. -/
def witness3WeitzmanTree : BinTree3 :=
  .openBox 0 (.openBox 1 (.openBox 2 .stop .stop) .stop) .stop

/-- Best tree opening Box `2` (`σ₂ = 2`) first on `witness3Boxes`, achieving `39/8`. -/
def witness3Box2FirstTree : BinTree3 :=
  .openBox 2
    (.openBox 0 (.openBox 1 .stop .stop) .stop)
    (.openBox 0 (.openBox 1 .stop .stop) .stop)

/-- Exact `𝔼[max_i min(X_i, σ_i)]` over all `2³ = 8` realizations of `witness3Boxes`. -/
def witness3ExpectedMaxCap : ℚ :=
  let s0 := (witness3Boxes 0).sigma
  let s1 := (witness3Boxes 1).sigma
  let s2 := (witness3Boxes 2).sigma
  (1 / 8 : ℚ) * (0 + s2 + s1 + max s1 s2 + s0 + max s0 s2 + max s0 s1 + max s0 (max s1 s2))

/-- Exact length count `allBinTrees3.length = 244`, computed factorized (`1 + 3 · 9²`) so kernel
reduction stays shallow. -/
theorem allBinTrees3_length : allBinTrees3.length = 244 := by
  have hsub0 : (allBinTrees3Aux 2 ([0, 1, 2].filter (· ≠ (0 : Fin 3)))).length = 9 := by decide
  have hsub1 : (allBinTrees3Aux 2 ([0, 1, 2].filter (· ≠ (1 : Fin 3)))).length = 9 := by decide
  have hsub2 : (allBinTrees3Aux 2 ([0, 1, 2].filter (· ≠ (2 : Fin 3)))).length = 9 := by decide
  have hflat : ∀ (i : Fin 3) (L : List BinTree3),
      (L.flatMap fun tLo => L.map fun tHi => BinTree3.openBox i tLo tHi).length =
        L.length * L.length := fun i L => by
    simp [List.length_flatMap, List.map_const', List.sum_replicate]
  unfold allBinTrees3
  rw [allBinTrees3Aux]
  simp only [List.length_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, hflat, hsub0, hsub1, hsub2]

/-- Factorized `3 × 9 × 9` kernel-checked sweep over all `244` trees in `allBinTrees3`
(maximum kernel recursion depth `≤ 21`). -/
theorem witness_weitzman_244_weighted_sweep :
    ([0, 1, 2].all fun i : Fin 3 =>
      let sub := allBinTrees3Aux 2 ([0, 1, 2].filter (· ≠ i))
      sub.all fun tLo => sub.all fun tHi =>
        decide ((BinTree3.openBox i tLo tHi).evalWeighted3 3 0 ≤ 42)) = true ∧
    ([1, 2].all fun i : Fin 3 =>
      let sub := allBinTrees3Aux 2 ([0, 1, 2].filter (· ≠ i))
      sub.all fun tLo => sub.all fun tHi =>
        decide ((BinTree3.openBox i tLo tHi).evalWeighted3 3 0 ≤ 39)) = true := by
  decide

/-- Single-level membership characterization for `allBinTrees3`. -/
theorem mem_allBinTrees3_iff (t : BinTree3) :
    t ∈ allBinTrees3 ↔ t = .stop ∨
      ∃ i ∈ ([0, 1, 2] : List (Fin 3)),
        ∃ tLo ∈ allBinTrees3Aux 2 ([0, 1, 2].filter (· ≠ i)),
        ∃ tHi ∈ allBinTrees3Aux 2 ([0, 1, 2].filter (· ≠ i)),
          t = .openBox i tLo tHi := by
  unfold allBinTrees3
  rw [allBinTrees3Aux]
  simp only [List.mem_cons, List.mem_flatMap, List.mem_map]
  constructor
  · rintro (rfl | ⟨i, hi, tLo, hLo, tHi, hHi, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, hi, tLo, hLo, tHi, hHi, rfl⟩
  · rintro (rfl | ⟨i, hi, tLo, hLo, tHi, hHi, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, hi, tLo, hLo, tHi, hHi, rfl⟩

/-- **Exhaustive `244`-Tree Weitzman Optimality Witness (`witness_weitzman_244_trees_exact`):**
Kernel-checked verification across all `244` adaptive obligatory decision trees on `witness3Boxes`:
1. `allBinTrees3.length = 244`;
2. Reservation prices are `σ = (8, 4, 2)`;
3. `Utility(Weitzman) = 𝔼[max κ_i] = 21/4`;
4. Every one of the `244` adaptive trees satisfies `evalRat ≤ 21/4`;
5. Every adaptive tree whose root is NOT Box `0` (opening Box `1` or Box `2` first) has
   utility `≤ 39/8 < 21/4` (attained by `witness3Box2FirstTree` with exact slack `3/8`). -/
theorem witness_weitzman_244_trees_exact :
    allBinTrees3.length = 244 ∧
    (witness3Boxes 0).sigma = 8 ∧
    (witness3Boxes 1).sigma = 4 ∧
    (witness3Boxes 2).sigma = 2 ∧
    witness3WeitzmanTree.evalRat witness3Boxes 0 = 21 / 4 ∧
    witness3ExpectedMaxCap = 21 / 4 ∧
    witness3Box2FirstTree.evalRat witness3Boxes 0 = 39 / 8 ∧
    ((39 / 8 : ℚ) < 21 / 4) ∧
    (∀ t ∈ allBinTrees3, t.evalRat witness3Boxes 0 ≤ 21 / 4) ∧
    (∀ t ∈ allBinTrees3, (∀ tLo tHi, t ≠ .openBox 0 tLo tHi) →
      t.evalRat witness3Boxes 0 ≤ 39 / 8) := by
  obtain ⟨hall42, hall39⟩ := witness_weitzman_244_weighted_sweep
  refine ⟨allBinTrees3_length,
    by norm_num [witness3Boxes, RatBinBox.sigma],
    by norm_num [witness3Boxes, RatBinBox.sigma],
    by norm_num [witness3Boxes, RatBinBox.sigma],
    by norm_num [witness3WeitzmanTree, witness3Boxes, BinTree3.evalRat],
    by norm_num [witness3ExpectedMaxCap, witness3Boxes, RatBinBox.sigma],
    by norm_num [witness3Box2FirstTree, witness3Boxes, BinTree3.evalRat],
    by norm_num,
    fun t ht => ?_, fun t ht hne => ?_⟩
  · have hd := allBinTrees3Aux_depthLe 3 [0, 1, 2] t ht
    have heq := BinTree3.evalWeighted3_eq_rat 3 t hd 0
    have h42 : t.evalWeighted3 3 0 ≤ 42 := by
      rcases (mem_allBinTrees3_iff t).mp ht with rfl | ⟨i, hi, tLo, hLo, tHi, hHi, rfl⟩
      · decide
      · have h1 := List.all_eq_true.mp hall42 i hi
        have h2 := List.all_eq_true.mp h1 tLo hLo
        have h3 := List.all_eq_true.mp h2 tHi hHi
        exact of_decide_eq_true h3
    have h42q : (t.evalWeighted3 3 0 : ℚ) ≤ 42 := by exact_mod_cast h42
    norm_num at heq
    linarith
  · have hd := allBinTrees3Aux_depthLe 3 [0, 1, 2] t ht
    have heq := BinTree3.evalWeighted3_eq_rat 3 t hd 0
    have h39 : t.evalWeighted3 3 0 ≤ 39 := by
      rcases (mem_allBinTrees3_iff t).mp ht with rfl | ⟨i, _, tLo, hLo, tHi, hHi, rfl⟩
      · decide
      · have hi12 : i ∈ ([1, 2] : List (Fin 3)) := by
          fin_cases i
          · exact absurd rfl (hne tLo tHi)
          · simp
          · simp
        have h1 := List.all_eq_true.mp hall39 i hi12
        have h2 := List.all_eq_true.mp h1 tLo hLo
        have h3 := List.all_eq_true.mp h2 tHi hHi
        exact of_decide_eq_true h3
    have h39q : (t.evalWeighted3 3 0 : ℚ) ≤ 39 := by exact_mod_cast h39
    norm_num at heq
    linarith

end PNP.WeitzmanPandoraReservationIndexCore
