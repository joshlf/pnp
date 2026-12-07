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
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Finite Min-Entropy, Statistical Distance, & Leftover Hash Lemma (`NisanZuckermanExtractorCore`)

This module builds the exact finite-probability (`ℚ`-valued) foundations required by
Noam Nisan and David Zuckerman (*Randomness is Linear in Space*, *J. Comput. System Sci.*
52(1):43–52, 1996, `doi:10.1006/jcss.1996.0004`), without measure theory or real-valued
approximations:

1. **Finite Distributions & Conditioning (`Section 1`):**
   - `Dist α` (`p : α → ℚ`, nonnegativity, unit sum), `probEvent`, `expect`, `unifDist`,
     `diracDist`, `mapDist`, `prodDist`, `bindDist`, `condDist`, `condSndFiber`, `condFstFiber`,
     and `mixDist`.
   - Regular-fiber uniformity preservation (`mapDist_unif_of_regular`), expectation under
     pushforward (`expect_mapDist`), and finite law of total probability across fibers
     (`condFiber_law_of_total_prob`).
2. **Statistical (Total-Variation) Distance (`Section 2`):**
   - `l1Dist` and `tvDist` (`(1/2) * ∑ |P x - Q x|`), metric axioms (`tvDist_nonneg`,
     `tvDist_eq_zero_iff`, `tvDist_symm`, `tvDist_triangle`, `tvDist_le_one`), event advantage
     (`abs_probEvent_sub_le_tvDist`) and optimal distinguisher witness (`tvDist_achieved`).
   - **Data-Processing Inequality (`tvDist_mapDist_le`)**, kernel/product/mixture bounds
     (`tvDist_bindDist_left`, `tvDist_bindDist_right`, `tvDist_prodDist_le`, `tvDist_mixDist_le`),
     and the exact Cauchy–Schwarz `L₂`-to-`L₁` inequality (`four_mul_tvDist_unif_sq_le`).
3. **Collision Probability, Min-Entropy, Conditioning Leakage, & Block Sources (`Section 3`):**
   - `colProb`, `HasMaxProb`, `HasMinEntropy` (`p x ≤ 1 / 2^k`), and `colProb_le_maxProb`.
   - **Min-Entropy Conditioning Lemma (`maxProb_conditioning_bounded_side`,
     `minEntropy_conditioning_bounded_side`):** conditioning a source `X` on a `W`-valued side
     register `V` preserves `HasMaxProb ... (pMax * W / δ)` with probability `≥ 1 - δ`.
   - **Block-Source Conditioning (`IsBlockSource`, `IsRenyiBlockSource`,
     `maxProb_slice_conditioning`):** exact high-probability block min-entropy preservation
     when revealing prefix/suffix coordinates.
4. **Unconditional Leftover Hash Lemma & `k`-Wise Independence (`Section 4`):**
   - Abstract `ε`-almost `2`-universal hash family (`IsAlmostTwoUniversal`), collision bound
     (`almostTwoUniversal_colProb_le`), and general Leftover Hash Lemma (`almostTwoUniversal_lhl`,
     `twoUniversal_lhl_minEntropy`).
   - Concrete computable Toeplitz `2`-universal hash family (`toeplitzHash`, seed length `n + 2m`,
     proved `2`-universal via strong-induction injectivity in `toeplitzHash_isTwoUniversal`) and
     concrete LHL (`toeplitzHash_lhl`).
   - Explicit `k`-wise independent polynomial family over `ZMod p` (`polyEvalZMod`, proved exact
     `k`-wise uniform via Lagrange interpolation in `kWisePolyHash_uniform_on_tuples`) and the
     `2r`-th central moment concentration bound (`kWise_zero_prob_le`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.NisanZuckermanExtractorCore

open scoped BigOperators

/-! ## Section 1: Finite Rational Probability Distributions -/

section Distributions

/-- Exact `ℚ`-valued finite probability distribution on `[Fintype α]`. -/
structure Dist (α : Type) [Fintype α] where
  -- Point mass function `α → ℚ`.
  p : α → ℚ
  -- Nonnegativity of point masses.
  nonneg : ∀ x : α, 0 ≤ p x
  -- Total probability mass equals `1`.
  sum_one : ∑ x : α, p x = 1

/-- Extensionality for `Dist α`. -/
@[ext] theorem Dist.ext {α : Type} [Fintype α] {P Q : Dist α} (h : ∀ x, P.p x = Q.p x) :
    P = Q := by
  cases P; cases Q; simp only [Dist.mk.injEq]; exact funext h

/-- Point mass of `D : Dist α` is bounded above by `1`. -/
theorem Dist.le_one {α : Type} [Fintype α] (D : Dist α) (x : α) : D.p x ≤ 1 := by
  have hle : D.p x ≤ ∑ y : α, D.p y :=
    Finset.single_le_sum (fun y _ => D.nonneg y) (Finset.mem_univ x)
  linarith [D.sum_one]

/-- Probability of a Boolean event `E : α → Bool` under `D : Dist α`. -/
def probEvent {α : Type} [Fintype α] (D : Dist α) (E : α → Bool) : ℚ :=
  ∑ x : α, if E x = true then D.p x else 0

/-- Expectation of `f : α → ℚ` under `D : Dist α`. -/
def expect {α : Type} [Fintype α] (D : Dist α) (f : α → ℚ) : ℚ :=
  ∑ x : α, D.p x * f x

/-- `probEvent` is nonnegative. -/
theorem probEvent_nonneg {α : Type} [Fintype α] (D : Dist α) (E : α → Bool) :
    0 ≤ probEvent D E := by
  unfold probEvent
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs
  · exact D.nonneg x
  · exact le_rfl

/-- `probEvent` is at most `1`. -/
theorem probEvent_le_one {α : Type} [Fintype α] (D : Dist α) (E : α → Bool) :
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

/-- `probEvent` is monotone under pointwise Boolean implication. -/
theorem probEvent_mono {α : Type} [Fintype α] (D : Dist α) {E₁ E₂ : α → Bool}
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

/-- Complement probability `probEvent D (fun x => !E x) = 1 - probEvent D E`. -/
theorem probEvent_compl {α : Type} [Fintype α] (D : Dist α) (E : α → Bool) :
    probEvent D (fun x => !E x) = 1 - probEvent D E := by
  unfold probEvent
  have hsum :
      (∑ x : α, if (!E x) = true then D.p x else 0) +
        (∑ x : α, if E x = true then D.p x else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← D.sum_one]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases E x <;> simp
  linarith

/-- Markov's inequality for nonnegative `f : α → ℚ` and threshold `c > 0`:
`c * probEvent D (fun x => decide (c ≤ f x)) ≤ expect D f`. -/
theorem markov_probEvent {α : Type} [Fintype α] (D : Dist α) (f : α → ℚ)
    (hf : ∀ x, 0 ≤ f x) {c : ℚ} :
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

/-- Uniform distribution on a nonempty finite type `α`. -/
def unifDist (α : Type) [Fintype α] [Nonempty α] : Dist α where
  p _ := (Fintype.card α : ℚ)⁻¹
  nonneg _ := by positivity
  sum_one := by
    have hc : (Fintype.card α : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]

/-- Point mass of `unifDist α` equals `(Fintype.card α : ℚ)⁻¹`. -/
@[simp] theorem unifDist_apply (α : Type) [Fintype α] [Nonempty α] (x : α) :
    (unifDist α).p x = (Fintype.card α : ℚ)⁻¹ := rfl

/-- Dirac point-mass distribution concentrated at `a : α`. -/
def diracDist {α : Type} [Fintype α] [DecidableEq α] (a : α) : Dist α where
  p x := if x = a then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_one := by simp [Finset.sum_ite_eq']

/-- Pushforward (marginal) distribution `mapDist f D` along `f : α → β`. -/
def mapDist {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (D : Dist α) : Dist β where
  p b := ∑ a : α, if f a = b then D.p a else 0
  nonneg b := by
    refine Finset.sum_nonneg fun a _ => ?_
    split_ifs
    · exact D.nonneg a
    · exact le_rfl
  sum_one := by
    rw [Finset.sum_comm]
    calc
      ∑ a : α, ∑ b : β, (if f a = b then D.p a else 0)
          = ∑ a : α, D.p a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [Finset.sum_ite_eq']
      _ = 1 := D.sum_one

/-- Identity pushforward lemma `mapDist id D = D`. -/
@[simp] theorem mapDist_id {α : Type} [Fintype α] [DecidableEq α] (D : Dist α) :
    mapDist id D = D := by
  ext x
  simp [mapDist, Finset.sum_ite_eq']

/-- Composition of pushforwards `mapDist g (mapDist f D) = mapDist (g ∘ f) D`. -/
theorem mapDist_comp {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (g : β → γ) (f : α → β) (D : Dist α) :
    mapDist g (mapDist f D) = mapDist (fun a => g (f a)) D := by
  ext c
  dsimp only [mapDist]
  have h1 : ∀ b : β, (if g b = c then ∑ a : α, (if f a = b then D.p a else 0) else 0) =
      ∑ a : α, (if g b = c ∧ f a = b then D.p a else 0) := by
    intro b
    by_cases hgb : g b = c
    · simp [hgb]
    · simp [hgb]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : ∑ b : β, (if g b = c ∧ f a = b then D.p a else 0) =
      ∑ b : β, (if f a = b then (if g (f a) = c then D.p a else 0) else 0) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hfab : f a = b
    · subst hfab; simp
    · simp [hfab]
  rw [h2]
  simp [Finset.sum_ite_eq']

/-- Event probability under a pushforward equals event probability of the pulled-back event. -/
theorem probEvent_mapDist {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (D : Dist α) (E : β → Bool) :
    probEvent (mapDist f D) E = probEvent D (fun a => E (f a)) := by
  unfold probEvent mapDist
  have h1 : ∀ b : β, (if E b = true then ∑ a : α, (if f a = b then D.p a else 0) else 0) =
      ∑ a : α, (if E b = true ∧ f a = b then D.p a else 0) := by
    intro b
    by_cases hEb : E b = true
    · simp [hEb]
    · simp [hEb]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : ∑ b : β, (if E b = true ∧ f a = b then D.p a else 0) =
      ∑ b : β, (if f a = b then (if E (f a) = true then D.p a else 0) else 0) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hfab : f a = b
    · subst hfab; simp
    · simp [hfab]
  rw [h2]
  simp [Finset.sum_ite_eq']

/-- Expectation under pushforward `expect (mapDist f D) g = expect D (fun a => g (f a))`. -/
theorem expect_mapDist {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (D : Dist α) (g : β → ℚ) :
    expect (mapDist f D) g = expect D (fun a => g (f a)) := by
  unfold expect mapDist
  have h1 : ∀ b : β, (∑ a : α, if f a = b then D.p a else 0) * g b =
      ∑ a : α, if f a = b then D.p a * g b else 0 := by
    intro b
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : ∑ b : β, (if f a = b then D.p a * g b else 0) =
      ∑ b : β, (if f a = b then D.p a * g (f a) else 0) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hfab : f a = b
    · subst hfab; rfl
    · simp [hfab]
  rw [h2]
  simp [Finset.sum_ite_eq']

/-- Regular-fiber map preserves the uniform distribution: if every fiber `f⁻¹(b)` has constant
size `k`, then `mapDist f (unifDist α) = unifDist β`. -/
theorem mapDist_unif_of_regular {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    [Nonempty α] [Nonempty β] (f : α → β) (k : Nat)
    (hk : ∀ b : β, (Finset.univ.filter (fun a => f a = b)).card = k) :
    mapDist f (unifDist α) = unifDist β := by
  have hcard : Fintype.card α = k * Fintype.card β := by
    have h1 : Fintype.card α = ∑ a : α, 1 := by simp
    have h2 : ∑ a : α, (1 : Nat) = ∑ a : α, ∑ b : β, (if f a = b then 1 else 0) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Finset.sum_ite_eq']
    rw [h1, h2, Finset.sum_comm]
    calc
      ∑ b : β, ∑ a : α, (if f a = b then 1 else 0)
          = ∑ b : β, (Finset.univ.filter (fun a => f a = b)).card := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ _b : β, k := Finset.sum_congr rfl fun b _ => hk b
      _ = k * Fintype.card β := by simp [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm]
  ext b
  dsimp only [mapDist, unifDist]
  have hsum : (∑ a : α, if f a = b then (Fintype.card α : ℚ)⁻¹ else 0) =
      (k : ℚ) * (Fintype.card α : ℚ)⁻¹ := by
    rw [← Finset.sum_filter, Finset.sum_const, hk b, nsmul_eq_mul]
  rw [hsum, hcard]
  have hk_ne : (k : ℚ) ≠ 0 := by
    intro h0
    have hk0 : k = 0 := Nat.cast_eq_zero.mp h0
    rw [hk0, Nat.zero_mul] at hcard
    exact Fintype.card_ne_zero hcard
  have hb_ne : (Fintype.card β : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast
  field_simp [hk_ne, hb_ne]

/-- Bijections preserve the uniform distribution. -/
theorem mapDist_unif_of_bijective {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    [Nonempty α] [Nonempty β] (f : α → β) (hf : Function.Bijective f) :
    mapDist f (unifDist α) = unifDist β := by
  refine mapDist_unif_of_regular f 1 fun b => ?_
  obtain ⟨a, ha⟩ := hf.2 b
  rw [Finset.card_eq_one]
  refine ⟨a, ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hx => hf.1 (hx.trans ha.symm), fun hx => hx ▸ ha⟩

/-- Independent product distribution on `α × β`. -/
def prodDist {α β : Type} [Fintype α] [Fintype β] (D₁ : Dist α) (D₂ : Dist β) : Dist (α × β) where
  p xy := D₁.p xy.1 * D₂.p xy.2
  nonneg xy := mul_nonneg (D₁.nonneg xy.1) (D₂.nonneg xy.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, D₂.sum_one, mul_one, D₁.sum_one]

/-- Point mass of `prodDist D₁ D₂`. -/
@[simp] theorem prodDist_apply {α β : Type} [Fintype α] [Fintype β]
    (D₁ : Dist α) (D₂ : Dist β) (a : α) (b : β) :
    (prodDist D₁ D₂).p (a, b) = D₁.p a * D₂.p b := rfl

/-- Product of two uniform distributions is uniform on the product type. -/
theorem prodDist_unif {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    prodDist (unifDist α) (unifDist β) = unifDist (α × β) := by
  ext ⟨a, b⟩
  simp only [prodDist_apply, unifDist_apply, Fintype.card_prod]
  push_cast
  rw [mul_inv]

/-- Joint distribution from `D : Dist α` and Markov kernel `K : α → Dist β` on `α × β`. -/
def bindDist {α β : Type} [Fintype α] [Fintype β] (D : Dist α) (K : α → Dist β) :
    Dist (α × β) where
  p xy := D.p xy.1 * (K xy.1).p xy.2
  nonneg xy := mul_nonneg (D.nonneg xy.1) ((K xy.1).nonneg xy.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ a : α, (∑ b : β, D.p a * (K a).p b) = D.p a := fun a => by
      rw [← Finset.mul_sum, (K a).sum_one, mul_one]
    simp_rw [h1]
    exact D.sum_one

/-- First marginal of a joint distribution on `α × β`. -/
def marginalFst {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (D : Dist (α × β)) :
    Dist α :=
  mapDist Prod.fst D

/-- Second marginal of a joint distribution on `α × β`. -/
def marginalSnd {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (D : Dist (α × β)) :
    Dist β :=
  mapDist Prod.snd D

/-- Explicit formula for `(marginalFst D).p a`. -/
theorem marginalFst_apply {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (D : Dist (α × β)) (a : α) :
    (marginalFst D).p a = ∑ b : β, D.p (a, b) := by
  dsimp only [marginalFst, mapDist]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a' : α, (∑ b : β, if a' = a then D.p (a', b) else 0) =
      if a' = a then ∑ b : β, D.p (a', b) else 0 := fun a' => by
    by_cases ha : a' = a <;> simp [ha]
  simp_rw [h1, Finset.sum_ite_eq']
  simp

/-- Explicit formula for `(marginalSnd D).p b`. -/
theorem marginalSnd_apply {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (D : Dist (α × β)) (b : β) :
    (marginalSnd D).p b = ∑ a : α, D.p (a, b) := by
  dsimp only [marginalSnd, mapDist]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h1 : ∀ b' : β, (∑ a : α, if b' = b then D.p (a, b') else 0) =
      if b' = b then ∑ a : α, D.p (a, b') else 0 := fun b' => by
    by_cases hb : b' = b <;> simp [hb]
  simp_rw [h1, Finset.sum_ite_eq']
  simp

/-- First marginal of `prodDist D₁ D₂` is `D₁`. -/
@[simp] theorem marginalFst_prodDist {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (D₁ : Dist α) (D₂ : Dist β) :
    marginalFst (prodDist D₁ D₂) = D₁ := by
  ext a
  rw [marginalFst_apply]
  simp [prodDist, ← Finset.mul_sum, D₂.sum_one]

/-- Second marginal of `prodDist D₁ D₂` is `D₂`. -/
@[simp] theorem marginalSnd_prodDist {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (D₁ : Dist α) (D₂ : Dist β) :
    marginalSnd (prodDist D₁ D₂) = D₂ := by
  ext b
  rw [marginalSnd_apply]
  simp [prodDist, ← Finset.sum_mul, D₁.sum_one]

/-- First marginal of `bindDist D K` is `D`. -/
@[simp] theorem marginalFst_bindDist {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (D : Dist α) (K : α → Dist β) :
    marginalFst (bindDist D K) = D := by
  ext a
  rw [marginalFst_apply]
  simp [bindDist, ← Finset.mul_sum, (K a).sum_one]

/-- Conditional distribution `(D | E)` given an event `E : α → Bool` with positive probability. -/
def condDist {α : Type} [Fintype α] (D : Dist α) (E : α → Bool)
    (hpos : 0 < probEvent D E) : Dist α where
  p x := if E x = true then D.p x / probEvent D E else 0
  nonneg x := by
    split_ifs
    · exact div_nonneg (D.nonneg x) (le_of_lt hpos)
    · exact le_rfl
  sum_one := by
    have hne : probEvent D E ≠ 0 := ne_of_gt hpos
    have h1 : (∑ x : α, if E x = true then D.p x / probEvent D E else 0) =
        (∑ x : α, if E x = true then D.p x else 0) / probEvent D E := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    rw [h1]
    exact div_self hne

/-- Conditional fiber distribution `(D | snd = b)` on `α` given `(marginalSnd D).p b > 0`. -/
def condSndFiber {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (D : Dist (α × β)) (b : β) (hpos : 0 < (marginalSnd D).p b) : Dist α where
  p a := D.p (a, b) / (marginalSnd D).p b
  nonneg a := div_nonneg (D.nonneg (a, b)) (le_of_lt hpos)
  sum_one := by
    rw [← Finset.sum_div, ← marginalSnd_apply D b]
    exact div_self (ne_of_gt hpos)

/-- Conditional fiber distribution `(D | fst = a)` on `β` given `(marginalFst D).p a > 0`. -/
def condFstFiber {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (D : Dist (α × β)) (a : α) (hpos : 0 < (marginalFst D).p a) : Dist β where
  p b := D.p (a, b) / (marginalFst D).p a
  nonneg b := div_nonneg (D.nonneg (a, b)) (le_of_lt hpos)
  sum_one := by
    rw [← Finset.sum_div, ← marginalFst_apply D a]
    exact div_self (ne_of_gt hpos)

/-- Law of total probability across fibers of `Prod.snd`: if `D.p (a, b) > 0`, then
`(marginalSnd D).p b > 0` and `(marginalSnd D).p b * (condSndFiber D b _).p a = D.p (a, b)`. -/
theorem condFiber_law_of_total_prob {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (D : Dist (α × β)) (a : α) (b : β) :
    D.p (a, b) =
      if h : 0 < (marginalSnd D).p b then
        (marginalSnd D).p b * (condSndFiber D b h).p a
      else 0 := by
  by_cases h : 0 < (marginalSnd D).p b
  · simp only [h, ↓reduceDIte, condSndFiber]
    field_simp [ne_of_gt h]
  · simp only [h, ↓reduceDIte]
    have hle : D.p (a, b) ≤ (marginalSnd D).p b := by
      rw [marginalSnd_apply]
      exact Finset.single_le_sum (fun x _ => D.nonneg (x, b)) (Finset.mem_univ a)
    have h0 : D.p (a, b) ≤ 0 := le_trans hle (not_lt.mp h)
    exact le_antisymm h0 (D.nonneg (a, b))

/-- Finite convex mixture of distributions `K : ι → Dist α` weighted by `w : Dist ι`. -/
def mixDist {ι α : Type} [Fintype ι] [Fintype α] (w : Dist ι) (K : ι → Dist α) : Dist α where
  p x := ∑ i : ι, w.p i * (K i).p x
  nonneg x := Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) ((K i).nonneg x)
  sum_one := by
    rw [Finset.sum_comm]
    have h1 : ∀ i : ι, (∑ x : α, w.p i * (K i).p x) = w.p i := fun i => by
      rw [← Finset.mul_sum, (K i).sum_one, mul_one]
    simp_rw [h1]
    exact w.sum_one

/-- `mixDist` is the second marginal of `bindDist w K`. -/
theorem mixDist_eq_marginalSnd_bindDist {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    (w : Dist ι) (K : ι → Dist α) :
    mixDist w K = marginalSnd (bindDist w K) := by
  ext x
  rw [marginalSnd_apply]
  rfl

end Distributions

/-! ## Section 2: Statistical (Total-Variation) Distance Calculus -/

section StatisticalDistance

/-- `L₁` distance `∑ x, |P.p x - Q.p x|` between finite distributions `P` and `Q`. -/
def l1Dist {α : Type} [Fintype α] (P Q : Dist α) : ℚ :=
  ∑ x : α, |P.p x - Q.p x|

/-- Total-variation (statistical) distance `(1 / 2) * ∑ x, |P.p x - Q.p x|`. -/
def tvDist {α : Type} [Fintype α] (P Q : Dist α) : ℚ :=
  (1 / 2 : ℚ) * l1Dist P Q

/-- `l1Dist` is nonnegative. -/
theorem l1Dist_nonneg {α : Type} [Fintype α] (P Q : Dist α) : 0 ≤ l1Dist P Q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- `tvDist` is nonnegative. -/
theorem tvDist_nonneg {α : Type} [Fintype α] (P Q : Dist α) : 0 ≤ tvDist P Q :=
  mul_nonneg (by norm_num) (l1Dist_nonneg P Q)

/-- `tvDist P P = 0`. -/
@[simp] theorem tvDist_self {α : Type} [Fintype α] (P : Dist α) : tvDist P P = 0 := by
  simp [tvDist, l1Dist]

/-- `tvDist P Q = 0` if and only if `P = Q`. -/
theorem tvDist_eq_zero_iff {α : Type} [Fintype α] (P Q : Dist α) :
    tvDist P Q = 0 ↔ P = Q := by
  constructor
  · intro h
    have hl1 : l1Dist P Q = 0 := by
      unfold tvDist at h
      linarith
    have hterm : ∀ x ∈ (Finset.univ : Finset α), |P.p x - Q.p x| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => abs_nonneg _).mp hl1
    ext x
    exact sub_eq_zero.mp (abs_eq_zero.mp (hterm x (Finset.mem_univ x)))
  · intro h
    subst h
    exact tvDist_self P

/-- Symmetry of `tvDist`. -/
theorem tvDist_symm {α : Type} [Fintype α] (P Q : Dist α) : tvDist P Q = tvDist Q P := by
  unfold tvDist l1Dist
  congr 1
  refine Finset.sum_congr rfl fun x _ => abs_sub_comm (P.p x) (Q.p x)

/-- Triangle inequality for `l1Dist`. -/
theorem l1Dist_triangle {α : Type} [Fintype α] (P Q R : Dist α) :
    l1Dist P R ≤ l1Dist P Q + l1Dist Q R := by
  unfold l1Dist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => abs_sub_le (P.p x) (Q.p x) (R.p x)

/-- Triangle inequality for `tvDist`. -/
theorem tvDist_triangle {α : Type} [Fintype α] (P Q R : Dist α) :
    tvDist P R ≤ tvDist P Q + tvDist Q R := by
  unfold tvDist
  linarith [l1Dist_triangle P Q R]

/-- `tvDist P Q ≤ 1` for all finite distributions `P, Q`. -/
theorem tvDist_le_one {α : Type} [Fintype α] (P Q : Dist α) : tvDist P Q ≤ 1 := by
  have hl1 : l1Dist P Q ≤ 2 := by
    unfold l1Dist
    calc
      ∑ x : α, |P.p x - Q.p x|
          ≤ ∑ x : α, (P.p x + Q.p x) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hp := P.nonneg x
            have hq := Q.nonneg x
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

/-- Exact positive/negative-part identity: `∑ max (P x - Q x) 0 = tvDist P Q`. -/
theorem posPartSum_eq_tvDist {α : Type} [Fintype α] (P Q : Dist α) :
    (∑ x : α, max (P.p x - Q.p x) 0) = tvDist P Q := by
  have hdiff : ∑ x : α, (P.p x - Q.p x) = 0 := by
    rw [Finset.sum_sub_distrib, P.sum_one, Q.sum_one, sub_self]
  have hsub : (∑ x : α, max (P.p x - Q.p x) 0) - (∑ x : α, max (Q.p x - P.p x) 0) = 0 := by
    rw [← Finset.sum_sub_distrib]
    calc
      ∑ x : α, (max (P.p x - Q.p x) 0 - max (Q.p x - P.p x) 0)
          = ∑ x : α, (P.p x - Q.p x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hs := sub_eq_pos_sub_neg (P.p x - Q.p x)
            rw [show -(P.p x - Q.p x) = Q.p x - P.p x by ring] at hs
            exact hs.symm
      _ = 0 := hdiff
  have hadd : (∑ x : α, max (P.p x - Q.p x) 0) + (∑ x : α, max (Q.p x - P.p x) 0) = l1Dist P Q := by
    rw [← Finset.sum_add_distrib]
    unfold l1Dist
    refine Finset.sum_congr rfl fun x _ => ?_
    have ha := abs_eq_pos_add_neg (P.p x - Q.p x)
    rw [show -(P.p x - Q.p x) = Q.p x - P.p x by ring] at ha
    exact ha.symm
  unfold tvDist
  linarith

/-- Every Boolean event `E : α → Bool` has distinguishing advantage at most `tvDist P Q`. -/
theorem abs_probEvent_sub_le_tvDist {α : Type} [Fintype α] (P Q : Dist α) (E : α → Bool) :
    |probEvent P E - probEvent Q E| ≤ tvDist P Q := by
  have hdiff : probEvent P E - probEvent Q E = ∑ x : α, if E x = true then P.p x - Q.p x else 0 := by
    unfold probEvent
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  have hupper : probEvent P E - probEvent Q E ≤ tvDist P Q := by
    rw [hdiff, ← posPartSum_eq_tvDist P Q]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hlower : probEvent Q E - probEvent P E ≤ tvDist P Q := by
    have hdiff' : probEvent Q E - probEvent P E =
        ∑ x : α, if E x = true then Q.p x - P.p x else 0 := by
      unfold probEvent
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hdiff', tvDist_symm P Q, ← posPartSum_eq_tvDist Q P]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact abs_le.mpr ⟨by linarith, hupper⟩

/-- Optimality of `tvDist`: the maximum-likelihood event `Q.p x ≤ P.p x` achieves `tvDist P Q`. -/
theorem tvDist_achieved {α : Type} [Fintype α] (P Q : Dist α) :
    probEvent P (fun x => decide (Q.p x ≤ P.p x)) -
      probEvent Q (fun x => decide (Q.p x ≤ P.p x)) = tvDist P Q := by
  rw [← posPartSum_eq_tvDist P Q]
  unfold probEvent
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : Q.p x ≤ P.p x
  · have hd : decide (Q.p x ≤ P.p x) = true := decide_eq_true h
    simp only [hd, ↓reduceIte, max_eq_left (sub_nonneg.mpr h)]
  · have hd : decide (Q.p x ≤ P.p x) = false := decide_eq_false h
    simp only [hd, Bool.false_eq_true, ↓reduceIte, sub_zero,
      max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

/-- **Data-Processing Inequality:** pushing two distributions through any deterministic map `f`
never increases their statistical distance (`tvDist (mapDist f P) (mapDist f Q) ≤ tvDist P Q`). -/
theorem tvDist_mapDist_le {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (P Q : Dist α) :
    tvDist (mapDist f P) (mapDist f Q) ≤ tvDist P Q := by
  unfold tvDist l1Dist
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    ∑ b : β, |(mapDist f P).p b - (mapDist f Q).p b|
        = ∑ b : β, |∑ a : α, if f a = b then P.p a - Q.p a else 0| := by
          refine Finset.sum_congr rfl fun b _ => ?_
          dsimp only [mapDist]
          rw [← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    _ ≤ ∑ b : β, ∑ a : α, |if f a = b then P.p a - Q.p a else 0| :=
          Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : α, ∑ b : β, (if f a = b then |P.p a - Q.p a| else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
            split_ifs <;> simp
    _ = ∑ a : α, |P.p a - Q.p a| := by
          refine Finset.sum_congr rfl fun a _ => by simp [Finset.sum_ite_eq']

/-- Coupling along a shared kernel `K`: `tvDist (bindDist P K) (bindDist Q K) = tvDist P Q`. -/
theorem tvDist_bindDist_left {α β : Type} [Fintype α] [Fintype β]
    (P Q : Dist α) (K : α → Dist β) :
    tvDist (bindDist P K) (bindDist Q K) = tvDist P Q := by
  unfold tvDist l1Dist
  congr 1
  rw [Fintype.sum_prod_type]
  calc
    ∑ a : α, ∑ b : β, |(bindDist P K).p (a, b) - (bindDist Q K).p (a, b)|
        = ∑ a : α, ∑ b : β, |P.p a - Q.p a| * (K a).p b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          dsimp only [bindDist]
          rw [show P.p a * (K a).p b - Q.p a * (K a).p b = (P.p a - Q.p a) * (K a).p b by ring,
            abs_mul, abs_of_nonneg ((K a).nonneg b)]
    _ = ∑ a : α, |P.p a - Q.p a| := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.mul_sum, (K a).sum_one, mul_one]

/-- Exact kernel distance identity:
`tvDist (bindDist P K₁) (bindDist P K₂) = ∑ a, P.p a * tvDist (K₁ a) (K₂ a)`. -/
theorem tvDist_bindDist_right {α β : Type} [Fintype α] [Fintype β]
    (P : Dist α) (K₁ K₂ : α → Dist β) :
    tvDist (bindDist P K₁) (bindDist P K₂) = ∑ a : α, P.p a * tvDist (K₁ a) (K₂ a) := by
  unfold tvDist l1Dist
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : (∑ b : β, |(bindDist P K₁).p (a, b) - (bindDist P K₂).p (a, b)|) =
      P.p a * ∑ b : β, |(K₁ a).p b - (K₂ a).p b| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [bindDist]
    rw [← mul_sub, abs_mul, abs_of_nonneg (P.nonneg a)]
  rw [h1]; ring

/-- Product statistical distance bound: `tvDist (P₁ × Q₁) (P₂ × Q₂) ≤ tvDist P₁ P₂ + tvDist Q₁ Q₂`. -/
theorem tvDist_prodDist_le {α β : Type} [Fintype α] [Fintype β]
    (P₁ P₂ : Dist α) (Q₁ Q₂ : Dist β) :
    tvDist (prodDist P₁ Q₁) (prodDist P₂ Q₂) ≤ tvDist P₁ P₂ + tvDist Q₁ Q₂ := by
  have h1 : prodDist P₁ Q₁ = bindDist P₁ (fun _ => Q₁) := rfl
  have h2 : prodDist P₁ Q₂ = bindDist P₁ (fun _ => Q₂) := rfl
  have h3 : prodDist P₂ Q₂ = bindDist P₂ (fun _ => Q₂) := rfl
  have hA : tvDist (prodDist P₁ Q₁) (prodDist P₁ Q₂) = tvDist Q₁ Q₂ := by
    rw [h1, h2, tvDist_bindDist_right]
    simp [← Finset.sum_mul, P₁.sum_one]
  have hB : tvDist (prodDist P₁ Q₂) (prodDist P₂ Q₂) = tvDist P₁ P₂ := by
    rw [h2, h3, tvDist_bindDist_left]
  calc
    tvDist (prodDist P₁ Q₁) (prodDist P₂ Q₂)
        ≤ tvDist (prodDist P₁ Q₁) (prodDist P₁ Q₂) +
          tvDist (prodDist P₁ Q₂) (prodDist P₂ Q₂) := tvDist_triangle _ _ _
    _ = tvDist Q₁ Q₂ + tvDist P₁ P₂ := by rw [hA, hB]
    _ = tvDist P₁ P₂ + tvDist Q₁ Q₂ := add_comm _ _

/-- Convexity of `tvDist` under finite mixtures. -/
theorem tvDist_mixDist_le {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    (w : Dist ι) (K₁ K₂ : ι → Dist α) :
    tvDist (mixDist w K₁) (mixDist w K₂) ≤ ∑ i : ι, w.p i * tvDist (K₁ i) (K₂ i) := by
  calc
    tvDist (mixDist w K₁) (mixDist w K₂)
        = tvDist (marginalSnd (bindDist w K₁)) (marginalSnd (bindDist w K₂)) := by
          rw [mixDist_eq_marginalSnd_bindDist, mixDist_eq_marginalSnd_bindDist]
    _ ≤ tvDist (bindDist w K₁) (bindDist w K₂) := tvDist_mapDist_le Prod.snd _ _
    _ = ∑ i : ι, w.p i * tvDist (K₁ i) (K₂ i) := tvDist_bindDist_right w K₁ K₂

/-- Joint-to-product distance identity via conditional fibers:
`tvDist D (prodDist R (marginalSnd D))` equals the `marginalSnd`-weighted average of
`tvDist (condSndFiber D b _) R`. -/
theorem tvDist_eq_sum_condSndFiber {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (D : Dist (α × β)) (R : Dist α) :
    tvDist D (prodDist R (marginalSnd D)) =
      ∑ b : β, if h : 0 < (marginalSnd D).p b then
        (marginalSnd D).p b * tvDist (condSndFiber D b h) R
      else 0 := by
  unfold tvDist l1Dist
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hpos : 0 < (marginalSnd D).p b
  · simp only [hpos, ↓reduceDIte]
    have h1 : (∑ a : α, |D.p (a, b) - (prodDist R (marginalSnd D)).p (a, b)|) =
        (marginalSnd D).p b * ∑ a : α, |(condSndFiber D b hpos).p a - R.p a| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [prodDist, condSndFiber]
      have hne : (marginalSnd D).p b ≠ 0 := ne_of_gt hpos
      have heq : D.p (a, b) - R.p a * (marginalSnd D).p b =
          (marginalSnd D).p b * (D.p (a, b) / (marginalSnd D).p b - R.p a) := by
        field_simp [hne]
      rw [heq, abs_mul, abs_of_nonneg (le_of_lt hpos)]
    rw [h1]; ring
  · simp only [hpos, ↓reduceDIte]
    have hm0 : (marginalSnd D).p b = 0 :=
      le_antisymm (not_lt.mp hpos) ((marginalSnd D).nonneg b)
    have hzero : ∀ a : α, D.p (a, b) = 0 := fun a => by
      have hle : D.p (a, b) ≤ (marginalSnd D).p b := by
        rw [marginalSnd_apply]
        exact Finset.single_le_sum (fun x _ => D.nonneg (x, b)) (Finset.mem_univ a)
      linarith [D.nonneg (a, b)]
    simp [prodDist, hm0, hzero]

/-- Joint-to-product bound when a bad set `good : β → Bool` has failure probability `≤ δ`
and every `good b = true` fiber has `tvDist (condSndFiber D b _) R ≤ ε`. -/
theorem tvDist_prod_le_of_condSndFiber {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (D : Dist (α × β)) (R : Dist α) (good : β → Bool) {δ ε : ℚ}
    (hbad : probEvent (marginalSnd D) (fun b => !good b) ≤ δ)
    (hgood : ∀ (b : β), good b = true → ∀ (hpos : 0 < (marginalSnd D).p b),
      tvDist (condSndFiber D b hpos) R ≤ ε)
    (hε : 0 ≤ ε) :
    tvDist D (prodDist R (marginalSnd D)) ≤ ε + δ := by
  rw [tvDist_eq_sum_condSndFiber]
  calc
    ∑ b : β, (if h : 0 < (marginalSnd D).p b then
        (marginalSnd D).p b * tvDist (condSndFiber D b h) R else 0)
        ≤ ∑ b : β, ((if good b = true then (marginalSnd D).p b * ε else 0) +
            (if (!good b) = true then (marginalSnd D).p b else 0)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          by_cases hg : good b = true
          · simp only [hg, ↓reduceIte, Bool.not_true, Bool.false_eq_true, add_zero]
            by_cases hpos : 0 < (marginalSnd D).p b
            · simp only [hpos, ↓reduceDIte]
              exact mul_le_mul_of_nonneg_left (hgood b hg hpos) (le_of_lt hpos)
            · simp only [hpos, ↓reduceDIte]
              exact mul_nonneg ((marginalSnd D).nonneg b) hε
          · have hgb : good b = false := Bool.eq_false_iff.mpr hg
            simp only [hgb, Bool.false_eq_true, ↓reduceIte, Bool.not_false, zero_add]
            by_cases hpos : 0 < (marginalSnd D).p b
            · simp only [hpos, ↓reduceDIte]
              have hle1 : tvDist (condSndFiber D b hpos) R ≤ 1 := tvDist_le_one _ _
              calc
                (marginalSnd D).p b * tvDist (condSndFiber D b hpos) R
                    ≤ (marginalSnd D).p b * 1 :=
                      mul_le_mul_of_nonneg_left hle1 (le_of_lt hpos)
                _ = (marginalSnd D).p b := mul_one _
            · simp only [hpos, ↓reduceDIte]
              exact (marginalSnd D).nonneg b
    _ = (∑ b : β, if good b = true then (marginalSnd D).p b * ε else 0) +
          probEvent (marginalSnd D) (fun b => !good b) := by
          rw [Finset.sum_add_distrib]
          rfl
    _ ≤ (∑ b : β, (marginalSnd D).p b * ε) + δ := by
          refine add_le_add (Finset.sum_le_sum fun b _ => ?_) hbad
          split_ifs
          · exact le_rfl
          · exact mul_nonneg ((marginalSnd D).nonneg b) hε
    _ = ε + δ := by
          rw [← Finset.sum_mul, (marginalSnd D).sum_one, one_mul]

/-- Elementary Cauchy–Schwarz inequality on `α`:
`(∑ x, f x) ^ 2 ≤ Fintype.card α * ∑ x, (f x) ^ 2`. -/
theorem sum_sq_le_card_mul_sum_sq {α : Type} [Fintype α] (f : α → ℚ) :
    (∑ x : α, f x) ^ 2 ≤ (Fintype.card α : ℚ) * ∑ x : α, (f x) ^ 2 := by
  have hnn : 0 ≤ ∑ x : α, ∑ y : α, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hid : (∑ x : α, ∑ y : α, (f x - f y) ^ 2) =
      2 * (Fintype.card α : ℚ) * (∑ x : α, (f x) ^ 2) - 2 * (∑ x : α, f x) ^ 2 := by
    have hexp : ∀ x y : α, (f x - f y) ^ 2 = (f x) ^ 2 - 2 * (f x * f y) + (f y) ^ 2 :=
      fun x y => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

end StatisticalDistance

/-! ## Section 3: Collision Probability, Min-Entropy, Conditioning, & Block Sources -/

section MinEntropy

/-- Collision probability `colProb D = ∑ x, (D.p x) ^ 2 = Pr_{X, X' ~ D}[X = X']`. -/
def colProb {α : Type} [Fintype α] (D : Dist α) : ℚ :=
  ∑ x : α, (D.p x) ^ 2

/-- `colProb` is nonnegative. -/
theorem colProb_nonneg {α : Type} [Fintype α] (D : Dist α) : 0 ≤ colProb D :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `colProb` is at most `1`. -/
theorem colProb_le_one {α : Type} [Fintype α] (D : Dist α) : colProb D ≤ 1 := by
  unfold colProb
  calc
    ∑ x : α, (D.p x) ^ 2 ≤ ∑ x : α, D.p x := by
      refine Finset.sum_le_sum fun x _ => ?_
      have h0 := D.nonneg x
      have h1 := D.le_one x
      nlinarith
    _ = 1 := D.sum_one

/-- Exact Cauchy–Schwarz `L₂`-to-`TV` bound against the uniform distribution:
`4 * (tvDist D (unifDist α)) ^ 2 ≤ (Fintype.card α : ℚ) * colProb D - 1`. -/
theorem four_mul_tvDist_unif_sq_le {α : Type} [Fintype α] [Nonempty α] (D : Dist α) :
    4 * (tvDist D (unifDist α)) ^ 2 ≤ (Fintype.card α : ℚ) * colProb D - 1 := by
  let N : ℚ := Fintype.card α
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcs := sum_sq_le_card_mul_sum_sq (fun x : α => |D.p x - (unifDist α).p x|)
  have hl2 : ∑ x : α, |D.p x - (unifDist α).p x| ^ 2 = colProb D - 1 / N := by
    have hsq : ∀ x : α, |D.p x - (unifDist α).p x| ^ 2 =
        (D.p x) ^ 2 - 2 * N⁻¹ * D.p x + N⁻¹ ^ 2 := fun x => by
      rw [sq_abs, unifDist_apply]
      change (D.p x - N⁻¹) ^ 2 = _
      ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      D.sum_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold colProb
    change (∑ x : α, (D.p x) ^ 2) - 2 * N⁻¹ * 1 + N * N⁻¹ ^ 2 =
      (∑ x : α, (D.p x) ^ 2) - 1 / N
    field_simp [hN]
    ring
  have hmul : N * (colProb D - 1 / N) = N * colProb D - 1 := by
    field_simp [hN]
  have htv : 4 * (tvDist D (unifDist α)) ^ 2 = (∑ x : α, |D.p x - (unifDist α).p x|) ^ 2 := by
    unfold tvDist l1Dist
    ring
  rw [htv]
  calc
    (∑ x : α, |D.p x - (unifDist α).p x|) ^ 2
        ≤ N * ∑ x : α, |D.p x - (unifDist α).p x| ^ 2 := hcs
    _ = N * (colProb D - 1 / N) := by rw [hl2]
    _ = N * colProb D - 1 := hmul

/-- Convenient squared `tvDist` corollary: if `(Fintype.card α : ℚ) * colProb D - 1 ≤ 4 * ε ^ 2`
for `0 ≤ ε`, then `tvDist D (unifDist α) ≤ ε`. -/
theorem tvDist_unif_le_of_colProb {α : Type} [Fintype α] [Nonempty α] (D : Dist α) {ε : ℚ}
    (hε : 0 ≤ ε) (hcol : (Fintype.card α : ℚ) * colProb D - 1 ≤ 4 * ε ^ 2) :
    tvDist D (unifDist α) ≤ ε := by
  have hsq := le_trans (four_mul_tvDist_unif_sq_le D) hcol
  have hsq' : (tvDist D (unifDist α)) ^ 2 ≤ ε ^ 2 := by linarith
  have htv0 := tvDist_nonneg D (unifDist α)
  nlinarith

/-- Pointwise max-probability bound `HasMaxProb D pMax` (`∀ x, D.p x ≤ pMax`), equivalent to
`H_∞(D) ≥ log₂(1 / pMax)`. -/
def HasMaxProb {α : Type} [Fintype α] (D : Dist α) (pMax : ℚ) : Prop :=
  ∀ x : α, D.p x ≤ pMax

/-- Dyadic min-entropy predicate `HasMinEntropy D k`: `H_∞(D) ≥ k` (`∀ x, D.p x ≤ 1 / (2 : ℚ)^k`). -/
def HasMinEntropy {α : Type} [Fintype α] (D : Dist α) (k : Nat) : Prop :=
  HasMaxProb D ((1 : ℚ) / (2 : ℚ) ^ k)

/-- Pointwise max-probability upper bounds collision probability (`colProb D ≤ pMax`). -/
theorem colProb_le_maxProb {α : Type} [Fintype α] (D : Dist α) {pMax : ℚ}
    (hmax : HasMaxProb D pMax) :
    colProb D ≤ pMax := by
  unfold colProb
  calc
    ∑ x : α, (D.p x) ^ 2 ≤ ∑ x : α, pMax * D.p x := by
      refine Finset.sum_le_sum fun x _ => ?_
      have h0 := D.nonneg x
      have hx := hmax x
      nlinarith
    _ = pMax * ∑ x : α, D.p x := (Finset.mul_sum _ _ _).symm
    _ = pMax := by rw [D.sum_one, mul_one]

/-- Every `D : Dist α` with `HasMinEntropy D k` has `colProb D ≤ 1 / (2 : ℚ)^k`. -/
theorem colProb_le_of_hasMinEntropy {α : Type} [Fintype α] (D : Dist α) {k : Nat}
    (hmin : HasMinEntropy D k) :
    colProb D ≤ (1 : ℚ) / (2 : ℚ) ^ k :=
  colProb_le_maxProb D hmin

/-- Monotonicity of `HasMaxProb`. -/
theorem HasMaxProb.mono {α : Type} [Fintype α] {D : Dist α} {p₁ p₂ : ℚ}
    (h : HasMaxProb D p₁) (hle : p₁ ≤ p₂) : HasMaxProb D p₂ :=
  fun x => le_trans (h x) hle

/-- Monotonicity of `HasMinEntropy`. -/
theorem HasMinEntropy.mono {α : Type} [Fintype α] {D : Dist α} {k₁ k₂ : Nat}
    (h : HasMinEntropy D k₁) (hle : k₂ ≤ k₁) : HasMinEntropy D k₂ := by
  intro x
  have h1 := h x
  have hpow : (2 : ℚ) ^ k₂ ≤ (2 : ℚ) ^ k₁ :=
    pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hle
  have hpos2 : (0 : ℚ) < (2 : ℚ) ^ k₂ := by positivity
  have hinv : (1 : ℚ) / (2 : ℚ) ^ k₁ ≤ (1 : ℚ) / (2 : ℚ) ^ k₂ :=
    one_div_le_one_div_of_le hpos2 hpow
  exact le_trans h1 hinv

/-- **Min-Entropy Conditioning Lemma (Nisan–Zuckerman Lemma 2):**
Given any joint distribution `D : Dist (α × β)` whose first marginal satisfies
`HasMaxProb (marginalFst D) pMax`, and any failure budget `δ > 0`:
1. The set of low-weight side values `v : β` with `(marginalSnd D).p v < δ / |β|` has total
   probability at most `δ`.
2. For every high-weight side value `v : β` with `(marginalSnd D).p v ≥ δ / |β|` (with `[Nonempty β]`),
   the conditional distribution `condSndFiber D v _` retains
   `HasMaxProb (condSndFiber D v _) (pMax * Fintype.card β / δ)`. -/
theorem maxProb_conditioning_bounded_side {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty β]
    (D : Dist (α × β)) {pMax δ : ℚ} (hmax : HasMaxProb (marginalFst D) pMax) (hδ : 0 < δ) :
    let good : β → Bool := fun v => decide (δ / (Fintype.card β : ℚ) ≤ (marginalSnd D).p v)
    probEvent (marginalSnd D) (fun v => !good v) ≤ δ ∧
    ∀ (v : β) (hv : good v = true),
      0 < (marginalSnd D).p v ∧
      HasMaxProb (condSndFiber D v (by
        have hle : δ / (Fintype.card β : ℚ) ≤ (marginalSnd D).p v := by
          simpa [good] using of_decide_eq_true hv
        have hpos : 0 < δ / (Fintype.card β : ℚ) := by positivity
        exact lt_of_lt_of_le hpos hle))
        (pMax * (Fintype.card β : ℚ) / δ) := by
  intro good
  have hBpos : (0 : ℚ) < (Fintype.card β : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hBne : (Fintype.card β : ℚ) ≠ 0 := ne_of_gt hBpos
  refine ⟨?_, ?_⟩
  · unfold probEvent
    calc
      ∑ v : β, (if (!good v) = true then (marginalSnd D).p v else 0)
          ≤ ∑ _v : β, (δ / (Fintype.card β : ℚ)) := by
            refine Finset.sum_le_sum fun v _ => ?_
            by_cases hg : good v = true
            · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              positivity
            · simp only [hg, Bool.not_false, ↓reduceIte]
              have hnot : ¬ (δ / (Fintype.card β : ℚ) ≤ (marginalSnd D).p v) := by
                intro hle
                exact hg (by simpa [good] using decide_eq_true hle)
              exact le_of_lt (lt_of_not_ge hnot)
      _ = δ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [hBne]
  · intro v hv
    have hle : δ / (Fintype.card β : ℚ) ≤ (marginalSnd D).p v := by
      simpa [good] using of_decide_eq_true hv
    have hpos : 0 < (marginalSnd D).p v :=
      lt_of_lt_of_le (div_pos hδ hBpos) hle
    refine ⟨hpos, fun a => ?_⟩
    dsimp only [condSndFiber]
    have hDa : D.p (a, v) ≤ pMax := by
      have h1 : D.p (a, v) ≤ (marginalFst D).p a := by
        rw [marginalFst_apply]
        exact Finset.single_le_sum (fun b _ => D.nonneg (a, b)) (Finset.mem_univ v)
      exact le_trans h1 (hmax a)
    have hdiv1 : D.p (a, v) / (marginalSnd D).p v ≤ D.p (a, v) / (δ / (Fintype.card β : ℚ)) :=
      div_le_div_of_nonneg_left (D.nonneg (a, v)) (div_pos hδ hBpos) hle
    have hdiv2 : D.p (a, v) / (δ / (Fintype.card β : ℚ)) ≤
        pMax / (δ / (Fintype.card β : ℚ)) :=
      div_le_div_of_nonneg_right hDa (le_of_lt (div_pos hδ hBpos))
    have heq : pMax / (δ / (Fintype.card β : ℚ)) = pMax * (Fintype.card β : ℚ) / δ := by
      field_simp [ne_of_gt hδ, hBne]
    exact le_trans (le_trans hdiv1 hdiv2) (le_of_eq heq)

/-- Dyadic corollary of `maxProb_conditioning_bounded_side`: conditioning on a `2^S`-valued
side variable loses at most `S + t` bits of min-entropy with failure probability at most `2^(-t)`. -/
theorem minEntropy_conditioning_bounded_side {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty β]
    (D : Dist (α × β)) {k S t : Nat}
    (hmin : HasMinEntropy (marginalFst D) k) (hW : Fintype.card β ≤ 2 ^ S) (hSt : S + t ≤ k) :
    let δ : ℚ := (1 : ℚ) / (2 : ℚ) ^ t
    let good : β → Bool := fun v => decide (δ / (Fintype.card β : ℚ) ≤ (marginalSnd D).p v)
    probEvent (marginalSnd D) (fun v => !good v) ≤ δ ∧
    ∀ (v : β) (hv : good v = true),
      HasMinEntropy (condSndFiber D v (by
        have hle : δ / (Fintype.card β : ℚ) ≤ (marginalSnd D).p v := by
          simpa [good] using of_decide_eq_true hv
        have hpos : 0 < δ / (Fintype.card β : ℚ) := by positivity
        exact lt_of_lt_of_le hpos hle)) (k - S - t) := by
  intro δ good
  have hδ : 0 < δ := by positivity
  have hcond := maxProb_conditioning_bounded_side D hmin hδ
  refine ⟨hcond.1, fun v hv => ?_⟩
  have hmax := (hcond.2 v hv).2
  intro a
  have ha := hmax a
  have hWcast : (Fintype.card β : ℚ) ≤ (2 : ℚ) ^ S := by exact_mod_cast hW
  have hk_eq : k = (k - S - t) + (S + t) := by omega
  have hpow : (2 : ℚ) ^ k = (2 : ℚ) ^ (k - S - t) * (2 : ℚ) ^ S * (2 : ℚ) ^ t := by
    nth_rw 1 [hk_eq]
    rw [pow_add, pow_add]
    ring
  have hsub : (1 : ℚ) / (2 : ℚ) ^ k * (Fintype.card β : ℚ) / δ ≤
      (1 : ℚ) / (2 : ℚ) ^ (k - S - t) := by
    dsimp only [δ]
    rw [hpow]
    have h2S : (0 : ℚ) < (2 : ℚ) ^ S := by positivity
    have h2t : (0 : ℚ) < (2 : ℚ) ^ t := by positivity
    have h2k : (0 : ℚ) < (2 : ℚ) ^ (k - S - t) := by positivity
    have hle1 : (Fintype.card β : ℚ) * (2 : ℚ) ^ t ≤ (2 : ℚ) ^ S * (2 : ℚ) ^ t :=
      mul_le_mul_of_nonneg_right hWcast (le_of_lt h2t)
    calc
      (1 : ℚ) / ((2 : ℚ) ^ (k - S - t) * (2 : ℚ) ^ S * (2 : ℚ) ^ t) *
          (Fintype.card β : ℚ) / ((1 : ℚ) / (2 : ℚ) ^ t)
          = ((Fintype.card β : ℚ) * (2 : ℚ) ^ t) /
              ((2 : ℚ) ^ (k - S - t) * ((2 : ℚ) ^ S * (2 : ℚ) ^ t)) := by
            field_simp [ne_of_gt h2S, ne_of_gt h2t, ne_of_gt h2k]
      _ ≤ ((2 : ℚ) ^ S * (2 : ℚ) ^ t) /
              ((2 : ℚ) ^ (k - S - t) * ((2 : ℚ) ^ S * (2 : ℚ) ^ t)) :=
            div_le_div_of_nonneg_right hle1 (by positivity)
      _ = (1 : ℚ) / (2 : ℚ) ^ (k - S - t) := by
            field_simp [ne_of_gt h2S, ne_of_gt h2t, ne_of_gt h2k]
  exact le_trans ha hsub

/-- Block-source definition: a joint distribution `D : Dist (α × β)` is a `(k₁, k₂)`-block source
if `X` has min-entropy `≥ k₁` and for every `x` with positive probability, `Y | X = x` has
min-entropy `≥ k₂`. -/
def IsBlockSource {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (D : Dist (α × β)) (k₁ k₂ : Nat) : Prop :=
  HasMinEntropy (marginalFst D) k₁ ∧
  ∀ (x : α) (hx : 0 < (marginalFst D).p x), HasMinEntropy (condFstFiber D x hx) k₂

/-- Rényi-2 block-source predicate parameterized by exact collision-probability bounds `c₁, c₂`. -/
def IsRenyiBlockSource {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (D : Dist (α × β)) (c₁ c₂ : ℚ) : Prop :=
  colProb (marginalFst D) ≤ c₁ ∧
  ∀ (x : α) (hx : 0 < (marginalFst D).p x), colProb (condFstFiber D x hx) ≤ c₂

/-- Conditioning on a bounded-size coordinate slice `slice : α → β`:
if `X : Dist α` has `HasMaxProb X pMax`, then with probability `≥ 1 - δ` over `slice(X)`, the
conditional distribution `X | slice(X) = b` satisfies `HasMaxProb ... (pMax * |β| / δ)`. -/
theorem maxProb_slice_conditioning {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty β]
    (X : Dist α) (slice : α → β) {pMax δ : ℚ} (hmax : HasMaxProb X pMax) (hδ : 0 < δ) :
    let J : Dist (α × β) := bindDist X (fun a => diracDist (slice a))
    let good : β → Bool := fun b => decide (δ / (Fintype.card β : ℚ) ≤ (marginalSnd J).p b)
    probEvent (marginalSnd J) (fun b => !good b) ≤ δ ∧
    ∀ (b : β) (hb : good b = true),
      0 < (marginalSnd J).p b ∧
      HasMaxProb (condSndFiber J b (by
        have hle : δ / (Fintype.card β : ℚ) ≤ (marginalSnd J).p b := by
          simpa [good] using of_decide_eq_true hb
        exact lt_of_lt_of_le (div_pos hδ (Nat.cast_pos.mpr Fintype.card_pos)) hle))
        (pMax * (Fintype.card β : ℚ) / δ) := by
  intro J good
  have hfst : HasMaxProb (marginalFst J) pMax := by
    rw [marginalFst_bindDist]
    exact hmax
  exact maxProb_conditioning_bounded_side J hfst hδ

end MinEntropy

/-! ## Section 4: Leftover Hash Lemma, Concrete Toeplitz Family, & `k`-Wise Independence -/

section LeftoverHash

/-- An `ε`-almost `2`-universal hash family `H : σ → α → γ`: `0 ≤ 1 + δ` and for all distinct
`x₁ ≠ x₂`, `Pr_{s ~ U_σ}[H s x₁ = H s x₂] ≤ (1 + δ) / |γ|`. Exact `2`-universality is `δ = 0`. -/
def IsAlmostTwoUniversal {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq γ]
    (H : σ → α → γ) (δ : ℚ) : Prop :=
  0 ≤ 1 + δ ∧
  ∀ x₁ x₂ : α, x₁ ≠ x₂ →
    probEvent (unifDist σ) (fun s => decide (H s x₁ = H s x₂)) ≤
      (1 + δ) / (Fintype.card γ : ℚ)

/-- Joint distribution `(S, H S X)` on `σ × γ` for independent uniform seed `S ~ unifDist σ`
and source `X ~ D`. -/
def lhlJointDist {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [DecidableEq σ] [DecidableEq γ]
    (H : σ → α → γ) (D : Dist α) : Dist (σ × γ) :=
  mapDist (fun sx : σ × α => (sx.1, H sx.1 sx.2)) (prodDist (unifDist σ) D)

/-- Explicit point mass formula for `lhlJointDist H D (s, y)`. -/
theorem lhlJointDist_apply {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [DecidableEq σ] [DecidableEq γ]
    (H : σ → α → γ) (D : Dist α) (s : σ) (y : γ) :
    (lhlJointDist H D).p (s, y) =
      (Fintype.card σ : ℚ)⁻¹ * ∑ x : α, if H s x = y then D.p x else 0 := by
  dsimp only [lhlJointDist, mapDist]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ s' : σ,
      (∑ x : α, if (s', H s' x) = (s, y) then (prodDist (unifDist σ) D).p (s', x) else 0) =
      if s' = s then
        (Fintype.card σ : ℚ)⁻¹ * ∑ x : α, (if H s x = y then D.p x else 0)
      else 0 := by
    intro s'
    by_cases hs : s' = s
    · subst hs
      simp only [↓reduceIte]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : H s' x = y
      · simp [hx, prodDist, unifDist]
      · simp [hx]
    · simp [hs]
  simp_rw [h1, Finset.sum_ite_eq']
  simp

/-- **Collision Probability Upper Bound for Almost `2`-Universal Hashing:**
`colProb (lhlJointDist H D) ≤ (|γ| * colProb D + 1 + δ) / (|σ| * |γ|)`. -/
theorem almostTwoUniversal_colProb_le {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq σ] [DecidableEq α] [DecidableEq γ]
    (H : σ → α → γ) {δ : ℚ} (hU : IsAlmostTwoUniversal H δ) (D : Dist α) :
    colProb (lhlJointDist H D) ≤
      ((Fintype.card γ : ℚ) * colProb D + 1 + δ) /
        ((Fintype.card σ : ℚ) * (Fintype.card γ : ℚ)) := by
  let S : ℚ := Fintype.card σ
  let G : ℚ := Fintype.card γ
  have hSpos : 0 < S := Nat.cast_pos.mpr Fintype.card_pos
  have hGpos : 0 < G := Nat.cast_pos.mpr Fintype.card_pos
  have hSne : S ≠ 0 := ne_of_gt hSpos
  have hGne : G ≠ 0 := ne_of_gt hGpos
  have hcol_eq : colProb (lhlJointDist H D) =
      S⁻¹ ^ 2 * ∑ x₁ : α, ∑ x₂ : α, D.p x₁ * D.p x₂ *
        ∑ s : σ, (if H s x₁ = H s x₂ then (1 : ℚ) else 0) := by
    unfold colProb
    rw [Fintype.sum_prod_type]
    have hstep : ∀ s : σ, (∑ y : γ, ((lhlJointDist H D).p (s, y)) ^ 2) =
        S⁻¹ ^ 2 * ∑ x₁ : α, ∑ x₂ : α, D.p x₁ * D.p x₂ *
          (if H s x₁ = H s x₂ then (1 : ℚ) else 0) := by
      intro s
      have hsq : ∀ y : γ, ((lhlJointDist H D).p (s, y)) ^ 2 =
          S⁻¹ ^ 2 * ∑ x₁ : α, ∑ x₂ : α, D.p x₁ * D.p x₂ *
            (if H s x₁ = y ∧ H s x₂ = y then (1 : ℚ) else 0) := by
        intro y
        rw [lhlJointDist_apply]
        change (S⁻¹ * ∑ x : α, if H s x = y then D.p x else 0) ^ 2 = _
        rw [mul_pow]
        congr 1
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        by_cases hy1 : H s x₁ = y <;> by_cases hy2 : H s x₂ = y <;> simp [hy1, hy2]
      simp_rw [hsq, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      have hswap : (∑ x₁ : α, ∑ y : γ, ∑ x₂ : α,
          D.p x₁ * D.p x₂ * (if H s x₁ = y ∧ H s x₂ = y then (1 : ℚ) else 0)) =
          ∑ x₁ : α, ∑ x₂ : α, ∑ y : γ,
            D.p x₁ * D.p x₂ * (if H s x₁ = y ∧ H s x₂ = y then (1 : ℚ) else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      by_cases heq : H s x₁ = H s x₂
      · simp only [heq, ↓reduceIte]
        have hite : ∀ y : γ, (if H s x₂ = y ∧ H s x₂ = y then (1 : ℚ) else 0) =
            if H s x₂ = y then 1 else 0 := fun y => by
          by_cases hy : H s x₂ = y <;> simp [hy]
        simp_rw [hite, Finset.sum_ite_eq]
        simp
      · simp only [heq, ↓reduceIte]
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hy1 : H s x₁ = y <;> by_cases hy2 : H s x₂ = y
        · exact False.elim (heq (hy1.trans hy2.symm))
        · simp [hy1, hy2]
        · simp [hy1, hy2]
        · simp [hy1, hy2]
    simp_rw [hstep, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have hswap2 : (∑ x₁ : α, ∑ s : σ, ∑ x₂ : α,
        D.p x₁ * D.p x₂ * (if H s x₁ = H s x₂ then (1 : ℚ) else 0)) =
        ∑ x₁ : α, ∑ x₂ : α, ∑ s : σ,
          D.p x₁ * D.p x₂ * (if H s x₁ = H s x₂ then (1 : ℚ) else 0) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap2]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
    rw [← Finset.mul_sum]
  have hcount : ∀ x₁ x₂ : α,
      (∑ s : σ, if H s x₁ = H s x₂ then (1 : ℚ) else 0) ≤
        if x₁ = x₂ then S else S * ((1 + δ) / G) := by
    intro x₁ x₂
    by_cases heq : x₁ = x₂
    · subst heq
      simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (Fintype.card σ : ℚ) * 1 ≤ S
      rw [mul_one]
    · simp only [heq, ↓reduceIte]
      have hu := hU.2 x₁ x₂ heq
      unfold probEvent unifDist at hu
      have hrewrite : (∑ s : σ, if decide (H s x₁ = H s x₂) = true then S⁻¹ else 0) =
          S⁻¹ * ∑ s : σ, (if H s x₁ = H s x₂ then (1 : ℚ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hhs : H s x₁ = H s x₂ <;> simp [hhs]
      rw [hrewrite] at hu
      have hmul := mul_le_mul_of_nonneg_left hu (le_of_lt hSpos)
      rw [← mul_assoc, mul_inv_cancel₀ hSne, one_mul] at hmul
      exact hmul
  have hsum_bound :
      (∑ x₁ : α, ∑ x₂ : α, D.p x₁ * D.p x₂ * (if x₁ = x₂ then S else S * ((1 + δ) / G))) ≤
        S * colProb D + S * ((1 + δ) / G) := by
    have hsplit : ∀ x₁ x₂ : α,
        D.p x₁ * D.p x₂ * (if x₁ = x₂ then S else S * ((1 + δ) / G)) ≤
          (if x₁ = x₂ then S * (D.p x₁) ^ 2 else 0) +
            D.p x₁ * D.p x₂ * (S * ((1 + δ) / G)) := by
      intro x₁ x₂
      by_cases h12 : x₁ = x₂
      · subst h12
        simp only [↓reduceIte]
        have hpos1 : 0 ≤ (1 + δ) / G := div_nonneg hU.1 (le_of_lt hGpos)
        have hnn : 0 ≤ D.p x₁ * D.p x₁ * (S * ((1 + δ) / G)) :=
          mul_nonneg (mul_nonneg (D.nonneg x₁) (D.nonneg x₁)) (mul_nonneg (le_of_lt hSpos) hpos1)
        linarith [show D.p x₁ * D.p x₁ * S = S * (D.p x₁) ^ 2 by ring]
      · simp [h12]
    calc
      ∑ x₁ : α, ∑ x₂ : α, D.p x₁ * D.p x₂ * (if x₁ = x₂ then S else S * ((1 + δ) / G))
          ≤ ∑ x₁ : α, ∑ x₂ : α,
              ((if x₁ = x₂ then S * (D.p x₁) ^ 2 else 0) +
                D.p x₁ * D.p x₂ * (S * ((1 + δ) / G))) :=
            Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ => hsplit x₁ x₂
      _ = (∑ x₁ : α, ∑ x₂ : α, (if x₁ = x₂ then S * (D.p x₁) ^ 2 else 0)) +
            (∑ x₁ : α, ∑ x₂ : α, D.p x₁ * D.p x₂ * (S * ((1 + δ) / G))) := by
            simp_rw [Finset.sum_add_distrib]
      _ = S * colProb D + S * ((1 + δ) / G) := by
            have hA : (∑ x₁ : α, ∑ x₂ : α, (if x₁ = x₂ then S * (D.p x₁) ^ 2 else 0)) =
                S * colProb D := by
              have hinner : ∀ x₁ : α, (∑ x₂ : α, (if x₁ = x₂ then S * (D.p x₁) ^ 2 else 0)) =
                  S * (D.p x₁) ^ 2 := fun x₁ => by
                rw [Finset.sum_ite_eq]
                simp
              simp_rw [hinner, ← Finset.mul_sum]
              rfl
            have hB : (∑ x₁ : α, ∑ x₂ : α, D.p x₁ * D.p x₂ * (S * ((1 + δ) / G))) =
                S * ((1 + δ) / G) := by
              have hinnerB : ∀ x₁ : α, (∑ x₂ : α, D.p x₁ * D.p x₂ * (S * ((1 + δ) / G))) =
                  D.p x₁ * (S * ((1 + δ) / G)) := fun x₁ => by
                have hrew : ∀ x₂ : α, D.p x₁ * D.p x₂ * (S * ((1 + δ) / G)) =
                    D.p x₁ * (S * ((1 + δ) / G)) * D.p x₂ := fun x₂ => by ring
                simp_rw [hrew, ← Finset.mul_sum, D.sum_one, mul_one]
              simp_rw [hinnerB, ← Finset.sum_mul, D.sum_one, one_mul]
            rw [hA, hB]
  rw [hcol_eq]
  calc
    S⁻¹ ^ 2 * ∑ x₁ : α, ∑ x₂ : α, D.p x₁ * D.p x₂ *
        ∑ s : σ, (if H s x₁ = H s x₂ then (1 : ℚ) else 0)
        ≤ S⁻¹ ^ 2 * ∑ x₁ : α, ∑ x₂ : α, D.p x₁ * D.p x₂ *
            (if x₁ = x₂ then S else S * ((1 + δ) / G)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          refine Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ => ?_
          exact mul_le_mul_of_nonneg_left (hcount x₁ x₂)
            (mul_nonneg (D.nonneg x₁) (D.nonneg x₂))
    _ ≤ S⁻¹ ^ 2 * (S * colProb D + S * ((1 + δ) / G)) :=
          mul_le_mul_of_nonneg_left hsum_bound (sq_nonneg _)
    _ = (G * colProb D + 1 + δ) / (S * G) := by
          field_simp [hSne, hGne]
          ring

/-- **Unconditional Leftover Hash Lemma (Impagliazzo–Levin–Luby):**
For any `δ`-almost `2`-universal hash family `H : σ → α → γ` and any source `D : Dist α`:
`4 * (tvDist (lhlJointDist H D) (unifDist (σ × γ))) ^ 2 ≤ |γ| * colProb D + δ`. -/
theorem almostTwoUniversal_lhl_sq {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq σ] [DecidableEq α] [DecidableEq γ]
    (H : σ → α → γ) {δ : ℚ} (hU : IsAlmostTwoUniversal H δ) (D : Dist α) :
    4 * (tvDist (lhlJointDist H D) (unifDist (σ × γ))) ^ 2 ≤
      (Fintype.card γ : ℚ) * colProb D + δ := by
  have h1 := four_mul_tvDist_unif_sq_le (lhlJointDist H D)
  have h2 := almostTwoUniversal_colProb_le H hU D
  have hS : (Fintype.card σ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hG : (Fintype.card γ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard : (Fintype.card (σ × γ) : ℚ) = (Fintype.card σ : ℚ) * (Fintype.card γ : ℚ) := by
    rw [Fintype.card_prod]; push_cast; rfl
  have hmul : (Fintype.card (σ × γ) : ℚ) * colProb (lhlJointDist H D) - 1 ≤
      (Fintype.card γ : ℚ) * colProb D + δ := by
    rw [hcard]
    have hmul2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℚ) ≤ (Fintype.card σ : ℚ) * (Fintype.card γ : ℚ))
    have heq : (Fintype.card σ : ℚ) * (Fintype.card γ : ℚ) *
        (((Fintype.card γ : ℚ) * colProb D + 1 + δ) /
          ((Fintype.card σ : ℚ) * (Fintype.card γ : ℚ))) =
        (Fintype.card γ : ℚ) * colProb D + 1 + δ := by
      field_simp [hS, hG]
    linarith
  exact le_trans h1 hmul

/-- **Leftover Hash Lemma (`tvDist ≤ ε` form):** if `|γ| * colProb D + δ ≤ 4 * ε ^ 2` with `0 ≤ ε`,
then `tvDist (lhlJointDist H D) (unifDist (σ × γ)) ≤ ε`. -/
theorem almostTwoUniversal_lhl {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq σ] [DecidableEq α] [DecidableEq γ]
    (H : σ → α → γ) {δ ε : ℚ} (hU : IsAlmostTwoUniversal H δ) (D : Dist α)
    (hε : 0 ≤ ε) (hbound : (Fintype.card γ : ℚ) * colProb D + δ ≤ 4 * ε ^ 2) :
    tvDist (lhlJointDist H D) (unifDist (σ × γ)) ≤ ε := by
  have hsq : 4 * (tvDist (lhlJointDist H D) (unifDist (σ × γ))) ^ 2 ≤ 4 * ε ^ 2 :=
    le_trans (almostTwoUniversal_lhl_sq H hU D) hbound
  have hsq' : (tvDist (lhlJointDist H D) (unifDist (σ × γ))) ^ 2 ≤ ε ^ 2 := by linarith
  have htv0 := tvDist_nonneg (lhlJointDist H D) (unifDist (σ × γ))
  nlinarith

/-- Dyadic min-entropy corollary for exact `2`-universal hashing (`δ = 0`, `|γ| = 2^m`):
if `HasMinEntropy D k` with `m + 2 * t ≤ k`, then `(S, H S X)` is `2^(-(t + 1))`-close to uniform. -/
theorem twoUniversal_lhl_minEntropy {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq σ] [DecidableEq α] [DecidableEq γ]
    (H : σ → α → γ) (hU : IsAlmostTwoUniversal H 0) (D : Dist α) {m k t : Nat}
    (hmin : HasMinEntropy D k) (hG : Fintype.card γ ≤ 2 ^ m) (hmk : m + 2 * t ≤ k) :
    tvDist (lhlJointDist H D) (unifDist (σ × γ)) ≤ (1 : ℚ) / (2 : ℚ) ^ (t + 1) := by
  refine almostTwoUniversal_lhl H hU D (by positivity) ?_
  have hcol : colProb D ≤ (1 : ℚ) / (2 : ℚ) ^ k := colProb_le_of_hasMinEntropy D hmin
  have hG' : (Fintype.card γ : ℚ) ≤ (2 : ℚ) ^ m := by exact_mod_cast hG
  have hpow : (2 : ℚ) ^ (m + 2 * t) ≤ (2 : ℚ) ^ k :=
    pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hmk
  calc
    (Fintype.card γ : ℚ) * colProb D + 0
        ≤ (2 : ℚ) ^ m * ((1 : ℚ) / (2 : ℚ) ^ k) := by
          rw [add_zero]
          exact mul_le_mul hG' hcol (colProb_nonneg D) (by positivity)
    _ ≤ (2 : ℚ) ^ m * ((1 : ℚ) / (2 : ℚ) ^ (m + 2 * t)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact one_div_le_one_div_of_le (by positivity) hpow
    _ = 4 * ((1 : ℚ) / (2 : ℚ) ^ (t + 1)) ^ 2 := by
          have ht2 : (2 : ℚ) ^ (2 * t) = ((2 : ℚ) ^ t) ^ 2 := by rw [← pow_mul, mul_comm]
          rw [pow_add, ht2, pow_succ]
          have hm : (2 : ℚ) ^ m ≠ 0 := by positivity
          have ht : (2 : ℚ) ^ t ≠ 0 := by positivity
          field_simp [hm, ht]
          ring

/-! ### 4.1: Concrete Computable Toeplitz `2`-Universal Hash Family -/

/-- XOR sum of a Boolean vector `f : Fin k → Bool`. -/
def xorAll : {k : Nat} → (Fin k → Bool) → Bool
  | 0, _ => false
  | _ + 1, f => xor (f 0) (xorAll (fun i => f i.succ))

/-- Linearity of `xorAll` over bitwise `xor`. -/
theorem xorAll_xor : ∀ {k : Nat} (f g : Fin k → Bool),
    xorAll (fun i => xor (f i) (g i)) = xor (xorAll f) (xorAll g)
  | 0, _, _ => rfl
  | _ + 1, f, g => by
      dsimp only [xorAll]
      rw [xorAll_xor (fun i => f i.succ) (fun i => g i.succ)]
      cases f 0 <;> cases g 0 <;> cases xorAll (fun i => f i.succ) <;>
        cases xorAll (fun i => g i.succ) <;> rfl

/-- Pointwise congruence for `xorAll`. -/
theorem xorAll_congr : ∀ {k : Nat} {f g : Fin k → Bool},
    (∀ i, f i = g i) → xorAll f = xorAll g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
      dsimp only [xorAll]
      rw [h 0, xorAll_congr (fun i => h i.succ)]

/-- Isolating coordinate `j₀` inside `xorAll`:
`xorAll f = xor (f j₀) (xorAll (fun j => if j = j₀ then false else f j))`. -/
theorem xorAll_split_at : ∀ {k : Nat} (j₀ : Fin k) (f : Fin k → Bool),
    xorAll f = xor (f j₀) (xorAll (fun j => if j = j₀ then false else f j))
  | 0, j₀, _ => Fin.elim0 j₀
  | k' + 1, j₀, f => by
      refine Fin.cases (motive := fun j =>
        xorAll f = xor (f j) (xorAll (fun i => if i = j then false else f i))) ?_ ?_ j₀
      · dsimp only [xorAll]
        have h1 : xor (if (0 : Fin (k' + 1)) = 0 then false else f 0)
            (xorAll (fun i => if i.succ = 0 then false else f i.succ)) =
            xorAll (fun i => f i.succ) := by
          simp only [↓reduceIte, Bool.false_xor]
          exact xorAll_congr fun i => by simp [Fin.succ_ne_zero]
        rw [h1]
      · intro j'
        dsimp only [xorAll]
        have ih := xorAll_split_at j' (fun i => f i.succ)
        have h0 : (if (0 : Fin (k' + 1)) = j'.succ then false else f 0) = f 0 := by
          have hne0 : (0 : Fin (k' + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
          simp only [hne0, ↓reduceIte]
        have hs : xorAll (fun i => if i.succ = j'.succ then false else f i.succ) =
            xorAll (fun i => if i = j' then false else f i.succ) :=
          xorAll_congr fun i => by
            by_cases hij : i = j'
            · simp [hij]
            · have hij' : i.succ ≠ j'.succ := fun h => hij (Fin.succ_inj.mp h)
              simp [hij, hij']
        rw [h0, hs, ih]
        cases f 0 <;> cases f j'.succ <;>
          cases xorAll (fun i => if i = j' then false else f i.succ) <;> rfl

/-- Computably find the largest index `j : Fin k` with `f j = true`, if any exists. -/
def findMaxTrue? : {k : Nat} → (Fin k → Bool) → Option (Fin k)
  | 0, _ => none
  | _ + 1, f =>
      match findMaxTrue? (fun i => f i.succ) with
      | some j => some j.succ
      | none => if f 0 then some 0 else none

/-- Specification of `findMaxTrue?`: if `∃ j, f j = true`, returns `some j₀` with
`f j₀ = true` and `∀ j, j₀ < j → f j = false`. -/
theorem findMaxTrue?_spec : ∀ {k : Nat} (f : Fin k → Bool),
    (∃ j, f j = true) →
    ∃ j₀, findMaxTrue? f = some j₀ ∧ f j₀ = true ∧ ∀ j, j₀ < j → f j = false
  | 0, _, ⟨j, _⟩ => Fin.elim0 j
  | k + 1, f, hex => by
      by_cases htail : ∃ i : Fin k, f i.succ = true
      · obtain ⟨j₀, hj₀_eq, hj₀_true, hj₀_max⟩ := findMaxTrue?_spec (fun i => f i.succ) htail
        refine ⟨j₀.succ, ?_, hj₀_true, ?_⟩
        · simp [findMaxTrue?, hj₀_eq]
        · intro j hj
          exact Fin.cases (motive := fun j => j₀.succ < j → f j = false)
            (fun hlt => by exact absurd hlt (Nat.not_lt_zero _))
            (fun i hlt => hj₀_max i (Fin.succ_lt_succ_iff.mp hlt)) j hj
      · have hnone : findMaxTrue? (fun i : Fin k => f i.succ) = none := by
          cases hres : findMaxTrue? (fun i : Fin k => f i.succ) with
          | none => rfl
          | some j =>
              exfalso
              -- If `findMaxTrue?` returned `some j`, wait: we prove `findMaxTrue? = some j → f j = true`!
              have : ∀ {m : Nat} (g : Fin m → Bool) (j : Fin m),
                  findMaxTrue? g = some j → g j = true := by
                intro m
                induction m with
                | zero => intro g j; exact Fin.elim0 j
                | succ m ihm =>
                    intro g j hj
                    dsimp only [findMaxTrue?] at hj
                    cases hsub : findMaxTrue? (fun i => g i.succ) with
                    | some j' =>
                        rw [hsub] at hj
                        simp only [Option.some.injEq] at hj
                        subst hj
                        exact ihm _ j' hsub
                    | none =>
                        rw [hsub] at hj
                        by_cases hg0 : g 0 = true
                        · simp only [hg0, ↓reduceIte, Option.some.injEq] at hj
                          subst hj; exact hg0
                        · simp only [hg0, Bool.false_eq_true, ↓reduceIte] at hj
                          cases hj
              exact htail ⟨j, this _ j hres⟩
        have hf0 : f 0 = true := by
          obtain ⟨j, hj⟩ := hex
          refine Fin.cases (motive := fun j => f j = true → f 0 = true)
            (fun h => h) (fun i hi => False.elim (htail ⟨i, hi⟩)) j hj
        refine ⟨0, ?_, hf0, ?_⟩
        · simp [findMaxTrue?, hnone, hf0]
        · intro j hj
          refine Fin.cases (motive := fun j => (0 : Fin (k + 1)) < j → f j = false)
            (fun hlt => absurd hlt (lt_irrefl _))
            (fun i _ => Bool.eq_false_iff.mpr fun ht => htail ⟨i, ht⟩) j hj

/-- Toeplitz binary matrix-vector product `(T · x)_i = ⊕_{j < n} (T[i + j] ∧ x_j)`. -/
def toeplitzMatMul {m n : Nat} (T : Fin (m + n) → Bool) (x : Fin n → Bool) : Fin m → Bool :=
  fun i => xorAll (fun j : Fin n => T ⟨i.1 + j.1, by omega⟩ && x j)

/-- Toeplitz affine `2`-universal hash family `h_{T, b}(x) = T · x ⊕ b` mapping `n` bits to `m`
bits with seed `(T, b) : (Fin (m + n) → Bool) × (Fin m → Bool)` (seed length `n + 2m`). -/
def toeplitzHash {m n : Nat} (seed : (Fin (m + n) → Bool) × (Fin m → Bool))
    (x : Fin n → Bool) : Fin m → Bool :=
  fun i => xor (toeplitzMatMul seed.1 x i) (seed.2 i)

/-- Slice of `T : Fin (m + n) → Bool` strictly outside the `m`-bit window `[j₀, j₀ + m)`. -/
private def outsideWindow {m n : Nat} (j₀ : Fin n) (T : Fin (m + n) → Bool) : Fin n → Bool :=
  fun k => if h : k.1 < j₀.1 then T ⟨k.1, by omega⟩ else T ⟨k.1 + m, by omega⟩

/-- **Exact `2`-Universality of `toeplitzHash`:** for any `x₁ ≠ x₂ : Fin n → Bool`,
`Pr_{(T, b)}[toeplitzHash (T, b) x₁ = toeplitzHash (T, b) x₂] = 1 / 2^m`. -/
theorem toeplitzHash_isTwoUniversal (m n : Nat) :
    IsAlmostTwoUniversal (toeplitzHash (m := m) (n := n)) 0 := by
  refine ⟨by norm_num, fun x₁ x₂ hne => ?_⟩
  let d : Fin n → Bool := fun j => xor (x₁ j) (x₂ j)
  have hex : ∃ j : Fin n, d j = true := by
    by_contra hall
    push Not at hall
    apply hne
    funext j
    have hd : d j = false := Bool.eq_false_iff.mpr (hall j)
    dsimp only [d] at hd
    cases h1 : x₁ j <;> cases h2 : x₂ j <;> simp_all
  obtain ⟨j₀, _, hj₀_true, hj₀_max⟩ := findMaxTrue?_spec d hex
  let Φ : ((Fin (m + n) → Bool) × (Fin m → Bool)) →
      (Fin n → Bool) × (Fin m → Bool) × (Fin m → Bool) :=
    fun sb => (outsideWindow j₀ sb.1, toeplitzHash sb x₁, toeplitzHash sb x₂)
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨T₁, b₁⟩ ⟨T₂, b₂⟩ hEq
    have hOut : outsideWindow j₀ T₁ = outsideWindow j₀ T₂ := congrArg Prod.fst hEq
    have hY₁ : toeplitzHash (T₁, b₁) x₁ = toeplitzHash (T₂, b₂) x₁ :=
      congrArg (fun p => p.2.1) hEq
    have hY₂ : toeplitzHash (T₁, b₁) x₂ = toeplitzHash (T₂, b₂) x₂ :=
      congrArg (fun p => p.2.2) hEq
    have hT_low : ∀ t : Nat, t < j₀.1 → ∀ ht : t < m + n, T₁ ⟨t, ht⟩ = T₂ ⟨t, ht⟩ := by
      intro t ht _
      have hk := congrFun hOut ⟨t, by omega⟩
      simpa [outsideWindow, ht] using hk
    have hT_high : ∀ t : Nat, j₀.1 + m ≤ t → ∀ ht : t < m + n, T₁ ⟨t, ht⟩ = T₂ ⟨t, ht⟩ := by
      intro t ht htlt
      have hk := congrFun hOut ⟨t - m, by omega⟩
      have hnot : ¬ (t - m < j₀.1) := by omega
      simp only [outsideWindow, hnot, ↓reduceDIte] at hk
      have hidx : (⟨t, htlt⟩ : Fin (m + n)) = ⟨(⟨t - m, by omega⟩ : Fin n).1 + m, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
      exact hk
    have hdiff_mat : toeplitzMatMul T₁ d = toeplitzMatMul T₂ d := by
      funext i
      have h1 := congrFun hY₁ i
      have h2 := congrFun hY₂ i
      have hxor : xor (toeplitzHash (T₁, b₁) x₁ i) (toeplitzHash (T₁, b₁) x₂ i) =
          xor (toeplitzHash (T₂, b₂) x₁ i) (toeplitzHash (T₂, b₂) x₂ i) := by
        rw [h1, h2]
      simp only [toeplitzHash] at hxor
      have hcancel : ∀ a b c : Bool, xor (xor a c) (xor b c) = xor a b := by
        intro a b c; cases a <;> cases b <;> cases c <;> rfl
      rw [hcancel, hcancel] at hxor
      have hlin : ∀ T, xor (toeplitzMatMul T x₁ i) (toeplitzMatMul T x₂ i) =
          toeplitzMatMul T d i := fun T => by
        dsimp only [toeplitzMatMul]
        rw [← xorAll_xor]
        refine xorAll_congr fun j => ?_
        dsimp only [d]
        cases T ⟨i.1 + j.1, by omega⟩ <;> cases x₁ j <;> cases x₂ j <;> rfl
      rwa [hlin T₁, hlin T₂] at hxor
    have hT_win : ∀ i : Nat, i < m → ∀ hi : j₀.1 + i < m + n,
        T₁ ⟨j₀.1 + i, hi⟩ = T₂ ⟨j₀.1 + i, hi⟩ := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
          intro him hi
          have hrow := congrFun hdiff_mat ⟨i, him⟩
          dsimp only [toeplitzMatMul] at hrow
          have hL := xorAll_split_at j₀ (fun j : Fin n => T₁ ⟨i + j.1, by omega⟩ && d j)
          have hR := xorAll_split_at j₀ (fun j : Fin n => T₂ ⟨i + j.1, by omega⟩ && d j)
          rw [hL, hR] at hrow
          have hrest :
              xorAll (fun j : Fin n => if j = j₀ then false else T₁ ⟨i + j.1, by omega⟩ && d j) =
              xorAll (fun j : Fin n => if j = j₀ then false else T₂ ⟨i + j.1, by omega⟩ && d j) := by
            refine xorAll_congr fun j => ?_
            by_cases hj : j = j₀
            · simp [hj]
            · simp only [hj, ↓reduceIte]
              rcases lt_trichotomy j j₀ with hlt | rfl | hgt
              · by_cases hlow : i + j.1 < j₀.1
                · rw [hT_low (i + j.1) hlow (by omega)]
                · have hi' : i + j.1 - j₀.1 < i := by omega
                  have heq_idx : (⟨i + j.1, by omega⟩ : Fin (m + n)) =
                      ⟨j₀.1 + (i + j.1 - j₀.1), by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [heq_idx, ih (i + j.1 - j₀.1) hi' (by omega) (by omega)]
              · exact absurd rfl hj
              · rw [hj₀_max j hgt, Bool.and_false, Bool.and_false]
          rw [hrest] at hrow
          rw [hj₀_true, Bool.and_true, Bool.and_true] at hrow
          have hbit : T₁ ⟨i + j₀.1, by omega⟩ = T₂ ⟨i + j₀.1, by omega⟩ := by
            cases h1 : T₁ ⟨i + j₀.1, by omega⟩ <;>
              cases h2 : T₂ ⟨i + j₀.1, by omega⟩ <;>
              cases h3 : xorAll (fun j : Fin n => if j = j₀ then false else T₂ ⟨i + j.1, by omega⟩ && d j) <;>
              simp_all
          have heq1 : (⟨j₀.1 + i, hi⟩ : Fin (m + n)) = ⟨i + j₀.1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq1]
          exact hbit
    have hT : T₁ = T₂ := by
      funext t
      rcases lt_or_ge t.1 j₀.1 with h1 | h1
      · exact hT_low t.1 h1 t.isLt
      · rcases lt_or_ge t.1 (j₀.1 + m) with h2 | h2
        · have heq_idx : t = ⟨j₀.1 + (t.1 - j₀.1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq_idx]
          exact hT_win (t.1 - j₀.1) (by omega) (by omega)
        · exact hT_high t.1 h2 t.isLt
    subst hT
    have hb : b₁ = b₂ := by
      funext i
      have h1 := congrFun hY₁ i
      dsimp only [toeplitzHash] at h1
      cases hmv : toeplitzMatMul T₁ x₁ i <;> rw [hmv] at h1
      · simpa using h1
      · cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp_all
    subst hb
    rfl
  have hcard : Fintype.card ((Fin (m + n) → Bool) × (Fin m → Bool)) =
      Fintype.card ((Fin n → Bool) × (Fin m → Bool) × (Fin m → Bool)) := by
    simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool]
    ring
  have hΦ_bij : Function.Bijective Φ :=
    (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard⟩
  have hdist : mapDist Φ (unifDist ((Fin (m + n) → Bool) × (Fin m → Bool))) =
      unifDist ((Fin n → Bool) × (Fin m → Bool) × (Fin m → Bool)) :=
    mapDist_unif_of_bijective Φ hΦ_bij
  have hev : probEvent (unifDist ((Fin (m + n) → Bool) × (Fin m → Bool)))
        (fun sb => decide (toeplitzHash sb x₁ = toeplitzHash sb x₂)) =
      probEvent (unifDist ((Fin n → Bool) × (Fin m → Bool) × (Fin m → Bool)))
        (fun y => decide (y.2.1 = y.2.2)) := by
    rw [← hdist, probEvent_mapDist]
  rw [hev]
  unfold probEvent unifDist
  have hN : (Fintype.card ((Fin n → Bool) × (Fin m → Bool) × (Fin m → Bool)) : ℚ) =
      (2 : ℚ) ^ n * (2 : ℚ) ^ m * (2 : ℚ) ^ m := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; ring
  have hcount : (∑ y : (Fin n → Bool) × (Fin m → Bool) × (Fin m → Bool),
      if decide (y.2.1 = y.2.2) = true then (1 : ℚ) else 0) = (2 : ℚ) ^ n * (2 : ℚ) ^ m := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ u : Fin n → Bool,
        (∑ y : (Fin m → Bool) × (Fin m → Bool), if decide (y.1 = y.2) = true then (1 : ℚ) else 0) =
          (2 : ℚ) ^ m := fun _ => by
      rw [Fintype.sum_prod_type]
      have hdiag : ∀ y₁ : Fin m → Bool,
          (∑ y₂ : Fin m → Bool, if decide (y₁ = y₂) = true then (1 : ℚ) else 0) = 1 := fun y₁ => by
        have : ∀ y₂ : Fin m → Bool,
            (if decide (y₁ = y₂) = true then (1 : ℚ) else 0) = (if y₂ = y₁ then 1 else 0) :=
          fun y₂ => by by_cases h : y₁ = y₂ <;> simp [h, eq_comm]
        simp_rw [this, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      have hsum_d : (∑ y₁ : Fin m → Bool, ∑ y₂ : Fin m → Bool,
          if decide ((y₁, y₂).1 = (y₁, y₂).2) = true then (1 : ℚ) else 0) =
          ∑ _y₁ : Fin m → Bool, (1 : ℚ) :=
        Finset.sum_congr rfl fun y₁ _ => hdiag y₁
      rw [hsum_d, Finset.sum_const, Finset.card_univ, Fintype.card_pi]
      simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      push_cast; rfl
    have hsum_o : (∑ u : Fin n → Bool, ∑ y : (Fin m → Bool) × (Fin m → Bool),
        if decide ((u, y).2.1 = (u, y).2.2) = true then (1 : ℚ) else 0) =
        ∑ _u : Fin n → Bool, (2 : ℚ) ^ m :=
      Finset.sum_congr rfl fun u _ => hinner u
    rw [hsum_o, Finset.sum_const, Finset.card_univ, Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rfl
  have hmul_sum :
      (∑ y : (Fin n → Bool) × (Fin m → Bool) × (Fin m → Bool),
        if decide (y.2.1 = y.2.2) = true then
          (Fintype.card ((Fin n → Bool) × (Fin m → Bool) × (Fin m → Bool)) : ℚ)⁻¹ else 0) =
      (Fintype.card ((Fin n → Bool) × (Fin m → Bool) × (Fin m → Bool)) : ℚ)⁻¹ *
        ∑ y : (Fin n → Bool) × (Fin m → Bool) × (Fin m → Bool),
          if decide (y.2.1 = y.2.2) = true then (1 : ℚ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  rw [hmul_sum, hcount, hN]
  have hcard_gamma : (Fintype.card (Fin m → Bool) : ℚ) = (2 : ℚ) ^ m := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  rw [hcard_gamma, add_zero]
  have h2n : (2 : ℚ) ^ n ≠ 0 := by positivity
  have h2m : (2 : ℚ) ^ m ≠ 0 := by positivity
  field_simp [h2n, h2m]
  exact le_rfl

/-- Concrete Leftover Hash Lemma specialized to `toeplitzHash`:
for any source `D : Dist (Fin n → Bool)` with `colProb D ≤ c` and any `ε ≥ 0` satisfying
`2^m * c ≤ 4 * ε^2`, `(S, toeplitzHash S X)` is `ε`-close to uniform. -/
theorem toeplitzHash_lhl {m n : Nat} (D : Dist (Fin n → Bool)) {ε : ℚ} (hε : 0 ≤ ε)
    (hcol : (2 : ℚ) ^ m * colProb D ≤ 4 * ε ^ 2) :
    tvDist (lhlJointDist (toeplitzHash (m := m) (n := n)) D)
      (unifDist (((Fin (m + n) → Bool) × (Fin m → Bool)) × (Fin m → Bool))) ≤ ε := by
  refine almostTwoUniversal_lhl (toeplitzHash (m := m) (n := n))
    (toeplitzHash_isTwoUniversal m n) D hε ?_
  have hcard : (Fintype.card (Fin m → Bool) : ℚ) = (2 : ℚ) ^ m := by
    simp [Fintype.card_pi, Fintype.card_bool]
  rw [hcard, add_zero]
  exact hcol

/-! ### 4.2: Explicit `k`-Wise Independent Polynomial Hash Over `ZMod p` & Moment Bound -/

/-- Degree-`< k` polynomial evaluation `∑_{j < k} a_j * x^j` over `ZMod p`. -/
def polyEvalZMod {p k : Nat} (a : Fin k → ZMod p) (x : ZMod p) : ZMod p :=
  ∑ j : Fin k, a j * x ^ j.1

private def evalPolyList {p : Nat} (cs : List (ZMod p)) (x : ZMod p) : ZMod p :=
  match cs with
  | [] => 0
  | c :: cs' => c + x * evalPolyList cs' x

private def addPolyList {p : Nat} : List (ZMod p) → List (ZMod p) → List (ZMod p)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addPolyList xs ys

private theorem evalPolyList_add {p : Nat} (xs ys : List (ZMod p)) (x : ZMod p) :
    evalPolyList (addPolyList xs ys) x = evalPolyList xs x + evalPolyList ys x := by
  induction xs generalizing ys with
  | nil => simp [addPolyList, evalPolyList]
  | cons a as ih =>
      cases ys with
      | nil => simp [addPolyList, evalPolyList]
      | cons b bs =>
          simp only [addPolyList, evalPolyList, ih bs]
          ring

private theorem length_addPolyList {p : Nat} (xs ys : List (ZMod p)) :
    (addPolyList xs ys).length ≤ max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [addPolyList]
  | cons a as ih =>
      cases ys with
      | nil => simp [addPolyList]
      | cons b bs =>
          simp only [addPolyList, List.length_cons]
          have := ih bs
          omega

private def scalePolyList {p : Nat} (s : ZMod p) (cs : List (ZMod p)) : List (ZMod p) :=
  cs.map (s * ·)

private theorem evalPolyList_scale {p : Nat} (s : ZMod p) (cs : List (ZMod p)) (x : ZMod p) :
    evalPolyList (scalePolyList s cs) x = s * evalPolyList cs x := by
  induction cs with
  | nil => simp [scalePolyList, evalPolyList]
  | cons c cs' ih =>
      simp only [scalePolyList, List.map_cons, evalPolyList]
      rw [show (scalePolyList s cs') = cs'.map (s * ·) from rfl] at ih
      rw [ih]
      ring

private def mulXSubList {p : Nat} (r : ZMod p) (cs : List (ZMod p)) : List (ZMod p) :=
  addPolyList (0 :: cs) (scalePolyList (-r) cs)

private theorem evalPolyList_mulXSub {p : Nat} (r : ZMod p) (cs : List (ZMod p)) (x : ZMod p) :
    evalPolyList (mulXSubList r cs) x = (x - r) * evalPolyList cs x := by
  unfold mulXSubList
  rw [evalPolyList_add, evalPolyList, evalPolyList_scale]
  ring

private theorem length_mulXSub {p : Nat} (r : ZMod p) (cs : List (ZMod p)) :
    (mulXSubList r cs).length ≤ cs.length + 1 := by
  unfold mulXSubList
  have h1 := length_addPolyList (0 :: cs) (scalePolyList (-r) cs)
  have h2 : (scalePolyList (-r) cs).length = cs.length := by
    simp [scalePolyList]
  rw [List.length_cons, h2] at h1
  omega

private theorem evalPolyList_eq_polyEvalZMod {p k : Nat} (cs : List (ZMod p))
    (hlen : cs.length ≤ k) (x : ZMod p) :
    polyEvalZMod (fun j : Fin k => cs.getD j.1 0) x = evalPolyList cs x := by
  induction cs generalizing k with
  | nil =>
      simp [polyEvalZMod, evalPolyList]
  | cons c cs' ih =>
      cases k with
      | zero => simp at hlen
      | succ k' =>
          simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen
          unfold polyEvalZMod
          rw [Fin.sum_univ_succ]
          simp only [List.getD_cons_zero, Fin.val_zero, pow_zero, mul_one,
            Fin.val_succ, List.getD_cons_succ, pow_succ']
          have hfac : (∑ i : Fin k', cs'.getD i.1 0 * (x * x ^ i.1)) =
              x * polyEvalZMod (fun i : Fin k' => cs'.getD i.1 0) x := by
            unfold polyEvalZMod
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hfac, ih hlen]
          rfl

private def polyProdList {p : Nat} : List (ZMod p) → List (ZMod p)
  | [] => [1]
  | r :: rs => mulXSubList r (polyProdList rs)

private theorem length_polyProdList {p : Nat} (rs : List (ZMod p)) :
    (polyProdList rs).length ≤ rs.length + 1 := by
  induction rs with
  | nil => simp [polyProdList]
  | cons r rs' ih =>
      dsimp only [polyProdList]
      have h := length_mulXSub r (polyProdList rs')
      simp only [List.length_cons]
      omega

private theorem evalPolyList_polyProdList {p : Nat} (rs : List (ZMod p)) (x : ZMod p) :
    evalPolyList (polyProdList rs) x = (rs.map (fun r => x - r)).prod := by
  induction rs with
  | nil => simp [polyProdList, evalPolyList]
  | cons r rs' ih =>
      simp only [polyProdList, evalPolyList_mulXSub, ih, List.map_cons, List.prod_cons]

private theorem evalPolyList_polyProdList_eq_zero_of_mem {p : Nat} (rs : List (ZMod p))
    {r : ZMod p} (hr : r ∈ rs) :
    evalPolyList (polyProdList rs) r = 0 := by
  rw [evalPolyList_polyProdList]
  exact List.prod_eq_zero (List.mem_map.mpr ⟨r, hr, sub_self r⟩)

private theorem evalPolyList_polyProdList_ne_zero_of_not_mem {p : Nat} [Fact p.Prime]
    (rs : List (ZMod p)) {x : ZMod p} (hx : x ∉ rs) :
    evalPolyList (polyProdList rs) x ≠ 0 := by
  rw [evalPolyList_polyProdList]
  intro h0
  have hmem := List.prod_eq_zero_iff.mp h0
  obtain ⟨r, hr, hsub⟩ := List.mem_map.mp hmem
  exact hx (sub_eq_zero.mp hsub ▸ hr)

/-- **Surjectivity of Degree-`< k` Polynomial Evaluation on Any `s ≤ k` Distinct Points:**
via explicit Lagrange interpolation over `ZMod p`. -/
theorem polyEvalZMod_surjective_on_tuples {p k s : Nat} [Fact p.Prime] (hs : s ≤ k)
    (u : Fin s → ZMod p) (hu : Function.Injective u) (v : Fin s → ZMod p) :
    ∃ a : Fin k → ZMod p, ∀ i : Fin s, polyEvalZMod a (u i) = v i := by
  let L : Fin s → List (ZMod p) := fun i =>
    let rs := ((List.finRange s).filter (fun j => decide (j ≠ i))).map u
    let prod := polyProdList rs
    scalePolyList (v i * (evalPolyList prod (u i))⁻¹) prod
  have hL_len : ∀ i : Fin s, (L i).length ≤ s := by
    intro i
    dsimp only [L, scalePolyList]
    rw [List.length_map]
    have hp := length_polyProdList (((List.finRange s).filter (fun j => decide (j ≠ i))).map u)
    rw [List.length_map] at hp
    have hflt : ((List.finRange s).filter (fun j => decide (j ≠ i))).length < s := by
      have hmem : i ∈ List.finRange s := List.mem_finRange i
      have hsub : ((List.finRange s).filter (fun j => decide (j ≠ i))).length ≤ (List.finRange s).length :=
        List.length_filter_le _ _
      have hne : ((List.finRange s).filter (fun j => decide (j ≠ i))) ≠ List.finRange s := by
        intro heq
        have hi : i ∈ (List.finRange s).filter (fun j => decide (j ≠ i)) := by
          rw [heq]; exact hmem
        simp at hi
      have hlt : ((List.finRange s).filter (fun j => decide (j ≠ i))).length ≠ (List.finRange s).length := by
        intro hlen
        have := List.Sublist.eq_of_length (List.filter_sublist) hlen
        exact hne this
      rw [List.length_finRange] at hsub hlt
      omega
    omega
  have hL_eval : ∀ i j : Fin s, evalPolyList (L i) (u j) = if j = i then v i else 0 := by
    intro i j
    dsimp only [L]
    rw [evalPolyList_scale]
    set rs := ((List.finRange s).filter (fun j' => decide (j' ≠ i))).map u
    have hnin : u i ∉ rs := by
      intro hm
      obtain ⟨j', hj', heq⟩ := List.mem_map.mp hm
      have hji : j' ≠ i := by simpa using (List.mem_filter.mp hj').2
      exact hji (hu heq)
    have hne0 : evalPolyList (polyProdList rs) (u i) ≠ 0 :=
      evalPolyList_polyProdList_ne_zero_of_not_mem rs hnin
    by_cases hji : j = i
    · subst hji
      simp [hne0]
    · have hjmem : u j ∈ rs := by
        refine List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hji]⟩, rfl⟩
      simp only [hji, ↓reduceIte, evalPolyList_polyProdList_eq_zero_of_mem rs hjmem, mul_zero]
  let total : List (ZMod p) := (List.finRange s).foldr (fun i acc => addPolyList (L i) acc) []
  have hsum_finRange : ∀ (k : Nat) (g : Fin k → ZMod p),
      ((List.finRange k).map g).sum = ∑ i : Fin k, g i := fun k => by
    induction k with
    | zero => intro g; simp
    | succ k ih =>
        intro g
        rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ,
          List.map_map]
        exact congrArg (_ + ·) (ih (fun i => g i.succ))
  have htotal_eval : ∀ x : ZMod p, evalPolyList total x = ∑ i : Fin s, evalPolyList (L i) x := by
    intro x
    have hgen : ∀ (xs : List (Fin s)),
        evalPolyList (xs.foldr (fun i acc => addPolyList (L i) acc) []) x =
          (xs.map (fun i => evalPolyList (L i) x)).sum := fun xs => by
      induction xs with
      | nil => simp [evalPolyList]
      | cons i xs ih =>
          simp only [List.foldr_cons, evalPolyList_add, ih, List.map_cons, List.sum_cons]
    dsimp only [total]
    rw [hgen, hsum_finRange]
  have htotal_len : total.length ≤ s := by
    have hgen : ∀ (xs : List (Fin s)),
        (xs.foldr (fun i acc => addPolyList (L i) acc) []).length ≤ s := fun xs => by
      induction xs with
      | nil => simp
      | cons i xs ih =>
          simp only [List.foldr_cons]
          exact le_trans (length_addPolyList _ _) (max_le (hL_len i) ih)
    exact hgen (List.finRange s)
  refine ⟨fun j : Fin k => total.getD j.1 0, fun i => ?_⟩
  rw [evalPolyList_eq_polyEvalZMod total (le_trans htotal_len hs), htotal_eval]
  have hterm : ∀ j : Fin s, evalPolyList (L j) (u i) = if i = j then v j else 0 :=
    fun j => hL_eval j i
  simp_rw [hterm]
  rw [Finset.sum_ite_eq Finset.univ i v]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- **Exact `k`-Wise Independence of `polyEvalZMod`:**
For any prime `p`, degree bound `k`, and any `s ≤ k` distinct evaluation points `u : Fin s → ZMod p`,
evaluating a uniformly random degree-`< k` polynomial at `(u 0, ..., u (s - 1))` produces the exact
uniform distribution on `Fin s → ZMod p`. -/
theorem kWisePolyHash_uniform_on_tuples {p k s : Nat} [Fact p.Prime] (hs : s ≤ k)
    (u : Fin s → ZMod p) (hu : Function.Injective u) :
    mapDist (fun a : Fin k → ZMod p => fun i : Fin s => polyEvalZMod a (u i))
      (unifDist (Fin k → ZMod p)) = unifDist (Fin s → ZMod p) := by
  let φ : (Fin k → ZMod p) → (Fin s → ZMod p) := fun a i => polyEvalZMod a (u i)
  have hadd : ∀ a b : Fin k → ZMod p, φ (a + b) = φ a + φ b := by
    intro a b
    funext i
    simp only [φ, polyEvalZMod, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hsurj : ∀ v : Fin s → ZMod p, ∃ a : Fin k → ZMod p, φ a = v := by
    intro v
    obtain ⟨a, ha⟩ := polyEvalZMod_surjective_on_tuples hs u hu v
    exact ⟨a, funext ha⟩
  let kerCard : Nat := (Finset.univ.filter (fun a : Fin k → ZMod p => φ a = 0)).card
  refine mapDist_unif_of_regular φ kerCard fun v => ?_
  obtain ⟨a₀, ha₀⟩ := hsurj v
  refine Finset.card_bij (fun a _ => a - a₀) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have hsub : φ (a - a₀) + φ a₀ = φ a := by
      rw [← hadd (a - a₀) a₀, sub_add_cancel]
    rw [ha, ha₀] at hsub
    have : φ (a - a₀) + v = 0 + v := by rwa [zero_add]
    exact add_right_cancel this
  · intro a₁ _ a₂ _ heq
    exact sub_left_inj.mp heq
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    refine ⟨a + a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right a a₀⟩
    rw [hadd, ha, ha₀, zero_add]

private theorem expect_pi_zero_of_coord_zero {p : Nat} [Fact p.Prime] :
    ∀ (m : Nat) (i₀ : Fin m) (F₀ : ZMod p → ℚ) (F₁ : (Fin m → ZMod p) → ℚ),
      (∑ z : ZMod p, F₀ z = 0) →
      (∀ v z, F₁ (Function.update v i₀ z) = F₁ v) →
      (∑ v : Fin m → ZMod p, F₀ (v i₀) * F₁ v) = 0
  | 0, i₀, _, _, _, _ => Fin.elim0 i₀
  | m + 1, i₀, F₀, F₁, hF0, hF1 => by
      let e : (Fin (m + 1) → ZMod p) ≃ ZMod p × (Fin m → ZMod p) :=
        { toFun := fun v => (v 0, fun j => v j.succ)
          invFun := fun pr => Fin.cons (α := fun _ => ZMod p) pr.1 pr.2
          left_inv := fun v => by
            funext i
            refine Fin.cases (motive := fun i =>
              Fin.cons (α := fun _ => ZMod p) (v 0) (fun j => v j.succ) i = v i)
              rfl (fun _ => rfl) i
          right_inv := fun ⟨x, w⟩ => by
            ext <;> rfl }
      rw [Fintype.sum_equiv e _ (fun pr => F₀ (e.symm pr i₀) * F₁ (e.symm pr))
        (fun v => by rw [e.symm_apply_apply])]
      rw [Fintype.sum_prod_type]
      refine Fin.cases (motive := fun i₀ =>
        (∀ v z, F₁ (Function.update v i₀ z) = F₁ v) →
        ∑ x : ZMod p, ∑ w : Fin m → ZMod p,
          F₀ (Fin.cons (α := fun _ => ZMod p) x w i₀) *
            F₁ (Fin.cons (α := fun _ => ZMod p) x w) = 0) ?_ ?_ i₀ hF1
      · intro hF1'
        have hconst : ∀ (x : ZMod p) (w : Fin m → ZMod p),
            F₁ (Fin.cons (α := fun _ => ZMod p) x w) =
              F₁ (Fin.cons (α := fun _ => ZMod p) 0 w) := fun x w => by
          have hupd : Function.update (Fin.cons (α := fun _ => ZMod p) 0 w) 0 x =
              Fin.cons (α := fun _ => ZMod p) x w := by
            funext i
            refine Fin.cases (motive := fun i =>
              Function.update (Fin.cons (α := fun _ => ZMod p) 0 w) 0 x i =
              Fin.cons (α := fun _ => ZMod p) x w i)
              rfl (fun j => by simp [Function.update, Fin.succ_ne_zero]) i
          rw [← hupd, hF1']
        simp_rw [Fin.cons_zero, hconst]
        have hfac : ∀ x : ZMod p,
            (∑ w : Fin m → ZMod p, F₀ x * F₁ (Fin.cons (α := fun _ => ZMod p) 0 w)) =
            F₀ x * ∑ w : Fin m → ZMod p, F₁ (Fin.cons (α := fun _ => ZMod p) 0 w) := fun x =>
          (Finset.mul_sum _ _ _).symm
        simp_rw [hfac, ← Finset.sum_mul, hF0, zero_mul]
      · intro j₀ hF1'
        refine Finset.sum_eq_zero fun x _ => ?_
        have ih := expect_pi_zero_of_coord_zero m j₀ F₀
          (fun w => F₁ (Fin.cons (α := fun _ => ZMod p) x w)) hF0
          (fun w z => by
            have hupd : Function.update (Fin.cons (α := fun _ => ZMod p) x w) j₀.succ z =
                Fin.cons (α := fun _ => ZMod p) x (Function.update w j₀ z) := by
              funext i
              refine Fin.cases (motive := fun i =>
                Function.update (Fin.cons (α := fun _ => ZMod p) x w) j₀.succ z i =
                Fin.cons (α := fun _ => ZMod p) x (Function.update w j₀ z) i)
                (by
                  have hne0 : (0 : Fin (m + 1)) ≠ j₀.succ := (Fin.succ_ne_zero j₀).symm
                  simp [Function.update, hne0])
                (fun j => by
                  by_cases hj : j = j₀
                  · subst hj; simp [Function.update]
                  · simp [Function.update, hj, Fin.succ_inj]) i
            rw [← hupd, hF1'])
        simpa using ih

private theorem choose_le_pow_nat (t r : Nat) : Nat.choose t r ≤ t ^ r := by
  induction t generalizing r with
  | zero => cases r <;> simp
  | succ t' ih =>
      cases r with
      | zero => simp
      | succ r' =>
          rw [Nat.choose_succ_succ]
          have h1 := ih r'
          have h2 := ih (r' + 1)
          have h3 : t' ^ r' * (t' + 1) ≤ (t' + 1) ^ r' * (t' + 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ t') r')
          have hpow1 : t' ^ (r' + 1) = t' ^ r' * t' := Nat.pow_succ t' r'
          have hpow2 : (t' + 1) ^ (r' + 1) = (t' + 1) ^ r' * (t' + 1) := Nat.pow_succ (t' + 1) r'
          rw [hpow2]
          nlinarith [h1, h2, h3, hpow1]

private theorem exists_superset_card_eq_fin {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) {r : Nat} (hle : S.card ≤ r) (hr : r ≤ Fintype.card α) :
    ∃ T : Finset α, S ⊆ T ∧ T.card = r := by
  have hdiff : ∀ d : Nat, ∀ S : Finset α, S.card + d = r → S.card ≤ r → r ≤ Fintype.card α →
      ∃ T : Finset α, S ⊆ T ∧ T.card = r := by
    intro d
    induction d with
    | zero =>
        intro S hsum _ _
        exact ⟨S, Finset.Subset.rfl, by omega⟩
    | succ d ih =>
        intro S hsum _ hcard
        have hlt : S.card < (Finset.univ : Finset α).card := by
          rw [Finset.card_univ]; omega
        have hne : (Finset.univ \ S).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
          have := Finset.card_le_card hempty
          omega
        obtain ⟨x, hx⟩ := hne
        have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
        obtain ⟨T, hST, hTcard⟩ := ih (insert x S)
          (by rw [Finset.card_insert_of_notMem hxS]; omega)
          (by rw [Finset.card_insert_of_notMem hxS]; omega) hcard
        exact ⟨T, Finset.Subset.trans (Finset.subset_insert x S) hST, hTcard⟩
  exact hdiff (r - S.card) S (by omega) hle hr

private theorem card_tuples_image_le {t r : Nat} (hr : 1 ≤ r) :
    ((Finset.univ : Finset (Fin (2 * r) → Fin t)).filter
      (fun τ => (Finset.univ.image τ).card ≤ r)).card ≤ t ^ r * r ^ (2 * r) := by
  by_cases htr : t ≤ r
  · calc
      ((Finset.univ : Finset (Fin (2 * r) → Fin t)).filter
          (fun τ => (Finset.univ.image τ).card ≤ r)).card
          ≤ (Finset.univ : Finset (Fin (2 * r) → Fin t)).card := Finset.card_filter_le _ _
      _ = t ^ (2 * r) := by simp [Finset.card_univ, Fintype.card_pi, Fintype.card_fin]
      _ = t ^ r * t ^ r := by rw [two_mul, Nat.pow_add]
      _ ≤ t ^ r * r ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htr r)
      _ ≤ t ^ r * r ^ (2 * r) := by
          refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (by omega))
  · have hrt : r ≤ t := by omega
    let families : Finset (Finset (Fin t)) := Finset.powersetCard r Finset.univ
    have hsub :
        (Finset.univ : Finset (Fin (2 * r) → Fin t)).filter
          (fun τ => (Finset.univ.image τ).card ≤ r) ⊆
        families.biUnion (fun T => Finset.univ.filter (fun τ : Fin (2 * r) → Fin t => ∀ j, τ j ∈ T)) := by
      intro τ hτ
      have hcard : (Finset.univ.image τ).card ≤ r := (Finset.mem_filter.mp hτ).2
      obtain ⟨T, hsubT, hTcard⟩ := exists_superset_card_eq_fin (Finset.univ.image τ) hcard
        (by simpa using hrt)
      refine Finset.mem_biUnion.mpr ⟨T, ?_, ?_⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ τ, fun j => ?_⟩
        exact hsubT (Finset.mem_image_of_mem τ (Finset.mem_univ j))
    have hfiber : ∀ T ∈ families,
        (Finset.univ.filter (fun τ : Fin (2 * r) → Fin t => ∀ j, τ j ∈ T)).card ≤ r ^ (2 * r) := by
      intro T hT
      have hTc : T.card = r := (Finset.mem_powersetCard.mp hT).2
      let liftFn : (Fin (2 * r) → T) → (Fin (2 * r) → Fin t) := fun g j => (g j).1
      have hsub_img :
          (Finset.univ.filter (fun τ : Fin (2 * r) → Fin t => ∀ j, τ j ∈ T)) ⊆
          Finset.univ.image liftFn := by
        intro τ hτ
        have hall : ∀ j, τ j ∈ T := (Finset.mem_filter.mp hτ).2
        exact Finset.mem_image.mpr ⟨fun j => ⟨τ j, hall j⟩, Finset.mem_univ _, rfl⟩
      calc
        (Finset.univ.filter (fun τ : Fin (2 * r) → Fin t => ∀ j, τ j ∈ T)).card
            ≤ (Finset.univ.image liftFn).card := Finset.card_le_card hsub_img
        _ ≤ (Finset.univ : Finset (Fin (2 * r) → T)).card := Finset.card_image_le
        _ = r ^ (2 * r) := by simp [Finset.card_univ, Fintype.card_pi, hTc]
    calc
      ((Finset.univ : Finset (Fin (2 * r) → Fin t)).filter
          (fun τ => (Finset.univ.image τ).card ≤ r)).card
          ≤ (families.biUnion
              (fun T => Finset.univ.filter (fun τ : Fin (2 * r) → Fin t => ∀ j, τ j ∈ T))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ T ∈ families,
            (Finset.univ.filter (fun τ : Fin (2 * r) → Fin t => ∀ j, τ j ∈ T)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ families, r ^ (2 * r) := Finset.sum_le_sum fun T hT => hfiber T hT
      _ = families.card * r ^ (2 * r) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = Nat.choose t r * r ^ (2 * r) := by
            simp [families, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ ≤ t ^ r * r ^ (2 * r) := Nat.mul_le_mul_right _ (choose_le_pow_nat t r)

/-- **`2r`-Wise Independent Moment Concentration Bound:**
Let `p` be prime, `1 ≤ r`, `t ≤ p`, and `B : ZMod p → Bool` with density
`μ = probEvent (unifDist (ZMod p)) B > 0`. Choosing `t` sample points via a uniformly random
degree-`< 2r` polynomial `f_a(u) = polyEvalZMod a (u.1 : ZMod p)`, the probability that NONE of
the `t` samples hit `B` is at most `(t ^ r * r ^ (2 * r)) / (t * μ) ^ (2 * r)`. -/
theorem kWise_zero_prob_le {p r t : Nat} [Fact p.Prime] (hr : 1 ≤ r) (ht : t ≤ p)
    (htpos : 1 ≤ t) (B : ZMod p → Bool) :
    let μ : ℚ := probEvent (unifDist (ZMod p)) B
    0 < μ →
    probEvent (unifDist (Fin (2 * r) → ZMod p))
      (fun a => decide (∀ u : Fin t, B (polyEvalZMod a (u.1 : ZMod p)) = false)) ≤
      ((t : ℚ) ^ r * (r : ℚ) ^ (2 * r)) / ((t : ℚ) * μ) ^ (2 * r) := by
  intro μ hμ
  let U := unifDist (Fin (2 * r) → ZMod p)
  let Y : Fin t → (Fin (2 * r) → ZMod p) → ℚ := fun u a =>
    (if B (polyEvalZMod a (u.1 : ZMod p)) = true then (1 : ℚ) else 0) - μ
  let Z : (Fin (2 * r) → ZMod p) → ℚ := fun a => ∑ u : Fin t, Y u a
  have hZ_miss : ∀ a, (∀ u : Fin t, B (polyEvalZMod a (u.1 : ZMod p)) = false) →
      (Z a) ^ (2 * r) = ((t : ℚ) * μ) ^ (2 * r) := by
    intro a ha
    have hZ : Z a = -((t : ℚ) * μ) := by
      dsimp only [Z, Y]
      have hterm : ∀ u : Fin t,
          ((if B (polyEvalZMod a (u.1 : ZMod p)) = true then (1 : ℚ) else 0) - μ) = -μ := by
        intro u
        simp [ha u]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hZ, Even.neg_pow (by exact ⟨r, by omega⟩)]
  have hmarkov : ((t : ℚ) * μ) ^ (2 * r) *
      probEvent U (fun a => decide (∀ u : Fin t, B (polyEvalZMod a (u.1 : ZMod p)) = false)) ≤
      expect U (fun a => (Z a) ^ (2 * r)) := by
    unfold probEvent expect
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : ∀ u : Fin t, B (polyEvalZMod a (u.1 : ZMod p)) = false
    · have hd : decide (∀ u : Fin t, B (polyEvalZMod a (u.1 : ZMod p)) = false) = true :=
        decide_eq_true ha
      simp only [hd, ↓reduceIte]
      have hZeq := hZ_miss a ha
      exact le_of_eq (by rw [hZeq, mul_comm])
    · have hd : decide (∀ u : Fin t, B (polyEvalZMod a (u.1 : ZMod p)) = false) = false :=
        decide_eq_false ha
      simp only [hd, Bool.false_eq_true, ↓reduceIte, mul_zero]
      have hpow_nn : 0 ≤ (Z a) ^ (2 * r) := Even.pow_nonneg ⟨r, by omega⟩ (Z a)
      exact mul_nonneg (U.nonneg a) hpow_nn
  have hexp_expand : expect U (fun a => (Z a) ^ (2 * r)) =
      ∑ τ : Fin (2 * r) → Fin t, expect U (fun a => ∏ j : Fin (2 * r), Y (τ j) a) := by
    unfold expect
    have hpow : ∀ a, (Z a) ^ (2 * r) = ∑ τ : Fin (2 * r) → Fin t, ∏ j : Fin (2 * r), Y (τ j) a := by
      intro a
      dsimp only [Z]
      rw [Finset.sum_pow']
      refine Finset.sum_congr rfl fun τ _ => rfl
    simp_rw [hpow, Finset.mul_sum]
    exact Finset.sum_comm
  have hsingle_zero : ∀ τ : Fin (2 * r) → Fin t,
      (∃ j₀ : Fin (2 * r), ∀ j : Fin (2 * r), j ≠ j₀ → τ j ≠ τ j₀) →
      expect U (fun a => ∏ j : Fin (2 * r), Y (τ j) a) = 0 := by
    intro τ ⟨j₀, hj₀⟩
    let S : Finset (Fin t) := Finset.univ.image τ
    let l : List (Fin t) := S.sort (· ≤ ·)
    have hl_nodup : l.Nodup := S.sort_nodup (· ≤ ·)
    have hl_len : l.length ≤ 2 * r := by
      have hlen : l.length = S.card := S.length_sort (· ≤ ·)
      rw [hlen]
      calc
        S.card ≤ (Finset.univ : Finset (Fin (2 * r))).card := Finset.card_image_le
        _ = 2 * r := by simp
    have hmem_l : ∀ j : Fin (2 * r), τ j ∈ l := fun j =>
      (S.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem τ (Finset.mem_univ j))
    let uFn : Fin l.length → ZMod p := fun i => (l[i].1 : ZMod p)
    have huFn_inj : Function.Injective uFn := by
      intro i₁ i₂ heq
      have h1 : l[i₁].1 < p := lt_of_lt_of_le l[i₁].isLt ht
      have h2 : l[i₂].1 < p := lt_of_lt_of_le l[i₂].isLt ht
      have hv1 : ((l[i₁].1 : ZMod p).val) = l[i₁].1 := ZMod.val_natCast_of_lt h1
      have hv2 : ((l[i₂].1 : ZMod p).val) = l[i₂].1 := ZMod.val_natCast_of_lt h2
      have hval : l[i₁].1 = l[i₂].1 := by
        calc
          l[i₁].1 = (uFn i₁).val := hv1.symm
          _ = (uFn i₂).val := congrArg ZMod.val heq
          _ = l[i₂].1 := hv2
      have hfin : l[i₁] = l[i₂] := Fin.ext hval
      exact Fin.ext (hl_nodup.getElem_inj_iff.mp hfin)
    have hidx : ∀ j : Fin (2 * r), ∃ i : Fin l.length, l[i] = τ j := fun j => by
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (hmem_l j)
      exact ⟨⟨i, hi⟩, heq⟩
    choose idx hidx_eq using hidx
    let i₀ : Fin l.length := idx j₀
    have hi₀_ne : ∀ j : Fin (2 * r), j ≠ j₀ → idx j ≠ i₀ := by
      intro j hne heq
      apply hj₀ j hne
      rw [← hidx_eq j, ← hidx_eq j₀, heq]
    let F₀ : ZMod p → ℚ := fun z => (if B z = true then (1 : ℚ) else 0) - μ
    let F₁ : (Fin l.length → ZMod p) → ℚ := fun v =>
      ∏ j ∈ Finset.univ.erase j₀, F₀ (v (idx j))
    have hF0_zero : ∑ z : ZMod p, F₀ z = 0 := by
      have hsum : ∑ z : ZMod p, (if B z = true then (1 : ℚ) else 0) = (p : ℚ) * μ := by
        dsimp only [μ, probEvent, unifDist]
        rw [ZMod.card p]
        have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
        have hrw : (∑ z : ZMod p, if B z = true then (p : ℚ)⁻¹ else 0) =
            (p : ℚ)⁻¹ * ∑ z : ZMod p, (if B z = true then (1 : ℚ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
        rw [hrw]
        field_simp [hp_ne]
      simp only [F₀, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
        ZMod.card p, nsmul_eq_mul, sub_self]
    have hF1_upd : ∀ v z, F₁ (Function.update v i₀ z) = F₁ v := by
      intro v z
      dsimp only [F₁]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      rw [Function.update_of_ne (hi₀_ne j hne)]
    have hsplit_prod : ∀ a : Fin (2 * r) → ZMod p,
        (∏ j : Fin (2 * r), Y (τ j) a) =
          F₀ (polyEvalZMod a (uFn i₀)) *
            ∏ j ∈ Finset.univ.erase j₀, F₀ (polyEvalZMod a (uFn (idx j))) := by
      intro a
      rw [← Finset.mul_prod_erase Finset.univ (fun j => Y (τ j) a) (Finset.mem_univ j₀)]
      have hY_eq : ∀ j : Fin (2 * r), Y (τ j) a = F₀ (polyEvalZMod a (uFn (idx j))) := by
        intro j
        dsimp only [Y, F₀, uFn]
        rw [hidx_eq j]
      rw [hY_eq j₀]
      congr 1
      refine Finset.prod_congr rfl fun j _ => hY_eq j
    have hunif := kWisePolyHash_uniform_on_tuples hl_len uFn huFn_inj
    have hexp_eq : expect U (fun a => ∏ j : Fin (2 * r), Y (τ j) a) =
        expect (unifDist (Fin l.length → ZMod p)) (fun v => F₀ (v i₀) * F₁ v) := by
      rw [← hunif, expect_mapDist]
      unfold expect
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only
      rw [hsplit_prod a]
    rw [hexp_eq]
    unfold expect
    simp_rw [unifDist_apply, ← Finset.mul_sum]
    rw [expect_pi_zero_of_coord_zero l.length i₀ F₀ F₁ hF0_zero hF1_upd, mul_zero]
  have hY_abs_le : ∀ u a, |Y u a| ≤ 1 := by
    intro u a
    have hμ0 : 0 ≤ μ := le_of_lt hμ
    have hμ1 : μ ≤ 1 := probEvent_le_one _ _
    dsimp only [Y]
    split_ifs
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
  have habs_prod : ∀ (s : Finset (Fin (2 * r))) (g : Fin (2 * r) → ℚ),
      (∀ j ∈ s, |g j| ≤ 1) → |∏ j ∈ s, g j| ≤ 1 := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, abs_mul]
        have ha1 := hg a (Finset.mem_insert_self a s)
        have hs1 := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
        nlinarith [abs_nonneg (g a), abs_nonneg (∏ j ∈ s, g j)]
  have hterm_le_one : ∀ τ : Fin (2 * r) → Fin t,
      expect U (fun a => ∏ j : Fin (2 * r), Y (τ j) a) ≤ 1 := by
    intro τ
    unfold expect
    calc
      ∑ a : Fin (2 * r) → ZMod p, U.p a * ∏ j : Fin (2 * r), Y (τ j) a
          ≤ ∑ a : Fin (2 * r) → ZMod p, U.p a * 1 := by
            refine Finset.sum_le_sum fun a _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (U.nonneg a)
            have habs : |∏ j : Fin (2 * r), Y (τ j) a| ≤ 1 :=
              habs_prod Finset.univ (fun j => Y (τ j) a) (fun j _ => hY_abs_le (τ j) a)
            exact (abs_le.mp habs).2
      _ = 1 := by simp [U.sum_one]
  have hnosingle_card : ∀ τ : Fin (2 * r) → Fin t,
      (¬ ∃ j₀ : Fin (2 * r), ∀ j : Fin (2 * r), j ≠ j₀ → τ j ≠ τ j₀) →
      (Finset.univ.image τ).card ≤ r := by
    intro τ hno
    have h2 : ∀ x ∈ Finset.univ.image τ,
        2 ≤ (Finset.univ.filter (fun j : Fin (2 * r) => τ j = x)).card := by
      intro x hx
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hx
      have hne : ∃ j₂ : Fin (2 * r), j₂ ≠ j₁ ∧ τ j₂ = τ j₁ := by
        by_contra hall
        push Not at hall
        exact hno ⟨j₁, hall⟩
      obtain ⟨j₂, hne, heq⟩ := hne
      have hsub : {j₁, j₂} ⊆ Finset.univ.filter (fun j : Fin (2 * r) => τ j = τ j₁) := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · simp
        · rw [Finset.mem_singleton.mp hj']
          simp [heq]
      calc
        2 = ({j₁, j₂} : Finset (Fin (2 * r))).card := (Finset.card_pair hne.symm).symm
        _ ≤ (Finset.univ.filter (fun j : Fin (2 * r) => τ j = τ j₁)).card :=
            Finset.card_le_card hsub
    have hsum_fibers : (∑ x ∈ Finset.univ.image τ,
        (Finset.univ.filter (fun j : Fin (2 * r) => τ j = x)).card) = 2 * r := by
      have h := Finset.card_eq_sum_card_fiberwise (f := τ)
        (s := (Finset.univ : Finset (Fin (2 * r))))
        (t := Finset.univ.image τ)
        (fun j _ => Finset.mem_image_of_mem τ (Finset.mem_univ j))
      simpa using h.symm
    have hmul2 : 2 * (Finset.univ.image τ).card ≤ 2 * r := by
      calc
        2 * (Finset.univ.image τ).card
            = ∑ _x ∈ Finset.univ.image τ, 2 := by simp [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ x ∈ Finset.univ.image τ,
              (Finset.univ.filter (fun j : Fin (2 * r) => τ j = x)).card :=
            Finset.sum_le_sum h2
        _ = 2 * r := hsum_fibers
    omega
  have hexp_bound : expect U (fun a => (Z a) ^ (2 * r)) ≤ (t : ℚ) ^ r * (r : ℚ) ^ (2 * r) := by
    rw [hexp_expand]
    let bad := (Finset.univ : Finset (Fin (2 * r) → Fin t)).filter
      (fun τ => (Finset.univ.image τ).card ≤ r)
    calc
      ∑ τ : Fin (2 * r) → Fin t, expect U (fun a => ∏ j : Fin (2 * r), Y (τ j) a)
          ≤ ∑ τ : Fin (2 * r) → Fin t, if τ ∈ bad then (1 : ℚ) else 0 := by
            refine Finset.sum_le_sum fun τ _ => ?_
            by_cases hs : ∃ j₀, ∀ j, j ≠ j₀ → τ j ≠ τ j₀
            · rw [hsingle_zero τ hs]
              split_ifs <;> norm_num
            · have hbad : τ ∈ bad :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hnosingle_card τ hs⟩
              simp only [hbad, ↓reduceIte]
              exact hterm_le_one τ
      _ = (bad.card : ℚ) := by
            rw [← Finset.sum_filter]
            simp [bad]
      _ ≤ (t : ℚ) ^ r * (r : ℚ) ^ (2 * r) := by
            exact_mod_cast card_tuples_image_le (t := t) (r := r) hr
  have hden_pos : (0 : ℚ) < ((t : ℚ) * μ) ^ (2 * r) := by
    have htq : (0 : ℚ) < (t : ℚ) := by exact_mod_cast htpos
    positivity
  have hfinal := le_trans hmarkov hexp_bound
  exact (le_div_iff₀' hden_pos).mpr hfinal

end LeftoverHash

end PNP.NisanZuckermanExtractorCore
