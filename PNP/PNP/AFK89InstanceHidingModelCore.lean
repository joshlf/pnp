/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Abadi–Feigenbaum–Kilian (1989) Instance-Hiding Model and Self-Randomizable Algebraic Schemes

This module formalizes the foundational definitions, distribution-invariance properties, and
concrete positive algebraic schemes of Martín Abadi, Joan Feigenbaum, and Joe Kilian,
*"On hiding information from an oracle"*, *Journal of Computer and System Sciences*
**39**(1):21–50, 1989 (`doi:10.1016/0022-0000(89)90018-4`).

## Main Components

1. **Pure-`ℚ`/`ℕ` Finite-Support Probability Distributions (`FinDist`):**
   - `FinDist α`: finite weighted support list over `ℚ` with nonnegative weights summing to `1`.
   - `FinDist.prob`, `FinDist.eventProb`, `FinDist.dirac`, `FinDist.uniformList`, `FinDist.map`,
     `FinDist.prod`, `FinDist.DistEq`, and total-variation / statistical distance `FinDist.statDist`.
   - Proves union bound (`eventProb_or_le`), exact support-sum identity (`eventProb_eq_sum_prob`),
     distribution-equality invariance (`eventProb_congr_distEq`), total-variation bound
     (`eventProb_diff_le_statDist`), and bijection pushforward invariance
     (`distEq_map_uniformList_of_bijection`).
2. **Leaked-Information Specification (`HidesExcept`, `StatHidesExcept`) and `1`-Oracle
   Instance-Hiding Schemes (`OneOracleIH`):**
   - Defines `queryDist E ρ x := (ρ x).map (E x)`, exact `L`-hiding (`HidesExcept E ρ L`),
     statistical `L`-hiding (`StatHidesExcept E ρ L δ`), canonical length-hiding
     (`LengthHiding`), and bounded-error `1`-oracle instance-hiding schemes (`OneOracleIH f L ε`).
   - **Query-Distribution Sampling Equivalence (`afk89_leaked_equiv_identical_query_dist` and
     `afk89_leaked_equiv_shared_heavy_table`):** proves that inputs sharing `L x = L y` induce
     identical query distributions and identical event probabilities, so a single non-uniform
     heavy-query advice table built from one representative `x₀` covers every input in the same
     `L`-equivalence class with identical residual mass.
3. **Concrete Positive Instance-Hiding Examples (Self-Randomizable Algebraic Problems):**
   - **Modular Additive / Linear Evaluation (`afk89_zmod_additive_hom_hiding`):** `0`-error
     perfect `0`-bit-hiding scheme for any additive homomorphism `g : ZMod m → ZMod m` via
     `q = x + r` and `D(x, r, a) = a - g r`.
   - **Multiplicative Group / Discrete-Log Blinding (`afk89_zmod_units_hom_hiding`):** `0`-error
     perfect `0`-bit-hiding scheme for any multiplicative homomorphism `φ : (ZMod m)ˣ → G` via
     `q = x * r` and `D(x, r, a) = a * (φ r)⁻¹`.
   - **Quadratic Residuosity (`QR_N`) Blinding (`afk89_qr_orbit_distribution_invariance`,
     `afk89_qr_prime_one_bit_hiding`, and `afk89_qr_prime_perfect_hiding`):** proves exact
     coset-distribution invariance for `q = x * r ^ 2` on `(ZMod N)ˣ`, exact `1`-bit `isQR`-hiding
     over `(ZMod p)ˣ` for odd primes `p`, and `0`-error **perfect `0`-bit hiding** via random
     non-residue flipping (`q = if b then x * r ^ 2 else z * x * r ^ 2`).
-/

set_option autoImplicit false

namespace PNP.AFK89InstanceHidingModelCore

/-- Binary word (`List Bool`), matching the standard `PNP` word representation. -/
abbrev Word := List Bool

/-! ## Section 1: Pure-`ℚ`/`ℕ` Finite-Support Probability Distributions (`FinDist`) -/

/-- A finite-support probability distribution over `α` represented by weighted entries in `ℚ`. -/
structure FinDist (α : Type*) where
  -- Weighted outcome list `(outcome, probability)`.
  entries : List (α × ℚ)
  -- Every entry carries a nonnegative rational probability weight.
  nonneg : ∀ p ∈ entries, (0 : ℚ) ≤ p.2
  -- Total probability mass equals `1`.
  sum_one : (entries.map Prod.snd).sum = 1

namespace FinDist

/-- Sum of `ℚ`-weights of a nonnegative list is nonnegative. -/
theorem list_sum_nonneg {l : List ℚ} (h : ∀ q ∈ l, (0 : ℚ) ≤ q) : (0 : ℚ) ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.sum_cons]
      have ha : (0 : ℚ) ≤ a := h a (by simp)
      have ht : (0 : ℚ) ≤ t.sum := ih (fun q hq => h q (by simp [hq]))
      linarith

/-- Sum of `ℚ`-weights over a filtered entry list plus its complement equals the full sum. -/
theorem sum_snd_filter_add_not {α : Type*} (l : List (α × ℚ)) (P : α → Bool) :
    ((l.filter (fun p => P p.1)).map Prod.snd).sum +
      ((l.filter (fun p => !(P p.1))).map Prod.snd).sum =
    (l.map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      cases hPa : P a.1 with
      | true =>
          simp only [List.filter_cons, hPa, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons]
          linarith
      | false =>
          simp only [List.filter_cons, hPa, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons]
          linarith

/-- Monotonicity of filtered weight sums under pointwise implication. -/
theorem sum_snd_filter_le_of_imp {α : Type*} (l : List (α × ℚ))
    (hnn : ∀ p ∈ l, (0 : ℚ) ≤ p.2) {P Q : α → Bool}
    (himp : ∀ p ∈ l, P p.1 = true → Q p.1 = true) :
    ((l.filter (fun p => P p.1)).map Prod.snd).sum ≤
      ((l.filter (fun p => Q p.1)).map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha : (0 : ℚ) ≤ a.2 := hnn a (by simp)
      have ht := ih (fun p hp => hnn p (by simp [hp]))
        (fun p hp hP => himp p (by simp [hp]) hP)
      cases hPa : P a.1 with
      | true =>
          have hQa : Q a.1 = true := himp a (by simp) hPa
          simp only [List.filter_cons, hPa, hQa, ↓reduceIte, List.map_cons, List.sum_cons]
          linarith
      | false =>
          cases hQa : Q a.1 with
          | true =>
              simp only [List.filter_cons, hPa, hQa, Bool.false_eq_true, ↓reduceIte,
                List.map_cons, List.sum_cons]
              linarith
          | false =>
              simp only [List.filter_cons, hPa, hQa, Bool.false_eq_true, ↓reduceIte]
              exact ht

/-- Pointwise probability mass assigned by `μ` to outcome `a`. -/
def prob {α : Type*} [DecidableEq α] (μ : FinDist α) (a : α) : ℚ :=
  ((μ.entries.filter (fun p => decide (p.1 = a))).map Prod.snd).sum

/-- Probability assigned by `μ` to Boolean event `P : α → Bool`. -/
def eventProb {α : Type*} (μ : FinDist α) (P : α → Bool) : ℚ :=
  ((μ.entries.filter (fun p => P p.1)).map Prod.snd).sum

/-- Every event probability is nonnegative. -/
theorem eventProb_nonneg {α : Type*} (μ : FinDist α) (P : α → Bool) :
    (0 : ℚ) ≤ μ.eventProb P := by
  unfold eventProb
  refine list_sum_nonneg fun q hq => ?_
  rw [List.mem_map] at hq
  rcases hq with ⟨p, hp, rfl⟩
  exact μ.nonneg p (List.mem_filter.mp hp).1

/-- Every point probability is nonnegative. -/
theorem prob_nonneg {α : Type*} [DecidableEq α] (μ : FinDist α) (a : α) :
    (0 : ℚ) ≤ μ.prob a :=
  μ.eventProb_nonneg (fun x => decide (x = a))

/-- Complement law: `eventProb μ P + eventProb μ (!P) = 1`. -/
theorem eventProb_add_compl {α : Type*} (μ : FinDist α) (P : α → Bool) :
    μ.eventProb P + μ.eventProb (fun a => !(P a)) = 1 := by
  unfold eventProb
  rw [sum_snd_filter_add_not, μ.sum_one]

/-- Every event probability is at most `1`. -/
theorem eventProb_le_one {α : Type*} (μ : FinDist α) (P : α → Bool) :
    μ.eventProb P ≤ 1 := by
  have hcompl := μ.eventProb_nonneg (fun a => !(P a))
  have hsum := μ.eventProb_add_compl P
  linarith

/-- Every point probability is at most `1`. -/
theorem prob_le_one {α : Type*} [DecidableEq α] (μ : FinDist α) (a : α) :
    μ.prob a ≤ 1 :=
  μ.eventProb_le_one (fun x => decide (x = a))

/-- Event probability monotonicity under pointwise implication. -/
theorem eventProb_mono {α : Type*} (μ : FinDist α) {P Q : α → Bool}
    (himp : ∀ a, P a = true → Q a = true) :
    μ.eventProb P ≤ μ.eventProb Q :=
  sum_snd_filter_le_of_imp μ.entries μ.nonneg (fun p _ hP => himp p.1 hP)

/-- Finite union bound for Boolean events on `FinDist`. -/
theorem eventProb_or_le {α : Type*} (μ : FinDist α) (P Q : α → Bool) :
    μ.eventProb (fun a => P a || Q a) ≤ μ.eventProb P + μ.eventProb Q := by
  unfold eventProb
  have hgen : ∀ l : List (α × ℚ), (∀ p ∈ l, (0 : ℚ) ≤ p.2) →
      ((l.filter (fun p => P p.1 || Q p.1)).map Prod.snd).sum ≤
        ((l.filter (fun p => P p.1)).map Prod.snd).sum +
          ((l.filter (fun p => Q p.1)).map Prod.snd).sum := by
    intro l hnn
    induction l with
    | nil => simp
    | cons a t ih =>
        have ha : (0 : ℚ) ≤ a.2 := hnn a (by simp)
        have ht := ih (fun p hp => hnn p (by simp [hp]))
        cases hPa : P a.1 <;> cases hQa : Q a.1 <;>
          simp only [List.filter_cons, hPa, hQa, Bool.or_true, Bool.or_false, Bool.false_eq_true,
            ↓reduceIte, List.map_cons, List.sum_cons] <;>
          linarith
  exact hgen μ.entries μ.nonneg

/-- Point-mass (Dirac) distribution concentrated at `a`. -/
def dirac {α : Type*} (a : α) : FinDist α where
  entries := [(a, 1)]
  nonneg := by intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; norm_num
  sum_one := by simp

/-- Point probability of `dirac a` at `b`. -/
theorem prob_dirac {α : Type*} [DecidableEq α] (a b : α) :
    (dirac a).prob b = if a = b then 1 else 0 := by
  unfold prob dirac
  by_cases h : a = b <;> simp [h]

/-- Event probability under `dirac a`. -/
theorem eventProb_dirac {α : Type*} (a : α) (P : α → Bool) :
    (dirac a).eventProb P = if P a then 1 else 0 := by
  unfold eventProb dirac
  cases h : P a <;> simp [h]

/-- Uniform distribution over a nonempty list `xs`. -/
def uniformList {α : Type*} (xs : List α) (hne : xs ≠ []) : FinDist α where
  entries := xs.map (fun a => (a, (1 : ℚ) / (xs.length : ℚ)))
  nonneg := by
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨a, _, rfl⟩
    have hpos : (0 : ℚ) ≤ (xs.length : ℚ) := Nat.cast_nonneg _
    exact div_nonneg (by norm_num) hpos
  sum_one := by
    have hlen : (xs.length : ℚ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hne).ne'
    have hmap : (xs.map (fun a => (a, (1 : ℚ) / (xs.length : ℚ)))).map Prod.snd =
        List.replicate xs.length ((1 : ℚ) / (xs.length : ℚ)) := by
      rw [List.map_map]
      have hconst : (Prod.snd ∘ fun a : α => (a, (1 : ℚ) / (xs.length : ℚ))) =
          fun _ => (1 : ℚ) / (xs.length : ℚ) := rfl
      rw [hconst, List.map_const']
    rw [hmap, List.sum_replicate, nsmul_eq_mul, mul_one_div_cancel hlen]

/-- Event probability under `uniformList xs hne` equals `(xs.filter P).length / xs.length`. -/
theorem eventProb_uniformList {α : Type*} (xs : List α) (hne : xs ≠ []) (P : α → Bool) :
    (uniformList xs hne).eventProb P = ((xs.filter P).length : ℚ) / (xs.length : ℚ) := by
  unfold eventProb uniformList
  have hgen : ∀ (l : List α) (w : ℚ),
      (((l.map (fun a => (a, w))).filter (fun p => P p.1)).map Prod.snd).sum =
        ((l.filter P).length : ℚ) * w := by
    intro l w
    induction l with
    | nil => simp
    | cons a t ih =>
        cases hPa : P a with
        | true =>
            simp only [List.map_cons, List.filter_cons, hPa, ↓reduceIte, List.sum_cons,
              List.length_cons, Nat.cast_add, Nat.cast_one]
            rw [ih]; ring
        | false =>
            simp only [List.map_cons, List.filter_cons, hPa, Bool.false_eq_true, ↓reduceIte]
            exact ih
  rw [hgen xs ((1 : ℚ) / (xs.length : ℚ)), mul_one_div]

/-- Point probability under `uniformList xs hne` equals `count a xs / xs.length`. -/
theorem prob_uniformList {α : Type*} [DecidableEq α] (xs : List α) (hne : xs ≠ []) (a : α) :
    (uniformList xs hne).prob a = ((xs.filter (fun x => decide (x = a))).length : ℚ) /
      (xs.length : ℚ) :=
  eventProb_uniformList xs hne (fun x => decide (x = a))

/-- Pushforward distribution `μ.map f` obtained by applying `f` to every outcome of `μ`. -/
def map {α β : Type*} (f : α → β) (μ : FinDist α) : FinDist β where
  entries := μ.entries.map (fun p => (f p.1, p.2))
  nonneg := by
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact μ.nonneg q hq
  sum_one := by
    rw [List.map_map]
    exact μ.sum_one

/-- Event probability under pushforward `μ.map f`. -/
theorem eventProb_map {α β : Type*} (f : α → β) (μ : FinDist α) (P : β → Bool) :
    (μ.map f).eventProb P = μ.eventProb (fun a => P (f a)) := by
  unfold eventProb map
  have hgen : ∀ l : List (α × ℚ),
      (((l.map (fun p => (f p.1, p.2))).filter (fun p => P p.1)).map Prod.snd).sum =
        ((l.filter (fun p => P (f p.1))).map Prod.snd).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
        cases hPa : P (f a.1) with
        | true =>
            simp only [List.map_cons, List.filter_cons, hPa, ↓reduceIte, List.sum_cons]
            rw [ih]
        | false =>
            simp only [List.map_cons, List.filter_cons, hPa, Bool.false_eq_true, ↓reduceIte]
            exact ih
  exact hgen μ.entries

/-- Point probability under pushforward `μ.map f`. -/
theorem prob_map {α β : Type*} [DecidableEq β] (f : α → β) (μ : FinDist α) (b : β) :
    (μ.map f).prob b = μ.eventProb (fun a => decide (f a = b)) :=
  eventProb_map f μ (fun y => decide (y = b))

/-- Helper: product weight list sum equals product of weight sums. -/
private theorem prod_entries_sum {α β : Type*} (l₁ : List (α × ℚ)) (l₂ : List (β × ℚ)) :
    ((l₁.flatMap (fun p => l₂.map (fun q => ((p.1, q.1), p.2 * q.2)))).map Prod.snd).sum =
      (l₁.map Prod.snd).sum * (l₂.map Prod.snd).sum := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      have hinner : ∀ l₂' : List (β × ℚ),
          ((l₂'.map (fun q => ((a.1, q.1), a.2 * q.2))).map Prod.snd).sum =
            a.2 * (l₂'.map Prod.snd).sum := by
        intro l₂'
        induction l₂' with
        | nil => simp
        | cons b s ihs =>
            simp only [List.map_cons, List.sum_cons, ihs]
            ring
      rw [hinner l₂, ih]; ring

/-- Independent product distribution `μ.prod ν` on `α × β`. -/
def prod {α β : Type*} (μ : FinDist α) (ν : FinDist β) : FinDist (α × β) where
  entries := μ.entries.flatMap (fun p => ν.entries.map (fun q => ((p.1, q.1), p.2 * q.2)))
  nonneg := by
    intro r hr
    rw [List.mem_flatMap] at hr
    rcases hr with ⟨p, hp, hq⟩
    rw [List.mem_map] at hq
    rcases hq with ⟨q, hqmem, rfl⟩
    exact mul_nonneg (μ.nonneg p hp) (ν.nonneg q hqmem)
  sum_one := by
    rw [prod_entries_sum, μ.sum_one, ν.sum_one, mul_one]

/-- Product-event factorization: `(μ.prod ν).eventProb (P × Q) = μ.eventProb P * ν.eventProb Q`. -/
theorem eventProb_prod_and {α β : Type*} (μ : FinDist α) (ν : FinDist β)
    (P : α → Bool) (Q : β → Bool) :
    (μ.prod ν).eventProb (fun ab => P ab.1 && Q ab.2) =
      μ.eventProb P * ν.eventProb Q := by
  unfold eventProb prod
  have hgen : ∀ l₁ : List (α × ℚ),
      (((l₁.flatMap (fun p => ν.entries.map (fun q => ((p.1, q.1), p.2 * q.2)))).filter
          (fun r => P r.1.1 && Q r.1.2)).map Prod.snd).sum =
        ((l₁.filter (fun p => P p.1)).map Prod.snd).sum *
          ((ν.entries.filter (fun q => Q q.1)).map Prod.snd).sum := by
    intro l₁
    induction l₁ with
    | nil => simp
    | cons a t ih =>
        simp only [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append]
        have hinner : ∀ l₂ : List (β × ℚ),
            (((l₂.map (fun q => ((a.1, q.1), a.2 * q.2))).filter
                (fun r => P r.1.1 && Q r.1.2)).map Prod.snd).sum =
              (if P a.1 then a.2 else 0) * ((l₂.filter (fun q => Q q.1)).map Prod.snd).sum := by
          intro l₂
          induction l₂ with
          | nil => simp
          | cons b s ihs =>
              cases hPa : P a.1 <;> cases hQb : Q b.1
              · simp only [List.map_cons, List.filter_cons, hPa, hQb, Bool.false_and,
                  Bool.false_eq_true, ↓reduceIte, zero_mul] at ihs ⊢
                exact ihs
              · simp only [List.map_cons, List.filter_cons, hPa, hQb, Bool.false_and,
                  Bool.false_eq_true, ↓reduceIte, List.sum_cons, zero_mul] at ihs ⊢
                exact ihs
              · simp only [List.map_cons, List.filter_cons, hPa, hQb, Bool.true_and,
                  Bool.false_eq_true, ↓reduceIte] at ihs ⊢
                exact ihs
              · simp only [List.map_cons, List.filter_cons, hPa, hQb, Bool.true_and,
                  ↓reduceIte, List.sum_cons] at ihs ⊢
                rw [ihs]; ring
        rw [hinner ν.entries, ih]
        cases hPa : P a.1 with
        | true =>
            simp only [List.filter_cons, hPa, ↓reduceIte, List.map_cons, List.sum_cons]
            ring
        | false =>
            simp only [List.filter_cons, hPa, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
  exact hgen μ.entries

/-- First marginal of `μ.prod ν` agrees with `μ` on all events. -/
theorem eventProb_prod_fst {α β : Type*} (μ : FinDist α) (ν : FinDist β) (P : α → Bool) :
    (μ.prod ν).eventProb (fun ab => P ab.1) = μ.eventProb P := by
  have h := eventProb_prod_and μ ν P (fun _ => true)
  have h1 : (fun ab : α × β => P ab.1 && true) = (fun ab => P ab.1) := by
    funext ab; simp
  have h2 : ν.eventProb (fun _ => true) = 1 := by
    unfold eventProb; simp [ν.sum_one]
  rw [h1, h2, mul_one] at h
  exact h

/-- Second marginal of `μ.prod ν` agrees with `ν` on all events. -/
theorem eventProb_prod_snd {α β : Type*} (μ : FinDist α) (ν : FinDist β) (Q : β → Bool) :
    (μ.prod ν).eventProb (fun ab => Q ab.2) = ν.eventProb Q := by
  have h := eventProb_prod_and μ ν (fun _ => true) Q
  have h1 : (fun ab : α × β => true && Q ab.2) = (fun ab => Q ab.2) := by
    funext ab; simp
  have h2 : μ.eventProb (fun _ => true) = 1 := by
    unfold eventProb; simp [μ.sum_one]
  rw [h1, h2, one_mul] at h
  exact h

/-- Extensional equality of finite-support distributions: identical point probabilities everywhere. -/
def DistEq {α : Type*} [DecidableEq α] (μ ν : FinDist α) : Prop :=
  ∀ a : α, μ.prob a = ν.prob a

/-- Reflexivity of `DistEq`. -/
theorem distEq_refl {α : Type*} [DecidableEq α] (μ : FinDist α) : DistEq μ μ :=
  fun _ => rfl

/-- Symmetry of `DistEq`. -/
theorem distEq_symm {α : Type*} [DecidableEq α] {μ ν : FinDist α} (h : DistEq μ ν) :
    DistEq ν μ :=
  fun a => (h a).symm

/-- Transitivity of `DistEq`. -/
theorem distEq_trans {α : Type*} [DecidableEq α] {μ ν ξ : FinDist α}
    (h₁ : DistEq μ ν) (h₂ : DistEq ν ξ) : DistEq μ ξ :=
  fun a => (h₁ a).trans (h₂ a)

/-- Helper: summing `if a = s then w else 0` over a duplicate-free list `S`. -/
private theorem sum_map_ite_eq {α : Type*} [DecidableEq α] (S : List α) (hnd : S.Nodup)
    (a : α) (w : ℚ) :
    (S.map (fun s => if a = s then w else 0)).sum = if a ∈ S then w else 0 := by
  induction S with
  | nil => simp
  | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hx_not, hxs_nd⟩
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      by_cases hax : a = x
      · subst hax
        have hrest : (xs.map (fun s => if a = s then w else 0)).sum = 0 := by
          simp [ih hxs_nd, hx_not]
        simp [hrest]
      · simp [hax, ih hxs_nd]

/-- Helper: linearity of `List.sum` under pointwise addition of functions `α → ℚ`. -/
private theorem list_sum_map_add {α : Type*} (S : List α) (f g : α → ℚ) :
    (S.map (fun s => f s + g s)).sum = (S.map f).sum + (S.map g).sum := by
  induction S with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]; ring

/-- Helper: linearity of `List.sum` under pointwise subtraction of functions `α → ℚ`. -/
private theorem list_sum_map_sub {α : Type*} (S : List α) (f g : α → ℚ) :
    (S.map (fun s => f s - g s)).sum = (S.map f).sum - (S.map g).sum := by
  induction S with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]; ring

/-- Helper: sum of `μ.prob` over `S.filter P` equals `μ.eventProb P` when `S` covers `μ`. -/
theorem eventProb_eq_sum_prob {α : Type*} [DecidableEq α] (μ : FinDist α) (S : List α)
    (hnd : S.Nodup) (hcov : ∀ p ∈ μ.entries, p.1 ∈ S) (P : α → Bool) :
    μ.eventProb P = ((S.filter P).map μ.prob).sum := by
  unfold eventProb prob
  have hgen : ∀ l : List (α × ℚ), (∀ p ∈ l, p.1 ∈ S) →
      ((l.filter (fun p => P p.1)).map Prod.snd).sum =
        ((S.filter P).map (fun s =>
          ((l.filter (fun p => decide (p.1 = s))).map Prod.snd).sum)).sum := by
    intro l hlc
    induction l with
    | nil =>
        simp only [List.filter_nil, List.map_nil, List.sum_nil]
        have hz : ((S.filter P).map (fun _ => (0 : ℚ))).sum = 0 := by
          rw [List.map_const', List.sum_replicate, smul_zero]
        exact hz.symm
    | cons a t ih =>
        have haS : a.1 ∈ S := hlc a (by simp)
        have ht := ih (fun p hp => hlc p (by simp [hp]))
        have hndP : (S.filter P).Nodup := hnd.filter P
        have hstep : ((S.filter P).map (fun s =>
              (((a :: t).filter (fun p => decide (p.1 = s))).map Prod.snd).sum)).sum =
            ((S.filter P).map (fun s => if a.1 = s then a.2 else 0)).sum +
              ((S.filter P).map (fun s =>
                ((t.filter (fun p => decide (p.1 = s))).map Prod.snd).sum)).sum := by
          rw [← list_sum_map_add]
          congr 1
          refine List.map_congr_left fun s _ => ?_
          by_cases hEq : a.1 = s <;> simp [hEq]
        rw [hstep, sum_map_ite_eq (S.filter P) hndP a.1 a.2, ← ht]
        cases hPa : P a.1 with
        | true =>
            have hmem : a.1 ∈ S.filter P := List.mem_filter.mpr ⟨haS, hPa⟩
            simp [hPa, hmem]
        | false =>
            have hnmem : a.1 ∉ S.filter P := by
              intro hm; exact Bool.false_ne_true (hPa.symm.trans (List.mem_filter.mp hm).2)
            simp [hPa, hnmem]
  exact hgen μ.entries hcov

/-- Sum of all point probabilities over any duplicate-free list covering `μ`'s support equals `1`. -/
theorem sum_prob_eq_one {α : Type*} [DecidableEq α] (μ : FinDist α) (S : List α)
    (hnd : S.Nodup) (hcov : ∀ p ∈ μ.entries, p.1 ∈ S) :
    (S.map μ.prob).sum = 1 := by
  have h := eventProb_eq_sum_prob μ S hnd hcov (fun _ => true)
  simp only [List.filter_true] at h
  rw [← h]
  unfold eventProb
  simp [μ.sum_one]

/-- Extensionally equal distributions assign identical probabilities to every Boolean event. -/
theorem eventProb_congr_distEq {α : Type*} [DecidableEq α] {μ ν : FinDist α}
    (h : DistEq μ ν) (P : α → Bool) :
    μ.eventProb P = ν.eventProb P := by
  let S := (μ.entries.map Prod.fst ++ ν.entries.map Prod.fst).dedup
  have hnd : S.Nodup := List.nodup_dedup _
  have hcovμ : ∀ p ∈ μ.entries, p.1 ∈ S := fun p hp =>
    List.mem_dedup.mpr (List.mem_append_left _ (List.mem_map_of_mem hp))
  have hcovν : ∀ p ∈ ν.entries, p.1 ∈ S := fun p hp =>
    List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map_of_mem hp))
  rw [eventProb_eq_sum_prob μ S hnd hcovμ P, eventProb_eq_sum_prob ν S hnd hcovν P]
  congr 1
  exact List.map_congr_left fun s _ => h s

/-- Pushforward preserves extensional distribution equality. -/
theorem distEq_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    {μ ν : FinDist α} (h : DistEq μ ν) (f : α → β) :
    DistEq (μ.map f) (ν.map f) := fun b => by
  rw [prob_map, prob_map]
  exact eventProb_congr_distEq h (fun a => decide (f a = b))

/-- Helper: absolute value of a list sum is at most the sum of absolute values. -/
private theorem abs_list_sum_le (l : List ℚ) : |l.sum| ≤ (l.map abs).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.sum_cons, List.map_cons]
      linarith [abs_add_le a t.sum]

/-- Helper: splitting a `ℚ`-valued list sum by a Boolean predicate `P`. -/
private theorem list_sum_filter_add_not {α : Type*} (S : List α) (P : α → Bool) (f : α → ℚ) :
    ((S.filter P).map f).sum + ((S.filter (fun a => !(P a))).map f).sum = (S.map f).sum := by
  induction S with
  | nil => simp
  | cons x xs ih =>
      cases hPx : P x with
      | true =>
          simp only [List.filter_cons, hPx, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons]
          linarith
      | false =>
          simp only [List.filter_cons, hPx, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons]
          linarith

/-- Total-variation / statistical distance between two finite-support distributions `μ` and `ν`. -/
def statDist {α : Type*} [DecidableEq α] (μ ν : FinDist α) : ℚ :=
  let S := (μ.entries.map Prod.fst ++ ν.entries.map Prod.fst).dedup
  (1 / 2 : ℚ) * (S.map (fun a => |μ.prob a - ν.prob a|)).sum

/-- Total-variation distance is nonnegative. -/
theorem statDist_nonneg {α : Type*} [DecidableEq α] (μ ν : FinDist α) :
    (0 : ℚ) ≤ statDist μ ν := by
  unfold statDist
  refine mul_nonneg (by norm_num) (list_sum_nonneg fun q hq => ?_)
  rw [List.mem_map] at hq
  rcases hq with ⟨a, _, rfl⟩
  exact abs_nonneg _

/-- Total-variation distance from any distribution to itself is `0`. -/
theorem statDist_self {α : Type*} [DecidableEq α] (μ : FinDist α) :
    statDist μ μ = 0 := by
  unfold statDist
  dsimp only
  have hz : ∀ l : List α, (l.map (fun a => |μ.prob a - μ.prob a|)).sum = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp
  rw [hz, mul_zero]

/-- Helper: `prob μ a = 0` when `a` does not appear in `μ.entries`. -/
private theorem prob_eq_zero_of_not_mem {α : Type*} [DecidableEq α] (μ : FinDist α) {a : α}
    (h : a ∉ μ.entries.map Prod.fst) : μ.prob a = 0 := by
  unfold prob
  have hfilt : μ.entries.filter (fun p => decide (p.1 = a)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp only [decide_eq_true_eq]
    intro hEq
    exact h (hEq ▸ List.mem_map_of_mem hp)
  rw [hfilt]; simp

/-- Helper: summing `f` over two duplicate-free lists covering its support gives identical sums. -/
private theorem sum_map_eq_of_support {α : Type*} [DecidableEq α] {S₁ S₂ : List α}
    (hnd₁ : S₁.Nodup) (hnd₂ : S₂.Nodup) (f : α → ℚ)
    (hsub : ∀ a, f a ≠ 0 → a ∈ S₁ ∧ a ∈ S₂) :
    (S₁.map f).sum = (S₂.map f).sum := by
  have hfilt : ∀ S : List α, (S.map f).sum = ((S.filter (fun a => decide (f a ≠ 0))).map f).sum := by
    intro S
    induction S with
    | nil => simp
    | cons x xs ih =>
        by_cases hx : f x = 0
        · simp [hx, ih]
        · simp [hx, ih]
  rw [hfilt S₁, hfilt S₂]
  have hperm : (S₁.filter (fun a => decide (f a ≠ 0))).Perm
      (S₂.filter (fun a => decide (f a ≠ 0))) := by
    refine (List.perm_ext_iff_of_nodup (hnd₁.filter _) (hnd₂.filter _)).mpr fun a => ?_
    simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hne⟩; exact ⟨(hsub a hne).2, hne⟩
    · rintro ⟨_, hne⟩; exact ⟨(hsub a hne).1, hne⟩
  exact (hperm.map f).sum_eq

/-- Total-variation distance is symmetric: `statDist μ ν = statDist ν μ`. -/
theorem statDist_symm {α : Type*} [DecidableEq α] (μ ν : FinDist α) :
    statDist μ ν = statDist ν μ := by
  unfold statDist
  dsimp only
  congr 1
  have habs : (fun a => |μ.prob a - ν.prob a|) = (fun a => |ν.prob a - μ.prob a|) := by
    funext a; exact abs_sub_comm _ _
  rw [habs]
  let S₁ : List α := (μ.entries.map Prod.fst ++ ν.entries.map Prod.fst).dedup
  let S₂ : List α := (ν.entries.map Prod.fst ++ μ.entries.map Prod.fst).dedup
  refine sum_map_eq_of_support (S₁ := S₁) (S₂ := S₂)
    (List.nodup_dedup _) (List.nodup_dedup _) _ fun a hne => ?_
  have hmem : a ∈ μ.entries.map Prod.fst ∨ a ∈ ν.entries.map Prod.fst := by
    by_contra hnot
    have h1 : a ∉ μ.entries.map Prod.fst := fun h => hnot (Or.inl h)
    have h2 : a ∉ ν.entries.map Prod.fst := fun h => hnot (Or.inr h)
    rw [prob_eq_zero_of_not_mem μ h1, prob_eq_zero_of_not_mem ν h2] at hne
    simp at hne
  rcases hmem with hμ | hν
  · exact ⟨List.mem_dedup.mpr (List.mem_append_left _ hμ),
      List.mem_dedup.mpr (List.mem_append_right _ hμ)⟩
  · exact ⟨List.mem_dedup.mpr (List.mem_append_right _ hν),
      List.mem_dedup.mpr (List.mem_append_left _ hν)⟩

/-- Total-variation distance vanishes iff `μ` and `ν` are extensionally equal (`DistEq μ ν`). -/
theorem statDist_eq_zero_iff {α : Type*} [DecidableEq α] (μ ν : FinDist α) :
    statDist μ ν = 0 ↔ DistEq μ ν := by
  let S := (μ.entries.map Prod.fst ++ ν.entries.map Prod.fst).dedup
  constructor
  · intro h a
    by_cases ha : a ∈ S
    · unfold statDist at h
      have hsum0 : (S.map (fun x => |μ.prob x - ν.prob x|)).sum = 0 := by linarith
      have hall : ∀ l : List α, (l.map (fun x => |μ.prob x - ν.prob x|)).sum = 0 →
          ∀ x ∈ l, |μ.prob x - ν.prob x| = 0 := by
        intro l hl
        induction l with
        | nil => intro x hx; cases hx
        | cons y ys ih =>
            simp only [List.map_cons, List.sum_cons] at hl
            have hy : (0 : ℚ) ≤ |μ.prob y - ν.prob y| := abs_nonneg _
            have hys : (0 : ℚ) ≤ (ys.map (fun x => |μ.prob x - ν.prob x|)).sum :=
              list_sum_nonneg fun q hq => by
                rw [List.mem_map] at hq; rcases hq with ⟨z, _, rfl⟩; exact abs_nonneg _
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hmem
            · linarith
            · exact ih (by linarith) x hmem
      have ha0 := hall S hsum0 a ha
      exact sub_eq_zero.mp (abs_eq_zero.mp ha0)
    · have hnotμ : a ∉ μ.entries.map Prod.fst := fun hm =>
        ha (List.mem_dedup.mpr (List.mem_append_left _ hm))
      have hnotν : a ∉ ν.entries.map Prod.fst := fun hm =>
        ha (List.mem_dedup.mpr (List.mem_append_right _ hm))
      rw [prob_eq_zero_of_not_mem μ hnotμ, prob_eq_zero_of_not_mem ν hnotν]
  · intro h
    unfold statDist
    dsimp only
    have hz : ∀ l : List α, (l.map (fun a => |μ.prob a - ν.prob a|)).sum = 0 := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih => simp [h x, ih]
    rw [hz, mul_zero]

/-- Fundamental distinguishing bound: every Boolean event's probability differs by at most
`statDist μ ν`. -/
theorem eventProb_diff_le_statDist {α : Type*} [DecidableEq α] (μ ν : FinDist α) (P : α → Bool) :
    |μ.eventProb P - ν.eventProb P| ≤ statDist μ ν := by
  let S := (μ.entries.map Prod.fst ++ ν.entries.map Prod.fst).dedup
  have hnd : S.Nodup := List.nodup_dedup _
  have hcovμ : ∀ p ∈ μ.entries, p.1 ∈ S := fun p hp =>
    List.mem_dedup.mpr (List.mem_append_left _ (List.mem_map_of_mem hp))
  have hcovν : ∀ p ∈ ν.entries, p.1 ∈ S := fun p hp =>
    List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map_of_mem hp))
  let d : α → ℚ := fun a => μ.prob a - ν.prob a
  have hsum_zero : (S.map d).sum = 0 := by
    rw [list_sum_map_sub, sum_prob_eq_one μ S hnd hcovμ, sum_prob_eq_one ν S hnd hcovν, sub_self]
  have hsplit := list_sum_filter_add_not S P d
  have hP : μ.eventProb P - ν.eventProb P = ((S.filter P).map d).sum := by
    rw [eventProb_eq_sum_prob μ S hnd hcovμ P, eventProb_eq_sum_prob ν S hnd hcovν P,
      ← list_sum_map_sub]
  have hneg : ((S.filter (fun a => !(P a))).map d).sum = -((S.filter P).map d).sum := by
    linarith
  have hle1 : |((S.filter P).map d).sum| ≤ ((S.filter P).map (fun a => |d a|)).sum := by
    simpa [List.map_map, Function.comp_def] using abs_list_sum_le ((S.filter P).map d)
  have hle2 : |((S.filter P).map d).sum| ≤
      ((S.filter (fun a => !(P a))).map (fun a => |d a|)).sum := by
    have := abs_list_sum_le ((S.filter (fun a => !(P a))).map d)
    rw [hneg, abs_neg] at this
    simpa [List.map_map, Function.comp_def] using this
  have hsplit_abs := list_sum_filter_add_not S P (fun a => |d a|)
  rw [hP]
  unfold statDist
  linarith

/-- Helper: length of a duplicate-free list is bounded by any superset list's length. -/
private theorem nodup_length_le_of_subset {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (hnd₁ : l₁.Nodup) (hsub : l₁ ⊆ l₂) : l₁.length ≤ l₂.length := by
  calc l₁.length = l₁.toFinset.card := (List.toFinset_card_of_nodup hnd₁).symm
    _ ≤ l₂.toFinset.card := Finset.card_le_card (fun x hx =>
        List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx)))
    _ ≤ l₂.length := List.toFinset_card_le l₂

/-- Bijection invariance for pushforwards of `uniformList`: if `φ` is a bijection on the
duplicate-free domain `xs` intertwining `f` and `g` (`f (φ a) = g a`), then pushing `uniformList xs`
forward along `f` and `g` produces extensionally identical distributions. -/
theorem distEq_map_uniformList_of_bijection {α β : Type*} [DecidableEq α] [DecidableEq β]
    (xs : List α) (hne : xs ≠ []) (hnd : xs.Nodup) (f g : α → β)
    (φ ψ : α → α)
    (hφ_mem : ∀ a ∈ xs, φ a ∈ xs)
    (hψ_mem : ∀ a ∈ xs, ψ a ∈ xs)
    (hψφ : ∀ a ∈ xs, ψ (φ a) = a)
    (hφψ : ∀ a ∈ xs, φ (ψ a) = a)
    (heq : ∀ a ∈ xs, f (φ a) = g a) :
    DistEq ((uniformList xs hne).map f) ((uniformList xs hne).map g) := by
  intro b
  rw [prob_map, prob_map, eventProb_uniformList, eventProb_uniformList]
  congr 1
  have hlen : (xs.filter (fun a => decide (f a = b))).length =
      (xs.filter (fun a => decide (g a = b))).length := by
    let A := xs.filter (fun a => decide (f a = b))
    let B := xs.filter (fun a => decide (g a = b))
    have hndA : A.Nodup := hnd.filter _
    have hndB : B.Nodup := hnd.filter _
    have hφ_maps : ∀ a ∈ B, φ a ∈ A := by
      intro a ha
      rw [List.mem_filter, decide_eq_true_eq] at ha ⊢
      exact ⟨hφ_mem a ha.1, (heq a ha.1).trans ha.2⟩
    have hψ_maps : ∀ a ∈ A, ψ a ∈ B := by
      intro a ha
      rw [List.mem_filter, decide_eq_true_eq] at ha ⊢
      refine ⟨hψ_mem a ha.1, ?_⟩
      rw [← heq (ψ a) (hψ_mem a ha.1), hφψ a ha.1, ha.2]
    have h1 : B.length ≤ A.length := by
      have hnd_img : (B.map φ).Nodup := by
        refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hndB
        have hx' := (List.mem_filter.mp hx).1
        have hy' := (List.mem_filter.mp hy).1
        have := congrArg ψ hxy
        rwa [hψφ x hx', hψφ y hy'] at this
      have hsub : B.map φ ⊆ A := by
        intro y hy
        rw [List.mem_map] at hy
        rcases hy with ⟨x, hx, rfl⟩
        exact hφ_maps x hx
      simpa using nodup_length_le_of_subset hnd_img hsub
    have h2 : A.length ≤ B.length := by
      have hnd_img : (A.map ψ).Nodup := by
        refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hndA
        have hx' := (List.mem_filter.mp hx).1
        have hy' := (List.mem_filter.mp hy).1
        have := congrArg φ hxy
        rwa [hφψ x hx', hφψ y hy'] at this
      have hsub : A.map ψ ⊆ B := by
        intro y hy
        rw [List.mem_map] at hy
        rcases hy with ⟨x, hx, rfl⟩
        exact hψ_maps x hx
      simpa using nodup_length_le_of_subset hnd_img hsub
    exact Nat.le_antisymm h2 h1
  exact congrArg (Nat.cast (R := ℚ)) hlen

end FinDist

/-! ## Section 2: Exact Leaked-Information Hiding and `1`-Oracle Instance-Hiding Schemes -/

/-- Query distribution induced by encryption `E : X → R → Q` and coin distribution `ρ x`. -/
def queryDist {X R Q : Type*} (E : X → R → Q) (ρ : X → FinDist R) (x : X) : FinDist Q :=
  (ρ x).map (E x)

/-- Exact (perfect) `L`-hiding (AFK89 Definition 2.1): two inputs `x, y` with identical leaked
information `L x = L y` induce extensionally identical query distributions on the oracle. -/
def HidesExcept {X R Q Λ : Type*} [DecidableEq Q]
    (E : X → R → Q) (ρ : X → FinDist R) (L : X → Λ) : Prop :=
  ∀ x y : X, L x = L y → FinDist.DistEq (queryDist E ρ x) (queryDist E ρ y)

/-- Statistical `L`-hiding with total-variation error at most `δ`. -/
def StatHidesExcept {X R Q Λ : Type*} [DecidableEq Q]
    (E : X → R → Q) (ρ : X → FinDist R) (L : X → Λ) (δ : ℚ) : Prop :=
  ∀ x y : X, L x = L y → FinDist.statDist (queryDist E ρ x) (queryDist E ρ y) ≤ δ

/-- Canonical length-only hiding on binary words (`L x = x.length`). -/
def LengthHiding {R Q : Type*} [DecidableEq Q]
    (E : Word → R → Q) (ρ : Word → FinDist R) : Prop :=
  HidesExcept E ρ List.length

/-- Perfect `L`-hiding implies statistical `L`-hiding with error `δ = 0`. -/
theorem hidesExcept_implies_statHidesExcept_zero {X R Q Λ : Type*} [DecidableEq Q]
    {E : X → R → Q} {ρ : X → FinDist R} {L : X → Λ} (h : HidesExcept E ρ L) :
    StatHidesExcept E ρ L 0 := by
  intro x y hL
  rw [(FinDist.statDist_eq_zero_iff _ _).mpr (h x y hL)]

/-- Statistical `L`-hiding with error `δ = 0` is equivalent to perfect `L`-hiding. -/
theorem statHidesExcept_zero_iff_hidesExcept {X R Q Λ : Type*} [DecidableEq Q]
    (E : X → R → Q) (ρ : X → FinDist R) (L : X → Λ) :
    StatHidesExcept E ρ L 0 ↔ HidesExcept E ρ L := by
  constructor
  · intro h x y hL
    have hle := h x y hL
    have hge := FinDist.statDist_nonneg (queryDist E ρ x) (queryDist E ρ y)
    exact (FinDist.statDist_eq_zero_iff _ _).mp (le_antisymm hle hge)
  · exact hidesExcept_implies_statHidesExcept_zero

/-- A `1`-oracle instance-hiding scheme computing `f : X → Y` while leaking at most `L : X → Λ`
with error bound `ε : ℚ` (AFK89 Section 2). -/
structure OneOracleIH {X Y Λ : Type*} [DecidableEq Y]
    (f : X → Y) (L : X → Λ) (ε : ℚ) where
  -- Randomness space `R`.
  R : Type
  -- Oracle query space `Q`.
  Q : Type
  -- Oracle answer space `A`.
  A : Type
  -- Decidable equality on queries.
  decQ : DecidableEq Q
  -- Coin distribution `ρ x` for each input `x`.
  ρ : X → FinDist R
  -- Query encryption map `E x r`.
  E : X → R → Q
  -- Unbounded oracle function `B : Q → A`.
  B : Q → A
  -- Client reconstruction function `D x r a`.
  D : X → R → A → Y
  -- Reconstruction succeeds with probability at least `1 - ε` on every input `x`.
  correct : ∀ x : X, 1 - ε ≤ (ρ x).eventProb (fun r => decide (D x r (B (E x r)) = f x))
  -- Query distribution depends only on `L x`.
  hides : @HidesExcept X R Q Λ decQ E ρ L

attribute [instance] OneOracleIH.decQ

/-- **Query-Distribution Sampling Equivalence (AFK89 Lemma 2.2):**
Whenever `L x = L y` under a `1`-oracle `L`-hiding scheme, the query distributions `queryDist E ρ x`
and `queryDist E ρ y` have identical point probabilities, zero statistical distance, and identical
event probabilities on every query predicate `P : Q → Bool`. -/
theorem afk89_leaked_equiv_identical_query_dist {X R Q Λ : Type*} [DecidableEq Q]
    {E : X → R → Q} {ρ : X → FinDist R} {L : X → Λ} (h : HidesExcept E ρ L)
    {x y : X} (hL : L x = L y) :
    (∀ q : Q, (queryDist E ρ x).prob q = (queryDist E ρ y).prob q) ∧
    FinDist.statDist (queryDist E ρ x) (queryDist E ρ y) = 0 ∧
    (∀ P : Q → Bool, (queryDist E ρ x).eventProb P = (queryDist E ρ y).eventProb P) :=
  ⟨h x y hL,
   (FinDist.statDist_eq_zero_iff _ _).mpr (h x y hL),
   fun P => FinDist.eventProb_congr_distEq (h x y hL) P⟩

/-- **Shared Heavy-Query Advice Table Equivalence (AFK89 Compression Lemma):**
Fix a representative input `x₀` in a leaked equivalence class `L x₀ = ℓ` and a finite advice table
`T : List Q` capturing every query of weight `≥ τ` under `queryDist E ρ x₀`. Then for EVERY input
`x` with `L x = L x₀`:
1. `T` captures every query of weight `≥ τ` under `queryDist E ρ x`;
2. the non-table residual probability mass `(queryDist E ρ x).eventProb (fun q => !(q ∈ T))` is
   identical to that of `x₀`; and
3. every query `q` with positive probability under `x₀` also has positive probability under `x`. -/
theorem afk89_leaked_equiv_shared_heavy_table {X R Q Λ : Type*} [DecidableEq Q]
    {E : X → R → Q} {ρ : X → FinDist R} {L : X → Λ} (h : HidesExcept E ρ L)
    (x₀ : X) (T : List Q) (τ : ℚ)
    (hheavy : ∀ q : Q, τ ≤ (queryDist E ρ x₀).prob q → q ∈ T) :
    ∀ x : X, L x = L x₀ →
      (∀ q : Q, τ ≤ (queryDist E ρ x).prob q → q ∈ T) ∧
      (queryDist E ρ x).eventProb (fun q => !(decide (q ∈ T))) =
        (queryDist E ρ x₀).eventProb (fun q => !(decide (q ∈ T))) ∧
      (∀ q : Q, 0 < (queryDist E ρ x₀).prob q → 0 < (queryDist E ρ x).prob q) := by
  intro x hL
  have heq := afk89_leaked_equiv_identical_query_dist h hL
  refine ⟨fun q hq => hheavy q (heq.1 q ▸ hq),
    heq.2.2 (fun q => !(decide (q ∈ T))),
    fun q hpos => by rwa [heq.1 q]⟩

/-! ## Section 3: Concrete Positive Instance-Hiding Examples (AFK89 Section 3) -/

/-- Computable duplicate-free list of all elements of `ZMod m` (for `m > 0`). -/
def zmodList (m : ℕ) [NeZero m] : List (ZMod m) :=
  (List.finRange m).map (fun i => (i.val : ZMod m))

/-- `zmodList m` is nonempty when `NeZero m`. -/
theorem zmodList_ne_nil (m : ℕ) [NeZero m] : zmodList m ≠ [] := by
  unfold zmodList
  intro h
  have hlen := congrArg List.length h
  simp only [List.length_map, List.length_finRange, List.length_nil] at hlen
  exact NeZero.ne m hlen

/-- Every element of `ZMod m` belongs to `zmodList m`. -/
theorem mem_zmodList (m : ℕ) [NeZero m] (a : ZMod m) : a ∈ zmodList m := by
  unfold zmodList
  rw [List.mem_map]
  refine ⟨⟨a.val, ZMod.val_lt a⟩, List.mem_finRange _, ?_⟩
  exact ZMod.natCast_zmod_val a

/-- `zmodList m` has no duplicate elements. -/
theorem zmodList_nodup (m : ℕ) [NeZero m] : (zmodList m).Nodup := by
  unfold zmodList
  refine (List.nodup_finRange m).map fun i j hij => ?_
  have hval := congrArg ZMod.val hij
  rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hval
  exact Fin.ext hval

/-- **Positive Example 1 — Modular Additive / Linear Evaluation (`ZMod m`):**
Every additive homomorphism `g : ZMod m → ZMod m` (such as scalar multiplication `x ↦ c * x`
or linear evaluation modulo `m`) admits a `0`-error, perfectly `0`-bit-hiding `1`-oracle
instance-hiding scheme (`L _ = ()`) using uniform additive blinding `q = x + r` and
reconstruction `D(x, r, a) = a - g r`. -/
def afk89_zmod_additive_hom_hiding (m : ℕ) [NeZero m] (g : ZMod m → ZMod m)
    (hadd : ∀ a b : ZMod m, g (a + b) = g a + g b) :
    OneOracleIH g (fun _ : ZMod m => ()) 0 where
  R := ZMod m
  Q := ZMod m
  A := ZMod m
  decQ := inferInstance
  ρ := fun _ => FinDist.uniformList (zmodList m) (zmodList_ne_nil m)
  E := fun x r => x + r
  B := g
  D := fun _ r a => a - g r
  correct := fun x => by
    have hall : ∀ r : ZMod m, decide (g (x + r) - g r = g x) = true := fun r => by
      rw [hadd x r, add_sub_cancel_right]; simp
    have hev : (FinDist.uniformList (zmodList m) (zmodList_ne_nil m)).eventProb
        (fun r => decide (g (x + r) - g r = g x)) = 1 := by
      rw [FinDist.eventProb_uniformList]
      have hfilt : (zmodList m).filter (fun r => decide (g (x + r) - g r = g x)) = zmodList m :=
        List.filter_eq_self.mpr fun r _ => hall r
      rw [hfilt]
      have hne : ((zmodList m).length : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil (zmodList_ne_nil m)).ne'
      exact div_self hne
    rw [hev]; norm_num
  hides := fun x y _ =>
    FinDist.distEq_map_uniformList_of_bijection (zmodList m) (zmodList_ne_nil m) (zmodList_nodup m)
      (fun r => x + r) (fun r => y + r)
      (fun r => r + (y - x)) (fun r => r + (x - y))
      (fun _ _ => mem_zmodList m _) (fun _ _ => mem_zmodList m _)
      (fun r _ => by ring) (fun r _ => by ring)
      (fun r _ => by ring)

/-- Concrete specialization: modular scalar multiplication `x ↦ c * x` on `ZMod m` has a
`0`-error, perfectly `0`-bit-hiding `1`-oracle instance-hiding scheme. -/
def afk89_zmod_scalar_mul_hiding (m : ℕ) [NeZero m] (c : ZMod m) :
    OneOracleIH (fun x : ZMod m => c * x) (fun _ : ZMod m => ()) 0 :=
  afk89_zmod_additive_hom_hiding m (fun x => c * x) (fun a b => mul_add c a b)

/-- Duplicate-free list of all units `(ZMod m)ˣ` (for `m > 0`). -/
noncomputable def zmodUnitsList (m : ℕ) [NeZero m] : List (ZMod m)ˣ :=
  (zmodList m).filterMap fun a =>
    if h : IsUnit a then some h.unit else none

/-- `1` always belongs to `zmodUnitsList m`, so it is nonempty. -/
theorem one_mem_zmodUnitsList (m : ℕ) [NeZero m] : (1 : (ZMod m)ˣ) ∈ zmodUnitsList m := by
  unfold zmodUnitsList
  rw [List.mem_filterMap]
  refine ⟨(1 : ZMod m), mem_zmodList m 1, ?_⟩
  have h1 : IsUnit (1 : ZMod m) := isUnit_one
  simp only [h1, ↓reduceDIte, Option.some.injEq]
  exact Units.ext h1.unit_spec

/-- `zmodUnitsList m` is nonempty. -/
theorem zmodUnitsList_ne_nil (m : ℕ) [NeZero m] : zmodUnitsList m ≠ [] :=
  List.ne_nil_of_mem (one_mem_zmodUnitsList m)

/-- Every unit `u : (ZMod m)ˣ` belongs to `zmodUnitsList m`. -/
theorem mem_zmodUnitsList (m : ℕ) [NeZero m] (u : (ZMod m)ˣ) : u ∈ zmodUnitsList m := by
  unfold zmodUnitsList
  rw [List.mem_filterMap]
  refine ⟨(u : ZMod m), mem_zmodList m (u : ZMod m), ?_⟩
  have hu : IsUnit (u : ZMod m) := u.isUnit
  simp only [hu, ↓reduceDIte, Option.some.injEq]
  exact Units.ext hu.unit_spec

/-- `zmodUnitsList m` has no duplicates. -/
theorem zmodUnitsList_nodup (m : ℕ) [NeZero m] : (zmodUnitsList m).Nodup := by
  unfold zmodUnitsList
  refine (zmodList_nodup m).filterMap fun a b u ha hb => ?_
  split_ifs at ha with hua
  · split_ifs at hb with hub
    · simp only [Option.mem_def, Option.some.injEq] at ha hb
      rw [← hua.unit_spec, ha, ← hb, hub.unit_spec]
    · simp at hb
  · simp at ha

/-- **Positive Example 2 — Multiplicative Group / Discrete-Log Blinding (`(ZMod m)ˣ`):**
Every group homomorphism `φ : (ZMod m)ˣ → G` into a group `G` (for instance discrete logarithm
`dlog_g : (ZMod p)ˣ → Multiplicative (ZMod (p - 1))` or Legendre/Jacobi characters) admits a
`0`-error, perfectly `0`-bit-hiding `1`-oracle instance-hiding scheme via multiplicative blinding
`q = x * r` and reconstruction `D(x, r, a) = a * (φ r)⁻¹`. -/
noncomputable def afk89_zmod_units_hom_hiding (m : ℕ) [NeZero m] {G : Type} [Group G] [DecidableEq G]
    (φ : (ZMod m)ˣ → G) (hmul : ∀ a b : (ZMod m)ˣ, φ (a * b) = φ a * φ b) :
    OneOracleIH φ (fun _ : (ZMod m)ˣ => ()) 0 where
  R := (ZMod m)ˣ
  Q := (ZMod m)ˣ
  A := G
  decQ := inferInstance
  ρ := fun _ => FinDist.uniformList (zmodUnitsList m) (zmodUnitsList_ne_nil m)
  E := fun x r => x * r
  B := φ
  D := fun _ r a => a * (φ r)⁻¹
  correct := fun x => by
    have hall : ∀ r : (ZMod m)ˣ, decide (φ (x * r) * (φ r)⁻¹ = φ x) = true := fun r => by
      rw [hmul x r, mul_inv_cancel_right]; simp
    have hev : (FinDist.uniformList (zmodUnitsList m) (zmodUnitsList_ne_nil m)).eventProb
        (fun r => decide (φ (x * r) * (φ r)⁻¹ = φ x)) = 1 := by
      rw [FinDist.eventProb_uniformList]
      have hfilt : (zmodUnitsList m).filter (fun r => decide (φ (x * r) * (φ r)⁻¹ = φ x)) =
          zmodUnitsList m :=
        List.filter_eq_self.mpr fun r _ => hall r
      rw [hfilt]
      have hne : ((zmodUnitsList m).length : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil (zmodUnitsList_ne_nil m)).ne'
      exact div_self hne
    rw [hev]; norm_num
  hides := fun x y _ =>
    FinDist.distEq_map_uniformList_of_bijection (zmodUnitsList m) (zmodUnitsList_ne_nil m)
      (zmodUnitsList_nodup m)
      (fun r => x * r) (fun r => y * r)
      (fun r => x⁻¹ * y * r) (fun r => y⁻¹ * x * r)
      (fun _ _ => mem_zmodUnitsList m _) (fun _ _ => mem_zmodUnitsList m _)
      (fun r _ => by group) (fun r _ => by group)
      (fun r _ => by group)

/-- Quadratic residuosity predicate on units `(ZMod N)ˣ`: `x` is a square of a unit mod `N`. -/
def IsQRUnit {N : ℕ} (x : (ZMod N)ˣ) : Prop :=
  ∃ s : (ZMod N)ˣ, s ^ 2 = x

/-- Boolean decider for `IsQRUnit` over `(ZMod N)ˣ` (`N > 0`). -/
noncomputable def isQRUnitBool (N : ℕ) [NeZero N] (x : (ZMod N)ˣ) : Bool :=
  (zmodUnitsList N).any (fun s => decide (s ^ 2 = x))

/-- `isQRUnitBool N x = true` iff `IsQRUnit x`. -/
theorem isQRUnitBool_eq_true_iff (N : ℕ) [NeZero N] (x : (ZMod N)ˣ) :
    isQRUnitBool N x = true ↔ IsQRUnit x := by
  unfold isQRUnitBool IsQRUnit
  rw [List.any_eq_true]
  constructor
  · rintro ⟨s, _, hs⟩; exact ⟨s, of_decide_eq_true hs⟩
  · rintro ⟨s, hs⟩; exact ⟨s, mem_zmodUnitsList N s, decide_eq_true hs⟩

/-- Multiplying by a unit square `r ^ 2` preserves quadratic residuosity unconditionally. -/
theorem isQRUnit_mul_sq_iff {N : ℕ} (x r : (ZMod N)ˣ) :
    IsQRUnit (x * r ^ 2) ↔ IsQRUnit x := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s * r⁻¹, ?_⟩
    calc (s * r⁻¹) ^ 2 = s ^ 2 * (r ^ 2)⁻¹ := by
          rw [mul_pow, inv_pow]
      _ = (x * r ^ 2) * (r ^ 2)⁻¹ := by rw [hs]
      _ = x := mul_inv_cancel_right x (r ^ 2)
  · rintro ⟨s, hs⟩
    refine ⟨s * r, ?_⟩
    rw [mul_pow, hs]

/-- Boolean form of square-multiplication invariance for `isQRUnitBool`. -/
theorem isQRUnitBool_mul_sq (N : ℕ) [NeZero N] (x r : (ZMod N)ˣ) :
    isQRUnitBool N (x * r ^ 2) = isQRUnitBool N x := by
  apply Bool.eq_iff_iff.mpr
  rw [isQRUnitBool_eq_true_iff, isQRUnitBool_eq_true_iff]
  exact isQRUnit_mul_sq_iff x r

/-- **Positive Example 3A — Quadratic Residuosity (`QR_N`) Exact Coset-Distribution Invariance:**
For any modulus `N > 0` and any two units `x, y ∈ (ZMod N)ˣ` lying in the same square-subgroup
coset (`∃ t, y = x * t ^ 2` — in particular for all `x, y ∈ QR_N`), multiplying by a uniform
unit square `r ^ 2` induces extensionally identical query distributions. -/
theorem afk89_qr_orbit_distribution_invariance (N : ℕ) [NeZero N] {x y : (ZMod N)ˣ}
    (hcoset : ∃ t : (ZMod N)ˣ, y = x * t ^ 2) :
    FinDist.DistEq
      (queryDist (fun u r : (ZMod N)ˣ => u * r ^ 2)
        (fun _ => FinDist.uniformList (zmodUnitsList N) (zmodUnitsList_ne_nil N)) x)
      (queryDist (fun u r : (ZMod N)ˣ => u * r ^ 2)
        (fun _ => FinDist.uniformList (zmodUnitsList N) (zmodUnitsList_ne_nil N)) y) := by
  rcases hcoset with ⟨t, rfl⟩
  refine FinDist.distEq_map_uniformList_of_bijection (zmodUnitsList N) (zmodUnitsList_ne_nil N)
    (zmodUnitsList_nodup N)
    (fun r => x * r ^ 2) (fun r => x * t ^ 2 * r ^ 2)
    (fun r => t * r) (fun r => t⁻¹ * r)
    (fun _ _ => mem_zmodUnitsList N _) (fun _ _ => mem_zmodUnitsList N _)
    (fun r _ => by group) (fun r _ => by group)
    (fun r _ => by rw [mul_pow, mul_assoc])

/-- Over `(ZMod p)ˣ` for any prime `p`, the quotient by squares has size at most `2`: if neither
`x` nor `y` is a square, then `y = x * t ^ 2` for some unit `t`. -/
theorem zmod_prime_qnr_same_coset (p : ℕ) [Fact p.Prime] {x y : (ZMod p)ˣ}
    (hx : ¬IsQRUnit x) (hy : ¬IsQRUnit y) :
    ∃ t : (ZMod p)ˣ, y = x * t ^ 2 := by
  have hcyc := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  rcases hcyc with ⟨g, hg⟩
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
  have ha_odd : a % 2 = 1 := by
    by_contra hne
    have hev : a % 2 = 0 := by omega
    refine hx ⟨g ^ (a / 2), ?_⟩
    rw [← zpow_natCast, ← zpow_mul, show (a / 2) * (2 : ℕ) = a by omega, ha]
  have hb_odd : b % 2 = 1 := by
    by_contra hne
    have hev : b % 2 = 0 := by omega
    refine hy ⟨g ^ (b / 2), ?_⟩
    rw [← zpow_natCast, ← zpow_mul, show (b / 2) * (2 : ℕ) = b by omega, hb]
  refine ⟨g ^ ((b - a) / 2), ?_⟩
  rw [← ha, ← hb, ← zpow_natCast, ← zpow_mul, ← zpow_add]
  congr 1
  omega

/-- Over `(ZMod p)ˣ` for any prime `p`, two units have the same `isQRUnitBool` bit iff they lie
in the same square-subgroup coset. -/
theorem zmod_prime_same_qr_iff_coset (p : ℕ) [Fact p.Prime] (x y : (ZMod p)ˣ) :
    isQRUnitBool p x = isQRUnitBool p y ↔ ∃ t : (ZMod p)ˣ, y = x * t ^ 2 := by
  constructor
  · intro h
    by_cases hx : IsQRUnit x
    · have hy : IsQRUnit y := by
        have hx' := (isQRUnitBool_eq_true_iff p x).mpr hx
        rw [h] at hx'
        exact (isQRUnitBool_eq_true_iff p y).mp hx'
      rcases hx with ⟨sx, rfl⟩
      rcases hy with ⟨sy, rfl⟩
      refine ⟨sx⁻¹ * sy, ?_⟩
      rw [mul_pow, inv_pow, ← mul_assoc, mul_inv_cancel, one_mul]
    · have hy : ¬IsQRUnit y := by
        intro hy'
        have hyb := (isQRUnitBool_eq_true_iff p y).mpr hy'
        rw [← h] at hyb
        exact hx ((isQRUnitBool_eq_true_iff p x).mp hyb)
      exact zmod_prime_qnr_same_coset p hx hy
  · rintro ⟨t, rfl⟩
    exact (isQRUnitBool_mul_sq p x t).symm

/-- **Positive Example 3B — Prime-Modulus `QR_p` Exact `1`-Bit-Hiding Scheme:**
For any prime `p`, multiplying by a uniform unit square `r ^ 2` gives a `0`-error `1`-oracle
instance-hiding scheme for `isQRUnitBool p` with exact `1`-bit leakage `L = isQRUnitBool p`
(all residues induce one identical query distribution, and all non-residues induce one identical
query distribution). -/
noncomputable def afk89_qr_prime_one_bit_hiding (p : ℕ) [Fact p.Prime] :
    OneOracleIH (isQRUnitBool p) (isQRUnitBool p) 0 where
  R := (ZMod p)ˣ
  Q := (ZMod p)ˣ
  A := Bool
  decQ := inferInstance
  ρ := fun _ => FinDist.uniformList (zmodUnitsList p) (zmodUnitsList_ne_nil p)
  E := fun x r => x * r ^ 2
  B := isQRUnitBool p
  D := fun _ _ a => a
  correct := fun x => by
    have hall : ∀ r : (ZMod p)ˣ,
        decide (isQRUnitBool p (x * r ^ 2) = isQRUnitBool p x) = true := fun r => by
      rw [isQRUnitBool_mul_sq p x r]; simp
    have hev : (FinDist.uniformList (zmodUnitsList p) (zmodUnitsList_ne_nil p)).eventProb
        (fun r => decide (isQRUnitBool p (x * r ^ 2) = isQRUnitBool p x)) = 1 := by
      rw [FinDist.eventProb_uniformList]
      have hfilt : (zmodUnitsList p).filter
          (fun r => decide (isQRUnitBool p (x * r ^ 2) = isQRUnitBool p x)) = zmodUnitsList p :=
        List.filter_eq_self.mpr fun r _ => hall r
      rw [hfilt]
      have hne : ((zmodUnitsList p).length : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil (zmodUnitsList_ne_nil p)).ne'
      exact div_self hne
    rw [hev]; norm_num
  hides := fun x y hxy =>
    afk89_qr_orbit_distribution_invariance p ((zmod_prime_same_qr_iff_coset p x y).mp hxy)

/-- Duplicate-free list of `(Bool × (ZMod p)ˣ)` pairs for random-flip QR blinding. -/
noncomputable def boolUnitsList (p : ℕ) [NeZero p] : List (Bool × (ZMod p)ˣ) :=
  ((zmodUnitsList p).map (fun r => (true, r))) ++ ((zmodUnitsList p).map (fun r => (false, r)))

/-- Every pair `(b, r)` lies in `boolUnitsList p`. -/
theorem mem_boolUnitsList (p : ℕ) [NeZero p] (br : Bool × (ZMod p)ˣ) :
    br ∈ boolUnitsList p := by
  unfold boolUnitsList
  rcases br with ⟨b, r⟩
  cases b with
  | true => exact List.mem_append_left _ (List.mem_map_of_mem (mem_zmodUnitsList p r))
  | false => exact List.mem_append_right _ (List.mem_map_of_mem (mem_zmodUnitsList p r))

/-- `boolUnitsList p` is nonempty. -/
theorem boolUnitsList_ne_nil (p : ℕ) [NeZero p] : boolUnitsList p ≠ [] :=
  List.ne_nil_of_mem (mem_boolUnitsList p (true, 1))

/-- `boolUnitsList p` has no duplicates. -/
theorem boolUnitsList_nodup (p : ℕ) [NeZero p] : (boolUnitsList p).Nodup := by
  unfold boolUnitsList
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · exact (zmodUnitsList_nodup p).map fun _ _ h => (Prod.mk.inj h).2
  · exact (zmodUnitsList_nodup p).map fun _ _ h => (Prod.mk.inj h).2
  · intro x hx y hy hxy
    rw [List.mem_map] at hx hy
    rcases hx with ⟨_, _, rfl⟩
    rcases hy with ⟨_, _, rfl⟩
    have := (Prod.mk.inj hxy).1
    cases this

/-- Multiplying by a quadratic non-residue `z` flips `isQRUnitBool p`. -/
theorem isQRUnitBool_mul_qnr (p : ℕ) [Fact p.Prime] {z : (ZMod p)ˣ} (hz : ¬IsQRUnit z)
    (x : (ZMod p)ˣ) :
    isQRUnitBool p (z * x) = !(isQRUnitBool p x) := by
  cases hx : isQRUnitBool p x with
  | true =>
      have hx' : IsQRUnit x := (isQRUnitBool_eq_true_iff p x).mp hx
      have hzx : ¬IsQRUnit (z * x) := by
        rintro ⟨s, hs⟩
        rcases hx' with ⟨t, rfl⟩
        exact hz ((isQRUnit_mul_sq_iff z t).mp ⟨s, hs⟩)
      cases h : isQRUnitBool p (z * x) with
      | false => rfl
      | true => exact False.elim (hzx ((isQRUnitBool_eq_true_iff p _).mp h))
  | false =>
      have hx' : ¬IsQRUnit x := fun h => by
        have := (isQRUnitBool_eq_true_iff p x).mpr h
        rw [hx] at this; cases this
      obtain ⟨t, ht⟩ := zmod_prime_qnr_same_coset p hz hx'
      have hzx : IsQRUnit (z * x) := by
        rw [ht, ← mul_assoc]
        refine ⟨z * t, ?_⟩
        rw [mul_pow, sq]
      exact (isQRUnitBool_eq_true_iff p (z * x)).mpr hzx

/-- **Positive Example 3C — Prime-Modulus `QR_p` Perfect `0`-Bit-Hiding Scheme (AFK89 Section 3):**
Given a prime `p` and any fixed non-residue `z ∈ (ZMod p)ˣ` (`¬IsQRUnit z`), flipping with a
uniform random bit `b` (`q = if b then x * r ^ 2 else z * x * r ^ 2`, decrypt `if b then a else !a`)
yields a **`0`-error, perfectly `0`-bit-hiding** (`L _ = ()`) `1`-oracle instance-hiding scheme for
quadratic residuosity modulo `p`. -/
noncomputable def afk89_qr_prime_perfect_hiding (p : ℕ) [Fact p.Prime] (z : (ZMod p)ˣ) (hz : ¬IsQRUnit z) :
    OneOracleIH (isQRUnitBool p) (fun _ : (ZMod p)ˣ => ()) 0 where
  R := Bool × (ZMod p)ˣ
  Q := (ZMod p)ˣ
  A := Bool
  decQ := inferInstance
  ρ := fun _ => FinDist.uniformList (boolUnitsList p) (boolUnitsList_ne_nil p)
  E := fun x br => if br.1 then x * br.2 ^ 2 else z * x * br.2 ^ 2
  B := isQRUnitBool p
  D := fun _ br a => if br.1 then a else !a
  correct := fun x => by
    have hall : ∀ br : Bool × (ZMod p)ˣ,
        decide ((if br.1 then isQRUnitBool p (if br.1 then x * br.2 ^ 2 else z * x * br.2 ^ 2)
          else !(isQRUnitBool p (if br.1 then x * br.2 ^ 2 else z * x * br.2 ^ 2))) =
          isQRUnitBool p x) = true := by
      rintro ⟨b, r⟩
      cases b with
      | true =>
          simp only [↓reduceIte, isQRUnitBool_mul_sq, decide_true]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, isQRUnitBool_mul_sq,
            isQRUnitBool_mul_qnr p hz x, Bool.not_not, decide_true]
    have hev : (FinDist.uniformList (boolUnitsList p) (boolUnitsList_ne_nil p)).eventProb
        (fun br => decide ((if br.1 then
            isQRUnitBool p (if br.1 then x * br.2 ^ 2 else z * x * br.2 ^ 2)
          else !(isQRUnitBool p (if br.1 then x * br.2 ^ 2 else z * x * br.2 ^ 2))) =
          isQRUnitBool p x)) = 1 := by
      rw [FinDist.eventProb_uniformList]
      have hfilt : (boolUnitsList p).filter (fun br => decide ((if br.1 then
            isQRUnitBool p (if br.1 then x * br.2 ^ 2 else z * x * br.2 ^ 2)
          else !(isQRUnitBool p (if br.1 then x * br.2 ^ 2 else z * x * br.2 ^ 2))) =
          isQRUnitBool p x)) = boolUnitsList p :=
        List.filter_eq_self.mpr fun br _ => hall br
      rw [hfilt]
      have hne : ((boolUnitsList p).length : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil (boolUnitsList_ne_nil p)).ne'
      exact div_self hne
    rw [hev]; norm_num
  hides := fun x y _ => by
    by_cases hsame : isQRUnitBool p x = isQRUnitBool p y
    · obtain ⟨t, rfl⟩ := (zmod_prime_same_qr_iff_coset p x y).mp hsame
      refine FinDist.distEq_map_uniformList_of_bijection (boolUnitsList p)
        (boolUnitsList_ne_nil p) (boolUnitsList_nodup p)
        (fun br => if br.1 then x * br.2 ^ 2 else z * x * br.2 ^ 2)
        (fun br => if br.1 then x * t ^ 2 * br.2 ^ 2 else z * (x * t ^ 2) * br.2 ^ 2)
        (fun br => (br.1, t * br.2)) (fun br => (br.1, t⁻¹ * br.2))
        (fun _ _ => mem_boolUnitsList p _) (fun _ _ => mem_boolUnitsList p _)
        (fun br _ => by rcases br with ⟨b, r⟩; simp)
        (fun br _ => by rcases br with ⟨b, r⟩; simp)
        (fun br _ => by
          rcases br with ⟨b, r⟩
          cases b <;> simp only [↓reduceIte, Bool.false_eq_true, mul_pow] <;> group)
    · have hzx_same : isQRUnitBool p (z * x) = isQRUnitBool p y := by
        rw [isQRUnitBool_mul_qnr p hz x]
        cases hbx : isQRUnitBool p x <;> cases hby : isQRUnitBool p y <;> simp_all
      obtain ⟨t, ht⟩ := (zmod_prime_same_qr_iff_coset p (z * x) y).mp hzx_same
      have hzy_same : isQRUnitBool p x = isQRUnitBool p (z * y) := by
        rw [isQRUnitBool_mul_qnr p hz y]
        cases hbx : isQRUnitBool p x <;> cases hby : isQRUnitBool p y <;> simp_all
      obtain ⟨u, hu⟩ := (zmod_prime_same_qr_iff_coset p x (z * y)).mp hzy_same
      refine FinDist.distEq_map_uniformList_of_bijection (boolUnitsList p)
        (boolUnitsList_ne_nil p) (boolUnitsList_nodup p)
        (fun br => if br.1 then x * br.2 ^ 2 else z * x * br.2 ^ 2)
        (fun br => if br.1 then y * br.2 ^ 2 else z * y * br.2 ^ 2)
        (fun br => (!br.1, if br.1 then t * br.2 else u * br.2))
        (fun br => (!br.1, if br.1 then u⁻¹ * br.2 else t⁻¹ * br.2))
        (fun _ _ => mem_boolUnitsList p _) (fun _ _ => mem_boolUnitsList p _)
        (fun br _ => by
          rcases br with ⟨b, r⟩
          cases b <;> simp)
        (fun br _ => by
          rcases br with ⟨b, r⟩
          cases b <;> simp)
        (fun br _ => by
          rcases br with ⟨b, r⟩
          cases b with
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_pow]
              rw [ht]; group
          | false =>
              simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, mul_pow]
              rw [hu]; group)

end PNP.AFK89InstanceHidingModelCore
