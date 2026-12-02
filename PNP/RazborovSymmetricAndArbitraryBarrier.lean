/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazborovApproximationModelCore
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Razborov's Linear Distributional Barrier for the Method of Approximations

This module proves the distributional half of the main theorem of Alexander A. Razborov,
*On the method of approximations* (STOC 1989, pp. 167–176, `doi:10.1145/73007.73023`): for
**every** non-monotone approximation model `𝓜` (legitimate sets containing `∅`, the cube, and
all `2 * n` literals, closed under **arbitrary** operations `⊓` and `⊔`), **every** Boolean
function `f` on `n` variables, and **every** nonnegative weight `w` on the cube under which every
legitimate error set has weight at most `ε`,

  `approxDist 𝓜 w f ≤ (16 * n + 8) * ε`

(`razborov_1989_distributional_barrier`). Since the distributional soundness theorem of
`PNP.RazborovApproximationModelCore` only yields `C.size ≥ approxDist 𝓜 w f / ε`, the
distributional method of approximations can never certify a circuit lower bound of
`16 * n + 8` gates or more, for any function whatsoever (`distCertifies_lt`).

The proof is organized around an abstract notion, `AlmostSubmodular ν ε`: a nonnegative
function `ν` on subsets of the cube that vanishes on `∅`, the cube, and the `2 * n` literals,
and satisfies `ν (g ∩ h) + ν (g ∪ h) ≤ ν g + ν h + 2 * ε`.

1. **Almost-submodularity of the distributional distance (`approxDist_almostSubmodular`):**
   Choosing optimal legitimate sets `A` for `g` and `B` for `h`, the sets `A ⊓ B` and `A ⊔ B`
   are legitimate; a pointwise check of the sixteen membership patterns of `(g, h, A, B)` gives
   `[(g ∩ h) ∆ (A ∩ B)] + [(g ∪ h) ∆ (A ∪ B)] ≤ [g ∆ A] + [h ∆ B]`, and each approximate gate
   adds at most `ε`.

2. **Restriction step (`almostSubmodular_restrict_step`):** For a coordinate `i`, the two
   restrictions `g|_{x_i = 0}`, `g|_{x_i = 1}`, and the flipped function `g ∘ flip_i`, eight
   applications of almost-submodularity in which every intermediate term cancels give
   `ν g + ν (g ∘ flip_i) ≤ ν (g|_{x_i = 0}) + ν (g|_{x_i = 1}) + 8 * ε`.

3. **Averaging over functions of the first `k` variables (`almostSubmodular_sum_le`):** Summing
   the restriction step over all functions that depend only on coordinates `< k + 1`, using the
   bijections `g ↦ (g|_{x_k = 0}, g|_{x_k = 1})` and `g ↦ g ∘ flip_k`, shows that the total of
   `ν` over the `c_k` functions of the first `k` variables is at most `4 * k * ε * c_k`.

4. **Four-term uniformization (`almostSubmodular_four_term`):** For every `f` and `h`, with
   `u₁ = (f ∆ h)ᶜ` and `u₂ = f ∆ h`, the identities `u₁ ∩ h = f ∩ h`, `u₁ ∪ h = fᶜ ∪ h`,
   `u₂ ∩ hᶜ = f ∩ hᶜ`, and `u₂ ∪ hᶜ = fᶜ ∪ hᶜ` give
   `ν f + ν fᶜ ≤ ν u₁ + ν h + ν u₂ + ν hᶜ + 8 * ε`. Averaging over all `h` (each of
   `u₁, h, u₂, hᶜ` is then uniform) yields `ν f ≤ (16 * n + 8) * ε`
   (`almostSubmodular_le`).

5. **Complement-closed models (`razborov_1989_symmetric_distributional_barrier`):** If the
   legitimate sets are closed under complement, then `approxDist 𝓜 w gᶜ = approxDist 𝓜 w g` and
   the bound halves to `(8 * n + 4) * ε`.

The integral (covering) form of the barrier, `ρ(f, 𝓜) = O(n ^ 2)`, is derived from this module
in `PNP.RazborovApproxBarrierVsMonotoneEscape`.
-/

open scoped symmDiff
open PNP.RazborovApproximationModelCore

namespace PNP.RazborovSymmetricAndArbitraryBarrier

variable {n : ℕ}

/-! ## Almost-submodular measures -/

/-- A `2 * ε`-almost-submodular measure on subsets of the cube that vanishes on the constants
and on all `2 * n` literals. -/
structure AlmostSubmodular (ν : Finset (Point n) → ℝ) (ε : ℝ) : Prop where
  -- The measure is nonnegative.
  nonneg : ∀ g, 0 ≤ ν g
  -- The measure vanishes on the empty set.
  empty : ν ∅ = 0
  -- The measure vanishes on the full cube.
  univ : ν Finset.univ = 0
  -- The measure vanishes on every literal.
  lit : ∀ (i : Fin n) (b : Bool), ν (lit i b) = 0
  -- Approximate submodularity with additive slack `2 * ε`.
  submod : ∀ g h, ν (g ∩ h) + ν (g ∪ h) ≤ ν g + ν h + 2 * ε

/-- The slack of an almost-submodular measure is nonnegative. -/
theorem AlmostSubmodular.eps_nonneg {ν : Finset (Point n) → ℝ} {ε : ℝ}
    (h : AlmostSubmodular ν ε) : 0 ≤ ε := by
  have := h.submod ∅ ∅
  simp only [Finset.inter_self, Finset.union_self, h.empty] at this
  linarith

/-! ## Restrictions and flips -/

/-- The restriction `g|_{x_i = b}`, viewed again as a subset of the full cube. -/
def restrict (i : Fin n) (b : Bool) (g : Finset (Point n)) : Finset (Point n) :=
  Finset.univ.filter (fun x => Function.update x i b ∈ g)

/-- The function `g ∘ flip_i`, obtained by negating coordinate `i` of the input. -/
def flipAt (i : Fin n) (g : Finset (Point n)) : Finset (Point n) :=
  Finset.univ.filter (fun x => Function.update x i (!x i) ∈ g)

/-- Membership in a restriction. -/
@[simp] theorem mem_restrict (i : Fin n) (b : Bool) (g : Finset (Point n)) (x : Point n) :
    x ∈ restrict i b g ↔ Function.update x i b ∈ g := by
  simp [restrict]

/-- Membership in a flipped function. -/
@[simp] theorem mem_flipAt (i : Fin n) (g : Finset (Point n)) (x : Point n) :
    x ∈ flipAt i g ↔ Function.update x i (!x i) ∈ g := by
  simp [flipAt]

/-- Updating a coordinate to its current value does nothing. -/
theorem update_of_eq {x : Point n} {i : Fin n} {b : Bool} (h : x i = b) :
    Function.update x i b = x := by
  rw [← h]
  exact Function.update_eq_self i x

/-- Flipping is an involution. -/
theorem flipAt_flipAt (i : Fin n) (g : Finset (Point n)) : flipAt i (flipAt i g) = g := by
  ext x
  simp

/-- `g = (g|_{x_i=0} ∪ x_i) ∩ (g|_{x_i=1} ∪ ¬x_i)`. -/
theorem restrict_union_inter (i : Fin n) (g : Finset (Point n)) :
    (restrict i false g ∪ lit i true) ∩ (restrict i true g ∪ lit i false) = g := by
  ext x
  cases hx : x i <;> simp [hx, update_of_eq hx]

/-- `(g|_{x_i=0} ∪ x_i) ∪ (g|_{x_i=1} ∪ ¬x_i)` is the whole cube. -/
theorem restrict_union_union (i : Fin n) (g : Finset (Point n)) :
    (restrict i false g ∪ lit i true) ∪ (restrict i true g ∪ lit i false) = Finset.univ := by
  ext x
  cases hx : x i <;> simp [hx]

/-- `g = (g|_{x_i=0} ∩ ¬x_i) ∪ (g|_{x_i=1} ∩ x_i)`. -/
theorem restrict_inter_union (i : Fin n) (g : Finset (Point n)) :
    (restrict i false g ∩ lit i false) ∪ (restrict i true g ∩ lit i true) = g := by
  ext x
  cases hx : x i <;> simp [hx, update_of_eq hx]

/-- `(g|_{x_i=0} ∩ ¬x_i) ∩ (g|_{x_i=1} ∩ x_i)` is empty. -/
theorem restrict_inter_inter (i : Fin n) (g : Finset (Point n)) :
    (restrict i false g ∩ lit i false) ∩ (restrict i true g ∩ lit i true) = ∅ := by
  ext x
  cases hx : x i <;> simp [hx]

/-- `g ∘ flip_i = (g|_{x_i=1} ∪ x_i) ∩ (g|_{x_i=0} ∪ ¬x_i)`. -/
theorem restrict_union_inter_flip (i : Fin n) (g : Finset (Point n)) :
    (restrict i true g ∪ lit i true) ∩ (restrict i false g ∪ lit i false) = flipAt i g := by
  ext x
  cases hx : x i <;> simp [hx]

/-- `(g|_{x_i=1} ∪ x_i) ∪ (g|_{x_i=0} ∪ ¬x_i)` is the whole cube. -/
theorem restrict_union_union_flip (i : Fin n) (g : Finset (Point n)) :
    (restrict i true g ∪ lit i true) ∪ (restrict i false g ∪ lit i false) = Finset.univ := by
  ext x
  cases hx : x i <;> simp [hx]

/-- `g ∘ flip_i = (g|_{x_i=1} ∩ ¬x_i) ∪ (g|_{x_i=0} ∩ x_i)`. -/
theorem restrict_inter_union_flip (i : Fin n) (g : Finset (Point n)) :
    (restrict i true g ∩ lit i false) ∪ (restrict i false g ∩ lit i true) = flipAt i g := by
  ext x
  cases hx : x i <;> simp [hx]

/-- `(g|_{x_i=1} ∩ ¬x_i) ∩ (g|_{x_i=0} ∩ x_i)` is empty. -/
theorem restrict_inter_inter_flip (i : Fin n) (g : Finset (Point n)) :
    (restrict i true g ∩ lit i false) ∩ (restrict i false g ∩ lit i true) = ∅ := by
  ext x
  cases hx : x i <;> simp [hx]

/-- **Restriction step.** Eight applications of almost-submodularity, in which every
intermediate term cancels, give
`ν g + ν (g ∘ flip_i) ≤ ν (g|_{x_i=0}) + ν (g|_{x_i=1}) + 8 * ε`. -/
theorem almostSubmodular_restrict_step {ν : Finset (Point n) → ℝ} {ε : ℝ}
    (hν : AlmostSubmodular ν ε) (i : Fin n) (g : Finset (Point n)) :
    ν g + ν (flipAt i g) ≤ ν (restrict i false g) + ν (restrict i true g) + 8 * ε := by
  set r0 := restrict i false g
  set r1 := restrict i true g
  set X := lit i true
  set Y := lit i false
  have h1 := hν.submod (r0 ∪ X) (r1 ∪ Y)
  have h2 := hν.submod (r0 ∩ Y) (r1 ∩ X)
  have h3 := hν.submod (r1 ∪ X) (r0 ∪ Y)
  have h4 := hν.submod (r1 ∩ Y) (r0 ∩ X)
  have h5 := hν.submod r0 X
  have h6 := hν.submod r0 Y
  have h7 := hν.submod r1 X
  have h8 := hν.submod r1 Y
  rw [restrict_union_inter, restrict_union_union, hν.univ] at h1
  rw [restrict_inter_inter, restrict_inter_union, hν.empty] at h2
  rw [restrict_union_inter_flip, restrict_union_union_flip, hν.univ] at h3
  rw [restrict_inter_inter_flip, restrict_inter_union_flip, hν.empty] at h4
  have hX : ν X = 0 := hν.lit i true
  have hY : ν Y = 0 := hν.lit i false
  rw [Finset.inter_comm r0 Y, Finset.union_comm r0 Y] at h6
  rw [Finset.inter_comm r1 X, Finset.union_comm r1 X] at h7
  rw [Finset.inter_comm r0 X] at h5
  rw [Finset.inter_comm r1 Y] at h8
  rw [Finset.union_comm r0 X] at h5
  rw [Finset.union_comm r1 Y] at h8
  rw [Finset.inter_comm r0 Y] at h2
  rw [Finset.inter_comm r1 X] at h2
  rw [Finset.inter_comm r1 Y] at h4
  rw [Finset.inter_comm r0 X] at h4
  rw [Finset.union_comm r0 X] at h1
  rw [Finset.union_comm r1 Y] at h1
  rw [Finset.union_comm r1 X] at h3
  rw [Finset.union_comm r0 Y] at h3
  linarith

/-! ## Functions of the first `k` variables -/

/-- The functions (subsets of the cube) that depend only on the coordinates `j < k`. -/
def depBelow (n k : ℕ) : Finset (Finset (Point n)) :=
  Finset.univ.filter
    (fun g => ∀ x y : Point n, (∀ j : Fin n, j.val < k → x j = y j) → (x ∈ g ↔ y ∈ g))

/-- Membership in `depBelow`. -/
theorem mem_depBelow {k : ℕ} {g : Finset (Point n)} :
    g ∈ depBelow n k ↔
      ∀ x y : Point n, (∀ j : Fin n, j.val < k → x j = y j) → (x ∈ g ↔ y ∈ g) := by
  simp [depBelow]

/-- Every function depends only on the first `n` coordinates. -/
theorem depBelow_self : depBelow n n = Finset.univ := by
  ext g
  simp only [mem_depBelow, Finset.mem_univ, iff_true]
  intro x y hxy
  have : x = y := funext fun j => hxy j j.isLt
  rw [this]

/-- A function of no coordinates is constant. -/
theorem eq_empty_or_univ_of_mem_depBelow_zero {g : Finset (Point n)} (hg : g ∈ depBelow n 0) :
    g = ∅ ∨ g = Finset.univ := by
  rw [mem_depBelow] at hg
  by_cases h : ∃ x, x ∈ g
  · obtain ⟨x, hx⟩ := h
    right
    ext y
    simp only [Finset.mem_univ, iff_true]
    exact (hg x y (fun j hj => absurd hj (Nat.not_lt_zero _))).1 hx
  · left
    ext y
    simp only [Finset.notMem_empty, iff_false]
    exact fun hy => h ⟨y, hy⟩

/-- The empty set depends on no coordinate. -/
theorem empty_mem_depBelow (k : ℕ) : (∅ : Finset (Point n)) ∈ depBelow n k := by
  simp [mem_depBelow]

/-- Restricting coordinate `k` of a function of the first `k + 1` coordinates leaves a function
of the first `k` coordinates. -/
theorem restrict_mem_depBelow {k : ℕ} (hk : k < n) (b : Bool) {g : Finset (Point n)}
    (hg : g ∈ depBelow n (k + 1)) : restrict ⟨k, hk⟩ b g ∈ depBelow n k := by
  rw [mem_depBelow] at hg ⊢
  intro x y hxy
  simp only [mem_restrict]
  apply hg
  intro j hj
  by_cases hji : j = ⟨k, hk⟩
  · subst hji
    simp
  · rw [Function.update_of_ne hji, Function.update_of_ne hji]
    apply hxy j
    have : j.val ≠ k := fun h => hji (Fin.ext h)
    omega

/-- Flipping coordinate `k` preserves dependence on the first `k + 1` coordinates. -/
theorem flipAt_mem_depBelow {k : ℕ} (hk : k < n) {g : Finset (Point n)}
    (hg : g ∈ depBelow n (k + 1)) : flipAt ⟨k, hk⟩ g ∈ depBelow n (k + 1) := by
  rw [mem_depBelow] at hg ⊢
  intro x y hxy
  simp only [mem_flipAt]
  apply hg
  intro j hj
  by_cases hji : j = ⟨k, hk⟩
  · subst hji
    simp [hxy ⟨k, hk⟩ (by simp)]
  · rw [Function.update_of_ne hji, Function.update_of_ne hji]
    exact hxy j hj

/-- The multiplexer `(a ∩ ¬x_i) ∪ (b ∩ x_i)`. -/
def mux (i : Fin n) (a b : Finset (Point n)) : Finset (Point n) :=
  (a ∩ lit i false) ∪ (b ∩ lit i true)

/-- Multiplexing two functions of the first `k` coordinates on coordinate `k` yields a function
of the first `k + 1` coordinates. -/
theorem mux_mem_depBelow {k : ℕ} (hk : k < n) {a b : Finset (Point n)}
    (ha : a ∈ depBelow n k) (hb : b ∈ depBelow n k) : mux ⟨k, hk⟩ a b ∈ depBelow n (k + 1) := by
  rw [mem_depBelow] at ha hb ⊢
  intro x y hxy
  have hk' : x ⟨k, hk⟩ = y ⟨k, hk⟩ := hxy ⟨k, hk⟩ (by simp)
  have hlow : ∀ j : Fin n, j.val < k → x j = y j := fun j hj => hxy j (by omega)
  simp only [mux, Finset.mem_union, Finset.mem_inter, mem_lit, hk', ha x y hlow, hb x y hlow]

/-- A function of the first `k` coordinates ignores coordinate `k`. -/
theorem restrict_eq_self_of_mem_depBelow {k : ℕ} (hk : k < n) (b : Bool) {a : Finset (Point n)}
    (ha : a ∈ depBelow n k) : restrict ⟨k, hk⟩ b a = a := by
  rw [mem_depBelow] at ha
  ext x
  simp only [mem_restrict]
  apply ha
  intro j hj
  have : j ≠ ⟨k, hk⟩ := fun h => by subst h; simp at hj
  rw [Function.update_of_ne this]

/-- Restricting a multiplexer recovers its inputs. -/
theorem restrict_mux {k : ℕ} (hk : k < n) (b : Bool) {a₀ a₁ : Finset (Point n)}
    (ha₀ : a₀ ∈ depBelow n k) (ha₁ : a₁ ∈ depBelow n k) :
    restrict ⟨k, hk⟩ b (mux ⟨k, hk⟩ a₀ a₁) = if b then a₁ else a₀ := by
  have e₀ := restrict_eq_self_of_mem_depBelow hk b ha₀
  have e₁ := restrict_eq_self_of_mem_depBelow hk b ha₁
  ext x
  have h₀ := congrArg (x ∈ ·) e₀
  have h₁ := congrArg (x ∈ ·) e₁
  simp only [mem_restrict, eq_iff_iff] at h₀ h₁
  cases b <;> simp [mux, h₀, h₁]

/-- Multiplexing the two restrictions of a function recovers the function. -/
theorem mux_restrict (i : Fin n) (g : Finset (Point n)) :
    mux i (restrict i false g) (restrict i true g) = g :=
  restrict_inter_union i g

/-- Summing over pairs of functions: `∑_{(a, b) ∈ s × s} (F a + F b) = 2 * |s| * ∑_{a ∈ s} F a`. -/
theorem sum_product_add {α : Type*} (s : Finset α) (F : α → ℝ) :
    ∑ p ∈ s ×ˢ s, (F p.1 + F p.2) = 2 * s.card * ∑ a ∈ s, F a := by
  rw [Finset.sum_product]
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  ring

/-- Splitting along coordinate `k` is a bijection from functions of the first `k + 1`
coordinates onto pairs of functions of the first `k` coordinates; hence sums of
`F (g|_{x_k=0}) + F (g|_{x_k=1})` over the former reduce to sums over the latter. -/
theorem sum_restrict_pair {k : ℕ} (hk : k < n) (F : Finset (Point n) → ℝ) :
    ∑ g ∈ depBelow n (k + 1), (F (restrict ⟨k, hk⟩ false g) + F (restrict ⟨k, hk⟩ true g)) =
      ∑ p ∈ depBelow n k ×ˢ depBelow n k, (F p.1 + F p.2) := by
  apply Finset.sum_nbij' (fun g => (restrict ⟨k, hk⟩ false g, restrict ⟨k, hk⟩ true g))
    (fun p => mux ⟨k, hk⟩ p.1 p.2)
  · intro g hg
    have hg' : g ∈ depBelow n (k + 1) := by simpa using hg
    have h2 : restrict ⟨k, hk⟩ false g ∈ depBelow n k ∧ restrict ⟨k, hk⟩ true g ∈ depBelow n k :=
      ⟨restrict_mem_depBelow hk false hg', restrict_mem_depBelow hk true hg'⟩
    simpa using h2
  · intro p hp
    have hp' : p.1 ∈ depBelow n k ∧ p.2 ∈ depBelow n k := by simpa using hp
    have h2 := mux_mem_depBelow hk hp'.1 hp'.2
    simpa using h2
  · intro g _
    exact mux_restrict _ g
  · intro p hp
    have hp' : p.1 ∈ depBelow n k ∧ p.2 ∈ depBelow n k := by simpa using hp
    simp [restrict_mux hk false hp'.1 hp'.2, restrict_mux hk true hp'.1 hp'.2]
  · intro g _
    rfl

/-- The number of functions of the first `k + 1` coordinates is the square of the number of
functions of the first `k` coordinates. -/
theorem card_depBelow_succ {k : ℕ} (hk : k < n) :
    (depBelow n (k + 1)).card = (depBelow n k).card * (depBelow n k).card := by
  rw [← Finset.card_product]
  apply Finset.card_nbij' (fun g => (restrict ⟨k, hk⟩ false g, restrict ⟨k, hk⟩ true g))
    (fun p => mux ⟨k, hk⟩ p.1 p.2)
  · intro g hg
    have hg' : g ∈ depBelow n (k + 1) := by simpa using hg
    have h2 : restrict ⟨k, hk⟩ false g ∈ depBelow n k ∧ restrict ⟨k, hk⟩ true g ∈ depBelow n k :=
      ⟨restrict_mem_depBelow hk false hg', restrict_mem_depBelow hk true hg'⟩
    simpa using h2
  · intro p hp
    have hp' : p.1 ∈ depBelow n k ∧ p.2 ∈ depBelow n k := by simpa using hp
    have h2 := mux_mem_depBelow hk hp'.1 hp'.2
    simpa using h2
  · intro g _
    exact mux_restrict _ g
  · intro p hp
    have hp' : p.1 ∈ depBelow n k ∧ p.2 ∈ depBelow n k := by simpa using hp
    simp [restrict_mux hk false hp'.1 hp'.2, restrict_mux hk true hp'.1 hp'.2]

/-- Flipping coordinate `k` permutes the functions of the first `k + 1` coordinates. -/
theorem sum_flipAt {k : ℕ} (hk : k < n) (F : Finset (Point n) → ℝ) :
    ∑ g ∈ depBelow n (k + 1), F (flipAt ⟨k, hk⟩ g) = ∑ g ∈ depBelow n (k + 1), F g := by
  apply Finset.sum_nbij' (flipAt ⟨k, hk⟩) (flipAt ⟨k, hk⟩)
  · intro g hg
    have hg' : g ∈ depBelow n (k + 1) := by simpa using hg
    simpa using flipAt_mem_depBelow hk hg'
  · intro g hg
    have hg' : g ∈ depBelow n (k + 1) := by simpa using hg
    simpa using flipAt_mem_depBelow hk hg'
  · intro g _
    exact flipAt_flipAt _ g
  · intro g _
    exact flipAt_flipAt _ g
  · intro g _
    rfl

/-- **Averaging bound.** The total of an almost-submodular measure over the `c_k` functions of
the first `k` coordinates is at most `4 * k * ε * c_k`. -/
theorem almostSubmodular_sum_le {ν : Finset (Point n) → ℝ} {ε : ℝ}
    (hν : AlmostSubmodular ν ε) : ∀ k, k ≤ n →
      ∑ g ∈ depBelow n k, ν g ≤ 4 * k * ε * (depBelow n k).card
  | 0, _ => by
    have : ∀ g ∈ depBelow n 0, ν g = 0 := by
      intro g hg
      rcases eq_empty_or_univ_of_mem_depBelow_zero hg with rfl | rfl
      · exact hν.empty
      · exact hν.univ
    rw [Finset.sum_eq_zero this]
    simp
  | k + 1, hk => by
    have hkn : k < n := hk
    have ih := almostSubmodular_sum_le hν k hkn.le
    set c : ℝ := ((depBelow n k).card : ℝ)
    set S := ∑ g ∈ depBelow n k, ν g
    have hstep : ∑ g ∈ depBelow n (k + 1), (ν g + ν (flipAt ⟨k, hkn⟩ g)) ≤
        ∑ g ∈ depBelow n (k + 1),
          (ν (restrict ⟨k, hkn⟩ false g) + ν (restrict ⟨k, hkn⟩ true g) + 8 * ε) :=
      Finset.sum_le_sum fun g _ => almostSubmodular_restrict_step hν ⟨k, hkn⟩ g
    rw [Finset.sum_add_distrib, sum_flipAt hkn ν, Finset.sum_add_distrib, sum_restrict_pair hkn ν,
      sum_product_add] at hstep
    simp only [Finset.sum_const, nsmul_eq_mul] at hstep
    have hcard : ((depBelow n (k + 1)).card : ℝ) = c * c := by
      rw [card_depBelow_succ hkn]
      push_cast
      rfl
    rw [hcard] at hstep ⊢
    have hc : 0 ≤ c := Nat.cast_nonneg _
    have : c * S ≤ c * (4 * k * ε * c) := mul_le_mul_of_nonneg_left ih hc
    push_cast
    nlinarith

/-- The total of an almost-submodular measure over all functions on the cube is at most
`4 * n * ε` times the number of functions. -/
theorem almostSubmodular_total_le {ν : Finset (Point n) → ℝ} {ε : ℝ}
    (hν : AlmostSubmodular ν ε) :
    ∑ g : Finset (Point n), ν g ≤ 4 * n * ε * Fintype.card (Finset (Point n)) := by
  have h := almostSubmodular_sum_le hν n le_rfl
  rw [depBelow_self] at h
  simpa [Finset.card_univ] using h

/-! ## Four-term uniformization -/

/-- **Four-term inequality.** For every `f` and `h`, with `u₁ = (f ∆ h)ᶜ` and `u₂ = f ∆ h`,
`ν f + ν fᶜ ≤ ν u₁ + ν h + ν u₂ + ν hᶜ + 8 * ε`. -/
theorem almostSubmodular_four_term {ν : Finset (Point n) → ℝ} {ε : ℝ}
    (hν : AlmostSubmodular ν ε) (f h : Finset (Point n)) :
    ν f + ν fᶜ ≤ ν (f ∆ h)ᶜ + ν h + ν (f ∆ h) + ν hᶜ + 8 * ε := by
  have h1 := hν.submod (f ∩ h) (f ∩ hᶜ)
  have h2 := hν.submod (fᶜ ∪ h) (fᶜ ∪ hᶜ)
  have h3 := hν.submod (f ∆ h)ᶜ h
  have h4 := hν.submod (f ∆ h) hᶜ
  have e1 : (f ∩ h) ∩ (f ∩ hᶜ) = ∅ := by ext x; simp; tauto
  have e2 : (f ∩ h) ∪ (f ∩ hᶜ) = f := by ext x; simp; tauto
  have e3 : (fᶜ ∪ h) ∩ (fᶜ ∪ hᶜ) = fᶜ := by ext x; simp; tauto
  have e4 : (fᶜ ∪ h) ∪ (fᶜ ∪ hᶜ) = Finset.univ := by ext x; simp; tauto
  have e5 : (f ∆ h)ᶜ ∩ h = f ∩ h := by
    ext x; simp only [Finset.mem_symmDiff, Finset.mem_compl, Finset.mem_inter]; tauto
  have e6 : (f ∆ h)ᶜ ∪ h = fᶜ ∪ h := by
    ext x; simp only [Finset.mem_symmDiff, Finset.mem_compl, Finset.mem_union]; tauto
  have e7 : (f ∆ h) ∩ hᶜ = f ∩ hᶜ := by
    ext x; simp only [Finset.mem_symmDiff, Finset.mem_compl, Finset.mem_inter]; tauto
  have e8 : (f ∆ h) ∪ hᶜ = fᶜ ∪ hᶜ := by
    ext x; simp only [Finset.mem_symmDiff, Finset.mem_compl, Finset.mem_union]; tauto
  rw [e1, e2, hν.empty] at h1
  rw [e3, e4, hν.univ] at h2
  rw [e5, e6] at h3
  rw [e7, e8] at h4
  linarith

/-- The map `h ↦ (f ∆ h)ᶜ` is an involution. -/
theorem compl_symmDiff_involutive (f : Finset (Point n)) :
    Function.Involutive (fun h : Finset (Point n) => (f ∆ h)ᶜ) := by
  intro h
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_compl]
  tauto

/-- The map `h ↦ f ∆ h` is an involution. -/
theorem symmDiff_involutive (f : Finset (Point n)) :
    Function.Involutive (fun h : Finset (Point n) => f ∆ h) := by
  intro h
  ext x
  simp only [Finset.mem_symmDiff]
  tauto

/-- Complementation is an involution. -/
theorem compl_involutive' : Function.Involutive (fun h : Finset (Point n) => hᶜ) := by
  intro h
  simp

/-- **Pointwise bound via uniformization.** For every `f`,
`|B_n| * (ν f + ν fᶜ) ≤ 4 * ∑_h ν h + 8 * ε * |B_n|`, where `B_n` is the set of all functions on
the cube. -/
theorem almostSubmodular_pointwise_le_avg {ν : Finset (Point n) → ℝ} {ε : ℝ}
    (hν : AlmostSubmodular ν ε) (f : Finset (Point n)) :
    Fintype.card (Finset (Point n)) * (ν f + ν fᶜ) ≤
      4 * ∑ h : Finset (Point n), ν h + 8 * ε * Fintype.card (Finset (Point n)) := by
  have hsum : ∑ h : Finset (Point n), (ν f + ν fᶜ) ≤
      ∑ h : Finset (Point n), (ν (f ∆ h)ᶜ + ν h + ν (f ∆ h) + ν hᶜ + 8 * ε) :=
    Finset.sum_le_sum fun h _ => almostSubmodular_four_term hν f h
  have b1 : ∑ h : Finset (Point n), ν (f ∆ h)ᶜ = ∑ h : Finset (Point n), ν h :=
    Fintype.sum_bijective _ (compl_symmDiff_involutive f).bijective _ _ (fun _ => rfl)
  have b2 : ∑ h : Finset (Point n), ν (f ∆ h) = ∑ h : Finset (Point n), ν h :=
    Fintype.sum_bijective _ (symmDiff_involutive f).bijective _ _ (fun _ => rfl)
  have b3 : ∑ h : Finset (Point n), ν hᶜ = ∑ h : Finset (Point n), ν h :=
    Fintype.sum_bijective _ compl_involutive'.bijective _ _ (fun _ => rfl)
  simp only [Finset.sum_add_distrib, b1, b2, b3, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  linarith

/-- **Razborov's linear bound for almost-submodular measures.** Every `2 * ε`-almost-submodular
measure vanishing on the constants and literals satisfies `ν f + ν fᶜ ≤ (16 * n + 8) * ε`. -/
theorem almostSubmodular_add_compl_le {ν : Finset (Point n) → ℝ} {ε : ℝ}
    (hν : AlmostSubmodular ν ε) (f : Finset (Point n)) :
    ν f + ν fᶜ ≤ (16 * n + 8) * ε := by
  have h1 := almostSubmodular_pointwise_le_avg hν f
  have h2 := almostSubmodular_total_le hν
  have hN : (0 : ℝ) < (Fintype.card (Finset (Point n)) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Finset (Point n)))
  have : (Fintype.card (Finset (Point n)) : ℝ) * (ν f + ν fᶜ) ≤
      (Fintype.card (Finset (Point n)) : ℝ) * ((16 * n + 8) * ε) := by nlinarith
  exact le_of_mul_le_mul_left this hN

/-- **Razborov's linear bound, one-sided form:** `ν f ≤ (16 * n + 8) * ε`. -/
theorem almostSubmodular_le {ν : Finset (Point n) → ℝ} {ε : ℝ}
    (hν : AlmostSubmodular ν ε) (f : Finset (Point n)) : ν f ≤ (16 * n + 8) * ε := by
  have := almostSubmodular_add_compl_le hν f
  have := hν.nonneg fᶜ
  linarith

/-- **Complement-symmetric measures:** if `ν gᶜ = ν g` for all `g`, the bound halves to
`ν f ≤ (8 * n + 4) * ε`. -/
theorem almostSubmodular_le_of_compl {ν : Finset (Point n) → ℝ} {ε : ℝ}
    (hν : AlmostSubmodular ν ε) (hsymm : ∀ g, ν gᶜ = ν g) (f : Finset (Point n)) :
    ν f ≤ (8 * n + 4) * ε := by
  have := almostSubmodular_add_compl_le hν f
  rw [hsymm f] at this
  linarith

/-! ## Instantiation: the distributional distance of an approximation model -/

/-- Pointwise core of almost-submodularity:
`w((g ∩ h) ∆ (A ∩ B)) + w((g ∪ h) ∆ (A ∪ B)) ≤ w(g ∆ A) + w(h ∆ B)`. -/
theorem wt_inter_add_union_le {w : Point n → ℝ} (hw : ∀ x, 0 ≤ w x)
    (g h A B : Finset (Point n)) :
    wt w ((g ∩ h) ∆ (A ∩ B)) + wt w ((g ∪ h) ∆ (A ∪ B)) ≤ wt w (g ∆ A) + wt w (h ∆ B) := by
  simp only [wt_eq_sum_ite, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have := hw x
  by_cases hg : x ∈ g <;> by_cases hh : x ∈ h <;> by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;>
    simp [Finset.mem_symmDiff, hg, hh, hA, hB] <;> linarith

/-- **Almost-submodularity of the distributional distance.** Under a nonnegative weight and an
error budget `ε`, `approxDist 𝓜 w` is a `2 * ε`-almost-submodular measure vanishing on the
constants and literals. This holds for every approximation model, with no assumption on `⊓` or
`⊔`. -/
theorem approxDist_almostSubmodular (𝓜 : ApproxModel n) {w : Point n → ℝ} (hw : ∀ x, 0 ≤ w x)
    {ε : ℝ} (hε : ErrBound 𝓜 w ε) : AlmostSubmodular (approxDist 𝓜 w) ε where
  nonneg g := approxDist_nonneg 𝓜 hw g
  empty := approxDist_of_mem 𝓜 hw 𝓜.empty_mem
  univ := approxDist_of_mem 𝓜 hw 𝓜.univ_mem
  lit i b := approxDist_of_mem 𝓜 hw (𝓜.lit_mem i b)
  submod g h := by
    obtain ⟨A, hA, hgA⟩ := exists_approxDist_eq 𝓜 w g
    obtain ⟨B, hB, hhB⟩ := exists_approxDist_eq 𝓜 w h
    have m1 : approxDist 𝓜 w (g ∩ h) ≤ wt w ((g ∩ h) ∆ (A ∩ B)) + ε := by
      calc approxDist 𝓜 w (g ∩ h) ≤ wt w ((g ∩ h) ∆ 𝓜.meet A B) :=
            approxDist_le 𝓜 w _ (𝓜.meet_mem A hA B hB)
        _ ≤ wt w (((g ∩ h) ∆ (A ∩ B)) ∪ meetErr 𝓜 A B) :=
            wt_mono hw (symmDiff_subset_union _ _ _)
        _ ≤ wt w ((g ∩ h) ∆ (A ∩ B)) + wt w (meetErr 𝓜 A B) := wt_union_le hw _ _
        _ ≤ wt w ((g ∩ h) ∆ (A ∩ B)) + ε := by linarith [(hε A hA B hB).1]
    have m2 : approxDist 𝓜 w (g ∪ h) ≤ wt w ((g ∪ h) ∆ (A ∪ B)) + ε := by
      calc approxDist 𝓜 w (g ∪ h) ≤ wt w ((g ∪ h) ∆ 𝓜.join A B) :=
            approxDist_le 𝓜 w _ (𝓜.join_mem A hA B hB)
        _ ≤ wt w (((g ∪ h) ∆ (A ∪ B)) ∪ joinErr 𝓜 A B) :=
            wt_mono hw (symmDiff_subset_union _ _ _)
        _ ≤ wt w ((g ∪ h) ∆ (A ∪ B)) + wt w (joinErr 𝓜 A B) := wt_union_le hw _ _
        _ ≤ wt w ((g ∪ h) ∆ (A ∪ B)) + ε := by linarith [(hε A hA B hB).2]
    have := wt_inter_add_union_le hw g h A B
    rw [hgA, hhB]
    linarith

/-- **Razborov (1989), distributional barrier for arbitrary models.** For every non-monotone
approximation model `𝓜`, every nonnegative weight `w` under which every legitimate error set has
weight at most `ε`, and every Boolean function `f`,
`approxDist 𝓜 w f ≤ (16 * n + 8) * ε`. -/
theorem razborov_1989_distributional_barrier (𝓜 : ApproxModel n) {w : Point n → ℝ}
    (hw : ∀ x, 0 ≤ w x) {ε : ℝ} (hε : ErrBound 𝓜 w ε) (f : Finset (Point n)) :
    approxDist 𝓜 w f ≤ (16 * n + 8) * ε :=
  almostSubmodular_le (approxDist_almostSubmodular 𝓜 hw hε) f

/-- In a model whose legitimate sets are closed under complement, the distributional distance
is invariant under complementing the target function. -/
theorem approxDist_compl (𝓜 : ApproxModel n) (hcompl : ∀ A ∈ 𝓜.sets, Aᶜ ∈ 𝓜.sets)
    (w : Point n → ℝ) (g : Finset (Point n)) : approxDist 𝓜 w gᶜ = approxDist 𝓜 w g := by
  have key : ∀ g : Finset (Point n), approxDist 𝓜 w gᶜ ≤ approxDist 𝓜 w g := by
    intro g
    obtain ⟨A, hA, hgA⟩ := exists_approxDist_eq 𝓜 w g
    calc approxDist 𝓜 w gᶜ ≤ wt w (gᶜ ∆ Aᶜ) := approxDist_le 𝓜 w _ (hcompl A hA)
      _ = wt w (g ∆ A) := by rw [compl_symmDiff_compl]
      _ = approxDist 𝓜 w g := hgA.symm
  refine le_antisymm (key g) ?_
  simpa using key gᶜ

/-- **Razborov (1989), complement-closed models.** If the legitimate sets are closed under
complement, then `approxDist 𝓜 w f ≤ (8 * n + 4) * ε`. -/
theorem razborov_1989_symmetric_distributional_barrier (𝓜 : ApproxModel n)
    (hcompl : ∀ A ∈ 𝓜.sets, Aᶜ ∈ 𝓜.sets) {w : Point n → ℝ} (hw : ∀ x, 0 ≤ w x) {ε : ℝ}
    (hε : ErrBound 𝓜 w ε) (f : Finset (Point n)) : approxDist 𝓜 w f ≤ (8 * n + 4) * ε :=
  almostSubmodular_le_of_compl (approxDist_almostSubmodular 𝓜 hw hε)
    (approxDist_compl 𝓜 hcompl w) f

/-! ## What the distributional method can certify -/

/-- A distributional certificate that `f` needs more than `s` gates: a nonnegative weight and an
error budget `ε` with `s * ε < approxDist 𝓜 w f`. -/
def DistCertifies (𝓜 : ApproxModel n) (f : Finset (Point n)) (s : ℕ) : Prop :=
  ∃ w : Point n → ℝ, (∀ x, 0 ≤ w x) ∧ ∃ ε : ℝ, ErrBound 𝓜 w ε ∧ (s : ℝ) * ε < approxDist 𝓜 w f

/-- Error budgets are nonnegative under nonnegative weights. -/
theorem errBound_nonneg {𝓜 : ApproxModel n} {w : Point n → ℝ} (hw : ∀ x, 0 ≤ w x) {ε : ℝ}
    (hε : ErrBound 𝓜 w ε) : 0 ≤ ε :=
  (wt_nonneg hw _).trans (hε ∅ 𝓜.empty_mem ∅ 𝓜.empty_mem).1

/-- Distributional certificates are sound: every circuit computing `f` has more than `s`
gates. -/
theorem DistCertifies.lt_size {𝓜 : ApproxModel n} {f : Finset (Point n)} {s : ℕ}
    (h : DistCertifies 𝓜 f s) (C : Circuit n) (hC : C.eval = f) : s < C.size := by
  obtain ⟨w, hw, ε, hε, hlt⟩ := h
  have hle := approx_method_distributional_lower_bound 𝓜 C hC hw hε
  have hε0 := errBound_nonneg hw hε
  have hlt' : (s : ℝ) * ε < C.size * ε := hlt.trans_le hle
  have hpos : 0 < ε := by
    rcases hε0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hlt'
      simp at hlt'
  exact_mod_cast lt_of_mul_lt_mul_right hlt' hpos.le

/-- **The distributional method of approximations cannot certify `16 * n + 8` gates.** For
every approximation model and every Boolean function, every distributional certificate is for
fewer than `16 * n + 8` gates. -/
theorem distCertifies_lt {𝓜 : ApproxModel n} {f : Finset (Point n)} {s : ℕ}
    (h : DistCertifies 𝓜 f s) : s < 16 * n + 8 := by
  obtain ⟨w, hw, ε, hε, hlt⟩ := h
  have hle := razborov_1989_distributional_barrier 𝓜 hw hε f
  have hε0 := errBound_nonneg hw hε
  have hlt' : (s : ℝ) * ε < (16 * n + 8) * ε := hlt.trans_le hle
  have hpos : 0 < ε := by
    rcases hε0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hlt'
      simp at hlt'
  have := lt_of_mul_lt_mul_right hlt' hpos.le
  exact_mod_cast this

/-- **Complement-closed models cannot certify `8 * n + 4` gates.** -/
theorem distCertifies_lt_of_compl {𝓜 : ApproxModel n} (hcompl : ∀ A ∈ 𝓜.sets, Aᶜ ∈ 𝓜.sets)
    {f : Finset (Point n)} {s : ℕ} (h : DistCertifies 𝓜 f s) : s < 8 * n + 4 := by
  obtain ⟨w, hw, ε, hε, hlt⟩ := h
  have hle := razborov_1989_symmetric_distributional_barrier 𝓜 hcompl hw hε f
  have hε0 := errBound_nonneg hw hε
  have hlt' : (s : ℝ) * ε < (8 * n + 4) * ε := hlt.trans_le hle
  have hpos : 0 < ε := by
    rcases hε0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hlt'
      simp at hlt'
  have := lt_of_mul_lt_mul_right hlt' hpos.le
  exact_mod_cast this

end PNP.RazborovSymmetricAndArbitraryBarrier
