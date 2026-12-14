/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.AGG21ExactHyperplaneSmallMissCore

/-!
# Layers Minus a Point and the Dimension Reduction for `ec(n, k)` (AGG21, Proposition 7, Lemma 8, Theorem 3)

This module formalizes Proposition 7 (end of Section 2) and the first half of Section 3 of James
Aaronson, Carla Groenland, Andrzej Grzesik, Tom Johnston, and Bartłomiej Kielak, *"Exact
hyperplane covers for subsets of the hypercube"*, *Discrete Mathematics* 344(9):112490, 2021
(`https://doi.org/10.1016/j.disc.2021.112490`), `arXiv:2010.00315v4`
(`https://doi.org/10.48550/arXiv.2010.00315`).

## Main Components

1. **Proposition 7 with a repaired upper bound (`[AGG21-E5]`):** for a point `b` of the `i`-th
   layer, `ec(layer i \ {b}) = min{i, n - i}` (`agg21_prop7`).  The family
   `{x_1 + ⋯ + x_i = j : 0 ≤ j < i}` printed in the paper is not an exact cover (its member
   `j = 0` contains the origin, `agg21_prop7_printed_cover_fails`); the repaired covers
   `layer_erase_exactCoverable_weight` and `layer_erase_exactCoverable_coweight` use base-`(i + 1)`
   (respectively base-`(n - i + 1)`) integer hyperplanes `a(x) + (i + 1) c(x) = j + (i + 1)(i - j)`,
   where `a` counts the ones of `x` inside the support of `b` and `c` the ones outside.  No
   symmetry reduction to `i ≤ n / 2` is needed.
2. **Proposition 7, lower bound (`[AGG21-P2-1]`):** the affine embedding `ι` of the paper
   (`layerEmbed`) and the pullback `layerPullback` of a hyperplane along `ι`.  A pullback may
   have zero normal vector (`layerPullback_zero_normal_example`); this is harmless because
   Theorem 4 (`alonFuredi_uncovered_card`) allows zero normals.
3. **Lemma 8 and Theorem 3 (`[AGG21-E6]`):** `agg21_lemma8` (`ec(n + 1, k) ≤ 1 + ec(n, k)` for
   `n + 1 ≥ 2 ^ (k - 1)`), `agg21_lemma8_claim` (the coordinate-deletion claim `(3)`),
   `agg21_theorem3` (`n - log₂ k ≤ ec(n, k) ≤ n - 2 ^ k + ec(2 ^ k, k)` for `n ≥ 2 ^ k`), its
   sharpened base `agg21_theorem3_upper_sharp` at `2 ^ (k - 1)`, the real-logarithm form
   `agg21_theorem3_lower_real`, and the values of `ec(n, k)` for `k ≤ 4`.
-/

set_option autoImplicit false

namespace PNP.AGG21DimensionReductionAndLayerTheorem

open scoped BigOperators
open Finset
open PNP.DY22ExactHyperplaneCoverCore PNP.AGG21ExactHyperplaneSmallMissCore

/-! ## Section 1: Layers and Support Counts -/

/-- The `i`-th layer `{x ∈ {0, 1}^n : x_1 + ⋯ + x_n = i}` of the cube. -/
def layer (n i : ℕ) : Finset (Fin n → Bool) := Finset.univ.filter fun x => hammingWeight x = i

/-- Membership in a layer. -/
theorem mem_layer {n i : ℕ} {x : Fin n → Bool} : x ∈ layer n i ↔ hammingWeight x = i := by
  simp [layer]

/-- `a(x)`: the number of ones of `x` inside the support of `b`. -/
def onCount {n : ℕ} (b x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun k => b k = true ∧ x k = true).card

/-- `c(x)`: the number of ones of `x` outside the support of `b`. -/
def offCount {n : ℕ} (b x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun k => b k = false ∧ x k = true).card

/-- The weight of `x` splits as `a(x) + c(x)`. -/
theorem hammingWeight_eq_on_add_off {n : ℕ} (b x : Fin n → Bool) :
    hammingWeight x = onCount b x + offCount b x := by
  unfold hammingWeight onCount offCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases b k <;> simp
  · rw [Finset.disjoint_filter]
    intro k _ h1 h2
    rw [h1.1] at h2
    exact absurd h2.1 (by simp)

/-- `a(x) ≤ |b|`. -/
theorem onCount_le {n : ℕ} (b x : Fin n → Bool) : onCount b x ≤ hammingWeight b :=
  Finset.card_le_card fun k hk => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.1

/-- The number of zero coordinates of `b` is `n - |b|`. -/
theorem card_filter_false_add {n : ℕ} (b : Fin n → Bool) :
    (Finset.univ.filter fun k => b k = false).card + hammingWeight b = n := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun k => b k = true)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have h2 : (Finset.univ.filter fun k => ¬ (b k = true)) = Finset.univ.filter fun k => b k = false := by
    ext k
    simp
  rw [h2] at h
  unfold hammingWeight
  omega

/-- `c(x) ≤ n - |b|`. -/
theorem offCount_add_le {n : ℕ} (b x : Fin n → Bool) : offCount b x + hammingWeight b ≤ n := by
  have h1 : offCount b x ≤ (Finset.univ.filter fun k => b k = false).card :=
    Finset.card_le_card fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.1
  have h2 := card_filter_false_add b
  omega

/-- `x = b` iff `a(x) = |b|` and `c(x) = 0`. -/
theorem eq_iff_counts {n : ℕ} (b x : Fin n → Bool) :
    x = b ↔ onCount b x = hammingWeight b ∧ offCount b x = 0 := by
  constructor
  · rintro rfl
    refine ⟨?_, ?_⟩
    · unfold onCount hammingWeight
      congr 1
      ext k
      simp
    · unfold offCount
      rw [Finset.card_eq_zero]
      ext k
      simp
  · rintro ⟨hon, hoff⟩
    have hsub : (Finset.univ.filter fun k => b k = true ∧ x k = true) =
        Finset.univ.filter fun k => b k = true :=
      Finset.eq_of_subset_of_card_le
        (fun k hk => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact hk.1)
        hon.ge
    have hempty : (Finset.univ.filter fun k => b k = false ∧ x k = true) = ∅ :=
      Finset.card_eq_zero.mp hoff
    funext k
    have h1 : b k = true → x k = true := fun hb => by
      have hk : k ∈ Finset.univ.filter fun k => b k = true := by simp [hb]
      rw [← hsub] at hk
      exact (Finset.mem_filter.mp hk).2.2
    have h2 : ¬ (b k = false ∧ x k = true) := fun h => by
      have hk : k ∈ Finset.univ.filter fun k => b k = false ∧ x k = true := by simp [h]
      rw [hempty] at hk
      exact absurd hk (Finset.notMem_empty k)
    revert h1 h2
    cases b k <;> cases x k <;> simp

/-- The real weight of a cube point is the sum of its bits. -/
theorem hammingWeight_cast {n : ℕ} (x : Fin n → Bool) : (hammingWeight x : ℝ) = ∑ k, bit (x k) := by
  unfold hammingWeight
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  cases x k <;> simp

/-! ## Section 2: Proposition 7, Repaired Upper Bound (`[AGG21-E5]`) -/

/-- The hyperplane `α · a(x) + β · c(x) = γ` with integer weight `α` on the support of `b` and
`β` off the support. -/
def twoWeightHyp {n : ℕ} (b : Fin n → Bool) (α β γ : ℤ) : AffineHyperplane ℝ n :=
  ⟨fun k => if b k = true then (α : ℝ) else (β : ℝ), (γ : ℝ)⟩

/-- Membership in a two-weight hyperplane is the integer equation `α · a(x) + β · c(x) = γ`. -/
theorem twoWeightHyp_containsBool {n : ℕ} (b x : Fin n → Bool) (α β γ : ℤ) :
    (twoWeightHyp b α β γ).containsBool x ↔
      α * (onCount b x : ℤ) + β * (offCount b x : ℤ) = γ := by
  unfold AffineHyperplane.containsBool
  rw [evalBool_eq_sum_bit]
  have hpt : ∀ k, (twoWeightHyp b α β γ).normal k * bit (x k) =
      (α : ℝ) * (if b k = true ∧ x k = true then 1 else 0) +
        (β : ℝ) * (if b k = false ∧ x k = true then 1 else 0) := by
    intro k
    change (if b k = true then (α : ℝ) else (β : ℝ)) * bit (x k) = _
    cases b k <;> cases x k <;> simp
  simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
  change (α : ℝ) * (onCount b x : ℝ) + (β : ℝ) * (offCount b x : ℝ) = (γ : ℝ) ↔ _
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

/-- **Uniqueness of base-`M` digits:** if `a + M c = j + M d` with digits `0 ≤ a, j < M`, then
`a = j` and `c = d`. -/
theorem digit_unique {M a j c d : ℤ} (ha : 0 ≤ a) (haM : a < M) (hj : 0 ≤ j) (hjM : j < M)
    (h : a + M * c = j + M * d) : a = j ∧ c = d := by
  have hM : (0 : ℤ) ≤ M := by omega
  have hcd : c = d := by
    rcases lt_trichotomy c d with hlt | heq | hgt
    · exfalso
      have h1 := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ d - c by omega) hM
      linarith
    · exact heq
    · exfalso
      have h1 := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ c - d by omega) hM
      linarith
  subst hcd
  exact ⟨by linarith, rfl⟩

/-- **Proposition 7, upper bound `i` (repaired, `[AGG21-E5]`).** The `i = |b|` hyperplanes
`a(x) + (i + 1) c(x) = j + (i + 1)(i - j)`, `0 ≤ j < i`, exactly cover the `i`-th layer minus
`b`: a point lies on the `j`-th hyperplane iff `a(x) = j` and `c(x) = i - j`. -/
theorem layer_erase_exactCoverable_weight {n : ℕ} (b : Fin n → Bool) :
    ExactCoverable ((layer n (hammingWeight b)).erase b) (hammingWeight b) := by
  refine ⟨(List.range (hammingWeight b)).map fun j : ℕ =>
    twoWeightHyp b 1 ((hammingWeight b : ℤ) + 1)
      ((j : ℤ) + ((hammingWeight b : ℤ) + 1) * ((hammingWeight b : ℤ) - (j : ℤ))),
    by simp, ?_, fun x => ?_⟩
  · intro H hH
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hH
    rw [List.mem_range] at hj
    have hpos : 0 < (Finset.univ.filter fun k => b k = true).card := by
      change 0 < hammingWeight b
      omega
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hk
    intro h0
    have h1 := congrFun h0 k
    simp [twoWeightHyp, hk.2] at h1
  · simp only [Finset.mem_erase, mem_layer, List.mem_map, List.mem_range, exists_exists_and_eq_and,
      twoWeightHyp_containsBool]
    have hw := hammingWeight_eq_on_add_off b x
    have hle := onCount_le b x
    constructor
    · rintro ⟨hne, hwx⟩
      have hon : onCount b x ≠ hammingWeight b := fun h =>
        hne ((eq_iff_counts b x).mpr ⟨h, by omega⟩)
      refine ⟨onCount b x, by omega, ?_⟩
      have hoff : (offCount b x : ℤ) = (hammingWeight b : ℤ) - (onCount b x : ℤ) := by omega
      rw [hoff]
      ring
    · rintro ⟨j, hj, hEq⟩
      obtain ⟨h1, h2⟩ := digit_unique (M := (hammingWeight b : ℤ) + 1) (a := (onCount b x : ℤ))
        (j := (j : ℤ)) (c := (offCount b x : ℤ)) (d := (hammingWeight b : ℤ) - j)
        (by positivity) (by omega) (by positivity) (by omega) (by linarith)
      have h1' : onCount b x = j := by exact_mod_cast h1
      refine ⟨fun hxb => ?_, by omega⟩
      have h3 := ((eq_iff_counts b x).mp hxb).1
      omega

/-- **Proposition 7, upper bound `n - i` (repaired, `[AGG21-E5]`).** The `n - i` hyperplanes
`c(x) + (n - i + 1) a(x) = j + (n - i + 1)(i - j)`, `1 ≤ j ≤ n - i`, exactly cover the `i`-th
layer minus `b`: a point lies on the `j`-th hyperplane iff `c(x) = j` and `a(x) = i - j`. -/
theorem layer_erase_exactCoverable_coweight {n : ℕ} (b : Fin n → Bool) :
    ExactCoverable ((layer n (hammingWeight b)).erase b) (n - hammingWeight b) := by
  refine ⟨(List.range (n - hammingWeight b)).map fun j : ℕ =>
    twoWeightHyp b ((n : ℤ) - (hammingWeight b : ℤ) + 1) 1
      (((j : ℤ) + 1) + ((n : ℤ) - (hammingWeight b : ℤ) + 1) * ((hammingWeight b : ℤ) - ((j : ℤ) + 1))),
    by simp, ?_, fun x => ?_⟩
  · intro H hH
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hH
    rw [List.mem_range] at hj
    have hpos : 0 < (Finset.univ.filter fun k => b k = false).card := by
      have := card_filter_false_add b
      omega
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hk
    intro h0
    have h1 := congrFun h0 k
    simp [twoWeightHyp, hk.2] at h1
  · simp only [Finset.mem_erase, mem_layer, List.mem_map, List.mem_range, exists_exists_and_eq_and,
      twoWeightHyp_containsBool]
    have hw := hammingWeight_eq_on_add_off b x
    have hle := offCount_add_le b x
    have hle' := offCount_add_le b b
    constructor
    · rintro ⟨hne, hwx⟩
      have hoff : offCount b x ≠ 0 := fun h =>
        hne ((eq_iff_counts b x).mpr ⟨by omega, h⟩)
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hoff
      refine ⟨j, by omega, ?_⟩
      have hon : (onCount b x : ℤ) = (hammingWeight b : ℤ) - ((j : ℤ) + 1) := by omega
      rw [hon, hj]
      push_cast
      ring
    · rintro ⟨j, hj, hEq⟩
      obtain ⟨h1, h2⟩ := digit_unique (M := (n : ℤ) - hammingWeight b + 1)
        (a := (offCount b x : ℤ)) (j := (j : ℤ) + 1) (c := (onCount b x : ℤ))
        (d := (hammingWeight b : ℤ) - ((j : ℤ) + 1))
        (by positivity) (by omega) (by positivity) (by omega) (by linarith)
      have h1' : offCount b x = j + 1 := by exact_mod_cast h1
      refine ⟨fun hxb => ?_, by omega⟩
      have h3 := ((eq_iff_counts b x).mp hxb).2
      omega

/-- **Refutation of the printed cover of Proposition 7 (`[AGG21-E5]`).** For every `b` of
positive weight, the member `j = 0` of the printed family `{x_1 + ⋯ + x_i = j}` (the hyperplane
"`a(x) = 0`") contains the origin, which is not in the `i`-th layer.  Hence the printed family
is not an exact cover of the layer minus `b`. -/
theorem agg21_prop7_printed_cover_fails {n : ℕ} (b : Fin n → Bool) (hb : 0 < hammingWeight b) :
    (twoWeightHyp b 1 0 0).containsBool (fun _ => false) ∧
      (fun _ => false) ∉ (layer n (hammingWeight b)).erase b := by
  refine ⟨?_, fun h => ?_⟩
  · rw [twoWeightHyp_containsBool]
    have h1 : onCount b (fun _ => false) = 0 := by simp [onCount]
    simp [h1]
  · have h2 := (mem_layer.mp (Finset.mem_erase.mp h).2)
    have h3 : hammingWeight (fun _ : Fin n => false) = 0 := by simp [hammingWeight]
    omega

/-! ## Section 3: Proposition 7, Lower Bound via the Embedding `ι` (`[AGG21-P2-1]`) -/

/-- **The affine embedding `ι` of Proposition 7.** Given disjoint injections `p` into the support
of `b` and `q` into its complement, `ι(y)` agrees with `b` except that coordinate `p j` is
`1 - y_j` and coordinate `q j` is `y_j`; thus `ι(0) = b` and `ι` moves along the directions
`e_{q j} - e_{p j}` inside the layer of `b`. -/
noncomputable def layerEmbed {n r : ℕ} (b : Fin n → Bool) (p q : Fin r → Fin n)
    (y : Fin r → Bool) : Fin n → Bool :=
  Function.extend p (fun j => !y j) (Function.extend q y b)

/-- `ι(y)` at a coordinate `p j`. -/
theorem layerEmbed_p {n r : ℕ} {b : Fin n → Bool} {p q : Fin r → Fin n}
    (hp : Function.Injective p) (y : Fin r → Bool) (j : Fin r) :
    layerEmbed b p q y (p j) = !y j :=
  hp.extend_apply _ _ j

/-- The ranges of `p` and `q` are disjoint. -/
theorem not_exists_p_eq_q {n r : ℕ} {b : Fin n → Bool} {p q : Fin r → Fin n}
    (hbp : ∀ j, b (p j) = true) (hbq : ∀ j, b (q j) = false) (j : Fin r) : ¬ ∃ j', p j' = q j := by
  rintro ⟨j', h⟩
  have h1 := hbp j'
  rw [h, hbq] at h1
  exact absurd h1 (by simp)

/-- `ι(y)` at a coordinate `q j`. -/
theorem layerEmbed_q {n r : ℕ} {b : Fin n → Bool} {p q : Fin r → Fin n}
    (hq : Function.Injective q) (hbp : ∀ j, b (p j) = true) (hbq : ∀ j, b (q j) = false)
    (y : Fin r → Bool) (j : Fin r) : layerEmbed b p q y (q j) = y j := by
  unfold layerEmbed
  rw [Function.extend_apply' _ _ _ (not_exists_p_eq_q hbp hbq j), hq.extend_apply]

/-- `ι(y)` at a coordinate outside the ranges of `p` and `q`. -/
theorem layerEmbed_other {n r : ℕ} {b : Fin n → Bool} {p q : Fin r → Fin n} (y : Fin r → Bool)
    {k : Fin n} (hkp : ¬ ∃ j, p j = k) (hkq : ¬ ∃ j, q j = k) : layerEmbed b p q y k = b k := by
  unfold layerEmbed
  rw [Function.extend_apply' _ _ _ hkp, Function.extend_apply' _ _ _ hkq]

/-- **`ι` is affine:** each real coordinate of `ι(y)` is the coordinate of `b` plus the bits `y_j`
with `q j = k` minus the bits `y_j` with `p j = k`. -/
theorem bit_layerEmbed {n r : ℕ} {b : Fin n → Bool} {p q : Fin r → Fin n}
    (hp : Function.Injective p) (hq : Function.Injective q) (hbp : ∀ j, b (p j) = true)
    (hbq : ∀ j, b (q j) = false) (y : Fin r → Bool) (k : Fin n) :
    bit (layerEmbed b p q y k) = bit (b k) + ∑ j, (if q j = k then bit (y j) else 0) -
      ∑ j, (if p j = k then bit (y j) else 0) := by
  by_cases hkp : ∃ j, p j = k
  · obtain ⟨j0, rfl⟩ := hkp
    have h1 : ∑ j, (if q j = p j0 then bit (y j) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => ite_eq_right fun h => not_exists_p_eq_q hbp hbq j ⟨j0, h.symm⟩
    have h2 : ∑ j, (if p j = p j0 then bit (y j) else 0) = bit (y j0) := by
      simp [hp.eq_iff]
    rw [layerEmbed_p hp, hbp, h1, h2, bit_not, bit_true]
    ring
  · by_cases hkq : ∃ j, q j = k
    · obtain ⟨j0, rfl⟩ := hkq
      have h1 : ∑ j, (if q j = q j0 then bit (y j) else 0) = bit (y j0) := by
        simp [hq.eq_iff]
      have h2 : ∑ j, (if p j = q j0 then bit (y j) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hkp ⟨j, h⟩
      rw [layerEmbed_q hq hbp hbq, hbq, h1, h2, bit_false]
      ring
    · have h1 : ∑ j, (if q j = k then bit (y j) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hkq ⟨j, h⟩
      have h2 : ∑ j, (if p j = k then bit (y j) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hkp ⟨j, h⟩
      rw [layerEmbed_other y hkp hkq, h1, h2]
      ring

/-- Exchanging a weighted sum with a reindexing indicator sum. -/
theorem sum_mul_sum_ite {n r : ℕ} (v : Fin n → ℝ) (f : Fin r → ℝ) (q : Fin r → Fin n) :
    ∑ k, v k * ∑ j, (if q j = k then f j else 0) = ∑ j, v (q j) * f j := by
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

/-- The linear part of a hyperplane along `ι`. -/
theorem evalBool_layerEmbed {n r : ℕ} {b : Fin n → Bool} {p q : Fin r → Fin n}
    (hp : Function.Injective p) (hq : Function.Injective q) (hbp : ∀ j, b (p j) = true)
    (hbq : ∀ j, b (q j) = false) (H : AffineHyperplane ℝ n) (y : Fin r → Bool) :
    H.evalBool (layerEmbed b p q y) =
      H.evalBool b + ∑ j, (H.normal (q j) - H.normal (p j)) * bit (y j) := by
  rw [evalBool_eq_sum_bit, evalBool_eq_sum_bit]
  simp only [bit_layerEmbed hp hq hbp hbq, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sum_mul_sum_ite, sub_mul]
  ring

/-- **Pullback of a hyperplane along `ι`.** Its normal vector `(v_{q j} - v_{p j})_j` may be zero
even when `v ≠ 0` (`layerPullback_zero_normal_example`). -/
def layerPullback {n r : ℕ} (b : Fin n → Bool) (p q : Fin r → Fin n) (H : AffineHyperplane ℝ n) :
    AffineHyperplane ℝ r :=
  ⟨fun j => H.normal (q j) - H.normal (p j), H.offset - H.evalBool b⟩

/-- The pullback contains `y` iff the hyperplane contains `ι(y)`. -/
theorem layerPullback_containsBool {n r : ℕ} {b : Fin n → Bool} {p q : Fin r → Fin n}
    (hp : Function.Injective p) (hq : Function.Injective q) (hbp : ∀ j, b (p j) = true)
    (hbq : ∀ j, b (q j) = false) (H : AffineHyperplane ℝ n) (y : Fin r → Bool) :
    (layerPullback b p q H).containsBool y ↔ H.containsBool (layerEmbed b p q y) := by
  unfold AffineHyperplane.containsBool
  rw [evalBool_layerEmbed hp hq hbp hbq, evalBool_eq_sum_bit (layerPullback b p q H)]
  change (∑ j, (H.normal (q j) - H.normal (p j)) * bit (y j)) = H.offset - H.evalBool b ↔ _
  constructor <;> intro h <;> linarith

/-- `ι` stays inside the layer of `b`. -/
theorem hammingWeight_layerEmbed {n r : ℕ} {b : Fin n → Bool} {p q : Fin r → Fin n}
    (hp : Function.Injective p) (hq : Function.Injective q) (hbp : ∀ j, b (p j) = true)
    (hbq : ∀ j, b (q j) = false) (y : Fin r → Bool) :
    hammingWeight (layerEmbed b p q y) = hammingWeight b := by
  have h := evalBool_layerEmbed hp hq hbp hbq (⟨fun _ => 1, 0⟩ : AffineHyperplane ℝ n) y
  rw [evalBool_eq_sum_bit, evalBool_eq_sum_bit] at h
  simp only [one_mul, sub_self, zero_mul, Finset.sum_const_zero, add_zero] at h
  rw [← hammingWeight_cast, ← hammingWeight_cast] at h
  exact_mod_cast h

/-- `ι(y) = b` iff `y` is the origin. -/
theorem layerEmbed_eq_iff {n r : ℕ} {b : Fin n → Bool} {p q : Fin r → Fin n}
    (hp : Function.Injective p) (hq : Function.Injective q) (hbp : ∀ j, b (p j) = true)
    (hbq : ∀ j, b (q j) = false) (y : Fin r → Bool) :
    layerEmbed b p q y = b ↔ y = fun _ => false := by
  constructor
  · intro h
    funext j
    have h1 := congrFun h (p j)
    rw [layerEmbed_p hp, hbp] at h1
    simpa using h1
  · rintro rfl
    funext k
    by_cases hkp : ∃ j, p j = k
    · obtain ⟨j0, rfl⟩ := hkp
      rw [layerEmbed_p hp, hbp]
      rfl
    · by_cases hkq : ∃ j, q j = k
      · obtain ⟨j0, rfl⟩ := hkq
        rw [layerEmbed_q hq hbp hbq, hbq]
      · exact layerEmbed_other _ hkp hkq

/-- **Proposition 7, lower bound.** Every exact cover (zero normals allowed) of the layer of `b`
minus `b` has at least `min{|b|, n - |b|}` hyperplanes: pulling the cover back along `ι` gives an
exact cover of `{0, 1}^r \ {0}`, to which Theorem 4 applies. -/
theorem layer_erase_cover_length_ge {n : ℕ} (b : Fin n → Bool) {C : List (AffineHyperplane ℝ n)}
    (hC : IsExactHyperplaneCover C ((layer n (hammingWeight b)).erase b)) :
    min (hammingWeight b) (n - hammingWeight b) ≤ C.length := by
  have hcp : Fintype.card (Fin (min (hammingWeight b) (n - hammingWeight b))) ≤
      Fintype.card {k : Fin n // b k = true} := by
    rw [Fintype.card_fin, Fintype.card_subtype]
    exact min_le_left _ _
  have hcq : Fintype.card (Fin (min (hammingWeight b) (n - hammingWeight b))) ≤
      Fintype.card {k : Fin n // b k = false} := by
    rw [Fintype.card_fin, Fintype.card_subtype]
    have := card_filter_false_add b
    omega
  obtain ⟨ep⟩ := Function.Embedding.nonempty_of_card_le hcp
  obtain ⟨eq⟩ := Function.Embedding.nonempty_of_card_le hcq
  have hp : Function.Injective fun j => (ep j).1 := fun j j' h => ep.injective (Subtype.ext h)
  have hq : Function.Injective fun j => (eq j).1 := fun j j' h => eq.injective (Subtype.ext h)
  have hbp : ∀ j, b ((fun j => (ep j).1) j) = true := fun j => (ep j).2
  have hbq : ∀ j, b ((fun j => (eq j).1) j) = false := fun j => (eq j).2
  have hcov : IsExactHyperplaneCover
      (C.map (layerPullback b (fun j => (ep j).1) (fun j => (eq j).1)))
      ({fun _ => false} : Finset (Fin (min (hammingWeight b) (n - hammingWeight b)) → Bool))ᶜ := by
    intro y
    simp only [Finset.mem_compl, Finset.mem_singleton, List.mem_map, exists_exists_and_eq_and,
      layerPullback_containsBool hp hq hbp hbq]
    rw [← hC, Finset.mem_erase, mem_layer, hammingWeight_layerEmbed hp hq hbp hbq,
      Ne, layerEmbed_eq_iff hp hq hbp hbq]
    simp
  have h := le_length_of_card_eq_one (by simp) hcov
  simpa using h

/-- **Proposition 7.** Let `B` be the `i`-th layer of `{0, 1}^n` minus one of its points `b`.
Then `ec(B) = min{i, n - i}`. -/
theorem agg21_prop7 {n i : ℕ} (b : Fin n → Bool) (hb : b ∈ layer n i) :
    ec ((layer n i).erase b) = min i (n - i) := by
  have hi : hammingWeight b = i := mem_layer.mp hb
  subst hi
  have h1 := layer_erase_exactCoverable_weight b
  have h2 := layer_erase_exactCoverable_coweight b
  refine le_antisymm (le_min (ec_le h1) (ec_le h2)) (le_ec ⟨_, h1⟩ fun C hC => ?_)
  exact layer_erase_cover_length_ge b hC.2

/-- **Zero-normal pullbacks occur (`[AGG21-P2-1]`).** For `n = 4`, `b = (1, 0, 0, 0)`, `p = 1`,
`q = 4`, the hyperplane `x_1 + x_4 = 2` has nonzero normal but its pullback along `ι` is the
degenerate equation `0 · y_1 = 1`. -/
theorem layerPullback_zero_normal_example :
    ∃ (b : Fin 4 → Bool) (p q : Fin 1 → Fin 4) (H : AffineHyperplane ℝ 4),
      H.normal ≠ 0 ∧ (layerPullback b p q H).normal = 0 ∧ (layerPullback b p q H).offset = 1 := by
  refine ⟨![true, false, false, false], fun _ => 0, fun _ => 3, ⟨![1, 0, 0, 1], 2⟩, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp at this
  · funext j
    simp [layerPullback]
  · simp [layerPullback, AffineHyperplane.evalBool, Fin.sum_univ_four]
    norm_num

/-! ## Section 4: Lemma 8 and Theorem 3 (`[AGG21-E6]`) -/

/-- **Claim `(3)` in the proof of Lemma 8.** If `S ⊆ {0, 1}^(n + 1)` is nonempty and
`n + 1 ≥ 2 ^ (|S| - 1)`, then some coordinate `i` can be deleted without merging points of `S`
and `ec({0, 1}^(n+1) \ S) ≤ 1 + ec({0, 1}^n \ S_{-i})`. -/
theorem agg21_lemma8_claim {n : ℕ} {S : Finset (Fin (n + 1) → Bool)} (hS : S.Nonempty)
    (hn : 2 ^ (S.card - 1) ≤ n + 1) :
    ∃ i, (S.image (delCoord i)).card = S.card ∧ ec Sᶜ ≤ 1 + ec (S.image (delCoord i))ᶜ := by
  obtain ⟨i, hi⟩ := exists_redAt_of_two_pow_le hS hn
  refine ⟨i, hi.card_image, ?_⟩
  have hcov := hi.exactCoverable (exactCoverable_ec (exists_exactCoverable_compl (hS.image _)))
  have := ec_le hcov
  omega

/-- **Lemma 8.** For all `k ≥ 1` and `n + 1 ≥ 2 ^ (k - 1)`, `ec(n + 1, k) ≤ 1 + ec(n, k)`. -/
theorem agg21_lemma8 {n k : ℕ} (hk : 1 ≤ k) (hn : 2 ^ (k - 1) ≤ n + 1) :
    ecK (n + 1) k ≤ 1 + ecK n k := by
  refine ecK_le fun S hS => ?_
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hcard, hle⟩ := agg21_lemma8_claim hne (by rw [hS]; exact hn)
  have h2 := ec_compl_le_ecK (S.image (delCoord i))
  rw [hcard, hS] at h2
  omega

/-- **The guard of Lemma 8 is needed for the deletion claim (`[AGG21-E6]`).** For `k = 3` and
`n = 2 < 2 ^ (k - 1)`, every coordinate deletion merges two points of a `3`-point set. -/
theorem agg21_lemma8_guard_sharp (S : Finset (Fin 2 → Bool)) (i : Fin 2) :
    (S.image (delCoord i)).card ≤ 2 := by
  have h := Finset.card_le_univ (S.image (delCoord i))
  rwa [card_cube] at h

/-- Iterating Lemma 8 from any base dimension `N ≥ 2 ^ (k - 1)`. -/
theorem ecK_le_add_of_le {k N n : ℕ} (hk : 1 ≤ k) (hN : 2 ^ (k - 1) ≤ N) (hn : N ≤ n) :
    ecK n k ≤ (n - N) + ecK N k := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h8 := agg21_lemma8 (n := n) hk (by omega)
    omega

/-- **Theorem 3, upper bound.** For `k ≥ 1` and `n ≥ 2 ^ k`, `ec(n, k) ≤ n - 2 ^ k + ec(2 ^ k, k)`. -/
theorem agg21_theorem3_upper {n k : ℕ} (hk : 1 ≤ k) (hn : 2 ^ k ≤ n) :
    ecK n k ≤ n - 2 ^ k + ecK (2 ^ k) k :=
  ecK_le_add_of_le hk (Nat.pow_le_pow_right (by norm_num) (by omega)) hn

/-- **Theorem 3, sharpened base (`[AGG21-E6]`).** The same argument works from `2 ^ (k - 1)`:
for `k ≥ 1` and `n ≥ 2 ^ (k - 1)`, `ec(n, k) ≤ n - 2 ^ (k - 1) + ec(2 ^ (k - 1), k)`. -/
theorem agg21_theorem3_upper_sharp {n k : ℕ} (hk : 1 ≤ k) (hn : 2 ^ (k - 1) ≤ n) :
    ecK n k ≤ n - 2 ^ (k - 1) + ecK (2 ^ (k - 1)) k :=
  ecK_le_add_of_le hk le_rfl hn

/-- **Theorem 3, lower bound for each set.** Every nonempty `S ⊆ {0, 1}^n` satisfies
`ec({0, 1}^n \ S) ≥ n - ⌊log₂ |S|⌋`. -/
theorem agg21_theorem3_lower_set {n : ℕ} {S : Finset (Fin n → Bool)} (hS : S.Nonempty) :
    n ≤ ec Sᶜ + Nat.log 2 S.card := by
  obtain ⟨C, hlen, hP⟩ := exactCoverable_ec (exists_exactCoverable_compl hS)
  have h := two_pow_sub_le_card hS hP.2
  have hlog : n - C.length ≤ Nat.log 2 S.card := Nat.le_log_of_pow_le (by norm_num) h
  omega

/-- **Theorem 3, lower bound.** If `1 ≤ k ≤ 2 ^ n`, then `ec(n, k) ≥ n - ⌊log₂ k⌋`. -/
theorem agg21_theorem3_lower {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ 2 ^ n) :
    n ≤ ecK n k + Nat.log 2 k := by
  obtain ⟨S, hS⟩ := exists_card_eq hkn
  have h1 := agg21_theorem3_lower_set (S := S) (Finset.card_pos.mp (by omega))
  have h2 := ec_compl_le_ecK S
  rw [hS] at h1 h2
  omega

/-- **Theorem 3.** For any positive integer `k` and `n ≥ 2 ^ k`,
`n - log₂ k ≤ ec(n, k) ≤ n - 2 ^ k + ec(2 ^ k, k)` (with `⌊log₂ k⌋` in the lower bound, which is
at least as strong). -/
theorem agg21_theorem3 {n k : ℕ} (hk : 1 ≤ k) (hn : 2 ^ k ≤ n) :
    n - Nat.log 2 k ≤ ecK n k ∧ ecK n k ≤ n - 2 ^ k + ecK (2 ^ k) k := by
  have hkn : k ≤ 2 ^ n := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  have h := agg21_theorem3_lower hk hkn
  exact ⟨by omega, agg21_theorem3_upper hk hn⟩

/-- **Theorem 3, lower bound with the real logarithm.** If `1 ≤ k ≤ 2 ^ n`, then
`n - log₂ k ≤ ec(n, k)` as real numbers. -/
theorem agg21_theorem3_lower_real {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ 2 ^ n) :
    (n : ℝ) - Real.logb 2 k ≤ (ecK n k : ℝ) := by
  have h := agg21_theorem3_lower hk hkn
  have h1 : (n : ℝ) ≤ (ecK n k : ℝ) + (Nat.log 2 k : ℝ) := by exact_mod_cast h
  have h2 : (Nat.log 2 k : ℝ) ≤ Real.logb 2 k := Real.natLog_le_logb k 2
  linarith

/-! ## Section 5: The Values of `ec(n, k)` for `k ≤ 4` (Section 4 of the Paper) -/

/-- `ec(n, 1) = n` (Alon–Füredi). -/
theorem ecK_one (n : ℕ) : ecK n 1 = n := by
  refine le_antisymm (ecK_le fun S hS => ?_) ?_
  · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hS
    exact (ec_compl_singleton s).le
  · have h := ec_compl_le_ecK ({fun _ => false} : Finset (Fin n → Bool))
    rw [ec_compl_singleton, Finset.card_singleton] at h
    exact h

/-- `ec(n, 2) = n - 1`. -/
theorem ecK_two (n : ℕ) : ecK n 2 = n - 1 := by
  refine le_antisymm (ecK_le fun S hS => (agg21_lemma5 S (Or.inl hS)).le) ?_
  by_cases h : 2 ≤ 2 ^ n
  · obtain ⟨S, hS⟩ := exists_card_eq h
    have h1 := ec_compl_le_ecK S
    rw [agg21_lemma5 S (Or.inl hS), hS] at h1
    exact h1
  · have hn : n - 1 = 0 := by
      by_contra hn
      have h2 : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [hn]
    exact Nat.zero_le _

/-- `ec(n, 3) = n - 1`. -/
theorem ecK_three (n : ℕ) : ecK n 3 = n - 1 := by
  refine le_antisymm (ecK_le fun S hS => (agg21_lemma5 S (Or.inr hS)).le) ?_
  by_cases h : 3 ≤ 2 ^ n
  · obtain ⟨S, hS⟩ := exists_card_eq h
    have h1 := ec_compl_le_ecK S
    rw [agg21_lemma5 S (Or.inr hS), hS] at h1
    exact h1
  · have hn : n - 1 = 0 := by
      by_contra hn
      have h2 : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [hn]
    exact Nat.zero_le _

/-- `ec(n, 4) ≤ n - 1`. -/
theorem ecK_four_le (n : ℕ) : ecK n 4 ≤ n - 1 :=
  ecK_le fun S hS => ec_le (small_miss_upper S (by omega) (by omega))

/-- For `n ≥ 3` some four-point set has a three-point section: the origin and three unit
vectors, with the hyperplane `x_1 + ⋯ + x_n = 1`. -/
theorem exists_four_with_section {n : ℕ} (hn : 3 ≤ n) :
    ∃ S : Finset (Fin n → Bool), S.card = 4 ∧ HasThreeSection S := by
  have hne : ∀ a : Fin n, (fun j : Fin n => decide (j = a)) ≠ fun _ => false := by
    intro a h
    have h1 := congrFun h a
    simp at h1
  have hinj : ∀ a b : Fin n, a ≠ b →
      (fun j : Fin n => decide (j = a)) ≠ fun j => decide (j = b) := by
    intro a b hab h
    have h1 := congrFun h a
    simp [hab] at h1
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have hsec : ∀ a : Fin n, (mismatchHyp (fun _ : Fin n => false) (fun _ => 1) 1).containsBool
      (fun j => decide (j = a)) := by
    intro a
    rw [mismatchHyp_containsBool]
    simp
  refine ⟨{fun _ => false, fun j => decide (j = (⟨0, by omega⟩ : Fin n)),
    fun j => decide (j = (⟨1, by omega⟩ : Fin n)), fun j => decide (j = (⟨2, by omega⟩ : Fin n))},
    ?_, mismatchHyp (fun _ => false) (fun _ => 1) 1, fun _ => false, by simp, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · rw [Finset.mem_singleton]
      exact hinj _ _ h12
    · rw [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hinj _ _ h01 h
      · exact hinj _ _ h02 h
    · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      · exact hne _ h.symm
      · exact hne _ h.symm
      · exact hne _ h.symm
  · rw [mismatchHyp_containsBool]
    simp
  · intro t ht hne'
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with h | h | h | h
    · exact absurd h hne'
    · rw [h]
      exact hsec _
    · rw [h]
      exact hsec _
    · rw [h]
      exact hsec _

/-- `ec(n, 4) = n - 1` for `n ≥ 3`. -/
theorem ecK_four {n : ℕ} (hn : 3 ≤ n) : ecK n 4 = n - 1 := by
  refine le_antisymm (ecK_four_le n) ?_
  obtain ⟨S, hS, h3⟩ := exists_four_with_section hn
  have h1 := ec_compl_le_ecK S
  rw [(agg21_lemma6 S hS).1 h3, hS] at h1
  exact h1

/-- `ec(2, 4) = 0`: the only four-point subset of `{0, 1}^2` is the whole square. -/
theorem ecK_two_four : ecK 2 4 = 0 := by
  refine Nat.le_zero.mp (ecK_le fun S hS => ?_)
  have hS' : S = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hS, card_cube]
    norm_num
  rw [hS', Finset.compl_univ]
  exact ec_le exactCoverable_empty

/-- **Section 4, first remark:** `ec(n, k) ≤ n` for `k = 1, 2, 3, 4`. -/
theorem ecK_le_self {n k : ℕ} (hk : 1 ≤ k) (hk4 : k ≤ 4) : ecK n k ≤ n := by
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact (ecK_one n).le
  · rw [ecK_two]
    exact Nat.sub_le n 1
  · rw [ecK_three]
    exact Nat.sub_le n 1
  · exact (ecK_four_le n).trans (Nat.sub_le n 1)

end PNP.AGG21DimensionReductionAndLayerTheorem
