/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Woelfel (`2005`) Universal Hashing & Multiplicative Image-Spread Core

This module formalizes the universal-hashing foundation of Philipp Woelfel, *"New Bounds on the
OBDD-Size of Integer Multiplication via Universal Hashing"* (*ECCC TR00-046*, 2000; *STACS 2001*,
LNCS 2010, `doi:10.1007/3-540-44693-1_49`; *Journal of Computer and System Sciences*
71(4):520–534, 2005, `doi:10.1016/j.jcss.2005.05.004`), completely self-contained and without
external black boxes.

## Main Components

1. **Universal Hash Families (`Definition 3`):**
   - `deltaHash`, `deltaSet`, `deltaFamily`, and the denominator-free universality predicate
     `IsUniversalFamily` (`|R| * δ_ℋ(x, x') ≤ |ℋ|` for all distinct `x, x'`).
2. **Multiplicative Hash Family `h^k_{a,b}` (`Theorem 3`, Zero-Black-Box Modular Proof):**
   - `mulHash n k a b x := ((a * x + b) % 2 ^ n) / 2 ^ (n - k)` over odd multipliers
     `a = 2 * j + 1 < 2 ^ n` and additive shifts `0 ≤ b < 2 ^ (n - k)`.
   - Exact collision counting (`mulHash_collision_count_eq_zero_of_ge`,
     `mulHash_collision_count_eq_of_lt`): for distinct `x, x' < 2 ^ n` with `2`-adic valuation `t`
     of `|x - x'|`, the exact collision count across the `2 ^ (2 * n - k - 1)` pairs `(a, b)` is
     `0` when `n - k ≤ t` and `2 ^ (2 * n - 2 * k - 1) = |ℋ| / 2 ^ k` when `t < n - k`.
   - `woelfel05_theorem3_mulHash_universal`: `mulHashFamily n k` is a universal hash family from
     `Fin (2 ^ n)` to `Fin (2 ^ k)` for every `1 ≤ k ≤ n`.
   - `woelfel05_e0_no_add_not_universal`: explicit refutation (`n = 4, k = 2, x = 1, x' = 3`)
     showing that omitting the additive term `+ b` (`h^k_{a,0}`) breaks universality (`4/8 > 1/4`).
3. **Universal-Hash Image Spread (`Lemma 1`):**
   - Pure-`Nat` Cauchy–Schwarz + probabilistic-method proof (`woelfel05_lemma1_nat`) and rational
     form (`woelfel05_lemma1_rat`): if `|M| = |N| > 2 * (|R| - 1) * ε / (1 - ε)`, there exists
     `h ∈ ℋ` with `|h(M)| > ε * |R|` and `|h(N)| > ε * |R|`.
4. **Additive-Free Spread `f^k_a(x) = ((a * x) mod 2 ^ n) / 2 ^ (n - k)` (Repaired `Lemma 2`):**
   - `woelfel05_e1_even_z_refutation`: explicit refutation (`n = 6, k = 2, τ = 4, a = 1, x = 63,
     x' = 48`) of the paper's even-`z` case-split for `τ ≥ 2 ^ (n - k - 2)`.
   - `woelfel05_lemma2_nat` and `woelfel05_lemma2_rat`: unified odd-`z` repair valid uniformly for
     all `0 ≤ τ < 2 ^ (n - k - 1)` and all `1 ≤ k < n` (`n - k ≥ 1`), showing that there exists an
     odd `a < 2 ^ n` with `|f^k_a(M)| > (2 * ε - 1) * 2 ^ k` and `|f^k_a(N)| > (2 * ε - 1) * 2 ^ k`.
-/

set_option autoImplicit false

namespace PNP.Woelfel05UniversalHashSpreadCore

open scoped BigOperators

/-! ## Section 1: Universal Hash Families (`Definition 3`) -/

/-- Pairwise collision indicator `δ_h(x, x')` (`1` if `x ≠ x'` and `h x = h x'`, else `0`). -/
def deltaHash {U R : Type*} [DecidableEq U] [DecidableEq R] (h : U → R) (x x' : U) : Nat :=
  if x ≠ x' ∧ h x = h x' then 1 else 0

/-- Sum of collision indicators `δ_h(A, B) = ∑_{x ∈ A} ∑_{y ∈ B} δ_h(x, y)`. -/
def deltaSet {U R : Type*} [DecidableEq U] [DecidableEq R]
    (h : U → R) (A B : Finset U) : Nat :=
  ∑ x ∈ A, ∑ y ∈ B, deltaHash h x y

/-- Family collision count `δ_ℋ(x, x') = ∑_{i ∈ H} δ_{eval i}(x, x')`. -/
def deltaFamily {ι U R : Type*} [DecidableEq U] [DecidableEq R]
    (H : Finset ι) (eval : ι → U → R) (x x' : U) : Nat :=
  ∑ i ∈ H, deltaHash (eval i) x x'

/-- **Definition 3 (Universal Hash Family):** a nonempty finite family `H` of hash functions
`U → R` is universal iff `|R| * δ_ℋ(x, x') ≤ |H|` for all distinct `x, x' : U`. -/
def IsUniversalFamily {ι U R : Type*} [DecidableEq U] [DecidableEq R] [Fintype R]
    (H : Finset ι) (eval : ι → U → R) : Prop :=
  H.Nonempty ∧ ∀ x x' : U, x ≠ x' → Fintype.card R * deltaFamily H eval x x' ≤ H.card

/-- Symmetry of `deltaHash`. -/
theorem deltaHash_comm {U R : Type*} [DecidableEq U] [DecidableEq R]
    (h : U → R) (x x' : U) : deltaHash h x x' = deltaHash h x' x := by
  unfold deltaHash
  by_cases hne : x = x'
  · subst hne; simp
  · have hne' : x' ≠ x := Ne.symm hne
    by_cases heq : h x = h x'
    · simp [hne, hne', heq]
    · have heq' : h x' ≠ h x := Ne.symm heq
      simp [hne, hne', heq, heq']

/-- Self-collision `deltaHash h x x` is `0`. -/
@[simp] theorem deltaHash_self {U R : Type*} [DecidableEq U] [DecidableEq R]
    (h : U → R) (x : U) : deltaHash h x x = 0 := by
  simp [deltaHash]

/-- Symmetry of `deltaFamily`. -/
theorem deltaFamily_comm {ι U R : Type*} [DecidableEq U] [DecidableEq R]
    (H : Finset ι) (eval : ι → U → R) (x x' : U) :
    deltaFamily H eval x x' = deltaFamily H eval x' x := by
  unfold deltaFamily
  refine Finset.sum_congr rfl fun i _ => deltaHash_comm (eval i) x x'

/-- Number of ordered distinct pairs in `M` is `M.card * (M.card - 1)`. -/
theorem sum_ne_card_eq {U : Type*} [DecidableEq U] (M : Finset U) :
    ∑ x ∈ M, ∑ y ∈ M, (if x ≠ y then (1 : Nat) else 0) = M.card * (M.card - 1) := by
  have hinner : ∀ x ∈ M, (∑ y ∈ M, if x ≠ y then (1 : Nat) else 0) = M.card - 1 := by
    intro x hx
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : M.filter (fun y => x ≠ y) = M.erase x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase, ne_comm]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [hfilt, Finset.card_erase_of_mem hx]
  calc ∑ x ∈ M, ∑ y ∈ M, (if x ≠ y then (1 : Nat) else 0)
      = ∑ _x ∈ M, (M.card - 1) := Finset.sum_congr rfl hinner
    _ = M.card * (M.card - 1) := by simp

/-- Exact fiber decomposition: `deltaSet h M M + M.card = ∑ y ∈ M.image h, |h⁻¹(y) ∩ M| ^ 2`. -/
theorem deltaSet_add_card_eq_sum_fiber_sq {U R : Type*} [DecidableEq U] [DecidableEq R]
    (h : U → R) (M : Finset U) :
    deltaSet h M M + M.card =
      ∑ y ∈ M.image h, (M.filter (fun x => h x = y)).card ^ 2 := by
  have h1 : deltaSet h M M + M.card =
      ∑ x ∈ M, ∑ x' ∈ M, (if h x = h x' then (1 : Nat) else 0) := by
    have hstep : ∀ x ∈ M,
        (∑ x' ∈ M, deltaHash h x x') + 1 =
          ∑ x' ∈ M, (if h x = h x' then (1 : Nat) else 0) := by
      intro x hx
      have hdiag : (∑ x' ∈ M, (if x = x' then (1 : Nat) else 0)) = 1 := by
        simp [Finset.sum_ite_eq, hx]
      conv_lhs => rw [← hdiag]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x' _ => ?_
      unfold deltaHash
      by_cases hxx' : x = x'
      · subst hxx'; simp
      · by_cases heq : h x = h x' <;> simp [hxx', heq]
    calc deltaSet h M M + M.card
        = (∑ x ∈ M, ∑ x' ∈ M, deltaHash h x x') + ∑ _x ∈ M, (1 : Nat) := by simp [deltaSet]
      _ = ∑ x ∈ M, ((∑ x' ∈ M, deltaHash h x x') + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ x ∈ M, ∑ x' ∈ M, (if h x = h x' then (1 : Nat) else 0) :=
          Finset.sum_congr rfl hstep
  rw [h1]
  have h2 : ∀ y ∈ M.image h,
      (M.filter (fun x => h x = y)).card ^ 2 =
        ∑ x ∈ M.filter (fun x => h x = y), ∑ x' ∈ M, (if h x = h x' then (1 : Nat) else 0) := by
    intro y _
    have hrow : ∀ x ∈ M.filter (fun x => h x = y),
        (∑ x' ∈ M, (if h x = h x' then (1 : Nat) else 0)) =
          (M.filter (fun x' => h x' = y)).card := by
      intro x hx
      have hxy : h x = y := (Finset.mem_filter.mp hx).2
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext x'
      simp [hxy, eq_comm]
    calc (M.filter (fun x => h x = y)).card ^ 2
        = (M.filter (fun x => h x = y)).card * (M.filter (fun x => h x = y)).card := sq _
      _ = ∑ _x ∈ M.filter (fun x => h x = y), (M.filter (fun x' => h x' = y)).card := by simp
      _ = ∑ x ∈ M.filter (fun x => h x = y), ∑ x' ∈ M, (if h x = h x' then (1 : Nat) else 0) :=
          (Finset.sum_congr rfl hrow).symm
  rw [Finset.sum_congr rfl h2]
  exact (Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem h hx) _).symm

/-- Elementary pure-`Nat` Cauchy–Schwarz inequality on finite sums:
`(∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2`. -/
theorem nat_sq_sum_le_card_mul_sum_sq {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → Nat) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hcross : 2 * f a * ∑ i ∈ t, f i ≤ t.card * f a ^ 2 + ∑ i ∈ t, f i ^ 2 := by
      have hterm : ∀ i ∈ t, 2 * f a * f i ≤ f a ^ 2 + f i ^ 2 := by
        intro i _
        zify
        nlinarith [sq_nonneg ((f a : Int) - (f i : Int))]
      calc 2 * f a * ∑ i ∈ t, f i
          = ∑ i ∈ t, 2 * f a * f i := Finset.mul_sum _ _ _
        _ ≤ ∑ i ∈ t, (f a ^ 2 + f i ^ 2) := Finset.sum_le_sum hterm
        _ = (∑ _i ∈ t, f a ^ 2) + ∑ i ∈ t, f i ^ 2 := Finset.sum_add_distrib
        _ = t.card * f a ^ 2 + ∑ i ∈ t, f i ^ 2 := by simp
    nlinarith

/-- Pure-`Nat` Cauchy–Schwarz bound on fiber sizes: `M.card ^ 2 ≤ (M.image h).card * (δ_h(M,M) + |M|)`. -/
theorem card_sq_le_image_card_mul_deltaSet_add {U R : Type*} [DecidableEq U] [DecidableEq R]
    (h : U → R) (M : Finset U) :
    M.card ^ 2 ≤ (M.image h).card * (deltaSet h M M + M.card) := by
  rw [deltaSet_add_card_eq_sum_fiber_sq]
  have hpart : ∑ y ∈ M.image h, (M.filter (fun x => h x = y)).card = M.card := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := M) (t := M.image h) (g := h)
      (fun x hx => Finset.mem_image_of_mem h hx) (fun _ => (1 : Nat))
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using hfib
  rw [← hpart]
  exact nat_sq_sum_le_card_mul_sum_sq (M.image h) (fun y => (M.filter (fun x => h x = y)).card)

/-! ## Section 2: Universal-Hash Image Spread (`Lemma 1`) -/

/-- Averaging upper bound: for a universal family `H` and equal-sized sets `M, N`, there exists
`h₀ ∈ H` with `|R| * (δ_{h₀}(M, M) + δ_{h₀}(N, N)) ≤ 2 * |M| * (|M| - 1)`. -/
theorem exists_low_collision_hash {ι U R : Type*} [DecidableEq U] [DecidableEq R] [Fintype R]
    {H : Finset ι} {eval : ι → U → R} (huniv : IsUniversalFamily H eval)
    {M N : Finset U} (hMN : M.card = N.card) :
    ∃ i₀ ∈ H, Fintype.card R * (deltaSet (eval i₀) M M + deltaSet (eval i₀) N N) ≤
      2 * M.card * (M.card - 1) := by
  have hsum_set : ∀ A : Finset U,
      Fintype.card R * (∑ i ∈ H, deltaSet (eval i) A A) ≤ H.card * (A.card * (A.card - 1)) := by
    intro A
    have hswap : ∑ i ∈ H, deltaSet (eval i) A A =
        ∑ x ∈ A, ∑ y ∈ A, deltaFamily H eval x y := by
      unfold deltaSet deltaFamily
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    rw [hswap, Finset.mul_sum]
    calc ∑ x ∈ A, Fintype.card R * ∑ y ∈ A, deltaFamily H eval x y
        = ∑ x ∈ A, ∑ y ∈ A, Fintype.card R * deltaFamily H eval x y := by
          refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      _ ≤ ∑ x ∈ A, ∑ y ∈ A, (if x ≠ y then H.card else 0) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          by_cases hxy : x = y
          · subst hxy; simp [deltaFamily]
          · simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte]
            exact huniv.2 x y hxy
      _ = H.card * (A.card * (A.card - 1)) := by
          rw [← sum_ne_card_eq A, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  have htot : Fintype.card R * ∑ i ∈ H, (deltaSet (eval i) M M + deltaSet (eval i) N N) ≤
      H.card * (2 * M.card * (M.card - 1)) := by
    rw [Finset.sum_add_distrib, Nat.mul_add]
    have hM := hsum_set M
    have hN := hsum_set N
    rw [hMN] at hM
    have hsum : H.card * (N.card * (N.card - 1)) + H.card * (N.card * (N.card - 1)) =
        H.card * (2 * N.card * (N.card - 1)) := by ring
    rw [hMN]
    omega
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image H
    (fun i => deltaSet (eval i) M M + deltaSet (eval i) N N) huniv.1
  refine ⟨i₀, hi₀, ?_⟩
  have hle_sum : H.card * (deltaSet (eval i₀) M M + deltaSet (eval i₀) N N) ≤
      ∑ i ∈ H, (deltaSet (eval i) M M + deltaSet (eval i) N N) := by
    calc H.card * (deltaSet (eval i₀) M M + deltaSet (eval i₀) N N)
        = ∑ _i ∈ H, (deltaSet (eval i₀) M M + deltaSet (eval i₀) N N) := by simp
      _ ≤ ∑ i ∈ H, (deltaSet (eval i) M M + deltaSet (eval i) N N) :=
          Finset.sum_le_sum fun i hi => hmin i hi
  have hHpos : 0 < H.card := Finset.card_pos.mpr huniv.1
  have hmul : H.card * (Fintype.card R * (deltaSet (eval i₀) M M + deltaSet (eval i₀) N N)) ≤
      H.card * (2 * M.card * (M.card - 1)) := by
    calc H.card * (Fintype.card R * (deltaSet (eval i₀) M M + deltaSet (eval i₀) N N))
        = Fintype.card R * (H.card * (deltaSet (eval i₀) M M + deltaSet (eval i₀) N N)) := by ring
      _ ≤ Fintype.card R * ∑ i ∈ H, (deltaSet (eval i) M M + deltaSet (eval i) N N) :=
          Nat.mul_le_mul_left _ hle_sum
      _ ≤ H.card * (2 * M.card * (M.card - 1)) := htot
  exact Nat.le_of_mul_le_mul_left hmul hHpos

/-- **Woelfel (`2005`) `Lemma 1` (Denominator-Free `Nat` Form):**
Let `H` be a universal hash family `U → R` (`|R| ≥ 1`) and `0 ≤ eNum < eDen`. If `M, N ⊆ U`
satisfy `|M| = |N|` and `(eDen - eNum) * |M| > 2 * (|R| - 1) * eNum`, then there exists `i₀ ∈ H`
such that `eDen * |(eval i₀)(M)| > eNum * |R|` and `eDen * |(eval i₀)(N)| > eNum * |R|`. -/
theorem woelfel05_lemma1_nat {ι U R : Type*} [DecidableEq U] [DecidableEq R] [Fintype R]
    {H : Finset ι} {eval : ι → U → R} (huniv : IsUniversalFamily H eval)
    (hR : 1 ≤ Fintype.card R) {M N : Finset U} (hMN : M.card = N.card)
    {eNum eDen : Nat} (he : eNum < eDen)
    (hsize : 2 * (Fintype.card R - 1) * eNum < (eDen - eNum) * M.card) :
    ∃ i₀ ∈ H, eNum * Fintype.card R < eDen * (M.image (eval i₀)).card ∧
      eNum * Fintype.card R < eDen * (N.image (eval i₀)).card := by
  have hm_pos : 0 < M.card := by
    by_contra hm0
    have hm' : M.card = 0 := by omega
    rw [hm', Nat.mul_zero] at hsize
    omega
  obtain ⟨i₀, hi₀, hcoll⟩ := exists_low_collision_hash huniv hMN
  refine ⟨i₀, hi₀, ?_, ?_⟩
  · by_contra hle
    have hM_le : eDen * (M.image (eval i₀)).card ≤ eNum * Fintype.card R := by omega
    have hcsM := card_sq_le_image_card_mul_deltaSet_add (eval i₀) M
    have hcsN := card_sq_le_image_card_mul_deltaSet_add (eval i₀) N
    have hN_le : (N.image (eval i₀)).card ≤ Fintype.card R := Finset.card_le_univ _
    have h1 : eDen * M.card ^ 2 ≤
        eNum * Fintype.card R * (deltaSet (eval i₀) M M + M.card) := by
      calc eDen * M.card ^ 2
          ≤ eDen * ((M.image (eval i₀)).card * (deltaSet (eval i₀) M M + M.card)) :=
            Nat.mul_le_mul_left eDen hcsM
        _ = (eDen * (M.image (eval i₀)).card) * (deltaSet (eval i₀) M M + M.card) := by ring
        _ ≤ (eNum * Fintype.card R) * (deltaSet (eval i₀) M M + M.card) :=
            Nat.mul_le_mul_right _ hM_le
    have h2 : eNum * M.card ^ 2 ≤
        eNum * Fintype.card R * (deltaSet (eval i₀) N N + M.card) := by
      rw [hMN]
      calc eNum * N.card ^ 2
          ≤ eNum * ((N.image (eval i₀)).card * (deltaSet (eval i₀) N N + N.card)) :=
            Nat.mul_le_mul_left eNum hcsN
        _ = eNum * (N.image (eval i₀)).card * (deltaSet (eval i₀) N N + N.card) := by ring
        _ ≤ eNum * Fintype.card R * (deltaSet (eval i₀) N N + N.card) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left eNum hN_le)
    have hadd : (eDen + eNum) * M.card ^ 2 ≤
        eNum * (Fintype.card R * (deltaSet (eval i₀) M M + deltaSet (eval i₀) N N)) +
          2 * eNum * Fintype.card R * M.card := by
      have hsum := Nat.add_le_add h1 h2
      have hL : eDen * M.card ^ 2 + eNum * M.card ^ 2 = (eDen + eNum) * M.card ^ 2 := by ring
      have hR' : eNum * Fintype.card R * (deltaSet (eval i₀) M M + M.card) +
          eNum * Fintype.card R * (deltaSet (eval i₀) N N + M.card) =
          eNum * (Fintype.card R * (deltaSet (eval i₀) M M + deltaSet (eval i₀) N N)) +
            2 * eNum * Fintype.card R * M.card := by ring
      linarith
    have hbound : (eDen + eNum) * M.card ^ 2 ≤
        eNum * (2 * M.card * (M.card - 1)) + 2 * eNum * Fintype.card R * M.card :=
      le_trans hadd (Nat.add_le_add_right (Nat.mul_le_mul_left eNum hcoll) _)
    have hsub : 2 * M.card * (M.card - 1) + 2 * Fintype.card R * M.card =
        2 * M.card * (M.card + (Fintype.card R - 1)) := by
      have h1' : M.card = (M.card - 1) + 1 := by omega
      have h2' : Fintype.card R = (Fintype.card R - 1) + 1 := by omega
      zify [hm_pos, hR] at *
      ring
    have hmul : M.card * ((eDen + eNum) * M.card) ≤
        M.card * (2 * eNum * M.card + 2 * (Fintype.card R - 1) * eNum) := by
      have hL : M.card * ((eDen + eNum) * M.card) = (eDen + eNum) * M.card ^ 2 := by ring
      have hR' : M.card * (2 * eNum * M.card + 2 * (Fintype.card R - 1) * eNum) =
          eNum * (2 * M.card * (M.card - 1)) + 2 * eNum * Fintype.card R * M.card := by
        have : eNum * (2 * M.card * (M.card - 1) + 2 * Fintype.card R * M.card) =
            eNum * (2 * M.card * (M.card + (Fintype.card R - 1))) := congrArg (eNum * ·) hsub
        linarith
      linarith
    have hcancel := Nat.le_of_mul_le_mul_left hmul hm_pos
    have : (eDen - eNum) * M.card ≤ 2 * (Fintype.card R - 1) * eNum := by
      have hdiff : (eDen - eNum) * M.card + 2 * eNum * M.card = (eDen + eNum) * M.card := by
        have he' : eDen - eNum + eNum = eDen := Nat.sub_add_cancel (Nat.le_of_lt he)
        calc (eDen - eNum) * M.card + 2 * eNum * M.card
            = ((eDen - eNum) + eNum + eNum) * M.card := by ring
          _ = (eDen + eNum) * M.card := by rw [he']
      omega
    omega
  · by_contra hle
    have hN_le : eDen * (N.image (eval i₀)).card ≤ eNum * Fintype.card R := by omega
    have hcsM := card_sq_le_image_card_mul_deltaSet_add (eval i₀) M
    have hcsN := card_sq_le_image_card_mul_deltaSet_add (eval i₀) N
    have hM_le : (M.image (eval i₀)).card ≤ Fintype.card R := Finset.card_le_univ _
    have h1 : eDen * M.card ^ 2 ≤
        eNum * Fintype.card R * (deltaSet (eval i₀) N N + M.card) := by
      rw [hMN]
      calc eDen * N.card ^ 2
          ≤ eDen * ((N.image (eval i₀)).card * (deltaSet (eval i₀) N N + N.card)) :=
            Nat.mul_le_mul_left eDen hcsN
        _ = (eDen * (N.image (eval i₀)).card) * (deltaSet (eval i₀) N N + N.card) := by ring
        _ ≤ (eNum * Fintype.card R) * (deltaSet (eval i₀) N N + N.card) :=
            Nat.mul_le_mul_right _ hN_le
    have h2 : eNum * M.card ^ 2 ≤
        eNum * Fintype.card R * (deltaSet (eval i₀) M M + M.card) := by
      calc eNum * M.card ^ 2
          ≤ eNum * ((M.image (eval i₀)).card * (deltaSet (eval i₀) M M + M.card)) :=
            Nat.mul_le_mul_left eNum hcsM
        _ = eNum * (M.image (eval i₀)).card * (deltaSet (eval i₀) M M + M.card) := by ring
        _ ≤ eNum * Fintype.card R * (deltaSet (eval i₀) M M + M.card) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left eNum hM_le)
    have hadd : (eDen + eNum) * M.card ^ 2 ≤
        eNum * (Fintype.card R * (deltaSet (eval i₀) M M + deltaSet (eval i₀) N N)) +
          2 * eNum * Fintype.card R * M.card := by
      have hsum := Nat.add_le_add h1 h2
      have hL : eDen * M.card ^ 2 + eNum * M.card ^ 2 = (eDen + eNum) * M.card ^ 2 := by ring
      have hR' : eNum * Fintype.card R * (deltaSet (eval i₀) N N + M.card) +
          eNum * Fintype.card R * (deltaSet (eval i₀) M M + M.card) =
          eNum * (Fintype.card R * (deltaSet (eval i₀) M M + deltaSet (eval i₀) N N)) +
            2 * eNum * Fintype.card R * M.card := by ring
      linarith
    have hbound : (eDen + eNum) * M.card ^ 2 ≤
        eNum * (2 * M.card * (M.card - 1)) + 2 * eNum * Fintype.card R * M.card :=
      le_trans hadd (Nat.add_le_add_right (Nat.mul_le_mul_left eNum hcoll) _)
    have hsub : 2 * M.card * (M.card - 1) + 2 * Fintype.card R * M.card =
        2 * M.card * (M.card + (Fintype.card R - 1)) := by
      zify [hm_pos, hR] at *
      ring
    have hmul : M.card * ((eDen + eNum) * M.card) ≤
        M.card * (2 * eNum * M.card + 2 * (Fintype.card R - 1) * eNum) := by
      have hL : M.card * ((eDen + eNum) * M.card) = (eDen + eNum) * M.card ^ 2 := by ring
      have hR' : M.card * (2 * eNum * M.card + 2 * (Fintype.card R - 1) * eNum) =
          eNum * (2 * M.card * (M.card - 1)) + 2 * eNum * Fintype.card R * M.card := by
        have : eNum * (2 * M.card * (M.card - 1) + 2 * Fintype.card R * M.card) =
            eNum * (2 * M.card * (M.card + (Fintype.card R - 1))) := congrArg (eNum * ·) hsub
        linarith
      linarith
    have hcancel := Nat.le_of_mul_le_mul_left hmul hm_pos
    have : (eDen - eNum) * M.card ≤ 2 * (Fintype.card R - 1) * eNum := by
      have hdiff : (eDen - eNum) * M.card + 2 * eNum * M.card = (eDen + eNum) * M.card := by
        have he' : eDen - eNum + eNum = eDen := Nat.sub_add_cancel (Nat.le_of_lt he)
        calc (eDen - eNum) * M.card + 2 * eNum * M.card
            = ((eDen - eNum) + eNum + eNum) * M.card := by ring
          _ = (eDen + eNum) * M.card := by rw [he']
      omega
    omega

/-- **Woelfel (`2005`) `Lemma 1` (Exact Rational Form):**
For any universal hash family `H` (`|R| ≥ 1`) and rational `0 ≤ ε < 1`, if `|M| = |N|` and
`|M| > 2 * (|R| - 1) * ε / (1 - ε)`, then there exists `i₀ ∈ H` such that
`|(eval i₀)(M)| > ε * |R|` and `|(eval i₀)(N)| > ε * |R|`. -/
theorem woelfel05_lemma1_rat {ι U R : Type*} [DecidableEq U] [DecidableEq R] [Fintype R]
    {H : Finset ι} {eval : ι → U → R} (huniv : IsUniversalFamily H eval)
    (hR : 1 ≤ Fintype.card R) {M N : Finset U} (hMN : M.card = N.card)
    {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hsize : 2 * ((Fintype.card R : ℚ) - 1) * ε / (1 - ε) < (M.card : ℚ)) :
    ∃ i₀ ∈ H, ε * (Fintype.card R : ℚ) < ((M.image (eval i₀)).card : ℚ) ∧
      ε * (Fintype.card R : ℚ) < ((N.image (eval i₀)).card : ℚ) := by
  have hnum_nn : 0 ≤ ε.num := Rat.num_nonneg.mpr hε0
  set p : Nat := ε.num.toNat
  set q : Nat := ε.den
  have hq_pos : 0 < q := ε.pos
  have hp_cast : (p : Int) = ε.num := Int.toNat_of_nonneg hnum_nn
  have hε_eq : ε = (p : ℚ) / (q : ℚ) := by
    have h := (Rat.num_div_den ε).symm
    have hnum : (ε.num : ℚ) = (p : ℚ) := by exact_mod_cast hp_cast.symm
    rw [h, hnum]
  have hpq : p < q := by
    have hq_pos_q : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq_pos
    rw [hε_eq, div_lt_one hq_pos_q] at hε1
    exact Nat.cast_lt.mp hε1
  have hnat_size : 2 * (Fintype.card R - 1) * p < (q - p) * M.card := by
    have hq_pos_q : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq_pos
    have h1m : (0 : ℚ) < 1 - ε := by linarith
    have hmul := (div_lt_iff₀ h1m).mp hsize
    rw [hε_eq] at hmul
    have hmulq : (2 * ((Fintype.card R : ℚ) - 1) * ((p : ℚ) / (q : ℚ))) * (q : ℚ) <
        ((M.card : ℚ) * (1 - (p : ℚ) / (q : ℚ))) * (q : ℚ) :=
      mul_lt_mul_of_pos_right hmul hq_pos_q
    have hL : (2 * ((Fintype.card R : ℚ) - 1) * ((p : ℚ) / (q : ℚ))) * (q : ℚ) =
        ((2 * (Fintype.card R - 1) * p : Nat) : ℚ) := by
      have hne : (q : ℚ) ≠ 0 := ne_of_gt hq_pos_q
      have hR' : ((Fintype.card R - 1 : Nat) : ℚ) = (Fintype.card R : ℚ) - 1 :=
        Nat.cast_sub hR
      rw [Nat.cast_mul, Nat.cast_mul, hR']
      field_simp [hne]
      ring
    have hR' : ((M.card : ℚ) * (1 - (p : ℚ) / (q : ℚ))) * (q : ℚ) =
        (((q - p) * M.card : Nat) : ℚ) := by
      have hne : (q : ℚ) ≠ 0 := ne_of_gt hq_pos_q
      have hqp : ((q - p : Nat) : ℚ) = (q : ℚ) - (p : ℚ) := Nat.cast_sub (Nat.le_of_lt hpq)
      rw [Nat.cast_mul, hqp]
      field_simp [hne]
    rw [hL, hR'] at hmulq
    exact Nat.cast_lt.mp hmulq
  obtain ⟨i₀, hi₀, hM', hN'⟩ := woelfel05_lemma1_nat huniv hR hMN hpq hnat_size
  refine ⟨i₀, hi₀, ?_, ?_⟩
  · have hq_pos_q : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq_pos
    rw [hε_eq, div_mul_eq_mul_div, div_lt_iff₀ hq_pos_q]
    have hcast : ((p * Fintype.card R : Nat) : ℚ) < ((q * (M.image (eval i₀)).card : Nat) : ℚ) :=
      Nat.cast_lt.mpr hM'
    push_cast at hcast
    linarith
  · have hq_pos_q : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq_pos
    rw [hε_eq, div_mul_eq_mul_div, div_lt_iff₀ hq_pos_q]
    have hcast : ((p * Fintype.card R : Nat) : ℚ) < ((q * (N.image (eval i₀)).card : Nat) : ℚ) :=
      Nat.cast_lt.mpr hN'
    push_cast at hcast
    linarith

/-! ## Section 3: Multiplicative Universal Hash Family `h^k_{a,b}` (`Theorem 3`, 0-BB) -/

/-- Multiplicative hash function `h^k_{a,b}(x) = ((a * x + b) mod 2 ^ n) div 2 ^ (n - k)`. -/
def mulHash (n k a b x : Nat) : Nat :=
  ((a * x + b) % 2 ^ n) / 2 ^ (n - k)

/-- Additive-free multiplicative hash function `f^k_a(x) = h^k_{a,0}(x) = ((a * x) mod 2^n) / 2^(n-k)`. -/
def mulHashNoAdd (n k a x : Nat) : Nat :=
  mulHash n k a 0 x

/-- `mulHash n k a b x < 2 ^ k` whenever `k ≤ n`. -/
theorem mulHash_lt {n k : Nat} (hk : k ≤ n) (a b x : Nat) :
    mulHash n k a b x < 2 ^ k := by
  unfold mulHash
  rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))]
  have hpow : 2 ^ k * 2 ^ (n - k) = 2 ^ n := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  rw [hpow]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))

/-- Typed multiplicative hash map `Fin (2 ^ n) → Fin (2 ^ k)` indexed by
`(j, b) : Fin (2 ^ (n - 1)) × Fin (2 ^ (n - k))`, with odd multiplier `a = 2 * j + 1`. -/
def mulHashFin (n k : Nat) (hk : k ≤ n)
    (p : Fin (2 ^ (n - 1)) × Fin (2 ^ (n - k))) (x : Fin (2 ^ n)) : Fin (2 ^ k) :=
  ⟨mulHash n k (2 * p.1.val + 1) p.2.val x.val, mulHash_lt hk _ _ _⟩

/-- Exact characterization of when `h^k_{a,b}(x) = h^k_{a,b}(x')` in terms of
`w = (a * x' + b) % 2 ^ (n - k)` and `δ = (a * Δ) % 2 ^ n` (for `x = x' + Δ`). -/
theorem mulHash_eq_iff_delta {n k : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (a b x' Δ : Nat) (hb : b < 2 ^ (n - k)) :
    let δ := (a * Δ) % 2 ^ n
    let w := (a * x' + b) % 2 ^ (n - k)
    mulHash n k a b (x' + Δ) = mulHash n k a b x' ↔
      (δ < 2 ^ (n - k) ∧ w + δ < 2 ^ (n - k)) ∨
      (2 ^ n - 2 ^ (n - k) < δ ∧ 2 ^ n - δ ≤ w) := by
  set s := n - k
  set S := 2 ^ s
  set N := 2 ^ n
  set K := 2 ^ k
  have hS_pos : 0 < S := Nat.pow_pos (by decide : 0 < 2)
  have hK_pos : 0 < K := Nat.pow_pos (by decide : 0 < 2)
  have hK_ge2 : 2 ≤ K := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
    simpa [K] using this
  have hKS : K * S = N := by
    change 2 ^ k * 2 ^ (n - k) = 2 ^ n
    rw [← Nat.pow_add, Nat.add_sub_of_le hkn]
  have hS_le_N : S ≤ N := by
    rw [← hKS]
    exact Nat.le_mul_of_pos_left S hK_pos
  set δ := (a * Δ) % N
  set U := (a * x' + b) % N
  set B := U / S
  set w := U % S
  have hU_lt : U < N := Nat.mod_lt _ (by omega)
  have hδ_lt : δ < N := Nat.mod_lt _ (by omega)
  have hB_lt : B < K := by
    rw [Nat.div_lt_iff_lt_mul hS_pos, hKS]; exact hU_lt
  have hw_lt : w < S := Nat.mod_lt _ hS_pos
  have hw_eq : w = (a * x' + b) % S := by
    change ((a * x' + b) % N) % S = (a * x' + b) % S
    have hdiv : S ∣ N := ⟨K, by rw [Nat.mul_comm, hKS]⟩
    exact Nat.mod_mod_of_dvd _ hdiv
  have hU_decomp : U = B * S + w := by
    have h := (Nat.div_add_mod U S).symm
    rw [Nat.mul_comm] at h
    exact h
  set q := δ / S
  set r := δ % S
  have hq_lt : q < K := by
    rw [Nat.div_lt_iff_lt_mul hS_pos, hKS]; exact hδ_lt
  have hr_lt : r < S := Nat.mod_lt _ hS_pos
  have hδ_decomp : δ = q * S + r := by
    have h := (Nat.div_add_mod δ S).symm
    rw [Nat.mul_comm] at h
    exact h
  have hV_eq : (a * (x' + Δ) + b) % N = (U + δ) % N := by
    have hlin : a * (x' + Δ) + b = (a * x' + b) + a * Δ := by ring
    rw [hlin, Nat.add_mod]
  have hmul_rhs : mulHash n k a b x' = B := rfl
  have hmul_lhs : mulHash n k a b (x' + Δ) = ((U + δ) % N) / S := by
    unfold mulHash
    change ((a * (x' + Δ) + b) % N) / S = ((U + δ) % N) / S
    rw [hV_eq]
  change mulHash n k a b (x' + Δ) = mulHash n k a b x' ↔
    (δ < S ∧ (a * x' + b) % S + δ < S) ∨ (N - S < δ ∧ N - δ ≤ (a * x' + b) % S)
  rw [← hw_eq, hmul_lhs, hmul_rhs]
  have hmod_div : ∀ m : Nat, (m % N) / S = (m / S) % K := by
    intro m
    have h1 : m = (m / N) * N + m % N := by linarith [Nat.div_add_mod m N]
    have h2 : m / S = (m / N) * K + (m % N) / S := by
      have : (m / N) * N = (m / N) * K * S := by rw [← hKS]; ring
      conv_lhs => rw [h1, this, Nat.add_comm]
      rw [Nat.add_mul_div_right _ _ hS_pos, Nat.add_comm]
    rw [h2, Nat.mul_add_mod_self_right]
    have hltK : (m % N) / S < K := by
      rw [Nat.div_lt_iff_lt_mul hS_pos, hKS]
      exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    rw [Nat.mod_eq_of_lt hltK]
  rw [hmod_div]
  have hdiv_sum : (U + δ) / S = B + q + (w + r) / S := by
    have : U + δ = (B + q) * S + (w + r) := by linarith [hU_decomp, hδ_decomp]
    rw [this, Nat.add_comm, Nat.add_mul_div_right _ _ hS_pos, Nat.add_comm]
  rw [hdiv_sum]
  by_cases hwr : w + r < S
  · have hcarry : (w + r) / S = 0 := Nat.div_eq_of_lt hwr
    rw [hcarry, Nat.add_zero]
    have hBq_iff : (B + q) % K = B ↔ q = 0 := by
      constructor
      · intro heq
        by_cases hBq : B + q < K
        · rw [Nat.mod_eq_of_lt hBq] at heq; omega
        · have hBq2 : B + q < 2 * K := by omega
          have hmod : (B + q) % K = B + q - K := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at heq; omega
      · intro hq0; rw [hq0, Nat.add_zero, Nat.mod_eq_of_lt hB_lt]
    rw [hBq_iff]
    constructor
    · intro hq0
      left
      have hδr : δ = r := by rw [hq0] at hδ_decomp; linarith
      exact ⟨by omega, by omega⟩
    · rintro (⟨hδS, _⟩ | ⟨hδhi, hNδw⟩)
      · exact Nat.div_eq_of_lt hδS
      · exfalso
        have h1 : (K - 1) * S = N - S := by
          rw [Nat.sub_mul, Nat.one_mul, hKS]
        have hq_eq : q = K - 1 := by
          have h2 : (K - 1) * S ≤ δ := by omega
          have : K - 1 ≤ q := (Nat.le_div_iff_mul_le hS_pos).mpr h2
          omega
        have hr_eq : r = δ - (N - S) := by
          rw [hq_eq, h1] at hδ_decomp
          omega
        omega
  · have hcarry : (w + r) / S = 1 := by
      have hsub : w + r = S + (w + r - S) := by omega
      rw [hsub, Nat.add_div_left _ hS_pos, Nat.div_eq_of_lt (by omega)]
    rw [hcarry]
    have hBq1_iff : (B + q + 1) % K = B ↔ q = K - 1 := by
      constructor
      · intro heq
        by_cases h1 : B + q + 1 < K
        · rw [Nat.mod_eq_of_lt h1] at heq; exfalso; linarith
        · by_cases h2 : B + q + 1 < 2 * K
          · have hmod : (B + q + 1) % K = B + q + 1 - K := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hmod] at heq; omega
          · omega
      · intro hqK
        have hsum : B + q + 1 = K + B := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hB_lt]
    rw [hBq1_iff]
    constructor
    · intro hqK
      right
      have h1 : (K - 1) * S = N - S := by rw [Nat.sub_mul, Nat.one_mul, hKS]
      have hr_pos : 0 < r := by omega
      have hδ_eq : δ = (N - S) + r := by rw [hqK, h1] at hδ_decomp; omega
      exact ⟨by omega, by omega⟩
    · rintro (⟨hδS, hwδ⟩ | ⟨hδhi, _⟩)
      · exfalso
        have hq0 : q = 0 := Nat.div_eq_of_lt hδS
        have hδr : δ = r := by rw [hq0] at hδ_decomp; linarith
        omega
      · have h1 : (K - 1) * S = N - S := by rw [Nat.sub_mul, Nat.one_mul, hKS]
        have hle' : (K - 1) * S ≤ δ := by rw [h1]; exact Nat.le_of_lt hδhi
        have : K - 1 ≤ q := (Nat.le_div_iff_mul_le hS_pos).mpr hle'
        omega

/-- Exact count of `b : Fin (2 ^ (n - k))` colliding on `(x' + Δ, x')` for a fixed multiplier `a`. -/
theorem card_colliding_b {n k : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) (a x' Δ : Nat) :
    let S := 2 ^ (n - k)
    let N := 2 ^ n
    let δ := (a * Δ) % N
    (Finset.univ.filter (fun b : Fin S =>
      mulHash n k a b.val (x' + Δ) = mulHash n k a b.val x')).card =
      if δ < S then S - δ
      else if N - S < δ then δ - (N - S)
      else 0 := by
  set s := n - k
  set S := 2 ^ s
  set N := 2 ^ n
  set δ := (a * Δ) % N
  have hS_pos : 0 < S := Nat.pow_pos (by decide : 0 < 2)
  have hK_ge2 : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
    simpa using this
  have h2S_le_N : 2 * S ≤ N := by
    have hKS : 2 ^ k * S = N := by
      change 2 ^ k * 2 ^ (n - k) = 2 ^ n
      rw [← Nat.pow_add, Nat.add_sub_of_le hkn]
    calc 2 * S ≤ 2 ^ k * S := Nat.mul_le_mul_right S hK_ge2
      _ = N := hKS
  -- Bijection `b ↦ (a * x' + b) % S` on `Fin S`.
  let shift : Fin S → Fin S := fun b => ⟨(a * x' + b.val) % S, Nat.mod_lt _ hS_pos⟩
  have hshift_bij : Function.Bijective shift := by
    refine (Fintype.bijective_iff_injective_and_card shift).mpr ⟨?_, rfl⟩
    intro b₁ b₂ heq
    have hmod : (a * x' + b₁.val) % S = (a * x' + b₂.val) % S := congrArg Fin.val heq
    have hax : (a * x' + (S - (a * x') % S)) % S = 0 := by
      have hlt := Nat.mod_lt (a * x') hS_pos
      by_cases hz : (a * x') % S = 0
      · rw [Nat.add_mod, hz, Nat.sub_zero, Nat.mod_self]; simp
      · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : S - (a * x') % S < S)]
        have : (a * x') % S + (S - (a * x') % S) = S := by omega
        rw [this, Nat.mod_self]
    have h1 : b₁.val = ((a * x' + b₁.val) + (S - (a * x') % S)) % S := by
      calc b₁.val = (0 + b₁.val) % S := by rw [Nat.zero_add, Nat.mod_eq_of_lt b₁.isLt]
        _ = (((a * x' + (S - (a * x') % S)) % S) + b₁.val) % S := by rw [hax]
        _ = (a * x' + (S - (a * x') % S) + b₁.val) % S := by rw [Nat.mod_add_mod]
        _ = ((a * x' + b₁.val) + (S - (a * x') % S)) % S := by ring_nf
    have h2 : b₂.val = ((a * x' + b₂.val) + (S - (a * x') % S)) % S := by
      calc b₂.val = (0 + b₂.val) % S := by rw [Nat.zero_add, Nat.mod_eq_of_lt b₂.isLt]
        _ = (((a * x' + (S - (a * x') % S)) % S) + b₂.val) % S := by rw [hax]
        _ = (a * x' + (S - (a * x') % S) + b₂.val) % S := by rw [Nat.mod_add_mod]
        _ = ((a * x' + b₂.val) + (S - (a * x') % S)) % S := by ring_nf
    apply Fin.ext
    rw [h1, h2, Nat.add_mod, hmod, ← Nat.add_mod]
  let P : Fin S → Prop := fun w =>
    (δ < S ∧ w.val + δ < S) ∨ (N - S < δ ∧ N - δ ≤ w.val)
  have hcard_eq :
      (Finset.univ.filter (fun b : Fin S =>
        mulHash n k a b.val (x' + Δ) = mulHash n k a b.val x')).card =
      (Finset.univ.filter P).card := by
    refine Finset.card_bij (fun b _ => shift b) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact (mulHash_eq_iff_delta hk1 hkn a b.val x' Δ b.isLt).mp hb
    · intro b₁ _ b₂ _ heq; exact hshift_bij.1 heq
    · intro w hw
      obtain ⟨b, rfl⟩ := hshift_bij.2 w
      refine ⟨b, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact (mulHash_eq_iff_delta hk1 hkn a b.val x' Δ b.isLt).mpr hw
  change (Finset.univ.filter (fun b : Fin S =>
      mulHash n k a b.val (x' + Δ) = mulHash n k a b.val x')).card =
    if δ < S then S - δ else if N - S < δ then δ - (N - S) else 0
  rw [hcard_eq]
  have hδ_lt : δ < N := Nat.mod_lt _ (by omega)
  split_ifs with h1 h2
  · have hfilt : Finset.univ.filter P =
        Finset.univ.filter (fun w : Fin S => w.val < S - δ) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
      omega
    rw [hfilt]
    have hbij : (Finset.univ.filter (fun w : Fin S => w.val < S - δ)).card =
        (Finset.range (S - δ)).card := by
      refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
      · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact Finset.mem_range.mpr hw
      · intro w₁ _ w₂ _ h; exact Fin.ext h
      · intro m hm
        have hm' := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, by simp [hm'], rfl⟩
    rw [hbij, Finset.card_range]
  · have hfilt : Finset.univ.filter P =
        Finset.univ.filter (fun w : Fin S => N - δ ≤ w.val) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
      omega
    rw [hfilt]
    have hbij : (Finset.univ.filter (fun w : Fin S => N - δ ≤ w.val)).card =
        (Finset.range (δ - (N - S))).card := by
      refine Finset.card_bij (fun w _ => w.val - (N - δ)) ?_ ?_ ?_
      · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact Finset.mem_range.mpr (by omega)
      · intro w₁ hw₁ w₂ hw₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
        exact Fin.ext (by omega)
      · intro m hm
        have hm' := Finset.mem_range.mp hm
        exact ⟨⟨(N - δ) + m, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
          by dsimp only; omega⟩
    rw [hbij, Finset.card_range]
  · have hfilt : Finset.univ.filter P = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, P]
      omega
    rw [hfilt, Finset.card_empty]

/-- Factoring any nonzero `Δ : Nat` as `2 ^ t * u` with `u` odd. -/
theorem exists_two_pow_mul_odd {Δ : Nat} (hΔ : 0 < Δ) :
    ∃ t u : Nat, u % 2 = 1 ∧ Δ = 2 ^ t * u := by
  induction Δ using Nat.strong_induction_on with
  | h d ih =>
    by_cases hodd : d % 2 = 1
    · exact ⟨0, d, hodd, by simp⟩
    · have heven : d % 2 = 0 := by omega
      have hhalf_pos : 0 < d / 2 := by omega
      have hhalf_lt : d / 2 < d := by omega
      obtain ⟨t, u, hu, hdecomp⟩ := ih (d / 2) hhalf_lt hhalf_pos
      refine ⟨t + 1, u, hu, ?_⟩
      calc d = 2 * (d / 2) := by omega
        _ = 2 * (2 ^ t * u) := by rw [hdecomp]
        _ = 2 ^ (t + 1) * u := by rw [pow_succ]; ring

/-- Multiplying by an odd integer `u` induces a bijection on odd residues modulo `2 ^ r`. -/
theorem mul_odd_bijective_on_odds (r : Nat) (hr : 1 ≤ r) {u : Nat} (hu : u % 2 = 1) :
    Function.Bijective (fun j : Fin (2 ^ (r - 1)) =>
      (⟨(((2 * j.val + 1) * u) % 2 ^ r) / 2, by
        have hlt := Nat.mod_lt ((2 * j.val + 1) * u) (Nat.pow_pos (by decide : 0 < 2) (n := r))
        have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
          cases r with
          | zero => omega
          | succ r' => simp [pow_succ, Nat.mul_comm]
        omega⟩ : Fin (2 ^ (r - 1)))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro j₁ j₂ heq
  have hdiv : (((2 * j₁.val + 1) * u) % 2 ^ r) / 2 = (((2 * j₂.val + 1) * u) % 2 ^ r) / 2 :=
    congrArg Fin.val heq
  have hodd1 : (((2 * j₁.val + 1) * u) % 2 ^ r) % 2 = 1 := by
    have hdvd : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod, hu]
    omega
  have hodd2 : (((2 * j₂.val + 1) * u) % 2 ^ r) % 2 = 1 := by
    have hdvd : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod, hu]
    omega
  have hmod : ((2 * j₁.val + 1) * u) % 2 ^ r = ((2 * j₂.val + 1) * u) % 2 ^ r := by omega
  have hcop : Nat.Coprime u (2 ^ r) := by
    have h2 : Nat.Coprime u 2 := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm, Nat.gcd_rec, hu]
      decide
    exact h2.pow_right r
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    cases r with
    | zero => omega
    | succ r' => simp [pow_succ, Nat.mul_comm]
  have hcongr : (2 * j₁.val + 1) * u ≡ (2 * j₂.val + 1) * u [MOD 2 ^ r] := hmod
  have hcancel : (2 * j₁.val + 1) ≡ (2 * j₂.val + 1) [MOD 2 ^ r] :=
    Nat.ModEq.cancel_right_of_coprime hcop.symm hcongr
  have hlt1 : 2 * j₁.val + 1 < 2 ^ r := by omega
  have hlt2 : 2 * j₂.val + 1 < 2 ^ r := by omega
  have heq' : 2 * j₁.val + 1 = 2 * j₂.val + 1 := by
    have h1 := Nat.mod_eq_of_lt hlt1
    have h2 := Nat.mod_eq_of_lt hlt2
    change (2 * j₁.val + 1) % 2 ^ r = (2 * j₂.val + 1) % 2 ^ r at hcancel
    omega
  exact Fin.ext (by omega)

/-- Sum of the first `M` odd numbers equals `M ^ 2`. -/
theorem sum_range_odd_eq_sq (M : Nat) :
    ∑ j ∈ Finset.range M, (2 * j + 1) = M ^ 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Weight function `bCollWeight n k δ` counting `b < 2 ^ (n - k)` causing a collision at `δ < 2 ^ n`. -/
def bCollWeight (n k δ : Nat) : Nat :=
  if δ < 2 ^ (n - k) then 2 ^ (n - k) - δ
  else if 2 ^ n - 2 ^ (n - k) < δ then δ - (2 ^ n - 2 ^ (n - k))
  else 0

/-- Exact collision sum over all odd `a = 2 * j + 1 < 2 ^ n` for `Δ = 2 ^ t * u < 2 ^ n` (`u` odd):
equals `0` when `n - k ≤ t`, and `2 ^ (2 * n - 2 * k - 1)` when `t < n - k`. -/
theorem sum_bCollWeight_odd_mul {n k t u : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ht : t < n) (hu : u % 2 = 1) :
    ∑ j : Fin (2 ^ (n - 1)), bCollWeight n k (((2 * j.val + 1) * (2 ^ t * u)) % 2 ^ n) =
      if n - k ≤ t then 0 else 2 ^ (2 * n - 2 * k - 1) := by
  set r := n - t
  have hr1 : 1 ≤ r := by omega
  have hnt : t + r = n := by omega
  have hN_split : 2 ^ n = 2 ^ t * 2 ^ r := by rw [← Nat.pow_add, hnt]
  have hmod_shift : ∀ a : Nat, (a * (2 ^ t * u)) % 2 ^ n = 2 ^ t * ((a * u) % 2 ^ r) := by
    intro a
    calc (a * (2 ^ t * u)) % 2 ^ n
        = (2 ^ t * (a * u)) % (2 ^ t * 2 ^ r) := by rw [hN_split]; ring_nf
      _ = 2 ^ t * ((a * u) % 2 ^ r) := Nat.mul_mod_mul_left _ _ _
  simp_rw [hmod_shift]
  -- Every `j : Fin (2 ^ (n - 1))` splits as `j = q * 2 ^ (r - 1) + j₀`, and `((2j+1) * u) % 2^r`
  -- depends only on `j₀`!
  have hpow_n1 : 2 ^ (n - 1) = 2 ^ t * 2 ^ (r - 1) := by
    rw [← Nat.pow_add]
    congr 1; omega
  have hpow_r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    have hr_eq : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr_eq, pow_succ, Nat.mul_comm]
  have hreduce :
      ∑ j : Fin (2 ^ (n - 1)), bCollWeight n k (2 ^ t * (((2 * j.val + 1) * u) % 2 ^ r)) =
        2 ^ t * ∑ j₀ : Fin (2 ^ (r - 1)),
          bCollWeight n k (2 ^ t * (((2 * j₀.val + 1) * u) % 2 ^ r)) := by
    let e : Fin (2 ^ t) × Fin (2 ^ (r - 1)) ≃ Fin (2 ^ (n - 1)) :=
      { toFun := fun p => ⟨p.1.val * 2 ^ (r - 1) + p.2.val, by
          have h1 := p.1.isLt; have h2 := p.2.isLt
          have hpos : 0 < 2 ^ (r - 1) := Nat.pow_pos (by decide)
          have hle : p.1.val * 2 ^ (r - 1) + p.2.val < (p.1.val + 1) * 2 ^ (r - 1) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hle2 : (p.1.val + 1) * 2 ^ (r - 1) ≤ 2 ^ t * 2 ^ (r - 1) :=
            Nat.mul_le_mul_right _ h1
          omega⟩
        invFun := fun j =>
          (⟨j.val / 2 ^ (r - 1), by
              rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← hpow_n1]; exact j.isLt⟩,
           ⟨j.val % 2 ^ (r - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)
        left_inv := fun ⟨q, j₀⟩ => by
          apply Prod.ext <;> apply Fin.ext
          · dsimp only
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
                Nat.div_eq_of_lt j₀.isLt, Nat.zero_add]
          · dsimp only
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j₀.isLt]
        right_inv := fun j => by
          apply Fin.ext; dsimp only
          linarith [Nat.div_add_mod j.val (2 ^ (r - 1))] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hinner : ∀ q : Fin (2 ^ t),
        ∑ j₀ : Fin (2 ^ (r - 1)),
          bCollWeight n k (2 ^ t * (((2 * (e (q, j₀)).val + 1) * u) % 2 ^ r)) =
        ∑ j₀ : Fin (2 ^ (r - 1)),
          bCollWeight n k (2 ^ t * (((2 * j₀.val + 1) * u) % 2 ^ r)) := by
      intro q
      refine Finset.sum_congr rfl fun j₀ _ => ?_
      congr 2
      have hmul : (2 * (q.val * 2 ^ (r - 1) + j₀.val) + 1) * u =
          q.val * u * 2 ^ r + (2 * j₀.val + 1) * u := by
        rw [hpow_r]; ring
      change ((2 * (q.val * 2 ^ (r - 1) + j₀.val) + 1) * u) % 2 ^ r =
        ((2 * j₀.val + 1) * u) % 2 ^ r
      rw [hmul, Nat.mul_add_mod_self_right]
    simp_rw [hinner]
    simp [Finset.sum_const, Finset.card_univ]
  rw [hreduce]
  -- Reindex `j₀ ↦ ((2 * j₀ + 1) * u % 2^r) / 2` via `mul_odd_bijective_on_odds`.
  let φ := fun j₀ : Fin (2 ^ (r - 1)) =>
    (⟨(((2 * j₀.val + 1) * u) % 2 ^ r) / 2, by
      have hlt := Nat.mod_lt ((2 * j₀.val + 1) * u) (Nat.pow_pos (by decide : 0 < 2) (n := r))
      omega⟩ : Fin (2 ^ (r - 1)))
  have hφ_bij := mul_odd_bijective_on_odds r hr1 hu
  have hval_eq : ∀ j₀ : Fin (2 ^ (r - 1)),
      ((2 * j₀.val + 1) * u) % 2 ^ r = 2 * (φ j₀).val + 1 := by
    intro j₀
    have hodd : (((2 * j₀.val + 1) * u) % 2 ^ r) % 2 = 1 := by
      have hdvd : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
      rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod, hu]
      omega
    have := Nat.div_add_mod (((2 * j₀.val + 1) * u) % 2 ^ r) 2
    change (((2 * j₀.val + 1) * u) % 2 ^ r) = 2 * ((((2 * j₀.val + 1) * u) % 2 ^ r) / 2) + 1
    omega
  have hreindex :
      ∑ j₀ : Fin (2 ^ (r - 1)), bCollWeight n k (2 ^ t * (((2 * j₀.val + 1) * u) % 2 ^ r)) =
        ∑ y : Fin (2 ^ (r - 1)), bCollWeight n k (2 ^ t * (2 * y.val + 1)) := by
    simp_rw [hval_eq]
    exact Fintype.sum_bijective φ hφ_bij _ _ (fun _ => rfl)
  rw [hreindex]
  split_ifs with hge
  · -- Case `n - k ≤ t`: every odd multiple of `2^t` satisfies `2^(n-k) ≤ δ ≤ 2^n - 2^(n-k)`.
    have hzero : ∀ y : Fin (2 ^ (r - 1)), bCollWeight n k (2 ^ t * (2 * y.val + 1)) = 0 := by
      intro y
      have hS_le_t : 2 ^ (n - k) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) hge
      have hlo : 2 ^ (n - k) ≤ 2 ^ t * (2 * y.val + 1) :=
        le_trans hS_le_t (Nat.le_mul_of_pos_right _ (by omega))
      have hhi : 2 ^ t * (2 * y.val + 1) + 2 ^ (n - k) ≤ 2 ^ n := by
        have hy_le : 2 * y.val + 1 + 1 ≤ 2 ^ r := by omega
        calc 2 ^ t * (2 * y.val + 1) + 2 ^ (n - k)
            ≤ 2 ^ t * (2 * y.val + 1) + 2 ^ t := Nat.add_le_add_left hS_le_t _
          _ = 2 ^ t * (2 * y.val + 1 + 1) := by ring
          _ ≤ 2 ^ t * 2 ^ r := Nat.mul_le_mul_left _ hy_le
          _ = 2 ^ n := hN_split.symm
      unfold bCollWeight
      split_ifs <;> omega
    simp [hzero]
  · -- Case `t < n - k`: let `m = n - k - t ≥ 1`.
    set m := n - k - t
    have hm1 : 1 ≤ m := by omega
    have hmr : m < r := by omega
    have hpow_nk : 2 ^ (n - k) = 2 ^ t * 2 ^ m := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpow_m : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, pow_succ, Nat.mul_comm]
    have hlow_lt : 2 ^ (m - 1) ≤ 2 ^ (r - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2low_le : 2 * 2 ^ (m - 1) ≤ 2 ^ (r - 1) := by
      have : 2 ^ m ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    -- Rewrite the sum over `Fin (2^(r-1))` into `Finset.range (2^(r-1))`.
    rw [Fin.sum_univ_eq_sum_range (fun y => bCollWeight n k (2 ^ t * (2 * y + 1)))]
    -- Only `y < 2^(m-1)` (low band) and `y ≥ 2^(r-1) - 2^(m-1)` (high band) are nonzero!
    set L := 2 ^ (m - 1)
    set R := 2 ^ (r - 1)
    have hsplit1 : Finset.range R = Finset.range L ∪ (Finset.Ico L (R - L) ∪ Finset.Ico (R - L) R) := by
      ext y; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj1 : Disjoint (Finset.range L) (Finset.Ico L (R - L) ∪ Finset.Ico (R - L) R) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hy1 hy2
      omega
    have hdisj2 : Disjoint (Finset.Ico L (R - L)) (Finset.Ico (R - L) R) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_Ico] at hy1 hy2
      omega
    rw [hsplit1, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have hmid_zero : ∑ y ∈ Finset.Ico L (R - L), bCollWeight n k (2 ^ t * (2 * y + 1)) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      simp only [Finset.mem_Ico] at hy
      unfold bCollWeight
      have h1 : 2 ^ (n - k) ≤ 2 ^ t * (2 * y + 1) := by
        rw [hpow_nk, hpow_m]
        exact Nat.mul_le_mul_left _ (by omega)
      have h2 : 2 ^ t * (2 * y + 1) ≤ 2 ^ n - 2 ^ (n - k) := by
        have hsub : 2 ^ n - 2 ^ (n - k) = 2 ^ t * (2 ^ r - 2 ^ m) := by
          rw [hN_split, hpow_nk, ← Nat.mul_sub]
        rw [hsub]
        exact Nat.mul_le_mul_left _ (by omega)
      split_ifs <;> omega
    rw [hmid_zero, Nat.zero_add]
    have hlow_eq : ∑ y ∈ Finset.range L, bCollWeight n k (2 ^ t * (2 * y + 1)) =
        ∑ y ∈ Finset.range L, (2 ^ (n - k) - 2 ^ t * (2 * y + 1)) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' := Finset.mem_range.mp hy
      unfold bCollWeight
      have hlt : 2 ^ t * (2 * y + 1) < 2 ^ (n - k) := by
        rw [hpow_nk, hpow_m]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
      simp [hlt]
    have hhigh_eq : ∑ y ∈ Finset.Ico (R - L) R, bCollWeight n k (2 ^ t * (2 * y + 1)) =
        ∑ y ∈ Finset.range L, (2 ^ (n - k) - 2 ^ t * (2 * y + 1)) := by
      refine Finset.sum_bij (fun y _ => R - 1 - y) ?_ ?_ ?_ ?_
      · intro y hy; simp only [Finset.mem_Ico] at hy; exact Finset.mem_range.mpr (by omega)
      · intro y₁ hy₁ y₂ hy₂ h; simp only [Finset.mem_Ico] at hy₁ hy₂; omega
      · intro z hz; have hz' := Finset.mem_range.mp hz
        exact ⟨R - 1 - z, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro y hy
        simp only [Finset.mem_Ico] at hy
        set z := R - 1 - y
        have hz : z < L := by omega
        have hsum_yz : (2 * y + 1) + (2 * z + 1) = 2 ^ r := by omega
        have hδ_val : 2 ^ t * (2 * y + 1) = 2 ^ n - 2 ^ t * (2 * z + 1) := by
          have : 2 ^ t * (2 * y + 1) + 2 ^ t * (2 * z + 1) = 2 ^ n := by
            rw [← Nat.mul_add, hsum_yz, hN_split]
          omega
        have hz_lt : 2 ^ t * (2 * z + 1) < 2 ^ (n - k) := by
          rw [hpow_nk, hpow_m]
          exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
        have h2S_le_N : 2 * 2 ^ (n - k) ≤ 2 ^ n := by
          have hKS : 2 ^ k * 2 ^ (n - k) = 2 ^ n := by
            rw [← Nat.pow_add, Nat.add_sub_of_le hkn]
          have hK2 : 2 ≤ 2 ^ k := by
            have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
            simpa using this
          calc 2 * 2 ^ (n - k) ≤ 2 ^ k * 2 ^ (n - k) := Nat.mul_le_mul_right _ hK2
            _ = 2 ^ n := hKS
        unfold bCollWeight
        rw [hδ_val]
        have hn1 : ¬ (2 ^ n - 2 ^ t * (2 * z + 1) < 2 ^ (n - k)) := by omega
        have h2 : 2 ^ n - 2 ^ (n - k) < 2 ^ n - 2 ^ t * (2 * z + 1) := by omega
        simp only [hn1, ↓reduceIte, h2]
        omega
    rw [hlow_eq, hhigh_eq]
    have hsum_low : ∑ y ∈ Finset.range L, (2 ^ (n - k) - 2 ^ t * (2 * y + 1)) =
        L * 2 ^ (n - k) - 2 ^ t * L ^ 2 := by
      have hle : ∀ y ∈ Finset.range L, 2 ^ t * (2 * y + 1) ≤ 2 ^ (n - k) := by
        intro y hy
        have hy' := Finset.mem_range.mp hy
        rw [hpow_nk, hpow_m]
        exact Nat.mul_le_mul_left _ (by omega)
      have hadd : (∑ y ∈ Finset.range L, (2 ^ (n - k) - 2 ^ t * (2 * y + 1))) +
          ∑ y ∈ Finset.range L, (2 ^ t * (2 * y + 1)) =
          ∑ _y ∈ Finset.range L, 2 ^ (n - k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y hy => Nat.sub_add_cancel (hle y hy)
      have h1 : ∑ _y ∈ Finset.range L, 2 ^ (n - k) = L * 2 ^ (n - k) := by simp
      have h2 : ∑ y ∈ Finset.range L, (2 ^ t * (2 * y + 1)) = 2 ^ t * L ^ 2 := by
        rw [← Finset.mul_sum, sum_range_odd_eq_sq]
      omega
    rw [hsum_low]
    have hL2 : 2 ^ t * L ^ 2 = L * 2 ^ (n - k - 1) := by
      have hL_pow : 2 ^ t * L = 2 ^ (n - k - 1) := by
        change 2 ^ t * 2 ^ (m - 1) = 2 ^ (n - k - 1)
        rw [← Nat.pow_add]; congr 1; omega
      calc 2 ^ t * L ^ 2 = L * (2 ^ t * L) := by ring
        _ = L * 2 ^ (n - k - 1) := by rw [hL_pow]
    have hnk_split : 2 ^ (n - k) = 2 * 2 ^ (n - k - 1) := by
      have hnk1 : 1 ≤ n - k := by omega
      cases h : n - k with
      | zero => omega
      | succ d => simp [pow_succ, Nat.mul_comm]
    have hhalf : L * 2 ^ (n - k) - 2 ^ t * L ^ 2 = L * 2 ^ (n - k - 1) := by
      rw [hL2, hnk_split]
      have : L * (2 * 2 ^ (n - k - 1)) = L * 2 ^ (n - k - 1) + L * 2 ^ (n - k - 1) := by ring
      omega
    rw [hhalf]
    have hfinal : 2 ^ t * (L * 2 ^ (n - k - 1) + L * 2 ^ (n - k - 1)) =
        2 ^ (2 * n - 2 * k - 1) := by
      have h1 : 2 ^ t * (L * 2 ^ (n - k - 1) + L * 2 ^ (n - k - 1)) =
          2 ^ t * 2 ^ (m - 1) * 2 ^ (n - k - 1) * 2 ^ 1 := by
        change 2 ^ t * (2 ^ (m - 1) * 2 ^ (n - k - 1) + 2 ^ (m - 1) * 2 ^ (n - k - 1)) = _
        ring
      rw [h1, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    exact hfinal

/-- **Woelfel (`2005`) `Theorem 3` (Zero-Black-Box Modular-Arithmetic Proof):**
For all `1 ≤ k ≤ n`, the multiplicative hash family `h^k_{a,b}(x) = ((a*x + b) mod 2^n) / 2^(n-k)`
indexed by odd `a < 2 ^ n` and `0 ≤ b < 2 ^ (n - k)` is a universal hash family
`Fin (2 ^ n) → Fin (2 ^ k)`. -/
theorem woelfel05_theorem3_mulHash_universal {n k : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    IsUniversalFamily (Finset.univ : Finset (Fin (2 ^ (n - 1)) × Fin (2 ^ (n - k))))
      (mulHashFin n k hkn) := by
  have hn1 : 1 ≤ n := le_trans hk1 hkn
  refine ⟨?_, ?_⟩
  · exact Finset.univ_nonempty_iff.mpr (by
      exact ⟨(⟨0, Nat.pow_pos (by decide)⟩, ⟨0, Nat.pow_pos (by decide)⟩)⟩)
  · intro x x' hne
    -- WLOG `x'.val < x.val` by symmetry of `deltaFamily`.
    suffices hlt_case : ∀ y y' : Fin (2 ^ n), y'.val < y.val →
        Fintype.card (Fin (2 ^ k)) *
          deltaFamily (Finset.univ : Finset (Fin (2 ^ (n - 1)) × Fin (2 ^ (n - k))))
            (mulHashFin n k hkn) y y' ≤
        (Finset.univ : Finset (Fin (2 ^ (n - 1)) × Fin (2 ^ (n - k)))).card by
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · rw [deltaFamily_comm]
        exact hlt_case x' x hlt
      · exact hlt_case x x' hgt
    intro y y' hy_lt
    set Δ := y.val - y'.val
    have hΔ_pos : 0 < Δ := by omega
    have hΔ_lt : Δ < 2 ^ n := by have := y.isLt; omega
    have hy_eq : y.val = y'.val + Δ := by omega
    obtain ⟨t, u, hu, hΔ_eq⟩ := exists_two_pow_mul_odd hΔ_pos
    have ht_lt : t < n := by
      by_contra hge
      have hge' : n ≤ t := by omega
      have h2t : 2 ^ n ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) hge'
      have hu1 : 1 ≤ u := by omega
      have : 2 ^ n ≤ 2 ^ t * u := le_trans h2t (Nat.le_mul_of_pos_right _ hu1)
      omega
    have hne_y : y ≠ y' := fun h => by have := congrArg Fin.val h; omega
    have hdelta_eval :
        deltaFamily (Finset.univ : Finset (Fin (2 ^ (n - 1)) × Fin (2 ^ (n - k))))
          (mulHashFin n k hkn) y y' =
        ∑ j : Fin (2 ^ (n - 1)), bCollWeight n k (((2 * j.val + 1) * Δ) % 2 ^ n) := by
      unfold deltaFamily
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hrow : ∑ b : Fin (2 ^ (n - k)), deltaHash (mulHashFin n k hkn (j, b)) y y' =
          (Finset.univ.filter (fun b : Fin (2 ^ (n - k)) =>
            mulHash n k (2 * j.val + 1) b.val (y'.val + Δ) =
              mulHash n k (2 * j.val + 1) b.val y'.val)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ => ?_
        unfold deltaHash mulHashFin
        simp only [hne_y, ne_eq, not_false_eq_true, true_and, Fin.mk.injEq, hy_eq]
      rw [hrow, card_colliding_b hk1 hkn (2 * j.val + 1) y'.val Δ]
      rfl
    rw [hdelta_eval, hΔ_eq, sum_bCollWeight_odd_mul hk1 hkn ht_lt hu]
    simp only [Fintype.card_fin, Finset.card_univ, Fintype.card_prod]
    split_ifs with hge
    · simp
    · rw [← Nat.pow_add, ← Nat.pow_add]
      have hexp : k + (2 * n - 2 * k - 1) = (n - 1) + (n - k) := by omega
      rw [hexp]

/-- **`[W05-E0]` Refutation (Omitting `+ b` Breaks Universality):**
For `n = 4, k = 2`, the additive-free family `{h^2_{a,0} | a odd < 16}` (8 functions, range size 4)
has `4` collisions on `(x = 1, x' = 3)`, violating `4 * δ_ℋ(1, 3) ≤ 8` (`16 > 8`, collision
probability `1/2 > 1/4`). -/
theorem woelfel05_e0_no_add_not_universal :
    ¬ IsUniversalFamily (Finset.univ : Finset (Fin 8))
      (fun j (x : Fin 16) =>
        (⟨mulHashNoAdd 4 2 (2 * j.val + 1) x.val, mulHash_lt (by omega) _ 0 _⟩ : Fin 4)) := by
  intro huniv
  have hbad := huniv.2 ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  have hcalc : Fintype.card (Fin 4) *
      deltaFamily (Finset.univ : Finset (Fin 8))
        (fun j (x : Fin 16) =>
          (⟨mulHashNoAdd 4 2 (2 * j.val + 1) x.val, mulHash_lt (by omega) _ 0 _⟩ : Fin 4))
        ⟨1, by decide⟩ ⟨3, by decide⟩ = 16 := by
    decide
  have hcard : (Finset.univ : Finset (Fin 8)).card = 8 := by decide
  omega

/-! ## Section 4: Additive-Free Spread `f^k_a` (Repaired `Lemma 2` & `[W05-E1]` Refutation) -/

/-- **`[W05-E1]` Refutation (Printed Even-`z` Branch of `Lemma 2` Fails at `τ ≥ 2 ^ (n - k - 2)`):**
At `n = 6, k = 2, τ = 4 = 2 ^ (6 - 2 - 2), a = 1`, inputs `x = 63` and `x' = 48` map to distinct
even values `h^3_{1,4}(63) = 0 ≠ 6 = h^3_{1,4}(48)`, yet collide under `f^2_1`:
`f^2_1(63) = 3 = f^2_1(48)`. -/
theorem woelfel05_e1_even_z_refutation :
    mulHash 6 3 1 4 63 = 0 ∧
    mulHash 6 3 1 4 48 = 6 ∧
    mulHash 6 3 1 4 63 % 2 = 0 ∧
    mulHash 6 3 1 4 48 % 2 = 0 ∧
    mulHash 6 3 1 4 63 ≠ mulHash 6 3 1 4 48 ∧
    mulHashNoAdd 6 2 1 63 = mulHashNoAdd 6 2 1 48 := by
  decide

/-- Replacing `b = λ * 2 ^ (n - (k + 1)) + τ` by `τ = b % 2 ^ (n - (k + 1))` preserves injectivity
of `h^{k+1}_{a, b}` (pure cyclic rotation modulo `2 ^ (k + 1)`). -/
theorem mulHash_shift_mod_eq {n k : Nat} (hk : k + 1 ≤ n) (a b x : Nat) :
    let s := n - (k + 1)
    mulHash n (k + 1) a b x = (mulHash n (k + 1) a (b % 2 ^ s) x + b / 2 ^ s) % 2 ^ (k + 1) := by
  set s := n - (k + 1)
  set S := 2 ^ s
  set K := 2 ^ (k + 1)
  set N := 2 ^ n
  have hS_pos : 0 < S := Nat.pow_pos (by decide)
  have hKS : K * S = N := by
    change 2 ^ (k + 1) * 2 ^ (n - (k + 1)) = 2 ^ n
    rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  have hmod_div : ∀ m : Nat, (m % N) / S = (m / S) % K := by
    intro m
    have h1 : m = (m / N) * N + m % N := by linarith [Nat.div_add_mod m N]
    have h2 : m / S = (m / N) * K + (m % N) / S := by
      have : (m / N) * N = (m / N) * K * S := by rw [← hKS]; ring
      conv_lhs => rw [h1, this, Nat.add_comm]
      rw [Nat.add_mul_div_right _ _ hS_pos, Nat.add_comm]
    rw [h2, Nat.mul_add_mod_self_right]
    have hltK : (m % N) / S < K := by
      rw [Nat.div_lt_iff_lt_mul hS_pos, hKS]
      exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    rw [Nat.mod_eq_of_lt hltK]
  unfold mulHash
  change ((a * x + b) % N) / S = (((a * x + b % S) % N) / S + b / S) % K
  rw [hmod_div, hmod_div]
  have hb_eq : b = (b / S) * S + b % S := by linarith [Nat.div_add_mod b S]
  have hsplit : (a * x + b) / S = (a * x + b % S) / S + b / S := by
    have : a * x + b = (a * x + b % S) + (b / S) * S := by linarith
    rw [this, Nat.add_mul_div_right _ _ hS_pos]
  rw [hsplit]
  symm
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- **Unified Odd-`z` Key Lemma (`[W05-E1]` Repair):**
For ALL `1 ≤ k`, `k + 1 ≤ n` (`n - k ≥ 1`), and ALL `0 ≤ τ < 2 ^ (n - (k + 1))`, if
`z = h^{k+1}_{a, τ}(x)` is odd, then `(a * x) % 2 ^ n + τ < 2 ^ n` (no wrap-around) and
`f^k_a(x) = z / 2`. -/
theorem mulHashNoAdd_eq_div_two_of_odd {n k a τ x : Nat} (hk : k + 1 ≤ n)
    (hτ : τ < 2 ^ (n - (k + 1))) (hodd : mulHash n (k + 1) a τ x % 2 = 1) :
    mulHashNoAdd n k a x = mulHash n (k + 1) a τ x / 2 := by
  set s := n - (k + 1)
  set S := 2 ^ s
  set N := 2 ^ n
  set z := mulHash n (k + 1) a τ x
  set m := z / 2
  have hS_pos : 0 < S := Nat.pow_pos (by decide)
  have h2S : 2 ^ (n - k) = 2 * S := by
    have hsub : n - k = s + 1 := by omega
    rw [hsub, pow_succ, Nat.mul_comm]
  have hz_eq : z = 2 * m + 1 := by omega
  have hlo : z * S ≤ (a * x + τ) % N := by
    have := Nat.div_mul_le_self ((a * x + τ) % N) S
    exact this
  have hhi : (a * x + τ) % N < (z + 1) * S := by
    have := Nat.lt_div_mul_add (a := (a * x + τ) % N) hS_pos
    change (a * x + τ) % N < z * S + S at this
    linarith
  set u := (a * x) % N
  have hu_lt : u < N := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hτ_lt_N : τ < N := lt_of_lt_of_le hτ (Nat.pow_le_pow_right (by decide) (by omega))
  have hmod_eq : (a * x + τ) % N = (u + τ) % N := by
    change (a * x + τ) % N = (a * x % N + τ) % N
    exact (Nat.mod_add_mod (a * x) N τ).symm
  have hno_wrap : u + τ < N := by
    by_contra hge
    have hwrap : (u + τ) % N = u + τ - N := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod_eq, hwrap] at hlo
    have h1 : S ≤ z * S := Nat.le_mul_of_pos_left S (by omega)
    omega
  have huv : (a * x + τ) % N = u + τ := by
    rw [hmod_eq, Nat.mod_eq_of_lt hno_wrap]
  rw [huv] at hlo hhi
  have hu_lo : m * (2 * S) ≤ u := by
    have : (2 * m + 1) * S ≤ u + τ := by rw [← hz_eq]; exact hlo
    nlinarith
  have hu_hi : u < (m + 1) * (2 * S) := by
    have : u + τ < (2 * m + 2) * S := by rw [show 2 * m + 2 = z + 1 by omega]; exact hhi
    nlinarith
  unfold mulHashNoAdd mulHash
  rw [Nat.add_zero, h2S]
  have hle : m ≤ u / (2 * S) := (Nat.le_div_iff_mul_le (by omega)).mpr hu_lo
  have hlt : u / (2 * S) < m + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hu_hi
  change u / (2 * S) = m
  omega

/-- Number of even naturals in `Finset.range (2 ^ (k + 1))` is `2 ^ k`. -/
theorem card_even_range_pow_succ (k : Nat) :
    ((Finset.range (2 ^ (k + 1))).filter (fun z => z % 2 = 0)).card = 2 ^ k := by
  rw [← Finset.card_range (2 ^ k)]
  refine Finset.card_bij (fun z _ => z / 2) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_range] at hz ⊢
    rw [pow_succ] at hz
    omega
  · intro z₁ hz₁ z₂ hz₂ h
    simp only [Finset.mem_filter] at hz₁ hz₂
    omega
  · intro m hm
    have hm' := Finset.mem_range.mp hm
    refine ⟨2 * m, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    rw [pow_succ]
    exact ⟨by omega, by omega⟩

/-- Lower bound on `|f^k_a(M)|` from `|h^{k+1}_{a,b}(M)|` via unified odd-`z` projection
(`|h^{k+1}_{a,b}(M)| ≤ |f^k_a(M)| + 2 ^ k`). -/
theorem card_image_mulHashNoAdd_ge {n k : Nat} (hk : k + 1 ≤ n) (a b : Nat)
    (M : Finset (Fin (2 ^ n))) :
    (M.image (fun x => mulHash n (k + 1) a b x.val)).card ≤
      (M.image (fun x => mulHashNoAdd n k a x.val)).card + 2 ^ k := by
  set s := n - (k + 1)
  set τ := b % 2 ^ s
  have hτ_lt : τ < 2 ^ s := Nat.mod_lt _ (Nat.pow_pos (by decide))
  -- Step 1: shifting by `b / 2^s` mod `2^(k+1)` does not shrink image size.
  have hcard_shift :
      (M.image (fun x => mulHash n (k + 1) a b x.val)).card ≤
        (M.image (fun x => mulHash n (k + 1) a τ x.val)).card := by
    have hcomp : M.image (fun x => mulHash n (k + 1) a b x.val) =
        (M.image (fun x => mulHash n (k + 1) a τ x.val)).image
          (fun z => (z + b / 2 ^ s) % 2 ^ (k + 1)) := by
      rw [Finset.image_image]
      refine Finset.image_congr fun x _ => mulHash_shift_mod_eq hk a b x.val
    rw [hcomp]
    exact Finset.card_image_le
  -- Step 2: partition `S_τ = M.image (h^{k+1}_{a,τ})` into even and odd values.
  set Sτ := M.image (fun x => mulHash n (k + 1) a τ x.val)
  set S_odd := Sτ.filter (fun z => z % 2 = 1)
  set S_even := Sτ.filter (fun z => z % 2 = 0)
  have hpart : Sτ.card = S_odd.card + S_even.card := by
    have hunion : Sτ = S_odd ∪ S_even := by
      ext z
      simp only [Finset.mem_union, Finset.mem_filter, S_odd, S_even]
      constructor
      · intro hz; by_cases h : z % 2 = 1
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr ⟨hz, by omega⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have hdisj : Disjoint S_odd S_even := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [Finset.mem_filter, S_odd, S_even] at h1 h2
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have heven_le : S_even.card ≤ 2 ^ k := by
    have hsub : S_even ⊆ (Finset.range (2 ^ (k + 1))).filter (fun z => z % 2 = 0) := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_image, S_even, Sτ] at hz
      obtain ⟨⟨x, _, rfl⟩, hev⟩ := hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (mulHash_lt hk _ _ _), hev⟩
    calc S_even.card
        ≤ ((Finset.range (2 ^ (k + 1))).filter (fun z => z % 2 = 0)).card :=
          Finset.card_le_card hsub
      _ = 2 ^ k := card_even_range_pow_succ k
  -- Step 3: `z ↦ z / 2` injects `S_odd` into `M.image (mulHashNoAdd n k a)`.
  have hodd_le : S_odd.card ≤ (M.image (fun x => mulHashNoAdd n k a x.val)).card := by
    have hinj : Set.InjOn (fun z : Nat => z / 2) S_odd := by
      intro z₁ hz₁ z₂ hz₂ hdiv
      dsimp only at hdiv
      rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
      omega
    have hsub : S_odd.image (fun z => z / 2) ⊆ M.image (fun x => mulHashNoAdd n k a x.val) := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      simp only [Finset.mem_filter, Finset.mem_image, S_odd, Sτ] at hz
      obtain ⟨⟨x, hxM, rfl⟩, hodd⟩ := hz
      refine Finset.mem_image.mpr ⟨x, hxM, ?_⟩
      exact mulHashNoAdd_eq_div_two_of_odd hk hτ_lt hodd
    calc S_odd.card
        = (S_odd.image (fun z => z / 2)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (M.image (fun x => mulHashNoAdd n k a x.val)).card := Finset.card_le_card hsub
  omega

/-- **Woelfel (`2005`) Repaired `Lemma 2` (Denominator-Free `Nat` Form, `[W05-E1]`):**
For all `1 ≤ k`, `k + 1 ≤ n` (`n - k ≥ 1`), `eDen ≤ 2 * eNum`, `eNum < eDen`, and equal-sized
`M, N ⊆ Fin (2 ^ n)` with `(eDen - eNum) * M.card > 2 * (2 ^ (k + 1) - 1) * eNum`, there exists an
odd `a < 2 ^ n` (`a % 2 = 1`) such that both `M.image (f^k_a)` and `N.image (f^k_a)` have
cardinality strictly greater than `((2 * eNum - eDen) / eDen) * 2 ^ k`, i.e.
`(2 * eNum - eDen) * 2 ^ k < eDen * |(f^k_a)(M)|` and
`(2 * eNum - eDen) * 2 ^ k < eDen * |(f^k_a)(N)|`. -/
theorem woelfel05_lemma2_nat {n k : Nat} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n)
    {M N : Finset (Fin (2 ^ n))} (hMN : M.card = N.card)
    {eNum eDen : Nat} (hge_half : eDen ≤ 2 * eNum) (he : eNum < eDen)
    (hsize : 2 * (2 ^ (k + 1) - 1) * eNum < (eDen - eNum) * M.card) :
    ∃ a : Nat, a < 2 ^ n ∧ a % 2 = 1 ∧
      (2 * eNum - eDen) * 2 ^ k < eDen * (M.image (fun x => mulHashNoAdd n k a x.val)).card ∧
      (2 * eNum - eDen) * 2 ^ k < eDen * (N.image (fun x => mulHashNoAdd n k a x.val)).card := by
  have huniv := woelfel05_theorem3_mulHash_universal (n := n) (k := k + 1) (by omega) hkn
  have hR : 1 ≤ Fintype.card (Fin (2 ^ (k + 1))) := by
    rw [Fintype.card_fin]; exact Nat.one_le_two_pow
  have hsize' : 2 * (Fintype.card (Fin (2 ^ (k + 1))) - 1) * eNum < (eDen - eNum) * M.card := by
    simpa [Fintype.card_fin] using hsize
  obtain ⟨⟨j, b⟩, _, hM_fin, hN_fin⟩ := woelfel05_lemma1_nat huniv hR hMN he hsize'
  set a := 2 * j.val + 1
  have ha_lt : a < 2 ^ n := by
    have hj := j.isLt
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ n' => simp [pow_succ, Nat.mul_comm]
    omega
  have himg_eq : ∀ A : Finset (Fin (2 ^ n)),
      (A.image (mulHashFin n (k + 1) hkn (j, b))).card =
        (A.image (fun x => mulHash n (k + 1) a b.val x.val)).card := by
    intro A
    have hcomp : A.image (fun x => mulHash n (k + 1) a b.val x.val) =
        (A.image (mulHashFin n (k + 1) hkn (j, b))).image Fin.val := by
      rw [Finset.image_image]; rfl
    rw [hcomp, Finset.card_image_of_injective _ Fin.val_injective]
  rw [Fintype.card_fin, himg_eq M] at hM_fin
  rw [Fintype.card_fin, himg_eq N] at hN_fin
  have hM_step := card_image_mulHashNoAdd_ge hkn a b.val M
  have hN_step := card_image_mulHashNoAdd_ge hkn a b.val N
  have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
  refine ⟨a, ha_lt, by omega, ?_, ?_⟩
  · have h1 : eNum * (2 * 2 ^ k) < eDen * ((M.image (fun x => mulHashNoAdd n k a x.val)).card + 2 ^ k) :=
      lt_of_lt_of_le (by simpa [hpow2] using hM_fin) (Nat.mul_le_mul_left eDen hM_step)
    have h2 : (2 * eNum - eDen) * 2 ^ k + eDen * 2 ^ k = eNum * (2 * 2 ^ k) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hge_half]; ring
    rw [Nat.mul_add] at h1
    omega
  · have h1 : eNum * (2 * 2 ^ k) < eDen * ((N.image (fun x => mulHashNoAdd n k a x.val)).card + 2 ^ k) :=
      lt_of_lt_of_le (by simpa [hpow2] using hN_fin) (Nat.mul_le_mul_left eDen hN_step)
    have h2 : (2 * eNum - eDen) * 2 ^ k + eDen * 2 ^ k = eNum * (2 * 2 ^ k) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hge_half]; ring
    rw [Nat.mul_add] at h1
    omega

/-- **Woelfel (`2005`) Repaired `Lemma 2` (Exact Rational Form, `[W05-E1]`):**
For `1 ≤ k`, `k + 1 ≤ n`, rational `1/2 ≤ ε < 1`, and equal-sized `M, N ⊆ Fin (2 ^ n)` with
`|M| > 2 * (2 ^ (k + 1) - 1) * ε / (1 - ε)`, there exists an odd `a < 2 ^ n` such that
`|(f^k_a)(M)| > (2 * ε - 1) * 2 ^ k` and `|(f^k_a)(N)| > (2 * ε - 1) * 2 ^ k`. -/
theorem woelfel05_lemma2_rat {n k : Nat} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n)
    {M N : Finset (Fin (2 ^ n))} (hMN : M.card = N.card)
    {ε : ℚ} (hε_half : (1 / 2 : ℚ) ≤ ε) (hε1 : ε < 1)
    (hsize : 2 * ((2 ^ (k + 1) : ℚ) - 1) * ε / (1 - ε) < (M.card : ℚ)) :
    ∃ a : Nat, a < 2 ^ n ∧ a % 2 = 1 ∧
      (2 * ε - 1) * (2 ^ k : ℚ) < ((M.image (fun x => mulHashNoAdd n k a x.val)).card : ℚ) ∧
      (2 * ε - 1) * (2 ^ k : ℚ) < ((N.image (fun x => mulHashNoAdd n k a x.val)).card : ℚ) := by
  have hε0 : (0 : ℚ) ≤ ε := by linarith
  have hnum_nn : 0 ≤ ε.num := Rat.num_nonneg.mpr hε0
  set p : Nat := ε.num.toNat
  set q : Nat := ε.den
  have hq_pos : 0 < q := ε.pos
  have hq_pos_q : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq_pos
  have hp_cast : (p : Int) = ε.num := Int.toNat_of_nonneg hnum_nn
  have hε_eq : ε = (p : ℚ) / (q : ℚ) := by
    have h := (Rat.num_div_den ε).symm
    have hnum : (ε.num : ℚ) = (p : ℚ) := by exact_mod_cast hp_cast.symm
    rw [h, hnum]
  have hpq : p < q := by
    rw [hε_eq, div_lt_one hq_pos_q] at hε1
    exact Nat.cast_lt.mp hε1
  have hge_half : q ≤ 2 * p := by
    rw [hε_eq] at hε_half
    have h1 : (1 / 2 : ℚ) * (q : ℚ) ≤ ((p : ℚ) / (q : ℚ)) * (q : ℚ) :=
      mul_le_mul_of_nonneg_right hε_half (le_of_lt hq_pos_q)
    have hne : (q : ℚ) ≠ 0 := ne_of_gt hq_pos_q
    rw [div_mul_cancel₀ _ hne] at h1
    have h2 : (q : ℚ) ≤ ((2 * p : Nat) : ℚ) := by push_cast; linarith
    exact Nat.cast_le.mp h2
  have hnat_size : 2 * (2 ^ (k + 1) - 1) * p < (q - p) * M.card := by
    have h1m : (0 : ℚ) < 1 - ε := by linarith
    have hmul := (div_lt_iff₀ h1m).mp hsize
    rw [hε_eq] at hmul
    have hmulq : (2 * ((2 ^ (k + 1) : ℚ) - 1) * ((p : ℚ) / (q : ℚ))) * (q : ℚ) <
        ((M.card : ℚ) * (1 - (p : ℚ) / (q : ℚ))) * (q : ℚ) :=
      mul_lt_mul_of_pos_right hmul hq_pos_q
    have hL : (2 * ((2 ^ (k + 1) : ℚ) - 1) * ((p : ℚ) / (q : ℚ))) * (q : ℚ) =
        ((2 * (2 ^ (k + 1) - 1) * p : Nat) : ℚ) := by
      have hne : (q : ℚ) ≠ 0 := ne_of_gt hq_pos_q
      have h2sub : ((2 ^ (k + 1) - 1 : Nat) : ℚ) = (2 ^ (k + 1) : ℚ) - 1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
      rw [Nat.cast_mul, Nat.cast_mul, h2sub]
      field_simp [hne]
      ring
    have hR' : ((M.card : ℚ) * (1 - (p : ℚ) / (q : ℚ))) * (q : ℚ) =
        (((q - p) * M.card : Nat) : ℚ) := by
      have hne : (q : ℚ) ≠ 0 := ne_of_gt hq_pos_q
      have hqp : ((q - p : Nat) : ℚ) = (q : ℚ) - (p : ℚ) := Nat.cast_sub (Nat.le_of_lt hpq)
      rw [Nat.cast_mul, hqp]
      field_simp [hne]
    rw [hL, hR'] at hmulq
    exact Nat.cast_lt.mp hmulq
  obtain ⟨a, ha_lt, ha_odd, hM', hN'⟩ :=
    woelfel05_lemma2_nat hk1 hkn hMN hge_half hpq hnat_size
  refine ⟨a, ha_lt, ha_odd, ?_, ?_⟩
  · have hne : (q : ℚ) ≠ 0 := ne_of_gt hq_pos_q
    have hcast : (((2 * p - q) * 2 ^ k : Nat) : ℚ) <
        ((q * (M.image (fun x => mulHashNoAdd n k a x.val)).card : Nat) : ℚ) :=
      Nat.cast_lt.mpr hM'
    rw [Nat.cast_mul, Nat.cast_sub hge_half] at hcast
    push_cast at hcast
    rw [hε_eq]
    have hgoal : (2 * ((p : ℚ) / (q : ℚ)) - 1) * (2 ^ k : ℚ) * (q : ℚ) <
        ((M.image (fun x => mulHashNoAdd n k a x.val)).card : ℚ) * (q : ℚ) := by
      have h1 : (2 * ((p : ℚ) / (q : ℚ)) - 1) * (2 ^ k : ℚ) * (q : ℚ) =
          (2 * (p : ℚ) - (q : ℚ)) * (2 ^ k : ℚ) := by field_simp [hne]
      rw [h1]; linarith
    exact lt_of_mul_lt_mul_right hgoal (le_of_lt hq_pos_q)
  · have hne : (q : ℚ) ≠ 0 := ne_of_gt hq_pos_q
    have hcast : (((2 * p - q) * 2 ^ k : Nat) : ℚ) <
        ((q * (N.image (fun x => mulHashNoAdd n k a x.val)).card : Nat) : ℚ) :=
      Nat.cast_lt.mpr hN'
    rw [Nat.cast_mul, Nat.cast_sub hge_half] at hcast
    push_cast at hcast
    rw [hε_eq]
    have hgoal : (2 * ((p : ℚ) / (q : ℚ)) - 1) * (2 ^ k : ℚ) * (q : ℚ) <
        ((N.image (fun x => mulHashNoAdd n k a x.val)).card : ℚ) * (q : ℚ) := by
      have h1 : (2 * ((p : ℚ) / (q : ℚ)) - 1) * (2 ^ k : ℚ) * (q : ℚ) =
          (2 * (p : ℚ) - (q : ℚ)) * (2 ^ k : ℚ) := by field_simp [hne]
      rw [h1]; linarith
    exact lt_of_mul_lt_mul_right hgoal (le_of_lt hq_pos_q)

end PNP.Woelfel05UniversalHashSpreadCore
