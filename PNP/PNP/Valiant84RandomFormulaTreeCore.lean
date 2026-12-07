/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Valiant84MajorityAmplifyCore
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Random Monotone Amplification Trees & Probabilistic Existence (Valiant, 1984)

This module formalizes the finite probability space and probabilistic-method union bound behind
Leslie G. Valiant's *"Short monotone formulae for the majority function"*, *Journal of Algorithms*
**5**(3):363–366, 1984, `doi:10.1016/0196-6774(84)90016-6`.

## Main Components

1. **Complete 4-Ary Amplification Trees (`AmpTree M k`):**
   - Exact finite product representation of complete 4-ary trees of height `k` with leaves drawn
     from `Fin M`, having exact cardinality `Fintype.card (AmpTree M k) = M ^ (4 ^ k)`.
   - Compilation `AmpTree.toFormula dict t` into a fan-in-2 monotone formula `MonoFormula n`
     of exact leaf size `4 ^ k` and exact depth `2 * k` whenever `dict` assigns atomic leaves.

2. **Exact Finite-Product Independence Recurrence (`trueProb_eq_iterate`):**
   - Under the uniform distribution over `AmpTree M k` (i.e., i.i.d. uniform draws from `dict` at
     all `4 ^ k` leaves), for every fixed Boolean input `x : Fin n → Bool`, the acceptance
     probability satisfies the exact recurrence
     `trueProb dict (k + 1) x = valiantMap (trueProb dict k x)`
     and therefore equals `valiantMap^[k] (trueProb dict 0 x)`.

3. **Probabilistic Method Union Bound (`valiant84_probabilistic_existence`):**
   - If the per-input error probability `errProb dict k f x` is strictly less than `2^{-n}` for
     every `x : Fin n → Bool`, then the expected number of misclassified inputs over `AmpTree M k`
     is strictly less than `1`, so by finite counting there exists a deterministic formula
     `φ : MonoFormula n` of leaf size `4 ^ k` and depth `2 * k` computing `f` on all `2 ^ n`
     inputs simultaneously.

4. **General Threshold Leaf Calibration (`thresholdLeafDict`):**
   - For every `n ≥ 1` and every threshold `1 ≤ t ≤ n`, constructs an explicit `16 * n`-element
     atomic leaf pool (`4` copies of each input variable `x_i`, `B = ⌊16 n α⌋ + 2 - 4 t` copies
     of `const true`, and `12 n - B` copies of `const false`) achieving
     `trueProb (thresholdLeafDict n t hn) 0 x = (4 * hammingWeight x + B) / (16 * n)`.
   - Proves symmetric `≥ 1 / (16 * n)` separation around `goldenAlpha` between inputs of Hamming
     weight `< t` and inputs of Hamming weight `≥ t`, driving the per-input error strictly below
     `2^{-n}` after `k₁ + 11 + k₂` amplification stages.
-/

namespace PNP.Valiant84

open Finset

/-! ## Section 1: Complete 4-Ary Amplification Trees & Formula Compilation -/

/-- The finite space of complete 4-ary trees of height `k` whose `4 ^ k` leaves take values in
`Fin M`. Defined as iterated 4-fold products so `Fintype` and sum factorization are immediate. -/
def AmpTree (M : Nat) : Nat → Type
  | 0 => Fin M
  | k + 1 => AmpTree M k × AmpTree M k × AmpTree M k × AmpTree M k

/-- Recursive `Fintype` instance on `AmpTree M k`. -/
instance instFintypeAmpTree (M : Nat) : (k : Nat) → Fintype (AmpTree M k)
  | 0 => inferInstanceAs (Fintype (Fin M))
  | k + 1 =>
      letI : Fintype (AmpTree M k) := instFintypeAmpTree M k
      inferInstanceAs (Fintype (AmpTree M k × AmpTree M k × AmpTree M k × AmpTree M k))

/-- Exact cardinality `Fintype.card (AmpTree M k) = M ^ (4 ^ k)`. -/
theorem card_ampTree (M k : Nat) : Fintype.card (AmpTree M k) = M ^ (4 ^ k) := by
  induction k with
  | zero =>
      change Fintype.card (Fin M) = M ^ (4 ^ 0)
      simp [Fintype.card_fin]
  | succ k ih =>
      have hcard :
          Fintype.card (AmpTree M (k + 1)) =
            Fintype.card (AmpTree M k) *
              (Fintype.card (AmpTree M k) *
                (Fintype.card (AmpTree M k) * Fintype.card (AmpTree M k))) := by
        change Fintype.card (AmpTree M k × AmpTree M k × AmpTree M k × AmpTree M k) = _
        simp only [Fintype.card_prod]
      rw [hcard, ih]
      calc M ^ 4 ^ k * (M ^ 4 ^ k * (M ^ 4 ^ k * M ^ 4 ^ k))
          = (M ^ 4 ^ k) ^ 4 := by ring
        _ = M ^ (4 ^ k * 4) := (pow_mul M (4 ^ k) 4).symm
        _ = M ^ 4 ^ (k + 1) := by rw [pow_succ]

/-- Positivity of `Fintype.card (AmpTree M k)` whenever `0 < M`. -/
theorem card_ampTree_pos {M : Nat} (hM : 0 < M) (k : Nat) :
    0 < Fintype.card (AmpTree M k) := by
  rw [card_ampTree]
  exact Nat.pow_pos hM

/-- Predicate stating that every entry in a leaf dictionary is an atomic leaf (size `1`, depth `0`). -/
def IsAtomicDict {n M : Nat} (dict : Fin M → MonoFormula n) : Prop :=
  ∀ j : Fin M, (dict j).leafSize = 1 ∧ (dict j).depth = 0

/-- Compile a height-`k` 4-ary tree `t : AmpTree M k` into a `MonoFormula n` by applying
`valiantGadget` at every internal node and looking up leaves in `dict`. -/
def AmpTree.toFormula {n M : Nat} (dict : Fin M → MonoFormula n) :
    {k : Nat} → AmpTree M k → MonoFormula n
  | 0, idx => dict idx
  | _ + 1, (a, b, c, d) =>
      valiantGadget (AmpTree.toFormula dict a) (AmpTree.toFormula dict b)
        (AmpTree.toFormula dict c) (AmpTree.toFormula dict d)

/-- Exact leaf count `4 ^ k` for every compiled amplification tree over an atomic dictionary. -/
theorem AmpTree.toFormula_leafSize {n M : Nat} {dict : Fin M → MonoFormula n}
    (hdict : IsAtomicDict dict) :
    ∀ {k : Nat} (t : AmpTree M k), (AmpTree.toFormula dict t).leafSize = 4 ^ k
  | 0, idx => by simpa [AmpTree.toFormula] using (hdict idx).1
  | k + 1, (a, b, c, d) => by
      simp only [AmpTree.toFormula, valiantGadget_leafSize,
        AmpTree.toFormula_leafSize hdict a, AmpTree.toFormula_leafSize hdict b,
        AmpTree.toFormula_leafSize hdict c, AmpTree.toFormula_leafSize hdict d]
      rw [pow_succ]; omega

/-- Exact depth `2 * k` for every compiled amplification tree over an atomic dictionary. -/
theorem AmpTree.toFormula_depth {n M : Nat} {dict : Fin M → MonoFormula n}
    (hdict : IsAtomicDict dict) :
    ∀ {k : Nat} (t : AmpTree M k), (AmpTree.toFormula dict t).depth = 2 * k
  | 0, idx => by simpa [AmpTree.toFormula] using (hdict idx).2
  | k + 1, (a, b, c, d) => by
      simp only [AmpTree.toFormula, valiantGadget_depth,
        AmpTree.toFormula_depth hdict a, AmpTree.toFormula_depth hdict b,
        AmpTree.toFormula_depth hdict c, AmpTree.toFormula_depth hdict d, max_self]
      omega

/-! ## Section 2: Exact Uniform Probability & `k`-Fold Amplification Recurrence -/

/-- Exact acceptance probability `Pr_{t ~ Unif(AmpTree M k)}[(t.toFormula dict).eval x = true]`. -/
noncomputable def trueProb {n M : Nat} (dict : Fin M → MonoFormula n) (k : Nat)
    (x : Fin n → Bool) : ℝ :=
  (∑ t : AmpTree M k, if (AmpTree.toFormula dict t).eval x = true then (1 : ℝ) else 0) /
    (Fintype.card (AmpTree M k) : ℝ)

/-- `trueProb` always lies in `[0, 1]`. -/
theorem trueProb_mem_unit {n M : Nat} (dict : Fin M → MonoFormula n) (k : Nat)
    (x : Fin n → Bool) :
    0 ≤ trueProb dict k x ∧ trueProb dict k x ≤ 1 := by
  unfold trueProb
  have hnum_nn :
      0 ≤ ∑ t : AmpTree M k,
        if (AmpTree.toFormula dict t).eval x = true then (1 : ℝ) else 0 := by
    apply Finset.sum_nonneg
    intro t _; split_ifs <;> norm_num
  have hnum_le :
      (∑ t : AmpTree M k,
          if (AmpTree.toFormula dict t).eval x = true then (1 : ℝ) else 0) ≤
        (Fintype.card (AmpTree M k) : ℝ) := by
    calc (∑ t : AmpTree M k,
            if (AmpTree.toFormula dict t).eval x = true then (1 : ℝ) else 0)
        ≤ ∑ _t : AmpTree M k, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro t _; split_ifs <;> norm_num
      _ = (Fintype.card (AmpTree M k) : ℝ) := by simp
  have hden_nn : (0 : ℝ) ≤ (Fintype.card (AmpTree M k) : ℝ) := Nat.cast_nonneg _
  constructor
  · exact div_nonneg hnum_nn hden_nn
  · by_cases hzero : (Fintype.card (AmpTree M k) : ℝ) = 0
    · rw [hzero, div_zero]; norm_num
    · have hpos : (0 : ℝ) < (Fintype.card (AmpTree M k) : ℝ) :=
        lt_of_le_of_ne hden_nn (Ne.symm hzero)
      exact (div_le_one hpos).mpr hnum_le

/-- Pointwise algebraic identity for the `valiantGadget` Boolean indicator. -/
private theorem gadget_indicator_eq (a b c d : Bool) :
    (if ((a || b) && (c || d)) = true then (1 : ℝ) else 0) =
      (1 - (1 - if a = true then (1 : ℝ) else 0) * (1 - if b = true then (1 : ℝ) else 0)) *
      (1 - (1 - if c = true then (1 : ℝ) else 0) * (1 - if d = true then (1 : ℝ) else 0)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num

/-- **One-Step Exact Independence Recurrence (`trueProb_succ`):**
For any nonempty leaf dictionary (`0 < M`), one level of random `valiantGadget` composition
transforms the acceptance probability by exactly `valiantMap`. -/
theorem trueProb_succ {n M : Nat} (hM : 0 < M) (dict : Fin M → MonoFormula n)
    (k : Nat) (x : Fin n → Bool) :
    trueProb dict (k + 1) x = valiantMap (trueProb dict k x) := by
  let ind : AmpTree M k → ℝ :=
    fun t => if (AmpTree.toFormula dict t).eval x = true then (1 : ℝ) else 0
  let S : ℝ := ∑ t : AmpTree M k, ind t
  let N : ℝ := (Fintype.card (AmpTree M k) : ℝ)
  have hNpos : 0 < N := by
    dsimp only [N]
    exact_mod_cast card_ampTree_pos hM k
  have hNne : N ≠ 0 := ne_of_gt hNpos
  have hcard_succ : (Fintype.card (AmpTree M (k + 1)) : ℝ) = N ^ 4 := by
    have hnat : Fintype.card (AmpTree M (k + 1)) = Fintype.card (AmpTree M k) ^ 4 := by
      rw [card_ampTree, card_ampTree, ← pow_mul, pow_succ]
    dsimp only [N]
    exact_mod_cast hnat
  have hpair :
      (∑ a : AmpTree M k, ∑ b : AmpTree M k, (1 - (1 - ind a) * (1 - ind b))) =
        N ^ 2 - (N - S) ^ 2 := by
    have hcomp : ∑ t : AmpTree M k, (1 - ind t) = N - S := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hprod :
        (∑ a : AmpTree M k, ∑ b : AmpTree M k, (1 - ind a) * (1 - ind b)) = (N - S) ^ 2 := by
      have h1 :
          (∑ a : AmpTree M k, ∑ b : AmpTree M k, (1 - ind a) * (1 - ind b)) =
            (∑ a : AmpTree M k, (1 - ind a)) * (∑ b : AmpTree M k, (1 - ind b)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
      rw [h1, hcomp, sq]
    have hones : (∑ _a : AmpTree M k, ∑ _b : AmpTree M k, (1 : ℝ)) = N ^ 2 := by
      simp [N, sq]
    have hsub :
        (∑ a : AmpTree M k, ∑ b : AmpTree M k, (1 - (1 - ind a) * (1 - ind b))) =
          (∑ _a : AmpTree M k, ∑ _b : AmpTree M k, (1 : ℝ)) -
            (∑ a : AmpTree M k, ∑ b : AmpTree M k, (1 - ind a) * (1 - ind b)) := by
      simp_rw [Finset.sum_sub_distrib]
    rw [hsub, hones, hprod]
  have hsum_succ :
      (∑ t : AmpTree M (k + 1),
          if (AmpTree.toFormula dict t).eval x = true then (1 : ℝ) else 0) =
        (N ^ 2 - (N - S) ^ 2) ^ 2 := by
    change (∑ t : AmpTree M k × AmpTree M k × AmpTree M k × AmpTree M k,
        if (AmpTree.toFormula dict (k := k + 1) t).eval x = true then (1 : ℝ) else 0) = _
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hpoint : ∀ a b c d : AmpTree M k,
        (if (AmpTree.toFormula dict (k := k + 1) (a, b, c, d)).eval x = true
          then (1 : ℝ) else 0) =
        (1 - (1 - ind a) * (1 - ind b)) * (1 - (1 - ind c) * (1 - ind d)) := by
      intro a b c d
      simp only [AmpTree.toFormula, valiantGadget_eval, ind]
      exact gadget_indicator_eq _ _ _ _
    simp_rw [hpoint]
    have hfac :
        (∑ a : AmpTree M k, ∑ b : AmpTree M k, ∑ c : AmpTree M k, ∑ d : AmpTree M k,
            (1 - (1 - ind a) * (1 - ind b)) * (1 - (1 - ind c) * (1 - ind d))) =
          (∑ a : AmpTree M k, ∑ b : AmpTree M k, (1 - (1 - ind a) * (1 - ind b))) *
            (∑ c : AmpTree M k, ∑ d : AmpTree M k, (1 - (1 - ind c) * (1 - ind d))) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.mul_sum]
    rw [hfac, hpair]
    ring
  unfold trueProb valiantMap
  rw [hsum_succ, hcard_succ]
  change (N ^ 2 - (N - S) ^ 2) ^ 2 / N ^ 4 = (1 - (1 - S / N) ^ 2) ^ 2
  field_simp [hNne]

/-- **Exact `k`-Fold Amplification Recurrence (`trueProb_eq_iterate`):**
For every `M > 0`, leaf dictionary `dict`, depth parameter `k`, and input `x`,
`trueProb dict k x = valiantMap^[k] (trueProb dict 0 x)`. -/
theorem trueProb_eq_iterate {n M : Nat} (hM : 0 < M) (dict : Fin M → MonoFormula n)
    (k : Nat) (x : Fin n → Bool) :
    trueProb dict k x = valiantMap^[k] (trueProb dict 0 x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [trueProb_succ hM dict k x, ih, Function.iterate_succ_apply']

/-! ## Section 3: Error Probability & Union-Bound Probabilistic Existence -/

/-- Exact probability that a random tree `t : AmpTree M k` misclassifies input `x` relative to
target Boolean function `f`. -/
noncomputable def errProb {n M : Nat} (dict : Fin M → MonoFormula n) (k : Nat)
    (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℝ :=
  if f x = true then 1 - trueProb dict k x else trueProb dict k x

/-- `errProb` equals the average disagreement indicator over `AmpTree M k`. -/
theorem errProb_eq_avg {n M : Nat} (hM : 0 < M) (dict : Fin M → MonoFormula n)
    (k : Nat) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    errProb dict k f x =
      (∑ t : AmpTree M k, if (AmpTree.toFormula dict t).eval x ≠ f x then (1 : ℝ) else 0) /
        (Fintype.card (AmpTree M k) : ℝ) := by
  have hNpos : (0 : ℝ) < (Fintype.card (AmpTree M k) : ℝ) := by
    exact_mod_cast card_ampTree_pos hM k
  have hNne : (Fintype.card (AmpTree M k) : ℝ) ≠ 0 := ne_of_gt hNpos
  unfold errProb trueProb
  cases hf : f x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    cases (AmpTree.toFormula dict t).eval x <;> simp
  · simp only [↓reduceIte]
    have hsum :
        (∑ t : AmpTree M k, if (AmpTree.toFormula dict t).eval x ≠ true then (1 : ℝ) else 0) =
          (Fintype.card (AmpTree M k) : ℝ) -
            (∑ t : AmpTree M k,
              if (AmpTree.toFormula dict t).eval x = true then (1 : ℝ) else 0) := by
      have hpt : ∀ t : AmpTree M k,
          (if (AmpTree.toFormula dict t).eval x ≠ true then (1 : ℝ) else 0) =
            1 - (if (AmpTree.toFormula dict t).eval x = true then (1 : ℝ) else 0) := by
        intro t; cases (AmpTree.toFormula dict t).eval x <;> norm_num
      simp_rw [hpt]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hsum, sub_div, div_self hNne]

/-- **Probabilistic Method Union Bound (`valiant84_probabilistic_existence`):**
If a nonempty atomic leaf dictionary `dict` achieves per-input error probability strictly below
`2^{-n}` on every input `x : Fin n → Bool` at height `k`, then there exists a deterministic
monotone formula `φ : MonoFormula n` computing `f` identically on all `2 ^ n` inputs, with exact
leaf count `4 ^ k` and exact depth `2 * k`. -/
theorem valiant84_probabilistic_existence {n M k : Nat} (hM : 0 < M)
    (dict : Fin M → MonoFormula n) (hdict : IsAtomicDict dict)
    (f : (Fin n → Bool) → Bool)
    (herr : ∀ x : Fin n → Bool, errProb dict k f x < ((1 : ℝ) / 2) ^ n) :
    ∃ φ : MonoFormula n,
      (∀ x : Fin n → Bool, φ.eval x = f x) ∧
      φ.leafSize = 4 ^ k ∧
      φ.depth = 2 * k := by
  have hNpos : (0 : ℝ) < (Fintype.card (AmpTree M k) : ℝ) := by
    exact_mod_cast card_ampTree_pos hM k
  have huniv_ne : (Finset.univ : Finset (Fin n → Bool)).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  have hsum_lt_one : (∑ x : Fin n → Bool, errProb dict k f x) < 1 := by
    have hlt :
        (∑ x : Fin n → Bool, errProb dict k f x) <
          ∑ _x : Fin n → Bool, ((1 : ℝ) / 2) ^ n :=
      Finset.sum_lt_sum_of_nonempty huniv_ne (fun x _ => herr x)
    have hrhs : (∑ _x : Fin n → Bool, ((1 : ℝ) / 2) ^ n) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      rw [← mul_pow]
      norm_num
    linarith
  have hswap :
      (∑ x : Fin n → Bool, errProb dict k f x) =
        (∑ t : AmpTree M k,
          ∑ x : Fin n → Bool,
            if (AmpTree.toFormula dict t).eval x ≠ f x then (1 : ℝ) else 0) /
          (Fintype.card (AmpTree M k) : ℝ) := by
    simp_rw [errProb_eq_avg hM dict k f, div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_comm]
  rw [hswap, div_lt_one hNpos] at hsum_lt_one
  have hex : ∃ t : AmpTree M k,
      ∀ x : Fin n → Bool, (AmpTree.toFormula dict t).eval x = f x := by
    by_contra hnone
    have hge_one : ∀ t : AmpTree M k,
        (1 : ℝ) ≤ ∑ x : Fin n → Bool,
          if (AmpTree.toFormula dict t).eval x ≠ f x then (1 : ℝ) else 0 := by
      intro t
      have hbad : ∃ x : Fin n → Bool, (AmpTree.toFormula dict t).eval x ≠ f x := by
        by_contra hall
        exact hnone ⟨t, fun x => by
          by_contra hne
          exact hall ⟨x, hne⟩⟩
      obtain ⟨x₀, hx₀⟩ := hbad
      let g : (Fin n → Bool) → ℝ :=
        fun x => if (AmpTree.toFormula dict t).eval x ≠ f x then (1 : ℝ) else 0
      calc (1 : ℝ) = g x₀ := by simp [g, hx₀]
        _ ≤ ∑ x : Fin n → Bool, g x :=
            Finset.single_le_sum (fun x _ => by dsimp only [g]; split_ifs <;> norm_num)
              (Finset.mem_univ x₀)
    have hsum_ge :
        (Fintype.card (AmpTree M k) : ℝ) ≤
          ∑ t : AmpTree M k,
            ∑ x : Fin n → Bool,
              if (AmpTree.toFormula dict t).eval x ≠ f x then (1 : ℝ) else 0 := by
      calc (Fintype.card (AmpTree M k) : ℝ)
          = ∑ _t : AmpTree M k, (1 : ℝ) := by simp
        _ ≤ ∑ t : AmpTree M k,
              ∑ x : Fin n → Bool,
                if (AmpTree.toFormula dict t).eval x ≠ f x then (1 : ℝ) else 0 :=
            Finset.sum_le_sum (fun t _ => hge_one t)
    linarith
  obtain ⟨t, ht⟩ := hex
  exact ⟨AmpTree.toFormula dict t, ht,
    AmpTree.toFormula_leafSize hdict t, AmpTree.toFormula_depth hdict t⟩

/-! ## Section 4: Calibrated Leaf Dictionary for General Thresholds `Th_t^n` -/

/-- Number of `const true` copies in the `16 * n`-element leaf pool calibrated to place threshold
`t` squarely straddling `goldenAlpha`. -/
noncomputable def thresholdTrueCopies (n t : Nat) : Nat :=
  Nat.floor (16 * (n : ℝ) * goldenAlpha) + 2 - 4 * t

/-- Bounds on `Nat.floor (16 * n * goldenAlpha)` for `1 ≤ n`. -/
theorem floor_16n_alpha_bounds {n : Nat} (hn : 1 ≤ n) :
    6 * n ≤ Nat.floor (16 * (n : ℝ) * goldenAlpha) ∧
    Nat.floor (16 * (n : ℝ) * goldenAlpha) ≤ 7 * n := by
  have ⟨hlo, hhi⟩ := goldenAlpha_bounds
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : (6 * n : ℝ) ≤ 16 * (n : ℝ) * goldenAlpha := by nlinarith
  have h2 : 16 * (n : ℝ) * goldenAlpha < (7 * n : ℝ) + 1 := by nlinarith
  constructor
  · exact Nat.le_floor (by exact_mod_cast h1)
  · have hlt : Nat.floor (16 * (n : ℝ) * goldenAlpha) < 7 * n + 1 :=
      (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast h2)
    omega

/-- Range check ensuring the leaf pool counts fit inside `16 * n` without underflow or overflow. -/
theorem thresholdTrueCopies_bounds {n t : Nat} (hn : 1 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n) :
    4 * t ≤ Nat.floor (16 * (n : ℝ) * goldenAlpha) + 2 ∧
    4 * n + thresholdTrueCopies n t ≤ 16 * n := by
  have ⟨hlo, hhi⟩ := floor_16n_alpha_bounds hn
  unfold thresholdTrueCopies
  omega

/-- The `16 * n`-element atomic leaf dictionary for threshold `t` on `n` variables:
- indices `0 .. 4n - 1`: four copies of each input variable `x_0, ..., x_{n-1}`,
- indices `4n .. 4n + B - 1`: `B = thresholdTrueCopies n t` copies of `const true`,
- remaining indices: `const false`. -/
noncomputable def thresholdLeafDict (n t : Nat) (hn : 1 ≤ n) :
    Fin (16 * n) → MonoFormula n := fun j =>
  if j.val < 4 * n then
    .var ⟨j.val % n, Nat.mod_lt j.val (by omega)⟩
  else if j.val < 4 * n + thresholdTrueCopies n t then
    .const true
  else
    .const false

/-- Every entry of `thresholdLeafDict` is an atomic leaf (size `1`, depth `0`). -/
theorem thresholdLeafDict_atomic (n t : Nat) (hn : 1 ≤ n) :
    IsAtomicDict (thresholdLeafDict n t hn) := by
  intro j
  unfold thresholdLeafDict
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- Exact count of variable leaves evaluating to `true` in the first `4 * n` slots. -/
private theorem sum_var_slots {n : Nat} (hn : 1 ≤ n) (x : Fin n → Bool) :
    (∑ j : Fin (16 * n),
        if j.val < 4 * n then
          (if x ⟨j.val % n, Nat.mod_lt j.val (by omega)⟩ = true then (1 : ℝ) else 0)
        else 0) =
      ((4 * hammingWeight x : Nat) : ℝ) := by
  let S : Finset (Fin (16 * n)) := Finset.univ.filter (fun j : Fin (16 * n) => j.val < 4 * n)
  have h1 :
      (∑ j : Fin (16 * n),
          if j.val < 4 * n then
            (if x ⟨j.val % n, Nat.mod_lt j.val (by omega)⟩ = true then (1 : ℝ) else 0)
          else 0) =
        ∑ j ∈ S,
          if x ⟨j.val % n, Nat.mod_lt j.val (by omega)⟩ = true then (1 : ℝ) else 0 := by
    rw [Finset.sum_filter]
  rw [h1]
  let f : Fin 4 × Fin n → Fin (16 * n) :=
    fun p => ⟨p.1.val * n + p.2.val, by
      have hp1 : p.1.val < 4 := p.1.isLt
      have hp2 : p.2.val < n := p.2.isLt
      nlinarith⟩
  have hbij :
      (∑ j ∈ S,
          if x ⟨j.val % n, Nat.mod_lt j.val (by omega)⟩ = true then (1 : ℝ) else 0) =
        ∑ p : Fin 4 × Fin n, if x p.2 = true then (1 : ℝ) else 0 := by
    symm
    refine Finset.sum_bij (fun p _ => f p) ?_ ?_ ?_ ?_
    · intro p _
      simp only [S, f, Finset.mem_filter, Finset.mem_univ, true_and]
      have hp1 : p.1.val < 4 := p.1.isLt
      have hp2 : p.2.val < n := p.2.isLt
      nlinarith
    · intro p₁ _ p₂ _ heq
      have hval : p₁.1.val * n + p₁.2.val = p₂.1.val * n + p₂.2.val := congrArg Fin.val heq
      have hmod1 : (p₁.1.val * n + p₁.2.val) % n = p₁.2.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p₁.2.isLt]
      have hmod2 : (p₂.1.val * n + p₂.2.val) % n = p₂.2.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p₂.2.isLt]
      have h2 : p₁.2 = p₂.2 := Fin.ext (by rw [← hmod1, hval, hmod2])
      have h1' : p₁.1.val = p₂.1.val := by
        have h2v : p₁.2.val = p₂.2.val := congrArg Fin.val h2
        have hmul : p₁.1.val * n = p₂.1.val * n := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
      exact Prod.ext (Fin.ext h1') h2
    · intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hq : j.val / n < 4 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      refine ⟨(⟨j.val / n, hq⟩, ⟨j.val % n, Nat.mod_lt j.val (by omega)⟩),
        Finset.mem_univ _, Fin.ext ?_⟩
      simp only [f]
      have hdm := Nat.div_add_mod j.val n
      rw [Nat.mul_comm]
      exact hdm
    · intro p _
      have hmod : (p.1.val * n + p.2.val) % n = p.2.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
      have hfin : (⟨(p.1.val * n + p.2.val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = p.2 :=
        Fin.ext hmod
      simp only [f, hfin]
  rw [hbij, Fintype.sum_prod_type]
  have hinner : (∑ r : Fin n, if x r = true then (1 : ℝ) else 0) = (hammingWeight x : ℝ) := by
    unfold hammingWeight
    rw [Finset.sum_boole]
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Exact count of `const true` slots in `[4 * n, 4 * n + B)`. -/
private theorem sum_const_true_slots {n B : Nat} (hB : 4 * n + B ≤ 16 * n) :
    (∑ j : Fin (16 * n),
        if ¬ j.val < 4 * n ∧ j.val < 4 * n + B then (1 : ℝ) else 0) = (B : ℝ) := by
  let S : Finset (Fin (16 * n)) :=
    Finset.univ.filter (fun j : Fin (16 * n) => ¬ j.val < 4 * n ∧ j.val < 4 * n + B)
  have h1 :
      (∑ j : Fin (16 * n),
          if ¬ j.val < 4 * n ∧ j.val < 4 * n + B then (1 : ℝ) else 0) =
        ∑ _j ∈ S, (1 : ℝ) := by
    rw [Finset.sum_filter]
  rw [h1]
  have hbij : (∑ _j ∈ S, (1 : ℝ)) = ∑ _u : Fin B, (1 : ℝ) := by
    symm
    refine Finset.sum_bij (fun u _ => (⟨4 * n + u.val, by omega⟩ : Fin (16 * n))) ?_ ?_ ?_ ?_
    · intro u _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro u₁ _ u₂ _ heq
      have hval : 4 * n + u₁.val = 4 * n + u₂.val := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.val - 4 * n, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      simp; omega
    · intro _ _; rfl
  rw [hbij]
  simp

/-- **Exact Initial Leaf Acceptance Probability (`thresholdLeafDict_trueProb`):**
For every `1 ≤ t ≤ n` and every input `x : Fin n → Bool`,
`trueProb (thresholdLeafDict n t hn) 0 x = (4 * hammingWeight x + B) / (16 * n)`. -/
theorem thresholdLeafDict_trueProb {n t : Nat} (hn : 1 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (x : Fin n → Bool) :
    trueProb (thresholdLeafDict n t hn) 0 x =
      ((4 * hammingWeight x + thresholdTrueCopies n t : Nat) : ℝ) / ((16 * n : Nat) : ℝ) := by
  have ⟨_, hfit⟩ := thresholdTrueCopies_bounds hn ht1 htn
  unfold trueProb
  have hcard : Fintype.card (AmpTree (16 * n) 0) = 16 * n := by
    rw [card_ampTree]; simp
  rw [hcard]
  congr 1
  change (∑ j : Fin (16 * n),
      if (thresholdLeafDict n t hn j).eval x = true then (1 : ℝ) else 0) = _
  have hsplit : ∀ j : Fin (16 * n),
      (if (thresholdLeafDict n t hn j).eval x = true then (1 : ℝ) else 0) =
        (if j.val < 4 * n then
          (if x ⟨j.val % n, Nat.mod_lt j.val (by omega)⟩ = true then (1 : ℝ) else 0)
        else 0) +
        (if ¬ j.val < 4 * n ∧ j.val < 4 * n + thresholdTrueCopies n t then (1 : ℝ) else 0) := by
    intro j
    unfold thresholdLeafDict
    by_cases h1 : j.val < 4 * n
    · simp [h1, MonoFormula.eval]
    · by_cases h2 : j.val < 4 * n + thresholdTrueCopies n t
      · simp [h1, h2, MonoFormula.eval]
      · simp [h1, h2, MonoFormula.eval]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, sum_var_slots hn x, sum_const_true_slots hfit]
  push_cast
  ring

/-- **Lower Separation (`thresholdLeafDict_gap_below`):**
Every input with `hammingWeight x < t` has initial leaf probability at least `1 / (16 * n)` below
`goldenAlpha`. -/
theorem thresholdLeafDict_gap_below {n t : Nat} (hn : 1 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    {x : Fin n → Bool} (hx : hammingWeight x < t) :
    1 / (16 * (n : ℝ)) ≤ goldenAlpha - trueProb (thresholdLeafDict n t hn) 0 x := by
  rw [thresholdLeafDict_trueProb hn ht1 htn x]
  have ⟨hsub_ok, _⟩ := thresholdTrueCopies_bounds hn ht1 htn
  set K : Nat := Nat.floor (16 * (n : ℝ) * goldenAlpha)
  have hK_le : (K : ℝ) ≤ 16 * (n : ℝ) * goldenAlpha :=
    Nat.floor_le (by have := goldenAlpha_mem_Ioo.1; positivity)
  have hnum_le : 4 * hammingWeight x + thresholdTrueCopies n t + 2 ≤ K := by
    unfold thresholdTrueCopies
    omega
  have hnum_real :
      ((4 * hammingWeight x + thresholdTrueCopies n t : Nat) : ℝ) + 2 ≤ (K : ℝ) := by
    exact_mod_cast hnum_le
  have h16n : (0 : ℝ) < (16 * (n : ℝ)) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcast16n : ((16 * n : Nat) : ℝ) = 16 * (n : ℝ) := by push_cast; ring
  rw [hcast16n]
  have hdiff :
      2 / (16 * (n : ℝ)) ≤
        goldenAlpha - ((4 * hammingWeight x + thresholdTrueCopies n t : Nat) : ℝ) /
          (16 * (n : ℝ)) := by
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ h16n]
    linarith
  have h12 : 1 / (16 * (n : ℝ)) ≤ 2 / (16 * (n : ℝ)) := by
    apply div_le_div_of_nonneg_right (by norm_num) (le_of_lt h16n)
  linarith

/-- **Upper Separation (`thresholdLeafDict_gap_above`):**
Every input with `t ≤ hammingWeight x` has initial leaf probability at least `1 / (16 * n)` above
`goldenAlpha`. -/
theorem thresholdLeafDict_gap_above {n t : Nat} (hn : 1 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    {x : Fin n → Bool} (hx : t ≤ hammingWeight x) :
    1 / (16 * (n : ℝ)) ≤ trueProb (thresholdLeafDict n t hn) 0 x - goldenAlpha := by
  rw [thresholdLeafDict_trueProb hn ht1 htn x]
  have ⟨hsub_ok, _⟩ := thresholdTrueCopies_bounds hn ht1 htn
  set K : Nat := Nat.floor (16 * (n : ℝ) * goldenAlpha)
  have hK_gt : 16 * (n : ℝ) * goldenAlpha < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnum_ge : K + 2 ≤ 4 * hammingWeight x + thresholdTrueCopies n t := by
    unfold thresholdTrueCopies
    omega
  have hnum_real :
      (K : ℝ) + 2 ≤ ((4 * hammingWeight x + thresholdTrueCopies n t : Nat) : ℝ) := by
    exact_mod_cast hnum_ge
  have h16n : (0 : ℝ) < (16 * (n : ℝ)) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcast16n : ((16 * n : Nat) : ℝ) = 16 * (n : ℝ) := by push_cast; ring
  rw [hcast16n, le_sub_iff_add_le, add_comm, le_div_iff₀ h16n]
  have hmul : (goldenAlpha + 1 / (16 * (n : ℝ))) * (16 * (n : ℝ)) =
      16 * (n : ℝ) * goldenAlpha + 1 := by
    field_simp [ne_of_gt h16n]
  linarith

/-- **Per-Input Error Below `2^{-n}` for Calibrated Amplification Trees:**
When `(k₁, k₂)` satisfy the Phase-1 and Phase-2 amplification conditions for `n`, every input
`x : Fin n → Bool` has error probability strictly below `2^{-n}` for `thresholdFn n t`. -/
theorem thresholdLeafDict_errProb_lt {n t k₁ k₂ : Nat}
    (hn : 1 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hboost : (1 : ℝ) / 8 ≤ ((61 : ℝ) / 40) ^ k₁ * (1 / (16 * (n : ℝ))))
    (hm : n ≤ 2 ^ k₂) (x : Fin n → Bool) :
    errProb (thresholdLeafDict n t hn) (k₁ + valiantMidSteps + k₂) (thresholdFn n t) x <
      ((1 : ℝ) / 2) ^ n := by
  have hM : 0 < 16 * n := by omega
  unfold errProb
  rw [trueProb_eq_iterate hM (thresholdLeafDict n t hn) (k₁ + valiantMidSteps + k₂) x]
  have hmem := trueProb_mem_unit (thresholdLeafDict n t hn) 0 x
  by_cases hx : t ≤ hammingWeight x
  · have hfn : thresholdFn n t x = true := by simp [thresholdFn, hx]
    simp only [hfn, ↓reduceIte]
    exact valiantMap_three_phase_above hmem.2
      (thresholdLeafDict_gap_above hn ht1 htn hx) hboost hm
  · have hfn : thresholdFn n t x = false := by simp [thresholdFn, hx]
    simp only [hfn, Bool.false_eq_true, ↓reduceIte]
    exact valiantMap_three_phase_below hmem.1
      (thresholdLeafDict_gap_below hn ht1 htn (by omega)) hboost hm

end PNP.Valiant84
