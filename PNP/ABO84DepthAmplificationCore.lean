/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ABO84ProbAC0CircuitCore

/-!
# Constant-Depth Error Amplification and Adleman Derandomization (`PNP.ABO84DepthAmplificationCore`)

This module proves the core constant-depth error amplification and non-uniform derandomization
theorems of Miklós Ajtai & Michael Ben-Or, *A theorem on probabilistic constant depth computations*,
*16th ACM STOC*, pp. 471–474, 1984 (`doi:10.1145/800057.808715`), using strictly elementary
rational inequalities (Bernoulli's inequality and finite counting):

1. **Elementary `ℚ` Bernoulli & Power Tail Bounds**:
   - `bernoulli_add_le`, `bernoulli_sub_le`, `one_sub_pow_le_inv_bernoulli`,
     `one_sub_inv_pow_self_le_half`, and `one_sub_inv_pow_mul_le_two_pow`.
2. **Stage 1 — One-Sided Error Amplification (`1/q → 1 - 2^{-m}` in `+1` Depth)**:
   - `oneSidedAmp m q C := repOR (m * q) C` amplifies any `OneSidedErr C L (1 / q)` to error
     `≤ 2 ^ (-m)` in depth `≤ C.depth + 1` and size `m * q * C.size + 1` (`abo84_one_sided_amplification`).
3. **Stage 2 — Two-Sided Error Amplification Without Exact Majority**:
   - **Step A (`gapShiftToThreeQuarters`)**: Given `p₁ - p₀ ≥ δ > 0`, a single `repAND k` layer
     followed by a single `repOR a` layer (`+2` depth) creates a `15x` multiplicative ratio and maps
     `(p₀, p₁)` cleanly into `(≤ 1/4, ≥ 3/4)`.
   - **Step B (`ampThreeQuarter`)**: Starting from `(≤ 1/4, ≥ 3/4)`, an `OR`-of-`AND`-of-`OR`
     circuit (`+3` depth, `O(m^4 · (C.size + 1))` size) amplifies both sides to
     `(≤ 2 ^ (-m), ≥ 1 - 2 ^ (-m))`, while its inner `AND`-of-`OR` layer achieves
     `(≤ 4 ^ (-m), ≥ 7/8)` in `+2` depth (`ampTwoLayerHalf`).
   - Packaged into `abo84_const_gap_amplification`, `abo84_mult_poly_gap_amplification`,
     `abo84_poly_gap_amplification`, and the concrete `AND_4(OR_3)` witness `abo84_and4_or3_check`.
4. **Stage 3 — Adleman Non-Uniform Union Bound (`abo84_derandomize_promise`, `abo84_derandomize_via_union_bound`)**:
   - Whenever error is `< 2 ^ (-n)` on all promise (or total) `n`-bit inputs, double counting over
     `{0, 1}^n × {0, 1}^r` yields a single coin vector `ρ*` whose hardwired circuit `C.fixCoins ρ*`
     computes the target deterministically in the exact same depth and size.
-/

set_option autoImplicit false

namespace PNP.ABO84DepthAmplificationCore

open scoped BigOperators
open PNP.ABO84ProbAC0CircuitCore

/-! ## Section 1: Elementary Rational (`ℚ`) Bernoulli and Power Inequalities -/

section RatInequalities

/-- Bernoulli's inequality for positive additive step: `1 + k * x ≤ (1 + x) ^ k` when `0 ≤ x`. -/
theorem bernoulli_add_le {x : ℚ} (hx : 0 ≤ x) (k : Nat) :
    1 + (k : ℚ) * x ≤ (1 + x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h1x : 0 ≤ 1 + x := by linarith
      have hmul : (1 + (k : ℚ) * x) * (1 + x) ≤ (1 + x) ^ k * (1 + x) :=
        mul_le_mul_of_nonneg_right ih h1x
      have hsq : 0 ≤ (k : ℚ) * (x * x) := by positivity
      have hexp : (1 + (k : ℚ) * x) * (1 + x) =
          1 + ((k + 1 : Nat) : ℚ) * x + (k : ℚ) * (x * x) := by
        push_cast; ring
      rw [pow_succ]
      nlinarith

/-- Bernoulli's inequality for bounded subtractive step: `1 - k * x ≤ (1 - x) ^ k` when
`0 ≤ x ≤ 1`. -/
theorem bernoulli_sub_le {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : Nat) :
    1 - (k : ℚ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h1x : 0 ≤ 1 - x := by linarith
      have hmul : (1 - (k : ℚ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
        mul_le_mul_of_nonneg_right ih h1x
      have hsq : 0 ≤ (k : ℚ) * (x * x) := by positivity
      have hexp : (1 - (k : ℚ) * x) * (1 - x) =
          1 - ((k + 1 : Nat) : ℚ) * x + (k : ℚ) * (x * x) := by
        push_cast; ring
      rw [pow_succ]
      nlinarith

/-- Finite union bound on `repOR`: `1 - (1 - x) ^ k ≤ k * x` for `0 ≤ x ≤ 1`. -/
theorem one_sub_one_sub_pow_le {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : Nat) :
    1 - (1 - x) ^ k ≤ (k : ℚ) * x := by
  linarith [bernoulli_sub_le hx0 hx1 k]

/-- Hyperbolic decay bound via Bernoulli: `(1 - x) ^ k ≤ 1 / (1 + k * x)` for `0 ≤ x ≤ 1`. -/
theorem one_sub_pow_le_inv_bernoulli {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : Nat) :
    (1 - x) ^ k ≤ 1 / (1 + (k : ℚ) * x) := by
  have h1x : 0 ≤ 1 - x := by linarith
  have h1px : 0 ≤ 1 + x := by linarith
  have hprod_le : (1 - x) * (1 + x) ≤ 1 := by nlinarith [sq_nonneg x]
  have hprod_nn : 0 ≤ (1 - x) * (1 + x) := mul_nonneg h1x h1px
  have hpow_le : ((1 - x) * (1 + x)) ^ k ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hprod_nn hprod_le k
  rw [mul_pow] at hpow_le
  have hbern := bernoulli_add_le hx0 k
  have hk_nn : 0 ≤ (1 - x) ^ k := pow_nonneg h1x k
  have hden_pos : 0 < 1 + (k : ℚ) * x := by positivity
  have hle1 : (1 - x) ^ k * (1 + (k : ℚ) * x) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hbern hk_nn) hpow_le
  exact (le_div_iff₀ hden_pos).mpr hle1

/-- Key halving lemma: `(1 - 1 / q) ^ q ≤ 1 / 2` for every `q ≥ 1`. -/
theorem one_sub_inv_pow_self_le_half {q : Nat} (hq : 1 ≤ q) :
    (1 - (1 : ℚ) / (q : ℚ)) ^ q ≤ (1 : ℚ) / 2 := by
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  have hx0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  have hx1 : (1 : ℚ) / (q : ℚ) ≤ 1 := by
    rw [div_le_one hq_pos]
    exact_mod_cast hq
  have h := one_sub_pow_le_inv_bernoulli hx0 hx1 q
  have hq_ne : (q : ℚ) ≠ 0 := hq_pos.ne'
  have heq : (1 : ℚ) + (q : ℚ) * (q : ℚ)⁻¹ = 2 := by
    field_simp [hq_ne]
    ring
  rw [one_div] at h ⊢
  rwa [heq] at h

/-- Exponentially small error bound in `ℚ`: `(1 - 1 / q) ^ (m * q) ≤ 1 / 2 ^ m` for `q ≥ 1`. -/
theorem one_sub_inv_pow_mul_le_two_pow {q : Nat} (hq : 1 ≤ q) (m : Nat) :
    (1 - (1 : ℚ) / (q : ℚ)) ^ (m * q) ≤ (1 : ℚ) / (2 ^ m) := by
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  have hx1 : (1 : ℚ) / (q : ℚ) ≤ 1 := by
    rw [div_le_one hq_pos]
    exact_mod_cast hq
  have hnn : 0 ≤ (1 - (1 : ℚ) / (q : ℚ)) ^ q := pow_nonneg (by linarith) q
  rw [Nat.mul_comm m q, pow_mul]
  have hpow := pow_le_pow_left₀ hnn (one_sub_inv_pow_self_le_half hq) m
  simpa [one_div_pow] using hpow

/-- Elementary bound `m ≤ 2 ^ m` for all `m : Nat`. -/
theorem nat_le_two_pow (m : Nat) : m ≤ 2 ^ m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- Floor of a non-negative rational computed directly from numerator and denominator. -/
def ratFloor (x : ℚ) : Nat :=
  if 0 ≤ x then x.num.toNat / x.den else 0

/-- `ratFloor x ≤ x` and `x < ratFloor x + 1` whenever `0 ≤ x : ℚ`. -/
theorem ratFloor_spec {x : ℚ} (hx : 0 ≤ x) :
    (ratFloor x : ℚ) ≤ x ∧ x < (ratFloor x : ℚ) + 1 := by
  unfold ratFloor
  simp only [hx, ↓reduceIte]
  have hnum_nn : 0 ≤ x.num := Rat.num_nonneg.mpr hx
  have hden_pos : 0 < x.den := x.den_nz |> Nat.pos_of_ne_zero
  have hnum_eq : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg hnum_nn
  have hx_eq : x = (x.num.toNat : ℚ) / (x.den : ℚ) := by
    have h1 := (Rat.num_div_den x).symm
    have h2 : (x.num : ℚ) = (x.num.toNat : ℚ) := by exact_mod_cast hnum_eq.symm
    rwa [h2] at h1
  have hden_qpos : (0 : ℚ) < (x.den : ℚ) := Nat.cast_pos.mpr hden_pos
  have hnat_le : (x.num.toNat / x.den) * x.den ≤ x.num.toNat :=
    Nat.div_mul_le_self x.num.toNat x.den
  have hnat_lt : x.num.toNat < (x.num.toNat / x.den + 1) * x.den := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hdiv := Nat.div_add_mod x.num.toNat x.den
    have hmod := Nat.mod_lt x.num.toNat hden_pos
    rw [Nat.mul_comm x.den (x.num.toNat / x.den)] at hdiv
    omega
  constructor
  · conv_rhs => rw [hx_eq]
    rw [le_div_iff₀ hden_qpos]
    exact_mod_cast hnat_le
  · conv_lhs => rw [hx_eq]
    rw [div_lt_iff₀ hden_qpos]
    exact_mod_cast hnat_lt

/-- Every positive rational `δ > 0` dominates `1 / q` for an explicit `q ≥ 1`. -/
theorem exists_inv_nat_le_of_pos {δ : ℚ} (hδ : 0 < δ) :
    ∃ q : Nat, 1 ≤ q ∧ (1 : ℚ) / (q : ℚ) ≤ δ := by
  refine ⟨δ.den, Nat.pos_of_ne_zero δ.den_nz, ?_⟩
  have hnum_pos : (1 : Int) ≤ δ.num := Rat.num_pos.mpr hδ
  have hnum_q : (1 : ℚ) ≤ (δ.num : ℚ) := by exact_mod_cast hnum_pos
  have hden_pos : (0 : ℚ) < (δ.den : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero δ.den_nz)
  conv_rhs => rw [← Rat.num_div_den δ]
  exact div_le_div_of_nonneg_right hnum_q hden_pos.le

end RatInequalities

/-! ## Section 2: Stage 1 — One-Sided Error Amplification in `+1` Depth -/

section Stage1OneSided

/-- Single-layer unbounded fan-in `OR` amplifier of `m * q` independent copies. -/
def oneSidedAmp (m q : Nat) {n r : Nat} (C : ProbAC0 n r) : ProbAC0 n ((m * q) * r) :=
  repOR (m * q) C

/-- `oneSidedAmp m q C` preserves well-formedness. -/
theorem oneSidedAmp_wellFormed (m q : Nat) {n r : Nat} {C : ProbAC0 n r} (hwf : C.WellFormed) :
    (oneSidedAmp m q C).WellFormed :=
  repOR_wellFormed (m * q) hwf

/-- `oneSidedAmp m q C` increases depth by at most `1`. -/
theorem oneSidedAmp_depth_le (m q : Nat) {n r : Nat} {C : ProbAC0 n r} (hwf : C.WellFormed) :
    (oneSidedAmp m q C).depth ≤ C.depth + 1 :=
  repOR_depth_le (m * q) hwf

/-- Exact gate count of `oneSidedAmp m q C`. -/
theorem oneSidedAmp_size (m q : Nat) {n r : Nat} {C : ProbAC0 n r} (hwf : C.WellFormed) :
    (oneSidedAmp m q C).size = m * q * C.size + 1 :=
  repOR_size (m * q) hwf

/-- Quantitative one-sided amplification specification for threshold `1 / q`. -/
theorem oneSidedAmp_spec (m q : Nat) (hq : 1 ≤ q) {n r : Nat} {C : ProbAC0 n r}
    (hwf : C.WellFormed) {L : (Fin n → Bool) → Bool}
    (herr : OneSidedErr C L ((1 : ℚ) / (q : ℚ))) :
    TwoSidedErr (oneSidedAmp m q C) L 0 (1 - (1 : ℚ) / (2 ^ m)) ∧
    OneSidedErr (oneSidedAmp m q C) L (1 - (1 : ℚ) / (2 ^ m)) := by
  have hmain : ∀ x : Fin n → Bool,
      (L x = true → 1 - (1 : ℚ) / (2 ^ m) ≤ accProb (oneSidedAmp m q C) x) ∧
      (L x = false → accProb (oneSidedAmp m q C) x = 0) := by
    intro x
    unfold oneSidedAmp
    rw [accProb_repOR (m * q) hwf x]
    constructor
    · intro hx
      have hp := (herr x).1 hx
      have h1 : 1 - accProb C x ≤ 1 - (1 : ℚ) / (q : ℚ) := by linarith
      have hnn : 0 ≤ 1 - accProb C x := by linarith [accProb_le_one C x]
      have hpow : (1 - accProb C x) ^ (m * q) ≤ (1 - (1 : ℚ) / (q : ℚ)) ^ (m * q) :=
        pow_le_pow_left₀ hnn h1 (m * q)
      linarith [one_sub_inv_pow_mul_le_two_pow hq m]
    · intro hx
      have hp := (herr x).2 hx
      rw [hp, sub_zero, one_pow, sub_self]
  exact ⟨fun x => ⟨(hmain x).1, fun hx => le_of_eq ((hmain x).2 hx)⟩, hmain⟩

/-- **Stage 1 (`abo84_one_sided_amplification`):**
Any `OneSidedErr C L δ` (`δ > 0`) amplifies in `+1` depth and `O(m · δ⁻¹ · C.size)` gates to
false-negative error `≤ 2 ^ (-m)` and zero false-positive error. -/
theorem abo84_one_sided_amplification {n r : Nat} {C : ProbAC0 n r} (hwf : C.WellFormed)
    {L : (Fin n → Bool) → Bool} {δ : ℚ} (hδ : 0 < δ) (herr : OneSidedErr C L δ) (m : Nat) :
    ∃ (q : Nat) (C' : ProbAC0 n ((m * q) * r)),
      1 ≤ q ∧ (1 : ℚ) / (q : ℚ) ≤ δ ∧
      C'.WellFormed ∧ C'.depth ≤ C.depth + 1 ∧ C'.size = m * q * C.size + 1 ∧
      OneSidedErr C' L (1 - (1 : ℚ) / (2 ^ m)) := by
  obtain ⟨q, hq, hinv⟩ := exists_inv_nat_le_of_pos hδ
  have herr' : OneSidedErr C L ((1 : ℚ) / (q : ℚ)) := fun x =>
    ⟨fun hx => le_trans hinv ((herr x).1 hx), (herr x).2⟩
  refine ⟨q, oneSidedAmp m q C, hq, hinv, oneSidedAmp_wellFormed m q hwf,
    oneSidedAmp_depth_le m q hwf, oneSidedAmp_size m q hwf,
    (oneSidedAmp_spec m q hq hwf herr').2⟩

end Stage1OneSided

/-! ## Section 3: Stage 2A — Ratio Shift & Constant-Gap Reduction to `(1/4, 3/4)` -/

section Stage2ARatioShift

/-- Algebraic ratio-boosting lemma for `AND_k`: if `0 ≤ p₀`, `p₀ < p₁ ≤ 1`, `δ ≤ p₁ - p₀`
(`0 < δ`), and `14 ≤ k * δ`, then `15 * p₀ ^ k ≤ p₁ ^ k`. -/
theorem ratio_shift_and_algebra {p₀ p₁ δ : ℚ} (hp₀ : 0 ≤ p₀) (hp₁ : p₁ ≤ 1)
    (hδ : 0 < δ) (hgap : δ ≤ p₁ - p₀) {k : Nat} (hk : 14 ≤ (k : ℚ) * δ) :
    15 * p₀ ^ k ≤ p₁ ^ k := by
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq] at hk
    norm_num at hk
  rcases eq_or_lt_of_le hp₀ with rfl | hp₀_pos
  · rw [zero_pow (Nat.ne_of_gt hk_pos), mul_zero]
    exact pow_nonneg (by linarith) k
  · have hp₀_le1 : p₀ ≤ 1 := by linarith
    have hdiv : δ ≤ (p₁ - p₀) / p₀ := by
      rw [le_div_iff₀ hp₀_pos]
      have h1 : δ * p₀ ≤ δ := mul_le_of_le_one_right hδ.le hp₀_le1
      exact le_trans h1 hgap
    have hratio : (1 + δ) ≤ p₁ / p₀ := by
      have hsub : p₁ / p₀ = 1 + (p₁ - p₀) / p₀ := by
        field_simp [hp₀_pos.ne']
        ring
      linarith
    have hbern : (15 : ℚ) ≤ (1 + δ) ^ k := by
      linarith [bernoulli_add_le hδ.le k]
    have hpow_ratio : (15 : ℚ) ≤ (p₁ / p₀) ^ k :=
      le_trans hbern (pow_le_pow_left₀ (by linarith) hratio k)
    have hp₀_pow_pos : 0 < p₀ ^ k := pow_pos hp₀_pos k
    rw [div_pow, le_div_iff₀ hp₀_pow_pos] at hpow_ratio
    exact hpow_ratio

/-- Single `OR_a` layer maps any `15`-fold ratio `(p₀', p₁')` (`0 < p₁' ≤ 1`) to `(≤ 1/4, ≥ 3/4)`. -/
theorem ratio_to_three_quarters_or_algebra {p₀' p₁' : ℚ} (hp₀ : 0 ≤ p₀') (hp₁ : p₁' ≤ 1)
    (hp₁_pos : 0 < p₁') (hrat : 15 * p₀' ≤ p₁') :
    let a := if (1 : ℚ) / 2 ≤ p₁' then 2 else ratFloor (7 / (2 * p₁'))
    1 - (1 - p₀') ^ a ≤ (1 : ℚ) / 4 ∧ (3 : ℚ) / 4 ≤ 1 - (1 - p₁') ^ a := by
  intro a
  have hp₀_le1 : p₀' ≤ 1 := by linarith
  by_cases hhalf : (1 : ℚ) / 2 ≤ p₁'
  · have ha : a = 2 := by simp only [a, hhalf, ↓reduceIte]
    rw [ha]
    have hp₀_le : p₀' ≤ (1 : ℚ) / 15 := by linarith
    have h1 : 1 - (1 - p₀') ^ 2 ≤ 2 * p₀' := by
      simpa using one_sub_one_sub_pow_le hp₀ hp₀_le1 2
    have h2 : (1 - p₁') ^ 2 ≤ ((1 : ℚ) / 2) ^ 2 := by
      have hnn : 0 ≤ 1 - p₁' := by linarith
      exact pow_le_pow_left₀ hnn (by linarith) 2
    constructor <;> linarith
  · have hp₁_lt : p₁' < (1 : ℚ) / 2 := lt_of_not_ge hhalf
    have ha : a = ratFloor (7 / (2 * p₁')) := by simp only [a, hhalf, ↓reduceIte]
    rw [ha]
    have harg_nn : 0 ≤ 7 / (2 * p₁') := by positivity
    obtain ⟨hfl_le, hfl_lt⟩ := ratFloor_spec harg_nn
    have hmul_le : (ratFloor (7 / (2 * p₁')) : ℚ) * p₁' ≤ 7 / 2 := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * p₁')] at hfl_le
      linarith
    have hmul_gt : (7 : ℚ) / 2 - p₁' < (ratFloor (7 / (2 * p₁')) : ℚ) * p₁' := by
      rw [div_lt_iff₀ (by positivity : 0 < 2 * p₁')] at hfl_lt
      linarith
    have hmul_ge3 : (3 : ℚ) < (ratFloor (7 / (2 * p₁')) : ℚ) * p₁' := by linarith
    have hupper : 1 - (1 - p₀') ^ (ratFloor (7 / (2 * p₁'))) ≤ (1 : ℚ) / 4 := by
      have h1 := one_sub_one_sub_pow_le hp₀ hp₀_le1 (ratFloor (7 / (2 * p₁')))
      have h2 : (ratFloor (7 / (2 * p₁')) : ℚ) * p₀' ≤
          (ratFloor (7 / (2 * p₁')) : ℚ) * (p₁' / 15) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have h3 : (ratFloor (7 / (2 * p₁')) : ℚ) * (p₁' / 15) =
          ((ratFloor (7 / (2 * p₁')) : ℚ) * p₁') / 15 := by ring
      linarith
    have hlower : (3 : ℚ) / 4 ≤ 1 - (1 - p₁') ^ (ratFloor (7 / (2 * p₁'))) := by
      have h1 := one_sub_pow_le_inv_bernoulli hp₁_pos.le hp₁ (ratFloor (7 / (2 * p₁')))
      have h4 : (4 : ℚ) < 1 + (ratFloor (7 / (2 * p₁')) : ℚ) * p₁' := by linarith
      have hdiv : 1 / (1 + (ratFloor (7 / (2 * p₁')) : ℚ) * p₁') ≤ (1 : ℚ) / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    exact ⟨hupper, hlower⟩

/-- `+2`-depth `OR_a(AND_k)` circuit mapping `(p₀, p₁)` with `p₁ - p₀ ≥ δ > 0` into `(≤ 1/4, ≥ 3/4)`. -/
def gapShiftToThreeQuarters (δ p₁ : ℚ) {n r : Nat} (C : ProbAC0 n r) :
    ProbAC0 n (
      (let k := ratFloor (14 / δ) + 1
       let p₁' := p₁ ^ k
       let a := if (1 : ℚ) / 2 ≤ p₁' then 2 else ratFloor (7 / (2 * p₁'))
       a * (k * r))) :=
  let k := ratFloor (14 / δ) + 1
  let p₁' := p₁ ^ k
  let a := if (1 : ℚ) / 2 ≤ p₁' then 2 else ratFloor (7 / (2 * p₁'))
  repOR a (repAND k C)

/-- Well-formedness, depth, size, and `(1/4, 3/4)` promise guarantee for `gapShiftToThreeQuarters`. -/
theorem gapShiftToThreeQuarters_spec {n r : Nat} {C : ProbAC0 n r} (hwf : C.WellFormed)
    {Yes No : (Fin n → Bool) → Prop} {p₀ p₁ δ : ℚ} (hp₀ : 0 ≤ p₀) (hp₁ : p₁ ≤ 1)
    (hδ : 0 < δ) (hgap : δ ≤ p₁ - p₀)
    (herr : PromiseTwoSidedErr C Yes No p₀ p₁) :
    let k := ratFloor (14 / δ) + 1
    let p₁' := p₁ ^ k
    let a := if (1 : ℚ) / 2 ≤ p₁' then 2 else ratFloor (7 / (2 * p₁'))
    (gapShiftToThreeQuarters δ p₁ C).WellFormed ∧
    (gapShiftToThreeQuarters δ p₁ C).depth ≤ C.depth + 2 ∧
    (gapShiftToThreeQuarters δ p₁ C).size = a * (k * C.size + 1) + 1 ∧
    PromiseTwoSidedErr (gapShiftToThreeQuarters δ p₁ C) Yes No ((1 : ℚ) / 4) ((3 : ℚ) / 4) := by
  intro k p₁' a
  have hwf_and : (repAND k C).WellFormed := repAND_wellFormed k hwf
  refine ⟨repOR_wellFormed a hwf_and, ?_, ?_, ?_⟩
  · exact le_trans (repOR_depth_le a hwf_and) (Nat.add_le_add_right (repAND_depth_le k hwf) 1)
  · dsimp only [gapShiftToThreeQuarters]
    rw [repOR_size _ hwf_and, repAND_size _ hwf]
  · have harg_nn : 0 ≤ 14 / δ := by positivity
    have hk_gt : 14 / δ < (k : ℚ) := by
      have := (ratFloor_spec harg_nn).2
      dsimp only [k]; push_cast; linarith
    have hk_mul : 14 ≤ (k : ℚ) * δ := by
      have := (div_lt_iff₀ hδ).mp hk_gt
      linarith
    have hrat : 15 * p₀ ^ k ≤ p₁' :=
      ratio_shift_and_algebra hp₀ hp₁ hδ hgap hk_mul
    have hp₁_pos : 0 < p₁ := by linarith
    have hp₁'_pos : 0 < p₁' := pow_pos hp₁_pos k
    have hp₁'_le1 : p₁' ≤ 1 := pow_le_one₀ hp₁_pos.le hp₁
    have h34 := ratio_to_three_quarters_or_algebra (pow_nonneg hp₀ k) hp₁'_le1 hp₁'_pos hrat
    dsimp only at h34
    intro x
    have heval : accProb (gapShiftToThreeQuarters δ p₁ C) x =
        1 - (1 - (accProb C x) ^ k) ^ a := by
      unfold gapShiftToThreeQuarters
      dsimp only
      rw [accProb_repOR a hwf_and x, accProb_repAND k hwf x]
    rw [heval]
    constructor
    · intro hyes
      have hp := (herr x).1 hyes
      have hpow : p₁' ≤ (accProb C x) ^ k := pow_le_pow_left₀ hp₁_pos.le hp k
      have hsub : 1 - (accProb C x) ^ k ≤ 1 - p₁' := by linarith
      have hnn : 0 ≤ 1 - (accProb C x) ^ k := by
        linarith [pow_le_one₀ (n := k) (accProb_nonneg C x) (accProb_le_one C x)]
      have hpow2 : (1 - (accProb C x) ^ k) ^ a ≤ (1 - p₁') ^ a :=
        pow_le_pow_left₀ hnn hsub a
      linarith [h34.2]
    · intro hno
      have hp := (herr x).2 hno
      have hpow : (accProb C x) ^ k ≤ p₀ ^ k :=
        pow_le_pow_left₀ (accProb_nonneg C x) hp k
      have hsub : 1 - p₀ ^ k ≤ 1 - (accProb C x) ^ k := by linarith
      have hnn : 0 ≤ 1 - p₀ ^ k := by
        have hp₀_le1 : p₀ ≤ 1 := by linarith
        linarith [pow_le_one₀ (n := k) hp₀ hp₀_le1]
      have hpow2 : (1 - p₀ ^ k) ^ a ≤ (1 - (accProb C x) ^ k) ^ a :=
        pow_le_pow_left₀ hnn hsub a
      linarith [h34.1]

/-- Upper bound on the constant-gap inner repetition factor `a` when `(1 : ℚ) / Q ≤ p₁ ^ k`. -/
theorem ratioBoostFactor_le_of_inv {p₁' : ℚ} {Q : Nat} (hQ : 1 ≤ Q) (hp₁_pos : 0 < p₁')
    (hinv : (1 : ℚ) / (Q : ℚ) ≤ p₁') :
    (if (1 : ℚ) / 2 ≤ p₁' then 2 else ratFloor (7 / (2 * p₁'))) ≤ 4 * Q := by
  split_ifs with hhalf
  · omega
  · have harg_nn : 0 ≤ 7 / (2 * p₁') := by positivity
    have hfl := (ratFloor_spec harg_nn).1
    have hdiv : 7 / (2 * p₁') ≤ 4 * (Q : ℚ) := by
      have hQ_pos : (0 : ℚ) < (Q : ℚ) := Nat.cast_pos.mpr hQ
      have h1 : (1 : ℚ) ≤ p₁' * (Q : ℚ) := (div_le_iff₀ hQ_pos).mp hinv
      rw [div_le_iff₀ (by positivity : 0 < 2 * p₁')]
      nlinarith
    have hq_le : ((ratFloor (7 / (2 * p₁')) : Nat) : ℚ) ≤ ((4 * Q : Nat) : ℚ) := by
      push_cast; linarith
    exact_mod_cast hq_le

/-- Explicit multiplicative `1 / q` gap shift (`2 * p₀ ≤ p₁`, `1 / q ≤ p₁`) to `(≤ 1/4, ≥ 3/4)`
in `+2` depth and `≤ 16 * q ^ 4 * C.size + 4 * q ^ 4 + 1` size. -/
theorem mult_gap_shift_to_three_quarters {n r q : Nat} (hq : 1 ≤ q)
    {C : ProbAC0 n r} (hwf : C.WellFormed)
    {Yes No : (Fin n → Bool) → Prop} {p₀ p₁ : ℚ} (hp₀ : 0 ≤ p₀) (hp₁ : p₁ ≤ 1)
    (hinv : (1 : ℚ) / (q : ℚ) ≤ p₁) (hmult : 2 * p₀ ≤ p₁)
    (herr : PromiseTwoSidedErr C Yes No p₀ p₁) :
    let p₁' := p₁ ^ 4
    let a := if (1 : ℚ) / 2 ≤ p₁' then 2 else ratFloor (7 / (2 * p₁'))
    let C' := repOR a (repAND 4 C)
    C'.WellFormed ∧ C'.depth ≤ C.depth + 2 ∧
    C'.size ≤ 16 * q ^ 4 * (C.size + 1) + 1 ∧
    PromiseTwoSidedErr C' Yes No ((1 : ℚ) / 4) ((3 : ℚ) / 4) := by
  intro p₁' a C'
  have hwf_and : (repAND 4 C).WellFormed := repAND_wellFormed 4 hwf
  have hp₁_pos : 0 < p₁ := lt_of_lt_of_le (by positivity) hinv
  have hp₁'_pos : 0 < p₁' := pow_pos hp₁_pos 4
  have hp₁'_le1 : p₁' ≤ 1 := pow_le_one₀ hp₁_pos.le hp₁
  have hq4_pos : 1 ≤ q ^ 4 := Nat.pow_pos hq
  have hinv4 : (1 : ℚ) / ((q ^ 4 : Nat) : ℚ) ≤ p₁' := by
    have hpow := pow_le_pow_left₀ (by positivity) hinv 4
    simpa [one_div_pow, Nat.cast_pow] using hpow
  have ha_le : a ≤ 4 * q ^ 4 := ratioBoostFactor_le_of_inv hq4_pos hp₁'_pos hinv4
  have hrat : 15 * p₀ ^ 4 ≤ p₁' := by
    have h2 : 2 * p₀ ≤ p₁ := hmult
    have hpow : (2 * p₀) ^ 4 ≤ p₁ ^ 4 := pow_le_pow_left₀ (by linarith) h2 4
    have hnn : 0 ≤ p₀ ^ 4 := pow_nonneg hp₀ 4
    linarith [show (2 * p₀) ^ 4 = 16 * p₀ ^ 4 by ring]
  have h34 := ratio_to_three_quarters_or_algebra (pow_nonneg hp₀ 4) hp₁'_le1 hp₁'_pos hrat
  dsimp only at h34
  refine ⟨repOR_wellFormed a hwf_and,
    le_trans (repOR_depth_le a hwf_and) (Nat.add_le_add_right (repAND_depth_le 4 hwf) 1),
    ?_, ?_⟩
  · have hsz : C'.size = a * (4 * C.size + 1) + 1 := by
      simp [C', repOR_size a hwf_and, repAND_size 4 hwf]
    rw [hsz]
    have h1 : a * (4 * C.size + 1) ≤ (4 * q ^ 4) * (4 * C.size + 1) :=
      Nat.mul_le_mul_right _ ha_le
    have h2 : (4 * q ^ 4) * (4 * C.size + 1) ≤ 16 * q ^ 4 * (C.size + 1) := by
      nlinarith
    omega
  · intro x
    have heval : accProb C' x = 1 - (1 - (accProb C x) ^ 4) ^ a := by
      simp only [C', accProb_repOR a hwf_and x, accProb_repAND 4 hwf x]
    rw [heval]
    constructor
    · intro hyes
      have hp := (herr x).1 hyes
      have hpow : p₁' ≤ (accProb C x) ^ 4 := pow_le_pow_left₀ hp₁_pos.le hp 4
      have hnn : 0 ≤ 1 - (accProb C x) ^ 4 := by
        linarith [pow_le_one₀ (n := 4) (accProb_nonneg C x) (accProb_le_one C x)]
      have hpow2 : (1 - (accProb C x) ^ 4) ^ a ≤ (1 - p₁') ^ a :=
        pow_le_pow_left₀ hnn (by linarith) a
      linarith [h34.2]
    · intro hno
      have hp := (herr x).2 hno
      have hpow : (accProb C x) ^ 4 ≤ p₀ ^ 4 :=
        pow_le_pow_left₀ (accProb_nonneg C x) hp 4
      have hnn : 0 ≤ 1 - p₀ ^ 4 := by
        have hp₀_le1 : p₀ ≤ 1 := by linarith
        linarith [pow_le_one₀ (n := 4) hp₀ hp₀_le1]
      have hpow2 : (1 - p₀ ^ 4) ^ a ≤ (1 - (accProb C x) ^ 4) ^ a :=
        pow_le_pow_left₀ hnn (by linarith) a
      linarith [h34.1]

end Stage2ARatioShift

/-! ## Section 4: Stage 2B — Polynomial-Size Constant-Depth `(1/4, 3/4) → (2^{-m}, 1 - 2^{-m})` -/

section Stage2BConstantGapToExp

/-- Two-layer (`AND_b ∘ OR_a`) constant-gap bias amplifier mapping `(1/4, 3/4)` to
`(≤ 4 ^ (-max 1 m), ≥ 7/8)` in `+2` depth and polynomial size `O(m^3 · (C.size + 1))`. -/
def ampTwoLayerHalf (m : Nat) {n r : Nat} (C : ProbAC0 n r) :
    ProbAC0 n ((2 * max 1 m * 2 ^ (Nat.log2 (16 * max 1 m) + 1)) *
      ((Nat.log2 (16 * max 1 m) + 1) * r)) :=
  let m' := max 1 m
  let a := Nat.log2 (16 * m') + 1
  let b := 2 * m' * 2 ^ a
  repAND b (repOR a C)

/-- Three-layer (`OR_m' ∘ AND_b ∘ OR_a`) amplifier mapping `(1/4, 3/4)` to
`(≤ 2 ^ (-m), ≥ 1 - 2 ^ (-m))` in `+3` depth and `O(m^4 · (C.size + 1))` size. -/
def ampThreeQuarter (m : Nat) {n r : Nat} (C : ProbAC0 n r) :
    ProbAC0 n (max 1 m * ((2 * max 1 m * 2 ^ (Nat.log2 (16 * max 1 m) + 1)) *
      ((Nat.log2 (16 * max 1 m) + 1) * r))) :=
  repOR (max 1 m) (ampTwoLayerHalf m C)

private theorem nat_log2_lt_self {k : Nat} (hk : 1 ≤ k) : Nat.log2 k < k := by
  have h1 : 2 ^ Nat.log2 k ≤ k := Nat.log2_self_le (by omega)
  have h2 : Nat.log2 k < 2 ^ Nat.log2 k := Nat.lt_pow_self (by norm_num)
  omega

/-- Specification of `ampTwoLayerHalf`: `+2` depth, `O((m + 1)^3 · (C.size + 1))` size, and
exponentially small false-positive error `≤ 4 ^ (-max 1 m)` vs. acceptance `≥ 7 / 8`. -/
theorem ampTwoLayerHalf_spec (m : Nat) {n r : Nat} {C : ProbAC0 n r} (hwf : C.WellFormed)
    {Yes No : (Fin n → Bool) → Prop}
    (herr : PromiseTwoSidedErr C Yes No ((1 : ℚ) / 4) ((3 : ℚ) / 4)) :
    let C' := ampTwoLayerHalf m C
    let m' := max 1 m
    C'.WellFormed ∧ C'.depth ≤ C.depth + 2 ∧
    C'.size ≤ 1024 * (m + 1) ^ 3 * (C.size + 1) + 1 ∧
    PromiseTwoSidedErr C' Yes No ((1 : ℚ) / (4 ^ m')) ((7 : ℚ) / 8) := by
  intro C' m'
  let a := Nat.log2 (16 * m') + 1
  let b := 2 * m' * 2 ^ a
  have hm'_pos : 1 ≤ m' := le_max_left 1 m
  have hm'_le : m' ≤ m + 1 := max_le (by omega) (Nat.le_succ m)
  have ha_lt : 16 * m' < 2 ^ a := Nat.lt_log2_self
  have ha_le_pow : 2 ^ (a - 1) ≤ 16 * m' := Nat.log2_self_le (by omega)
  have h2a_le : 2 ^ a ≤ 32 * m' := by
    have ha_eq : a = (a - 1) + 1 := by omega
    rw [ha_eq, Nat.pow_succ, Nat.mul_two]
    omega
  have ha_le : a ≤ 16 * m' := by
    have hlog := nat_log2_lt_self (k := 16 * m') (by omega)
    omega
  have hb_le : b ≤ 64 * m' ^ 2 := by
    dsimp only [b]
    calc 2 * m' * 2 ^ a ≤ 2 * m' * (32 * m') := Nat.mul_le_mul_left _ h2a_le
      _ = 64 * m' ^ 2 := by ring
  have hwf_or : (repOR a C).WellFormed := repOR_wellFormed a hwf
  refine ⟨repAND_wellFormed b hwf_or,
    le_trans (repAND_depth_le b hwf_or) (Nat.add_le_add_right (repOR_depth_le a hwf) 1),
    ?_, ?_⟩
  · have hsz : C'.size = b * (a * C.size + 1) + 1 := by
      simp [C', ampTwoLayerHalf, repAND_size b hwf_or, repOR_size a hwf, m', a, b]
    rw [hsz]
    have h1 : a * C.size + 1 ≤ 16 * m' * (C.size + 1) := by
      have := Nat.mul_le_mul_right C.size ha_le
      nlinarith
    have h2 : b * (a * C.size + 1) ≤ (64 * m' ^ 2) * (16 * m' * (C.size + 1)) :=
      Nat.mul_le_mul hb_le h1
    have h3 : (64 * m' ^ 2) * (16 * m' * (C.size + 1)) = 1024 * m' ^ 3 * (C.size + 1) := by
      ring
    have hpow : m' ^ 3 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_left hm'_le 3
    nlinarith
  · intro x
    have heval : accProb C' x = (1 - (1 - accProb C x) ^ a) ^ b := by
      dsimp only [C', ampTwoLayerHalf]
      rw [accProb_repAND _ hwf_or x, accProb_repOR _ hwf x]
    rw [heval]
    constructor
    · intro hyes
      have hp := (herr x).1 hyes
      have h1mc : 1 - accProb C x ≤ (1 : ℚ) / 4 := by linarith
      have h1mc_nn : 0 ≤ 1 - accProb C x := by linarith [accProb_le_one C x]
      have hpow1 : (1 - accProb C x) ^ a ≤ ((1 : ℚ) / 4) ^ a :=
        pow_le_pow_left₀ h1mc_nn h1mc a
      have hq_ge : 1 - ((1 : ℚ) / 4) ^ a ≤ 1 - (1 - accProb C x) ^ a := by linarith
      have hq_nn : 0 ≤ 1 - ((1 : ℚ) / 4) ^ a := by
        have : ((1 : ℚ) / 4) ^ a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hpow2 : (1 - ((1 : ℚ) / 4) ^ a) ^ b ≤ (1 - (1 - accProb C x) ^ a) ^ b :=
        pow_le_pow_left₀ hq_nn hq_ge b
      have hbern := bernoulli_sub_le (x := ((1 : ℚ) / 4) ^ a)
        (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) b
      have h4eq : ((4 : ℚ) ^ a) = (2 : ℚ) ^ a * (2 : ℚ) ^ a := by
        have h4 : (4 : ℚ) = 2 * 2 := by norm_num
        rw [h4, mul_pow]
      have ha_q : ((16 * m' : Nat) : ℚ) < (2 : ℚ) ^ a := by exact_mod_cast ha_lt
      have hb_prod : (b : ℚ) * ((1 : ℚ) / 4) ^ a ≤ (1 : ℚ) / 8 := by
        have h2a_pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
        rw [one_div_pow, h4eq]
        dsimp only [b]
        push_cast
        rw [show (2 * (m' : ℚ) * (2 : ℚ) ^ a) * (1 / ((2 : ℚ) ^ a * (2 : ℚ) ^ a)) =
            (2 * (m' : ℚ)) / (2 : ℚ) ^ a by field_simp [h2a_pos.ne']]
        rw [div_le_iff₀ h2a_pos]
        push_cast at ha_q
        linarith
      linarith
    · intro hno
      have hp := (herr x).2 hno
      have h1mc : (3 : ℚ) / 4 ≤ 1 - accProb C x := by linarith
      have hhalf : (1 : ℚ) / 2 ≤ 1 - accProb C x := by linarith
      have hpow1 : ((1 : ℚ) / 2) ^ a ≤ (1 - accProb C x) ^ a :=
        pow_le_pow_left₀ (by norm_num) hhalf a
      have hq_le : 1 - (1 - accProb C x) ^ a ≤ 1 - (1 : ℚ) / ((2 ^ a : Nat) : ℚ) := by
        have hpow_eq : ((1 : ℚ) / 2) ^ a = 1 / ((2 ^ a : Nat) : ℚ) := by simp
        linarith
      have hq_nn : 0 ≤ 1 - (1 - accProb C x) ^ a := by
        have h1le : (1 - accProb C x) ^ a ≤ 1 :=
          pow_le_one₀ (by linarith [accProb_le_one C x]) (by linarith [accProb_nonneg C x])
        linarith
      have hpow2 : (1 - (1 - accProb C x) ^ a) ^ b ≤
          (1 - (1 : ℚ) / ((2 ^ a : Nat) : ℚ)) ^ b :=
        pow_le_pow_left₀ hq_nn hq_le b
      have h2a_pos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      have hmul_b : b = (2 * m') * (2 ^ a) := rfl
      have hdecay := one_sub_inv_pow_mul_le_two_pow h2a_pos (2 * m')
      have h4pow : ((1 : ℚ) / 2 ^ (2 * m')) = (1 : ℚ) / 4 ^ m' := by
        have h4 : (4 : ℚ) ^ m' = (2 : ℚ) ^ (2 * m') := by
          rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
        rw [h4]
      rw [hmul_b] at hpow2
      linarith

/-- Full specification of `ampThreeQuarter`: `+3` depth, `O((m + 1)^4 · (C.size + 1))` size,
and symmetric `2 ^ (-m)` two-sided error `(≤ 2 ^ (-m), ≥ 1 - 2 ^ (-m))`. -/
theorem ampThreeQuarter_spec (m : Nat) {n r : Nat} {C : ProbAC0 n r} (hwf : C.WellFormed)
    {Yes No : (Fin n → Bool) → Prop}
    (herr : PromiseTwoSidedErr C Yes No ((1 : ℚ) / 4) ((3 : ℚ) / 4)) :
    let C' := ampThreeQuarter m C
    C'.WellFormed ∧ C'.depth ≤ C.depth + 3 ∧
    C'.size ≤ 2048 * (m + 1) ^ 4 * (C.size + 1) ∧
    PromiseTwoSidedErr C' Yes No ((1 : ℚ) / (2 ^ m)) (1 - (1 : ℚ) / (2 ^ m)) := by
  intro C'
  let m' := max 1 m
  have hm'_pos : 1 ≤ m' := le_max_left 1 m
  have hm'_le : m' ≤ m + 1 := max_le (by omega) (Nat.le_succ m)
  obtain ⟨h2_wf, h2_dep, h2_sz, h2_err⟩ := ampTwoLayerHalf_spec m hwf herr
  refine ⟨repOR_wellFormed m' h2_wf,
    le_trans (repOR_depth_le m' h2_wf) (Nat.add_le_add_right h2_dep 1),
    ?_, ?_⟩
  · have hsz : C'.size = m' * (ampTwoLayerHalf m C).size + 1 := by
      dsimp only [C', ampThreeQuarter]
      rw [repOR_size _ h2_wf]
    rw [hsz]
    have h1 : (ampTwoLayerHalf m C).size ≤ 1024 * (m + 1) ^ 3 * (C.size + 1) + 1 := h2_sz
    have h2 : m' * (ampTwoLayerHalf m C).size + 1 ≤
        (m + 1) * (1024 * (m + 1) ^ 3 * (C.size + 1) + 1) + 1 := by
      nlinarith
    have h3 : (m + 1) * (1024 * (m + 1) ^ 3 * (C.size + 1) + 1) + 1 ≤
        2048 * (m + 1) ^ 4 * (C.size + 1) := by
      have hpow1 : 1 ≤ (m + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos m)
      have hpow2 : (m + 1) ≤ (m + 1) ^ 4 := by
        calc m + 1 = (m + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (m + 1) * (m + 1) ^ 3 := Nat.mul_le_mul_left _ hpow1
          _ = (m + 1) ^ 4 := by ring
      have h1le : 1 ≤ (m + 1) ^ 4 * (C.size + 1) :=
        Nat.mul_pos (Nat.pow_pos (Nat.succ_pos m)) (Nat.succ_pos _)
      nlinarith
    exact le_trans h2 h3
  · intro x
    have heval : accProb C' x = 1 - (1 - accProb (ampTwoLayerHalf m C) x) ^ m' := by
      dsimp only [C', ampThreeQuarter]
      rw [accProb_repOR _ h2_wf x]
    rw [heval]
    have hm_le_m' : m ≤ m' := le_max_right 1 m
    constructor
    · intro hyes
      have hp := (h2_err x).1 hyes
      have h1m : 1 - accProb (ampTwoLayerHalf m C) x ≤ (1 : ℚ) / 8 := by linarith
      have h1m_nn : 0 ≤ 1 - accProb (ampTwoLayerHalf m C) x := by
        linarith [accProb_le_one (ampTwoLayerHalf m C) x]
      have hpow1 : (1 - accProb (ampTwoLayerHalf m C) x) ^ m' ≤ ((1 : ℚ) / 8) ^ m' :=
        pow_le_pow_left₀ h1m_nn h1m m'
      have hpow2 : ((1 : ℚ) / 8) ^ m' ≤ ((1 : ℚ) / 2) ^ m' :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) m'
      have hpow3 : ((1 : ℚ) / 2) ^ m' ≤ ((1 : ℚ) / 2) ^ m := by
        have hm'_eq : m' = m + (m' - m) := (Nat.add_sub_cancel' hm_le_m').symm
        rw [hm'_eq, pow_add]
        have hle1 : ((1 : ℚ) / 2) ^ (m' - m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hnn : 0 ≤ ((1 : ℚ) / 2) ^ m := by positivity
        nlinarith
      have h12m : ((1 : ℚ) / 2) ^ m = (1 : ℚ) / 2 ^ m := by simp
      linarith
    · intro hno
      have hp := (h2_err x).2 hno
      have hnn := accProb_nonneg (ampTwoLayerHalf m C) x
      have hle1 := accProb_le_one (ampTwoLayerHalf m C) x
      have hunion := one_sub_one_sub_pow_le hnn hle1 m'
      have h4eq : (4 : ℚ) ^ m' = (2 : ℚ) ^ m' * (2 : ℚ) ^ m' := by
        have h4 : (4 : ℚ) = 2 * 2 := by norm_num
        rw [h4, mul_pow]
      have hm'_2pow : (m' : ℚ) ≤ (2 : ℚ) ^ m' := by exact_mod_cast nat_le_two_pow m'
      have h2m_le : (2 : ℚ) ^ m ≤ (2 : ℚ) ^ m' := by
        have : 2 ^ m ≤ 2 ^ m' := Nat.pow_le_pow_right (by norm_num) hm_le_m'
        exact_mod_cast this
      have h2m_pos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
      have h2m'_pos : (0 : ℚ) < (2 : ℚ) ^ m' := by positivity
      have hfrac : (m' : ℚ) * ((1 : ℚ) / 4 ^ m') ≤ (1 : ℚ) / 2 ^ m := by
        rw [h4eq]
        have h1 : (m' : ℚ) * (1 / ((2 : ℚ) ^ m' * (2 : ℚ) ^ m')) =
            ((m' : ℚ) / (2 : ℚ) ^ m') * (1 / (2 : ℚ) ^ m') := by
          field_simp [h2m'_pos.ne']
        have h2 : (m' : ℚ) / (2 : ℚ) ^ m' ≤ 1 := (div_le_one h2m'_pos).mpr hm'_2pow
        have h3 : (1 : ℚ) / (2 : ℚ) ^ m' ≤ (1 : ℚ) / (2 : ℚ) ^ m :=
          one_div_le_one_div_of_le h2m_pos h2m_le
        have h3nn : 0 ≤ (1 : ℚ) / (2 : ℚ) ^ m' := by positivity
        nlinarith
      have hmul : (m' : ℚ) * accProb (ampTwoLayerHalf m C) x ≤ (m' : ℚ) * ((1 : ℚ) / 4 ^ m') :=
        mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
      linarith

/-- **Stage 2 Constant-Gap Amplification (`abo84_const_gap_amplification`):**
Any promise or total circuit with constant additive gap `0 < δ ≤ p₁ - p₀` amplifies in `+5`
depth and `O_δ((m + 1)^4 · (C.size + 1))` size to `(≤ 2 ^ (-m), ≥ 1 - 2 ^ (-m))`. -/
theorem abo84_const_gap_amplification {n r : Nat} {C : ProbAC0 n r} (hwf : C.WellFormed)
    {Yes No : (Fin n → Bool) → Prop} {p₀ p₁ δ : ℚ} (hp₀ : 0 ≤ p₀) (hp₁ : p₁ ≤ 1)
    (hδ : 0 < δ) (hgap : δ ≤ p₁ - p₀) (herr : PromiseTwoSidedErr C Yes No p₀ p₁) (m : Nat) :
    let C₁ := gapShiftToThreeQuarters δ p₁ C
    let C₂ := ampThreeQuarter m C₁
    C₂.WellFormed ∧ C₂.depth ≤ C.depth + 5 ∧
    C₂.size ≤ 2048 * (m + 1) ^ 4 * (C₁.size + 1) ∧
    PromiseTwoSidedErr C₂ Yes No ((1 : ℚ) / 2 ^ m) (1 - (1 : ℚ) / 2 ^ m) := by
  intro C₁ C₂
  obtain ⟨h1_wf, h1_dep, _, h1_err⟩ :=
    gapShiftToThreeQuarters_spec hwf hp₀ hp₁ hδ hgap herr
  obtain ⟨h2_wf, h2_dep, h2_sz, h2_err⟩ := ampThreeQuarter_spec m h1_wf h1_err
  exact ⟨h2_wf, le_trans h2_dep (Nat.add_le_add_right h1_dep 3), h2_sz, h2_err⟩

/-- **Stage 2 Multiplicative `1/poly` Gap Amplification (`abo84_mult_poly_gap_amplification`):**
Any circuit with `2 * p₀ ≤ p₁` and `1 / q ≤ p₁` amplifies in `+5` depth and explicit polynomial
size `≤ 2048 * (m + 1)^4 * (16 * q^4 * (C.size + 1) + 2)` to `(≤ 2 ^ (-m), ≥ 1 - 2 ^ (-m))`. -/
theorem abo84_mult_poly_gap_amplification {n r q : Nat} (hq : 1 ≤ q)
    {C : ProbAC0 n r} (hwf : C.WellFormed)
    {Yes No : (Fin n → Bool) → Prop} {p₀ p₁ : ℚ} (hp₀ : 0 ≤ p₀) (hp₁ : p₁ ≤ 1)
    (hinv : (1 : ℚ) / (q : ℚ) ≤ p₁) (hmult : 2 * p₀ ≤ p₁)
    (herr : PromiseTwoSidedErr C Yes No p₀ p₁) (m : Nat) :
    ∃ (r' : Nat) (C' : ProbAC0 n r'),
      C'.WellFormed ∧ C'.depth ≤ C.depth + 5 ∧
      C'.size ≤ 2048 * (m + 1) ^ 4 * (16 * q ^ 4 * (C.size + 1) + 2) ∧
      PromiseTwoSidedErr C' Yes No ((1 : ℚ) / 2 ^ m) (1 - (1 : ℚ) / 2 ^ m) := by
  obtain ⟨h1_wf, h1_dep, h1_sz, h1_err⟩ :=
    mult_gap_shift_to_three_quarters hq hwf hp₀ hp₁ hinv hmult herr
  let a := if (1 : ℚ) / 2 ≤ p₁ ^ 4 then 2 else ratFloor (7 / (2 * p₁ ^ 4))
  let C₁ := repOR a (repAND 4 C)
  obtain ⟨h2_wf, h2_dep, h2_sz, h2_err⟩ := ampThreeQuarter_spec m h1_wf h1_err
  refine ⟨_, ampThreeQuarter m C₁, h2_wf, le_trans h2_dep (Nat.add_le_add_right h1_dep 3), ?_, h2_err⟩
  have hle : C₁.size + 1 ≤ 16 * q ^ 4 * (C.size + 1) + 2 := Nat.add_le_add_right h1_sz 1
  exact le_trans h2_sz (Nat.mul_le_mul_left _ hle)

/-- **Stage 2 Arbitrary `1 / q` Gap Amplification (`abo84_poly_gap_amplification`):**
Given ANY `p₁ - p₀ ≥ 1 / q` (`q ≥ 1`), symmetry (`C` if `1/2 ≤ p₁`, else `C.negate`) + Step A
(`repAND (14 * q)` raising multiplicative ratio to `≥ 15` while keeping peak prob `≥ 2 ^ (-14 * q)`)
+ Step B (`repOR` + `ampThreeQuarter`) yields `(≤ 2 ^ (-m), ≥ 1 - 2 ^ (-m))` in `+5` depth and
explicit size `≤ 2048 * (m + 1)^4 * (4 * 2^(14 * q) * (14 * q * C.size + 1) + 2)`.
In particular, for constant `q` or `q ≤ O(log n)`, size is polynomial in `(n, m)`. -/
theorem abo84_poly_gap_amplification {n r q : Nat} (hq : 1 ≤ q)
    {C : ProbAC0 n r} (hwf : C.WellFormed)
    {Yes No : (Fin n → Bool) → Prop} {p₀ p₁ : ℚ} (hp₀ : 0 ≤ p₀) (hp₁ : p₁ ≤ 1)
    (hgap : (1 : ℚ) / (q : ℚ) ≤ p₁ - p₀)
    (herr : PromiseTwoSidedErr C Yes No p₀ p₁) (m : Nat) :
    ∃ (r' : Nat) (C' : ProbAC0 n r'),
      C'.WellFormed ∧ C'.depth ≤ C.depth + 5 ∧
      C'.size ≤ 2048 * (m + 1) ^ 4 * (4 * 2 ^ (14 * q) * (14 * q * C.size + 1) + 2) ∧
      PromiseTwoSidedErr C' Yes No ((1 : ℚ) / 2 ^ m) (1 - (1 : ℚ) / 2 ^ m) := by
  have hδ : (0 : ℚ) < (1 : ℚ) / (q : ℚ) := by positivity
  have hk_mul : (14 : ℚ) ≤ ((14 * q : Nat) : ℚ) * ((1 : ℚ) / (q : ℚ)) := by
    have hq_ne : (q : ℚ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
    push_cast
    field_simp [hq_ne]
    rfl
  by_cases hhalf : (1 : ℚ) / 2 ≤ p₁
  · let k := 14 * q
    let p₁' := p₁ ^ k
    let a := if (1 : ℚ) / 2 ≤ p₁' then 2 else ratFloor (7 / (2 * p₁'))
    let C₁ := repOR a (repAND k C)
    have hwf_and : (repAND k C).WellFormed := repAND_wellFormed k hwf
    have hwf_1 : C₁.WellFormed := repOR_wellFormed a hwf_and
    have hdep_1 : C₁.depth ≤ C.depth + 2 :=
      le_trans (repOR_depth_le a hwf_and) (Nat.add_le_add_right (repAND_depth_le k hwf) 1)
    have hp₁_pos : 0 < p₁ := by linarith
    have hp₁'_pos : 0 < p₁' := pow_pos hp₁_pos k
    have hp₁'_le1 : p₁' ≤ 1 := pow_le_one₀ hp₁_pos.le hp₁
    have hinv_k : (1 : ℚ) / ((2 ^ k : Nat) : ℚ) ≤ p₁' := by
      have := pow_le_pow_left₀ (by norm_num) hhalf k
      simpa [one_div_pow, Nat.cast_pow] using this
    have ha_le : a ≤ 4 * 2 ^ k := ratioBoostFactor_le_of_inv Nat.one_le_two_pow hp₁'_pos hinv_k
    have hrat : 15 * p₀ ^ k ≤ p₁' := ratio_shift_and_algebra hp₀ hp₁ hδ hgap hk_mul
    have h34 := ratio_to_three_quarters_or_algebra (pow_nonneg hp₀ k) hp₁'_le1 hp₁'_pos hrat
    dsimp only at h34
    have herr_1 : PromiseTwoSidedErr C₁ Yes No ((1 : ℚ) / 4) ((3 : ℚ) / 4) := by
      intro x
      have heval : accProb C₁ x = 1 - (1 - (accProb C x) ^ k) ^ a := by
        simp only [C₁, accProb_repOR a hwf_and x, accProb_repAND k hwf x]
      rw [heval]
      constructor
      · intro hyes
        have hp := (herr x).1 hyes
        have hpow : p₁' ≤ (accProb C x) ^ k := pow_le_pow_left₀ hp₁_pos.le hp k
        have hnn : 0 ≤ 1 - (accProb C x) ^ k := by
          linarith [pow_le_one₀ (n := k) (accProb_nonneg C x) (accProb_le_one C x)]
        have hpow2 : (1 - (accProb C x) ^ k) ^ a ≤ (1 - p₁') ^ a :=
          pow_le_pow_left₀ hnn (by linarith) a
        linarith [h34.2]
      · intro hno
        have hp := (herr x).2 hno
        have hpow : (accProb C x) ^ k ≤ p₀ ^ k :=
          pow_le_pow_left₀ (accProb_nonneg C x) hp k
        have hnn : 0 ≤ 1 - p₀ ^ k := by
          have hp₀_le1 : p₀ ≤ 1 := by linarith
          linarith [pow_le_one₀ (n := k) hp₀ hp₀_le1]
        have hpow2 : (1 - p₀ ^ k) ^ a ≤ (1 - (accProb C x) ^ k) ^ a :=
          pow_le_pow_left₀ hnn (by linarith) a
        linarith [h34.1]
    obtain ⟨h2_wf, h2_dep, h2_sz, h2_err⟩ := ampThreeQuarter_spec m hwf_1 herr_1
    refine ⟨_, ampThreeQuarter m C₁, h2_wf, le_trans h2_dep (Nat.add_le_add_right hdep_1 3),
      ?_, h2_err⟩
    have hsz1 : C₁.size ≤ 4 * 2 ^ k * (k * C.size + 1) + 1 := by
      simp only [C₁, repOR_size a hwf_and, repAND_size k hwf]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ ha_le) 1
    exact le_trans h2_sz (Nat.mul_le_mul_left _ (Nat.add_le_add_right hsz1 1))
  · have hhalf_neg : (1 : ℚ) / 2 ≤ 1 - p₀ := by linarith
    let k := 14 * q
    let q₁' := (1 - p₀) ^ k
    let a := if (1 : ℚ) / 2 ≤ q₁' then 2 else ratFloor (7 / (2 * q₁'))
    let C₁ := repOR a (repAND k C.negate)
    have hwf_neg : C.negate.WellFormed := C.negate_wellFormed hwf
    have hwf_and : (repAND k C.negate).WellFormed := repAND_wellFormed k hwf_neg
    have hwf_1 : C₁.WellFormed := repOR_wellFormed a hwf_and
    have hdep_1 : C₁.depth ≤ C.depth + 2 := by
      have h := le_trans (repOR_depth_le a hwf_and)
        (Nat.add_le_add_right (repAND_depth_le k hwf_neg) 1)
      simpa using h
    have hq₀ : 0 ≤ 1 - p₁ := by linarith
    have hq₁ : 1 - p₀ ≤ 1 := by linarith
    have hq₁_pos : 0 < 1 - p₀ := by linarith
    have hq₁'_pos : 0 < q₁' := pow_pos hq₁_pos k
    have hq₁'_le1 : q₁' ≤ 1 := pow_le_one₀ hq₁_pos.le hq₁
    have hinv_k : (1 : ℚ) / ((2 ^ k : Nat) : ℚ) ≤ q₁' := by
      have := pow_le_pow_left₀ (by norm_num) hhalf_neg k
      simpa [one_div_pow, Nat.cast_pow] using this
    have ha_le : a ≤ 4 * 2 ^ k := ratioBoostFactor_le_of_inv Nat.one_le_two_pow hq₁'_pos hinv_k
    have hgap_neg : (1 : ℚ) / (q : ℚ) ≤ (1 - p₀) - (1 - p₁) := by linarith
    have hrat : 15 * (1 - p₁) ^ k ≤ q₁' :=
      ratio_shift_and_algebra hq₀ hq₁ hδ hgap_neg hk_mul
    have h34 := ratio_to_three_quarters_or_algebra (pow_nonneg hq₀ k) hq₁'_le1 hq₁'_pos hrat
    dsimp only at h34
    have herr_1 : PromiseTwoSidedErr C₁.negate Yes No ((1 : ℚ) / 4) ((3 : ℚ) / 4) := by
      intro x
      have heval : accProb C₁.negate x = (1 - (1 - accProb C x) ^ k) ^ a := by
        simp only [C₁, accProb_negate, accProb_repOR a hwf_and x, accProb_repAND k hwf_neg x]
        ring
      rw [heval]
      constructor
      · intro hyes
        have hp := (herr x).1 hyes
        have h1mp : 1 - accProb C x ≤ 1 - p₁ := by linarith
        have h1mp_nn : 0 ≤ 1 - accProb C x := by linarith [accProb_le_one C x]
        have hpow : (1 - accProb C x) ^ k ≤ (1 - p₁) ^ k := pow_le_pow_left₀ h1mp_nn h1mp k
        have hnn : 0 ≤ 1 - (1 - p₁) ^ k := by
          linarith [pow_le_one₀ (n := k) hq₀ (by linarith : 1 - p₁ ≤ 1)]
        have hpow2 : (1 - (1 - p₁) ^ k) ^ a ≤ (1 - (1 - accProb C x) ^ k) ^ a :=
          pow_le_pow_left₀ hnn (by linarith) a
        linarith [h34.1]
      · intro hno
        have hp := (herr x).2 hno
        have h1mp : 1 - p₀ ≤ 1 - accProb C x := by linarith
        have hpow : q₁' ≤ (1 - accProb C x) ^ k := pow_le_pow_left₀ hq₁_pos.le h1mp k
        have hnn : 0 ≤ 1 - (1 - accProb C x) ^ k := by
          have hle1 : (1 - accProb C x) ^ k ≤ 1 :=
            pow_le_one₀ (by linarith [accProb_le_one C x]) (by linarith [accProb_nonneg C x])
          linarith
        have hpow2 : (1 - (1 - accProb C x) ^ k) ^ a ≤ (1 - q₁') ^ a :=
          pow_le_pow_left₀ hnn (by linarith) a
        linarith [h34.2]
    obtain ⟨h2_wf, h2_dep, h2_sz, h2_err⟩ :=
      ampThreeQuarter_spec m (C₁.negate_wellFormed hwf_1) herr_1
    refine ⟨_, ampThreeQuarter m C₁.negate, h2_wf,
      le_trans h2_dep (Nat.add_le_add_right (by simpa using hdep_1) 3), ?_, h2_err⟩
    have hsz1 : C₁.negate.size ≤ 4 * 2 ^ k * (k * C.size + 1) + 1 := by
      simp only [C₁, AC0Circ.negate_size, repOR_size a hwf_and, repAND_size k hwf_neg]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ ha_le) 1
    exact le_trans h2_sz (Nat.mul_le_mul_left _ (Nat.add_le_add_right hsz1 1))

/-- Concrete depth-2 `AND_4(OR_3)` amplification witness: maps `(≤ 1/4, ≥ 3/4)` to exact rational
bounds `(≤ 1874161/16777216, ≥ 15752961/16777216)` (strictly `< 1/8` and `> 15/16`) in `+2` depth
and `12 * C.size + 5` gates. -/
theorem abo84_and4_or3_check {n r : Nat} {C : ProbAC0 n r} (hwf : C.WellFormed)
    {Yes No : (Fin n → Bool) → Prop}
    (herr : PromiseTwoSidedErr C Yes No ((1 : ℚ) / 4) ((3 : ℚ) / 4)) :
    let C' := repAND 4 (repOR 3 C)
    C'.WellFormed ∧ C'.depth ≤ C.depth + 2 ∧ C'.size = 12 * C.size + 5 ∧
    PromiseTwoSidedErr C' Yes No (1874161 / 16777216) (15752961 / 16777216) := by
  intro C'
  have hwf_or : (repOR 3 C).WellFormed := repOR_wellFormed 3 hwf
  refine ⟨repAND_wellFormed 4 hwf_or,
    le_trans (repAND_depth_le 4 hwf_or) (Nat.add_le_add_right (repOR_depth_le 3 hwf) 1),
    ?_, ?_⟩
  · simp [C', repAND_size 4 hwf_or, repOR_size 3 hwf]; ring
  · intro x
    have heval : accProb C' x = (1 - (1 - accProb C x) ^ 3) ^ 4 := by
      simp only [C', accProb_repAND 4 hwf_or x, accProb_repOR 3 hwf x]
    rw [heval]
    constructor
    · intro hyes
      have hp := (herr x).1 hyes
      have h1 : (1 - accProb C x) ^ 3 ≤ ((1 : ℚ) / 4) ^ 3 :=
        pow_le_pow_left₀ (by linarith [accProb_le_one C x]) (by linarith) 3
      have h2 : (1 - ((1 : ℚ) / 4) ^ 3) ^ 4 ≤ (1 - (1 - accProb C x) ^ 3) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 4
      linarith [show (1 - ((1 : ℚ) / 4) ^ 3) ^ 4 = (15752961 : ℚ) / 16777216 by norm_num]
    · intro hno
      have hp := (herr x).2 hno
      have h1 : ((3 : ℚ) / 4) ^ 3 ≤ (1 - accProb C x) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have hnn : 0 ≤ 1 - (1 - accProb C x) ^ 3 := by
        have hle1 : (1 - accProb C x) ^ 3 ≤ 1 :=
          pow_le_one₀ (by linarith [accProb_le_one C x]) (by linarith [accProb_nonneg C x])
        linarith
      have h2 : (1 - (1 - accProb C x) ^ 3) ^ 4 ≤ (1 - ((3 : ℚ) / 4) ^ 3) ^ 4 :=
        pow_le_pow_left₀ hnn (by linarith) 4
      linarith [show (1 - ((3 : ℚ) / 4) ^ 3) ^ 4 = (1874161 : ℚ) / 16777216 by norm_num]

end Stage2BConstantGapToExp

/-! ## Section 5: Stage 3 — Adleman Non-Uniform Derandomization Union Bound -/

section Stage3AdlemanUnionBound

private theorem sum_card_filter_lt_of_forall {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    [DecidableEq α] [DecidableEq β] (P : α → β → Prop) [∀ a b, Decidable (P a b)]
    (S : Finset α) (hbound : ∀ a ∈ S, (Finset.univ.filter (fun b => P a b)).card * Fintype.card α <
      Fintype.card β)
    (hS_le : S.card ≤ Fintype.card α) :
    ∑ a ∈ S, (Finset.univ.filter (fun b => P a b)).card < Fintype.card β := by
  by_cases hS_empty : S = ∅
  · subst hS_empty; rw [Finset.sum_empty]; exact Fintype.card_pos
  · have hmul : (∑ a ∈ S, (Finset.univ.filter (fun b => P a b)).card) * Fintype.card α <
        S.card * Fintype.card β := by
      calc (∑ a ∈ S, (Finset.univ.filter (fun b => P a b)).card) * Fintype.card α
          = ∑ a ∈ S, (Finset.univ.filter (fun b => P a b)).card * Fintype.card α :=
              Finset.sum_mul _ _ _
        _ < ∑ _a ∈ S, Fintype.card β :=
              Finset.sum_lt_sum_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hS_empty)
                fun a ha => hbound a ha
        _ = S.card * Fintype.card β := by simp
    have hle : S.card * Fintype.card β ≤ Fintype.card α * Fintype.card β :=
      Nat.mul_le_mul_right _ hS_le
    have hlt : (∑ a ∈ S, (Finset.univ.filter (fun b => P a b)).card) * Fintype.card α <
        Fintype.card α * Fintype.card β := lt_of_le_of_lt' hle hmul
    rw [Nat.mul_comm (Fintype.card α) (Fintype.card β)] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt

private theorem double_sum_card_filter {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (S : Finset α) (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    ∑ a ∈ S, (Finset.univ.filter (fun b => P a b)).card =
      ∑ b : β, (S.filter (fun a => P a b)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

/-- **Stage 3 Promise Derandomization (`abo84_derandomize_promise`):**
Whenever `C : ProbAC0 n r` has error `< 2 ^ (-n)` on every `x` satisfying `Yes x` or `No x`
(for example, `PromiseTwoSidedErr C Yes No (1 / 2 ^ (n + 1)) (1 - 1 / 2 ^ (n + 1))`), there exists
a single coin string `ρ* : Fin r → Bool` whose hardwired circuit `C.fixCoins ρ* : AC0Circ n`
decides `(Yes, No)` deterministically with the exact same depth and size. -/
theorem abo84_derandomize_promise {n r : Nat} {C : ProbAC0 n r} (hwf : C.WellFormed)
    {Yes No : (Fin n → Bool) → Prop} [DecidablePred Yes] [DecidablePred No]
    (hdisj : ∀ x : Fin n → Bool, ¬ (Yes x ∧ No x))
    {p₀ p₁ : ℚ} (hp₀ : p₀ < (1 : ℚ) / 2 ^ n) (hp₁ : 1 - (1 : ℚ) / 2 ^ n < p₁)
    (herr : PromiseTwoSidedErr C Yes No p₀ p₁) :
    ∃ ρ : Fin r → Bool,
      let D := C.fixCoins ρ
      D.WellFormed ∧ D.depth = C.depth ∧ D.size = C.size ∧
      (∀ x : Fin n → Bool, Yes x → D.eval x = true) ∧
      (∀ x : Fin n → Bool, No x → D.eval x = false) := by
  let bad : (Fin n → Bool) → (Fin r → Bool) → Prop :=
    fun x ρ => (Yes x ∧ C.eval (appendVec x ρ) = false) ∨
               (No x ∧ C.eval (appendVec x ρ) = true)
  let S : Finset (Fin n → Bool) := Finset.univ.filter (fun x => Yes x ∨ No x)
  have hS_le : S.card ≤ Fintype.card (Fin n → Bool) := Finset.card_filter_le _ _
  have h2r_pos : (0 : ℚ) < (2 ^ r : ℚ) := by positivity
  have h2n_pos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  have hbound : ∀ x ∈ S,
      (Finset.univ.filter (fun ρ : Fin r → Bool => bad x ρ)).card *
        Fintype.card (Fin n → Bool) < Fintype.card (Fin r → Bool) := by
    intro x hx
    have hx_yn : Yes x ∨ No x := (Finset.mem_filter.mp hx).2
    have hcard_lt : ((Finset.univ.filter (fun ρ : Fin r → Bool => bad x ρ)).card : ℚ) /
        (2 ^ r : ℚ) < (1 : ℚ) / 2 ^ n := by
      rcases hx_yn with hyes | hno
      · have hp := (herr x).1 hyes
        have hsub : Finset.univ.filter (fun ρ : Fin r → Bool => bad x ρ) ⊆
            Finset.univ.filter (fun ρ : Fin r → Bool => C.negate.eval (appendVec x ρ) = true) := by
          intro ρ hρ
          have hb := (Finset.mem_filter.mp hρ).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases hb with ⟨_, hcf⟩ | ⟨hno2, _⟩
          · simp [AC0Circ.negate_eval, hcf]
          · exact absurd ⟨hyes, hno2⟩ (hdisj x)
        have hle : ((Finset.univ.filter (fun ρ : Fin r → Bool => bad x ρ)).card : ℚ) /
            (2 ^ r : ℚ) ≤ accProb C.negate x := by
          unfold accProb
          exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) h2r_pos.le
        rw [accProb_negate] at hle
        linarith
      · have hp := (herr x).2 hno
        have hsub : Finset.univ.filter (fun ρ : Fin r → Bool => bad x ρ) ⊆
            Finset.univ.filter (fun ρ : Fin r → Bool => C.eval (appendVec x ρ) = true) := by
          intro ρ hρ
          have hb := (Finset.mem_filter.mp hρ).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases hb with ⟨hyes2, _⟩ | ⟨_, hct⟩
          · exact absurd ⟨hyes2, hno⟩ (hdisj x)
          · exact hct
        have hle : ((Finset.univ.filter (fun ρ : Fin r → Bool => bad x ρ)).card : ℚ) /
            (2 ^ r : ℚ) ≤ accProb C x := by
          unfold accProb
          exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) h2r_pos.le
        linarith
    have hmul_q : ((Finset.univ.filter (fun ρ : Fin r → Bool => bad x ρ)).card : ℚ) *
        (2 ^ n : ℚ) < (2 ^ r : ℚ) := by
      have hdiv := (div_lt_div_iff₀ h2r_pos h2n_pos).mp hcard_lt
      linarith
    have hcard_fn : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
    have hcard_fr : Fintype.card (Fin r → Bool) = 2 ^ r := by simp
    rw [hcard_fn, hcard_fr]
    exact_mod_cast hmul_q
  have hsum_lt := sum_card_filter_lt_of_forall bad S hbound hS_le
  rw [double_sum_card_filter S bad] at hsum_lt
  have hex : ∃ ρ : Fin r → Bool, (S.filter (fun x => bad x ρ)).card = 0 := by
    by_contra hnone
    push Not at hnone
    have hge : Fintype.card (Fin r → Bool) ≤
        ∑ ρ : Fin r → Bool, (S.filter (fun x => bad x ρ)).card := by
      calc Fintype.card (Fin r → Bool)
          = ∑ _ρ : Fin r → Bool, 1 := by simp
        _ ≤ ∑ ρ : Fin r → Bool, (S.filter (fun x => bad x ρ)).card :=
            Finset.sum_le_sum fun ρ _ => Nat.pos_of_ne_zero (hnone ρ)
    omega
  obtain ⟨ρ, hρ⟩ := hex
  have hempty : S.filter (fun x => bad x ρ) = ∅ := Finset.card_eq_zero.mp hρ
  refine ⟨ρ, C.fixCoins_wellFormed hwf ρ, C.fixCoins_depth ρ, C.fixCoins_size ρ, ?_, ?_⟩
  · intro x hyes
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hyes⟩
    have hnot : ¬ bad x ρ := fun hb => by
      have hmem : x ∈ S.filter (fun x => bad x ρ) := Finset.mem_filter.mpr ⟨hxS, hb⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty x hmem
    rw [C.fixCoins_eval ρ x]
    cases hev : C.eval (appendVec x ρ)
    · exact absurd (Or.inl ⟨hyes, hev⟩) hnot
    · rfl
  · intro x hno
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hno⟩
    have hnot : ¬ bad x ρ := fun hb => by
      have hmem : x ∈ S.filter (fun x => bad x ρ) := Finset.mem_filter.mpr ⟨hxS, hb⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty x hmem
    rw [C.fixCoins_eval ρ x]
    cases hev : C.eval (appendVec x ρ)
    · rfl
    · exact absurd (Or.inr ⟨hno, hev⟩) hnot

/-- **Stage 3 Total Derandomization (`abo84_derandomize_via_union_bound`):**
Whenever `TwoSidedErr C L p₀ p₁` holds with `p₀ < 1 / 2 ^ n` and `1 - 1 / 2 ^ n < p₁`,
hardwiring a union-bound coin string `ρ*` yields a deterministic `AC0Circ n` deciding `L`
with unchanged depth and size. -/
theorem abo84_derandomize_via_union_bound {n r : Nat} {C : ProbAC0 n r} (hwf : C.WellFormed)
    {L : (Fin n → Bool) → Bool} {p₀ p₁ : ℚ}
    (hp₀ : p₀ < (1 : ℚ) / 2 ^ n) (hp₁ : 1 - (1 : ℚ) / 2 ^ n < p₁)
    (herr : TwoSidedErr C L p₀ p₁) :
    ∃ D : AC0Circ n,
      D.WellFormed ∧ D.depth = C.depth ∧ D.size = C.size ∧
      ∀ x : Fin n → Bool, D.eval x = L x := by
  obtain ⟨ρ, hD_wf, hD_dep, hD_sz, hD_yes, hD_no⟩ :=
    abo84_derandomize_promise hwf (fun x ⟨h1, h0⟩ => by rw [h1] at h0; cases h0)
      hp₀ hp₁ herr.toPromise
  refine ⟨C.fixCoins ρ, hD_wf, hD_dep, hD_sz, fun x => ?_⟩
  cases hx : L x
  · exact hD_no x hx
  · exact hD_yes x hx

end Stage3AdlemanUnionBound

end PNP.ABO84DepthAmplificationCore
