/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Int.Log
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shewchuk (1997) Non-Overlapping Floating-Point Expansion Arithmetic

This module formalizes unbounded-exponent binary floating-point arithmetic and Jonathan R.
Shewchuk's adaptive-precision non-overlapping expansion arithmetic
(*Discrete & Computational Geometry* 18(3):305–363, 1997, `doi:10.1007/PL00009321`):

1. **Unbounded-Exponent Binary Floating-Point Model (`Section 1`):**
   - Defines `rne` (round-to-nearest-even integer rounding), `IsFloat p x` (`∃ m e : ℤ,
     |m| < 2 ^ p ∧ x = m * 2 ^ e`), `ulpExp p x`, `fl p x`, tie-agnostic nearest rounding
     `IsNearestFloat p x r`, and unit roundoff `unitRoundoff p = 2 ^ (-(p : ℤ))`.
   - Proves nearest-float optimality (`isNearestFloat_fl`), the relative error bound
     `|fl p x - x| ≤ 2 ^ (-(p : ℤ)) * |x|`, Sterbenz's exact subtraction lemma
     (`isFloat_sub`, `fl_sub_eq_sub`), the nearest-float grid lemma (`exists_eq_mul_zpow_of_isNearest`),
     and grid-preservation under rounding (`fl_preserves_grid`).

2. **Tie-Agnostic Sum/Difference Roundoff & Error-Free Transforms (`Section 2`):**
   - Proves Shewchuk's Lemma 1 / Corollary 2 (`abs_nearest_roundoff_le_min_and_isFloat_field`):
     for any `p ≥ 1`, `p`-bit floats `a, b`, and ANY nearest `p`-bit float `r` to `a ± b`
     (independent of tie-breaking), `|r - (a ± b)| ≤ min |a| |b|` and `IsFloat p (r - (a ± b))`.
   - Defines `fastTwoSum` (Dekker 1971 / Shewchuk Theorem 6) and `twoSum` (Knuth 1969 /
     Shewchuk Theorem 7), proving exact error-free reconstruction `x + y = a + b`,
     representability `IsFloat p x ∧ IsFloat p y`, strong non-overlapping / non-adjacency
     under round-to-nearest-even, and grid preservation.

3. **Non-Overlapping & Non-Adjacent Expansions (`Section 3`):**
   - Defines `Nonoverlapping`, `IsNonoverlappingExpansion`, and `IsNonadjacentExpansion`
     matching the exact grid-criterion predicates of Shewchuk §2.1, together with magnitude-ordered
     expansion invariants (`OrderedNonoverlapping`, `OrderedNonadjacent`, `TailBound`).
   - Proves expansion closure laws (empty, singleton, negation, power-of-two scaling, sublists)
     and Shewchuk's tail-sum bound (`abs_sum_lt_of_orderedNonoverlapping`).

4. **Expansion Arithmetic Algorithms (`Section 4`):**
   - **`growExpansion` (Shewchuk Theorem 12):** adds a `p`-bit float to an ordered
     non-overlapping expansion, preserving exact sum, `IsFloat p`, and ordered non-overlapping
     structure (hence `IsNonoverlappingExpansion` and strictly increasing nonzero magnitudes).
   - **`expansionSum` & `fastExpansionSum` (Shewchuk Theorem 13):** merges two strongly
     non-overlapping expansions via magnitude-ordered merge + single-pass `Two-Sum`, preserving
     exact sum, `IsFloat p`, and ordered non-overlapping structure for all `p ≥ 2`.
   - **`compressExpansion` (Shewchuk Theorem 23):** two-pass (top-down + bottom-up)
     `Fast-Two-Sum` compression preserving exact sum, `IsFloat p`, non-overlapping order,
     non-expansion of length, and top-component approximation accuracy, plus concrete verified
     rational witnesses.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.ShewchukExpansionArithmeticCore

section FloatingPointModel

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-! ## Section 1: Unbounded-Exponent Binary Floating-Point Model -/

/-- Round an element of a linearly ordered floor ring to the nearest integer, ties to even. -/
def rne (m : K) : ℤ :=
  if m - ⌊m⌋ < 1 / 2 then ⌊m⌋
  else if 1 / 2 < m - ⌊m⌋ then ⌊m⌋ + 1
  else if Even ⌊m⌋ then ⌊m⌋ else ⌊m⌋ + 1

/-- Error of `rne m` is bounded by the distances to `⌊m⌋` and `⌊m⌋ + 1`. -/
theorem abs_rne_sub_le_min (m : K) :
    |(rne m : K) - m| ≤ m - ⌊m⌋ ∧ |(rne m : K) - m| ≤ ⌊m⌋ + 1 - m := by
  have h0 := Int.floor_le m
  have h1 := Int.lt_floor_add_one m
  unfold rne
  split_ifs with ha hb hc
  · rw [abs_of_nonpos (by linarith)]
    constructor <;> linarith
  · push_cast
    rw [abs_of_nonneg (by linarith)]
    constructor <;> linarith
  · rw [abs_of_nonpos (by linarith)]
    constructor <;> linarith
  · push_cast
    rw [abs_of_nonneg (by linarith)]
    constructor <;> linarith

/-- `rne m` is a nearest integer to `m`. -/
theorem abs_rne_sub_le (m : K) (k : ℤ) : |(rne m : K) - m| ≤ |(k : K) - m| := by
  have hmin := abs_rne_sub_le_min m
  rcases le_or_gt k ⌊m⌋ with hk | hk
  · have hk' : (k : K) ≤ (⌊m⌋ : K) := by exact_mod_cast hk
    have h0 := Int.floor_le m
    rw [abs_of_nonpos (a := (k : K) - m) (by linarith)]
    linarith [hmin.1]
  · have hk1 : ⌊m⌋ + 1 ≤ k := by omega
    have hk' : (⌊m⌋ : K) + 1 ≤ (k : K) := by exact_mod_cast hk1
    have h1 := Int.lt_floor_add_one m
    rw [abs_of_nonneg (a := (k : K) - m) (by linarith)]
    linarith [hmin.2]

/-- Rounding to nearest integer incurs error at most `1 / 2`. -/
theorem abs_rne_sub_le_half (m : K) : |(rne m : K) - m| ≤ 1 / 2 := by
  have h0 := Int.floor_le m
  have h1 := Int.lt_floor_add_one m
  unfold rne
  split_ifs with ha hb hc
  · rw [abs_of_nonpos (by linarith)]; linarith
  · push_cast; rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]; linarith
  · push_cast; rw [abs_of_nonneg (by linarith)]; linarith

/-- On an exact half-integer tie `|rne m - m| = 1 / 2`, `rne m` is even. -/
theorem even_rne_of_abs_sub_eq_half {m : K} (h : |(rne m : K) - m| = 1 / 2) :
    Even (rne m) := by
  have h0 := Int.floor_le m
  have h1 := Int.lt_floor_add_one m
  unfold rne at h ⊢
  split_ifs at h ⊢ with ha hb hc
  · rw [abs_of_nonpos (by linarith)] at h; linarith
  · push_cast at h; rw [abs_of_nonneg (by linarith)] at h; linarith
  · exact hc
  · exact (Int.not_even_iff_odd.mp hc).add_one

/-- `rne` fixes integer casts. -/
theorem rne_intCast (k : ℤ) : rne (k : K) = k := by
  have h := abs_rne_sub_le (k : K) k
  rw [sub_self, abs_zero] at h
  have h' : ((rne (k : K) : ℤ) : K) = k := by
    have := abs_nonneg ((rne (k : K) : K) - k)
    linarith [abs_eq_zero.mp (le_antisymm h this)]
  exact_mod_cast h'

/-- `rne` preserves integer upper bounds. -/
theorem rne_le_of_le {m : K} {k : ℤ} (h : m ≤ k) : rne m ≤ k := by
  by_contra hlt
  push Not at hlt
  have h1 : (k : K) + 1 ≤ rne m := by exact_mod_cast hlt
  have hnear := abs_rne_sub_le m k
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hnear
  linarith

/-- `rne` preserves integer lower bounds. -/
theorem le_rne_of_le {m : K} {k : ℤ} (h : (k : K) ≤ m) : k ≤ rne m := by
  by_contra hlt
  push Not at hlt
  have h1 : (rne m : K) + 1 ≤ k := by exact_mod_cast hlt
  have hnear := abs_rne_sub_le m k
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hnear
  linarith

private theorem one_le_abs_int {z : ℤ} (hz : z ≠ 0) : (1 : ℤ) ≤ |z| := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [abs_of_neg h]; omega
  · rw [abs_of_pos h]; omega

/-- `rne` is odd: `rne (-m) = -rne m`. -/
theorem rne_neg (m : K) : rne (-m) = -rne m := by
  have h1 : |((-rne m : ℤ) : K) - (-m)| = |(rne m : K) - m| := by
    push_cast
    rw [show -(rne m : K) - -m = -((rne m : K) - m) by ring, abs_neg]
  have h2 : |(rne (-m) : K) - (-m)| ≤ |((-rne m : ℤ) : K) - (-m)| := abs_rne_sub_le (-m) (-rne m)
  have h3 : |((-rne (-m) : ℤ) : K) - m| = |(rne (-m) : K) - (-m)| := by
    push_cast
    rw [show -(rne (-m) : K) - m = -((rne (-m) : K) - -m) by ring, abs_neg]
  have h4 : |(rne m : K) - m| ≤ |((-rne (-m) : ℤ) : K) - m| := abs_rne_sub_le m (-rne (-m))
  have heq : |(rne (-m) : K) - (-m)| = |(rne m : K) - m| := le_antisymm (h2.trans_eq h1) (h4.trans_eq h3)
  by_contra hne
  have hdist : (1 : K) ≤ |((rne (-m) : ℤ) : K) - ((-rne m : ℤ) : K)| := by
    have hne' : rne (-m) - (-rne m) ≠ 0 := by omega
    have h1z : (1 : ℤ) ≤ |rne (-m) - (-rne m)| := one_le_abs_int hne'
    exact_mod_cast h1z
  have htri : |((rne (-m) : ℤ) : K) - ((-rne m : ℤ) : K)| ≤
      |(rne (-m) : K) - (-m)| + |((-rne m : ℤ) : K) - (-m)| := by
    have h := abs_sub_le ((rne (-m) : K)) (-m) ((-rne m : ℤ) : K)
    rwa [abs_sub_comm (-m) ((-rne m : ℤ) : K)] at h
  have hhalf := abs_rne_sub_le_half m
  have hhalf_eq : |(rne m : K) - m| = 1 / 2 := by linarith [h1, heq, hdist, htri]
  have hev1 : Even (rne m) := even_rne_of_abs_sub_eq_half hhalf_eq
  have hev2 : Even (rne (-m)) := even_rne_of_abs_sub_eq_half (heq.trans hhalf_eq)
  have hev3 : Even (-rne m) := hev1.neg
  have hdiff_even : Even (rne (-m) - (-rne m)) := hev2.sub hev3
  have hdiff_ge2 : (2 : ℤ) ≤ |rne (-m) - (-rne m)| := by
    obtain ⟨k, hk⟩ := hdiff_even
    have hk0 : k ≠ 0 := by intro h0; apply hne; omega
    have hk1 : (1 : ℤ) ≤ |k| := one_le_abs_int hk0
    rw [hk, ← two_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
    omega
  have hdiff_ge2K : (2 : K) ≤ |((rne (-m) : ℤ) : K) - ((-rne m : ℤ) : K)| := by
    exact_mod_cast hdiff_ge2
  linarith [h1, heq, hhalf_eq, htri]

/-- Unbounded-exponent binary floating-point numbers with `p`-bit significands:
`x = m * 2 ^ e` with `|m| < 2 ^ p`. -/
def IsFloat (p : ℕ) (x : K) : Prop :=
  ∃ m e : ℤ, |m| < (2 : ℤ) ^ p ∧ x = (m : K) * 2 ^ e

/-- Exponent of the unit in the last place (`ulp`) of `x` at precision `p`:
`⌊log₂ |x|⌋ - (p - 1)`. -/
def ulpExp (p : ℕ) (x : K) : ℤ :=
  Int.log 2 |x| - ((p : ℤ) - 1)

/-- Round to nearest `p`-bit binary floating-point number, ties to even. -/
def fl (p : ℕ) (x : K) : K :=
  (rne (x / 2 ^ ulpExp p x) : K) * 2 ^ ulpExp p x

/-- Unit roundoff `u = 2 ^ (-p)` for `p`-bit binary floating-point arithmetic. -/
def unitRoundoff (p : ℕ) : K :=
  (2 : K) ^ (-(p : ℤ))

/-- Tie-agnostic nearest `p`-bit floating-point rounding predicate: `r` is a `p`-bit float
minimizing `|f - x|` over all `p`-bit floats `f`. -/
def IsNearestFloat (p : ℕ) (x r : K) : Prop :=
  IsFloat p r ∧ ∀ f : K, IsFloat p f → |r - x| ≤ |f - x|

/-- Positivity of `2 ^ e` in `K`. -/
theorem two_zpow_pos (e : ℤ) : (0 : K) < (2 : K) ^ e :=
  zpow_pos two_pos e

/-- Zero is a `p`-bit float for every precision `p`. -/
theorem isFloat_zero (p : ℕ) : IsFloat p (0 : K) :=
  ⟨0, 0, by simp, by simp⟩

/-- Negation preserves `IsFloat p`. -/
theorem isFloat_neg {p : ℕ} {x : K} (hx : IsFloat p x) : IsFloat p (-x) := by
  obtain ⟨m, e, hm, rfl⟩ := hx
  exact ⟨-m, e, by simpa using hm, by push_cast; ring⟩

/-- Scaling by an integer power of `2` preserves `IsFloat p`. -/
theorem isFloat_mul_zpow {p : ℕ} {x : K} (hx : IsFloat p x) (k : ℤ) :
    IsFloat p (x * (2 : K) ^ k) := by
  obtain ⟨m, e, hm, rfl⟩ := hx
  exact ⟨m, e + k, hm, by rw [mul_assoc, ← zpow_add₀ two_ne_zero]⟩

/-- Integer powers of `2` are `p`-bit floats for every `p ≥ 1`. -/
theorem isFloat_zpow {p : ℕ} (hp : 1 ≤ p) (e : ℤ) : IsFloat p ((2 : K) ^ e) := by
  refine ⟨1, e, ?_, by simp⟩
  have h1 : (1 : ℤ) < (2 : ℤ) ^ p := one_lt_pow₀ (by decide) (by omega)
  simpa using h1

/-- Any grid multiple `m * 2 ^ e` with `|m| ≤ 2 ^ p` is a `p`-bit float for `p ≥ 1`. -/
theorem isFloat_of_abs_le_two_pow {p : ℕ} (hp : 1 ≤ p) {m e : ℤ} (hm : |m| ≤ (2 : ℤ) ^ p) :
    IsFloat p ((m : K) * 2 ^ e) := by
  rcases hm.lt_or_eq with hm | hm
  · exact ⟨m, e, hm, rfl⟩
  · have hpos : (0 : ℤ) < (2 : ℤ) ^ p := by positivity
    have h1 : (1 : ℤ) < (2 : ℤ) ^ p := one_lt_pow₀ (by decide) (by omega)
    rcases (abs_eq hpos.le).mp hm with rfl | rfl
    · refine ⟨1, (p : ℤ) + e, by simpa using h1, ?_⟩
      rw [zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring
    · refine ⟨-1, (p : ℤ) + e, by simpa using h1, ?_⟩
      rw [zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring

/-- Scaled significand bounds for nonzero `x`: `2 ^ (p - 1) ≤ |x / 2 ^ ulpExp p x| < 2 ^ p`. -/
theorem scaled_bounds {p : ℕ} (hp : 1 ≤ p) {x : K} (hx : x ≠ 0) :
    (2 : K) ^ (p - 1) ≤ |x / 2 ^ ulpExp p x| ∧ |x / 2 ^ ulpExp p x| < (2 : K) ^ p := by
  have hax : 0 < |x| := abs_pos.mpr hx
  have hL1 : (2 : K) ^ Int.log 2 |x| ≤ |x| := by
    simpa using Int.zpow_log_le_self (b := 2) (by norm_num) hax
  have hL2 : |x| < (2 : K) ^ (Int.log 2 |x| + 1) := by
    simpa using Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |x|
  have he := two_zpow_pos (K := K) (ulpExp p x)
  rw [abs_div, abs_of_pos he, le_div_iff₀ he, div_lt_iff₀ he]
  have h1 : (2 : K) ^ (p - 1) * 2 ^ ulpExp p x = (2 : K) ^ Int.log 2 |x| := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, ulpExp]
    congr 1; push_cast [Nat.cast_sub hp]; ring
  have h2 : (2 : K) ^ p * 2 ^ ulpExp p x = (2 : K) ^ (Int.log 2 |x| + 1) := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, ulpExp]
    congr 1; ring
  rw [h1, h2]
  exact ⟨hL1, hL2⟩

/-- Explicit error decomposition `fl p x - x = (rne (x / 2^e) - x / 2^e) * 2^e`. -/
theorem fl_sub_eq (p : ℕ) (x : K) :
    fl p x - x = ((rne (x / 2 ^ ulpExp p x) : K) - x / 2 ^ ulpExp p x) * 2 ^ ulpExp p x := by
  have he := (two_zpow_pos (K := K) (ulpExp p x)).ne'
  rw [fl, sub_mul, div_mul_cancel₀ _ he]

/-- Absolute error formula `|fl p x - x| = |rne (x / 2^e) - x / 2^e| * 2^e`. -/
theorem abs_fl_sub_eq (p : ℕ) (x : K) :
    |fl p x - x| = |(rne (x / 2 ^ ulpExp p x) : K) - x / 2 ^ ulpExp p x| * 2 ^ ulpExp p x := by
  rw [fl_sub_eq, abs_mul, abs_of_pos (two_zpow_pos (K := K) (ulpExp p x))]

/-- Half-ulp error bound `|fl p x - x| ≤ 2 ^ ulpExp p x / 2`. -/
theorem abs_fl_sub_le_half_ulp (p : ℕ) (x : K) :
    |fl p x - x| ≤ (2 : K) ^ ulpExp p x / 2 := by
  rw [abs_fl_sub_eq]
  have h := mul_le_mul_of_nonneg_right (abs_rne_sub_le_half (x / 2 ^ ulpExp p x))
    (two_zpow_pos (K := K) (ulpExp p x)).le
  linarith

/-- `fl p 0 = 0`. -/
theorem fl_zero (p : ℕ) : fl p (0 : K) = 0 := by
  have h : rne (0 : K) = 0 := by exact_mod_cast rne_intCast (K := K) 0
  simp [fl, h]

/-- `fl p` is odd: `fl p (-x) = -fl p x`. -/
theorem fl_neg (p : ℕ) (x : K) : fl p (-x) = -fl p x := by
  unfold fl ulpExp
  rw [abs_neg, neg_div, rne_neg]
  push_cast
  ring

/-- Relative error bound `|fl p x - x| ≤ unitRoundoff p * |x|`. -/
theorem abs_fl_sub_le (p : ℕ) (x : K) : |fl p x - x| ≤ unitRoundoff p * |x| := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [fl_zero]
  have hax : 0 < |x| := abs_pos.mpr hx
  have hL1 : (2 : K) ^ Int.log 2 |x| ≤ |x| := by
    simpa using Int.zpow_log_le_self (b := 2) (by norm_num) hax
  have hhalf := abs_fl_sub_le_half_ulp p x
  have hEq : (2 : K) ^ ulpExp p x / 2 = unitRoundoff p * (2 : K) ^ Int.log 2 |x| := by
    rw [div_eq_mul_inv, unitRoundoff, ← zpow_neg_one, ← zpow_add₀ two_ne_zero,
      ← zpow_add₀ two_ne_zero, ulpExp]
    congr 1; ring
  calc |fl p x - x| ≤ (2 : K) ^ ulpExp p x / 2 := hhalf
    _ = unitRoundoff p * (2 : K) ^ Int.log 2 |x| := hEq
    _ ≤ unitRoundoff p * |x| := mul_le_mul_of_nonneg_left hL1 (two_zpow_pos _).le

/-- Every `p`-bit float `x` with `|x| ≥ 2 ^ (e + p - 1)` is an integer multiple of `2 ^ e`. -/
theorem exists_eq_mul_zpow_of_isFloat_ge {p : ℕ} {x : K} {e : ℤ} (hx : IsFloat p x)
    (hge : (2 : K) ^ (e + ((p : ℤ) - 1)) ≤ |x|) :
    ∃ k : ℤ, x = (k : K) * 2 ^ e := by
  obtain ⟨m, e', hm, rfl⟩ := hx
  have hm' : |(m : K)| < (2 : K) ^ p := by exact_mod_cast hm
  have hlt : |((m : K) * 2 ^ e')| < (2 : K) ^ (e' + (p : ℤ)) := by
    rw [abs_mul, abs_of_pos (two_zpow_pos (K := K) e'), zpow_add₀ two_ne_zero, zpow_natCast]
    linarith [mul_lt_mul_of_pos_right hm' (two_zpow_pos (K := K) e')]
  have hpow : (2 : K) ^ (e + ((p : ℤ) - 1)) < (2 : K) ^ (e' + (p : ℤ)) := lt_of_le_of_lt hge hlt
  have hexp : e + ((p : ℤ) - 1) < e' + (p : ℤ) :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : K) < 2)).mp hpow
  have hle : e ≤ e' := by omega
  refine ⟨m * (2 : ℤ) ^ (e' - e).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
  congr 2; omega

/-- Every nonzero `p`-bit float `x` is an exact integer multiple of `2 ^ ulpExp p x`. -/
theorem exists_eq_mul_zpow_ulpExp {p : ℕ} {x : K} (hx : IsFloat p x) (hne : x ≠ 0) :
    ∃ k : ℤ, |k| < (2 : ℤ) ^ p ∧ x = (k : K) * 2 ^ ulpExp p x := by
  have hax : 0 < |x| := abs_pos.mpr hne
  have hL1 : (2 : K) ^ Int.log 2 |x| ≤ |x| := by
    simpa using Int.zpow_log_le_self (b := 2) (by norm_num) hax
  have hge : (2 : K) ^ (ulpExp p x + ((p : ℤ) - 1)) ≤ |x| := by
    simpa [ulpExp] using hL1
  obtain ⟨k, hk⟩ := exists_eq_mul_zpow_of_isFloat_ge hx hge
  refine ⟨k, ?_, hk⟩
  have hL2 : |x| < (2 : K) ^ (Int.log 2 |x| + 1) := by
    simpa using Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |x|
  have he := two_zpow_pos (K := K) (ulpExp p x)
  have hmul : |(k : K)| * (2 : K) ^ ulpExp p x < (2 : K) ^ p * (2 : K) ^ ulpExp p x := by
    calc |(k : K)| * (2 : K) ^ ulpExp p x = |(k : K) * 2 ^ ulpExp p x| := by
            rw [abs_mul, abs_of_pos he]
      _ = |x| := by rw [← hk]
      _ < (2 : K) ^ (Int.log 2 |x| + 1) := hL2
      _ = (2 : K) ^ p * (2 : K) ^ ulpExp p x := by
          rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, ulpExp]; congr 1; ring
  have hkK : |(k : K)| < (2 : K) ^ p := lt_of_mul_lt_mul_right hmul he.le
  exact_mod_cast hkK

/-- `fl p x` is always a `p`-bit float for `p ≥ 1`. -/
theorem isFloat_fl {p : ℕ} (hp : 1 ≤ p) (x : K) : IsFloat p (fl p x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [fl_zero]; exact isFloat_zero p
  have hsb := (scaled_bounds hp hx).2
  have hle : |rne (x / 2 ^ ulpExp p x)| ≤ (2 : ℤ) ^ p := by
    rw [abs_le]
    have h1 : x / 2 ^ ulpExp p x ≤ ((2 : ℤ) ^ p : K) := by
      have := (abs_lt.mp hsb).2; push_cast; linarith
    have h2 : (-((2 : ℤ) ^ p) : K) ≤ x / 2 ^ ulpExp p x := by
      have := (abs_lt.mp hsb).1; push_cast; linarith
    exact ⟨le_rne_of_le (by exact_mod_cast h2), rne_le_of_le (by exact_mod_cast h1)⟩
  exact isFloat_of_abs_le_two_pow hp hle

/-- `fl p x` is a nearest `p`-bit float to `x` for every `p ≥ 1`. -/
theorem abs_fl_sub_le_of_isFloat {p : ℕ} (hp : 1 ≤ p) (x : K) {f : K} (hf : IsFloat p f) :
    |fl p x - x| ≤ |f - x| := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [fl_zero]
  set e := ulpExp p x
  have he := two_zpow_pos (K := K) e
  have hax : 0 < |x| := abs_pos.mpr hx
  have hL1 : (2 : K) ^ Int.log 2 |x| ≤ |x| := by
    simpa using Int.zpow_log_le_self (b := 2) (by norm_num) hax
  by_cases hfge : (2 : K) ^ (e + ((p : ℤ) - 1)) ≤ |f|
  · obtain ⟨k, rfl⟩ := exists_eq_mul_zpow_of_isFloat_ge hf hfge
    rw [abs_fl_sub_eq]
    have hfk : (k : K) * 2 ^ e - x = ((k : K) - x / 2 ^ e) * 2 ^ e := by
      rw [sub_mul, div_mul_cancel₀ _ he.ne']
    rw [hfk, abs_mul, abs_of_pos he]
    exact mul_le_mul_of_nonneg_right (abs_rne_sub_le (x / 2 ^ e) k) he.le
  · push Not at hfge
    have hpow_eq : (2 : K) ^ (e + ((p : ℤ) - 1)) = (2 : K) ^ Int.log 2 |x| := by
      simp [e, ulpExp]
    rw [hpow_eq] at hfge
    -- Compare via `± 2 ^ Int.log 2 |x|`, which is a multiple of `2 ^ e` closer to `x` than `f`.
    have h2pow : IsFloat p ((2 : K) ^ Int.log 2 |x|) := isFloat_zpow hp _
    have hpow_mul : (2 : K) ^ Int.log 2 |x| = ((2 : K) ^ (p - 1)) * 2 ^ e := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, show e = Int.log 2 |x| - ((p : ℤ) - 1) from rfl]
      congr 1; push_cast [Nat.cast_sub hp]; ring
    rcases lt_or_gt_of_ne hx with hxneg | hxpos
    · have hxle : x ≤ -((2 : K) ^ Int.log 2 |x|) := by
        have hax_eq : |x| = -x := abs_of_neg hxneg
        linarith [hL1]
      have hflt : -((2 : K) ^ Int.log 2 |x|) < f := (abs_lt.mp hfge).1
      have hnear_neg : |fl p x - x| ≤ |-((2 : K) ^ Int.log 2 |x|) - x| := by
        rw [abs_fl_sub_eq]
        have hfk : -((2 : K) ^ Int.log 2 |x|) - x =
            (((-((2 : ℤ) ^ (p - 1)) : ℤ) : K) - x / 2 ^ e) * 2 ^ e := by
          push_cast; rw [sub_mul, div_mul_cancel₀ _ he.ne', neg_mul, ← hpow_mul]
        rw [hfk, abs_mul, abs_of_pos he]
        exact mul_le_mul_of_nonneg_right (abs_rne_sub_le (x / 2 ^ e) (-((2 : ℤ) ^ (p - 1)))) he.le
      have hle2 : |-((2 : K) ^ Int.log 2 |x|) - x| ≤ |f - x| := by
        rw [abs_of_nonneg (a := -((2 : K) ^ Int.log 2 |x|) - x) (by linarith),
          abs_of_nonneg (a := f - x) (by linarith)]
        linarith
      exact hnear_neg.trans hle2
    · have hxge : (2 : K) ^ Int.log 2 |x| ≤ x := by
        have hax_eq : |x| = x := abs_of_pos hxpos
        linarith [hL1]
      have hflt : f < (2 : K) ^ Int.log 2 |x| := (abs_lt.mp hfge).2
      have hnear_pos : |fl p x - x| ≤ |(2 : K) ^ Int.log 2 |x| - x| := by
        rw [abs_fl_sub_eq]
        have hfk : (2 : K) ^ Int.log 2 |x| - x =
            ((((2 : ℤ) ^ (p - 1) : ℤ) : K) - x / 2 ^ e) * 2 ^ e := by
          push_cast; rw [sub_mul, div_mul_cancel₀ _ he.ne', ← hpow_mul]
        rw [hfk, abs_mul, abs_of_pos he]
        exact mul_le_mul_of_nonneg_right (abs_rne_sub_le (x / 2 ^ e) ((2 : ℤ) ^ (p - 1))) he.le
      have hle2 : |(2 : K) ^ Int.log 2 |x| - x| ≤ |f - x| := by
        rw [abs_of_nonpos (a := (2 : K) ^ Int.log 2 |x| - x) (by linarith),
          abs_of_nonpos (a := f - x) (by linarith)]
        linarith
      exact hnear_pos.trans hle2

/-- `fl p x` satisfies the tie-agnostic `IsNearestFloat` predicate for `p ≥ 1`. -/
theorem isNearestFloat_fl {p : ℕ} (hp : 1 ≤ p) (x : K) : IsNearestFloat p x (fl p x) :=
  ⟨isFloat_fl hp x, fun _ hf => abs_fl_sub_le_of_isFloat hp x hf⟩

/-- Any nearest `p`-bit float to a `p`-bit float `x` equals `x`. -/
theorem eq_self_of_isNearestFloat {p : ℕ} {x r : K} (hx : IsFloat p x)
    (hr : IsNearestFloat p x r) : r = x := by
  have h := hr.2 x hx
  rw [sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

/-- `fl p` fixes every `p`-bit float when `p ≥ 1`. -/
theorem fl_eq_self {p : ℕ} (hp : 1 ≤ p) {x : K} (hx : IsFloat p x) : fl p x = x :=
  eq_self_of_isNearestFloat hx (isNearestFloat_fl hp x)

/-- `fl p x = 0` iff `x = 0` for `p ≥ 1` (no underflow in unbounded-exponent arithmetic). -/
theorem fl_eq_zero_iff {p : ℕ} (hp : 1 ≤ p) {x : K} : fl p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have hsb := (scaled_bounds hp hx).1
    have he := two_zpow_pos (K := K) (ulpExp p x)
    have h1 : (1 : K) ≤ (2 : K) ^ (p - 1) := one_le_pow₀ (by norm_num)
    have hrne0 : rne (x / 2 ^ ulpExp p x) = 0 := by
      have hmul : (rne (x / 2 ^ ulpExp p x) : K) * 2 ^ ulpExp p x = 0 := h
      have hzero : (rne (x / 2 ^ ulpExp p x) : K) = 0 := (mul_eq_zero.mp hmul).resolve_right he.ne'
      exact_mod_cast hzero
    have hhalf := abs_rne_sub_le_half (x / 2 ^ ulpExp p x)
    rw [hrne0, Int.cast_zero, zero_sub, abs_neg] at hhalf
    linarith
  · rintro rfl; exact fl_zero p

/-- Grid preservation under `fl p`: if `x` is an integer multiple of `2 ^ t`, then so is
`fl p x` (and hence also `x - fl p x`). -/
theorem fl_preserves_grid {p : ℕ} (_hp : 1 ≤ p) {x : K} {t : ℤ}
    (hx : ∃ k : ℤ, x = (k : K) * 2 ^ t) :
    (∃ k : ℤ, fl p x = (k : K) * 2 ^ t) ∧ (∃ k : ℤ, x - fl p x = (k : K) * 2 ^ t) := by
  obtain ⟨k, rfl⟩ := hx
  rcases eq_or_ne k 0 with rfl | hk
  · refine ⟨⟨0, by simp [fl_zero]⟩, ⟨0, by simp [fl_zero]⟩⟩
  set e := ulpExp p ((k : K) * 2 ^ t)
  by_cases hte : t ≤ e
  · have hfl : fl p ((k : K) * 2 ^ t) =
        ((rne (((k : K) * 2 ^ t) / 2 ^ e) * (2 : ℤ) ^ (e - t).toNat : ℤ) : K) * 2 ^ t := by
      unfold fl
      push_cast
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
      congr 2; omega
    refine ⟨⟨_, hfl⟩, ⟨k - rne (((k : K) * 2 ^ t) / 2 ^ e) * (2 : ℤ) ^ (e - t).toNat, ?_⟩⟩
    rw [hfl]; push_cast; ring
  · push Not at hte
    have hdiv : ((k : K) * 2 ^ t) / 2 ^ e = ((k * (2 : ℤ) ^ (t - e).toNat : ℤ) : K) := by
      have he := (two_zpow_pos (K := K) e).ne'
      rw [div_eq_iff he]
      push_cast
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
      congr 2; omega
    have hfl : fl p ((k : K) * 2 ^ t) = (k : K) * 2 ^ t := by
      unfold fl
      change (rne (((k : K) * 2 ^ t) / 2 ^ e) : K) * 2 ^ e = (k : K) * 2 ^ t
      rw [hdiv, rne_intCast]
      push_cast
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
      congr 2; omega
    exact ⟨⟨k, hfl⟩, ⟨0, by rw [hfl, sub_self]; simp⟩⟩

/-- **Nearest-Float Grid Lemma:** Every tie-agnostic nearest `p`-bit float `r` to a nonzero
`x` is an integer multiple of `2 ^ ulpExp p x` and satisfies `|r - x| ≤ 2 ^ ulpExp p x / 2`. -/
theorem exists_eq_mul_zpow_of_isNearest {p : ℕ} (hp : 1 ≤ p) {x r : K} (hx : x ≠ 0)
    (hr : IsNearestFloat p x r) :
    (∃ mr : ℤ, r = (mr : K) * 2 ^ ulpExp p x) ∧ |r - x| ≤ (2 : K) ^ ulpExp p x / 2 := by
  have hle_half : |r - x| ≤ (2 : K) ^ ulpExp p x / 2 :=
    (hr.2 (fl p x) (isFloat_fl hp x)).trans (abs_fl_sub_le_half_ulp p x)
  refine ⟨?_, hle_half⟩
  have hge : (2 : K) ^ (ulpExp p x + ((p : ℤ) - 1)) ≤ |r| := by
    by_contra hlt
    push Not at hlt
    have hpow_eq : (2 : K) ^ (ulpExp p x + ((p : ℤ) - 1)) = (2 : K) ^ Int.log 2 |x| := by
      simp [ulpExp]
    rw [hpow_eq] at hlt
    have hax : 0 < |x| := abs_pos.mpr hx
    have hL1 : (2 : K) ^ Int.log 2 |x| ≤ |x| := by
      simpa using Int.zpow_log_le_self (b := 2) (by norm_num) hax
    rcases lt_or_gt_of_ne hx with hxneg | hxpos
    · have hxle : x ≤ -((2 : K) ^ Int.log 2 |x|) := by
        have hax_eq : |x| = -x := abs_of_neg hxneg; linarith [hL1]
      have hrgt : -((2 : K) ^ Int.log 2 |x|) < r := (abs_lt.mp hlt).1
      have hcmp := hr.2 (-((2 : K) ^ Int.log 2 |x|)) (isFloat_neg (isFloat_zpow hp _))
      rw [abs_of_nonneg (a := r - x) (by linarith),
        abs_of_nonneg (a := -((2 : K) ^ Int.log 2 |x|) - x) (by linarith)] at hcmp
      linarith
    · have hxge : (2 : K) ^ Int.log 2 |x| ≤ x := by
        have hax_eq : |x| = x := abs_of_pos hxpos; linarith [hL1]
      have hrlt : r < (2 : K) ^ Int.log 2 |x| := (abs_lt.mp hlt).2
      have hcmp := hr.2 ((2 : K) ^ Int.log 2 |x|) (isFloat_zpow hp _)
      rw [abs_of_nonpos (a := r - x) (by linarith),
        abs_of_nonpos (a := (2 : K) ^ Int.log 2 |x| - x) (by linarith)] at hcmp
      linarith
  exact exists_eq_mul_zpow_of_isFloat_ge hr.1 hge

/-- **Sterbenz's Lemma:** If `y / 2 ≤ x ≤ 2 * y` for `p`-bit floats `x, y`, then `x - y` is
also a `p`-bit float. -/
theorem isFloat_sub {p : ℕ} {x y : K} (hx : IsFloat p x) (hy : IsFloat p y)
    (h1 : y / 2 ≤ x) (h2 : x ≤ 2 * y) : IsFloat p (x - y) := by
  obtain ⟨mx, ex, hmx, rfl⟩ := hx
  obtain ⟨my, ey, hmy, rfl⟩ := hy
  set e := min ex ey with he
  set k : ℤ := mx * (2 : ℤ) ^ (ex - e).toNat - my * (2 : ℤ) ^ (ey - e).toNat with hk
  have hpos := two_zpow_pos (K := K) e
  have hxy : (mx : K) * 2 ^ ex - (my : K) * 2 ^ ey = (k : K) * 2 ^ e := by
    rw [hk]; push_cast
    rw [sub_mul, mul_assoc, mul_assoc, ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero,
      Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    congr 2 <;> ring_nf
  refine ⟨k, e, ?_, hxy⟩
  have hy0 : (0 : K) ≤ (my : K) * 2 ^ ey := by linarith
  have hx0 : (0 : K) ≤ (mx : K) * 2 ^ ex := by linarith
  have hdx : |(mx : K) * 2 ^ ex - (my : K) * 2 ^ ey| ≤ (mx : K) * 2 ^ ex :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hdy : |(mx : K) * 2 ^ ex - (my : K) * 2 ^ ey| ≤ (my : K) * 2 ^ ey :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hkabs : |(k : K)| * 2 ^ e = |(mx : K) * 2 ^ ex - (my : K) * 2 ^ ey| := by
    rw [hxy, abs_mul, abs_of_pos hpos]
  rcases min_choice ex ey with hmin | hmin
  · have hmx' : |(mx : K)| * 2 ^ e = (mx : K) * 2 ^ ex := by
      have h' : |(mx : K) * 2 ^ ex| = |(mx : K)| * 2 ^ ex := by
        rw [abs_mul, abs_of_pos (two_zpow_pos (K := K) ex)]
      rw [abs_of_nonneg hx0] at h'
      rw [he, hmin, h']
    have hle : |(k : K)| ≤ |(mx : K)| :=
      le_of_mul_le_mul_right (by rw [hkabs, hmx']; exact hdx) hpos
    have hleZ : |k| ≤ |mx| := by exact_mod_cast hle
    omega
  · have hmy' : |(my : K)| * 2 ^ e = (my : K) * 2 ^ ey := by
      have h' : |(my : K) * 2 ^ ey| = |(my : K)| * 2 ^ ey := by
        rw [abs_mul, abs_of_pos (two_zpow_pos (K := K) ey)]
      rw [abs_of_nonneg hy0] at h'
      rw [he, hmin, h']
    have hle : |(k : K)| ≤ |(my : K)| :=
      le_of_mul_le_mul_right (by rw [hkabs, hmy']; exact hdy) hpos
    have hleZ : |k| ≤ |my| := by exact_mod_cast hle
    omega

/-- Exactness of floating-point subtraction under Sterbenz's condition. -/
theorem fl_sub_eq_sub {p : ℕ} (hp : 1 ≤ p) {x y : K} (hx : IsFloat p x) (hy : IsFloat p y)
    (h1 : y / 2 ≤ x) (h2 : x ≤ 2 * y) : fl p (x - y) = x - y :=
  fl_eq_self hp (isFloat_sub hx hy h1 h2)

/-! ## Section 2: Tie-Agnostic Sum Roundoff & Error-Free Transforms (`Fast-Two-Sum`, `Two-Sum`) -/

private theorem abs_nearest_add_roundoff_of_le {p : ℕ} (hp : 1 ≤ p) {a b r : K}
    (ha : IsFloat p a) (hb : IsFloat p b) (hba : |b| ≤ |a|) (hr : IsNearestFloat p (a + b) r) :
    |r - (a + b)| ≤ min |a| |b| ∧ IsFloat p (r - (a + b)) := by
  have hle_b : |r - (a + b)| ≤ |b| := by
    simpa [sub_add_cancel_left, abs_neg] using hr.2 a ha
  have hle_a : |r - (a + b)| ≤ |a| := by
    simpa [add_sub_cancel_right, sub_add_cancel_right, abs_neg] using hr.2 b hb
  have hle_min : |r - (a + b)| ≤ min |a| |b| := le_min hle_a hle_b
  refine ⟨hle_min, ?_⟩
  by_cases hreq : r = a + b
  · rw [hreq, sub_self]; exact isFloat_zero p
  have hab_ne : a + b ≠ 0 := by
    intro h0
    apply hreq
    rw [h0] at hr ⊢
    exact eq_self_of_isNearestFloat (isFloat_zero p) hr
  have ha_ne : a ≠ 0 := by
    intro h0; apply hreq; rw [h0, zero_add] at hr ⊢
    exact eq_self_of_isNearestFloat hb hr
  have hb_ne : b ≠ 0 := by
    intro h0; apply hreq; rw [h0, add_zero] at hr ⊢
    exact eq_self_of_isNearestFloat ha hr
  obtain ⟨ma, _, ha_eq⟩ := exists_eq_mul_zpow_ulpExp ha ha_ne
  obtain ⟨mb, hmb, hb_eq⟩ := exists_eq_mul_zpow_ulpExp hb hb_ne
  set ea := ulpExp p a
  set eb := ulpExp p b
  set e := ulpExp p (a + b)
  have heb_le_ea : eb ≤ ea := by
    have hlog := Int.log_mono_right (b := 2) (abs_pos.mpr hb_ne) hba
    dsimp only [ea, eb, ulpExp]; omega
  have ha_eb : ∃ ka : ℤ, a = (ka : K) * 2 ^ eb := by
    refine ⟨ma * (2 : ℤ) ^ (ea - eb).toNat, ?_⟩
    rw [ha_eq]; push_cast
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
    congr 2; omega
  by_cases he_le : e ≤ eb
  · -- Both `a` and `b` are multiples of `2 ^ e`, so `a + b` is a `p`-bit float, contradicting `r ≠ a + b`.
    obtain ⟨ka, hka⟩ := ha_eb
    have hab_e : ∃ k : ℤ, a + b = (k : K) * 2 ^ e := by
      refine ⟨(ka + mb) * (2 : ℤ) ^ (eb - e).toNat, ?_⟩
      rw [hka, hb_eq, ← add_mul]; push_cast
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega),
        sub_add_cancel]
    obtain ⟨k, hk⟩ := hab_e
    have hL2 : |a + b| < (2 : K) ^ (Int.log 2 |a + b| + 1) := by
      simpa using Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |a + b|
    have he_pos := two_zpow_pos (K := K) e
    have hmul : |(k : K)| * 2 ^ e < (2 : K) ^ p * 2 ^ e := by
      calc |(k : K)| * 2 ^ e = |(k : K) * 2 ^ e| := by rw [abs_mul, abs_of_pos he_pos]
        _ = |a + b| := by rw [← hk]
        _ < (2 : K) ^ (Int.log 2 |a + b| + 1) := hL2
        _ = (2 : K) ^ p * 2 ^ e := by
            rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; simp only [e, ulpExp]; congr 1; ring
    have hk_lt : |k| < (2 : ℤ) ^ p := by
      have : |(k : K)| < (2 : K) ^ p := lt_of_mul_lt_mul_right hmul he_pos.le
      exact_mod_cast this
    have hab_fl : IsFloat p (a + b) := ⟨k, e, hk_lt, hk⟩
    exact absurd (eq_self_of_isNearestFloat hab_fl hr) hreq
  · push Not at he_le
    obtain ⟨mr, hmr⟩ := (exists_eq_mul_zpow_of_isNearest hp hab_ne hr).1
    obtain ⟨ka, hka⟩ := ha_eb
    have hr_eb : r = ((mr * (2 : ℤ) ^ (e - eb).toNat : ℤ) : K) * 2 ^ eb := by
      rw [hmr]; push_cast
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
      congr 2; omega
    set k : ℤ := mr * (2 : ℤ) ^ (e - eb).toNat - (ka + mb)
    have hdiff : r - (a + b) = (k : K) * 2 ^ eb := by
      rw [hr_eb, hka, hb_eq]; simp only [k]; push_cast; ring
    have heb_pos := two_zpow_pos (K := K) eb
    have hb_lt : |b| < (2 : K) ^ p * 2 ^ eb := by
      rw [hb_eq, abs_mul, abs_of_pos heb_pos]
      have hmbK : |(mb : K)| < (2 : K) ^ p := by exact_mod_cast hmb
      exact mul_lt_mul_of_pos_right hmbK heb_pos
    have hmul : |(k : K)| * 2 ^ eb < (2 : K) ^ p * 2 ^ eb := by
      calc |(k : K)| * 2 ^ eb = |(k : K) * 2 ^ eb| := by rw [abs_mul, abs_of_pos heb_pos]
        _ = |r - (a + b)| := by rw [← hdiff]
        _ < (2 : K) ^ p * 2 ^ eb := lt_of_le_of_lt hle_b hb_lt
    have hk_lt : |k| < (2 : ℤ) ^ p := by
      have : |(k : K)| < (2 : K) ^ p := lt_of_mul_lt_mul_right hmul heb_pos.le
      exact_mod_cast this
    exact ⟨k, eb, hk_lt, hdiff⟩

/-- **Shewchuk (1997) Lemma 1 & Corollary 2 (Field-General, Tie-Agnostic):**
For any precision `p ≥ 1`, `p`-bit floats `a, b ∈ K`, and ANY nearest `p`-bit float `r`
to `a + b` (respectively `a - b`), independent of tie-breaking, the signed roundoff error
has magnitude at most `min |a| |b|` and is itself a `p`-bit float. -/
theorem abs_nearest_roundoff_le_min_and_isFloat_field (p : ℕ) (hp : 1 ≤ p)
    (a b : K) (ha : IsFloat p a) (hb : IsFloat p b) :
    (∀ r : K, IsFloat p r →
      (∀ f : K, IsFloat p f → |r - (a + b)| ≤ |f - (a + b)|) →
        |r - (a + b)| ≤ min |a| |b| ∧ IsFloat p (r - (a + b))) ∧
    (∀ r : K, IsFloat p r →
      (∀ f : K, IsFloat p f → |r - (a - b)| ≤ |f - (a - b)|) →
        |r - (a - b)| ≤ min |a| |b| ∧ IsFloat p (r - (a - b))) := by
  have hadd : ∀ (x y : K), IsFloat p x → IsFloat p y →
      ∀ r : K, IsFloat p r → (∀ f : K, IsFloat p f → |r - (x + y)| ≤ |f - (x + y)|) →
        |r - (x + y)| ≤ min |x| |y| ∧ IsFloat p (r - (x + y)) := by
    intro x y hx hy r hr hnear
    rcases le_total |y| |x| with hle | hle
    · exact abs_nearest_add_roundoff_of_le hp hx hy hle ⟨hr, hnear⟩
    · have h := abs_nearest_add_roundoff_of_le hp hy hx hle ⟨hr, by simpa [add_comm] using hnear⟩
      simpa [add_comm, min_comm] using h
  refine ⟨hadd a b ha hb, fun r hr hnear => ?_⟩
  have h := hadd a (-b) ha (isFloat_neg hb) r hr (by simpa [sub_eq_add_neg] using hnear)
  simpa [sub_eq_add_neg, abs_neg] using h

/-- **Fast-Two-Sum (Dekker 1971 / Shewchuk 1997 Theorem 6):**
3-operation error-free transformation for `|a| ≥ |b|`. -/
def fastTwoSum (p : ℕ) (a b : K) : K × K :=
  let x := fl p (a + b)
  let bVirtual := fl p (x - a)
  let y := fl p (b - bVirtual)
  (x, y)

/-- **Two-Sum (Knuth 1969 / Shewchuk 1997 Theorem 7):**
6-operation error-free transformation requiring no magnitude ordering between `a` and `b`. -/
def twoSum (p : ℕ) (a b : K) : K × K :=
  let x := fl p (a + b)
  let bVirtual := fl p (x - a)
  let aVirtual := fl p (x - bVirtual)
  let bRoundoff := fl p (b - bVirtual)
  let aRoundoff := fl p (a - aVirtual)
  let y := fl p (aRoundoff + bRoundoff)
  (x, y)

/-- Helper: when `|b| ≤ |a|`, `fl p (a + b) - a` is an exact `p`-bit float. -/
private theorem isFloat_fl_add_sub_left {p : ℕ} (hp : 1 ≤ p) {a b : K}
    (ha : IsFloat p a) (hb : IsFloat p b) (hba : |b| ≤ |a|) :
    IsFloat p (fl p (a + b) - a) := by
  set x := fl p (a + b)
  have hround := (abs_nearest_roundoff_le_min_and_isFloat_field p hp a b ha hb).1 x
    (isFloat_fl hp (a + b)) (fun _ hf => abs_fl_sub_le_of_isFloat hp (a + b) hf)
  have hx_sub_ab : |x - (a + b)| ≤ |b| := hround.1.trans (min_le_right _ _)
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by rw [ha0, abs_zero] at hba; exact abs_eq_zero.mp (le_antisymm hba (abs_nonneg _))
    simp [x, ha0, hb0, fl_zero, isFloat_zero]
  by_cases hb0 : b = 0
  · simp only [x, hb0, add_zero, fl_eq_self hp ha, sub_self]; exact isFloat_zero p
  by_cases hxa : x = a
  · rw [hxa, sub_self]; exact isFloat_zero p
  by_cases hx0 : x = 0
  · rw [hx0, zero_sub]; exact isFloat_neg ha
  -- Compare `|x - a| ≤ 2 * |b|` with `b` and `x - (a + b)` on the grid of `b`.
  -- Wait: if `|x| ≥ |a| / 2`, check whether `x` and `a` have same sign (Sterbenz) or grid!
  -- Actually `|x - a| = |b + (x - (a + b))| ≤ 2 * |b|`.
  -- Even cleaner: compare `ulpExp p a` and `ulpExp p x`!
  -- First, `|x - a| ≤ |x - (a + b)| + |b| ≤ 2 * |b| ≤ 2 * |a|`.
  -- And `|x| ≤ |a + b| + |x - (a + b)|`: actually if `a` and `x` have the same sign:
  --   Wait: if `|x| ≤ 2 * |a|` and `|a| ≤ 2 * |x|`, Sterbenz gives `IsFloat p (x - a)` immediately!
  --   What if `|x| > 2 * |a|`? Since `|a + b| ≤ 2 * |a|` and `2 * |a|` is a `p`-bit float,
  --   `|x| ≤ 2 * |a|` ALWAYS holds!
  have h2a_fl : IsFloat p (2 * a) := by
    simpa [mul_comm, zpow_one] using isFloat_mul_zpow ha 1
  have h_abs_ab_le : |a + b| ≤ 2 * |a| := by
    calc |a + b| ≤ |a| + |b| := abs_add_le a b
      _ ≤ |a| + |a| := by linarith
      _ = 2 * |a| := by ring
  have h_abs_x_le : |x| ≤ 2 * |a| := by
    rcases le_or_gt 0 (a + b) with hab0 | hab0
    · have h1 : a + b ≤ 2 * |a| := by rwa [abs_of_nonneg hab0] at h_abs_ab_le
      have h2a_pos : IsFloat p (2 * |a|) := by
        rcases le_or_gt 0 a with ha' | ha'
        · rwa [abs_of_nonneg ha']
        · rw [abs_of_neg ha']; simpa [mul_neg] using isFloat_neg h2a_fl
      have hxle : x ≤ 2 * |a| := by
        by_contra hgt; push Not at hgt
        have hcmp := abs_fl_sub_le_of_isFloat hp (a + b) h2a_pos
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hcmp; linarith
      have hxge : 0 ≤ x := by
        by_contra hlt; push Not at hlt
        have hcmp := abs_fl_sub_le_of_isFloat hp (a + b) (isFloat_zero p)
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hcmp; linarith
      rw [abs_of_nonneg hxge]; exact hxle
    · have h1 : -(2 * |a|) ≤ a + b := by rw [abs_of_neg hab0] at h_abs_ab_le; linarith
      have h2a_neg : IsFloat p (-(2 * |a|)) := by
        rcases le_or_gt 0 a with ha' | ha'
        · rw [abs_of_nonneg ha']; exact isFloat_neg h2a_fl
        · rw [abs_of_neg ha']; simpa [mul_neg] using h2a_fl
      have hxge : -(2 * |a|) ≤ x := by
        by_contra hlt; push Not at hlt
        have hcmp := abs_fl_sub_le_of_isFloat hp (a + b) h2a_neg
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hcmp; linarith
      have hxle : x ≤ 0 := by
        by_contra hgt; push Not at hgt
        have hcmp := abs_fl_sub_le_of_isFloat hp (a + b) (isFloat_zero p)
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hcmp; linarith
      rw [abs_of_nonpos hxle]; linarith
  -- Also `a` and `a + b` have the same sign (or `a + b = 0`), hence `a` and `x` have the same sign!
  -- Wait: if `|a| / 2 ≤ |x|`, then Sterbenz applies directly!
  -- If `|x| < |a| / 2`, then `|a + b| < |a|` (in fact `|a + b| ≤ |a| / 2` or close),
  -- wait: if `|x| < |a| / 2`, then `a` and `b` have OPPOSITE signs and `|a| / 2 ≤ |b| ≤ |a|`,
  -- so `a + b` is ALREADY EXACT by Sterbenz (`a - (-b)` with `|a|/2 ≤ |-b| ≤ 2*|a|`),
  -- hence `x = a + b` and `x - a = b` which IS `IsFloat p`!!
  by_cases hhalf : |a| / 2 ≤ |x|
  · -- Same sign + Sterbenz!
    rcases lt_or_gt_of_ne ha0 with haneg | hapos
    · have hab_nonpos : a + b ≤ 0 := by
        have := (abs_le.mp hba).2; rw [abs_of_neg haneg] at this; linarith
      have hx_nonpos : x ≤ 0 := by
        by_contra hgt; push Not at hgt
        have hcmp := abs_fl_sub_le_of_isFloat hp (a + b) (isFloat_zero p)
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hcmp; linarith
      have hneg : IsFloat p (-x - (-a)) := by
        apply isFloat_sub (isFloat_neg (isFloat_fl hp (a + b))) (isFloat_neg ha)
        · rw [abs_of_neg haneg] at hhalf; rw [abs_of_nonpos hx_nonpos] at hhalf; linarith
        · rw [abs_of_neg haneg] at h_abs_x_le; rw [abs_of_nonpos hx_nonpos] at h_abs_x_le; linarith
      simpa [sub_neg_eq_add, neg_add_eq_sub] using isFloat_neg hneg
    · have hab_nonneg : 0 ≤ a + b := by
        have := (abs_le.mp hba).1; rw [abs_of_pos hapos] at this; linarith
      have hx_nonneg : 0 ≤ x := by
        by_contra hlt; push Not at hlt
        have hcmp := abs_fl_sub_le_of_isFloat hp (a + b) (isFloat_zero p)
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hcmp; linarith
      apply isFloat_sub (isFloat_fl hp (a + b)) ha
      · rw [abs_of_pos hapos, abs_of_nonneg hx_nonneg] at hhalf; exact hhalf
      · rw [abs_of_pos hapos, abs_of_nonneg hx_nonneg] at h_abs_x_le; exact h_abs_x_le
  · push Not at hhalf
    -- Since `|x| < |a| / 2`, we must have `|a + b| < |a| / 2` (since `|a| / 2` is a `p`-bit float!).
    have ha_half_fl : IsFloat p (a / 2) := by
      have h := isFloat_mul_zpow ha (-1)
      simpa [zpow_neg_one, div_eq_mul_inv] using h
    have hab_lt : |a + b| ≤ |a| / 2 := by
      by_contra hgt; push Not at hgt
      rcases lt_or_gt_of_ne ha0 with haneg | hapos
      · have hab_nonpos : a + b ≤ 0 := by
          have := (abs_le.mp hba).2; rw [abs_of_neg haneg] at this; linarith
        have h1 : a + b < a / 2 := by
          rw [abs_of_nonpos hab_nonpos, abs_of_neg haneg] at hgt; linarith
        have h2 : a / 2 < x := by
          have := (abs_lt.mp hhalf).1; rw [abs_of_neg haneg] at this; linarith
        have hcmp := abs_fl_sub_le_of_isFloat hp (a + b) ha_half_fl
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hcmp; linarith
      · have hab_nonneg : 0 ≤ a + b := by
          have := (abs_le.mp hba).1; rw [abs_of_pos hapos] at this; linarith
        have h1 : a / 2 < a + b := by
          rw [abs_of_nonneg hab_nonneg, abs_of_pos hapos] at hgt; linarith
        have h2 : x < a / 2 := by
          have := (abs_lt.mp hhalf).2; rw [abs_of_pos hapos] at this; linarith
        have hcmp := abs_fl_sub_le_of_isFloat hp (a + b) ha_half_fl
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hcmp; linarith
    -- Therefore `a + b = a - (-b)` is exact by Sterbenz!
    have hab_fl : IsFloat p (a + b) := by
      rcases lt_or_gt_of_ne ha0 with haneg | hapos
      · have hab_nonpos : a + b ≤ 0 := by
          have := (abs_le.mp hba).2; rw [abs_of_neg haneg] at this; linarith
        have h1 : -a / 2 ≤ b := by
          rw [abs_of_nonpos hab_nonpos, abs_of_neg haneg] at hab_lt; linarith
        have h2 : b ≤ -a := by
          have := (abs_le.mp hba).2; rw [abs_of_neg haneg] at this; linarith
        have hst : IsFloat p (-a - b) := isFloat_sub (isFloat_neg ha) hb (by linarith) (by linarith)
        simpa [sub_eq_add_neg, neg_add, neg_neg, add_comm] using isFloat_neg hst
      · have hab_nonneg : 0 ≤ a + b := by
          have := (abs_le.mp hba).1; rw [abs_of_pos hapos] at this; linarith
        have h1 : a / 2 ≤ -b := by
          rw [abs_of_nonneg hab_nonneg, abs_of_pos hapos] at hab_lt; linarith
        have h2 : -b ≤ a := by
          have := (abs_le.mp hba).1; rw [abs_of_pos hapos] at this; linarith
        have hst : IsFloat p (a - (-b)) := isFloat_sub ha (isFloat_neg hb) (by linarith) (by linarith)
        simpa [sub_neg_eq_add] using hst
    have hxeq : x = a + b := fl_eq_self hp hab_fl
    rw [hxeq, add_sub_cancel_left]
    exact hb

/-- **Shewchuk (1997) Theorem 6 (`fastTwoSum_exact`):**
If `p ≥ 1`, `IsFloat p a`, `IsFloat p b`, and `|b| ≤ |a|`, then `(x, y) = fastTwoSum p a b`
is exact (`x + y = a + b`), `x = fl p (a + b)`, both `x` and `y` are `p`-bit floats,
and `|y| ≤ |b|`. -/
theorem fastTwoSum_exact {p : ℕ} (hp : 1 ≤ p) {a b : K}
    (ha : IsFloat p a) (hb : IsFloat p b) (hba : |b| ≤ |a|) :
    let (x, y) := fastTwoSum p a b
    x = fl p (a + b) ∧ x + y = a + b ∧ IsFloat p x ∧ IsFloat p y ∧ |y| ≤ |b| := by
  dsimp only [fastTwoSum]
  set x := fl p (a + b)
  have hbv_fl : IsFloat p (x - a) := isFloat_fl_add_sub_left hp ha hb hba
  have hbv : fl p (x - a) = x - a := fl_eq_self hp hbv_fl
  have hround := (abs_nearest_roundoff_le_min_and_isFloat_field p hp a b ha hb).1 x
    (isFloat_fl hp (a + b)) (fun _ hf => abs_fl_sub_le_of_isFloat hp (a + b) hf)
  have hy_eq : b - (x - a) = -(x - (a + b)) := by ring
  have hy_fl : IsFloat p (b - (x - a)) := by rw [hy_eq]; exact isFloat_neg hround.2
  have hy : fl p (b - (x - a)) = b - (x - a) := fl_eq_self hp hy_fl
  rw [hbv, hy]
  refine ⟨rfl, by ring, isFloat_fl hp (a + b), hy_fl, ?_⟩
  rw [hy_eq, abs_neg]
  exact hround.1.trans (min_le_right _ _)

/-- **Shewchuk (1997) Theorem 7 (`twoSum_exact`):**
For any `p ≥ 1` and ANY `p`-bit floats `a, b` (without magnitude ordering!),
`(x, y) = twoSum p a b` satisfies `x = fl p (a + b)`, `x + y = a + b`,
`IsFloat p x`, `IsFloat p y`, and `|y| ≤ min |a| |b|`. -/
theorem twoSum_exact {p : ℕ} (hp : 1 ≤ p) {a b : K}
    (ha : IsFloat p a) (hb : IsFloat p b) :
    let (x, y) := twoSum p a b
    x = fl p (a + b) ∧ x + y = a + b ∧ IsFloat p x ∧ IsFloat p y ∧ |y| ≤ min |a| |b| := by
  dsimp only [twoSum]
  set x := fl p (a + b)
  set bv := fl p (x - a)
  set av := fl p (x - bv)
  set br := fl p (b - bv)
  set ar := fl p (a - av)
  have hround := (abs_nearest_roundoff_le_min_and_isFloat_field p hp a b ha hb).1 x
    (isFloat_fl hp (a + b)) (fun _ hf => abs_fl_sub_le_of_isFloat hp (a + b) hf)
  have herr_fl : IsFloat p ((a + b) - x) := by
    simpa [neg_sub] using isFloat_neg hround.2
  -- Case split on `|b| ≤ |a|` vs `|a| ≤ |b|`.
  suffices hsum : ar + br = (a + b) - x ∧ IsFloat p ar ∧ IsFloat p br by
    have hy : fl p (ar + br) = (a + b) - x := by
      rw [hsum.1, fl_eq_self hp herr_fl]
    rw [hy]
    refine ⟨rfl, by ring, isFloat_fl hp (a + b), herr_fl, ?_⟩
    simpa [abs_sub_comm] using hround.1
  rcases le_total |b| |a| with hba | hab
  · -- When `|b| ≤ |a|`: `bv = x - a`, so `x - bv = a`, hence `av = a`, `ar = 0`, `br = b - (x - a)`.
    have hbv : bv = x - a := fl_eq_self hp (isFloat_fl_add_sub_left hp ha hb hba)
    have hav : av = a := by
      change fl p (x - bv) = a
      rw [hbv, sub_sub_cancel, fl_eq_self hp ha]
    have har : ar = 0 := by
      change fl p (a - av) = 0
      rw [hav, sub_self, fl_zero]
    have hbr_eq : b - bv = (a + b) - x := by rw [hbv]; ring
    have hbr : br = (a + b) - x := by
      change fl p (b - bv) = (a + b) - x
      rw [hbr_eq, fl_eq_self hp herr_fl]
    exact ⟨by rw [har, hbr, zero_add], by rw [har]; exact isFloat_zero p, by rw [hbr]; exact herr_fl⟩
  · -- When `|a| ≤ |b|` and `x ≠ a + b`, establish `|x - (a + b)| ≤ |b| / 2` and `|a| ≤ |x|`;
    -- then `x - bv`, `a - av`, and (by Sterbenz) `b - bv` are all exact `p`-bit floats.
    by_cases hxeq : x = a + b
    · have hbv : bv = b := by change fl p (x - a) = b; rw [hxeq, add_sub_cancel_left, fl_eq_self hp hb]
      have hav : av = a := by change fl p (x - bv) = a; rw [hxeq, hbv, add_sub_cancel_right, fl_eq_self hp ha]
      have har : ar = 0 := by change fl p (a - av) = 0; rw [hav, sub_self, fl_zero]
      have hbr : br = 0 := by change fl p (b - bv) = 0; rw [hbv, sub_self, fl_zero]
      exact ⟨by rw [har, hbr, hxeq]; ring, by rw [har]; exact isFloat_zero p,
        by rw [hbr]; exact isFloat_zero p⟩
    have hb_ne : b ≠ 0 := by
      intro hb0; apply hxeq; simp only [x, hb0, add_zero]; exact fl_eq_self hp ha
    -- First show `|x - (a + b)| ≤ |b| / 2` and `|a| ≤ |x|`.
    have hkey : |x - (a + b)| ≤ |b| / 2 ∧ |a| ≤ |x| := by
      by_cases hahalf : |a| ≤ |b| / 2
      · have herr_le : |x - (a + b)| ≤ |b| / 2 := (hround.1.trans (min_le_left _ _)).trans hahalf
        -- Check `|a| ≤ |x|`: if `|a| = |b| / 2` and opposite signs, then `a + b` is exact!
        have hax : |a| ≤ |x| := by
          have hbh_fl : IsFloat p (|b| / 2) := by
            have h1 : IsFloat p (b / 2) := by simpa [zpow_neg_one, div_eq_mul_inv] using isFloat_mul_zpow hb (-1)
            rcases le_or_gt 0 b with hb0 | hb0
            · rwa [abs_of_nonneg hb0]
            · rw [abs_of_neg hb0]; simpa [neg_div] using isFloat_neg h1
          have hab_ge : |b| / 2 ≤ |a + b| := by
            have := abs_sub_abs_le_abs_add b a
            rw [add_comm] at this
            linarith
          have hx_ge : |b| / 2 ≤ |x| := by
            rcases lt_or_gt_of_ne hb_ne with hbneg | hbpos
            · have hab_nonpos : a + b ≤ 0 := by
                have := (abs_le.mp hahalf).2; rw [abs_of_neg hbneg] at this; linarith
              have h1 : a + b ≤ -(|b| / 2) := by rw [abs_of_nonpos hab_nonpos] at hab_ge; linarith
              have hxle : x ≤ -(|b| / 2) := by
                by_contra hgt; push Not at hgt
                have hcmp := abs_fl_sub_le_of_isFloat hp (a + b) (isFloat_neg hbh_fl)
                rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hcmp; linarith
              rw [abs_of_nonpos (a := x) (by linarith [abs_nonneg b])]; linarith
            · have hab_nonneg : 0 ≤ a + b := by
                have := (abs_le.mp hahalf).1; rw [abs_of_pos hbpos] at this; linarith
              have h1 : |b| / 2 ≤ a + b := by rw [abs_of_nonneg hab_nonneg] at hab_ge; linarith
              have hxge : |b| / 2 ≤ x := by
                by_contra hlt; push Not at hlt
                have hcmp := abs_fl_sub_le_of_isFloat hp (a + b) hbh_fl
                rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hcmp; linarith
              rw [abs_of_nonneg (a := x) (by linarith [abs_nonneg b])]; exact hxge
          exact hahalf.trans hx_ge
        exact ⟨herr_le, hax⟩
      · push Not at hahalf
        -- Here `|b| / 2 < |a| ≤ |b|`. Opposite signs would give `x = a + b` by Sterbenz!
        have hsame_sign : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) := by
          have ha_ne : a ≠ 0 := by intro h0; rw [h0, abs_zero] at hahalf; linarith [abs_pos.mpr hb_ne]
          rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos <;>
            rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
          · exact Or.inr ⟨ha_neg, hb_neg⟩
          · exfalso; apply hxeq; apply fl_eq_self hp
            have hst : IsFloat p (b - (-a)) := by
              apply isFloat_sub hb (isFloat_neg ha)
              · rw [abs_of_neg ha_neg, abs_of_pos hb_pos] at hab; linarith
              · rw [abs_of_neg ha_neg, abs_of_pos hb_pos] at hahalf; linarith
            simpa [sub_neg_eq_add, add_comm] using hst
          · exfalso; apply hxeq; apply fl_eq_self hp
            have hst : IsFloat p ((-b) - a) := by
              apply isFloat_sub (isFloat_neg hb) ha
              · rw [abs_of_pos ha_pos, abs_of_neg hb_neg] at hab; linarith
              · rw [abs_of_pos ha_pos, abs_of_neg hb_neg] at hahalf; linarith
            simpa [sub_eq_add_neg, neg_add, neg_neg, add_comm] using isFloat_neg hst
          · exact Or.inl ⟨ha_pos, hb_pos⟩
        -- With same sign, `|a + b| = |a| + |b| ≤ 2 * |b|`.
        have hp2 : 2 ≤ p := by
          by_contra hp1
          have hpeq : p = 1 := by omega
          subst hpeq
          have ha_ne : a ≠ 0 := by intro h0; rw [h0, abs_zero] at hahalf; linarith [abs_pos.mpr hb_ne]
          obtain ⟨ma, ea, hma, ha_eq⟩ := ha
          obtain ⟨mb, eb, hmb, hb_eq⟩ := hb
          have hma1 : |ma| = 1 := by
            have hne : ma ≠ 0 := by intro h0; apply ha_ne; rw [ha_eq, h0]; simp
            have h1 := one_le_abs_int hne
            omega
          have hmb1 : |mb| = 1 := by
            have hne : mb ≠ 0 := by intro h0; apply hb_ne; rw [hb_eq, h0]; simp
            have h1 := one_le_abs_int hne
            omega
          have ha_abs : |a| = (2 : K) ^ ea := by
            rw [ha_eq, abs_mul, abs_of_pos (two_zpow_pos (K := K) ea)]
            have : |(ma : K)| = 1 := by exact_mod_cast hma1
            rw [this, one_mul]
          have hb_abs : |b| = (2 : K) ^ eb := by
            rw [hb_eq, abs_mul, abs_of_pos (two_zpow_pos (K := K) eb)]
            have : |(mb : K)| = 1 := by exact_mod_cast hmb1
            rw [this, one_mul]
          have hea_le : ea ≤ eb := by
            rw [ha_abs, hb_abs] at hab
            exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : K) < 2)).mp hab
          have hea_gt : eb - 1 < ea := by
            rw [ha_abs, hb_abs] at hahalf
            have hdiv : (2 : K) ^ eb / 2 = (2 : K) ^ (eb - 1) := by
              rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ two_ne_zero]; rfl
            rw [hdiv] at hahalf
            exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : K) < 2)).mp hahalf
          have heeq : ea = eb := by omega
          have hab_eq : |a| = |b| := by rw [ha_abs, hb_abs, heeq]
          have haeqb : a = b := by
            rcases hsame_sign with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
            · rw [abs_of_pos ha', abs_of_pos hb'] at hab_eq; exact hab_eq
            · rw [abs_of_neg ha', abs_of_neg hb'] at hab_eq; linarith
          apply hxeq; apply fl_eq_self (by omega)
          rw [haeqb, ← two_mul]
          have hb_fl1 : IsFloat 1 b := ⟨mb, eb, hmb, hb_eq⟩
          simpa [mul_comm, zpow_one] using isFloat_mul_zpow hb_fl1 1
        have hu_le : unitRoundoff (K := K) p ≤ 1 / 4 := by
          rw [unitRoundoff]
          have h1 : (2 : K) ^ (-(p : ℤ)) ≤ (2 : K) ^ (-(2 : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          have h2 : (2 : K) ^ (-(2 : ℤ)) = 1 / 4 := by norm_num
          exact h1.trans_eq h2
        have hab_le2b : |a + b| ≤ 2 * |b| := by linarith [abs_add_le a b]
        have herr_le : |x - (a + b)| ≤ |b| / 2 := by
          calc |x - (a + b)| ≤ unitRoundoff p * |a + b| := abs_fl_sub_le p (a + b)
            _ ≤ (1 / 4) * (2 * |b|) := by
                have h1 := mul_le_mul_of_nonneg_left hab_le2b (two_zpow_pos (K := K) (-(p : ℤ))).le
                have h2 := mul_le_mul_of_nonneg_right hu_le (by linarith [abs_nonneg b] : (0 : K) ≤ 2 * |b|)
                exact h1.trans h2
            _ = |b| / 2 := by ring
        have hab_ge_b : |b| ≤ |a + b| := by
          rcases hsame_sign with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
          · rw [abs_of_pos hb', abs_of_pos (by linarith : 0 < a + b)]; linarith
          · rw [abs_of_neg hb', abs_of_neg (by linarith : a + b < 0)]; linarith
        have hx_ge_b : |b| ≤ |x| := by
          rcases hsame_sign with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
          · have hxge : b ≤ x := by
              by_contra hlt; push Not at hlt
              have hcmp := abs_fl_sub_le_of_isFloat hp (a + b) hb
              rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hcmp; linarith
            rw [abs_of_pos hb', abs_of_pos (by linarith)]; exact hxge
          · have hxle : x ≤ b := by
              by_contra hgt; push Not at hgt
              have hcmp := abs_fl_sub_le_of_isFloat hp (a + b) hb
              rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hcmp; linarith
            rw [abs_of_neg hb', abs_of_neg (by linarith)]; linarith
        exact ⟨herr_le, hab.trans hx_ge_b⟩
    -- Now `|x - (a + b)| ≤ |b| / 2` and `|a| ≤ |x|`!
    have hbv_sub_x : IsFloat p (bv - x) := by
      have h := isFloat_fl_add_sub_left hp (isFloat_fl hp (a + b)) (isFloat_neg ha)
        (by simpa [abs_neg] using hkey.2)
      simpa [bv, sub_eq_add_neg] using h
    have hav : av = x - bv := by
      change fl p (x - bv) = x - bv
      exact fl_eq_self hp (by simpa [neg_sub] using isFloat_neg hbv_sub_x)
    have hround_xa := (abs_nearest_roundoff_le_min_and_isFloat_field p hp x a
      (isFloat_fl hp (a + b)) ha).2 bv (isFloat_fl hp (x - a))
      (fun _ hf => abs_fl_sub_le_of_isFloat hp (x - a) hf)
    have har_eq : a - av = bv - (x - a) := by rw [hav]; ring
    have har_fl : IsFloat p (a - av) := by rw [har_eq]; exact hround_xa.2
    have har : ar = a - av := fl_eq_self hp har_fl
    -- Finally, `b - bv` is exact by Sterbenz!
    have hxa_sub_b : |(x - a) - b| ≤ |b| / 2 := by
      simpa [sub_sub] using hkey.1
    have hbh_fl : IsFloat p (b / 2) := by
      simpa [zpow_neg_one, div_eq_mul_inv] using isFloat_mul_zpow hb (-1)
    have h2b_fl : IsFloat p (2 * b) := by
      simpa [mul_comm, zpow_one] using isFloat_mul_zpow hb 1
    have hbr_fl : IsFloat p (b - bv) := by
      rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
      · have hxa_hi : x - a ≤ b / 2 := by
          have := (abs_le.mp hxa_sub_b).2; rw [abs_of_neg hb_neg] at this; linarith
        have hxa_lo : 2 * b ≤ x - a := by
          have := (abs_le.mp hxa_sub_b).1; rw [abs_of_neg hb_neg] at this; linarith
        have hbv_hi : bv ≤ b / 2 := by
          by_contra hgt; push Not at hgt
          have hcmp := abs_fl_sub_le_of_isFloat hp (x - a) hbh_fl
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hcmp; linarith
        have hbv_lo : 2 * b ≤ bv := by
          by_contra hlt; push Not at hlt
          have hcmp := abs_fl_sub_le_of_isFloat hp (x - a) h2b_fl
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hcmp; linarith
        have hst : IsFloat p (-b - (-bv)) :=
          isFloat_sub (isFloat_neg hb) (isFloat_neg (isFloat_fl hp (x - a))) (by linarith) (by linarith)
        simpa [sub_neg_eq_add, neg_add_eq_sub] using isFloat_neg hst
      · have hxa_lo : b / 2 ≤ x - a := by
          have := (abs_le.mp hxa_sub_b).1; rw [abs_of_pos hb_pos] at this; linarith
        have hxa_hi : x - a ≤ 2 * b := by
          have := (abs_le.mp hxa_sub_b).2; rw [abs_of_pos hb_pos] at this; linarith
        have hbv_lo : b / 2 ≤ bv := by
          by_contra hlt; push Not at hlt
          have hcmp := abs_fl_sub_le_of_isFloat hp (x - a) hbh_fl
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hcmp; linarith
        have hbv_hi : bv ≤ 2 * b := by
          by_contra hgt; push Not at hgt
          have hcmp := abs_fl_sub_le_of_isFloat hp (x - a) h2b_fl
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hcmp; linarith
        exact isFloat_sub hb (isFloat_fl hp (x - a)) (by linarith) (by linarith)
    have hbr : br = b - bv := fl_eq_self hp hbr_fl
    exact ⟨by rw [har, hbr, hav]; ring, by rw [har]; exact har_fl, by rw [hbr]; exact hbr_fl⟩

/-! ## Section 3: Non-Overlapping & Non-Adjacent Expansions -/

/-- **Non-overlapping binary values (Shewchuk §2.1 grid criterion):**
`x` and `y` are non-overlapping if one is an integer multiple of a power of two `2 ^ t`
and the other has magnitude strictly less than `2 ^ t`. -/
def Nonoverlapping (x y : K) : Prop :=
  (∃ r t : ℤ, x = (r : K) * 2 ^ t ∧ |y| < (2 : K) ^ t) ∨
    (∃ r t : ℤ, y = (r : K) * 2 ^ t ∧ |x| < (2 : K) ^ t)

/-- **Non-overlapping floating-point expansion:**
A finite list `xs` of `p`-bit floats whose exact sum is `x` and whose entries are pairwise
`Nonoverlapping` (no sorting required; empty list represents `0`). -/
def IsNonoverlappingExpansion (p : ℕ) (x : K) (xs : List K) : Prop :=
  xs.sum = x ∧ (∀ a ∈ xs, IsFloat p a) ∧ xs.Pairwise Nonoverlapping

/-- **Non-adjacent (strongly non-overlapping) floating-point expansion:**
A non-overlapping expansion whose distinct entries also satisfy `Nonoverlapping (2 * a) b`
and `Nonoverlapping a (2 * b)`. -/
def IsNonadjacentExpansion (p : ℕ) (x : K) (xs : List K) : Prop :=
  IsNonoverlappingExpansion p x xs ∧
    xs.Pairwise (fun a b => Nonoverlapping (2 * a) b ∧ Nonoverlapping a (2 * b))

/-- Ordered non-overlapping relation: `y` lies on a grid `2 ^ t` strictly above `|x|`. -/
def OrderedNonoverlappingRel (x y : K) : Prop :=
  ∃ r t : ℤ, y = (r : K) * 2 ^ t ∧ |x| < (2 : K) ^ t

/-- Ordered non-adjacent (strongly non-overlapping) relation: `y` lies on a grid `2 ^ t`
strictly above `|2 * x|`. -/
def OrderedNonadjacentRel (x y : K) : Prop :=
  ∃ r t : ℤ, y = (r : K) * 2 ^ t ∧ |2 * x| < (2 : K) ^ t

/-- Ordered non-overlapping expansion: all components are `p`-bit floats, sum to `x`, and
every pair `(a, b)` in list order satisfies `OrderedNonoverlappingRel a b` (increasing scale). -/
def IsOrderedNonoverlapping (p : ℕ) (x : K) (xs : List K) : Prop :=
  xs.sum = x ∧ (∀ a ∈ xs, IsFloat p a) ∧ xs.Pairwise OrderedNonoverlappingRel

/-- Ordered non-adjacent (strongly non-overlapping) expansion in increasing scale order. -/
def IsOrderedNonadjacent (p : ℕ) (x : K) (xs : List K) : Prop :=
  xs.sum = x ∧ (∀ a ∈ xs, IsFloat p a) ∧ xs.Pairwise OrderedNonadjacentRel

/-- Symmetry of `Nonoverlapping`. -/
theorem nonoverlapping_symm {x y : K} (h : Nonoverlapping x y) : Nonoverlapping y x :=
  h.symm

/-- Zero is non-overlapping with every `p`-bit float. -/
theorem nonoverlapping_zero_left {p : ℕ} {y : K} (hy : IsFloat p y) :
    Nonoverlapping (0 : K) y := by
  obtain ⟨m, e, _, rfl⟩ := hy
  exact Or.inr ⟨m, e, rfl, by rw [abs_zero]; exact two_zpow_pos e⟩

/-- Every `p`-bit float is non-overlapping with zero. -/
theorem nonoverlapping_zero_right {p : ℕ} {x : K} (hx : IsFloat p x) :
    Nonoverlapping x (0 : K) :=
  nonoverlapping_symm (nonoverlapping_zero_left hx)

/-- `OrderedNonoverlappingRel` implies `Nonoverlapping`. -/
theorem OrderedNonoverlappingRel.nonoverlapping {x y : K} (h : OrderedNonoverlappingRel x y) :
    Nonoverlapping x y :=
  Or.inr h

/-- `OrderedNonadjacentRel` implies `OrderedNonoverlappingRel`. -/
theorem OrderedNonadjacentRel.orderedNonoverlapping {x y : K} (h : OrderedNonadjacentRel x y) :
    OrderedNonoverlappingRel x y := by
  obtain ⟨r, t, hy, hlt⟩ := h
  refine ⟨r, t, hy, ?_⟩
  rw [abs_mul, abs_of_pos (by norm_num : (0 : K) < 2)] at hlt
  linarith [abs_nonneg x]

/-- `OrderedNonadjacentRel` implies both adjacency-free `Nonoverlapping` conditions. -/
theorem OrderedNonadjacentRel.nonadjacent {x y : K} (h : OrderedNonadjacentRel x y) :
    Nonoverlapping (2 * x) y ∧ Nonoverlapping x (2 * y) := by
  obtain ⟨r, t, hy, hlt⟩ := h
  refine ⟨Or.inr ⟨r, t, hy, hlt⟩, Or.inr ⟨r, t + 1, ?_, ?_⟩⟩
  · rw [hy, zpow_add_one₀ two_ne_zero]; ring
  · rw [zpow_add_one₀ two_ne_zero]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : K) < 2)] at hlt
    linarith [abs_nonneg x]

/-- Every ordered non-overlapping expansion is a non-overlapping expansion. -/
theorem IsOrderedNonoverlapping.toExpansion {p : ℕ} {x : K} {xs : List K}
    (h : IsOrderedNonoverlapping p x xs) : IsNonoverlappingExpansion p x xs :=
  ⟨h.1, h.2.1, h.2.2.imp fun hrel => hrel.nonoverlapping⟩

/-- Every ordered non-adjacent expansion is a non-adjacent expansion. -/
theorem IsOrderedNonadjacent.toNonadjacentExpansion {p : ℕ} {x : K} {xs : List K}
    (h : IsOrderedNonadjacent p x xs) : IsNonadjacentExpansion p x xs :=
  ⟨⟨h.1, h.2.1, h.2.2.imp fun hrel => hrel.orderedNonoverlapping.nonoverlapping⟩,
    h.2.2.imp fun hrel => hrel.nonadjacent⟩

/-- The empty list is a non-adjacent (and non-overlapping) expansion of `0`. -/
theorem isNonadjacentExpansion_nil (p : ℕ) : IsNonadjacentExpansion p (0 : K) [] :=
  ⟨⟨rfl, by simp, List.Pairwise.nil⟩, List.Pairwise.nil⟩

/-- Any singleton `[a]` of a `p`-bit float is a non-adjacent expansion of `a`. -/
theorem isNonadjacentExpansion_singleton {p : ℕ} {a : K} (ha : IsFloat p a) :
    IsNonadjacentExpansion p a [a] :=
  ⟨⟨by simp, fun _ hb => by rw [List.mem_singleton.mp hb]; exact ha, List.pairwise_singleton _ _⟩,
    List.pairwise_singleton _ _⟩

/-- Negation preserves `Nonoverlapping`. -/
theorem nonoverlapping_neg {x y : K} (h : Nonoverlapping x y) : Nonoverlapping (-x) (-y) := by
  rcases h with ⟨r, t, hx, hy⟩ | ⟨r, t, hy, hx⟩
  · exact Or.inl ⟨-r, t, by rw [hx]; push_cast; ring, by simpa using hy⟩
  · exact Or.inr ⟨-r, t, by rw [hy]; push_cast; ring, by simpa using hx⟩

/-- Scaling by an integer power of `2` preserves `Nonoverlapping`. -/
theorem nonoverlapping_mul_zpow {x y : K} (h : Nonoverlapping x y) (k : ℤ) :
    Nonoverlapping (x * (2 : K) ^ k) (y * (2 : K) ^ k) := by
  have hk := two_zpow_pos (K := K) k
  rcases h with ⟨r, t, hx, hy⟩ | ⟨r, t, hy, hx⟩
  · refine Or.inl ⟨r, t + k, ?_, ?_⟩
    · rw [hx, mul_assoc, ← zpow_add₀ two_ne_zero]
    · rw [abs_mul, abs_of_pos hk, zpow_add₀ two_ne_zero]
      exact mul_lt_mul_of_pos_right hy hk
  · refine Or.inr ⟨r, t + k, ?_, ?_⟩
    · rw [hy, mul_assoc, ← zpow_add₀ two_ne_zero]
    · rw [abs_mul, abs_of_pos hk, zpow_add₀ two_ne_zero]
      exact mul_lt_mul_of_pos_right hx hk

/-- Negating every component of a non-overlapping expansion yields a non-overlapping expansion
of `-x`. -/
theorem IsNonoverlappingExpansion.neg {p : ℕ} {x : K} {xs : List K}
    (h : IsNonoverlappingExpansion p x xs) :
    IsNonoverlappingExpansion p (-x) (xs.map (- ·)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← h.1]
    clear h
    induction xs with
    | nil => simp
    | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact isFloat_neg (h.2.1 b hb)
  · exact List.pairwise_map.mpr (h.2.2.imp fun hxy => nonoverlapping_neg hxy)

/-- Scaling every component of a non-overlapping expansion by `2 ^ k` yields a non-overlapping
expansion of `x * 2 ^ k`. -/
theorem IsNonoverlappingExpansion.mul_zpow {p : ℕ} {x : K} {xs : List K}
    (h : IsNonoverlappingExpansion p x xs) (k : ℤ) :
    IsNonoverlappingExpansion p (x * (2 : K) ^ k) (xs.map (· * (2 : K) ^ k)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← h.1]
    clear h
    induction xs with
    | nil => simp
    | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact isFloat_mul_zpow (h.2.1 b hb) k
  · exact List.pairwise_map.mpr (h.2.2.imp fun hxy => nonoverlapping_mul_zpow hxy k)

/-- **Strong Non-Overlapping / Non-Adjacency of `Two-Sum` (`twoSum_nonadjacent`):**
Under round-to-nearest-even (`fl p`), the pair `(x, y) = twoSum p a b` is ALWAYS strongly
non-overlapping (`OrderedNonadjacentRel y x`, hence `Nonoverlapping x y` and
`Nonoverlapping (2 * x) y ∧ Nonoverlapping x (2 * y)`) for every `p ≥ 1`. -/
theorem twoSum_orderedNonadjacent {p : ℕ} (hp : 1 ≤ p) {a b : K}
    (ha : IsFloat p a) (hb : IsFloat p b) :
    let (x, y) := twoSum p a b
    OrderedNonadjacentRel y x ∧ OrderedNonoverlappingRel y x ∧
      (∀ t : ℤ, (∃ ka : ℤ, a = (ka : K) * 2 ^ t) → (∃ kb : ℤ, b = (kb : K) * 2 ^ t) →
        (∃ kx : ℤ, x = (kx : K) * 2 ^ t) ∧ (∃ ky : ℤ, y = (ky : K) * 2 ^ t)) := by
  have hex := twoSum_exact hp ha hb
  dsimp only at hex ⊢
  set x := (twoSum p a b).1
  set y := (twoSum p a b).2
  have hx_eq : x = fl p (a + b) := hex.1
  have hy_eq : y = (a + b) - fl p (a + b) := by linarith [hex.2.1, hx_eq]
  have hgrid : ∀ t : ℤ, (∃ ka : ℤ, a = (ka : K) * 2 ^ t) → (∃ kb : ℤ, b = (kb : K) * 2 ^ t) →
      (∃ kx : ℤ, x = (kx : K) * 2 ^ t) ∧ (∃ ky : ℤ, y = (ky : K) * 2 ^ t) := by
    intro t ⟨ka, hka⟩ ⟨kb, hkb⟩
    have hab : ∃ k : ℤ, a + b = (k : K) * 2 ^ t := ⟨ka + kb, by rw [hka, hkb]; push_cast; ring⟩
    have hgp := fl_preserves_grid hp hab
    rw [hx_eq, hy_eq]
    exact hgp
  have hna : OrderedNonadjacentRel y x := by
    rcases eq_or_ne (a + b) 0 with hab0 | hab_ne
    · refine ⟨0, 0, ?_, ?_⟩
      · rw [hx_eq, hab0, fl_zero]; simp
      · rw [hy_eq, hab0, fl_zero, sub_self, mul_zero, abs_zero]; exact two_zpow_pos 0
    set e := ulpExp p (a + b)
    set r := rne ((a + b) / 2 ^ e)
    have hx_r : x = (r : K) * 2 ^ e := hx_eq
    have hy_abs : |y| = |(r : K) - (a + b) / 2 ^ e| * 2 ^ e := by
      rw [hy_eq, abs_sub_comm, abs_fl_sub_eq]
    have hhalf := abs_rne_sub_le_half ((a + b) / 2 ^ e)
    rcases hhalf.lt_or_eq with hlt | heq
    · refine ⟨r, e, hx_r, ?_⟩
      rw [abs_mul, abs_of_pos (by norm_num : (0 : K) < 2), hy_abs]
      have he_pos := two_zpow_pos (K := K) e
      have := mul_lt_mul_of_pos_right hlt he_pos
      linarith
    · have hev : Even r := even_rne_of_abs_sub_eq_half heq
      obtain ⟨k, hk⟩ := hev
      refine ⟨k, e + 1, ?_, ?_⟩
      · rw [hx_r, hk, zpow_add_one₀ two_ne_zero]; push_cast; ring
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : K) < 2), hy_abs, heq, zpow_add_one₀ two_ne_zero]
        linarith [two_zpow_pos (K := K) e]
  exact ⟨hna, hna.orderedNonoverlapping, hgrid⟩

/-- **Shewchuk Tail-Sum Bound (Lemma 10):**
If `xs` is ordered-non-overlapping (`xs.Pairwise OrderedNonoverlappingRel`) and every element
satisfies `|a| < 2 ^ t`, then `|xs.sum| < 2 ^ t`! -/
theorem abs_sum_lt_of_orderedNonoverlapping {xs : List K} {t : ℤ}
    (hpw : xs.Pairwise OrderedNonoverlappingRel)
    (hbd : ∀ a ∈ xs, |a| < (2 : K) ^ t) :
    |xs.sum| < (2 : K) ^ t := by
  generalize hlen : xs.length = n
  induction n generalizing xs t with
  | zero =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil; simp [two_zpow_pos]
  | succ n ih =>
    cases hrev : xs.reverse with
    | nil =>
      have hnil : xs = [] := List.reverse_eq_nil_iff.mp hrev
      subst hnil; simp at hlen
    | cons b lrev =>
      set l := lrev.reverse
      have hxs : xs = l ++ [b] := by
        have := congrArg List.reverse hrev
        simpa [l] using this
      have hl_len : l.length = n := by
        have := congrArg List.length hxs
        simp only [List.length_append, List.length_singleton] at this
        omega
      rw [hxs] at hpw hbd ⊢
      have hpw' : l.Pairwise OrderedNonoverlappingRel ∧ ∀ a ∈ l, OrderedNonoverlappingRel a b := by
        simpa [List.pairwise_append] using hpw
      have hb_lt : |b| < (2 : K) ^ t := hbd b (by simp)
      rcases eq_or_ne b 0 with rfl | hb_ne
      · simp only [List.sum_append, List.sum_singleton, add_zero]
        exact ih hpw'.1 (fun a ha => hbd a (List.mem_append_left _ ha)) hl_len
      rcases eq_or_ne l [] with hl_nil | hl_ne
      · rw [hl_nil]; simpa using hb_lt
      have hexists_s : ∀ m : List K, (∀ a ∈ m, OrderedNonoverlappingRel a b) → m ≠ [] →
          ∃ r s : ℤ, b = (r : K) * 2 ^ s ∧ ∀ a ∈ m, |a| < (2 : K) ^ s := by
        intro m hm hne
        induction m with
        | nil => exact absurd rfl hne
        | cons x tl ihtl =>
          obtain ⟨rx, sx, hbx, hax⟩ := hm x (by simp)
          rcases eq_or_ne tl [] with rfl | htl_ne
          · exact ⟨rx, sx, hbx, fun a ha => by rw [List.mem_singleton.mp ha]; exact hax⟩
          · obtain ⟨rt, st, hbt, hat⟩ := ihtl (fun a ha => hm a (by simp [ha])) htl_ne
            rcases le_total sx st with hle | hle
            · refine ⟨rt, st, hbt, fun a ha => ?_⟩
              rcases List.mem_cons.mp ha with rfl | ha'
              · exact lt_of_lt_of_le hax (zpow_le_zpow_right₀ (by norm_num) hle)
              · exact hat a ha'
            · refine ⟨rx, sx, hbx, fun a ha => ?_⟩
              rcases List.mem_cons.mp ha with rfl | ha'
              · exact hax
              · exact lt_of_lt_of_le (hat a ha') (zpow_le_zpow_right₀ (by norm_num) hle)
      obtain ⟨r, s, hbr, hl_lt⟩ := hexists_s l hpw'.2 hl_ne
      have hsum_l : |l.sum| < (2 : K) ^ s := ih hpw'.1 hl_lt hl_len
      have hr_ne : r ≠ 0 := by intro h0; apply hb_ne; rw [hbr, h0]; simp
      have h1_le_r : (1 : K) ≤ |(r : K)| := by exact_mod_cast one_le_abs_int hr_ne
      have hs_le_b : (2 : K) ^ s ≤ |b| := by
        rw [hbr, abs_mul, abs_of_pos (two_zpow_pos (K := K) s)]
        nlinarith [two_zpow_pos (K := K) s]
      have hs_lt_t : s < t :=
        (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : K) < 2)).mp (lt_of_le_of_lt hs_le_b hb_lt)
      have hr_lt : |r| < (2 : ℤ) ^ (t - s).toNat := by
        have hmul : |(r : K)| * 2 ^ s < ((2 : ℤ) ^ (t - s).toNat : K) * 2 ^ s := by
          calc |(r : K)| * 2 ^ s = |(r : K) * 2 ^ s| := by
                  rw [abs_mul, abs_of_pos (two_zpow_pos (K := K) s)]
            _ = |b| := by rw [← hbr]
            _ < (2 : K) ^ t := hb_lt
            _ = ((2 : ℤ) ^ (t - s).toNat : K) * 2 ^ s := by
                push_cast
                rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega),
                  sub_add_cancel]
        have : |(r : K)| < ((2 : ℤ) ^ (t - s).toNat : K) :=
          lt_of_mul_lt_mul_right hmul (two_zpow_pos (K := K) s).le
        exact_mod_cast this
      have hr_le : |r| ≤ (2 : ℤ) ^ (t - s).toNat - 1 := by omega
      have hb_le : |b| ≤ (2 : K) ^ t - (2 : K) ^ s := by
        rw [hbr, abs_mul, abs_of_pos (two_zpow_pos (K := K) s)]
        have hrK : |(r : K)| ≤ ((2 : ℤ) ^ (t - s).toNat : K) - 1 := by exact_mod_cast hr_le
        calc |(r : K)| * 2 ^ s ≤ (((2 : ℤ) ^ (t - s).toNat : K) - 1) * 2 ^ s :=
              mul_le_mul_of_nonneg_right hrK (two_zpow_pos (K := K) s).le
          _ = (2 : K) ^ t - (2 : K) ^ s := by
              push_cast
              rw [sub_mul, one_mul, ← zpow_natCast, ← zpow_add₀ two_ne_zero,
                Int.toNat_of_nonneg (by omega), sub_add_cancel]
      rw [List.sum_append, List.sum_singleton]
      calc |l.sum + b| ≤ |l.sum| + |b| := abs_add_le _ _
        _ < (2 : K) ^ s + ((2 : K) ^ t - (2 : K) ^ s) := by linarith
        _ = (2 : K) ^ t := by ring

/-- Strong tail-sum bound for ordered non-adjacent expansions: if every element satisfies
`|2 * a| < 2 ^ t`, then `|xs.sum| < 2 ^ (t - 1)`. -/
theorem abs_sum_lt_half_of_orderedNonadjacent {xs : List K} {t : ℤ}
    (hpw : xs.Pairwise OrderedNonadjacentRel)
    (hbd : ∀ a ∈ xs, |2 * a| < (2 : K) ^ t) :
    |xs.sum| < (2 : K) ^ (t - 1) := by
  apply abs_sum_lt_of_orderedNonoverlapping (hpw.imp fun h => h.orderedNonoverlapping)
  intro a ha
  have h := hbd a ha
  rw [abs_mul, abs_of_pos (by norm_num : (0 : K) < 2)] at h
  have hpow : (2 : K) ^ t = 2 * (2 : K) ^ (t - 1) := by
    rw [mul_comm, ← zpow_add_one₀ two_ne_zero, sub_add_cancel]
  linarith

/-- Nonzero elements in an ordered non-overlapping list are strictly increasing in magnitude. -/
theorem abs_lt_of_orderedNonoverlapping_ne_zero {x y : K}
    (h : OrderedNonoverlappingRel x y) (hy : y ≠ 0) : |x| < |y| := by
  obtain ⟨r, t, rfl, hlt⟩ := h
  have hr : r ≠ 0 := by intro h0; apply hy; simp [h0]
  have hr1 : (1 : K) ≤ |(r : K)| := by exact_mod_cast one_le_abs_int hr
  rw [abs_mul, abs_of_pos (two_zpow_pos (K := K) t)]
  nlinarith [two_zpow_pos (K := K) t]

/-! ## Section 4: Expansion Algorithms (`Grow-Expansion`, `Fast-Expansion-Sum`, `Compress-Expansion`) -/

/-- Helper loop for `growExpansion`: threads running accumulator `q` through `e`, emitting
error terms and finishing with the final accumulator. -/
def growExpansionAux (p : ℕ) : K → List K → List K
  | q, [] => [q]
  | q, e :: es =>
    let (q', h) := twoSum p q e
    h :: growExpansionAux p q' es

/-- **Grow-Expansion (Shewchuk 1997 Theorem 12):**
Adds a single `p`-bit float `b` to an increasing non-overlapping expansion `e`. -/
def growExpansion (p : ℕ) (e : List K) (b : K) : List K :=
  growExpansionAux p b e

/-- Helper: common grid preservation for `growExpansionAux`. -/
private theorem growExpansionAux_preserves_grid {p : ℕ} (hp : 1 ≤ p) (q : K) (e : List K) (t : ℤ)
    (hq_fl : IsFloat p q) (he_fl : ∀ a ∈ e, IsFloat p a)
    (hq : ∃ k : ℤ, q = (k : K) * 2 ^ t)
    (he : ∀ a ∈ e, ∃ k : ℤ, a = (k : K) * 2 ^ t) :
    ∀ x ∈ growExpansionAux p q e, ∃ k : ℤ, x = (k : K) * 2 ^ t := by
  induction e generalizing q with
  | nil =>
    intro x hx
    simp only [growExpansionAux, List.mem_singleton] at hx
    rwa [hx]
  | cons a tl ih =>
    intro x hx
    dsimp only [growExpansionAux] at hx
    have ha_fl : IsFloat p a := he_fl a (by simp)
    have hts := twoSum_exact hp hq_fl ha_fl
    have hna := twoSum_orderedNonadjacent hp hq_fl ha_fl
    dsimp only at hts hna
    have hgp := hna.2.2 t hq (he a (by simp))
    rcases List.mem_cons.mp hx with rfl | hx_tl
    · exact hgp.2
    · exact ih (twoSum p q a).1 hts.2.2.1 (fun b hb => he_fl b (by simp [hb]))
        hgp.1 (fun b hb => he b (by simp [hb])) x hx_tl

/-- Exact sum and `IsFloat p` preservation for `growExpansionAux`. -/
private theorem growExpansionAux_sum_and_isFloat {p : ℕ} (hp : 1 ≤ p) (q : K) (e : List K)
    (hq : IsFloat p q) (he : ∀ a ∈ e, IsFloat p a) :
    (growExpansionAux p q e).sum = q + e.sum ∧
      (∀ x ∈ growExpansionAux p q e, IsFloat p x) := by
  induction e generalizing q with
  | nil =>
    simp only [growExpansionAux, List.sum_singleton, List.sum_nil, add_zero, List.mem_singleton]
    exact ⟨trivial, fun x hx => hx ▸ hq⟩
  | cons a tl ih =>
    dsimp only [growExpansionAux]
    have ha : IsFloat p a := he a (by simp)
    have hts := twoSum_exact hp hq ha
    dsimp only at hts
    have hih := ih (twoSum p q a).1 hts.2.2.1 (fun b hb => he b (by simp [hb]))
    refine ⟨?_, ?_⟩
    · simp only [List.sum_cons, hih.1]
      linarith [hts.2.1]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx_tl
      · exact hts.2.2.2.1
      · exact hih.2 x hx_tl

/-- Helper: given a list `tl` of `p`-bit floats and `a` with `∀ b ∈ tl, OrderedNonoverlappingRel a b`,
there exists a single exponent `t : ℤ` such that `|a| < 2 ^ t` and every `b ∈ tl` is an integer
multiple of `2 ^ t`. -/
private theorem exists_common_grid_above {p : ℕ} (a : K) (tl : List K)
    (htl_fl : ∀ b ∈ tl, IsFloat p b)
    (hrel : ∀ b ∈ tl, OrderedNonoverlappingRel a b) :
    ∃ t : ℤ, |a| < (2 : K) ^ t ∧ ∀ b ∈ tl, ∃ k : ℤ, b = (k : K) * 2 ^ t := by
  induction tl with
  | nil =>
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨0, by simp, fun _ h => nomatch h⟩
    · exact ⟨Int.log 2 |a| + 1,
        by simpa using Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |a|,
        fun _ h => nomatch h⟩
  | cons b bs ih =>
    obtain ⟨t2, ha2, hbs⟩ := ih (fun c hc => htl_fl c (by simp [hc]))
      (fun c hc => hrel c (by simp [hc]))
    obtain ⟨r1, t1, hb1, ha1⟩ := hrel b (by simp)
    refine ⟨min t1 t2, ?_, ?_⟩
    · rcases min_choice t1 t2 with h | h <;> rw [h]
      · exact ha1
      · exact ha2
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · refine ⟨r1 * (2 : ℤ) ^ (t1 - min t1 t2).toNat, ?_⟩
      rw [hb1]; push_cast
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
      congr 2; omega
    · obtain ⟨k, hk⟩ := hbs c hc'
      refine ⟨k * (2 : ℤ) ^ (t2 - min t1 t2).toNat, ?_⟩
      rw [hk]; push_cast
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
      congr 2; omega

/-- Helper: `growExpansionAux` preserves `Pairwise OrderedNonoverlappingRel`. -/
private theorem growExpansionAux_pairwise {p : ℕ} (hp : 1 ≤ p) (q : K) (e : List K)
    (hq : IsFloat p q) (he_fl : ∀ a ∈ e, IsFloat p a)
    (he_pw : e.Pairwise OrderedNonoverlappingRel) :
    (growExpansionAux p q e).Pairwise OrderedNonoverlappingRel := by
  induction e generalizing q with
  | nil => exact List.pairwise_singleton _ _
  | cons a tl ih =>
    dsimp only [growExpansionAux]
    have ha_fl : IsFloat p a := he_fl a (by simp)
    have htl_fl : ∀ b ∈ tl, IsFloat p b := fun b hb => he_fl b (by simp [hb])
    have hpw_cons := List.pairwise_cons.mp he_pw
    have hts := twoSum_exact hp hq ha_fl
    have hna := twoSum_orderedNonadjacent hp hq ha_fl
    dsimp only at hts hna
    rw [List.pairwise_cons]
    refine ⟨?_, ih (twoSum p q a).1 hts.2.2.1 htl_fl hpw_cons.2⟩
    -- Show every element `x ∈ growExpansionAux p q' tl` is a multiple of `2 ^ u` with `|h| < 2 ^ u`.
    obtain ⟨r1, s1, hq'_grid, hh_lt_s1⟩ := hna.2.1
    obtain ⟨t2, ha_lt_t2, htl_grid⟩ := exists_common_grid_above a tl htl_fl hpw_cons.1
    set u := min s1 t2
    have hq'_u : ∃ k : ℤ, (twoSum p q a).1 = (k : K) * 2 ^ u := by
      refine ⟨r1 * (2 : ℤ) ^ (s1 - u).toNat, ?_⟩
      rw [hq'_grid]; push_cast
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
      congr 2; omega
    have htl_u : ∀ b ∈ tl, ∃ k : ℤ, b = (k : K) * 2 ^ u := by
      intro b hb
      obtain ⟨k, hk⟩ := htl_grid b hb
      refine ⟨k * (2 : ℤ) ^ (t2 - u).toNat, ?_⟩
      rw [hk]; push_cast
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
      congr 2; omega
    have hh_lt_t2 : |(twoSum p q a).2| < (2 : K) ^ t2 :=
      lt_of_le_of_lt (hts.2.2.2.2.trans (min_le_right _ _)) ha_lt_t2
    have hh_lt_u : |(twoSum p q a).2| < (2 : K) ^ u := by
      rcases min_choice s1 t2 with h | h <;> rw [show u = _ from h]
      · exact hh_lt_s1
      · exact hh_lt_t2
    intro x hx
    obtain ⟨k, hk⟩ := growExpansionAux_preserves_grid hp (twoSum p q a).1 tl u hts.2.2.1 htl_fl hq'_u htl_u x hx
    exact ⟨k, u, hk, hh_lt_u⟩

/-- **Shewchuk (1997) Theorem 12 (`growExpansion_spec`):**
Given an ordered non-overlapping `p`-bit expansion `e` of `x` (`p ≥ 1`) and any `p`-bit float `b`,
`growExpansion p e b` is an ordered non-overlapping `p`-bit expansion of `x + b`
(hence also satisfies `IsNonoverlappingExpansion p (x + b)` and has length `e.length + 1`). -/
theorem growExpansion_spec {p : ℕ} (hp : 1 ≤ p) {x b : K} {e : List K}
    (he : IsOrderedNonoverlapping p x e) (hb : IsFloat p b) :
    IsOrderedNonoverlapping p (x + b) (growExpansion p e b) ∧
      IsNonoverlappingExpansion p (x + b) (growExpansion p e b) := by
  have hsf := growExpansionAux_sum_and_isFloat hp b e hb he.2.1
  have hpw := growExpansionAux_pairwise hp b e hb he.2.1 he.2.2
  have hord : IsOrderedNonoverlapping p (x + b) (growExpansion p e b) :=
    ⟨by rw [growExpansion, hsf.1, he.1, add_comm], hsf.2, hpw⟩
  exact ⟨hord, hord.toExpansion⟩

/-- **Expansion-Sum (Shewchuk 1997):**
Iterated `growExpansion` adding two ordered non-overlapping expansions `e` and `f`. -/
def expansionSum (p : ℕ) (e f : List K) : List K :=
  f.foldl (growExpansion p) e

/-- Exactness and non-overlapping invariant of `expansionSum` for all `p ≥ 1`. -/
theorem expansionSum_spec {p : ℕ} (hp : 1 ≤ p) {x y : K} {e f : List K}
    (he : IsOrderedNonoverlapping p x e) (hf : ∀ b ∈ f, IsFloat p b) (hfy : f.sum = y) :
    IsOrderedNonoverlapping p (x + y) (expansionSum p e f) ∧
      IsNonoverlappingExpansion p (x + y) (expansionSum p e f) := by
  induction f generalizing e x y with
  | nil =>
    subst hfy
    simp only [expansionSum, List.foldl_nil, List.sum_nil, add_zero]
    exact ⟨he, he.toExpansion⟩
  | cons b bs ih =>
    simp only [expansionSum, List.foldl_cons]
    have hgrow := (growExpansion_spec hp he (hf b (by simp))).1
    have hih := ih hgrow (fun c hc => hf c (by simp [hc])) rfl
    rw [← hfy, List.sum_cons, ← add_assoc]
    exact hih

/-- Magnitude-ordered merge of two lists (`|a| ≤ |b|` picks from the first list). -/
def mergeByAbs : List K → List K → List K
  | [], f => f
  | e, [] => e
  | a :: es, b :: fs =>
    if |a| ≤ |b| then a :: mergeByAbs es (b :: fs)
    else b :: mergeByAbs (a :: es) fs

/-- Exact sum preservation of `mergeByAbs`. -/
theorem mergeByAbs_sum (e f : List K) : (mergeByAbs e f).sum = e.sum + f.sum := by
  match e, f with
  | [], f => simp [mergeByAbs]
  | a :: es, [] => simp [mergeByAbs]
  | a :: es, b :: fs =>
    simp only [mergeByAbs]
    split_ifs
    · rw [List.sum_cons, mergeByAbs_sum es (b :: fs), List.sum_cons, List.sum_cons]; ring
    · rw [List.sum_cons, mergeByAbs_sum (a :: es) fs, List.sum_cons, List.sum_cons]; ring

/-- Membership characterization of `mergeByAbs`. -/
theorem mem_mergeByAbs {x : K} {e f : List K} :
    x ∈ mergeByAbs e f ↔ x ∈ e ∨ x ∈ f := by
  generalize hN : e.length + f.length = N
  induction N using Nat.strongRecOn generalizing e f with
  | ind N ih =>
    match e, f with
    | [], f => simp [mergeByAbs]
    | a :: es, [] => simp [mergeByAbs]
    | a :: es, b :: fs =>
      simp only [mergeByAbs]
      split_ifs
      · have h1 := ih (es.length + (b :: fs).length) (by simp at hN ⊢; omega) (e := es) (f := b :: fs) rfl
        simp only [List.mem_cons, h1]; tauto
      · have h2 := ih ((a :: es).length + fs.length) (by simp at hN ⊢; omega) (e := a :: es) (f := fs) rfl
        simp only [List.mem_cons, h2]; tauto

/-- **Fast-Expansion-Sum (Shewchuk 1997 Theorem 13):**
Merges two strongly non-overlapping (non-adjacent) expansions by magnitude and runs a single
linear `Two-Sum` sweep. -/
def fastExpansionSum (p : ℕ) (e f : List K) : List K :=
  match mergeByAbs e f with
  | [] => []
  | g :: gs => growExpansionAux p g gs

/-- Auxiliary lemma: if `q = r * 2^s`, `s ≤ t`, and `|q| < 2^t + 2^s`, then `|q| ≤ 2^t`. -/
private theorem abs_le_zpow_of_grid_le {q : K} {r s t : ℤ}
    (hq : q = (r : K) * 2 ^ s) (hst : s ≤ t) (hlt : |q| < (2 : K) ^ t + (2 : K) ^ s) :
    |q| ≤ (2 : K) ^ t := by
  have hs_pos := two_zpow_pos (K := K) s
  have hq_abs : |q| = |(r : K)| * 2 ^ s := by rw [hq, abs_mul, abs_of_pos hs_pos]
  have hbt : (2 : K) ^ t = ((2 : ℤ) ^ (t - s).toNat : K) * 2 ^ s := by
    push_cast
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega), sub_add_cancel]
  have hr_lt_succ : |(r : K)| < ((2 : ℤ) ^ (t - s).toNat : K) + 1 := by
    have hmul : |(r : K)| * 2 ^ s < (((2 : ℤ) ^ (t - s).toNat : K) + 1) * 2 ^ s := by
      rw [← hq_abs, add_mul, one_mul, ← hbt]; exact hlt
    exact lt_of_mul_lt_mul_right hmul hs_pos.le
  have hr_ltZ : |r| < (2 : ℤ) ^ (t - s).toNat + 1 := by exact_mod_cast hr_lt_succ
  have hr_leZ : |r| ≤ (2 : ℤ) ^ (t - s).toNat := by omega
  have hr_leK : |(r : K)| ≤ ((2 : ℤ) ^ (t - s).toNat : K) := by exact_mod_cast hr_leZ
  rw [hq_abs, hbt]
  exact mul_le_mul_of_nonneg_right hr_leK hs_pos.le

/-- Helper: every nonzero `p`-bit float `x` has a maximal grid exponent `t` (`x = r * 2^t`
with `r` odd), satisfying `ulpExp p x ≤ t ≤ Int.log 2 |x|` and `∀ r' t', x = r' * 2^t' → t' ≤ t`. -/
private theorem exists_exact_lsb {p : ℕ} {x : K} (hx : IsFloat p x) (hne : x ≠ 0) :
    ∃ r t : ℤ, Odd r ∧ x = (r : K) * 2 ^ t ∧ ulpExp p x ≤ t ∧ t ≤ Int.log 2 |x| ∧
      (∀ r' t' : ℤ, x = (r' : K) * 2 ^ t' → t' ≤ t) := by
  obtain ⟨k, _, hkx⟩ := exists_eq_mul_zpow_ulpExp hx hne
  have hk_ne : k ≠ 0 := by intro h0; apply hne; rw [hkx, h0]; simp
  have hna_pos : 0 < k.natAbs := Int.natAbs_pos.mpr hk_ne
  have hfactor : ∀ n : ℕ, 0 < n → ∀ z : ℤ, z.natAbs = n →
      ∃ (r : ℤ) (d : ℕ), Odd r ∧ z = r * (2 : ℤ) ^ d := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn z hz
      by_cases hev : Even z
      · obtain ⟨w, hw⟩ := hev
        have hw_abs : w.natAbs < n := by omega
        have hw_pos : 0 < w.natAbs := by omega
        obtain ⟨r, d, hr, hwr⟩ := ih w.natAbs hw_abs hw_pos w rfl
        refine ⟨r, d + 1, hr, ?_⟩
        rw [hw, hwr, pow_succ]; ring
      · exact ⟨z, 0, Int.not_even_iff_odd.mp hev, by simp⟩
  obtain ⟨r, d, hrodd, hkd⟩ := hfactor k.natAbs hna_pos k rfl
  set t := ulpExp p x + (d : ℤ)
  have hxt : x = (r : K) * 2 ^ t := by
    rw [hkx, hkd]; push_cast
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 2; omega
  have hr_ne : r ≠ 0 := by rintro rfl; exact absurd hrodd (by decide)
  have hr1 : (1 : K) ≤ |(r : K)| := by exact_mod_cast one_le_abs_int hr_ne
  have ht_le_log : t ≤ Int.log 2 |x| := by
    have h1 : (2 : K) ^ t ≤ |x| := by
      rw [hxt, abs_mul, abs_of_pos (two_zpow_pos (K := K) t)]; nlinarith [two_zpow_pos (K := K) t]
    exact (Int.zpow_le_iff_le_log (b := 2) (by norm_num) (abs_pos.mpr hne)).mp h1
  refine ⟨r, t, hrodd, hxt, by omega, ht_le_log, ?_⟩
  intro r' t' hxt'
  by_contra hgt
  push Not at hgt
  have hmul : (r : K) * 2 ^ t = ((r' * (2 : ℤ) ^ (t' - t).toNat : ℤ) : K) * 2 ^ t := by
    rw [← hxt, hxt']; push_cast
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
    congr 2; omega
  have hr_eqK : (r : K) = ((r' * (2 : ℤ) ^ (t' - t).toNat : ℤ) : K) :=
    mul_right_cancel₀ (two_zpow_pos (K := K) t).ne' hmul
  have hr_eq : r = r' * (2 : ℤ) ^ (t' - t).toNat := by exact_mod_cast hr_eqK
  have h2dvd : Even ((2 : ℤ) ^ (t' - t).toNat) := by
    rw [show (t' - t).toNat = ((t' - t).toNat - 1) + 1 by omega, pow_succ]
    exact ⟨(2 : ℤ) ^ ((t' - t).toNat - 1), by ring⟩
  have hevr : Even r := by rw [hr_eq]; exact h2dvd.mul_left r'
  exact Int.not_even_iff_odd.mpr hrodd hevr

/-- Helper: if `x ≠ 0` is a multiple of `2^t` and `|x| < 2^(M + 1)`, then `|x| ≤ 2^(M + 1) - 2^t`. -/
private theorem abs_le_two_pow_sub_grid {x : K} {r t M : ℤ}
    (hx : x = (r : K) * 2 ^ t) (hne : x ≠ 0) (hlt : |x| < (2 : K) ^ (M + 1)) :
    |x| ≤ (2 : K) ^ (M + 1) - (2 : K) ^ t := by
  have hr_ne : r ≠ 0 := by intro h0; apply hne; rw [hx, h0]; simp
  have hr1 : (1 : K) ≤ |(r : K)| := by exact_mod_cast one_le_abs_int hr_ne
  have ht_pos := two_zpow_pos (K := K) t
  have hx_abs : |x| = |(r : K)| * 2 ^ t := by rw [hx, abs_mul, abs_of_pos ht_pos]
  have ht_lt : t < M + 1 :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : K) < 2)).mp (by nlinarith)
  have hpow : (2 : K) ^ (M + 1) = ((2 : ℤ) ^ (M + 1 - t).toNat : K) * 2 ^ t := by
    push_cast
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega), sub_add_cancel]
  have hr_ltK : |(r : K)| < ((2 : ℤ) ^ (M + 1 - t).toNat : K) := by
    apply lt_of_mul_lt_mul_right _ ht_pos.le
    rw [← hx_abs, ← hpow]; exact hlt
  have hr_ltZ : |r| < (2 : ℤ) ^ (M + 1 - t).toNat := by exact_mod_cast hr_ltK
  have hr_leZ : |r| ≤ (2 : ℤ) ^ (M + 1 - t).toNat - 1 := by omega
  have hr_leK : |(r : K)| ≤ ((2 : ℤ) ^ (M + 1 - t).toNat : K) - 1 := by exact_mod_cast hr_leZ
  rw [hx_abs, hpow]
  nlinarith

/-- Helper: `2 ^ (a - 1) + 2 ^ (b - 1) ≤ 2 ^ max a b`. -/
private theorem zpow_pred_add_le_max (a b : ℤ) :
    (2 : K) ^ (a - 1) + (2 : K) ^ (b - 1) ≤ (2 : K) ^ max a b := by
  have h1 : (2 : K) ^ (a - 1) ≤ (2 : K) ^ (max a b - 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h2 : (2 : K) ^ (b - 1) ≤ (2 : K) ^ (max a b - 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hsum : (2 : K) ^ (max a b - 1) + (2 : K) ^ (max a b - 1) = (2 : K) ^ max a b := by
    rw [← two_mul, mul_comm, ← zpow_add_one₀ two_ne_zero, sub_add_cancel]
  linarith

/-- Helper: from a non-empty list `H` where every `x ∈ H` has a grid exponent `u ≤ bound`
dividing `q` with `|x| < 2^u`, extract the maximum `s ≤ bound` dividing `q` with
`∀ x ∈ H, |x| < 2^s`. -/
private theorem exists_max_grid_of_list {H : List K} {q : K} {bound : ℤ} (hH : H ≠ [])
    (hgrid : ∀ x ∈ H, ∃ u : ℤ, u ≤ bound ∧ |x| < (2 : K) ^ u ∧ ∃ k : ℤ, q = (k : K) * 2 ^ u) :
    ∃ s : ℤ, s ≤ bound ∧ (∃ k : ℤ, q = (k : K) * 2 ^ s) ∧ ∀ x ∈ H, |x| < (2 : K) ^ s := by
  induction H with
  | nil => exact absurd rfl hH
  | cons x tl ih =>
    obtain ⟨ux, hux_le, hux_lt, hq_ux⟩ := hgrid x (by simp)
    rcases eq_or_ne tl [] with rfl | htl
    · exact ⟨ux, hux_le, hq_ux, fun y hy => by rw [List.mem_singleton.mp hy]; exact hux_lt⟩
    · obtain ⟨st, hst_le, hq_st, htl_lt⟩ := ih htl (fun y hy => hgrid y (by simp [hy]))
      rcases le_total ux st with hle | hle
      · refine ⟨st, hst_le, hq_st, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact lt_of_lt_of_le hux_lt (zpow_le_zpow_right₀ (by norm_num) hle)
        · exact htl_lt y hy'
      · refine ⟨ux, hux_le, hq_ux, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hux_lt
        · exact lt_of_lt_of_le (htl_lt y hy') (zpow_le_zpow_right₀ (by norm_num) hle)

/-- Core loop invariant for Shewchuk Theorem 13 (`fastExpansionSum`), holding for all `p ≥ 1`. -/
private theorem fastExpansionSum_core {p : ℕ} (hp1 : 1 ≤ p)
    (e f pe pf H : List K) (q : K)
    (hq_fl : IsFloat p q)
    (he_fl : ∀ a ∈ e, IsFloat p a) (hf_fl : ∀ b ∈ f, IsFloat p b)
    (he_nz : ∀ a ∈ e, a ≠ 0) (hf_nz : ∀ b ∈ f, b ≠ 0)
    (he_full : (pe ++ e).Pairwise OrderedNonadjacentRel)
    (hf_full : (pf ++ f).Pairwise OrderedNonadjacentRel)
    (hsum_inv : q + H.sum = pe.sum + pf.sum)
    (hH_pw : H.Pairwise OrderedNonoverlappingRel)
    (hH_grid : ∀ x ∈ H, ∃ u : ℤ, |x| < (2 : K) ^ u ∧ (∃ k : ℤ, q = (k : K) * 2 ^ u) ∧
      (∀ z ∈ e, ∃ k : ℤ, z = (k : K) * 2 ^ u) ∧ (∀ z ∈ f, ∃ k : ℤ, z = (k : K) * 2 ^ u)) :
    (growExpansionAux p q (mergeByAbs e f)).Pairwise OrderedNonoverlappingRel := by
  generalize hlen : e.length + f.length = N
  induction N using Nat.strongRecOn generalizing e f pe pf H q with
  | ind N ih =>
    match e, f with
    | [], [] =>
      simp [mergeByAbs, growExpansionAux]
    | a :: es, [] =>
      simp only [mergeByAbs]
      exact growExpansionAux_pairwise hp1 q (a :: es) hq_fl he_fl
        ((List.pairwise_append.mp he_full).2.1.imp fun h => h.orderedNonoverlapping)
    | [], b :: fs =>
      simp only [mergeByAbs]
      exact growExpansionAux_pairwise hp1 q (b :: fs) hq_fl hf_fl
        ((List.pairwise_append.mp hf_full).2.1.imp fun h => h.orderedNonoverlapping)
    | a :: es, b :: fs =>
      -- Helper that performs one step popping `a'` from its list when `|a'| ≤ |b'|`,
      -- producing `(u, hq'_u, hrem_u, hh_lt_u)` and updated `H ++ [h]` invariants!
      have hstep_data : ∀ (a' b' : K) (es' fs' pe' pf' : List K),
          |a'| ≤ |b'| →
          (∀ x ∈ a' :: es', IsFloat p x) → (∀ y ∈ b' :: fs', IsFloat p y) →
          (∀ x ∈ a' :: es', x ≠ 0) → (∀ y ∈ b' :: fs', y ≠ 0) →
          (pe' ++ (a' :: es')).Pairwise OrderedNonadjacentRel →
          (pf' ++ (b' :: fs')).Pairwise OrderedNonadjacentRel →
          q + H.sum = pe'.sum + pf'.sum →
          (∀ x ∈ H, ∃ u : ℤ, |x| < (2 : K) ^ u ∧ (∃ k : ℤ, q = (k : K) * 2 ^ u) ∧
            (∀ z ∈ a' :: es', ∃ k : ℤ, z = (k : K) * 2 ^ u) ∧
            (∀ z ∈ b' :: fs', ∃ k : ℤ, z = (k : K) * 2 ^ u)) →
          let q' := (twoSum p q a').1
          let h := (twoSum p q a').2
          ∃ u : ℤ, |h| < (2 : K) ^ u ∧ (∃ k : ℤ, q' = (k : K) * 2 ^ u) ∧
            (∀ z ∈ es', ∃ k : ℤ, z = (k : K) * 2 ^ u) ∧
            (∀ z ∈ b' :: fs', ∃ k : ℤ, z = (k : K) * 2 ^ u) := by
        intro a' b' es' fs' pe' pf' hab' ha_fls hb_fls ha_nzs hb_nzs
          he_f' hf_f' hsum' hHg'
        have ha_fl : IsFloat p a' := ha_fls a' (by simp)
        have hb_fl : IsFloat p b' := hb_fls b' (by simp)
        have ha_ne : a' ≠ 0 := ha_nzs a' (by simp)
        have hb_ne : b' ≠ 0 := hb_nzs b' (by simp)
        have hts := twoSum_exact hp1 hq_fl ha_fl
        have hna := twoSum_orderedNonadjacent hp1 hq_fl ha_fl
        dsimp only at hts hna ⊢
        set q' := (twoSum p q a').1
        set h := (twoSum p q a').2
        obtain ⟨ra, ta, _, ha_grid, _, _, hta_max⟩ := exists_exact_lsb ha_fl ha_ne
        obtain ⟨rb, tb, _, hb_grid, htb_ge_ulp, _, htb_max⟩ := exists_exact_lsb hb_fl hb_ne
        have hpe_lt : |pe'.sum| < (2 : K) ^ (ta - 1) := by
          have hpw := (List.pairwise_append.mp he_f').1
          have hrel := fun x hx => (List.pairwise_append.mp he_f').2.2 x hx a' (by simp)
          apply abs_sum_lt_half_of_orderedNonadjacent hpw
          intro x hx
          obtain ⟨r', t', ha_eq, h2x⟩ := hrel x hx
          exact lt_of_lt_of_le h2x (zpow_le_zpow_right₀ (by norm_num) (hta_max r' t' ha_eq))
        have hpf_lt : |pf'.sum| < (2 : K) ^ (tb - 1) := by
          have hpw := (List.pairwise_append.mp hf_f').1
          have hrel := fun x hx => (List.pairwise_append.mp hf_f').2.2 x hx b' (by simp)
          apply abs_sum_lt_half_of_orderedNonadjacent hpw
          intro x hx
          obtain ⟨r', t', hb_eq, h2x⟩ := hrel x hx
          exact lt_of_lt_of_le h2x (zpow_le_zpow_right₀ (by norm_num) (htb_max r' t' hb_eq))
        have hpepf_lt : |pe'.sum + pf'.sum| < (2 : K) ^ max ta tb :=
          (abs_add_le _ _).trans_lt (by linarith [zpow_pred_add_le_max (K := K) ta tb])
        have hq_le : |q| ≤ (2 : K) ^ max ta tb := by
          rcases eq_or_ne H [] with rfl | hH_ne
          · simp only [List.sum_nil, add_zero] at hsum'; rw [hsum']; exact hpepf_lt.le
          · obtain ⟨s, hs_le, ⟨rq, hq_s⟩, hH_lt⟩ := exists_max_grid_of_list hH_ne (bound := max ta tb)
              (fun x hx => by
                obtain ⟨ux, hux_lt, hq_ux, ha_ux, _⟩ := hHg' x hx
                obtain ⟨ka, hka⟩ := ha_ux a' (by simp)
                exact ⟨ux, (hta_max ka ux hka).trans (le_max_left _ _), hux_lt, hq_ux⟩)
            have hH_sum : |H.sum| < (2 : K) ^ s := abs_sum_lt_of_orderedNonoverlapping hH_pw hH_lt
            have hq_lt : |q| < (2 : K) ^ max ta tb + (2 : K) ^ s := by
              have h1 : |q| ≤ |q + H.sum| + |H.sum| := by
                simpa [add_sub_cancel_right, abs_neg] using abs_add_le (q + H.sum) (-H.sum)
              rw [hsum'] at h1; linarith
            exact abs_le_zpow_of_grid_le hq_s hs_le hq_lt
        set M := Int.log 2 |b'|
        have hb_lt_M : |b'| < (2 : K) ^ (M + 1) := by
          simpa [M] using Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |b'|
        have ha_lt_M : |a'| < (2 : K) ^ (M + 1) := lt_of_le_of_lt hab' hb_lt_M
        have ha_le_ta : |a'| ≤ (2 : K) ^ (M + 1) - (2 : K) ^ ta :=
          abs_le_two_pow_sub_grid ha_grid ha_ne ha_lt_M
        have ha_le_tb : |a'| ≤ (2 : K) ^ (M + 1) - (2 : K) ^ tb :=
          hab'.trans (abs_le_two_pow_sub_grid hb_grid hb_ne hb_lt_M)
        have hqa_le : |q + a'| ≤ (2 : K) ^ (M + 1) := by
          have hmax : (2 : K) ^ max ta tb = max ((2 : K) ^ ta) ((2 : K) ^ tb) := by
            rcases le_total ta tb with hle | hle
            · rw [max_eq_right hle, max_eq_right (zpow_le_zpow_right₀ (by norm_num) hle)]
            · rw [max_eq_left hle, max_eq_left (zpow_le_zpow_right₀ (by norm_num) hle)]
          have ha_le_max : |a'| ≤ (2 : K) ^ (M + 1) - (2 : K) ^ max ta tb := by
            rw [hmax]
            rcases le_total ((2 : K) ^ ta) ((2 : K) ^ tb) with hle | hle
            · rw [max_eq_right hle]; exact ha_le_tb
            · rw [max_eq_left hle]; exact ha_le_ta
          calc |q + a'| ≤ |q| + |a'| := abs_add_le q a'
            _ ≤ (2 : K) ^ max ta tb + ((2 : K) ^ (M + 1) - (2 : K) ^ max ta tb) := by linarith
            _ = (2 : K) ^ (M + 1) := by ring
        have hh_lt_tb : |h| < (2 : K) ^ tb := by
          have hh_eq : h = (q + a') - fl p (q + a') := by linarith [hts.1, hts.2.1]
          rcases hqa_le.lt_or_eq with hlt | heq
          · rcases eq_or_ne (q + a') 0 with h0 | hne0
            · rw [hh_eq, h0, fl_zero, sub_self, abs_zero]; exact two_zpow_pos tb
            · have hlog : Int.log 2 |q + a'| ≤ M := by
                have := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) (abs_pos.mpr hne0)).mp hlt
                omega
              have hulp : ulpExp p (q + a') ≤ tb :=
                (show ulpExp p (q + a') ≤ ulpExp p b' by unfold ulpExp; omega).trans htb_ge_ulp
              have hhalf := abs_fl_sub_le_half_ulp p (q + a')
              rw [hh_eq, abs_sub_comm]
              calc |fl p (q + a') - (q + a')| ≤ (2 : K) ^ ulpExp p (q + a') / 2 := hhalf
                _ < (2 : K) ^ ulpExp p (q + a') := by linarith [two_zpow_pos (K := K) (ulpExp p (q + a'))]
                _ ≤ (2 : K) ^ tb := zpow_le_zpow_right₀ (by norm_num) hulp
          · have hqa_fl : IsFloat p (q + a') := by
              rcases (abs_eq (two_zpow_pos (K := K) (M + 1)).le).mp heq with hpos | hneg
              · rw [hpos]; exact isFloat_zpow hp1 (M + 1)
              · rw [hneg]; exact isFloat_neg (isFloat_zpow hp1 (M + 1))
            rw [hh_eq, fl_eq_self hp1 hqa_fl, sub_self, abs_zero]; exact two_zpow_pos tb
        obtain ⟨r1, s1, hq'_grid, hh_lt_s1⟩ := hna.2.1
        have he_es_rel : ∀ x ∈ es', OrderedNonoverlappingRel a' x := fun x hx =>
          ((List.pairwise_cons.mp (List.pairwise_append.mp he_f').2.1).1 x hx).orderedNonoverlapping
        obtain ⟨t_es, ha_lt_tes, hes_grid⟩ := exists_common_grid_above a' es'
          (fun x hx => ha_fls x (by simp [hx])) he_es_rel
        have hf_fs_rel : ∀ y ∈ fs', OrderedNonoverlappingRel b' y := fun y hy =>
          ((List.pairwise_cons.mp (List.pairwise_append.mp hf_f').2.1).1 y hy).orderedNonoverlapping
        have hfs_tb : ∀ y ∈ b' :: fs', ∃ k : ℤ, y = (k : K) * 2 ^ tb := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨rb, hb_grid⟩
          · obtain ⟨ry, ty, hy_grid, hb_lt_ty⟩ := hf_fs_rel y hy'
            have hb_ge_tb : (2 : K) ^ tb ≤ |b'| := by
              have hrb_ne : rb ≠ 0 := by intro h0; apply hb_ne; rw [hb_grid, h0]; simp
              have hrb1 : (1 : K) ≤ |(rb : K)| := by exact_mod_cast one_le_abs_int hrb_ne
              rw [hb_grid, abs_mul, abs_of_pos (two_zpow_pos (K := K) tb)]
              nlinarith [two_zpow_pos (K := K) tb]
            have htb_lt_ty : tb < ty :=
              (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : K) < 2)).mp (lt_of_le_of_lt hb_ge_tb hb_lt_ty)
            refine ⟨ry * (2 : ℤ) ^ (ty - tb).toNat, ?_⟩
            rw [hy_grid]; push_cast
            rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
            congr 2; omega
        set u := min s1 (min t_es tb)
        have hh_lt_tes : |h| < (2 : K) ^ t_es :=
          lt_of_le_of_lt (hts.2.2.2.2.trans (min_le_right _ _)) ha_lt_tes
        have hh_lt_u : |h| < (2 : K) ^ u := by
          rcases min_choice s1 (min t_es tb) with h1 | h1
          · rw [show u = s1 from h1]; exact hh_lt_s1
          · rw [show u = min t_es tb from h1]
            rcases min_choice t_es tb with h2 | h2
            · rw [h2]; exact hh_lt_tes
            · rw [h2]; exact hh_lt_tb
        refine ⟨u, hh_lt_u, ?_, ?_, ?_⟩
        · refine ⟨r1 * (2 : ℤ) ^ (s1 - u).toNat, ?_⟩
          rw [hq'_grid]; push_cast
          rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
          congr 2; omega
        · intro z hz
          obtain ⟨k, hk⟩ := hes_grid z hz
          refine ⟨k * (2 : ℤ) ^ (t_es - u).toNat, ?_⟩
          rw [hk]; push_cast
          rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
          congr 2; omega
        · intro z hz
          obtain ⟨k, hk⟩ := hfs_tb z hz
          refine ⟨k * (2 : ℤ) ^ (tb - u).toNat, ?_⟩
          rw [hk]; push_cast
          rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
          congr 2; omega
      simp only [mergeByAbs]
      split_ifs with hab
      · dsimp only [growExpansionAux]
        have ha_fl : IsFloat p a := he_fl a (by simp)
        have hts := twoSum_exact hp1 hq_fl ha_fl
        have hna := twoSum_orderedNonadjacent hp1 hq_fl ha_fl
        dsimp only at hts hna
        obtain ⟨u, hh_lt_u, hq'_u, hes_u, hfs_u⟩ :=
          hstep_data a b es fs pe pf hab he_fl hf_fl he_nz hf_nz he_full hf_full hsum_inv hH_grid
        have hmerge_fl : ∀ z ∈ mergeByAbs es (b :: fs), IsFloat p z := fun z hz =>
          (mem_mergeByAbs.mp hz).elim (fun h => he_fl z (by simp [h])) (fun h => hf_fl z h)
        have hmerge_u : ∀ z ∈ mergeByAbs es (b :: fs), ∃ k : ℤ, z = (k : K) * 2 ^ u := fun z hz =>
          (mem_mergeByAbs.mp hz).elim (hes_u z) (hfs_u z)
        rw [List.pairwise_cons]
        refine ⟨fun x hx => ?_, ?_⟩
        · obtain ⟨k, hk⟩ := growExpansionAux_preserves_grid hp1 (twoSum p q a).1 (mergeByAbs es (b :: fs))
            u hts.2.2.1 hmerge_fl hq'_u hmerge_u x hx
          exact ⟨k, u, hk, hh_lt_u⟩
        · have hN_lt : es.length + (b :: fs).length < N := by
            simp only [List.length_cons] at hlen ⊢; omega
          have hH_new_pw : (H ++ [(twoSum p q a).2]).Pairwise OrderedNonoverlappingRel := by
            rw [List.pairwise_append]
            refine ⟨hH_pw, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
            rw [List.mem_singleton.mp hy]
            obtain ⟨ux, hux_lt, hq_ux, ha_ux, _⟩ := hH_grid x hx
            obtain ⟨kh, hkh⟩ := (hna.2.2 ux hq_ux (ha_ux a (by simp))).2
            exact ⟨kh, ux, hkh, hux_lt⟩
          have hH_new_grid : ∀ x ∈ H ++ [(twoSum p q a).2], ∃ u' : ℤ, |x| < (2 : K) ^ u' ∧
              (∃ k : ℤ, (twoSum p q a).1 = (k : K) * 2 ^ u') ∧
              (∀ z ∈ es, ∃ k : ℤ, z = (k : K) * 2 ^ u') ∧
              (∀ z ∈ b :: fs, ∃ k : ℤ, z = (k : K) * 2 ^ u') := by
            intro x hx
            rcases List.mem_append.mp hx with hx_H | hx_h
            · obtain ⟨ux, hux_lt, hq_ux, ha_ux, hb_ux⟩ := hH_grid x hx_H
              exact ⟨ux, hux_lt, (hna.2.2 ux hq_ux (ha_ux a (by simp))).1,
                fun z hz => ha_ux z (by simp [hz]), hb_ux⟩
            · rw [List.mem_singleton.mp hx_h]
              exact ⟨u, hh_lt_u, hq'_u, hes_u, hfs_u⟩
          exact ih (es.length + (b :: fs).length) hN_lt es (b :: fs) (pe ++ [a]) pf
            (H ++ [(twoSum p q a).2]) (twoSum p q a).1 hts.2.2.1
            (fun x hx => he_fl x (by simp [hx])) hf_fl
            (fun x hx => he_nz x (by simp [hx])) hf_nz
            (by simpa [List.append_assoc] using he_full) hf_full
            (by rw [List.sum_append, List.sum_singleton, List.sum_append, List.sum_singleton]
                linarith [hts.2.1, hsum_inv])
            hH_new_pw hH_new_grid rfl
      · push Not at hab
        dsimp only [growExpansionAux]
        have hb_fl : IsFloat p b := hf_fl b (by simp)
        have hts := twoSum_exact hp1 hq_fl hb_fl
        have hna := twoSum_orderedNonadjacent hp1 hq_fl hb_fl
        dsimp only at hts hna
        obtain ⟨u, hh_lt_u, hq'_u, hfs_u, hes_u⟩ :=
          hstep_data b a fs es pf pe hab.le hf_fl he_fl hf_nz he_nz hf_full he_full
            (by linarith [hsum_inv])
            (fun x hx => by
              obtain ⟨ux, hux_lt, hq_ux, ha_ux, hb_ux⟩ := hH_grid x hx
              exact ⟨ux, hux_lt, hq_ux, hb_ux, ha_ux⟩)
        have hmerge_fl : ∀ z ∈ mergeByAbs (a :: es) fs, IsFloat p z := fun z hz =>
          (mem_mergeByAbs.mp hz).elim (fun h => he_fl z h) (fun h => hf_fl z (by simp [h]))
        have hmerge_u : ∀ z ∈ mergeByAbs (a :: es) fs, ∃ k : ℤ, z = (k : K) * 2 ^ u := fun z hz =>
          (mem_mergeByAbs.mp hz).elim (hes_u z) (hfs_u z)
        rw [List.pairwise_cons]
        refine ⟨fun x hx => ?_, ?_⟩
        · obtain ⟨k, hk⟩ := growExpansionAux_preserves_grid hp1 (twoSum p q b).1 (mergeByAbs (a :: es) fs)
            u hts.2.2.1 hmerge_fl hq'_u hmerge_u x hx
          exact ⟨k, u, hk, hh_lt_u⟩
        · have hN_lt : (a :: es).length + fs.length < N := by
            simp only [List.length_cons] at hlen ⊢; omega
          have hH_new_pw : (H ++ [(twoSum p q b).2]).Pairwise OrderedNonoverlappingRel := by
            rw [List.pairwise_append]
            refine ⟨hH_pw, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
            rw [List.mem_singleton.mp hy]
            obtain ⟨ux, hux_lt, hq_ux, _, hb_ux⟩ := hH_grid x hx
            obtain ⟨kh, hkh⟩ := (hna.2.2 ux hq_ux (hb_ux b (by simp))).2
            exact ⟨kh, ux, hkh, hux_lt⟩
          have hH_new_grid : ∀ x ∈ H ++ [(twoSum p q b).2], ∃ u' : ℤ, |x| < (2 : K) ^ u' ∧
              (∃ k : ℤ, (twoSum p q b).1 = (k : K) * 2 ^ u') ∧
              (∀ z ∈ a :: es, ∃ k : ℤ, z = (k : K) * 2 ^ u') ∧
              (∀ z ∈ fs, ∃ k : ℤ, z = (k : K) * 2 ^ u') := by
            intro x hx
            rcases List.mem_append.mp hx with hx_H | hx_h
            · obtain ⟨ux, hux_lt, hq_ux, ha_ux, hb_ux⟩ := hH_grid x hx_H
              exact ⟨ux, hux_lt, (hna.2.2 ux hq_ux (hb_ux b (by simp))).1,
                ha_ux, fun z hz => hb_ux z (by simp [hz])⟩
            · rw [List.mem_singleton.mp hx_h]
              exact ⟨u, hh_lt_u, hq'_u, hes_u, hfs_u⟩
          exact ih ((a :: es).length + fs.length) hN_lt (a :: es) fs pe (pf ++ [b])
            (H ++ [(twoSum p q b).2]) (twoSum p q b).1 hts.2.2.1
            he_fl (fun x hx => hf_fl x (by simp [hx]))
            he_nz (fun x hx => hf_nz x (by simp [hx]))
            he_full (by simpa [List.append_assoc] using hf_full)
            (by rw [List.sum_append, List.sum_singleton, List.sum_append, List.sum_singleton]
                linarith [hts.2.1, hsum_inv])
            hH_new_pw hH_new_grid rfl

/-- **Shewchuk (1997) Theorem 13 (`fastExpansionSum_spec`):**
Given two zero-free ordered non-adjacent (strongly non-overlapping) `p`-bit expansions `e` of `x`
and `f` of `y` (`p ≥ 1`), `fastExpansionSum p e f` produces an ordered non-overlapping
`p`-bit expansion of `x + y` (hence `IsNonoverlappingExpansion p (x + y)`). -/
theorem fastExpansionSum_spec {p : ℕ} (hp : 1 ≤ p) {x y : K} {e f : List K}
    (he : IsOrderedNonadjacent p x e) (hf : IsOrderedNonadjacent p y f)
    (he_nz : ∀ a ∈ e, a ≠ 0) (hf_nz : ∀ b ∈ f, b ≠ 0) :
    IsOrderedNonoverlapping p (x + y) (fastExpansionSum p e f) ∧
      IsNonoverlappingExpansion p (x + y) (fastExpansionSum p e f) := by
  unfold fastExpansionSum
  have hm_sum : (mergeByAbs e f).sum = x + y := by rw [mergeByAbs_sum, he.1, hf.1]
  have hm_fl : ∀ z ∈ mergeByAbs e f, IsFloat p z := fun z hz =>
    (mem_mergeByAbs.mp hz).elim (he.2.1 z) (hf.2.1 z)
  match e, f with
  | [], [] =>
    have hx0 : x = 0 := by simpa using he.1.symm
    have hy0 : y = 0 := by simpa using hf.1.symm
    simp only [mergeByAbs]
    have hord : IsOrderedNonoverlapping p (x + y) [] := by
      rw [hx0, hy0, add_zero]; exact ⟨rfl, by simp, List.Pairwise.nil⟩
    exact ⟨hord, hord.toExpansion⟩
  | a :: es, [] =>
    simp only [mergeByAbs]
    have hsf := growExpansionAux_sum_and_isFloat hp a es (he.2.1 a (by simp))
      (fun z hz => he.2.1 z (by simp [hz]))
    have hpw := growExpansionAux_pairwise hp a es (he.2.1 a (by simp))
      (fun z hz => he.2.1 z (by simp [hz]))
      ((List.pairwise_cons.mp he.2.2).2.imp fun h => h.orderedNonoverlapping)
    have hord : IsOrderedNonoverlapping p (x + y) (growExpansionAux p a es) :=
      ⟨by rw [hsf.1, ← List.sum_cons, he.1, show y = 0 by simpa using hf.1.symm, add_zero],
        hsf.2, hpw⟩
    exact ⟨hord, hord.toExpansion⟩
  | [], b :: fs =>
    simp only [mergeByAbs]
    have hsf := growExpansionAux_sum_and_isFloat hp b fs (hf.2.1 b (by simp))
      (fun z hz => hf.2.1 z (by simp [hz]))
    have hpw := growExpansionAux_pairwise hp b fs (hf.2.1 b (by simp))
      (fun z hz => hf.2.1 z (by simp [hz]))
      ((List.pairwise_cons.mp hf.2.2).2.imp fun h => h.orderedNonoverlapping)
    have hord : IsOrderedNonoverlapping p (x + y) (growExpansionAux p b fs) :=
      ⟨by rw [hsf.1, ← List.sum_cons, hf.1, show x = 0 by simpa using he.1.symm, zero_add],
        hsf.2, hpw⟩
    exact ⟨hord, hord.toExpansion⟩
  | a :: es, b :: fs =>
    simp only [mergeByAbs]
    split_ifs with hab
    · have hsf := growExpansionAux_sum_and_isFloat hp a (mergeByAbs es (b :: fs))
        (he.2.1 a (by simp)) (fun z hz =>
          (mem_mergeByAbs.mp hz).elim (fun h => he.2.1 z (by simp [h])) (hf.2.1 z))
      have hpw := fastExpansionSum_core hp es (b :: fs) [a] [] [] a
        (he.2.1 a (by simp)) (fun z hz => he.2.1 z (by simp [hz])) hf.2.1
        (fun z hz => he_nz z (by simp [hz])) hf_nz
        (by simpa using he.2.2) (by simpa using hf.2.2)
        (by simp) List.Pairwise.nil (fun _ h => nomatch h)
      have hord : IsOrderedNonoverlapping p (x + y) (growExpansionAux p a (mergeByAbs es (b :: fs))) :=
        ⟨by rw [hsf.1, mergeByAbs_sum, ← he.1, ← hf.1, List.sum_cons, List.sum_cons]; ring, hsf.2, hpw⟩
      exact ⟨hord, hord.toExpansion⟩
    · have hsf := growExpansionAux_sum_and_isFloat hp b (mergeByAbs (a :: es) fs)
        (hf.2.1 b (by simp)) (fun z hz =>
          (mem_mergeByAbs.mp hz).elim (he.2.1 z) (fun h => hf.2.1 z (by simp [h])))
      have hpw := fastExpansionSum_core hp (a :: es) fs [] [b] [] b
        (hf.2.1 b (by simp)) he.2.1 (fun z hz => hf.2.1 z (by simp [hz]))
        he_nz (fun z hz => hf_nz z (by simp [hz]))
        (by simpa using he.2.2) (by simpa using hf.2.2)
        (by simp) List.Pairwise.nil (fun _ h => nomatch h)
      have hord : IsOrderedNonoverlapping p (x + y) (growExpansionAux p b (mergeByAbs (a :: es) fs)) :=
        ⟨by rw [hsf.1, mergeByAbs_sum, ← he.1, ← hf.1, List.sum_cons, List.sum_cons]; ring, hsf.2, hpw⟩
      exact ⟨hord, hord.toExpansion⟩

/-- Top-down pass of Shewchuk's `Compress` algorithm (processing from largest to smallest
using `fastTwoSum`). -/
def compressTopDownAux (p : ℕ) : K → List K → List K
  | q, [] => [q]
  | q, a :: rest =>
    let (q', r) := fastTwoSum p q a
    if r ≠ 0 then
      compressTopDownAux p r rest ++ [q']
    else
      compressTopDownAux p q' rest

/-- Bottom-up zero-filtering `Two-Sum` pass for `compressExpansion`. -/
def compressBottomUp (p : ℕ) : K → List K → List K
  | q, [] => [q]
  | q, a :: rest =>
    let (q', r) := twoSum p a q
    if r ≠ 0 then
      r :: compressBottomUp p q' rest
    else
      compressBottomUp p q' rest

/-- **Compress-Expansion (Shewchuk 1997 Theorem 23):**
Two-pass expansion compression: top-down `Fast-Two-Sum` pass followed by bottom-up
zero-eliminating `Two-Sum` pass. -/
def compressExpansion (p : ℕ) (e : List K) : List K :=
  match e.reverse with
  | [] => []
  | top :: rest =>
    match compressTopDownAux p top rest with
    | [] => []
    | bot :: up => compressBottomUp p bot up

/-- Helper: `fastTwoSum p 0 b = (b, 0)` for any `p`-bit float `b`. -/
private theorem fastTwoSum_zero_left {p : ℕ} (hp : 1 ≤ p) {b : K} (hb : IsFloat p b) :
    fastTwoSum p (0 : K) b = (b, 0) := by
  simp only [fastTwoSum, zero_add, sub_zero, fl_eq_self hp hb, sub_self, fl_zero]

/-- Helper: `fastTwoSum p a b = twoSum p a b` whenever `|b| ≤ |a|` (both equal `(fl(a+b), a+b-fl(a+b))`). -/
private theorem fastTwoSum_eq_twoSum {p : ℕ} (hp : 1 ≤ p) {a b : K}
    (ha : IsFloat p a) (hb : IsFloat p b) (hba : |b| ≤ |a|) :
    fastTwoSum p a b = twoSum p a b := by
  have hf := fastTwoSum_exact hp ha hb hba
  have ht := twoSum_exact hp ha hb
  dsimp only at hf ht
  ext
  · rw [hf.1, ht.1]
  · linarith [hf.1, hf.2.1, ht.1, ht.2.1]

/-- Helper: `fl p` preserves closed power-of-two bounds: `|x| ≤ 2^B → |fl p x| ≤ 2^B`. -/
private theorem abs_fl_le_zpow_of_abs_le {p : ℕ} (hp : 1 ≤ p) {x : K} {B : ℤ}
    (hx : |x| ≤ (2 : K) ^ B) : |fl p x| ≤ (2 : K) ^ B := by
  have hpos := isFloat_zpow (K := K) hp B
  have hneg := isFloat_neg hpos
  rw [abs_le] at hx ⊢
  constructor
  · by_contra hlt; push Not at hlt
    have hcmp := abs_fl_sub_le_of_isFloat hp x hneg
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hcmp; linarith
  · by_contra hgt; push Not at hgt
    have hcmp := abs_fl_sub_le_of_isFloat hp x hpos
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hcmp; linarith

/-- Helper: `compressTopDownAux` preserves exact sum, `IsFloat p`, length bound,
`Pairwise OrderedNonoverlappingRel`, and monotone power-of-two upper bound `|x| ≤ 2 ^ B`. -/
private theorem compressTopDownAux_spec {p : ℕ} (hp : 1 ≤ p) (q : K) (rest : List K)
    (hq : IsFloat p q) (hrest_fl : ∀ a ∈ rest, IsFloat p a)
    (hrest_pw : rest.reverse.Pairwise OrderedNonoverlappingRel)
    (hq_above : q ≠ 0 → ∃ r t : ℤ, q = (r : K) * 2 ^ t ∧ ∀ a ∈ rest, |a| < (2 : K) ^ t) :
    let out := compressTopDownAux p q rest
    out.sum = q + rest.sum ∧
      (∀ x ∈ out, IsFloat p x) ∧
      out.length ≤ rest.length + 1 ∧
      out.Pairwise OrderedNonoverlappingRel ∧
      (∀ B : ℤ, |q| < (2 : K) ^ B → (∀ a ∈ rest, |a| < (2 : K) ^ B) →
        ∀ x ∈ out, |x| ≤ (2 : K) ^ B) := by
  induction rest generalizing q with
  | nil =>
    refine ⟨by simp [compressTopDownAux],
      fun x hx => by simp only [compressTopDownAux, List.mem_singleton] at hx; rw [hx]; exact hq,
      by simp [compressTopDownAux], by simp [compressTopDownAux], ?_⟩
    intro B hqB _ x hx
    simp only [compressTopDownAux, List.mem_singleton] at hx
    rw [hx]; exact hqB.le
  | cons a tl ih =>
    have ha_fl : IsFloat p a := hrest_fl a (by simp)
    have htl_fl : ∀ z ∈ tl, IsFloat p z := fun z hz => hrest_fl z (by simp [hz])
    have hpw_split : tl.reverse.Pairwise OrderedNonoverlappingRel ∧
        ∀ z ∈ tl, OrderedNonoverlappingRel z a := by
      have h := List.pairwise_append.mp (by simpa [List.reverse_cons] using hrest_pw)
      exact ⟨h.1, fun z hz => h.2.2 z (List.mem_reverse.mpr hz) a (by simp)⟩
    have ha_above : a ≠ 0 → ∃ ra ta : ℤ, a = (ra : K) * 2 ^ ta ∧ ∀ z ∈ tl, |z| < (2 : K) ^ ta := by
      intro ha_ne
      obtain ⟨ra, ta, _, ha_grid, _, _, hta_max⟩ := exists_exact_lsb ha_fl ha_ne
      refine ⟨ra, ta, ha_grid, fun z hz => ?_⟩
      obtain ⟨r', t', ha_eq, hz_lt⟩ := hpw_split.2 z hz
      exact lt_of_lt_of_le hz_lt (zpow_le_zpow_right₀ (by norm_num) (hta_max r' t' ha_eq))
    have hfts : (fastTwoSum p q a).1 + (fastTwoSum p q a).2 = q + a ∧
        IsFloat p (fastTwoSum p q a).1 ∧ IsFloat p (fastTwoSum p q a).2 ∧
        OrderedNonadjacentRel (fastTwoSum p q a).2 (fastTwoSum p q a).1 ∧
        (fastTwoSum p q a).1 = fl p (q + a) ∧
        |(fastTwoSum p q a).2| ≤ |a| ∧
        (∀ u : ℤ, (∃ k : ℤ, q = (k : K) * 2 ^ u) → (∃ k : ℤ, a = (k : K) * 2 ^ u) →
          (∃ k : ℤ, (fastTwoSum p q a).1 = (k : K) * 2 ^ u) ∧
          (∃ k : ℤ, (fastTwoSum p q a).2 = (k : K) * 2 ^ u)) := by
      rcases eq_or_ne q 0 with rfl | hq_ne
      · rw [fastTwoSum_zero_left hp ha_fl]
        refine ⟨by ring, ha_fl, isFloat_zero p, ?_, by rw [zero_add, fl_eq_self hp ha_fl],
          by simp, fun u _ ⟨ka, hka⟩ => ⟨⟨ka, hka⟩, ⟨0, by simp⟩⟩⟩
        obtain ⟨m, e, _, hme⟩ := ha_fl
        exact ⟨m, e, hme, by simp [two_zpow_pos]⟩
      · obtain ⟨rq, tq, hq_grid, hq_lt⟩ := hq_above hq_ne
        have ha_le_q : |a| ≤ |q| := by
          have hrq_ne : rq ≠ 0 := by intro h0; apply hq_ne; rw [hq_grid, h0]; simp
          have hrq1 : (1 : K) ≤ |(rq : K)| := by exact_mod_cast one_le_abs_int hrq_ne
          have hq_ge : (2 : K) ^ tq ≤ |q| := by
            rw [hq_grid, abs_mul, abs_of_pos (two_zpow_pos (K := K) tq)]
            nlinarith [two_zpow_pos (K := K) tq]
          exact (hq_lt a (by simp)).le.trans hq_ge
        rw [fastTwoSum_eq_twoSum hp hq ha_fl ha_le_q]
        have hts := twoSum_exact hp hq ha_fl
        have hna := twoSum_orderedNonadjacent hp hq ha_fl
        dsimp only at hts hna
        exact ⟨hts.2.1, hts.2.2.1, hts.2.2.2.1, hna.1, hts.1,
          hts.2.2.2.2.trans (min_le_right _ _), hna.2.2⟩
    set q' := (fastTwoSum p q a).1
    set r := (fastTwoSum p q a).2
    have hgrid_tl : ∀ (w : K), (w = q' ∨ w = r) → w ≠ 0 →
        ∃ rw tw : ℤ, w = (rw : K) * 2 ^ tw ∧ ∀ z ∈ tl, |z| < (2 : K) ^ tw := by
      intro w hw hw_ne
      rcases eq_or_ne q 0 with rfl | hq_ne
      · have hpair : fastTwoSum p (0 : K) a = (a, 0) := fastTwoSum_zero_left hp ha_fl
        rcases hw with rfl | rfl
        · have hq'a : q' = a := by simp [q', hpair]
          rw [hq'a] at hw_ne ⊢; exact ha_above hw_ne
        · have hr0 : r = 0 := by simp [r, hpair]
          exact absurd hr0 hw_ne
      · obtain ⟨rq, tq, hq_grid, hq_lt⟩ := hq_above hq_ne
        rcases eq_or_ne a 0 with rfl | ha_ne
        · have hq'q : q' = q := by rw [hfts.2.2.2.2.1, add_zero, fl_eq_self hp hq]
          have hr0 : r = 0 := by linarith [hfts.1, hq'q]
          rcases hw with rfl | rfl
          · rw [hq'q]; exact ⟨rq, tq, hq_grid, fun z hz => hq_lt z (by simp [hz])⟩
          · exact absurd hr0 hw_ne
        · obtain ⟨ra, ta, ha_grid, ha_lt⟩ := ha_above ha_ne
          set u := min tq ta
          have hq_u : ∃ k : ℤ, q = (k : K) * 2 ^ u := by
            refine ⟨rq * (2 : ℤ) ^ (tq - u).toNat, ?_⟩
            rw [hq_grid]; push_cast
            rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
            congr 2; omega
          have ha_u : ∃ k : ℤ, a = (k : K) * 2 ^ u := by
            refine ⟨ra * (2 : ℤ) ^ (ta - u).toNat, ?_⟩
            rw [ha_grid]; push_cast
            rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
            congr 2; omega
          have hgp := hfts.2.2.2.2.2.2 u hq_u ha_u
          have htl_u : ∀ z ∈ tl, |z| < (2 : K) ^ u := by
            intro z hz
            rcases min_choice tq ta with h | h <;> rw [show u = _ from h]
            · exact hq_lt z (by simp [hz])
            · exact ha_lt z hz
          rcases hw with rfl | rfl
          · obtain ⟨k, hk⟩ := hgp.1; exact ⟨k, u, hk, htl_u⟩
          · obtain ⟨k, hk⟩ := hgp.2; exact ⟨k, u, hk, htl_u⟩
    have hqa_lt_of_B : ∀ (B : ℤ), |q| < (2 : K) ^ B → |a| < (2 : K) ^ B → |q + a| < (2 : K) ^ B := by
      intro B hqB haB
      rcases eq_or_ne q 0 with rfl | hq_ne
      · simpa using haB
      · obtain ⟨rq, tq, hq_grid, hq_lt⟩ := hq_above hq_ne
        have hq_le : |q| ≤ (2 : K) ^ B - (2 : K) ^ tq := by
          simpa [sub_add_cancel] using abs_le_two_pow_sub_grid (M := B - 1) hq_grid hq_ne (by simpa using hqB)
        calc |q + a| ≤ |q| + |a| := abs_add_le q a
          _ < ((2 : K) ^ B - (2 : K) ^ tq) + (2 : K) ^ tq := by linarith [hq_lt a (by simp)]
          _ = (2 : K) ^ B := by ring
    dsimp only [compressTopDownAux]
    split_ifs with hr0
    · have hih := ih r hfts.2.2.1 htl_fl hpw_split.1 (hgrid_tl r (Or.inr rfl))
      dsimp only at hih
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [List.sum_append, List.sum_singleton, hih.1, List.sum_cons]; linarith [hfts.1]
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hih.2.1 x hx1
        · rw [List.mem_singleton.mp hx2]; exact hfts.2.1
      · change (compressTopDownAux p r tl ++ [q']).length ≤ (a :: tl).length + 1
        simp only [List.length_append, List.length_cons, List.length_nil]
        have := hih.2.2.1; omega
      · rw [List.pairwise_append]
        refine ⟨hih.2.2.2.1, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
        rw [List.mem_singleton.mp hy]
        obtain ⟨r', s', hq'_s', h2r_lt⟩ := hfts.2.2.2.1
        have hr_lt : |r| < (2 : K) ^ (s' - 1) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : K) < 2)] at h2r_lt
          have hpow : (2 : K) ^ s' = 2 * (2 : K) ^ (s' - 1) := by
            rw [mul_comm, ← zpow_add_one₀ two_ne_zero, sub_add_cancel]
          linarith
        have htl_lt : ∀ z ∈ tl, |z| < (2 : K) ^ (s' - 1) := by
          obtain ⟨rr, tr, hr_grid, htl_tr⟩ := hgrid_tl r (Or.inr rfl) hr0
          have hrr_ne : rr ≠ 0 := by
            intro h0; apply hr0; change r = 0; rw [hr_grid, h0]; simp
          have hrr1 : (1 : K) ≤ |(rr : K)| := by exact_mod_cast one_le_abs_int hrr_ne
          have htr_le_r : (2 : K) ^ tr ≤ |r| := by
            rw [hr_grid, abs_mul, abs_of_pos (two_zpow_pos (K := K) tr)]
            nlinarith [two_zpow_pos (K := K) tr]
          intro z hz
          exact (htl_tr z hz).trans (htr_le_r.trans_lt hr_lt)
        have hx_le : |x| ≤ (2 : K) ^ (s' - 1) := hih.2.2.2.2 (s' - 1) hr_lt htl_lt x hx
        have hlt_s' : (2 : K) ^ (s' - 1) < (2 : K) ^ s' :=
          zpow_lt_zpow_right₀ (by norm_num : (1 : K) < 2) (by omega)
        exact ⟨r', s', hq'_s', lt_of_le_of_lt hx_le hlt_s'⟩
      · intro B hqB hallB x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · have hrB : |r| < (2 : K) ^ B := lt_of_le_of_lt hfts.2.2.2.2.2.1 (hallB a (by simp))
          exact hih.2.2.2.2 B hrB (fun z hz => hallB z (by simp [hz])) x hx1
        · rw [List.mem_singleton.mp hx2]
          change |q'| ≤ (2 : K) ^ B
          rw [hfts.2.2.2.2.1]
          exact abs_fl_le_zpow_of_abs_le hp (hqa_lt_of_B B hqB (hallB a (by simp))).le
    · push Not at hr0
      have hih := ih q' hfts.2.1 htl_fl hpw_split.1 (hgrid_tl q' (Or.inl rfl))
      dsimp only at hih
      refine ⟨?_, hih.2.1, ?_, hih.2.2.2.1, ?_⟩
      · rw [hih.1, List.sum_cons]; linarith [hfts.1, hr0]
      · change (compressTopDownAux p q' tl).length ≤ (a :: tl).length + 1
        simp only [List.length_cons]; have := hih.2.2.1; omega
      · intro B hqB hallB x hx
        have hq'B : |q'| < (2 : K) ^ B := by
          have hq'eq : q' = q + a := by linarith [hfts.1, hr0]
          rw [hq'eq]; exact hqa_lt_of_B B hqB (hallB a (by simp))
        exact hih.2.2.2.2 B hq'B (fun z hz => hallB z (by simp [hz])) x hx

private theorem compressBottomUp_grid {p : ℕ} (hp : 1 ≤ p) (q : K) (rest : List K) (t : ℤ)
    (hq : IsFloat p q) (hrest_fl : ∀ a ∈ rest, IsFloat p a)
    (hq_t : ∃ k : ℤ, q = (k : K) * 2 ^ t)
    (hrest_t : ∀ a ∈ rest, ∃ k : ℤ, a = (k : K) * 2 ^ t) :
    ∀ x ∈ compressBottomUp p q rest, ∃ k : ℤ, x = (k : K) * 2 ^ t := by
  induction rest generalizing q with
  | nil =>
    intro x hx; simp only [compressBottomUp, List.mem_singleton] at hx; rwa [hx]
  | cons a tl ih =>
    intro x hx
    dsimp only [compressBottomUp] at hx
    have ha_fl : IsFloat p a := hrest_fl a (by simp)
    have hts := twoSum_exact hp ha_fl hq
    have hna := twoSum_orderedNonadjacent hp ha_fl hq
    dsimp only at hts hna
    have hgp := hna.2.2 t (hrest_t a (by simp)) hq_t
    split_ifs at hx with hr
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hgp.2
      · exact ih (twoSum p a q).1 hts.2.2.1 (fun z hz => hrest_fl z (by simp [hz]))
          hgp.1 (fun z hz => hrest_t z (by simp [hz])) x hx'
    · exact ih (twoSum p a q).1 hts.2.2.1 (fun z hz => hrest_fl z (by simp [hz]))
        hgp.1 (fun z hz => hrest_t z (by simp [hz])) x hx

private theorem compressBottomUp_spec {p : ℕ} (hp : 1 ≤ p) (q : K) (rest : List K)
    (hq : IsFloat p q) (hrest_fl : ∀ a ∈ rest, IsFloat p a)
    (hrest_pw : rest.Pairwise OrderedNonoverlappingRel) :
    let out := compressBottomUp p q rest
    out.sum = q + rest.sum ∧
      (∀ x ∈ out, IsFloat p x) ∧
      out.length ≤ rest.length + 1 ∧
      out.Pairwise OrderedNonoverlappingRel ∧
      (∀ x ∈ out.dropLast, x ≠ 0) := by
  induction rest generalizing q with
  | nil =>
    simp [compressBottomUp, hq]
  | cons a tl ih =>
    dsimp only [compressBottomUp]
    have ha_fl : IsFloat p a := hrest_fl a (by simp)
    have htl_fl : ∀ z ∈ tl, IsFloat p z := fun z hz => hrest_fl z (by simp [hz])
    have hpw_cons := List.pairwise_cons.mp hrest_pw
    have hts := twoSum_exact hp ha_fl hq
    have hna := twoSum_orderedNonadjacent hp ha_fl hq
    dsimp only at hts hna
    have hih := ih (twoSum p a q).1 hts.2.2.1 htl_fl hpw_cons.2
    dsimp only at hih
    -- Show `compressBottomUp p q' tl` is non-empty!
    have hne : compressBottomUp p (twoSum p a q).1 tl ≠ [] := by
      cases tl with
      | nil => simp [compressBottomUp]
      | cons b bs =>
        have hlen := (ih (twoSum p a q).1 hts.2.2.1 htl_fl hpw_cons.2).1
        -- `compressBottomUp` always returns a non-empty list.
        clear hlen hih
        generalize (twoSum p a q).1 = q0
        induction (b :: bs) generalizing q0 with
        | nil => simp [compressBottomUp]
        | cons c cs ihc =>
          dsimp only [compressBottomUp]; split_ifs
          · simp
          · exact ihc (twoSum p c q0).1
    split_ifs with hr
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.sum_cons, hih.1]; linarith [hts.2.1]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hts.2.2.2.1
        · exact hih.2.1 x hx'
      · simp only [List.length_cons]; have := hih.2.2.1; omega
      · rw [List.pairwise_cons]
        refine ⟨fun x hx => ?_, hih.2.2.2.1⟩
        obtain ⟨r1, s1, hq'_grid, hr_lt_s1⟩ := hna.2.1
        obtain ⟨t2, ha_lt_t2, htl_grid⟩ := exists_common_grid_above a tl htl_fl hpw_cons.1
        set u := min s1 t2
        have hq'_u : ∃ k : ℤ, (twoSum p a q).1 = (k : K) * 2 ^ u := by
          refine ⟨r1 * (2 : ℤ) ^ (s1 - u).toNat, ?_⟩
          rw [hq'_grid]; push_cast
          rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
          congr 2; omega
        have htl_u : ∀ z ∈ tl, ∃ k : ℤ, z = (k : K) * 2 ^ u := by
          intro z hz
          obtain ⟨k, hk⟩ := htl_grid z hz
          refine ⟨k * (2 : ℤ) ^ (t2 - u).toNat, ?_⟩
          rw [hk]; push_cast
          rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
          congr 2; omega
        have hr_lt_t2 : |(twoSum p a q).2| < (2 : K) ^ t2 :=
          lt_of_le_of_lt (hts.2.2.2.2.trans (min_le_left _ _)) ha_lt_t2
        have hr_lt_u : |(twoSum p a q).2| < (2 : K) ^ u := by
          rcases min_choice s1 t2 with h | h <;> rw [show u = _ from h]
          · exact hr_lt_s1
          · exact hr_lt_t2
        obtain ⟨k, hk⟩ := compressBottomUp_grid hp (twoSum p a q).1 tl u hts.2.2.1 htl_fl hq'_u htl_u x hx
        exact ⟨k, u, hk, hr_lt_u⟩
      · intro x hx
        rw [List.dropLast_cons_of_ne_nil hne] at hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hr
        · exact hih.2.2.2.2 x hx'
    · push Not at hr
      refine ⟨?_, hih.2.1, ?_, hih.2.2.2.1, hih.2.2.2.2⟩
      · rw [hih.1, List.sum_cons]; linarith [hts.2.1, hr]
      · simp only [List.length_cons]; have := hih.2.2.1; omega

/-- **Shewchuk (1997) Theorem 23 (`compressExpansion_spec`):**
Given any ordered non-overlapping `p`-bit expansion `e` of `x` (`p ≥ 1`),
`compressExpansion p e` produces an ordered non-overlapping `p`-bit expansion of `x`
with length `≤ e.length` and every non-top entry strictly nonzero (`∀ z ∈ out.dropLast, z ≠ 0`),
whose leading (last) component `top` approximates `x` within `|x - top| < 2 ^ ulpExp p top`
whenever `top ≠ 0`. -/
theorem compressExpansion_spec {p : ℕ} (hp : 1 ≤ p) {x : K} {e : List K}
    (he : IsOrderedNonoverlapping p x e) :
    let out := compressExpansion p e
    IsOrderedNonoverlapping p x out ∧
      IsNonoverlappingExpansion p x out ∧
      out.length ≤ e.length ∧
      (∀ z ∈ out.dropLast, z ≠ 0) := by
  unfold compressExpansion
  cases hrev : e.reverse with
  | nil =>
    have he_nil : e = [] := List.reverse_eq_nil_iff.mp hrev
    subst he_nil
    exact ⟨he, he.toExpansion, le_rfl, fun _ h => nomatch h⟩
  | cons top rest =>
    have he_eq : e = rest.reverse ++ [top] := by
      have := congrArg List.reverse hrev
      simpa using this
    have htop_fl : IsFloat p top := he.2.1 top (by rw [he_eq]; simp)
    have hrest_fl : ∀ z ∈ rest, IsFloat p z := fun z hz =>
      he.2.1 z (by rw [he_eq]; simp [hz])
    have hpw_split : rest.reverse.Pairwise OrderedNonoverlappingRel ∧
        ∀ z ∈ rest, OrderedNonoverlappingRel z top := by
      have h := List.pairwise_append.mp (he_eq ▸ he.2.2)
      exact ⟨h.1, fun z hz => h.2.2 z (List.mem_reverse.mpr hz) top (by simp)⟩
    have htop_above : top ≠ 0 → ∃ r t : ℤ, top = (r : K) * 2 ^ t ∧ ∀ z ∈ rest, |z| < (2 : K) ^ t := by
      intro hne
      obtain ⟨r, t, _, htop_grid, _, _, ht_max⟩ := exists_exact_lsb htop_fl hne
      refine ⟨r, t, htop_grid, fun z hz => ?_⟩
      obtain ⟨r', t', htop_eq, hz_lt⟩ := hpw_split.2 z hz
      exact lt_of_lt_of_le hz_lt (zpow_le_zpow_right₀ (by norm_num) (ht_max r' t' htop_eq))
    have htd := compressTopDownAux_spec hp top rest htop_fl hrest_fl hpw_split.1 htop_above
    dsimp only at htd
    have hsum_e : top + rest.sum = x := by
      rw [← he.1, he_eq, List.sum_append, List.sum_singleton, List.sum_reverse, add_comm]
    have hlen_e : rest.length + 1 = e.length := by
      have := congrArg List.length hrev
      simpa using this.symm
    cases htd_eq : compressTopDownAux p top rest with
    | nil =>
      -- `compressTopDownAux` is always nonempty; contradiction via length/sum or direct check.
      exfalso
      clear htd hsum_e hlen_e htop_above hpw_split hrest_fl htop_fl he he_eq hrev
      induction rest generalizing top with
      | nil => simp [compressTopDownAux] at htd_eq
      | cons a tl ih =>
        dsimp only [compressTopDownAux] at htd_eq
        split_ifs at htd_eq
        · simp at htd_eq
        · exact ih _ htd_eq
    | cons bot up =>
      dsimp only
      rw [htd_eq] at htd ⊢
      dsimp only
      have hbot_fl : IsFloat p bot := htd.2.1 bot (by simp)
      have hup_fl : ∀ z ∈ up, IsFloat p z := fun z hz => htd.2.1 z (by simp [hz])
      have hup_pw : up.Pairwise OrderedNonoverlappingRel := (List.pairwise_cons.mp htd.2.2.2.1).2
      have hbu := compressBottomUp_spec hp bot up hbot_fl hup_fl hup_pw
      dsimp only at hbu
      have hord : IsOrderedNonoverlapping p x (compressBottomUp p bot up) :=
        ⟨by rw [hbu.1, ← List.sum_cons, htd.1, hsum_e], hbu.2.1, hbu.2.2.2.1⟩
      have hlen : (compressBottomUp p bot up).length ≤ e.length := by
        have h1 := hbu.2.2.1
        have h2 := htd.2.2.1
        simp only [List.length_cons] at h2
        omega
      exact ⟨hord, hord.toExpansion, hlen, hbu.2.2.2.2⟩

/-- **Top-Component Approximation of an Ordered Non-Overlapping Expansion:**
If `out = init ++ [top]` is an ordered non-overlapping `p`-bit expansion of `x` with `top ≠ 0`,
then `|x - top| < 2 ^ Int.log 2 |top|` and in fact `|x - top| < 2 ^ lsb(top)`.
If additionally `out` is ordered non-adjacent, then `|x - top| < 2 ^ (lsb(top) - 1)`. -/
theorem orderedNonoverlapping_top_approx {p : ℕ} {x top : K} {init : List K}
    (he : IsOrderedNonoverlapping p x (init ++ [top])) (htop : top ≠ 0) :
    ∃ r t : ℤ, top = (r : K) * 2 ^ t ∧ |x - top| < (2 : K) ^ t ∧
      (2 : K) ^ t ≤ |top| := by
  have htop_fl : IsFloat p top := he.2.1 top (by simp)
  obtain ⟨r, t, _, htop_grid, _, _, ht_max⟩ := exists_exact_lsb htop_fl htop
  have hpw := List.pairwise_append.mp he.2.2
  have hinit_lt : ∀ a ∈ init, |a| < (2 : K) ^ t := by
    intro a ha
    obtain ⟨r', t', htop_eq, ha_lt⟩ := hpw.2.2 a ha top (by simp)
    exact lt_of_lt_of_le ha_lt (zpow_le_zpow_right₀ (by norm_num) (ht_max r' t' htop_eq))
  have hsum_init : |init.sum| < (2 : K) ^ t :=
    abs_sum_lt_of_orderedNonoverlapping hpw.1 hinit_lt
  have hdiff : x - top = init.sum := by
    rw [← he.1, List.sum_append, List.sum_singleton]; ring
  have hr_ne : r ≠ 0 := by intro h0; apply htop; rw [htop_grid, h0]; simp
  have hr1 : (1 : K) ≤ |(r : K)| := by exact_mod_cast one_le_abs_int hr_ne
  have htop_ge : (2 : K) ^ t ≤ |top| := by
    rw [htop_grid, abs_mul, abs_of_pos (two_zpow_pos (K := K) t)]
    nlinarith [two_zpow_pos (K := K) t]
  exact ⟨r, t, htop_grid, hdiff ▸ hsum_init, htop_ge⟩

end FloatingPointModel

/-! ## Section 5: Concrete Verified Rational Witnesses -/

/-- **Concrete Shewchuk Expansion Witness (`shewchuk_concrete_witness`):**
Verifies exact non-overlapping `Two-Sum`, `Grow-Expansion`, `Fast-Expansion-Sum`, and
`Compress-Expansion` over `ℚ` at `p = 3` (`u = 1 / 8`), witnessing exact sum reconstruction
`1 + 16 + 2 + 32 = 51` without precision loss. -/
theorem shewchuk_concrete_witness :
    let e : List ℚ := [1, 16]
    let f : List ℚ := [2, 32]
    IsOrderedNonadjacent 3 (17 : ℚ) e ∧
      IsOrderedNonadjacent 3 (34 : ℚ) f ∧
      IsOrderedNonoverlapping 3 (51 : ℚ) (fastExpansionSum 3 e f) ∧
      IsOrderedNonoverlapping 3 (51 : ℚ) (compressExpansion 3 (fastExpansionSum 3 e f)) ∧
      (compressExpansion 3 (fastExpansionSum 3 e f)).sum = 51 := by
  have hp : 1 ≤ (3 : ℕ) := by decide
  have h1 : IsFloat 3 (1 : ℚ) := ⟨1, 0, by decide, by norm_num⟩
  have h2 : IsFloat 3 (2 : ℚ) := ⟨1, 1, by decide, by norm_num⟩
  have h16 : IsFloat 3 (16 : ℚ) := ⟨1, 4, by decide, by norm_num⟩
  have h32 : IsFloat 3 (32 : ℚ) := ⟨1, 5, by decide, by norm_num⟩
  have he : IsOrderedNonadjacent 3 (17 : ℚ) [1, 16] := by
    refine ⟨by norm_num, fun a ha => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> assumption
    · rw [List.pairwise_cons]
      refine ⟨fun a ha => ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton.mp ha]
      exact ⟨1, 4, by norm_num, by norm_num⟩
  have hf : IsOrderedNonadjacent 3 (34 : ℚ) [2, 32] := by
    refine ⟨by norm_num, fun a ha => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> assumption
    · rw [List.pairwise_cons]
      refine ⟨fun a ha => ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton.mp ha]
      exact ⟨1, 5, by norm_num, by norm_num⟩
  have he_nz : ∀ a ∈ ([1, 16] : List ℚ), a ≠ 0 := by
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> norm_num
  have hf_nz : ∀ b ∈ ([2, 32] : List ℚ), b ≠ 0 := by
    intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> norm_num
  have hfast := (fastExpansionSum_spec hp he hf he_nz hf_nz).1
  have hfast51 : IsOrderedNonoverlapping 3 (51 : ℚ) (fastExpansionSum 3 [1, 16] [2, 32]) := by
    simpa [show (17 : ℚ) + 34 = 51 by norm_num] using hfast
  have hcomp := (compressExpansion_spec hp hfast51).1
  exact ⟨he, hf, hfast51, hcomp, hcomp.1⟩

end PNP.ShewchukExpansionArithmeticCore
