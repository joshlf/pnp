/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Sergeev12FormulaEncoderCore

/-!
# Sergeev (2012) `§4.1`: `ℚ`-Only Dyadic Root Certificates & Weighted CSA Construction

Implements the `ℚ`-only (zero-`Mathlib`, zero-`Real`) formal infrastructure for Igor S. Sergeev,
*Upper bounds for the formula size of the majority function* (`arXiv:1208.3874`, 2012; *Russian Math.*
2014):

1. Core `ℚ` (`Rat`) order, algebra, and power/division lemmas over Lean `Init` only.
2. Pure-`Nat`-kernel-friendly `60`-bit dyadic interval arithmetic (`Fp`) with `ofFracUp`/`ofFracDown`,
   `addUp`/`addDown`, `mulUp`/`mulDown`, and fuel-safe `powUp`/`powDown` + exact soundness against
   `Fp.toRat : ℚ`.
3. `Part A`: All 5 exact `ℚ` root-bound certificates (`59/180`, `130/591`, `54/245`, `61/136`,
   `61/233`) and the `[Sergeev12-E2]` refutation of the misprinted `Eq. (2)` bounds at `α = 2.906`
   for both `p = 59/180` and `p = 1/3`.
-/

namespace PNP.Sergeev12WeightedCSAConstructionCore

open PNP.FMP82FullBasisFormulaCore
open PNP.Sergeev12FormulaEncoderCore

/-! ## Section 1: Elementary `ℚ` (`Rat`) & `Nat` Division Lemmas -/

/-- Addition preserves `≤` on `ℚ`. -/
theorem rat_add_le_add {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr hab) (Rat.add_le_add_left.mpr hcd)

/-- Left addition preserves `≤` on `ℚ`. -/
theorem rat_add_le_add_left (c : Rat) {a b : Rat} (h : a ≤ b) : c + a ≤ c + b :=
  Rat.add_le_add_left.mpr h

/-- Right addition preserves `≤` on `ℚ`. -/
theorem rat_add_le_add_right {a b : Rat} (c : Rat) (h : a ≤ b) : a + c ≤ b + c :=
  Rat.add_le_add_right.mpr h

/-- Left addition preserves `<` on `ℚ`. -/
theorem rat_add_lt_add_left (c : Rat) {a b : Rat} (h : a < b) : c + a < c + b :=
  Rat.add_lt_add_left.mpr h

/-- Right addition preserves `<` on `ℚ`. -/
theorem rat_add_lt_add_right {a b : Rat} (c : Rat) (h : a < b) : a + c < b + c :=
  Rat.add_lt_add_right.mpr h

/-- Transitivity combining `<` and `≤` on `ℚ`. -/
theorem rat_lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [Rat.lt_iff_sub_pos] at hab ⊢
  rw [Rat.le_iff_sub_nonneg] at hbc
  have heq : c - a = (c - b) + (b - a) := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc,
        ← Rat.add_assoc (-b) b (-a), Rat.neg_add_cancel, Rat.zero_add]
  rw [heq]
  have h0le : b - a ≤ (c - b) + (b - a) := by
    simpa [Rat.zero_add] using rat_add_le_add_right (b - a) hbc
  exact Classical.byContradiction fun hnot =>
    (Rat.not_le.mpr hab) (Rat.le_trans h0le (Rat.not_lt.mp hnot))

/-- Transitivity combining `≤` and `<` on `ℚ`. -/
theorem rat_lt_of_le_of_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [Rat.lt_iff_sub_pos] at hbc ⊢
  rw [Rat.le_iff_sub_nonneg] at hab
  have heq : c - a = (c - b) + (b - a) := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc,
        ← Rat.add_assoc (-b) b (-a), Rat.neg_add_cancel, Rat.zero_add]
  rw [heq]
  have h0le : c - b ≤ (c - b) + (b - a) := by
    simpa [Rat.add_zero] using rat_add_le_add_left (c - b) hab
  exact Classical.byContradiction fun hnot =>
    (Rat.not_le.mpr hbc) (Rat.le_trans h0le (Rat.not_lt.mp hnot))

/-- Strict transitivity on `ℚ`. -/
theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c :=
  rat_lt_of_lt_of_le hab (Rat.le_of_lt hbc)

/-- Addition of a positive and a nonneg rational is positive. -/
theorem rat_add_pos_of_pos_of_nonneg {a b : Rat} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b :=
  rat_lt_of_lt_of_le ha (by simpa [Rat.add_zero] using rat_add_le_add_left a hb)

/-- Addition of two positive rationals is positive. -/
theorem rat_add_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a + b :=
  rat_add_pos_of_pos_of_nonneg ha (Rat.le_of_lt hb)

/-- Strict addition monotonicity `<` + `≤` on `ℚ`. -/
theorem rat_add_lt_add_of_lt_of_le {a b c d : Rat} (hab : a < b) (hcd : c ≤ d) :
    a + c < b + d :=
  rat_lt_of_lt_of_le (rat_add_lt_add_right c hab) (rat_add_le_add_left b hcd)

/-- Cancel common nonzero right factor in `ℚ` equality. -/
theorem rat_eq_of_mul_eq_right {a b c : Rat} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 := congrArg (· * c⁻¹) h
  rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel c hc, Rat.mul_one, Rat.mul_one] at h1
  exact h1

/-- Product of two nonzero rationals is nonzero. -/
theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have h1 := congrArg (· * b⁻¹) h
  rw [Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one, Rat.zero_mul] at h1
  exact ha h1

/-- Reciprocal of a nonzero rational is nonzero. -/
theorem rat_inv_ne_zero {a : Rat} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h
  have h1 := congrArg (a * ·) h
  rw [Rat.mul_inv_cancel a ha, Rat.mul_zero] at h1
  exact (by decide : (1 : Rat) ≠ 0) h1

/-- Inverse of a positive rational is positive. -/
theorem rat_inv_pos {a : Rat} (ha : 0 < a) : 0 < a⁻¹ :=
  Classical.byContradiction fun hnot => by
    have hle : a⁻¹ ≤ 0 := Rat.not_lt.mp hnot
    have hne : a ≠ 0 := fun h0 => by subst h0; exact Rat.lt_irrefl ha
    have hmul : a * a⁻¹ ≤ a * 0 := Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt ha)
    rw [Rat.mul_inv_cancel a hne, Rat.mul_zero] at hmul
    exact (by decide : ¬ ((1 : Rat) ≤ 0)) hmul

/-- Inverse of a positive rational is nonnegative. -/
theorem rat_inv_nonneg_of_pos {a : Rat} (ha : 0 < a) : 0 ≤ a⁻¹ :=
  Rat.le_of_lt (rat_inv_pos ha)

/-- Multiplicative inverse distributes in reverse order for nonzero rationals. -/
theorem rat_mul_inv {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  have hab : a * b ≠ 0 := rat_mul_ne_zero ha hb
  apply rat_eq_of_mul_eq_right hab
  rw [Rat.mul_comm ((a * b)⁻¹) (a * b), Rat.mul_inv_cancel _ hab]
  have heq : (b⁻¹ * a⁻¹) * (a * b) = 1 := by
    rw [Rat.mul_assoc b⁻¹ a⁻¹, ← Rat.mul_assoc a⁻¹ a b, Rat.mul_comm a⁻¹ a,
        Rat.mul_inv_cancel a ha, Rat.one_mul, Rat.mul_comm b⁻¹ b, Rat.mul_inv_cancel b hb]
  exact heq.symm

/-- Division of a nonneg rational by a positive rational is nonneg. -/
theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (rat_inv_nonneg_of_pos hb)

/-- Division of a positive rational by a positive rational is positive. -/
theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (rat_inv_pos hb)

/-- Dividing by `c > 0` preserves `≤`. -/
theorem rat_div_le_div_of_pos {a b c : Rat} (hab : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right hab (rat_inv_nonneg_of_pos hc)

/-- `a ≤ b / c` iff `a * c ≤ b` when `0 < c`. -/
theorem rat_le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hne : c ≠ 0 := fun h0 => by subst h0; exact Rat.lt_irrefl hc
  constructor
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)
    rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm c⁻¹ c, Rat.mul_inv_cancel c hne, Rat.mul_one] at h1
    exact h1
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (rat_inv_pos hc))
    rw [Rat.mul_assoc, Rat.mul_inv_cancel c hne, Rat.mul_one, ← Rat.div_def] at h1
    exact h1

/-- `a / c ≤ b` iff `a ≤ b * c` when `0 < c`. -/
theorem rat_div_le_iff {a b c : Rat} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hne : c ≠ 0 := fun h0 => by subst h0; exact Rat.lt_irrefl hc
  constructor
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)
    rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm c⁻¹ c, Rat.mul_inv_cancel c hne, Rat.mul_one] at h1
    exact h1
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (rat_inv_pos hc))
    rw [Rat.mul_assoc, Rat.mul_inv_cancel c hne, Rat.mul_one, ← Rat.div_def] at h1
    exact h1

/-- `a ^ (m + n) = a ^ m * a ^ n` on `ℚ`. -/
theorem rat_pow_add (a : Rat) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp [Rat.pow_zero, Rat.mul_one]
  | succ n ih =>
    rw [Nat.add_succ, Rat.pow_succ, ih, Rat.pow_succ, Rat.mul_assoc]

/-- `a ^ (m * n) = (a ^ m) ^ n` on `ℚ`. -/
theorem rat_pow_mul (a : Rat) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih =>
    rw [Nat.mul_succ, rat_pow_add, ih, Rat.pow_succ]

/-- `(a * b) ^ n = a ^ n * b ^ n` on `ℚ`. -/
theorem rat_mul_pow (a b : Rat) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]
    calc
      a ^ n * b ^ n * (a * b) = a ^ n * (b ^ n * a) * b := by simp only [Rat.mul_assoc]
      _ = a ^ n * (a * b ^ n) * b := by rw [Rat.mul_comm (b ^ n) a]
      _ = (a ^ n * a) * (b ^ n * b) := by simp only [Rat.mul_assoc]

/-- `0 ≤ a` implies `a ≤ b → a ^ n ≤ b ^ n` on `ℚ`. -/
theorem rat_pow_le_pow_left {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  have hb : 0 ≤ b := Rat.le_trans ha hab
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    have h1 := Rat.mul_le_mul_of_nonneg_right ih ha
    have h2 := Rat.mul_le_mul_of_nonneg_left hab (@Rat.pow_nonneg b n hb)
    exact Rat.le_trans h1 h2

/-- `1 ≤ a` and `m ≤ n` implies `a ^ m ≤ a ^ n` on `ℚ`. -/
theorem rat_pow_le_pow_right {a : Rat} (ha : 1 ≤ a) {m n : Nat} (hmn : m ≤ n) : a ^ m ≤ a ^ n := by
  have ha0 : 0 ≤ a := Rat.le_trans (by decide : (0 : Rat) ≤ 1) ha
  have h1 : ∀ k : Nat, a ^ m ≤ a ^ (m + k) := by
    intro k; induction k with
    | zero => exact Rat.le_refl
    | succ k ih =>
      rw [Nat.add_succ, Rat.pow_succ]
      have hm0 : 0 ≤ a ^ (m + k) := @Rat.pow_nonneg a (m + k) ha0
      have hmul : a ^ (m + k) * 1 ≤ a ^ (m + k) * a := Rat.mul_le_mul_of_nonneg_left ha hm0
      rw [Rat.mul_one] at hmul
      exact Rat.le_trans ih hmul
  have heq : m + (n - m) = n := Nat.add_sub_cancel' hmn
  rw [← heq]; exact h1 (n - m)

/-- Integer power shift on nonzero `ℚ`: `a ≠ 0 → a ^ (x + y) = a ^ x * a ^ y` for `x y : Int`. -/
theorem rat_zpow_add {a : Rat} (ha : a ≠ 0) (x y : Int) : a ^ (x + y) = a ^ x * a ^ y := by
  have hpow_ne : ∀ n : Nat, a ^ n ≠ 0 := by
    intro n; induction n with
    | zero => simp [Rat.pow_zero]
    | succ n ih => rw [Rat.pow_succ]; exact rat_mul_ne_zero ih ha
  have hinv_cancel : ∀ n : Nat, a ^ n * (a ^ n)⁻¹ = 1 :=
    fun n => Rat.mul_inv_cancel _ (hpow_ne n)
  have hzpow_sub_nat : ∀ m n : Nat, a ^ ((m : Int) - (n : Int)) = a ^ m * (a ^ n)⁻¹ := by
    intro m n
    by_cases hmn : n ≤ m
    · have hk : (m : Int) - (n : Int) = ((m - n : Nat) : Int) := by omega
      rw [hk, Rat.zpow_natCast]
      have heq : m = (m - n) + n := (Nat.sub_add_cancel hmn).symm
      have hrm : a ^ m = a ^ (m - n) * a ^ n := by rw [← rat_pow_add, ← heq]
      rw [hrm, Rat.mul_assoc, hinv_cancel, Rat.mul_one]
    · have hm_lt : m < n := Nat.lt_of_not_le hmn
      have hk : (m : Int) - (n : Int) = -((n - m : Nat) : Int) := by omega
      rw [hk, Rat.zpow_neg, Rat.zpow_natCast]
      have heq : n = m + (n - m) := (Nat.add_sub_cancel' (Nat.le_of_lt hm_lt)).symm
      have hrn : a ^ n = a ^ m * a ^ (n - m) := by rw [← rat_pow_add, ← heq]
      apply rat_eq_of_mul_eq_right (hpow_ne n)
      calc
        (a ^ (n - m))⁻¹ * a ^ n
            = (a ^ (n - m))⁻¹ * (a ^ m * a ^ (n - m)) := by rw [hrn]
        _ = (a ^ (n - m))⁻¹ * (a ^ (n - m) * a ^ m) := by rw [Rat.mul_comm (a ^ m)]
        _ = ((a ^ (n - m))⁻¹ * a ^ (n - m)) * a ^ m := by rw [← Rat.mul_assoc]
        _ = 1 * a ^ m := by rw [Rat.mul_comm ((a ^ (n - m))⁻¹), hinv_cancel]
        _ = a ^ m := Rat.one_mul _
        _ = a ^ m * 1 := (Rat.mul_one _).symm
        _ = a ^ m * (a ^ n * (a ^ n)⁻¹) := by rw [hinv_cancel]
        _ = a ^ m * ((a ^ n)⁻¹ * a ^ n) := by rw [Rat.mul_comm (a ^ n) ((a ^ n)⁻¹)]
        _ = a ^ m * (a ^ n)⁻¹ * a ^ n := by rw [Rat.mul_assoc]
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      have hx : Int.ofNat m = (m : Int) := rfl
      have hy : Int.ofNat n = (n : Int) := rfl
      rw [hx, hy, ← Int.natCast_add, Rat.zpow_natCast, Rat.zpow_natCast, Rat.zpow_natCast]
      exact rat_pow_add a m n
    | negSucc n =>
      have hx : Int.ofNat m = (m : Int) := rfl
      have hy : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
      rw [hx, hy, ← Int.sub_eq_add_neg, hzpow_sub_nat, Rat.zpow_natCast, Rat.zpow_neg,
          Rat.zpow_natCast]
  | negSucc m =>
    cases y with
    | ofNat n =>
      have hx : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
      have hy : Int.ofNat n = (n : Int) := rfl
      rw [hx, hy, Int.add_comm, ← Int.sub_eq_add_neg, hzpow_sub_nat, Rat.zpow_natCast,
          Rat.zpow_neg, Rat.zpow_natCast, Rat.mul_comm]
    | negSucc n =>
      have hx : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
      have hy : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
      rw [hx, hy, ← Int.neg_add, Rat.zpow_neg, Rat.zpow_neg, Rat.zpow_neg, ← Int.natCast_add,
          Rat.zpow_natCast, Rat.zpow_natCast, Rat.zpow_natCast, rat_pow_add,
          rat_mul_inv (hpow_ne _) (hpow_ne _), Rat.mul_comm]

/-- Cast `((a : Nat) : Rat)` respects `<`. -/
theorem rat_natCast_lt_natCast {a b : Nat} : (a : Rat) < (b : Rat) ↔ a < b := by
  constructor
  · intro h
    exact Classical.byContradiction fun hnot =>
      (Rat.not_le.mpr h) (Rat.natCast_le_natCast.mpr (Nat.le_of_not_lt hnot))
  · intro h
    exact Rat.not_le.mp (fun hle => (Nat.not_le.mpr h) (Rat.natCast_le_natCast.mp hle))

/-- `(2 : Rat) ^ n = ((2 ^ n : Nat) : Rat)`. -/
theorem rat_two_pow_natCast (n : Nat) : ((2 : Rat) ^ n) = ((2 ^ n : Nat) : Rat) := by
  have h2 : (2 : Rat) = ((2 : Nat) : Rat) := rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Rat.pow_succ, ih, Nat.pow_succ, Rat.natCast_mul, h2]

/-- Algebraic fraction equality `a/b = c/d` from `a*d = c*b` for positive `b, d : Nat`. -/
theorem rat_frac_eq_of_nat {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d = c * b) :
    ((a : Rat) / (b : Rat)) = ((c : Rat) / (d : Rat)) := by
  have hb_ne : (b : Rat) ≠ 0 := by
    intro h0; have hm := rat_natCast_lt_natCast.mpr hb; rw [h0] at hm; exact Rat.lt_irrefl hm
  have hd_ne : (d : Rat) ≠ 0 := by
    intro h0; have hm := rat_natCast_lt_natCast.mpr hd; rw [h0] at hm; exact Rat.lt_irrefl hm
  apply rat_eq_of_mul_eq_right hd_ne
  apply rat_eq_of_mul_eq_right hb_ne
  have hL : ((a : Rat) / (b : Rat)) * (d : Rat) * (b : Rat) = ((a * d : Nat) : Rat) := by
    calc
      ((a : Rat) / (b : Rat)) * (d : Rat) * (b : Rat)
          = (a : Rat) * (b : Rat)⁻¹ * ((b : Rat) * (d : Rat)) := by
            rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm (d : Rat) (b : Rat)]
      _ = (a : Rat) * ((b : Rat)⁻¹ * ((b : Rat) * (d : Rat))) := by
            rw [Rat.mul_assoc (a : Rat)]
      _ = (a : Rat) * (((b : Rat)⁻¹ * (b : Rat)) * (d : Rat)) := by
            rw [← Rat.mul_assoc ((b : Rat)⁻¹) (b : Rat) (d : Rat)]
      _ = (a : Rat) * (1 * (d : Rat)) := by
            rw [Rat.mul_comm (b : Rat)⁻¹ (b : Rat), Rat.mul_inv_cancel _ hb_ne]
      _ = ((a * d : Nat) : Rat) := by rw [Rat.one_mul, Rat.natCast_mul]
  have hR : ((c : Rat) / (d : Rat)) * (d : Rat) * (b : Rat) = ((c * b : Nat) : Rat) := by
    calc
      ((c : Rat) / (d : Rat)) * (d : Rat) * (b : Rat)
          = (c : Rat) * ((d : Rat)⁻¹ * (d : Rat)) * (b : Rat) := by
            rw [Rat.div_def, Rat.mul_assoc (c : Rat)]
      _ = (c : Rat) * 1 * (b : Rat) := by
            rw [Rat.mul_comm (d : Rat)⁻¹ (d : Rat), Rat.mul_inv_cancel _ hd_ne]
      _ = ((c * b : Nat) : Rat) := by rw [Rat.mul_one, Rat.natCast_mul]
  rw [hL, hR]
  exact congrArg Nat.cast h

/-- Algebraic fraction addition `a/b + c/d = (a*d + c*b)/(b*d)` for positive `b, d : Nat`. -/
theorem rat_frac_add {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) :
    (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) =
      ((a * d + c * b : Nat) : Rat) / ((b * d : Nat) : Rat) := by
  have hb_ne : (b : Rat) ≠ 0 := by
    intro h; have h0 := rat_natCast_lt_natCast.mpr hb; rw [h] at h0; exact Rat.lt_irrefl h0
  have hd_ne : (d : Rat) ≠ 0 := by
    intro h; have h0 := rat_natCast_lt_natCast.mpr hd; rw [h] at h0; exact Rat.lt_irrefl h0
  have hbd_ne : ((b * d : Nat) : Rat) ≠ 0 := by
    rw [Rat.natCast_mul]; exact rat_mul_ne_zero hb_ne hd_ne
  apply rat_eq_of_mul_eq_right hbd_ne
  have hR : (((a * d + c * b : Nat) : Rat) / ((b * d : Nat) : Rat)) * ((b * d : Nat) : Rat) =
      ((a * d + c * b : Nat) : Rat) := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm (((b * d : Nat) : Rat)⁻¹),
        Rat.mul_inv_cancel _ hbd_ne, Rat.mul_one]
  rw [hR, Rat.natCast_mul, Rat.add_mul, Rat.div_def, Rat.div_def]
  have hL1 : (a : Rat) * (b : Rat)⁻¹ * ((b : Rat) * (d : Rat)) = (a : Rat) * (d : Rat) := by
    rw [← Rat.mul_assoc ((a : Rat) * (b : Rat)⁻¹), Rat.mul_assoc (a : Rat),
        Rat.mul_comm (b : Rat)⁻¹ (b : Rat), Rat.mul_inv_cancel _ hb_ne, Rat.mul_one]
  have hL2 : (c : Rat) * (d : Rat)⁻¹ * ((b : Rat) * (d : Rat)) = (c : Rat) * (b : Rat) := by
    rw [Rat.mul_comm (b : Rat) (d : Rat), ← Rat.mul_assoc ((c : Rat) * (d : Rat)⁻¹),
        Rat.mul_assoc (c : Rat), Rat.mul_comm (d : Rat)⁻¹ (d : Rat), Rat.mul_inv_cancel _ hd_ne,
        Rat.mul_one]
  rw [hL1, hL2, ← Rat.natCast_mul, ← Rat.natCast_mul, ← Rat.natCast_add]

/-- Algebraic fraction multiplication `(a/b) * (c/d) = (a*c)/(b*d)`. -/
theorem rat_frac_mul {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) :
    ((a : Rat) / (b : Rat)) * ((c : Rat) / (d : Rat)) =
      ((a * c : Nat) : Rat) / ((b * d : Nat) : Rat) := by
  have hb_ne : (b : Rat) ≠ 0 := by
    intro h; have h0 := rat_natCast_lt_natCast.mpr hb; rw [h] at h0; exact Rat.lt_irrefl h0
  have hd_ne : (d : Rat) ≠ 0 := by
    intro h; have h0 := rat_natCast_lt_natCast.mpr hd; rw [h] at h0; exact Rat.lt_irrefl h0
  simp only [Rat.div_def, Rat.natCast_mul, rat_mul_inv hb_ne hd_ne]
  simp only [Rat.mul_assoc]
  congr 1
  rw [← Rat.mul_assoc (b : Rat)⁻¹, Rat.mul_comm (b : Rat)⁻¹ (c : Rat),
      Rat.mul_assoc (c : Rat), Rat.mul_comm (b : Rat)⁻¹ (d : Rat)⁻¹]

/-- Rational inverse of one equals one. -/
private theorem rat_inv_one : (1 : Rat)⁻¹ = 1 := by
  have h : (1 : Rat) * 1⁻¹ = 1 := Rat.mul_inv_cancel 1 (by decide)
  rwa [Rat.one_mul] at h

/-- Algebraic fraction power `((a/b) ^ k) = (a^k) / (b^k)`. -/
theorem rat_frac_pow {a b : Nat} (hb : 0 < b) (k : Nat) :
    ((a : Rat) / (b : Rat)) ^ k = ((a ^ k : Nat) : Rat) / ((b ^ k : Nat) : Rat) := by
  induction k with
  | zero =>
    have h1c : ((1 : Nat) : Rat) = 1 := rfl
    rw [Rat.pow_zero, Nat.pow_zero a, Nat.pow_zero b, Rat.div_def, h1c, rat_inv_one, Rat.mul_one]
  | succ k ih =>
    rw [Rat.pow_succ, ih, rat_frac_mul (Nat.pow_pos hb) hb, ← Nat.pow_succ, ← Nat.pow_succ]

/-- Algebraic fraction reciprocal `(c : Rat) / ((a : Rat) / (b : Rat)) = (c * b) / a` when `0 < a, b`. -/
theorem rat_div_frac {c a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    (c : Rat) / ((a : Rat) / (b : Rat)) = ((c * b : Nat) : Rat) / (a : Rat) := by
  have ha_ne : (a : Rat) ≠ 0 := by
    intro h; have h0 := rat_natCast_lt_natCast.mpr ha; rw [h] at h0; exact Rat.lt_irrefl h0
  have hb_ne : (b : Rat) ≠ 0 := by
    intro h; have h0 := rat_natCast_lt_natCast.mpr hb; rw [h] at h0; exact Rat.lt_irrefl h0
  rw [Rat.div_def, Rat.div_def, rat_mul_inv ha_ne (rat_inv_ne_zero hb_ne), Rat.inv_inv,
      ← Rat.mul_assoc, Rat.natCast_mul, ← Rat.div_def]

/-- Ceiling integer division bound: `0 < d → a ≤ d * ((a + d - 1) / d)`. -/
theorem nat_le_mul_ceil_div (a d : Nat) (hd : 0 < d) : a ≤ d * ((a + d - 1) / d) := by
  have hdiv := Nat.div_add_mod (a + d - 1) d
  have hmod : (a + d - 1) % d < d := Nat.mod_lt (a + d - 1) hd
  omega

/-- Floor integer division bound: `(a / d) * d ≤ a`. -/
theorem nat_floor_div_mul_le (a d : Nat) : (a / d) * d ≤ a := by
  rw [Nat.mul_comm]
  exact Nat.mul_div_le a d

/-- Rational floor-by-power inequality for `lam = num / den`. -/
theorem nat_div_pow_bounds (G num den L : Nat) (_hden : 0 < den) (hnum : 0 < num) :
    let g := (G * den ^ L) / num ^ L
    let qInv : Rat := (den : Rat) / (num : Rat)
    (g : Rat) ≤ (G : Rat) * qInv ^ L ∧ (G : Rat) * qInv ^ L < (g : Rat) + 1 := by
  intro g qInv
  have hp_num : 0 < num ^ L := Nat.pow_pos hnum
  have hp_r : (0 : Rat) < ((num ^ L : Nat) : Rat) := rat_natCast_lt_natCast.mpr hp_num
  have hqpow : qInv ^ L = ((den ^ L : Nat) : Rat) / ((num ^ L : Nat) : Rat) :=
    rat_frac_pow hnum L
  have hr_eq : (G : Rat) * qInv ^ L =
      ((G * den ^ L : Nat) : Rat) / ((num ^ L : Nat) : Rat) := by
    rw [hqpow, Rat.div_def, ← Rat.mul_assoc, Rat.natCast_mul, Rat.div_def]
  rw [hr_eq]
  constructor
  · rw [rat_le_div_iff hp_r]
    have h1 : g * num ^ L ≤ G * den ^ L := nat_floor_div_mul_le (G * den ^ L) (num ^ L)
    have h2 : ((g * num ^ L : Nat) : Rat) ≤ ((G * den ^ L : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr h1
    simpa [Rat.natCast_mul] using h2
  · have hlt : G * den ^ L < (g + 1) * num ^ L :=
      (Nat.div_lt_iff_lt_mul hp_num).mp (Nat.lt_succ_self g)
    have hlt_r : ((G * den ^ L : Nat) : Rat) < (((g + 1) * num ^ L : Nat) : Rat) :=
      rat_natCast_lt_natCast.mpr hlt
    rw [Rat.lt_iff_sub_pos]
    have hp_inv : 0 < (((num ^ L : Nat) : Rat)⁻¹) := rat_inv_pos hp_r
    have hsub : 0 < (((g + 1 : Nat) : Rat) * ((num ^ L : Nat) : Rat)) -
        ((G * den ^ L : Nat) : Rat) := by
      rw [← Rat.lt_iff_sub_pos]
      simpa [Rat.natCast_mul, Rat.natCast_add] using hlt_r
    have hmul : 0 < ((((g + 1 : Nat) : Rat) * ((num ^ L : Nat) : Rat)) -
        ((G * den ^ L : Nat) : Rat)) * (((num ^ L : Nat) : Rat)⁻¹) :=
      Rat.mul_pos hsub hp_inv
    have hne : ((num ^ L : Nat) : Rat) ≠ 0 :=
      fun h => by rw [h] at hp_r; exact Rat.lt_irrefl hp_r
    have hneg_mul : ∀ x y : Rat, -(x * y) = -x * y := by
      intro x y
      have hsum : (x * y) + (-x * y) = 0 := by
        rw [← Rat.add_mul, Rat.add_neg_cancel, Rat.zero_mul]
      rw [← Rat.add_zero (-(x * y)), ← hsum, ← Rat.add_assoc, Rat.add_comm (-(x * y)),
          Rat.add_neg_cancel, Rat.zero_add]
    have heq : (((g + 1 : Nat) : Rat) * ((num ^ L : Nat) : Rat) - ((G * den ^ L : Nat) : Rat)) *
        ((num ^ L : Nat) : Rat)⁻¹ =
        ((g : Rat) + 1) - ((G * den ^ L : Nat) : Rat) / ((num ^ L : Nat) : Rat) := by
      rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one,
          ← hneg_mul, ← Rat.div_def, ← Rat.sub_eq_add_neg, Rat.natCast_add]
      rfl
    rwa [heq] at hmul

/-! ## Section 2: `60`-Bit Normalized Dyadic Interval Arithmetic (`Fp`) -/

/-- Precision bit-width `B = 60` for normalized dyadic rational intervals. -/
def fpBits : Nat := 60

/-- Dyadic rational `m * 2^e` with `Nat` mantissa `m` and `Int` exponent `e`. -/
structure Fp where
  -- Nonnegative significand mantissa.
  m : Nat
  -- Base-2 exponent shift.
  e : Int
  deriving DecidableEq, Repr

/-- Exact rational value `m * 2^e : ℚ` denoted by an `Fp`. -/
def Fp.toRat (x : Fp) : Rat :=
  (x.m : Rat) * (2 : Rat) ^ x.e

/-- `Fp.toRat` is always nonnegative. -/
theorem Fp.toRat_nonneg (x : Fp) : 0 ≤ x.toRat :=
  Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le x.m))
    (Rat.zpow_nonneg (by decide : (0 : Rat) ≤ 2))

/-- Single upward normalization step dividing `m` by `2^p` with ceiling when `m ≥ 2^(60+p)`. -/
def normUpStep (p : Nat) (x : Fp) : Fp :=
  if x.m ≥ 2 ^ (fpBits + p) then
    let d := 2 ^ p
    ⟨(x.m + d - 1) / d, x.e + (p : Int)⟩
  else x

/-- `normUpStep` never decreases `toRat`. -/
theorem toRat_le_normUpStep (p : Nat) (x : Fp) : x.toRat ≤ (normUpStep p x).toRat := by
  unfold normUpStep
  split
  · simp only [Fp.toRat]
    have hd_pos : 0 < 2 ^ p := Nat.two_pow_pos p
    have hle : x.m ≤ 2 ^ p * ((x.m + 2 ^ p - 1) / 2 ^ p) :=
      nat_le_mul_ceil_div x.m (2 ^ p) hd_pos
    have hle_r : (x.m : Rat) ≤
        ((2 ^ p : Nat) : Rat) * (((x.m + 2 ^ p - 1) / 2 ^ p : Nat) : Rat) := by
      have hr := Rat.natCast_le_natCast.mpr hle
      simpa [Rat.natCast_mul] using hr
    have he2 : (2 : Rat) ^ (x.e + (p : Int)) = (2 : Rat) ^ x.e * ((2 ^ p : Nat) : Rat) := by
      rw [rat_zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_natCast, rat_two_pow_natCast]
    rw [he2]
    have hz0 : 0 ≤ (2 : Rat) ^ x.e := Rat.zpow_nonneg (by decide : (0 : Rat) ≤ 2)
    have hmul := Rat.mul_le_mul_of_nonneg_right hle_r hz0
    rw [Rat.mul_comm ((2 ^ p : Nat) : Rat), Rat.mul_assoc,
        Rat.mul_comm ((2 ^ p : Nat) : Rat) ((2 : Rat) ^ x.e)] at hmul
    exact hmul
  · exact Rat.le_refl

/-- Upward normalization across `[64, 32, 16, 8, 4, 2, 1]`. -/
def normUp (x : Fp) : Fp :=
  if x.m == 0 then ⟨0, 0⟩
  else
    [64, 32, 16, 8, 4, 2, 1].foldl (fun acc p => normUpStep p acc) x

/-- `normUp` preserves lower bound `x.toRat ≤ (normUp x).toRat`. -/
theorem toRat_le_normUp (x : Fp) : x.toRat ≤ (normUp x).toRat := by
  unfold normUp
  cases hzero : (x.m == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil]
    exact Rat.le_trans (toRat_le_normUpStep 64 x)
      (Rat.le_trans (toRat_le_normUpStep 32 _)
      (Rat.le_trans (toRat_le_normUpStep 16 _)
      (Rat.le_trans (toRat_le_normUpStep 8 _)
      (Rat.le_trans (toRat_le_normUpStep 4 _)
      (Rat.le_trans (toRat_le_normUpStep 2 _)
      (toRat_le_normUpStep 1 _))))))
  · have hm : x.m = 0 := by simpa using hzero
    simp [Fp.toRat, hm]

/-- Single downward normalization step dividing `m` by `2^p` with floor when `m ≥ 2^(60+p)`. -/
def normDownStep (p : Nat) (x : Fp) : Fp :=
  if x.m ≥ 2 ^ (fpBits + p) then
    ⟨x.m / 2 ^ p, x.e + (p : Int)⟩
  else x

/-- `normDownStep` never increases `toRat`. -/
theorem normDownStep_toRat_le (p : Nat) (x : Fp) : (normDownStep p x).toRat ≤ x.toRat := by
  unfold normDownStep
  split
  · simp only [Fp.toRat]
    have hle : (x.m / 2 ^ p) * 2 ^ p ≤ x.m := nat_floor_div_mul_le x.m (2 ^ p)
    have hle_r : ((x.m / 2 ^ p : Nat) : Rat) * ((2 ^ p : Nat) : Rat) ≤ (x.m : Rat) := by
      have hr := Rat.natCast_le_natCast.mpr hle
      simpa [Rat.natCast_mul] using hr
    have he2 : (2 : Rat) ^ (x.e + (p : Int)) = ((2 ^ p : Nat) : Rat) * (2 : Rat) ^ x.e := by
      rw [rat_zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_natCast, rat_two_pow_natCast,
          Rat.mul_comm]
    rw [he2, ← Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_right hle_r (Rat.zpow_nonneg (by decide : (0 : Rat) ≤ 2))
  · exact Rat.le_refl

/-- Downward normalization across `[64, 32, 16, 8, 4, 2, 1]`. -/
def normDown (x : Fp) : Fp :=
  if x.m == 0 then ⟨0, 0⟩
  else
    [64, 32, 16, 8, 4, 2, 1].foldl (fun acc p => normDownStep p acc) x

/-- `normDown` never increases `toRat`. -/
theorem normDown_toRat_le (x : Fp) : (normDown x).toRat ≤ x.toRat := by
  unfold normDown
  cases hzero : (x.m == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil]
    exact Rat.le_trans (normDownStep_toRat_le 1 _)
      (Rat.le_trans (normDownStep_toRat_le 2 _)
      (Rat.le_trans (normDownStep_toRat_le 4 _)
      (Rat.le_trans (normDownStep_toRat_le 8 _)
      (Rat.le_trans (normDownStep_toRat_le 16 _)
      (Rat.le_trans (normDownStep_toRat_le 32 _)
      (normDownStep_toRat_le 64 x))))))
  · have hm : x.m = 0 := by simpa using hzero
    simp [Fp.toRat, hm]

/-- Convert a pure `Nat` fraction `(num : ℚ) / (den : ℚ)` to an upward-rounded `Fp`. -/
def ofFracUp (num den : Nat) : Fp :=
  if den == 0 then ⟨0, 0⟩
  else normUp ⟨(num * 2 ^ fpBits + den - 1) / den, -(fpBits : Int)⟩

/-- Convert a pure `Nat` fraction `(num : ℚ) / (den : ℚ)` to a downward-rounded `Fp`. -/
def ofFracDown (num den : Nat) : Fp :=
  if den == 0 then ⟨0, 0⟩
  else normDown ⟨(num * 2 ^ fpBits) / den, -(fpBits : Int)⟩

/-- Soundness of `ofFracUp`: `(num : ℚ) / (den : ℚ) ≤ (ofFracUp num den).toRat` when `0 < den`. -/
theorem le_ofFracUp (num den : Nat) (hden : 0 < den) :
    (num : Rat) / (den : Rat) ≤ (ofFracUp num den).toRat := by
  unfold ofFracUp
  split
  · next h => exact absurd (beq_iff_eq.mp h) (by omega)
  have hden_r : (0 : Rat) < (den : Rat) := rat_natCast_lt_natCast.mpr hden
  have h2p : (0 : Rat) < ((2 ^ fpBits : Nat) : Rat) :=
    rat_natCast_lt_natCast.mpr (Nat.two_pow_pos fpBits)
  have hdiv := nat_le_mul_ceil_div (num * 2 ^ fpBits) den hden
  have hdiv_r : ((num : Rat) * ((2 ^ fpBits : Nat) : Rat)) ≤
      (den : Rat) * (((num * 2 ^ fpBits + den - 1) / den : Nat) : Rat) := by
    have hr := Rat.natCast_le_natCast.mpr hdiv
    simpa [Rat.natCast_mul] using hr
  have hz_eq : (2 : Rat) ^ (-(fpBits : Int)) = (((2 ^ fpBits : Nat) : Rat))⁻¹ := by
    rw [Rat.zpow_neg, Rat.zpow_natCast, rat_two_pow_natCast]
  have hstep : (num : Rat) / (den : Rat) ≤
      (⟨(num * 2 ^ fpBits + den - 1) / den, -(fpBits : Int)⟩ : Fp).toRat := by
    simp only [Fp.toRat, hz_eq]
    rw [rat_div_le_iff hden_r]
    have hne : ((2 ^ fpBits : Nat) : Rat) ≠ 0 :=
      fun h => by rw [h] at h2p; exact Rat.lt_irrefl h2p
    have hcancel := Rat.mul_le_mul_of_nonneg_right hdiv_r (Rat.le_of_lt (rat_inv_pos h2p))
    rw [Rat.mul_assoc (num : Rat), Rat.mul_inv_cancel _ hne, Rat.mul_one] at hcancel
    rw [Rat.mul_assoc (den : Rat), Rat.mul_comm (den : Rat)] at hcancel
    exact hcancel
  exact Rat.le_trans hstep (toRat_le_normUp _)

/-- Soundness of `ofFracDown`: `(ofFracDown num den).toRat ≤ (num : ℚ) / (den : ℚ)`. -/
theorem ofFracDown_le (num den : Nat) (hden : 0 < den) :
    (ofFracDown num den).toRat ≤ (num : Rat) / (den : Rat) := by
  unfold ofFracDown
  split
  · next h => exact absurd (beq_iff_eq.mp h) (by omega)
  have hden_r : (0 : Rat) < (den : Rat) := rat_natCast_lt_natCast.mpr hden
  have h2p : (0 : Rat) < ((2 ^ fpBits : Nat) : Rat) :=
    rat_natCast_lt_natCast.mpr (Nat.two_pow_pos fpBits)
  have hdiv := nat_floor_div_mul_le (num * 2 ^ fpBits) den
  have hdiv_r : (((num * 2 ^ fpBits / den : Nat) : Rat) * (den : Rat)) ≤
      (num : Rat) * ((2 ^ fpBits : Nat) : Rat) := by
    have hr' := Rat.natCast_le_natCast.mpr hdiv
    simpa [Rat.natCast_mul] using hr'
  have hz_eq : (2 : Rat) ^ (-(fpBits : Int)) = (((2 ^ fpBits : Nat) : Rat))⁻¹ := by
    rw [Rat.zpow_neg, Rat.zpow_natCast, rat_two_pow_natCast]
  have hstep : (⟨(num * 2 ^ fpBits) / den, -(fpBits : Int)⟩ : Fp).toRat ≤
      (num : Rat) / (den : Rat) := by
    simp only [Fp.toRat, hz_eq]
    rw [rat_le_div_iff hden_r]
    have hne : ((2 ^ fpBits : Nat) : Rat) ≠ 0 :=
      fun h => by rw [h] at h2p; exact Rat.lt_irrefl h2p
    have hcancel := Rat.mul_le_mul_of_nonneg_right hdiv_r (Rat.le_of_lt (rat_inv_pos h2p))
    rw [Rat.mul_assoc (num : Rat), Rat.mul_inv_cancel _ hne, Rat.mul_one] at hcancel
    rw [Rat.mul_assoc, Rat.mul_comm (((2 ^ fpBits : Nat) : Rat)⁻¹) (den : Rat), ← Rat.mul_assoc]
    exact hcancel
  exact Rat.le_trans (normDown_toRat_le _) hstep

/-- Multiply two `Fp` intervals upward (`x.toRat * y.toRat ≤ (mulUp x y).toRat`). -/
def mulUp (x y : Fp) : Fp :=
  normUp ⟨x.m * y.m, x.e + y.e⟩

/-- Multiply two `Fp` intervals downward (`(mulDown x y).toRat ≤ x.toRat * y.toRat`). -/
def mulDown (x y : Fp) : Fp :=
  normDown ⟨x.m * y.m, x.e + y.e⟩

/-- Soundness of `mulUp`. -/
theorem mulUp_sound (x y : Fp) : x.toRat * y.toRat ≤ (mulUp x y).toRat := by
  have he : (2 : Rat) ^ (x.e + y.e) = (2 : Rat) ^ x.e * (2 : Rat) ^ y.e :=
    rat_zpow_add (by decide : (2 : Rat) ≠ 0) x.e y.e
  have hm : x.toRat * y.toRat = (⟨x.m * y.m, x.e + y.e⟩ : Fp).toRat := by
    simp only [Fp.toRat, he, Rat.natCast_mul, Rat.mul_assoc]
    congr 1
    rw [← Rat.mul_assoc ((2 : Rat) ^ x.e), Rat.mul_comm ((2 : Rat) ^ x.e) (y.m : Rat),
        Rat.mul_assoc (y.m : Rat)]
  rw [hm]
  exact toRat_le_normUp _

/-- Soundness of `mulDown`. -/
theorem mulDown_sound (x y : Fp) : (mulDown x y).toRat ≤ x.toRat * y.toRat := by
  have he : (2 : Rat) ^ (x.e + y.e) = (2 : Rat) ^ x.e * (2 : Rat) ^ y.e :=
    rat_zpow_add (by decide : (2 : Rat) ≠ 0) x.e y.e
  have hm : (⟨x.m * y.m, x.e + y.e⟩ : Fp).toRat = x.toRat * y.toRat := by
    simp only [Fp.toRat, he, Rat.natCast_mul, Rat.mul_assoc]
    congr 1
    rw [← Rat.mul_assoc ((2 : Rat) ^ x.e), Rat.mul_comm ((2 : Rat) ^ x.e) (y.m : Rat),
        Rat.mul_assoc (y.m : Rat)]
  rw [← hm]
  exact normDown_toRat_le _

/-- Ordered-exponent addition helper for `addUp` (`y.e ≤ x.e`). -/
def addUpOrdered (x y : Fp) (_ : y.e ≤ x.e) : Fp :=
  let d := (x.e - y.e).toNat
  if d ≤ 128 then
    normUp ⟨x.m * 2 ^ d + y.m, y.e⟩
  else
    let k := d - 64
    normUp ⟨x.m * 2 ^ 64 + (y.m + 2 ^ k - 1) / 2 ^ k, x.e - 64⟩

/-- Add two `Fp` intervals upward (`x.toRat + y.toRat ≤ (addUp x y).toRat`). -/
def addUp (x y : Fp) : Fp :=
  if x.m == 0 then y
  else if y.m == 0 then x
  else if h : y.e ≤ x.e then addUpOrdered x y h
  else addUpOrdered y x (Int.le_of_lt (Int.lt_of_not_ge h))

/-- Soundness of `addUpOrdered`. -/
theorem addUpOrdered_sound (x y : Fp) (hx : y.e ≤ x.e) :
    x.toRat + y.toRat ≤ (addUpOrdered x y hx).toRat := by
  unfold addUpOrdered
  dsimp only
  have hd_eq : ((x.e - y.e).toNat : Int) = x.e - y.e := Int.toNat_of_nonneg (Int.sub_nonneg.mpr hx)
  split
  · have h2 : (2 : Rat) ^ x.e = ((2 ^ (x.e - y.e).toNat : Nat) : Rat) * (2 : Rat) ^ y.e := by
      have he : x.e = ((x.e - y.e).toNat : Int) + y.e := by omega
      have hexp : (2 : Rat) ^ x.e = (2 : Rat) ^ (((x.e - y.e).toNat : Int) + y.e) :=
        congrArg ((2 : Rat) ^ ·) he
      rw [hexp, rat_zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_natCast, rat_two_pow_natCast]
    have hpre : x.toRat + y.toRat = (⟨x.m * 2 ^ (x.e - y.e).toNat + y.m, y.e⟩ : Fp).toRat := by
      simp only [Fp.toRat, h2, Rat.natCast_add, Rat.natCast_mul, Rat.add_mul, Rat.mul_assoc]
    rw [hpre]
    exact toRat_le_normUp _
  · next hgt =>
    have hd_gt : 128 < (x.e - y.e).toNat := Nat.lt_of_not_le hgt
    let d := (x.e - y.e).toNat
    let k := d - 64
    have hx_split : (2 : Rat) ^ x.e = ((2 ^ 64 : Nat) : Rat) * (2 : Rat) ^ (x.e - 64) := by
      have he : x.e = ((64 : Nat) : Int) + (x.e - 64) := by omega
      have hexp : (2 : Rat) ^ x.e = (2 : Rat) ^ (((64 : Nat) : Int) + (x.e - 64)) :=
        congrArg ((2 : Rat) ^ ·) he
      rw [hexp, rat_zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_natCast, rat_two_pow_natCast]
    have hy_split : (2 : Rat) ^ (x.e - 64) = ((2 ^ k : Nat) : Rat) * (2 : Rat) ^ y.e := by
      have he : x.e - 64 = (k : Int) + y.e := by omega
      have hexp : (2 : Rat) ^ (x.e - 64) = (2 : Rat) ^ ((k : Int) + y.e) :=
        congrArg ((2 : Rat) ^ ·) he
      rw [hexp, rat_zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_natCast, rat_two_pow_natCast]
    have hdiv := nat_le_mul_ceil_div y.m (2 ^ k) (Nat.two_pow_pos k)
    have hy_le : y.toRat ≤
        (((y.m + 2 ^ k - 1) / 2 ^ k : Nat) : Rat) * (2 : Rat) ^ (x.e - 64) := by
      simp only [Fp.toRat, hy_split]
      have hdiv_r : (y.m : Rat) ≤
          ((2 ^ k : Nat) : Rat) * (((y.m + 2 ^ k - 1) / 2 ^ k : Nat) : Rat) := by
        have hr := Rat.natCast_le_natCast.mpr hdiv
        simpa [Rat.natCast_mul] using hr
      have hmul := Rat.mul_le_mul_of_nonneg_right hdiv_r (@Rat.zpow_nonneg 2 y.e (by decide))
      rwa [Rat.mul_comm ((2 ^ k : Nat) : Rat), Rat.mul_assoc] at hmul
    have hx_eq : x.toRat = ((x.m * 2 ^ 64 : Nat) : Rat) * (2 : Rat) ^ (x.e - 64) := by
      simp only [Fp.toRat, hx_split, Rat.natCast_mul, Rat.mul_assoc]
    have hsum : x.toRat + y.toRat ≤
        (⟨x.m * 2 ^ 64 + (y.m + 2 ^ k - 1) / 2 ^ k, x.e - 64⟩ : Fp).toRat := by
      have h1 := rat_add_le_add_left x.toRat hy_le
      have h2 : (⟨x.m * 2 ^ 64 + (y.m + 2 ^ k - 1) / 2 ^ k, x.e - 64⟩ : Fp).toRat =
          x.toRat + (((y.m + 2 ^ k - 1) / 2 ^ k : Nat) : Rat) * (2 : Rat) ^ (x.e - 64) := by
        simp only [Fp.toRat, hx_split, Rat.natCast_add, Rat.natCast_mul, Rat.add_mul, Rat.mul_assoc]
      rw [h2]
      exact h1
    exact Rat.le_trans hsum (toRat_le_normUp _)

/-- Soundness of `addUp`. -/
theorem addUp_sound (x y : Fp) : x.toRat + y.toRat ≤ (addUp x y).toRat := by
  unfold addUp
  split
  · next hx =>
    have hm : x.m = 0 := by simpa using hx
    simp [Fp.toRat, hm, Rat.zero_add]
  · split
    · next hy =>
      have hm : y.m = 0 := by simpa using hy
      simp [Fp.toRat, hm, Rat.add_zero]
    · split
      · next hle => exact addUpOrdered_sound x y hle
      · next hnle =>
        rw [Rat.add_comm]
        exact addUpOrdered_sound y x (Int.le_of_lt (Int.lt_of_not_ge hnle))

/-- Ordered-exponent addition helper for `addDown` (`y.e ≤ x.e`). -/
def addDownOrdered (x y : Fp) (_ : y.e ≤ x.e) : Fp :=
  let d := (x.e - y.e).toNat
  if d ≤ 128 then
    normDown ⟨x.m * 2 ^ d + y.m, y.e⟩
  else
    let k := d - 64
    normDown ⟨x.m * 2 ^ 64 + y.m / 2 ^ k, x.e - 64⟩

/-- Add two `Fp` intervals downward (`(addDown x y).toRat ≤ x.toRat + y.toRat`). -/
def addDown (x y : Fp) : Fp :=
  if x.m == 0 then y
  else if y.m == 0 then x
  else if h : y.e ≤ x.e then addDownOrdered x y h
  else addDownOrdered y x (Int.le_of_lt (Int.lt_of_not_ge h))

/-- Soundness of `addDownOrdered`. -/
theorem addDownOrdered_sound (x y : Fp) (hx : y.e ≤ x.e) :
    (addDownOrdered x y hx).toRat ≤ x.toRat + y.toRat := by
  unfold addDownOrdered
  dsimp only
  have hd_eq : ((x.e - y.e).toNat : Int) = x.e - y.e := Int.toNat_of_nonneg (Int.sub_nonneg.mpr hx)
  split
  · have h2 : (2 : Rat) ^ x.e = ((2 ^ (x.e - y.e).toNat : Nat) : Rat) * (2 : Rat) ^ y.e := by
      have he : x.e = ((x.e - y.e).toNat : Int) + y.e := by omega
      have hexp : (2 : Rat) ^ x.e = (2 : Rat) ^ (((x.e - y.e).toNat : Int) + y.e) :=
        congrArg ((2 : Rat) ^ ·) he
      rw [hexp, rat_zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_natCast, rat_two_pow_natCast]
    have hpre : (⟨x.m * 2 ^ (x.e - y.e).toNat + y.m, y.e⟩ : Fp).toRat = x.toRat + y.toRat := by
      simp only [Fp.toRat, h2, Rat.natCast_add, Rat.natCast_mul, Rat.add_mul, Rat.mul_assoc]
    rw [← hpre]
    exact normDown_toRat_le _
  · next hgt =>
    have hd_gt : 128 < (x.e - y.e).toNat := Nat.lt_of_not_le hgt
    let d := (x.e - y.e).toNat
    let k := d - 64
    have hx_split : (2 : Rat) ^ x.e = ((2 ^ 64 : Nat) : Rat) * (2 : Rat) ^ (x.e - 64) := by
      have he : x.e = ((64 : Nat) : Int) + (x.e - 64) := by omega
      have hexp : (2 : Rat) ^ x.e = (2 : Rat) ^ (((64 : Nat) : Int) + (x.e - 64)) :=
        congrArg ((2 : Rat) ^ ·) he
      rw [hexp, rat_zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_natCast, rat_two_pow_natCast]
    have hy_split : (2 : Rat) ^ (x.e - 64) = ((2 ^ k : Nat) : Rat) * (2 : Rat) ^ y.e := by
      have he : x.e - 64 = (k : Int) + y.e := by omega
      have hexp : (2 : Rat) ^ (x.e - 64) = (2 : Rat) ^ ((k : Int) + y.e) :=
        congrArg ((2 : Rat) ^ ·) he
      rw [hexp, rat_zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_natCast, rat_two_pow_natCast]
    have hdiv := nat_floor_div_mul_le y.m (2 ^ k)
    have hy_le : (((y.m / 2 ^ k : Nat) : Rat) * (2 : Rat) ^ (x.e - 64)) ≤ y.toRat := by
      simp only [Fp.toRat, hy_split]
      have hdiv_r : (((y.m / 2 ^ k : Nat) : Rat) * ((2 ^ k : Nat) : Rat)) ≤ (y.m : Rat) := by
        have hr := Rat.natCast_le_natCast.mpr hdiv
        simpa [Rat.natCast_mul] using hr
      have hmul := Rat.mul_le_mul_of_nonneg_right hdiv_r (@Rat.zpow_nonneg 2 y.e (by decide))
      rwa [Rat.mul_assoc] at hmul
    have hx_eq : x.toRat = ((x.m * 2 ^ 64 : Nat) : Rat) * (2 : Rat) ^ (x.e - 64) := by
      simp only [Fp.toRat, hx_split, Rat.natCast_mul, Rat.mul_assoc]
    have hsum : (⟨x.m * 2 ^ 64 + y.m / 2 ^ k, x.e - 64⟩ : Fp).toRat ≤ x.toRat + y.toRat := by
      have h1 := rat_add_le_add_left x.toRat hy_le
      have h2 : (⟨x.m * 2 ^ 64 + y.m / 2 ^ k, x.e - 64⟩ : Fp).toRat =
          x.toRat + (((y.m / 2 ^ k : Nat) : Rat) * (2 : Rat) ^ (x.e - 64)) := by
        simp only [Fp.toRat, hx_split, Rat.natCast_add, Rat.natCast_mul, Rat.add_mul, Rat.mul_assoc]
      rw [h2]
      exact h1
    exact Rat.le_trans (normDown_toRat_le _) hsum

/-- Soundness of `addDown`. -/
theorem addDown_sound (x y : Fp) : (addDown x y).toRat ≤ x.toRat + y.toRat := by
  unfold addDown
  split
  · next hx =>
    have hm : x.m = 0 := by simpa using hx
    simp [Fp.toRat, hm, Rat.zero_add]
  · split
    · next hy =>
      have hm : y.m = 0 := by simpa using hy
      simp [Fp.toRat, hm, Rat.add_zero]
    · split
      · next hle => exact addDownOrdered_sound x y hle
      · next hnle =>
        rw [Rat.add_comm]
        exact addDownOrdered_sound y x (Int.le_of_lt (Int.lt_of_not_ge hnle))

/-- Exact `Fp` integer power equality `(⟨x.m ^ n, x.e * n⟩ : Fp).toRat = x.toRat ^ n`. -/
theorem fp_exact_pow_toRat (x : Fp) (n : Nat) :
    (⟨x.m ^ n, x.e * (n : Int)⟩ : Fp).toRat = x.toRat ^ n := by
  induction n with
  | zero => simp [Fp.toRat, Rat.pow_zero, Rat.zpow_zero]
  | succ n ih =>
    have he1 : ((1 : Nat) : Int) = 1 := rfl
    have he : x.e * ((n + 1 : Nat) : Int) = x.e * (n : Int) + x.e := by
      rw [Int.natCast_add, he1, Int.mul_add, Int.mul_one]
    simp only [Fp.toRat, Nat.pow_succ, Rat.natCast_mul, he,
        rat_zpow_add (by decide : (2 : Rat) ≠ 0), Rat.pow_succ]
    simp only [Fp.toRat] at ih
    rw [← ih]
    simp only [Rat.mul_assoc]
    congr 1
    rw [← Rat.mul_assoc (x.m : Rat), Rat.mul_comm (x.m : Rat) ((2 : Rat) ^ (x.e * (n : Int))),
        Rat.mul_assoc ((2 : Rat) ^ (x.e * (n : Int)))]

/-- Fuel-safe binary-exponentiation accumulator for upward `Fp` powers. -/
def powUpAux : Nat → Fp → Fp → Nat → Fp
  | 0, res, base, n => mulUp res ⟨base.m ^ n, base.e * (n : Int)⟩
  | _ + 1, res, _, 0 => res
  | fuel + 1, res, base, n =>
    let res' := if n % 2 == 1 then mulUp res base else res
    let n' := n / 2
    if n' == 0 then res' else powUpAux fuel res' (mulUp base base) n'

/-- Upward `Fp` exponentiation `x ^ n` using `32` squaring steps and exact `Fp` fallback. -/
def powUp (x : Fp) (n : Nat) : Fp :=
  powUpAux 32 ⟨1, 0⟩ x n

/-- Soundness of `powUpAux`: `res.toRat * base.toRat ^ n ≤ (powUpAux fuel res base n).toRat`. -/
theorem powUpAux_sound (fuel : Nat) (res base : Fp) (n : Nat) :
    res.toRat * base.toRat ^ n ≤ (powUpAux fuel res base n).toRat := by
  induction fuel generalizing res base n with
  | zero =>
    unfold powUpAux
    rw [← fp_exact_pow_toRat base n]
    exact mulUp_sound res _
  | succ fuel ih =>
    cases n with
    | zero => simp [powUpAux, Rat.pow_zero, Rat.mul_one]
    | succ m =>
      let n := m + 1
      change res.toRat * base.toRat ^ n ≤
        (let res' := if n % 2 == 1 then mulUp res base else res
         let n' := n / 2
         if n' == 0 then res' else powUpAux fuel res' (mulUp base base) n').toRat
      have hn_split : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      have hb0 : 0 ≤ base.toRat := Fp.toRat_nonneg base
      have hres' : res.toRat * base.toRat ^ (n % 2) ≤
          (if n % 2 == 1 then mulUp res base else res).toRat := by
        by_cases hmod : n % 2 = 1
        · simp only [hmod, beq_self_eq_true, ↓reduceIte]
          rw [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
          exact mulUp_sound res base
        · have hmod0 : n % 2 = 0 := by omega
          simp [hmod0, Rat.pow_zero, Rat.mul_one]
      have hsq : base.toRat * base.toRat ≤ (mulUp base base).toRat := mulUp_sound base base
      have hmain : res.toRat * base.toRat ^ n ≤
          (if n % 2 == 1 then mulUp res base else res).toRat *
            (mulUp base base).toRat ^ (n / 2) := by
        have hpow_split :
            base.toRat ^ n = base.toRat ^ (n % 2) * (base.toRat * base.toRat) ^ (n / 2) := by
          have hexp : base.toRat ^ n = base.toRat ^ (2 * (n / 2) + n % 2) :=
            congrArg (base.toRat ^ ·) hn_split
          rw [hexp, Nat.add_comm, rat_pow_add, rat_pow_mul, Rat.pow_succ, Rat.pow_succ,
              Rat.pow_zero, Rat.one_mul]
        rw [hpow_split, ← Rat.mul_assoc]
        have h1 := Rat.mul_le_mul_of_nonneg_right hres'
          (@Rat.pow_nonneg (base.toRat * base.toRat) (n / 2) (Rat.mul_nonneg hb0 hb0))
        have h2 := Rat.mul_le_mul_of_nonneg_left
          (rat_pow_le_pow_left (Rat.mul_nonneg hb0 hb0) hsq (n / 2))
          (Fp.toRat_nonneg (if n % 2 == 1 then mulUp res base else res))
        exact Rat.le_trans h1 h2
      dsimp only
      split
      · next hz =>
        have hnz : n / 2 = 0 := by simpa using hz
        rw [hnz, Rat.pow_zero, Rat.mul_one] at hmain
        exact hmain
      · exact Rat.le_trans hmain (ih _ _ _)

/-- Soundness of `powUp`: `x.toRat ^ n ≤ (powUp x n).toRat`. -/
theorem powUp_sound (x : Fp) (n : Nat) : x.toRat ^ n ≤ (powUp x n).toRat := by
  have h1 := powUpAux_sound 32 ⟨1, 0⟩ x n
  have hone : (⟨1, 0⟩ : Fp).toRat = 1 := by simp [Fp.toRat, Rat.zpow_zero]
  rw [hone, Rat.one_mul] at h1
  exact h1

/-- Fuel-safe binary-exponentiation accumulator for downward `Fp` powers. -/
def powDownAux : Nat → Fp → Fp → Nat → Fp
  | 0, res, base, n => mulDown res ⟨base.m ^ n, base.e * (n : Int)⟩
  | _ + 1, res, _, 0 => res
  | fuel + 1, res, base, n =>
    let res' := if n % 2 == 1 then mulDown res base else res
    let n' := n / 2
    if n' == 0 then res' else powDownAux fuel res' (mulDown base base) n'

/-- Downward `Fp` exponentiation `(powDown x n).toRat ≤ x.toRat ^ n`. -/
def powDown (x : Fp) (n : Nat) : Fp :=
  powDownAux 32 ⟨1, 0⟩ x n

/-- Soundness of `powDownAux`: `(powDownAux fuel res base n).toRat ≤ res.toRat * base.toRat ^ n`. -/
theorem powDownAux_sound (fuel : Nat) (res base : Fp) (n : Nat) :
    (powDownAux fuel res base n).toRat ≤ res.toRat * base.toRat ^ n := by
  induction fuel generalizing res base n with
  | zero =>
    unfold powDownAux
    rw [← fp_exact_pow_toRat base n]
    exact mulDown_sound res _
  | succ fuel ih =>
    cases n with
    | zero => simp [powDownAux, Rat.pow_zero, Rat.mul_one]
    | succ m =>
      let n := m + 1
      change (let res' := if n % 2 == 1 then mulDown res base else res
              let n' := n / 2
              if n' == 0 then res' else powDownAux fuel res' (mulDown base base) n').toRat ≤
        res.toRat * base.toRat ^ n
      have hn_split : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      have hb0 : 0 ≤ base.toRat := Fp.toRat_nonneg base
      have hres' : (if n % 2 == 1 then mulDown res base else res).toRat ≤
          res.toRat * base.toRat ^ (n % 2) := by
        by_cases hmod : n % 2 = 1
        · simp only [hmod, beq_self_eq_true, ↓reduceIte]
          rw [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
          exact mulDown_sound res base
        · have hmod0 : n % 2 = 0 := by omega
          simp [hmod0, Rat.pow_zero, Rat.mul_one]
      have hsq : (mulDown base base).toRat ≤ base.toRat * base.toRat := mulDown_sound base base
      have hmain : (if n % 2 == 1 then mulDown res base else res).toRat *
            (mulDown base base).toRat ^ (n / 2) ≤
          res.toRat * base.toRat ^ n := by
        have hpow_split :
            base.toRat ^ n = base.toRat ^ (n % 2) * (base.toRat * base.toRat) ^ (n / 2) := by
          have hexp : base.toRat ^ n = base.toRat ^ (2 * (n / 2) + n % 2) :=
            congrArg (base.toRat ^ ·) hn_split
          rw [hexp, Nat.add_comm, rat_pow_add, rat_pow_mul, Rat.pow_succ, Rat.pow_succ,
              Rat.pow_zero, Rat.one_mul]
        rw [hpow_split, ← Rat.mul_assoc]
        have h1 := Rat.mul_le_mul_of_nonneg_left
          (rat_pow_le_pow_left (Fp.toRat_nonneg _) hsq (n / 2))
          (Fp.toRat_nonneg (if n % 2 == 1 then mulDown res base else res))
        have h2 := Rat.mul_le_mul_of_nonneg_right hres'
          (@Rat.pow_nonneg (base.toRat * base.toRat) (n / 2) (Rat.mul_nonneg hb0 hb0))
        exact Rat.le_trans h1 h2
      dsimp only
      split
      · next hz =>
        have hnz : n / 2 = 0 := by simpa using hz
        rw [hnz, Rat.pow_zero, Rat.mul_one] at hmain
        exact hmain
      · exact Rat.le_trans (ih _ _ _) hmain

/-- Soundness of `powDown`: `(powDown x n).toRat ≤ x.toRat ^ n`. -/
theorem powDown_sound (x : Fp) (n : Nat) : (powDown x n).toRat ≤ x.toRat ^ n := by
  have h1 := powDownAux_sound 32 ⟨1, 0⟩ x n
  have hone : (⟨1, 0⟩ : Fp).toRat = 1 := by simp [Fp.toRat, Rat.zpow_zero]
  rw [hone, Rat.one_mul] at h1
  exact h1

/-- Fast dyadic comparison `x.toRat ≤ y.toRat` bounded by `200`-bit shift gap. -/
def fpLe (x y : Fp) : Bool :=
  if x.m == 0 then true
  else if y.m == 0 then false
  else if x.e ≥ y.e then
    let d := (x.e - y.e).toNat
    if d ≤ 200 then decide (x.m * 2 ^ d ≤ y.m) else false
  else
    let d := (y.e - x.e).toNat
    if d ≤ 200 then decide (x.m ≤ y.m * 2 ^ d) else false

/-- Soundness of `fpLe`: `fpLe x y = true → x.toRat ≤ y.toRat`. -/
theorem fpLe_sound {x y : Fp} (h : fpLe x y = true) : x.toRat ≤ y.toRat := by
  unfold fpLe at h
  split at h
  · next hx =>
    have hm : x.m = 0 := by simpa using hx
    have h0c : ((0 : Nat) : Rat) = 0 := rfl
    simp only [Fp.toRat, hm, h0c, Rat.zero_mul]
    exact Fp.toRat_nonneg y
  · split at h
    · contradiction
    · split at h
      · next hge =>
        dsimp only at h
        split at h
        · have hnat : x.m * 2 ^ (x.e - y.e).toNat ≤ y.m := by simpa using h
          have hd : ((x.e - y.e).toNat : Int) = x.e - y.e :=
            Int.toNat_of_nonneg (Int.sub_nonneg.mpr hge)
          have h2 : (2 : Rat) ^ x.e = ((2 ^ (x.e - y.e).toNat : Nat) : Rat) * (2 : Rat) ^ y.e := by
            have he : x.e = ((x.e - y.e).toNat : Int) + y.e := by omega
            have hexp : (2 : Rat) ^ x.e = (2 : Rat) ^ (((x.e - y.e).toNat : Int) + y.e) :=
              congrArg ((2 : Rat) ^ ·) he
            rw [hexp, rat_zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_natCast,
                rat_two_pow_natCast]
          have hr : ((x.m * 2 ^ (x.e - y.e).toNat : Nat) : Rat) ≤ (y.m : Rat) :=
            Rat.natCast_le_natCast.mpr hnat
          simp only [Fp.toRat, h2]
          rw [← Rat.mul_assoc]
          have hmul := Rat.mul_le_mul_of_nonneg_right hr (@Rat.zpow_nonneg 2 y.e (by decide))
          simpa [Rat.natCast_mul] using hmul
        · contradiction
      · next hnle =>
        have hlt : x.e < y.e := Int.lt_of_not_ge hnle
        dsimp only at h
        split at h
        · have hnat : x.m ≤ y.m * 2 ^ (y.e - x.e).toNat := by simpa using h
          have hd : ((y.e - x.e).toNat : Int) = y.e - x.e :=
            Int.toNat_of_nonneg (Int.sub_nonneg.mpr (Int.le_of_lt hlt))
          have h2 : (2 : Rat) ^ y.e = ((2 ^ (y.e - x.e).toNat : Nat) : Rat) * (2 : Rat) ^ x.e := by
            have he : y.e = ((y.e - x.e).toNat : Int) + x.e := by omega
            have hexp : (2 : Rat) ^ y.e = (2 : Rat) ^ (((y.e - x.e).toNat : Int) + x.e) :=
              congrArg ((2 : Rat) ^ ·) he
            rw [hexp, rat_zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_natCast,
                rat_two_pow_natCast]
          have hr : (x.m : Rat) ≤ ((y.m * 2 ^ (y.e - x.e).toNat : Nat) : Rat) :=
            Rat.natCast_le_natCast.mpr hnat
          simp only [Fp.toRat, h2]
          rw [← Rat.mul_assoc]
          have hmul := Rat.mul_le_mul_of_nonneg_right hr (@Rat.zpow_nonneg 2 x.e (by decide))
          simpa [Rat.natCast_mul] using hmul
        · contradiction

/-- Strict dyadic comparison `x.toRat < y.toRat` bounded by `200`-bit shift gap. -/
def fpLt (x y : Fp) : Bool :=
  if y.m == 0 then false
  else if x.m == 0 then true
  else if x.e ≥ y.e then
    let d := (x.e - y.e).toNat
    if d ≤ 200 then decide (x.m * 2 ^ d < y.m) else false
  else
    let d := (y.e - x.e).toNat
    if d ≤ 200 then decide (x.m < y.m * 2 ^ d) else false

/-- Soundness of `fpLt`: `fpLt x y = true → x.toRat < y.toRat`. -/
theorem fpLt_sound {x y : Fp} (h : fpLt x y = true) : x.toRat < y.toRat := by
  have hp_zpow : ∀ e : Int, 0 < (2 : Rat) ^ e := by
    intro e
    have hnz : (2 : Rat) ^ e ≠ 0 := by
      cases e with
      | ofNat n =>
        have hn : Int.ofNat n = (n : Int) := rfl
        rw [hn, Rat.zpow_natCast, rat_two_pow_natCast]
        have hlt : (0 : Rat) < ((2 ^ n : Nat) : Rat) :=
          rat_natCast_lt_natCast.mpr (Nat.two_pow_pos n)
        exact fun h => by rw [h] at hlt; exact Rat.lt_irrefl hlt
      | negSucc n =>
        have hn : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
        rw [hn, Rat.zpow_neg, Rat.zpow_natCast, rat_two_pow_natCast]
        exact fun h => by
          have hlt : (0 : Rat) < (((2 ^ (n + 1) : Nat) : Rat)⁻¹) :=
            rat_inv_pos (rat_natCast_lt_natCast.mpr (Nat.two_pow_pos _))
          rw [h] at hlt; exact Rat.lt_irrefl hlt
    exact Rat.lt_of_le_of_ne (@Rat.zpow_nonneg 2 e (by decide)) (Ne.symm hnz)
  have hneg_mul : ∀ p q : Rat, -(p * q) = -p * q := by
    intro p q
    have hsum : (p * q) + (-p * q) = 0 := by rw [← Rat.add_mul, Rat.add_neg_cancel, Rat.zero_mul]
    rw [← Rat.add_zero (-(p * q)), ← hsum, ← Rat.add_assoc, Rat.add_comm (-(p * q)),
        Rat.add_neg_cancel, Rat.zero_add]
  unfold fpLt at h
  split at h
  · contradiction
  · split at h
    · next hy hx =>
      have hy0 : 0 < y.m := Nat.pos_of_ne_zero (by simpa using hy)
      have hx0 : x.m = 0 := by simpa using hx
      have h0c : ((0 : Nat) : Rat) = 0 := rfl
      simp only [Fp.toRat, hx0, h0c, Rat.zero_mul]
      exact Rat.mul_pos (rat_natCast_lt_natCast.mpr hy0) (hp_zpow y.e)
    · split at h
      · next hge =>
        dsimp only at h
        split at h
        · have hnat : x.m * 2 ^ (x.e - y.e).toNat < y.m := by simpa using h
          have hd : ((x.e - y.e).toNat : Int) = x.e - y.e :=
            Int.toNat_of_nonneg (Int.sub_nonneg.mpr hge)
          have h2 : (2 : Rat) ^ x.e = ((2 ^ (x.e - y.e).toNat : Nat) : Rat) * (2 : Rat) ^ y.e := by
            have he : x.e = ((x.e - y.e).toNat : Int) + y.e := by omega
            have hexp : (2 : Rat) ^ x.e = (2 : Rat) ^ (((x.e - y.e).toNat : Int) + y.e) :=
              congrArg ((2 : Rat) ^ ·) he
            rw [hexp, rat_zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_natCast,
                rat_two_pow_natCast]
          have hr : ((x.m * 2 ^ (x.e - y.e).toNat : Nat) : Rat) < (y.m : Rat) :=
            rat_natCast_lt_natCast.mpr hnat
          simp only [Fp.toRat, h2]
          rw [← Rat.mul_assoc, Rat.lt_iff_sub_pos]
          have hr_pos : 0 < (y.m : Rat) - ((x.m * 2 ^ (x.e - y.e).toNat : Nat) : Rat) := by
            rwa [← Rat.lt_iff_sub_pos]
          have hsub : 0 < ((y.m : Rat) - ((x.m * 2 ^ (x.e - y.e).toNat : Nat) : Rat)) *
              (2 : Rat) ^ y.e := Rat.mul_pos hr_pos (hp_zpow y.e)
          have heq : (y.m : Rat) * (2 : Rat) ^ y.e -
              (x.m : Rat) * ((2 ^ (x.e - y.e).toNat : Nat) : Rat) * (2 : Rat) ^ y.e =
              ((y.m : Rat) - ((x.m * 2 ^ (x.e - y.e).toNat : Nat) : Rat)) * (2 : Rat) ^ y.e := by
            rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, hneg_mul, Rat.natCast_mul]
          rwa [heq]
        · contradiction
      · next hnle =>
        have hlt : x.e < y.e := Int.lt_of_not_ge hnle
        dsimp only at h
        split at h
        · have hnat : x.m < y.m * 2 ^ (y.e - x.e).toNat := by simpa using h
          have hd : ((y.e - x.e).toNat : Int) = y.e - x.e :=
            Int.toNat_of_nonneg (Int.sub_nonneg.mpr (Int.le_of_lt hlt))
          have h2 : (2 : Rat) ^ y.e = ((2 ^ (y.e - x.e).toNat : Nat) : Rat) * (2 : Rat) ^ x.e := by
            have he : y.e = ((y.e - x.e).toNat : Int) + x.e := by omega
            have hexp : (2 : Rat) ^ y.e = (2 : Rat) ^ (((y.e - x.e).toNat : Int) + x.e) :=
              congrArg ((2 : Rat) ^ ·) he
            rw [hexp, rat_zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_natCast,
                rat_two_pow_natCast]
          have hr : (x.m : Rat) < ((y.m * 2 ^ (y.e - x.e).toNat : Nat) : Rat) :=
            rat_natCast_lt_natCast.mpr hnat
          simp only [Fp.toRat, h2]
          rw [← Rat.mul_assoc, Rat.lt_iff_sub_pos]
          have hr_pos : 0 < ((y.m * 2 ^ (y.e - x.e).toNat : Nat) : Rat) - (x.m : Rat) := by
            rwa [← Rat.lt_iff_sub_pos]
          have hsub : 0 < (((y.m * 2 ^ (y.e - x.e).toNat : Nat) : Rat) - (x.m : Rat)) *
              (2 : Rat) ^ x.e := Rat.mul_pos hr_pos (hp_zpow x.e)
          have heq : (y.m : Rat) * ((2 ^ (y.e - x.e).toNat : Nat) : Rat) * (2 : Rat) ^ x.e -
              (x.m : Rat) * (2 : Rat) ^ x.e =
              (((y.m * 2 ^ (y.e - x.e).toNat : Nat) : Rat) - (x.m : Rat)) * (2 : Rat) ^ x.e := by
            rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, hneg_mul, Rat.natCast_mul]
          rwa [heq]
        · contradiction

/-- Lift `fpLe (powUp (ofFracUp qn qd) a) (powDown (ofFracDown ln ld) b) = true` to `(qn/qd)^a ≤ (ln/ld)^b`. -/
theorem rat_frac_pow_le_of_fp {qn qd ln ld : Nat} (hqd : 0 < qd) (hld : 0 < ld) (a b : Nat)
    (h : fpLe (powUp (ofFracUp qn qd) a) (powDown (ofFracDown ln ld) b) = true) :
    ((qn : Rat) / (qd : Rat)) ^ a ≤ ((ln : Rat) / (ld : Rat)) ^ b := by
  have hq0 : 0 ≤ (qn : Rat) / (qd : Rat) :=
    rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) (rat_natCast_lt_natCast.mpr hqd)
  have hl0 : 0 ≤ (ln : Rat) / (ld : Rat) :=
    rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) (rat_natCast_lt_natCast.mpr hld)
  have h1 : ((qn : Rat) / (qd : Rat)) ^ a ≤ (ofFracUp qn qd).toRat ^ a :=
    rat_pow_le_pow_left hq0 (le_ofFracUp qn qd hqd) a
  have h2 : (ofFracUp qn qd).toRat ^ a ≤ (powUp (ofFracUp qn qd) a).toRat := powUp_sound _ a
  have h3 : (powUp (ofFracUp qn qd) a).toRat ≤ (powDown (ofFracDown ln ld) b).toRat :=
    fpLe_sound h
  have h4 : (powDown (ofFracDown ln ld) b).toRat ≤ (ofFracDown ln ld).toRat ^ b :=
    powDown_sound _ b
  have h5 : (ofFracDown ln ld).toRat ^ b ≤ ((ln : Rat) / (ld : Rat)) ^ b :=
    rat_pow_le_pow_left (Fp.toRat_nonneg _) (ofFracDown_le ln ld hld) b
  exact Rat.le_trans h1 (Rat.le_trans h2 (Rat.le_trans h3 (Rat.le_trans h4 h5)))

/-- Lift `fpLt (powUp (ofFracUp an ad) n) (powDown (ofFracDown bn bd) n) = true` to `(an/ad)^n < (bn/bd)^n`. -/
theorem rat_frac_pow_lt_of_fp {an ad bn bd : Nat} (had : 0 < ad) (hbd : 0 < bd) (n : Nat)
    (h : fpLt (powUp (ofFracUp an ad) n) (powDown (ofFracDown bn bd) n) = true) :
    ((an : Rat) / (ad : Rat)) ^ n < ((bn : Rat) / (bd : Rat)) ^ n := by
  have ha0 : 0 ≤ (an : Rat) / (ad : Rat) :=
    rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) (rat_natCast_lt_natCast.mpr had)
  have h1 : ((an : Rat) / (ad : Rat)) ^ n ≤ (ofFracUp an ad).toRat ^ n :=
    rat_pow_le_pow_left ha0 (le_ofFracUp an ad had) n
  have h2 : (ofFracUp an ad).toRat ^ n ≤ (powUp (ofFracUp an ad) n).toRat := powUp_sound _ n
  have h3 : (powUp (ofFracUp an ad) n).toRat < (powDown (ofFracDown bn bd) n).toRat :=
    fpLt_sound h
  have h4 : (powDown (ofFracDown bn bd) n).toRat ≤ (ofFracDown bn bd).toRat ^ n :=
    powDown_sound _ n
  have h5 : (ofFracDown bn bd).toRat ^ n ≤ ((bn : Rat) / (bd : Rat)) ^ n :=
    rat_pow_le_pow_left (Fp.toRat_nonneg _) (ofFracDown_le bn bd hbd) n
  exact rat_lt_of_lt_of_le (rat_lt_of_le_of_lt (Rat.le_trans h1 h2) h3) (Rat.le_trans h4 h5)

/-! ## Section 3: Exact Root Certificates (`Part A`) & `[Sergeev12-E2]` Refutation -/

/-- Exact `ℚ` root witness for `Eq. (3)` (`59/180`): `(50001/50000)^59 ≤ (125000819439/125000000000)^180`. -/
theorem eq2_root_59_180_cert :
    ((50001 : Rat) / 50000) ^ 59 ≤ ((125000819439 : Rat) / 125000000000) ^ 180 :=
  rat_frac_pow_le_of_fp (by decide) (by decide) 59 180 (by decide)

/-- Helper collapsing `(an / ad) < (bn / bd)` to `an * bd < bn * ad` in `Nat`. -/
theorem rat_frac_lt_of_nat {an ad bn bd : Nat} (had : 0 < ad) (hbd : 0 < bd)
    (h : an * bd < bn * ad) : ((an : Rat) / (ad : Rat)) < ((bn : Rat) / (bd : Rat)) := by
  have had_r : (0 : Rat) < (ad : Rat) := rat_natCast_lt_natCast.mpr had
  have hbd_r : (0 : Rat) < (bd : Rat) := rat_natCast_lt_natCast.mpr hbd
  have hmul : ((an * bd : Nat) : Rat) < ((bn * ad : Nat) : Rat) := rat_natCast_lt_natCast.mpr h
  rw [Rat.natCast_mul, Rat.natCast_mul] at hmul
  have had_ne : (ad : Rat) ≠ 0 := fun h0 => by rw [h0] at had_r; exact Rat.lt_irrefl had_r
  have hbd_ne : (bd : Rat) ≠ 0 := fun h0 => by rw [h0] at hbd_r; exact Rat.lt_irrefl hbd_r
  have hinv := Rat.mul_lt_mul_of_pos_right hmul (rat_inv_pos (Rat.mul_pos had_r hbd_r))
  rw [rat_mul_inv had_ne hbd_ne] at hinv
  have hL : (an : Rat) * (ad : Rat)⁻¹ = (an : Rat) * (bd : Rat) * ((bd : Rat)⁻¹ * (ad : Rat)⁻¹) := by
    rw [Rat.mul_assoc (an : Rat), ← Rat.mul_assoc (bd : Rat), Rat.mul_inv_cancel _ hbd_ne, Rat.one_mul]
  have hR : (bn : Rat) * (bd : Rat)⁻¹ = (bn : Rat) * (ad : Rat) * ((bd : Rat)⁻¹ * (ad : Rat)⁻¹) := by
    rw [Rat.mul_comm ((bd : Rat)⁻¹) ((ad : Rat)⁻¹), Rat.mul_assoc (bn : Rat),
        ← Rat.mul_assoc (ad : Rat), Rat.mul_inv_cancel _ had_ne, Rat.one_mul]
  rw [Rat.div_def, Rat.div_def, hL, hR]
  exact hinv

/-- `[Sergeev12-E2]` Negative witness for the misprinted `Eq. (2)` bounds (`α^2 X_1 + α^2 X_2 + α^3 X_3`
in `A_1` and `α^2 X_4` in `A_2` at `α = 2906/1000`, `p = 59/180` & `p = 1/3`), contrasted with the
true leaf counts `(2/α) X_1 + (2/α) X_2 + (3/α) X_3` and `(2/α) X_4`. -/
theorem eq2_printed_alpha_pow_refutation :
    let α : Rat := 2906 / 1000
    let u1 : Rat := 1 + (2 + α)
    let u2 : Rat := 1 + (2 + α)
    let a1Print : Rat := α ^ 2 + α ^ 2 + α ^ 3 + (2 + 1 / α)
    let a2Print : Rat := α ^ 2 + (3 + 2 / α)
    let a1True : Rat := (2 / α) + (2 / α) + (3 / α) + (2 + 1 / α)
    let a2True : Rat := (2 / α) + (3 + 2 / α)
    (u1 < a1Print ∧ u2 < a2Print ∧ u1 ^ 59 < a1Print ^ 59 ∧ u2 ^ 59 < a2Print ^ 59) ∧
    (a1True < u1 ∧ a2True < u2 ∧ a1True ^ 59 < u1 ^ 59 ∧ a2True ^ 59 < u2 ^ 59) := by
  intro α u1 u2 a1Print a2Print a1True a2True
  have hα : α = ((2906 : Nat) : Rat) / ((1000 : Nat) : Rat) := rfl
  have hdiv1 : ∀ n : Nat, ((n : Nat) : Rat) = ((n : Nat) : Rat) / ((1 : Nat) : Rat) := by
    intro n
    have h1c : ((1 : Nat) : Rat) = 1 := rfl
    rw [Rat.div_def, h1c, rat_inv_one, Rat.mul_one]
  have h1d : (1 : Rat) / (((2906 : Nat) : Rat) / ((1000 : Nat) : Rat)) =
      ((1000 : Nat) : Rat) / ((2906 : Nat) : Rat) := by
    have h1 : (1 : Rat) = ((1 : Nat) : Rat) := rfl
    rw [h1, rat_div_frac (by decide) (by decide), Nat.one_mul]
  have h2d : (2 : Rat) / (((2906 : Nat) : Rat) / ((1000 : Nat) : Rat)) =
      ((2000 : Nat) : Rat) / ((2906 : Nat) : Rat) := by
    have h2 : (2 : Rat) = ((2 : Nat) : Rat) := rfl
    rw [h2, rat_div_frac (by decide) (by decide)]
  have h3d : (3 : Rat) / (((2906 : Nat) : Rat) / ((1000 : Nat) : Rat)) =
      ((3000 : Nat) : Rat) / ((2906 : Nat) : Rat) := by
    have h3 : (3 : Rat) = ((3 : Nat) : Rat) := rfl
    rw [h3, rat_div_frac (by decide) (by decide)]
  have hu : u1 = ((5906 : Nat) : Rat) / ((1000 : Nat) : Rat) := by
    have h1 : (1 : Rat) + (2 : Rat) = ((3 : Nat) : Rat) / ((1 : Nat) : Rat) := by
      have ht : (1 : Rat) + (2 : Rat) = ((3 : Nat) : Rat) :=
        (Rat.natCast_add 1 2).symm
      rw [ht]; exact hdiv1 3
    simp only [u1, hα]
    rw [← Rat.add_assoc, h1, rat_frac_add (by decide) (by decide)]
  have hu2 : u2 = ((5906 : Nat) : Rat) / ((1000 : Nat) : Rat) := hu
  have ha1P : a1Print =
      ((2906 ^ 4 + 2 * 2906 ^ 3 * 1000 + 2 * 2906 * 1000 ^ 3 + 1000 ^ 4 : Nat) : Rat) /
        ((2906 * 1000 ^ 3 : Nat) : Rat) := by
    simp only [a1Print, hα, rat_frac_pow (by decide : 0 < 1000), h1d]
    have h2r : (2 : Rat) = ((2 : Nat) : Rat) / ((1 : Nat) : Rat) := by
      have ht : (2 : Rat) = ((2 : Nat) : Rat) := rfl
      rw [ht]; exact hdiv1 2
    rw [h2r, rat_frac_add (by decide) (by decide), rat_frac_add (by decide) (by decide),
        rat_frac_add (by decide) (by decide), rat_frac_add (by decide) (by decide)]
    exact rat_frac_eq_of_nat (by decide) (by decide) (by decide)
  have ha2P : a2Print =
      ((2906 ^ 3 + 3 * 2906 * 1000 ^ 2 + 2 * 1000 ^ 3 : Nat) : Rat) /
        ((2906 * 1000 ^ 2 : Nat) : Rat) := by
    simp only [a2Print, hα, rat_frac_pow (by decide : 0 < 1000), h2d]
    have h3r : (3 : Rat) = ((3 : Nat) : Rat) / ((1 : Nat) : Rat) := by
      have ht : (3 : Rat) = ((3 : Nat) : Rat) := rfl
      rw [ht]; exact hdiv1 3
    rw [h3r, rat_frac_add (by decide) (by decide), rat_frac_add (by decide) (by decide)]
  have ha1T : a1True = ((13812 : Nat) : Rat) / ((2906 : Nat) : Rat) := by
    simp only [a1True, hα, h1d, h2d, h3d]
    have h2r : (2 : Rat) = ((2 : Nat) : Rat) / ((1 : Nat) : Rat) := by
      have ht : (2 : Rat) = ((2 : Nat) : Rat) := rfl
      rw [ht]; exact hdiv1 2
    rw [h2r, rat_frac_add (by decide) (by decide), rat_frac_add (by decide) (by decide),
        rat_frac_add (by decide) (by decide), rat_frac_add (by decide) (by decide)]
    exact rat_frac_eq_of_nat (by decide) (by decide) (by decide)
  have ha2T : a2True = ((12718 : Nat) : Rat) / ((2906 : Nat) : Rat) := by
    simp only [a2True, hα, h2d]
    have h3r : (3 : Rat) = ((3 : Nat) : Rat) / ((1 : Nat) : Rat) := by
      have ht : (3 : Rat) = ((3 : Nat) : Rat) := rfl
      rw [ht]; exact hdiv1 3
    rw [h3r, rat_frac_add (by decide) (by decide), rat_frac_add (by decide) (by decide)]
    exact rat_frac_eq_of_nat (by decide) (by decide) (by decide)
  rw [hu, hu2, ha1P, ha2P, ha1T, ha2T]
  refine ⟨⟨rat_frac_lt_of_nat (by decide) (by decide) (by decide),
           rat_frac_lt_of_nat (by decide) (by decide) (by decide),
           rat_frac_pow_lt_of_fp (by decide) (by decide) 59 (by decide),
           rat_frac_pow_lt_of_fp (by decide) (by decide) 59 (by decide)⟩,
          ⟨rat_frac_lt_of_nat (by decide) (by decide) (by decide),
           rat_frac_lt_of_nat (by decide) (by decide) (by decide),
           rat_frac_pow_lt_of_fp (by decide) (by decide) 59 (by decide),
           rat_frac_pow_lt_of_fp (by decide) (by decide) 59 (by decide)⟩⟩

/-- Exact `ℚ` root witness for `Eq. (5)` (`SFA_5`, `130/591`): `q^130 ≤ λ^591`. -/
theorem sfa5_root_130_591_cert :
    ((20001 : Rat) / 20000) ^ 130 ≤ ((500005499047 : Rat) / 500000000000) ^ 591 :=
  rat_frac_pow_le_of_fp (by decide) (by decide) 130 591 (by decide)

/-- Exact `ℚ` root witness for `Eq. (8)` (`SFA_7`, `54/245`): `q^54 ≤ λ^245`. -/
theorem sfa7_root_54_245_cert :
    ((2001 : Rat) / 2000) ^ 54 ≤ ((100011018261 : Rat) / 100000000000) ^ 245 :=
  rat_frac_pow_le_of_fp (by decide) (by decide) 54 245 (by decide)

/-- Exact `ℚ` root witness for `M_3` (`61/136`): `q^61 ≤ λ^136` and `ν^136 ≤ 2^61`. -/
theorem m3_root_61_136_cert :
    ((1001 : Rat) / 1000) ^ 61 ≤ ((1000448405801 : Rat) / 1000000000000) ^ 136 ∧
    ((1364648514799 : Rat) / 1000000000000) ^ 136 ≤ (2 : Rat) ^ 61 :=
  ⟨rat_frac_pow_le_of_fp (by decide) (by decide) 61 136 (by decide),
   by
     have h2 : (2 : Rat) = ((2 : Nat) : Rat) / ((1 : Nat) : Rat) := by
       have h1c : ((1 : Nat) : Rat) = 1 := rfl
       have h2c : (2 : Rat) = ((2 : Nat) : Rat) := rfl
       rw [h2c, Rat.div_def, h1c, rat_inv_one, Rat.mul_one]
     rw [h2]
     exact rat_frac_pow_le_of_fp (by decide) (by decide) 136 61 (by decide)⟩

/-- Exact `ℚ` root witness for `M_4` (`61/233`): `q^61 ≤ λ^233` and `ν^233 ≤ 2^61`. -/
theorem m4_root_61_233_cert :
    ((501 : Rat) / 500) ^ 61 ≤ ((500261609537 : Rat) / 500000000000) ^ 233 ∧
    ((1198975829307 : Rat) / 1000000000000) ^ 233 ≤ (2 : Rat) ^ 61 :=
  ⟨rat_frac_pow_le_of_fp (by decide) (by decide) 61 233 (by decide),
   by
     have h2 : (2 : Rat) = ((2 : Nat) : Rat) / ((1 : Nat) : Rat) := by
       have h1c : ((1 : Nat) : Rat) = 1 := rfl
       have h2c : (2 : Rat) = ((2 : Nat) : Rat) := rfl
       rw [h2c, Rat.div_def, h1c, rat_inv_one, Rat.mul_one]
     rw [h2]
     exact rat_frac_pow_le_of_fp (by decide) (by decide) 233 61 (by decide)⟩

/-! ### Part B: `Fp`-Certified Row Weights & Multi-Column Conservation Bounds -/

/-- Recursive `ℚ` list sum using only core `Init` operations. -/
def listRatSum : List Rat → Rat
  | [] => 0
  | x :: xs => x + listRatSum xs

/-- Recursive upward-rounded `Fp` list sum. -/
def fpSumUpList : List Fp → Fp
  | [] => ⟨0, 0⟩
  | x :: xs => addUp x (fpSumUpList xs)

/-- Soundness of `fpSumUpList`: exact rational sum is bounded above by `(fpSumUpList xs).toRat`. -/
theorem listRatSum_le_fpSumUpList (xs : List Fp) :
    listRatSum (xs.map Fp.toRat) ≤ (fpSumUpList xs).toRat := by
  induction xs with
  | nil => simp [listRatSum, fpSumUpList, Fp.toRat]
  | cons x xs ih =>
    simp only [List.map, listRatSum, fpSumUpList]
    exact Rat.le_trans (rat_add_le_add_left x.toRat ih) (addUp_sound x (fpSumUpList xs))

/-- Recursive downward-rounded `Fp` list sum. -/
def fpSumDownList : List Fp → Fp
  | [] => ⟨0, 0⟩
  | x :: xs => addDown x (fpSumDownList xs)

/-- Soundness of `fpSumDownList`: `(fpSumDownList xs).toRat` bounds exact rational sum from below. -/
theorem fpSumDownList_le_listRatSum (xs : List Fp) :
    (fpSumDownList xs).toRat ≤ listRatSum (xs.map Fp.toRat) := by
  induction xs with
  | nil => simp [listRatSum, fpSumDownList, Fp.toRat]
  | cons x xs ih =>
    simp only [List.map, listRatSum, fpSumDownList]
    exact Rat.le_trans (addDown_sound x (fpSumDownList xs)) (rat_add_le_add_left x.toRat ih)

/-- Single pairwise upward addition pass halving list length for shallow kernel reduction. -/
def fpSumUpPairs : List Fp → List Fp
  | [] => []
  | [x] => [x]
  | x :: y :: xs => addUp x y :: fpSumUpPairs xs

/-- Soundness of `fpSumUpPairs`. -/
theorem listRatSum_le_fpSumUpPairs (xs : List Fp) :
    listRatSum (xs.map Fp.toRat) ≤ listRatSum ((fpSumUpPairs xs).map Fp.toRat) := by
  match xs with
  | [] => simp [fpSumUpPairs, listRatSum]
  | [x] => simp [fpSumUpPairs, listRatSum]
  | x :: y :: xs =>
    simp only [fpSumUpPairs, List.map, listRatSum]
    rw [← Rat.add_assoc x.toRat y.toRat]
    exact rat_add_le_add (addUp_sound x y) (listRatSum_le_fpSumUpPairs xs)

/-- Shallow binary-tree upward `Fp` sum using `4` pairwise reduction passes. -/
def fpSumUpFast (xs : List Fp) : Fp :=
  fpSumUpList (fpSumUpPairs (fpSumUpPairs (fpSumUpPairs (fpSumUpPairs xs))))

/-- Soundness of `fpSumUpFast`. -/
theorem listRatSum_le_fpSumUpFast (xs : List Fp) :
    listRatSum (xs.map Fp.toRat) ≤ (fpSumUpFast xs).toRat :=
  Rat.le_trans (listRatSum_le_fpSumUpPairs _)
    (Rat.le_trans (listRatSum_le_fpSumUpPairs _)
      (Rat.le_trans (listRatSum_le_fpSumUpPairs _)
        (Rat.le_trans (listRatSum_le_fpSumUpPairs _) (listRatSum_le_fpSumUpList _))))

/-- Single pairwise downward addition pass halving list length for shallow kernel reduction. -/
def fpSumDownPairs : List Fp → List Fp
  | [] => []
  | [x] => [x]
  | x :: y :: xs => addDown x y :: fpSumDownPairs xs

/-- Soundness of `fpSumDownPairs`. -/
theorem fpSumDownPairs_sound (xs : List Fp) :
    listRatSum ((fpSumDownPairs xs).map Fp.toRat) ≤ listRatSum (xs.map Fp.toRat) := by
  match xs with
  | [] => simp [fpSumDownPairs, listRatSum]
  | [x] => simp [fpSumDownPairs, listRatSum]
  | x :: y :: xs =>
    simp only [fpSumDownPairs, List.map, listRatSum]
    rw [← Rat.add_assoc x.toRat y.toRat]
    exact rat_add_le_add (addDown_sound x y) (fpSumDownPairs_sound xs)

/-- Shallow binary-tree downward `Fp` sum using `4` pairwise reduction passes. -/
def fpSumDownFast (xs : List Fp) : Fp :=
  fpSumDownList (fpSumDownPairs (fpSumDownPairs (fpSumDownPairs (fpSumDownPairs xs))))

/-- Soundness of `fpSumDownFast`. -/
theorem fpSumDownFast_sound (xs : List Fp) :
    (fpSumDownFast xs).toRat ≤ listRatSum (xs.map Fp.toRat) :=
  Rat.le_trans (fpSumDownList_le_listRatSum _)
    (Rat.le_trans (fpSumDownPairs_sound _)
      (Rat.le_trans (fpSumDownPairs_sound _)
        (Rat.le_trans (fpSumDownPairs_sound _) (fpSumDownPairs_sound _))))

/-- Map nonnegativity on `Rat`: if every term satisfies `a ≤ b` then `listRatSum` respects `≤`. -/
theorem listRatSum_le_listRatSum {α : Type} (xs : List α) (f g : α → Rat)
    (h : ∀ a ∈ xs, f a ≤ g a) :
    listRatSum (xs.map f) ≤ listRatSum (xs.map g) := by
  induction xs with
  | nil => simp [listRatSum]
  | cons a xs ih =>
    simp only [List.map, listRatSum]
    exact rat_add_le_add (h a (List.Mem.head _)) (ih fun b hb => h b (List.Mem.tail _ hb))

/-- Factor out a constant nonneg multiplier `c` on the left of `listRatSum`. -/
theorem listRatSum_mul_left {α : Type} (c : Rat) (xs : List α) (f : α → Rat) :
    c * listRatSum (xs.map f) = listRatSum (xs.map (fun a => c * f a)) := by
  induction xs with
  | nil => simp [listRatSum, Rat.mul_zero]
  | cons a xs ih =>
    simp only [List.map, listRatSum, Rat.mul_add, ih]

/-- Factor out a constant multiplier `c` on the right of `listRatSum`. -/
theorem listRatSum_mul_right {α : Type} (xs : List α) (f : α → Rat) (c : Rat) :
    listRatSum (xs.map f) * c = listRatSum (xs.map (fun a => f a * c)) := by
  induction xs with
  | nil => simp [listRatSum, Rat.zero_mul]
  | cons a xs ih =>
    simp only [List.map, listRatSum, Rat.add_mul, ih]

/-- Product of inequalities on nonnegative rationals. -/
theorem rat_mul_le_mul {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hab hc)
    (Rat.mul_le_mul_of_nonneg_left hcd (Rat.le_trans ha hab))

/-- `(a⁻¹) ^ n = (a ^ n)⁻¹` on `ℚ` when `a ≠ 0`. -/
theorem rat_inv_pow {a : Rat} (ha : a ≠ 0) (n : Nat) : (a⁻¹) ^ n = (a ^ n)⁻¹ := by
  induction n with
  | zero => simp [Rat.pow_zero, rat_inv_one]
  | succ n ih =>
    have hne : a ^ n ≠ 0 := by
      clear ih
      induction n with
      | zero => simp [Rat.pow_zero]
      | succ m ihm => rw [Rat.pow_succ]; exact rat_mul_ne_zero ihm ha
    rw [Rat.pow_succ, Rat.pow_succ, ih, rat_mul_inv hne ha, Rat.mul_comm]

/-- Distribute addition inside `listRatSum`. -/
theorem listRatSum_add {α : Type} (xs : List α) (f g : α → Rat) :
    listRatSum (xs.map fun a => f a + g a) =
      listRatSum (xs.map f) + listRatSum (xs.map g) := by
  induction xs with
  | nil => simp [listRatSum, Rat.add_zero]
  | cons a xs ih =>
    simp only [List.map, listRatSum, ih]
    rw [Rat.add_assoc, ← Rat.add_assoc (g a), Rat.add_comm (g a) (listRatSum (xs.map f)),
        Rat.add_assoc, ← Rat.add_assoc]

/-- Distribute `(Nat.cast)` over `listSum` into `listRatSum`. -/
theorem natCast_listSum {α : Type} (xs : List α) (f : α → Nat) :
    ((listSum xs f : Nat) : Rat) = listRatSum (xs.map fun a => ((f a : Nat) : Rat)) := by
  induction xs with
  | nil =>
    simp only [listSum_nil, List.map, listRatSum]
    rfl
  | cons a xs ih =>
    simp only [listSum_cons, List.map, listRatSum, Rat.natCast_add, ih]

/-- Minimum integer helper over a shift list, bounded above by `0`. -/
def minShift : List (Nat × Nat × Int) → Int
  | [] => 0
  | (_, _, s) :: xs => min s (minShift xs)

/-- `minShift xs ≤ s` for every member `(c, m, s) ∈ xs`. -/
theorem minShift_le {xs : List (Nat × Nat × Int)} {c m : Nat} {s : Int}
    (h : (c, m, s) ∈ xs) : minShift xs ≤ s := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rcases a with ⟨c', m', s'⟩
    simp only [minShift]
    cases h with
    | head => omega
    | tail _ hmem =>
      have := ih hmem
      omega

/-- Maximum integer helper over a shift list, bounded below by `0`. -/
def maxShift : List (Nat × Nat × Int) → Int
  | [] => 0
  | (_, _, s) :: xs => max s (maxShift xs)

/-- `s ≤ maxShift xs` for every member `(c, m, s) ∈ xs`. -/
theorem le_maxShift {xs : List (Nat × Nat × Int)} {c m : Nat} {s : Int}
    (h : (c, m, s) ∈ xs) : s ≤ maxShift xs := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rcases a with ⟨c', m', s'⟩
    simp only [maxShift]
    cases h with
    | head => omega
    | tail _ hmem =>
      have := ih hmem
      omega

/-- Sum of outer consumer coefficients (total maximum floor discretization loss). -/
def consCoeffSum : List (Nat × Nat × Int) → Nat
  | [] => 0
  | (c, _, _) :: xs => c + consCoeffSum xs

/-- Distribute `(Nat.cast)` over `consCoeffSum`. -/
theorem natCast_consCoeffSum (cons : List (Nat × Nat × Int)) :
    ((consCoeffSum cons : Nat) : Rat) = listRatSum (cons.map fun (c, _, _) => (c : Rat)) := by
  induction cons with
  | nil =>
    simp only [consCoeffSum, List.map, listRatSum]
    rfl
  | cons a cs ih =>
    rcases a with ⟨c, m, s⟩
    simp only [consCoeffSum, List.map, listRatSum, Rat.natCast_add, ih]

/-- Integer floor of `(multG * G0 * lamDen^L) / lamNum^L`. -/
def gateCount (multG G0 lamNum lamDen L : Nat) : Nat :=
  (multG * G0 * lamDen ^ L) / lamNum ^ L

/-- `Fp` checker for shifted conservation `(∑ prod (c*m)*lam^s + mNum/mDen) < ∑ cons (c*m)*lam^{-s}`. -/
def fpShiftConsCheck (lamNum lamDen : Nat)
    (prod cons : List (Nat × Nat × Int)) (mNum mDen : Nat) : Bool :=
  let base : Nat := max (-minShift prod).toNat (maxShift cons).toNat
  let lamUp := ofFracUp lamNum lamDen
  let lamDn := ofFracDown lamNum lamDen
  let prodTerms := prod.map fun (c, m, s) =>
    if c * m == 1 then powUp lamUp ((base : Int) + s).toNat
    else mulUp (ofFracUp (c * m) 1) (powUp lamUp ((base : Int) + s).toNat)
  let marginTerm := mulUp (ofFracUp mNum mDen) (powUp lamUp base)
  let consTerms := cons.map fun (c, m, s) =>
    if c * m == 1 then powDown lamDn ((base : Int) - s).toNat
    else mulDown (ofFracDown (c * m) 1) (powDown lamDn ((base : Int) - s).toNat)
  fpLt (fpSumUpFast (marginTerm :: prodTerms)) (fpSumDownFast consTerms)

/-- Soundness of `fpShiftConsCheck`: proves both conservation and margin subtraction on exact `gateCount` sums. -/
theorem fpShiftConsCheck_sound (lamNum lamDen : Nat)
    (prod cons : List (Nat × Nat × Int)) (mNum mDen G0 W slackNat : Nat)
    (hden : 0 < lamDen) (hnum : 0 < lamNum) (hmd : 0 < mDen) (hG0 : 0 < G0)
    (hcheck : fpShiftConsCheck lamNum lamDen prod cons mNum mDen = true)
    (hprod_ge : ∀ c m s, (c, m, s) ∈ prod → (0 : Int) ≤ (W : Int) - s)
    (hcons_ge : ∀ c m s, (c, m, s) ∈ cons → (0 : Int) ≤ (W : Int) + s)
    (hslack : ((consCoeffSum cons + slackNat : Nat) : Rat) ≤
      ((mNum : Rat) / (mDen : Rat)) * ((G0 : Rat) * ((lamDen : Rat) / (lamNum : Rat)) ^ W)) :
    listSum prod (fun (c, m, s) => c * gateCount m G0 lamNum lamDen ((W : Int) - s).toNat) + slackNat ≤
      listSum cons (fun (c, m, s) => c * gateCount m G0 lamNum lamDen ((W : Int) + s).toNat) := by
  dsimp only [fpShiftConsCheck] at hcheck
  have hfp := fpLt_sound hcheck
  let base : Nat := max (-minShift prod).toNat (maxShift cons).toNat
  let lam : Rat := (lamNum : Rat) / (lamDen : Rat)
  let lamInv : Rat := (lamDen : Rat) / (lamNum : Rat)
  have hden_r : (0 : Rat) < (lamDen : Rat) := rat_natCast_lt_natCast.mpr hden
  have hnum_r : (0 : Rat) < (lamNum : Rat) := rat_natCast_lt_natCast.mpr hnum
  have hlam_pos : 0 < lam := rat_div_pos hnum_r hden_r
  have hlam_ne : lam ≠ 0 := fun h0 => by rw [h0] at hlam_pos; exact Rat.lt_irrefl hlam_pos
  have hlamInv_pos : 0 < lamInv := rat_div_pos hden_r hnum_r
  have hlam_mul : lam * lamInv = 1 := by
    have hden_ne : (lamDen : Rat) ≠ 0 := fun h0 => by rw [h0] at hden_r; exact Rat.lt_irrefl hden_r
    have hnum_ne : (lamNum : Rat) ≠ 0 := fun h0 => by rw [h0] at hnum_r; exact Rat.lt_irrefl hnum_r
    simp only [lam, lamInv, Rat.div_def]
    rw [Rat.mul_assoc (lamNum : Rat), ← Rat.mul_assoc (lamDen : Rat)⁻¹ (lamDen : Rat),
        Rat.mul_comm (lamDen : Rat)⁻¹ (lamDen : Rat), Rat.mul_inv_cancel _ hden_ne,
        Rat.one_mul, Rat.mul_inv_cancel _ hnum_ne]
  have hlamInv_zpow_shift : ∀ (L : Nat) (s : Int), (0 : Int) ≤ (L : Int) + s →
      lamInv ^ ((L : Int) + s).toNat = lamInv ^ L * lam ^ (-s) := by
    intro L s hnonneg
    have h1 : (((L : Int) + s).toNat : Int) = (L : Int) + s := Int.toNat_of_nonneg hnonneg
    have hlinv_eq : lamInv = lam⁻¹ := by
      apply rat_eq_of_mul_eq_right hlam_ne
      rw [Rat.mul_comm, hlam_mul, Rat.mul_comm, Rat.mul_inv_cancel _ hlam_ne]
    have hinv_zpow : ∀ z : Int, (lam⁻¹) ^ z = lam ^ (-z) := by
      intro z
      cases z with
      | ofNat k =>
        have hk : Int.ofNat k = (k : Int) := rfl
        rw [hk, Rat.zpow_natCast, Rat.zpow_neg, Rat.zpow_natCast, rat_inv_pow hlam_ne]
      | negSucc k =>
        have hk : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
        rw [hk, Rat.zpow_neg, Rat.zpow_natCast, Int.neg_neg, Rat.zpow_natCast,
            rat_inv_pow hlam_ne, Rat.inv_inv]
    rw [← Rat.zpow_natCast lamInv ((L : Int) + s).toNat, h1, ← Rat.zpow_natCast lamInv L,
        hlinv_eq, hinv_zpow, hinv_zpow, ← rat_zpow_add hlam_ne]
    congr 1; omega
  have hlamUp_le : lam ≤ (ofFracUp lamNum lamDen).toRat := le_ofFracUp lamNum lamDen hden
  have hlamDn_le : (ofFracDown lamNum lamDen).toRat ≤ lam := ofFracDown_le lamNum lamDen hden
  have hlam0 : 0 ≤ lam := Rat.le_of_lt hlam_pos
  have h1_one : (1 : Nat) > 0 := by decide
  have hprod_bound :
      listRatSum (prod.map fun (c, m, s) =>
        ((c * m : Nat) : Rat) * lam ^ ((base : Int) + s)) ≤
      listRatSum ((prod.map fun (c, m, s) =>
        if c * m == 1 then powUp (ofFracUp lamNum lamDen) ((base : Int) + s).toNat
        else mulUp (ofFracUp (c * m) 1) (powUp (ofFracUp lamNum lamDen) ((base : Int) + s).toNat)).map
        Fp.toRat) := by
    rw [List.map_map]
    apply listRatSum_le_listRatSum
    intro ⟨c, m, s⟩ hmem
    dsimp only at hmem ⊢
    simp only [Function.comp_apply]
    have hms := minShift_le hmem
    have hnonneg : (0 : Int) ≤ (base : Int) + s := by omega
    have heq : ((base : Int) + s).toNat = (base : Int) + s := Int.toNat_of_nonneg hnonneg
    have hzp : lam ^ ((base : Int) + s) = lam ^ ((base : Int) + s).toNat := by
      rw [← Rat.zpow_natCast, heq]
    have hp_le : lam ^ ((base : Int) + s).toNat ≤
        (powUp (ofFracUp lamNum lamDen) ((base : Int) + s).toNat).toRat :=
      Rat.le_trans (rat_pow_le_pow_left hlam0 hlamUp_le _) (powUp_sound _ _)
    by_cases hcm : c * m = 1
    · have hcm_b : (c * m == 1) = true := beq_iff_eq.mpr hcm
      simp only [hcm_b]
      rw [hzp, hcm]
      have h1c : ((1 : Nat) : Rat) = 1 := rfl
      rwa [h1c, Rat.one_mul]
    · have hcm_b : (c * m == 1) = false := beq_false_of_ne hcm
      simp only [hcm_b, Bool.false_eq_true, ↓reduceIte]
      have hc_le : ((c * m : Nat) : Rat) ≤ (ofFracUp (c * m) 1).toRat := by
        have hc1 : ((c * m : Nat) : Rat) = ((c * m : Nat) : Rat) / ((1 : Nat) : Rat) := by
          have h1c : ((1 : Nat) : Rat) = 1 := rfl
          rw [Rat.div_def, h1c, rat_inv_one, Rat.mul_one]
        rw [hc1]
        exact le_ofFracUp (c * m) 1 h1_one
      have hmul_le := rat_mul_le_mul hc_le hp_le
        (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) (Rat.pow_nonneg hlam0)
      rw [hzp]
      exact Rat.le_trans hmul_le (mulUp_sound _ _)
  have hcons_bound :
      listRatSum ((cons.map fun (c, m, s) =>
        if c * m == 1 then powDown (ofFracDown lamNum lamDen) ((base : Int) - s).toNat
        else mulDown (ofFracDown (c * m) 1) (powDown (ofFracDown lamNum lamDen) ((base : Int) - s).toNat)).map
        Fp.toRat) ≤
      listRatSum (cons.map fun (c, m, s) =>
        ((c * m : Nat) : Rat) * lam ^ ((base : Int) - s)) := by
    rw [List.map_map]
    apply listRatSum_le_listRatSum
    intro ⟨c, m, s⟩ hmem
    dsimp only at hmem ⊢
    simp only [Function.comp_apply]
    have hms := le_maxShift hmem
    have hnonneg : (0 : Int) ≤ (base : Int) - s := by omega
    have heq : ((base : Int) - s).toNat = (base : Int) - s := Int.toNat_of_nonneg hnonneg
    have hzp : lam ^ ((base : Int) - s) = lam ^ ((base : Int) - s).toNat := by
      rw [← Rat.zpow_natCast, heq]
    have hp_le : (powDown (ofFracDown lamNum lamDen) ((base : Int) - s).toNat).toRat ≤
        lam ^ ((base : Int) - s).toNat :=
      Rat.le_trans (powDown_sound _ _) (rat_pow_le_pow_left (Fp.toRat_nonneg _) hlamDn_le _)
    by_cases hcm : c * m = 1
    · have hcm_b : (c * m == 1) = true := beq_iff_eq.mpr hcm
      simp only [hcm_b]
      rw [hzp, hcm]
      have h1c : ((1 : Nat) : Rat) = 1 := rfl
      rwa [h1c, Rat.one_mul]
    · have hcm_b : (c * m == 1) = false := beq_false_of_ne hcm
      simp only [hcm_b, Bool.false_eq_true, ↓reduceIte]
      have hc_le : (ofFracDown (c * m) 1).toRat ≤ ((c * m : Nat) : Rat) := by
        have hc1 : ((c * m : Nat) : Rat) = ((c * m : Nat) : Rat) / ((1 : Nat) : Rat) := by
          have h1c : ((1 : Nat) : Rat) = 1 := rfl
          rw [Rat.div_def, h1c, rat_inv_one, Rat.mul_one]
        rw [hc1]
        exact ofFracDown_le (c * m) 1 h1_one
      have hmul_le := rat_mul_le_mul hc_le hp_le (Fp.toRat_nonneg _) (Fp.toRat_nonneg _)
      rw [hzp]
      exact Rat.le_trans (mulDown_sound _ _) hmul_le
  have hm_le : ((mNum : Rat) / (mDen : Rat)) * lam ^ (base : Int) ≤
      (mulUp (ofFracUp mNum mDen) (powUp (ofFracUp lamNum lamDen) base)).toRat := by
    have h1 := le_ofFracUp mNum mDen hmd
    have h2 := Rat.le_trans (rat_pow_le_pow_left hlam0 hlamUp_le base) (powUp_sound _ base)
    have h0m : 0 ≤ (mNum : Rat) / (mDen : Rat) :=
      rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) (rat_natCast_lt_natCast.mpr hmd)
    have h3 := rat_mul_le_mul h1 h2 h0m (Rat.pow_nonneg hlam0)
    rw [Rat.zpow_natCast]
    exact Rat.le_trans h3 (mulUp_sound _ _)
  have hfp_up := listRatSum_le_fpSumUpFast
    (mulUp (ofFracUp mNum mDen) (powUp (ofFracUp lamNum lamDen) base) ::
      prod.map fun (c, m, s) =>
        if c * m == 1 then powUp (ofFracUp lamNum lamDen) ((base : Int) + s).toNat
        else mulUp (ofFracUp (c * m) 1) (powUp (ofFracUp lamNum lamDen) ((base : Int) + s).toNat))
  have hfp_dn := fpSumDownFast_sound
    (cons.map fun (c, m, s) =>
      if c * m == 1 then powDown (ofFracDown lamNum lamDen) ((base : Int) - s).toNat
      else mulDown (ofFracDown (c * m) 1) (powDown (ofFracDown lamNum lamDen) ((base : Int) - s).toNat))
  simp only [List.map, listRatSum] at hfp_up
  have hrat_strict :
      ((mNum : Rat) / (mDen : Rat)) * lam ^ (base : Int) +
        listRatSum (prod.map fun (c, m, s) => ((c * m : Nat) : Rat) * lam ^ ((base : Int) + s)) <
      listRatSum (cons.map fun (c, m, s) => ((c * m : Nat) : Rat) * lam ^ ((base : Int) - s)) :=
    rat_lt_of_le_of_lt (rat_add_le_add hm_le hprod_bound)
      (rat_lt_of_lt_of_le (rat_lt_of_le_of_lt hfp_up hfp) (Rat.le_trans hfp_dn hcons_bound))
  have hlam_base_inv_pos : 0 < lam ^ (-(base : Int)) := by
    rw [Rat.zpow_neg, Rat.zpow_natCast]
    exact rat_inv_pos (Rat.pow_pos hlam_pos)
  have hscaled := Rat.mul_lt_mul_of_pos_left hrat_strict hlam_base_inv_pos
  have hlam_neg_base : ∀ e : Int, lam ^ (-(base : Int)) * lam ^ ((base : Int) + e) = lam ^ e := by
    intro e
    rw [← rat_zpow_add hlam_ne]
    congr 1; omega
  have hlam_neg_base0 : lam ^ (-(base : Int)) * lam ^ (base : Int) = 1 := by
    have hzero : -(base : Int) + (base : Int) = 0 := by omega
    rw [← rat_zpow_add hlam_ne, hzero, Rat.zpow_zero]
  rw [Rat.mul_add, ← Rat.mul_assoc, Rat.mul_comm (lam ^ (-(base : Int))) ((mNum : Rat) / (mDen : Rat)),
      Rat.mul_assoc, hlam_neg_base0, Rat.mul_one, listRatSum_mul_left, listRatSum_mul_left] at hscaled
  have hscaled' :
      ((mNum : Rat) / (mDen : Rat)) +
        listRatSum (prod.map fun (c, m, s) => ((c * m : Nat) : Rat) * lam ^ s) <
      listRatSum (cons.map fun (c, m, s) => ((c * m : Nat) : Rat) * lam ^ (-s)) := by
    have hL_eq :
        listRatSum (prod.map (fun a => lam ^ (-(base : Int)) *
          ((a.1 * a.2.1 : Nat) : Rat) * lam ^ ((base : Int) + a.2.2))) =
        listRatSum (prod.map fun (c, m, s) => ((c * m : Nat) : Rat) * lam ^ s) := by
      congr 1
      apply List.map_congr_left
      intro ⟨c, m, s⟩ _
      dsimp only
      rw [Rat.mul_comm (lam ^ (-(base : Int))), Rat.mul_assoc, hlam_neg_base s]
    have hR_eq :
        listRatSum (cons.map (fun a => lam ^ (-(base : Int)) *
          ((a.1 * a.2.1 : Nat) : Rat) * lam ^ ((base : Int) - a.2.2))) =
        listRatSum (cons.map fun (c, m, s) => ((c * m : Nat) : Rat) * lam ^ (-s)) := by
      congr 1
      apply List.map_congr_left
      intro ⟨c, m, s⟩ _
      dsimp only
      have hsub : (base : Int) - s = (base : Int) + (-s) := by omega
      rw [Rat.mul_comm (lam ^ (-(base : Int))), Rat.mul_assoc, hsub, hlam_neg_base (-s)]
    have hL0 :
        listRatSum (prod.map (fun a => lam ^ (-(base : Int)) *
          (((a.1 * a.2.1 : Nat) : Rat) * lam ^ ((base : Int) + a.2.2)))) =
        listRatSum (prod.map (fun a => lam ^ (-(base : Int)) *
          ((a.1 * a.2.1 : Nat) : Rat) * lam ^ ((base : Int) + a.2.2))) := by
      congr 1; apply List.map_congr_left; intro a _; exact (Rat.mul_assoc _ _ _).symm
    have hR0 :
        listRatSum (cons.map (fun a => lam ^ (-(base : Int)) *
          (((a.1 * a.2.1 : Nat) : Rat) * lam ^ ((base : Int) - a.2.2)))) =
        listRatSum (cons.map (fun a => lam ^ (-(base : Int)) *
          ((a.1 * a.2.1 : Nat) : Rat) * lam ^ ((base : Int) - a.2.2))) := by
      congr 1; apply List.map_congr_left; intro a _; exact (Rat.mul_assoc _ _ _).symm
    rwa [hL0, hR0, hL_eq, hR_eq] at hscaled
  let gW : Rat := (G0 : Rat) * lamInv ^ W
  have hgW_pos : 0 < gW :=
    Rat.mul_pos (rat_natCast_lt_natCast.mpr hG0) (Rat.pow_pos hlamInv_pos)
  have hscaledW := Rat.mul_lt_mul_of_pos_right hscaled' hgW_pos
  rw [Rat.add_mul, listRatSum_mul_right, listRatSum_mul_right] at hscaledW
  have hprod_nat :
      ((listSum prod fun (c, m, s) => c * gateCount m G0 lamNum lamDen ((W : Int) - s).toNat :
          Nat) : Rat) ≤
      listRatSum (prod.map fun a => ((a.1 * a.2.1 : Nat) : Rat) * lam ^ a.2.2 * gW) := by
    rw [natCast_listSum]
    apply listRatSum_le_listRatSum
    intro ⟨c, m, s⟩ hmem
    dsimp only
    have hWge := hprod_ge c m s hmem
    have hdiv := (nat_div_pow_bounds (m * G0) lamNum lamDen ((W : Int) - s).toNat hden hnum).1
    have hmul := Rat.mul_le_mul_of_nonneg_left hdiv
      (Rat.natCast_le_natCast.mpr (Nat.zero_le c))
    have hsh := hlamInv_zpow_shift W (-s) (by omega)
    have heq_sub : (W : Int) + (-s) = (W : Int) - s := by omega
    rw [heq_sub] at hsh
    rw [hsh] at hmul
    simp only [gateCount, Rat.natCast_mul] at hmul ⊢
    calc
      (c : Rat) * (((m * G0 * lamDen ^ ((W : Int) - s).toNat / lamNum ^ ((W : Int) - s).toNat :
          Nat) : Rat))
          ≤ (c : Rat) * (((m : Rat) * (G0 : Rat)) * (lamInv ^ W * lam ^ (- -s))) := by
            simpa [Rat.natCast_mul] using hmul
      _ = ((c : Rat) * (m : Rat)) * lam ^ s * gW := by
            rw [Int.neg_neg]
            simp only [gW, Rat.mul_assoc]
            congr 1
            rw [Rat.mul_comm (lam ^ s) ((G0 : Rat) * lamInv ^ W),
                ← Rat.mul_assoc (G0 : Rat) (lamInv ^ W) (lam ^ s)]
  have hcons_nat :
      listRatSum (cons.map fun a => ((a.1 * a.2.1 : Nat) : Rat) * lam ^ (-a.2.2) * gW) ≤
      ((listSum cons fun (c, m, s) => c * gateCount m G0 lamNum lamDen ((W : Int) + s).toNat :
          Nat) : Rat) + ((consCoeffSum cons : Nat) : Rat) := by
    rw [natCast_listSum, natCast_consCoeffSum, ← listRatSum_add]
    apply listRatSum_le_listRatSum
    intro ⟨c, m, s⟩ hmem
    dsimp only
    have hWge := hcons_ge c m s hmem
    have hdiv := Rat.le_of_lt
      (nat_div_pow_bounds (m * G0) lamNum lamDen ((W : Int) + s).toNat hden hnum).2
    have hmul := Rat.mul_le_mul_of_nonneg_left hdiv
      (Rat.natCast_le_natCast.mpr (Nat.zero_le c))
    have hsh := hlamInv_zpow_shift W s hWge
    rw [hsh] at hmul
    simp only [gateCount, Rat.natCast_mul, Rat.mul_add, Rat.mul_one] at hmul ⊢
    calc
      ((c : Rat) * (m : Rat)) * lam ^ (-s) * gW
          = (c : Rat) * (((m : Rat) * (G0 : Rat)) * (lamInv ^ W * lam ^ (-s))) := by
            simp only [gW, Rat.mul_assoc]
            congr 1
            rw [Rat.mul_comm (lam ^ (-s)) ((G0 : Rat) * lamInv ^ W),
                ← Rat.mul_assoc (G0 : Rat) (lamInv ^ W) (lam ^ (-s))]
      _ ≤ (c : Rat) *
            ((m * G0 * lamDen ^ ((W : Int) + s).toNat / lamNum ^ ((W : Int) + s).toNat :
              Nat) : Rat) + (c : Rat) := by
            simpa [Rat.natCast_mul] using hmul
  have hP_lt :
      ((listSum prod (fun (c, m, s) => c * gateCount m G0 lamNum lamDen ((W : Int) - s).toNat) +
          slackNat + consCoeffSum cons : Nat) : Rat) <
      ((listSum cons (fun (c, m, s) => c * gateCount m G0 lamNum lamDen ((W : Int) + s).toNat) +
          consCoeffSum cons : Nat) : Rat) := by
    have hL1 :
        ((listSum prod (fun (c, m, s) => c * gateCount m G0 lamNum lamDen ((W : Int) - s).toNat) +
            slackNat + consCoeffSum cons : Nat) : Rat) ≤
        ((mNum : Rat) / (mDen : Rat)) * gW +
          listRatSum (prod.map fun a => ((a.1 * a.2.1 : Nat) : Rat) * lam ^ a.2.2 * gW) := by
      have hnat_sw :
          listSum prod (fun (c, m, s) => c * gateCount m G0 lamNum lamDen ((W : Int) - s).toNat) +
            slackNat + consCoeffSum cons =
          (consCoeffSum cons + slackNat) +
            listSum prod (fun (c, m, s) => c * gateCount m G0 lamNum lamDen ((W : Int) - s).toNat) := by
        omega
      rw [hnat_sw, Rat.natCast_add]
      exact rat_add_le_add hslack hprod_nat
    have hR1 :
        ((listSum cons (fun (c, m, s) => c * gateCount m G0 lamNum lamDen ((W : Int) + s).toNat) +
            consCoeffSum cons : Nat) : Rat) =
        ((listSum cons (fun (c, m, s) => c * gateCount m G0 lamNum lamDen ((W : Int) + s).toNat) :
            Nat) : Rat) + ((consCoeffSum cons : Nat) : Rat) := by
      simp only [Rat.natCast_add]
    rw [hR1]
    have hmid :
        ((mNum : Rat) / (mDen : Rat)) * gW +
          listRatSum (prod.map fun a => ((a.1 * a.2.1 : Nat) : Rat) * lam ^ a.2.2 * gW) <
        listRatSum (cons.map fun a => ((a.1 * a.2.1 : Nat) : Rat) * lam ^ (-a.2.2) * gW) := by
      simpa only [Function.comp_apply] using hscaledW
    exact rat_lt_of_lt_of_le (rat_lt_of_le_of_lt hL1 hmid) hcons_nat
  exact Classical.byContradiction fun hnot => by
    have hgt :
        listSum cons (fun (c, m, s) => c * gateCount m G0 lamNum lamDen ((W : Int) + s).toNat) +
          consCoeffSum cons <
        listSum prod (fun (c, m, s) => c * gateCount m G0 lamNum lamDen ((W : Int) - s).toNat) +
          slackNat + consCoeffSum cons := by omega
    exact Rat.lt_irrefl (rat_lt_trans hP_lt (rat_natCast_lt_natCast.mpr hgt))

/-- `Fp` checker for weighted row leaf-size inequality `∑ (cn/cd) * q^{maxD - iS} ≤ (rn/rd) * q^{maxD + outS}`. -/
def fpWeightedRowCheck (qNum qDen maxD : Nat) (terms : List (Nat × Nat × Nat))
    (rhsNum rhsDen : Nat) (outS : Int) : Bool :=
  let qUp := ofFracUp qNum qDen
  let qDn := ofFracDown qNum qDen
  let lhs := fpSumUpList (terms.map fun (cn, cd, iS) =>
    mulUp (ofFracUp cn cd) (powUp qUp (maxD - iS)))
  let rhs := mulDown (ofFracDown rhsNum rhsDen) (powDown qDn ((maxD : Int) + outS).toNat)
  fpLe lhs rhs

/-- Soundness of `fpWeightedRowCheck`: lifts certified `Fp` row inequality to every level `L ≥ maxD`. -/
theorem fpWeightedRowCheck_sound (qNum qDen maxD : Nat) (terms : List (Nat × Nat × Nat))
    (rhsNum rhsDen : Nat) (outS : Int) (L : Nat)
    (hqd : 0 < qDen) (hrd : 0 < rhsDen) (hmaxD_le : maxD ≤ L)
    (hmax_out : (0 : Int) ≤ (maxD : Int) + outS)
    (hcheck : fpWeightedRowCheck qNum qDen maxD terms rhsNum rhsDen outS = true)
    (hin : ∀ cn cd iS, (cn, cd, iS) ∈ terms → 0 < cd ∧ iS ≤ maxD) :
    let q : Rat := (qNum : Rat) / (qDen : Rat)
    listRatSum (terms.map fun (cn, cd, iS) =>
      ((cn : Rat) / (cd : Rat)) * q ^ (L - iS)) ≤
      ((rhsNum : Rat) / (rhsDen : Rat)) * q ^ ((L : Int) + outS).toNat := by
  intro q
  dsimp only [fpWeightedRowCheck] at hcheck
  have hfp := fpLe_sound hcheck
  have hq0 : 0 ≤ q :=
    rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) (rat_natCast_lt_natCast.mpr hqd)
  have hqUp : q ≤ (ofFracUp qNum qDen).toRat := le_ofFracUp qNum qDen hqd
  have hqDn : (ofFracDown qNum qDen).toRat ≤ q := ofFracDown_le qNum qDen hqd
  have hlhs_le :
      listRatSum (terms.map fun (cn, cd, iS) => ((cn : Rat) / (cd : Rat)) * q ^ (maxD - iS)) ≤
      listRatSum ((terms.map fun (cn, cd, iS) =>
        mulUp (ofFracUp cn cd) (powUp (ofFracUp qNum qDen) (maxD - iS))).map Fp.toRat) := by
    rw [List.map_map]
    apply listRatSum_le_listRatSum
    intro ⟨cn, cd, iS⟩ hmem
    dsimp only
    simp only [Function.comp_apply]
    have ⟨hcd, _⟩ := hin cn cd iS hmem
    have h0c : 0 ≤ (cn : Rat) / (cd : Rat) :=
      rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) (rat_natCast_lt_natCast.mpr hcd)
    have h1 := le_ofFracUp cn cd hcd
    have h2 := Rat.le_trans (rat_pow_le_pow_left hq0 hqUp (maxD - iS)) (powUp_sound _ _)
    exact Rat.le_trans (rat_mul_le_mul h1 h2 h0c (Rat.pow_nonneg hq0)) (mulUp_sound _ _)
  have hrhs_le :
      (mulDown (ofFracDown rhsNum rhsDen) (powDown (ofFracDown qNum qDen) ((maxD : Int) + outS).toNat)).toRat ≤
      ((rhsNum : Rat) / (rhsDen : Rat)) * q ^ ((maxD : Int) + outS).toNat := by
    have h1 := ofFracDown_le rhsNum rhsDen hrd
    have h2 := Rat.le_trans (powDown_sound _ _)
      (rat_pow_le_pow_left (Fp.toRat_nonneg _) hqDn ((maxD : Int) + outS).toNat)
    exact Rat.le_trans (mulDown_sound _ _) (rat_mul_le_mul h1 h2 (Fp.toRat_nonneg _) (Fp.toRat_nonneg _))
  have hbase :
      listRatSum (terms.map fun (cn, cd, iS) => ((cn : Rat) / (cd : Rat)) * q ^ (maxD - iS)) ≤
      ((rhsNum : Rat) / (rhsDen : Rat)) * q ^ ((maxD : Int) + outS).toNat :=
    Rat.le_trans hlhs_le (Rat.le_trans (listRatSum_le_fpSumUpList _) (Rat.le_trans hfp hrhs_le))
  have hpow0 : 0 ≤ q ^ (L - maxD) := Rat.pow_nonneg hq0
  have hscaled := Rat.mul_le_mul_of_nonneg_left hbase hpow0
  rw [listRatSum_mul_left] at hscaled
  have hL_eq :
      listRatSum (terms.map fun a => q ^ (L - maxD) * (((a.1 : Rat) / (a.2.1 : Rat)) * q ^ (maxD - a.2.2))) =
      listRatSum (terms.map fun (cn, cd, iS) => ((cn : Rat) / (cd : Rat)) * q ^ (L - iS)) := by
    congr 1
    apply List.map_congr_left
    intro ⟨cn, cd, iS⟩ hmem
    dsimp only
    have ⟨_, hiS⟩ := hin cn cd iS hmem
    have heq : (maxD - iS) + (L - maxD) = L - iS := by omega
    rw [Rat.mul_comm (q ^ (L - maxD)), Rat.mul_assoc, ← rat_pow_add, heq]
  have hR_eq :
      q ^ (L - maxD) * (((rhsNum : Rat) / (rhsDen : Rat)) * q ^ ((maxD : Int) + outS).toNat) =
      ((rhsNum : Rat) / (rhsDen : Rat)) * q ^ ((L : Int) + outS).toNat := by
    have heq : ((maxD : Int) + outS).toNat + (L - maxD) = ((L : Int) + outS).toNat := by omega
    rw [Rat.mul_comm (q ^ (L - maxD)), Rat.mul_assoc, ← rat_pow_add, heq]
  rwa [hL_eq, hR_eq] at hscaled

/-- `[Eq.(2) Part B]` Fp-verified row weights (`6` rows) and `X/P` conservation for `p = 500/1529`. -/
theorem eq2_partB_cert :
    ((2 : Rat) ≤ ((20001 : Rat) / 20000) ^ 85000) ∧
    fpWeightedRowCheck 20001 20000 34804
      [(1, 1, 24800), (1, 1, 12164), (1, 1, 19792), (1453, 2500, 7456)] 1 1 9473 = true ∧
    fpWeightedRowCheck 20001 20000 34804
      [(1, 1, 24800), (2453, 2500, 7456)] 1 5 31483 = true ∧
    fpWeightedRowCheck 20001 20000 34804
      [(2, 1, 24800), (1, 1, 12164), (2, 1, 19792), (3406, 2500, 7456)] 1453 2500 31483 = true ∧
    fpWeightedRowCheck 20001 20000 34804
      [(1, 1, 34804), (1453, 2500, 17452), (1453, 2500, 0)] 1 1 (-8) = true ∧
    fpWeightedRowCheck 20001 20000 34804
      [(1, 1, 34804), (2453, 2500, 17452)] 1 5 21484 = true ∧
    fpWeightedRowCheck 20001 20000 34804
      [(2, 1, 34804), (3406, 2500, 17452), (1953, 2500, 0)] 1453 2500 21484 = true ∧
    fpShiftConsCheck 31250511 31250000
      [(1, 2945, 9473), (1, 7055, -8)]
      [(1, 2945, 24800), (1, 2945, 12164), (1, 2945, 19792), (1, 7055, 34804)] 5 1 = true ∧
    fpShiftConsCheck 31250511 31250000
      [(1, 2945, 31483), (1, 7055, 21484)]
      [(1, 2945, 7456), (1, 7055, 17452), (1, 7055, 0)] 5 1 = true := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have h2 : (2 : Rat) = ((2 : Nat) : Rat) / ((1 : Nat) : Rat) := by
    have h1c : ((1 : Nat) : Rat) = 1 := rfl
    have h2c : (2 : Rat) = ((2 : Nat) : Rat) := rfl
    rw [h2c, Rat.div_def, h1c, rat_inv_one, Rat.mul_one]
  rw [h2, ← Rat.pow_one (((2 : Nat) : Rat) / ((1 : Nat) : Rat))]
  exact rat_frac_pow_le_of_fp (by decide) (by decide) 1 85000 (by decide)

/-- `[SFA_5 Part B]` Fp-verified row weights (`3` rows) and `X/P` conservation for `p = 1000/4549`. -/
theorem sfa5_partB_cert :
    ((2 : Rat) ≤ ((20001 : Rat) / 20000) ^ 85000) ∧
    fpWeightedRowCheck 20001 20000 19187
      [(4, 1, 2049), (96, 5, 19187), (48, 5, 5702)] 1 1 58015 = true ∧
    fpWeightedRowCheck 20001 20000 19187
      [(2, 1, 2049), (36, 5, 19187), (24, 5, 5702)] 12 5 24509 = true ∧
    fpWeightedRowCheck 20001 20000 19187
      [(2, 1, 0)] 12 5 (-3646) = true ∧
    fpShiftConsCheck 1000010993 1000000000
      [(1, 6861, 58015)] [(1, 6861, 2049), (2, 3139, 0)] 2 1 = true ∧
    fpShiftConsCheck 1000010993 1000000000
      [(1, 6861, 24509), (1, 3139, -3646)] [(1, 6861, 19187), (1, 6861, 5702)] 2 1 = true := by
  refine ⟨eq2_partB_cert.1, by decide, by decide, by decide, by decide, by decide⟩

/-- `[SFA_7 Part B]` Fp-verified row weights (`10` rows) and `X/S` conservation for `p = 500/2269`. -/
theorem sfa7_partB_cert :
    ((2 : Rat) ≤ ((5001 : Rat) / 5000) ^ 85000) ∧
    fpWeightedRowCheck 5001 5000 9325
      [(4, 1, 7161), (984, 100, 5137), (492, 100, 1268)] 1 1 10580 = true ∧
    fpWeightedRowCheck 5001 5000 9325
      [(2, 1, 7161), (2262093, 839100, 5137), (1647093, 839100, 1268)] 6150 8391 6991 = true ∧
    fpWeightedRowCheck 5001 5000 9325
      [(4, 1, 7161), (4524186, 839100, 5137), (2262093, 839100, 1268)] 123 100 6991 = true ∧
    fpWeightedRowCheck 5001 5000 9325
      [(2, 1, 7161), (2262093, 839100, 5137), (1647093, 839100, 1268)] 6150 8391 6991 = true ∧
    fpWeightedRowCheck 5001 5000 9325
      [(8, 1, 7161), (9048372, 839100, 5137), (4524186, 839100, 1268)] 246 100 6991 = true ∧
    fpWeightedRowCheck 5001 5000 9325
      [(8, 1, 9325), (8, 1, 9324), (8, 1, 9324), (8, 1, 9325), (492, 100, 0)] 1 1 11453 = true ∧
    fpWeightedRowCheck 5001 5000 9325
      [(3, 1, 9325), (3, 1, 9324), (3, 1, 9324), (3, 1, 9325), (1647093, 839100, 0)]
      6150 8391 8259 = true ∧
    fpWeightedRowCheck 5001 5000 9325
      [(6, 1, 9325), (6, 1, 9324), (6, 1, 9324), (6, 1, 9325), (2262093, 839100, 0)]
      123 100 8259 = true ∧
    fpWeightedRowCheck 5001 5000 9325
      [(3, 1, 9325), (3, 1, 9324), (3, 1, 9324), (3, 1, 9325), (1647093, 839100, 0)]
      6150 8391 8259 = true ∧
    fpWeightedRowCheck 5001 5000 9325
      [(12, 1, 9325), (12, 1, 9324), (12, 1, 9324), (12, 1, 9325), (4524186, 839100, 0)]
      246 100 8259 = true ∧
    fpShiftConsCheck 100004407 100000000
      [(1, 535, 10580), (1, 465, 11453)]
      [(1, 535, 7161), (1, 465, 9325), (1, 465, 9324), (1, 465, 9324), (1, 465, 9325)]
      1 10 = true ∧
    fpShiftConsCheck 100004407 100000000
      [(1, 535, 6991), (1, 465, 8259)]
      [(1, 535, 5137), (1, 535, 1268), (1, 465, 0)] 1 10 = true := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have h2 : (2 : Rat) = ((2 : Nat) : Rat) / ((1 : Nat) : Rat) := by
    have h1c : ((1 : Nat) : Rat) = 1 := rfl
    have h2c : (2 : Rat) = ((2 : Nat) : Rat) := rfl
    rw [h2c, Rat.div_def, h1c, rat_inv_one, Rat.mul_one]
  rw [h2, ← Rat.pow_one (((2 : Nat) : Rat) / ((1 : Nat) : Rat))]
  exact rat_frac_pow_le_of_fp (by decide) (by decide) 1 85000 (by decide)

/-- `[M_3 Part B]` `inS`, `outS`, topological slope `c = 2458`, `λ^2458 ≤ 2`, row & col conservation. -/
def m3InShift : Fin 15 → Nat :=
  fnOfList 0 [0, 13690, 13690, 22165, 15574, 15574, 22630, 18994, 18994, 26098,
    14129, 20384, 22455, 22455, 29517]

/-- Output level shifts for `M_3` (`[−4498, −884, 2616, 5381, 8772, 4830]`). -/
def m3OutShift : Fin 6 → Int :=
  fnOfList 0 [-4498, -884, 2616, 5381, 8772, 4830]

/-- Check `M_3` row `r` bound in `Fp` (`q = 10001/10000`, `a = 1999/1000`). -/
def m3RowCheck (r : Fin 6) : Bool :=
  let terms := (List.finRange 15).map fun i =>
    (m3Matrix r i * 1999 ^ m3InSig i, 1000 ^ m3InSig i, m3InShift i)
  fpWeightedRowCheck 10001 10000 29517 terms (1999 ^ m3OutSig r) (1000 ^ m3OutSig r) (m3OutShift r)

/-- Check `M_3` column `s` conservation in `Fp` (`m = 1/5000`). -/
def m3ColCheck (s : Nat) : Bool :=
  let prod := ((List.finRange 6).filter fun r => decide (m3OutSig r ≤ s)).map fun r =>
    (1, 1, m3OutShift r)
  let cons := ((List.finRange 15).filter fun i => decide (m3InSig i ≤ s)).map fun i =>
    (1, 1, (m3InShift i : Int))
  fpShiftConsCheck 1000044853 1000000000 prod cons 1 5000

/-- `[M_3 Part B]` Individual column conservation checks (keeps kernel depth small). -/
private theorem m3Col0 : m3ColCheck 0 = true := by decide
private theorem m3Col1 : m3ColCheck 1 = true := by decide
private theorem m3Col2 : m3ColCheck 2 = true := by decide
private theorem m3Col3 : m3ColCheck 3 = true := by decide
private theorem m3Col4 : m3ColCheck 4 = true := by decide
private theorem m3Col5 : m3ColCheck 5 = true := by decide

/-- `[M_3 Part B]` Certified `ℚ` & `Fp` invariants for `B_2` `S_n` (`O(n^{3.23})`). -/
theorem m3_partB_cert :
    ((2 : Rat) ≤ ((10001 : Rat) / 10000) ^ 85000) ∧
    (((1000044853 : Rat) / 1000000000) ^ 2458 ≤ 2) ∧
    (∀ (r : Fin 6) (i : Fin 15),
      (2372 : Int) ≤ m3OutShift r + (m3InShift i : Int) - 2458 * ((m3OutSig r : Int) - (m3InSig i : Int))) ∧
    (∀ r : Fin 6, m3RowCheck r = true) ∧
    (∀ s : Fin 6, m3ColCheck s.val = true) := by
  refine ⟨?_, ?_, by decide, by decide, ?_⟩
  · have h2 : (2 : Rat) = ((2 : Nat) : Rat) / ((1 : Nat) : Rat) := by
      have h1c : ((1 : Nat) : Rat) = 1 := rfl
      have h2c : (2 : Rat) = ((2 : Nat) : Rat) := rfl
      rw [h2c, Rat.div_def, h1c, rat_inv_one, Rat.mul_one]
    rw [h2, ← Rat.pow_one (((2 : Nat) : Rat) / ((1 : Nat) : Rat))]
    exact rat_frac_pow_le_of_fp (by decide) (by decide) 1 85000 (by decide)
  · have h2 : (2 : Rat) = ((2 : Nat) : Rat) / ((1 : Nat) : Rat) := by
      have h1c : ((1 : Nat) : Rat) = 1 := rfl
      have h2c : (2 : Rat) = ((2 : Nat) : Rat) := rfl
      rw [h2c, Rat.div_def, h1c, rat_inv_one, Rat.mul_one]
    rw [h2, ← Rat.pow_one (((2 : Nat) : Rat) / ((1 : Nat) : Rat))]
    exact rat_frac_pow_le_of_fp (by decide) (by decide) 2458 1 (by decide)
  · intro ⟨s, hs⟩
    match s with
    | 0 => exact m3Col0
    | 1 => exact m3Col1
    | 2 => exact m3Col2
    | 3 => exact m3Col3
    | 4 => exact m3Col4
    | 5 => exact m3Col5
    | n + 6 => omega

/-- `[M_4 Part B]` Input level shifts for `B_0` `S_n` (`O(n^{4.82})`). -/
def m4InShift : Fin 17 → Nat :=
  fnOfList 0 [0, 6453, 6453, 8658, 8658, 8658, 8658, 7814, 7814, 7814,
    15176, 15176, 7814, 7814, 7814, 15176, 15176]

/-- Output level shifts for `M_4` (`[32527, 21975, 21975, 42067, 37675, 23816]`). -/
def m4OutShift : Fin 6 → Int :=
  fnOfList 0 [32527, 21975, 21975, 42067, 37675, 23816]

/-- Check `M_4` row `r` bound in `Fp` (`q = 10001/10000`, `a = 1999/1000`). -/
def m4RowCheck (r : Fin 6) : Bool :=
  let terms := (List.finRange 17).map fun i => (m4Matrix r i, 1, m4InShift i)
  fpWeightedRowCheck 10001 10000 15176 terms (1999 ^ m4OutSig r) (1000 ^ m4OutSig r) (m4OutShift r)

/-- Check `M_4` column `s` conservation in `Fp` (`m = 1/5000`). -/
def m4ColCheck (s : Nat) : Bool :=
  let prod := ((List.finRange 6).filter fun r => decide (m4OutSig r ≤ s)).map fun r =>
    (1, 1, m4OutShift r)
  let cons := (List.finRange 17).map fun i => (1, 1, (m4InShift i : Int))
  fpShiftConsCheck 1000026181 1000000000 prod cons 1 5000

/-- `[M_4 Part B]` Individual column conservation checks (keeps kernel depth small). -/
private theorem m4Col0 : m4ColCheck 0 = true := by decide
private theorem m4Col1 : m4ColCheck 1 = true := by decide
private theorem m4Col2 : m4ColCheck 2 = true := by decide
private theorem m4Col3 : m4ColCheck 3 = true := by decide

/-- `[M_4 Part B]` Certified `ℚ` & `Fp` invariants for `B_0` `S_n` (`O(n^{4.82})`). -/
theorem m4_partB_cert :
    ((2 : Rat) ≤ ((10001 : Rat) / 10000) ^ 85000) ∧
    (∀ (r : Fin 6) (i : Fin 17), (21975 : Int) ≤ m4OutShift r + (m4InShift i : Int)) ∧
    (∀ r : Fin 6, m4RowCheck r = true) ∧
    (∀ s : Fin 4, m4ColCheck s.val = true) := by
  refine ⟨m3_partB_cert.1, by decide, by decide, ?_⟩
  intro ⟨s, hs⟩
  match s with
  | 0 => exact m4Col0
  | 1 => exact m4Col1
  | 2 => exact m4Col2
  | 3 => exact m4Col3
  | n + 4 => omega

/-! ## Section 4: `FA_3` Tail Reducer, `ADD_2`/`geConst` Readout & Geometric Shannon Trees -/

/-- Take `k` elements from `l`, padding any deficit with `d`. -/
def takePad {α : Type} (d : α) (k : Nat) (l : List α) : List α :=
  l.take k ++ List.replicate (k - l.length) d

/-- Length of `takePad` is always `k`. -/
theorem length_takePad {α : Type} (d : α) (k : Nat) (l : List α) :
    (takePad d k l).length = k := by
  simp only [takePad, List.length_append, List.length_take, List.length_replicate]
  omega

/-- Weighted Boolean sum preservation when taking `k` padded wires and dropping `k`. -/
theorem listSum_takePad_add_drop {α : Type} (d : α) (w : α → Nat) (hw : w d = 0)
    (k : Nat) (l : List α) :
    listSum (takePad d k l) w + listSum (l.drop k) w = listSum l w := by
  have hrep : listSum (List.replicate (k - l.length) d) w = 0 := by
    induction (k - l.length) with
    | zero => simp [List.replicate, listSum_nil]
    | succ m ih => simp [List.replicate, listSum_cons, hw, ih]
  simp only [takePad, listSum_append, hrep, Nat.add_zero]
  have htd := listSum_append (l.take k) (l.drop k) w
  rw [List.take_append_drop] at htd
  exact htd.symm

/-- Every member of `takePad d k l` either belongs to `l` or equals `d`. -/
theorem mem_takePad {α : Type} {d x : α} {k : Nat} {l : List α}
    (h : x ∈ takePad d k l) : x ∈ l ∨ x = d := by
  simp only [takePad, List.mem_append, List.mem_replicate] at h
  rcases h with h1 | ⟨_, rfl⟩
  · exact Or.inl (List.mem_of_mem_take h1)
  · exact Or.inr rfl

/-- Total weighted column sum helper over `0..S` for any wire weight function. -/
def colsWeightedSum {α : Type} (cols : Nat → List α) (w : α → Nat) : Nat → Nat
  | 0 => listSum (cols 0) w
  | s + 1 => colsWeightedSum cols w s + 2 ^ (s + 1) * listSum (cols (s + 1)) w

/-- Single-column `FA_3` `(3 → 2)` reduction over `B_2` formulas (`2` padded with `const false`, `1` kept). -/
def fa3ColB2 {n : Nat} : List (B2Form n) → List (B2Form n) × List (B2Form n)
  | [] => ([], [])
  | [a] => ([a], [])
  | [a, b] =>
    let args := fnOfList (.const false) [a, b, .const false]
    ([b2Subst (fa3StdB2 0) args], [b2Subst (fa3StdB2 1) args])
  | a :: b :: c :: rest =>
    let args := fnOfList (.const false) [a, b, c]
    let (sums, carries) := fa3ColB2 rest
    (b2Subst (fa3StdB2 0) args :: sums, b2Subst (fa3StdB2 1) args :: carries)

/-- Output length bound of `fa3ColB2`: `sums ≤ (l.length + 2) / 3` and `carries ≤ (l.length + 1) / 3`. -/
theorem fa3ColB2_length {n : Nat} (l : List (B2Form n)) :
    (fa3ColB2 l).1.length ≤ (l.length + 2) / 3 ∧
    (fa3ColB2 l).2.length ≤ (l.length + 1) / 3 := by
  match l with
  | [] => simp [fa3ColB2]
  | [a] => simp [fa3ColB2]
  | [a, b] => simp [fa3ColB2]
  | a :: b :: c :: rest =>
    have ih := fa3ColB2_length rest
    simp only [fa3ColB2, List.length_cons] at ih ⊢
    omega

/-- Exact arithmetic sum preservation of `fa3ColB2`. -/
theorem fa3ColB2_sum {n : Nat} (l : List (B2Form n)) (x : Fin n → Bool) :
    listSum (fa3ColB2 l).1 (fun f => (f.eval x).toNat) +
      2 * listSum (fa3ColB2 l).2 (fun f => (f.eval x).toNat) =
    listSum l (fun f => (f.eval x).toNat) := by
  match l with
  | [] => simp [fa3ColB2, listSum_nil]
  | [a] => simp [fa3ColB2, listSum_cons, listSum_nil]
  | [a, b] =>
    simp only [fa3ColB2, listSum_cons, listSum_nil, eval_b2Subst]
    have hsp := fa3StdB2_spec (a.eval x) (b.eval x) false
    have hfn : (fun i : Fin 3 => (fnOfList (.const false) [a, b, .const false] i).eval x) =
        fnOfList false [a.eval x, b.eval x, false] := by
      funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
    rw [hfn]
    simp only [Bool.toNat_false, Nat.add_zero] at hsp
    omega
  | a :: b :: c :: rest =>
    have ih := fa3ColB2_sum rest x
    simp only [fa3ColB2, listSum_cons, eval_b2Subst] at ih ⊢
    have hsp := fa3StdB2_spec (a.eval x) (b.eval x) (c.eval x)
    have hfn : (fun i : Fin 3 => (fnOfList (.const false) [a, b, c] i).eval x) =
        fnOfList false [a.eval x, b.eval x, c.eval x] := by
      funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
    rw [hfn]
    omega

/-- Full parallel `FA_3` sweep over all columns (`B_2`). -/
def fa3SweepRawB2 {n : Nat} (cols : Nat → List (B2Form n)) : Nat → List (B2Form n)
  | 0 => (fa3ColB2 (cols 0)).1
  | s + 1 => (fa3ColB2 (cols (s + 1))).1 ++ (fa3ColB2 (cols s)).2

/-- Iterated `k` parallel `FA_3` sweeps over `B_2` columns. -/
def fa3ReduceRawB2 {n : Nat} : Nat → (Nat → List (B2Form n)) → (Nat → List (B2Form n))
  | 0, cols => cols
  | k + 1, cols => fa3ReduceRawB2 k (fa3SweepRawB2 cols)

/-- `fa3SweepRawB2` length shrinkage: `K ≥ 3 → max ≤ K - 1`, and `K ≤ 2 → max ≤ 2`. -/
theorem fa3SweepRawB2_length {n : Nat} (S K : Nat) (cols : Nat → List (B2Form n))
    (hcols : ∀ s ≤ S, (cols s).length ≤ K) :
    ∀ s ≤ S, (fa3SweepRawB2 cols s).length ≤ max 2 (K - 1) := by
  intro s hs
  cases s with
  | zero =>
    simp only [fa3SweepRawB2]
    have h0 := (fa3ColB2_length (cols 0)).1
    have hc := hcols 0 (Nat.zero_le S)
    omega
  | succ s =>
    simp only [fa3SweepRawB2, List.length_append]
    have h1 := (fa3ColB2_length (cols (s + 1))).1
    have h2 := (fa3ColB2_length (cols s)).2
    have hc1 := hcols (s + 1) hs
    have hc2 := hcols s (by omega)
    omega

/-- `fa3ReduceRawB2 K cols` shrinks `len ≤ K + 2` down to `len ≤ 2` across columns `0..S`. -/
theorem fa3ReduceRawB2_length {n : Nat} (S K : Nat) (cols : Nat → List (B2Form n))
    (hcols : ∀ s ≤ S, (cols s).length ≤ K + 2) :
    ∀ s ≤ S, (fa3ReduceRawB2 K cols s).length ≤ 2 := by
  induction K generalizing cols with
  | zero => exact hcols
  | succ K ih =>
    simp only [fa3ReduceRawB2]
    apply ih
    intro s hs
    have hsw := fa3SweepRawB2_length S (K + 3) cols hcols s hs
    omega

/-- Exact arithmetic sum preservation of `fa3SweepRawB2` modulo `2^(S+1)`. -/
theorem fa3SweepRawB2_sum {n : Nat} (S : Nat) (cols : Nat → List (B2Form n)) (x : Fin n → Bool) :
    colsWeightedSum (fa3SweepRawB2 cols) (fun f => (f.eval x).toNat) S +
      2 ^ (S + 1) * listSum (fa3ColB2 (cols S)).2 (fun f => (f.eval x).toNat) =
    colsWeightedSum cols (fun f => (f.eval x).toNat) S := by
  induction S with
  | zero =>
    simp only [colsWeightedSum, fa3SweepRawB2]
    exact fa3ColB2_sum (cols 0) x
  | succ S ih =>
    simp only [colsWeightedSum, fa3SweepRawB2, listSum_append]
    have hcol := fa3ColB2_sum (cols (S + 1)) x
    have hp : 2 ^ (S + 1 + 1) = 2 ^ (S + 1) * 2 := Nat.pow_succ 2 (S + 1)
    rw [hp, Nat.mul_add (2 ^ (S + 1)), Nat.mul_assoc (2 ^ (S + 1)) 2]
    have hadd :
        colsWeightedSum (fa3SweepRawB2 cols) (fun f => (f.eval x).toNat) S +
            (2 ^ (S + 1) * listSum (fa3ColB2 (cols (S + 1))).1 (fun f => (f.eval x).toNat) +
              2 ^ (S + 1) * listSum (fa3ColB2 (cols S)).2 (fun f => (f.eval x).toNat)) +
            2 ^ (S + 1) * (2 * listSum (fa3ColB2 (cols (S + 1))).2 (fun f => (f.eval x).toNat)) =
        (colsWeightedSum (fa3SweepRawB2 cols) (fun f => (f.eval x).toNat) S +
            2 ^ (S + 1) * listSum (fa3ColB2 (cols S)).2 (fun f => (f.eval x).toNat)) +
          (2 ^ (S + 1) * listSum (fa3ColB2 (cols (S + 1))).1 (fun f => (f.eval x).toNat) +
            2 ^ (S + 1) * (2 * listSum (fa3ColB2 (cols (S + 1))).2 (fun f => (f.eval x).toNat))) := by
      omega
    rw [hadd, ih, ← Nat.mul_add (2 ^ (S + 1)), hcol]

/-- Arithmetic sum preservation of iterated `fa3ReduceRawB2` modulo `2^(S+1)`. -/
theorem fa3ReduceRawB2_sum {n : Nat} (S K : Nat) (cols : Nat → List (B2Form n))
    (x : Fin n → Bool) :
    ∃ M : Nat,
      colsWeightedSum (fa3ReduceRawB2 K cols) (fun f => (f.eval x).toNat) S + 2 ^ (S + 1) * M =
      colsWeightedSum cols (fun f => (f.eval x).toNat) S := by
  induction K generalizing cols with
  | zero => exact ⟨0, by simp [fa3ReduceRawB2]⟩
  | succ K ih =>
    rcases ih (fa3SweepRawB2 cols) with ⟨M, hM⟩
    have hsw := fa3SweepRawB2_sum S cols x
    refine ⟨M + listSum (fa3ColB2 (cols S)).2 (fun f => (f.eval x).toNat), ?_⟩
    simp only [fa3ReduceRawB2]
    rw [Nat.mul_add, ← Nat.add_assoc, hM, hsw]

/-- Helper: `1 ≤ a → 1 ≤ a ^ n` on `ℚ`. -/
theorem rat_pow_ge_one {a : Rat} (ha : 1 ≤ a) (n : Nat) : (1 : Rat) ≤ a ^ n := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih =>
    rw [Rat.pow_succ, ← Rat.mul_one (1 : Rat)]
    exact rat_mul_le_mul ih ha (by decide) (by decide)

/-- Helper: `1 ≤ a → a ^ t ≤ a ^ (t + 1)` on `ℚ`. -/
theorem rat_pow_le_succ {a : Rat} (ha : 1 ≤ a) (t : Nat) : a ^ t ≤ a ^ (t + 1) := by
  have ha0 : 0 ≤ a ^ t := Rat.pow_nonneg (Rat.le_trans (by decide : (0 : Rat) ≤ 1) ha)
  rw [Rat.pow_succ]
  calc
    a ^ t = a ^ t * 1 := (Rat.mul_one _).symm
    _ ≤ a ^ t * a := Rat.mul_le_mul_of_nonneg_left ha ha0

/-- Rational leaf-size growth bound `≤ 6 * C` per `fa3ColB2` pass (`1 ≤ C`). -/
theorem fa3ColB2_leafSize_rat {n : Nat} (l : List (B2Form n)) (C : Rat) (hC : 1 ≤ C)
    (hl : ∀ f ∈ l, (f.leafSize : Rat) ≤ C) :
    (∀ f ∈ (fa3ColB2 l).1, (f.leafSize : Rat) ≤ 6 * C) ∧
    (∀ f ∈ (fa3ColB2 l).2, (f.leafSize : Rat) ≤ 6 * C) := by
  have hC0 : 0 ≤ C := Rat.le_trans (by decide : (0 : Rat) ≤ 1) hC
  have hC_le_6C : C ≤ 6 * C := by
    have h6 : (1 : Rat) * C ≤ 6 * C := Rat.mul_le_mul_of_nonneg_right (by decide) hC0
    rwa [Rat.one_mul] at h6
  have h2_3_le_6 : ∀ a b c : Nat, (a : Rat) ≤ C → (b : Rat) ≤ C → (c : Rat) ≤ C →
      ((2 * (a + b + c) : Nat) : Rat) ≤ 6 * C := by
    intro a b c ha hb hc
    have hsum : (a : Rat) + (b : Rat) + (c : Rat) ≤ 3 * C := by
      have h3c : (3 : Rat) * C = C + C + C := by
        have h12 : (3 : Rat) = ((1 + 1 + 1 : Nat) : Rat) := rfl
        have h1c : ((1 : Nat) : Rat) = 1 := rfl
        rw [h12, Rat.natCast_add, Rat.natCast_add, Rat.add_mul, Rat.add_mul, h1c, Rat.one_mul]
      have h123 : (a : Rat) + (b : Rat) + (c : Rat) ≤ C + C + C :=
        rat_add_le_add (rat_add_le_add ha hb) hc
      rwa [← h3c] at h123
    have h2l : (2 : Rat) * ((a : Rat) + (b : Rat) + (c : Rat)) ≤ (2 : Rat) * (3 * C) :=
      Rat.mul_le_mul_of_nonneg_left hsum (by decide)
    have h23 : (2 : Rat) * (3 * C) = 6 * C := by
      have h23n : (2 : Rat) * 3 = 6 := by
        change ((2 : Nat) : Rat) * ((3 : Nat) : Rat) = ((6 : Nat) : Rat)
        exact (Rat.natCast_mul 2 3).symm
      rw [← Rat.mul_assoc, h23n]
    simp only [Rat.natCast_mul, Rat.natCast_add]
    exact Rat.le_trans h2l (by rw [h23]; exact Rat.le_refl)
  have h1_3_le_6 : ∀ a b c : Nat, (a : Rat) ≤ C → (b : Rat) ≤ C → (c : Rat) ≤ C →
      ((a + b + c : Nat) : Rat) ≤ 6 * C := by
    intro a b c ha hb hc
    have h2 := h2_3_le_6 a b c ha hb hc
    have h12 : ((a + b + c : Nat) : Rat) ≤ ((2 * (a + b + c) : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (by omega)
    exact Rat.le_trans h12 h2
  match l with
  | [] => simp [fa3ColB2]
  | [a] =>
    simp only [fa3ColB2, List.mem_singleton]
    refine ⟨?_, by simp⟩
    intro f hf; subst hf
    exact Rat.le_trans (hl f (List.Mem.head _)) hC_le_6C
  | [a, b] =>
    simp only [fa3ColB2, List.mem_singleton]
    have ha := hl a (List.Mem.head _)
    have hb := hl b (List.Mem.tail _ (List.Mem.head _))
    have hfa := leafSize_fa3StdB2_le a b (.const false : B2Form n)
    have hcf : (((B2Form.const false : B2Form n).leafSize : Nat) : Rat) = 0 := rfl
    refine ⟨?_, ?_⟩ <;> intro f hf <;> subst hf
    · exact Rat.le_trans (Rat.natCast_le_natCast.mpr hfa.1)
        (h1_3_le_6 _ _ _ ha hb (by rw [hcf]; exact Rat.le_trans (by decide) hC0))
    · exact Rat.le_trans (Rat.natCast_le_natCast.mpr hfa.2)
        (h2_3_le_6 _ _ _ ha hb (by rw [hcf]; exact Rat.le_trans (by decide) hC0))
  | a :: b :: c :: rest =>
    have ha := hl a (List.Mem.head _)
    have hb := hl b (List.Mem.tail _ (List.Mem.head _))
    have hc := hl c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have hfa := leafSize_fa3StdB2_le a b c
    have ih := fa3ColB2_leafSize_rat rest C hC
      (fun f hf => hl f (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hf))))
    simp only [fa3ColB2, List.mem_cons]
    refine ⟨?_, ?_⟩
    · intro f hf; rcases hf with rfl | hrest
      · exact Rat.le_trans (Rat.natCast_le_natCast.mpr hfa.1) (h1_3_le_6 _ _ _ ha hb hc)
      · exact ih.1 f hrest
    · intro f hf; rcases hf with rfl | hrest
      · exact Rat.le_trans (Rat.natCast_le_natCast.mpr hfa.2) (h2_3_le_6 _ _ _ ha hb hc)
      · exact ih.2 f hrest

/-- Exact rational geometric leaf-size preservation through `fa3ReduceRawB2` (`1 ≤ aBase`). -/
theorem fa3ReduceRawB2_leafSize {n : Nat} (K : Nat) (cols : Nat → List (B2Form n))
    (B aBase : Rat) (hB : 1 ≤ B) (ha : 1 ≤ aBase)
    (hcols : ∀ s, ∀ f ∈ cols s, (f.leafSize : Rat) ≤ B * aBase ^ s) :
    ∀ s, ∀ f ∈ fa3ReduceRawB2 K cols s, (f.leafSize : Rat) ≤ (6 : Rat) ^ K * B * aBase ^ s := by
  induction K generalizing cols B with
  | zero =>
    intro s f hf
    simpa [fa3ReduceRawB2, Rat.pow_zero, Rat.one_mul] using hcols s f hf
  | succ K ih =>
    have hB0 : 0 ≤ B := Rat.le_trans (by decide : (0 : Rat) ≤ 1) hB
    have ha6 : (1 : Rat) ≤ 6 * B := by
      have h1 : (1 : Rat) * 1 ≤ 6 * B := rat_mul_le_mul (by decide) hB (by decide) (by decide)
      rwa [Rat.one_mul] at h1
    have hcol_ge1 : ∀ t, 1 ≤ B * aBase ^ t := fun t => by
      have h := rat_mul_le_mul hB (rat_pow_ge_one ha t) (by decide) (by decide)
      rwa [Rat.one_mul] at h
    have hstep : ∀ s, ∀ f ∈ fa3SweepRawB2 cols s, (f.leafSize : Rat) ≤ (6 * B) * aBase ^ s := by
      intro s f hf
      cases s with
      | zero =>
        simp only [fa3SweepRawB2] at hf
        have h1 := (fa3ColB2_leafSize_rat (cols 0) (B * aBase ^ 0) (hcol_ge1 0) (hcols 0)).1 f hf
        rwa [Rat.mul_assoc]
      | succ t =>
        simp only [fa3SweepRawB2, List.mem_append] at hf
        rcases hf with hf1 | hf2
        · have h1 := (fa3ColB2_leafSize_rat (cols (t + 1)) (B * aBase ^ (t + 1))
            (hcol_ge1 (t + 1)) (hcols (t + 1))).1 f hf1
          rwa [Rat.mul_assoc]
        · have h1 := (fa3ColB2_leafSize_rat (cols t) (B * aBase ^ t)
            (hcol_ge1 t) (hcols t)).2 f hf2
          have hgrow : 6 * (B * aBase ^ t) ≤ (6 * B) * aBase ^ (t + 1) := by
            rw [← Rat.mul_assoc]
            exact Rat.mul_le_mul_of_nonneg_left (rat_pow_le_succ ha t)
              (Rat.mul_nonneg (by decide) hB0)
          exact Rat.le_trans h1 hgrow
    have hrec := ih (fa3SweepRawB2 cols) (6 * B) ha6 hstep
    intro s f hf
    have hpow : (6 : Rat) ^ (K + 1) * B * aBase ^ s = (6 : Rat) ^ K * (6 * B) * aBase ^ s := by
      rw [Rat.pow_succ, Rat.mul_assoc ((6 : Rat) ^ K) 6 B]
    rw [hpow]
    exact hrec s f hf

/-- Single-column `FA_3` `(3 → 2)` reduction over `B_0` formulas (`2` padded with `const false`, `1` kept). -/
def fa3ColB0 {n : Nat} : List (B0Form n) → List (B0Form n) × List (B0Form n)
  | [] => ([], [])
  | [a] => ([a], [])
  | [a, b] =>
    let args := fnOfList (.const false) [a, b, .const false]
    ([B0Form.subst (fa3StdB0 0) args], [B0Form.subst (fa3StdB0 1) args])
  | a :: b :: c :: rest =>
    let args := fnOfList (.const false) [a, b, c]
    let (sums, carries) := fa3ColB0 rest
    (B0Form.subst (fa3StdB0 0) args :: sums, B0Form.subst (fa3StdB0 1) args :: carries)

/-- Output length bound of `fa3ColB0`: `sums ≤ (l.length + 2) / 3` and `carries ≤ (l.length + 1) / 3`. -/
theorem fa3ColB0_length {n : Nat} (l : List (B0Form n)) :
    (fa3ColB0 l).1.length ≤ (l.length + 2) / 3 ∧
    (fa3ColB0 l).2.length ≤ (l.length + 1) / 3 := by
  match l with
  | [] => simp [fa3ColB0]
  | [a] => simp [fa3ColB0]
  | [a, b] => simp [fa3ColB0]
  | a :: b :: c :: rest =>
    have ih := fa3ColB0_length rest
    simp only [fa3ColB0, List.length_cons] at ih ⊢
    omega

/-- Exact arithmetic sum preservation of `fa3ColB0`. -/
theorem fa3ColB0_sum {n : Nat} (l : List (B0Form n)) (x : Fin n → Bool) :
    listSum (fa3ColB0 l).1 (fun f => (f.eval x).toNat) +
      2 * listSum (fa3ColB0 l).2 (fun f => (f.eval x).toNat) =
    listSum l (fun f => (f.eval x).toNat) := by
  match l with
  | [] => simp [fa3ColB0, listSum_nil]
  | [a] => simp [fa3ColB0, listSum_cons, listSum_nil]
  | [a, b] =>
    simp only [fa3ColB0, listSum_cons, listSum_nil, B0Form.eval_subst]
    have hsp := fa3StdB0_spec (a.eval x) (b.eval x) false
    have hfn : (fun i : Fin 3 => (fnOfList (.const false) [a, b, .const false] i).eval x) =
        fnOfList false [a.eval x, b.eval x, false] := by
      funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
    rw [hfn]
    simp only [Bool.toNat_false, Nat.add_zero] at hsp
    omega
  | a :: b :: c :: rest =>
    have ih := fa3ColB0_sum rest x
    simp only [fa3ColB0, listSum_cons, B0Form.eval_subst] at ih ⊢
    have hsp := fa3StdB0_spec (a.eval x) (b.eval x) (c.eval x)
    have hfn : (fun i : Fin 3 => (fnOfList (.const false) [a, b, c] i).eval x) =
        fnOfList false [a.eval x, b.eval x, c.eval x] := by
      funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
    rw [hfn]
    omega

/-- Rational leaf-size growth bound `≤ 12 * C` per `fa3ColB0` pass (`1 ≤ C`). -/
theorem fa3ColB0_leafSize_rat {n : Nat} (l : List (B0Form n)) (C : Rat) (hC : 1 ≤ C)
    (hl : ∀ f ∈ l, (f.leafSize : Rat) ≤ C) :
    (∀ f ∈ (fa3ColB0 l).1, (f.leafSize : Rat) ≤ 12 * C) ∧
    (∀ f ∈ (fa3ColB0 l).2, (f.leafSize : Rat) ≤ 12 * C) := by
  have hC0 : 0 ≤ C := Rat.le_trans (by decide : (0 : Rat) ≤ 1) hC
  have hC_le_12C : C ≤ 12 * C := by
    have h12 : (1 : Rat) * C ≤ 12 * C := Rat.mul_le_mul_of_nonneg_right (by decide) hC0
    rwa [Rat.one_mul] at h12
  have h4_3_le_12 : ∀ a b c : Nat, (a : Rat) ≤ C → (b : Rat) ≤ C → (c : Rat) ≤ C →
      ((4 * (a + b + c) : Nat) : Rat) ≤ 12 * C := by
    intro a b c ha hb hc
    have hsum : (a : Rat) + (b : Rat) + (c : Rat) ≤ 3 * C := by
      have h3c : (3 : Rat) * C = C + C + C := by
        have h12 : (3 : Rat) = ((1 + 1 + 1 : Nat) : Rat) := rfl
        have h1c : ((1 : Nat) : Rat) = 1 := rfl
        rw [h12, Rat.natCast_add, Rat.natCast_add, Rat.add_mul, Rat.add_mul, h1c, Rat.one_mul]
      have h123 : (a : Rat) + (b : Rat) + (c : Rat) ≤ C + C + C :=
        rat_add_le_add (rat_add_le_add ha hb) hc
      rwa [← h3c] at h123
    have h4l : (4 : Rat) * ((a : Rat) + (b : Rat) + (c : Rat)) ≤ (4 : Rat) * (3 * C) :=
      Rat.mul_le_mul_of_nonneg_left hsum (by decide)
    have h43 : (4 : Rat) * (3 * C) = 12 * C := by
      have h43n : (4 : Rat) * 3 = 12 := by
        change ((4 : Nat) : Rat) * ((3 : Nat) : Rat) = ((12 : Nat) : Rat)
        exact (Rat.natCast_mul 4 3).symm
      rw [← Rat.mul_assoc, h43n]
    simp only [Rat.natCast_mul, Rat.natCast_add]
    exact Rat.le_trans h4l (by rw [h43]; exact Rat.le_refl)
  have h2_3_le_12 : ∀ a b c : Nat, (a : Rat) ≤ C → (b : Rat) ≤ C → (c : Rat) ≤ C →
      ((2 * (a + b + c) : Nat) : Rat) ≤ 12 * C := by
    intro a b c ha hb hc
    have h4 := h4_3_le_12 a b c ha hb hc
    have h24 : ((2 * (a + b + c) : Nat) : Rat) ≤ ((4 * (a + b + c) : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (by omega)
    exact Rat.le_trans h24 h4
  match l with
  | [] => simp [fa3ColB0]
  | [a] =>
    simp only [fa3ColB0, List.mem_singleton]
    refine ⟨?_, by simp⟩
    intro f hf; subst hf
    exact Rat.le_trans (hl f (List.Mem.head _)) hC_le_12C
  | [a, b] =>
    simp only [fa3ColB0, List.mem_singleton]
    have ha := hl a (List.Mem.head _)
    have hb := hl b (List.Mem.tail _ (List.Mem.head _))
    have hfa := leafSize_fa3StdB0_le a b (.const false : B0Form n)
    have hcf : (((B0Form.const false : B0Form n).leafSize : Nat) : Rat) = 0 := rfl
    refine ⟨?_, ?_⟩ <;> intro f hf <;> subst hf
    · exact Rat.le_trans (Rat.natCast_le_natCast.mpr hfa.1)
        (h4_3_le_12 _ _ _ ha hb (by rw [hcf]; exact Rat.le_trans (by decide) hC0))
    · exact Rat.le_trans (Rat.natCast_le_natCast.mpr hfa.2)
        (h2_3_le_12 _ _ _ ha hb (by rw [hcf]; exact Rat.le_trans (by decide) hC0))
  | a :: b :: c :: rest =>
    have ha := hl a (List.Mem.head _)
    have hb := hl b (List.Mem.tail _ (List.Mem.head _))
    have hc := hl c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have hfa := leafSize_fa3StdB0_le a b c
    have ih := fa3ColB0_leafSize_rat rest C hC
      (fun f hf => hl f (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hf))))
    simp only [fa3ColB0, List.mem_cons]
    refine ⟨?_, ?_⟩
    · intro f hf; rcases hf with rfl | hrest
      · exact Rat.le_trans (Rat.natCast_le_natCast.mpr hfa.1) (h4_3_le_12 _ _ _ ha hb hc)
      · exact ih.1 f hrest
    · intro f hf; rcases hf with rfl | hrest
      · exact Rat.le_trans (Rat.natCast_le_natCast.mpr hfa.2) (h2_3_le_12 _ _ _ ha hb hc)
      · exact ih.2 f hrest

/-- Full parallel `FA_3` sweep over all columns (`B_0`). -/
def fa3SweepRawB0 {n : Nat} (cols : Nat → List (B0Form n)) : Nat → List (B0Form n)
  | 0 => (fa3ColB0 (cols 0)).1
  | s + 1 => (fa3ColB0 (cols (s + 1))).1 ++ (fa3ColB0 (cols s)).2

/-- Iterated `k` parallel `FA_3` sweeps over `B_0` columns. -/
def fa3ReduceRawB0 {n : Nat} : Nat → (Nat → List (B0Form n)) → (Nat → List (B0Form n))
  | 0, cols => cols
  | k + 1, cols => fa3ReduceRawB0 k (fa3SweepRawB0 cols)

/-- `fa3SweepRawB0` length shrinkage: `K ≥ 3 → max ≤ K - 1`, and `K ≤ 2 → max ≤ 2`. -/
theorem fa3SweepRawB0_length {n : Nat} (S K : Nat) (cols : Nat → List (B0Form n))
    (hcols : ∀ s ≤ S, (cols s).length ≤ K) :
    ∀ s ≤ S, (fa3SweepRawB0 cols s).length ≤ max 2 (K - 1) := by
  intro s hs
  cases s with
  | zero =>
    simp only [fa3SweepRawB0]
    have h0 := (fa3ColB0_length (cols 0)).1
    have hc := hcols 0 (Nat.zero_le S)
    omega
  | succ s =>
    simp only [fa3SweepRawB0, List.length_append]
    have h1 := (fa3ColB0_length (cols (s + 1))).1
    have h2 := (fa3ColB0_length (cols s)).2
    have hc1 := hcols (s + 1) hs
    have hc2 := hcols s (by omega)
    omega

/-- `fa3ReduceRawB0 K cols` shrinks `len ≤ K + 2` down to `len ≤ 2` across columns `0..S`. -/
theorem fa3ReduceRawB0_length {n : Nat} (S K : Nat) (cols : Nat → List (B0Form n))
    (hcols : ∀ s ≤ S, (cols s).length ≤ K + 2) :
    ∀ s ≤ S, (fa3ReduceRawB0 K cols s).length ≤ 2 := by
  induction K generalizing cols with
  | zero => exact hcols
  | succ K ih =>
    simp only [fa3ReduceRawB0]
    apply ih
    intro s hs
    have hsw := fa3SweepRawB0_length S (K + 3) cols hcols s hs
    omega

/-- Exact arithmetic sum preservation of `fa3SweepRawB0` modulo `2^(S+1)`. -/
theorem fa3SweepRawB0_sum {n : Nat} (S : Nat) (cols : Nat → List (B0Form n)) (x : Fin n → Bool) :
    colsWeightedSum (fa3SweepRawB0 cols) (fun f => (f.eval x).toNat) S +
      2 ^ (S + 1) * listSum (fa3ColB0 (cols S)).2 (fun f => (f.eval x).toNat) =
    colsWeightedSum cols (fun f => (f.eval x).toNat) S := by
  induction S with
  | zero =>
    simp only [colsWeightedSum, fa3SweepRawB0]
    exact fa3ColB0_sum (cols 0) x
  | succ S ih =>
    simp only [colsWeightedSum, fa3SweepRawB0, listSum_append]
    have hcol := fa3ColB0_sum (cols (S + 1)) x
    have hp : 2 ^ (S + 1 + 1) = 2 ^ (S + 1) * 2 := Nat.pow_succ 2 (S + 1)
    rw [hp, Nat.mul_add (2 ^ (S + 1)), Nat.mul_assoc (2 ^ (S + 1)) 2]
    have hadd :
        colsWeightedSum (fa3SweepRawB0 cols) (fun f => (f.eval x).toNat) S +
            (2 ^ (S + 1) * listSum (fa3ColB0 (cols (S + 1))).1 (fun f => (f.eval x).toNat) +
              2 ^ (S + 1) * listSum (fa3ColB0 (cols S)).2 (fun f => (f.eval x).toNat)) +
            2 ^ (S + 1) * (2 * listSum (fa3ColB0 (cols (S + 1))).2 (fun f => (f.eval x).toNat)) =
        (colsWeightedSum (fa3SweepRawB0 cols) (fun f => (f.eval x).toNat) S +
            2 ^ (S + 1) * listSum (fa3ColB0 (cols S)).2 (fun f => (f.eval x).toNat)) +
          (2 ^ (S + 1) * listSum (fa3ColB0 (cols (S + 1))).1 (fun f => (f.eval x).toNat) +
            2 ^ (S + 1) * (2 * listSum (fa3ColB0 (cols (S + 1))).2 (fun f => (f.eval x).toNat))) := by
      omega
    rw [hadd, ih, ← Nat.mul_add (2 ^ (S + 1)), hcol]

/-- Arithmetic sum preservation of iterated `fa3ReduceRawB0` modulo `2^(S+1)`. -/
theorem fa3ReduceRawB0_sum {n : Nat} (S K : Nat) (cols : Nat → List (B0Form n))
    (x : Fin n → Bool) :
    ∃ M : Nat,
      colsWeightedSum (fa3ReduceRawB0 K cols) (fun f => (f.eval x).toNat) S + 2 ^ (S + 1) * M =
      colsWeightedSum cols (fun f => (f.eval x).toNat) S := by
  induction K generalizing cols with
  | zero => exact ⟨0, by simp [fa3ReduceRawB0]⟩
  | succ K ih =>
    rcases ih (fa3SweepRawB0 cols) with ⟨M, hM⟩
    have hsw := fa3SweepRawB0_sum S cols x
    refine ⟨M + listSum (fa3ColB0 (cols S)).2 (fun f => (f.eval x).toNat), ?_⟩
    simp only [fa3ReduceRawB0]
    rw [Nat.mul_add, ← Nat.add_assoc, hM, hsw]

/-- Exact rational geometric leaf-size preservation through `fa3ReduceRawB0` (`1 ≤ aBase`). -/
theorem fa3ReduceRawB0_leafSize {n : Nat} (K : Nat) (cols : Nat → List (B0Form n))
    (B aBase : Rat) (hB : 1 ≤ B) (ha : 1 ≤ aBase)
    (hcols : ∀ s, ∀ f ∈ cols s, (f.leafSize : Rat) ≤ B * aBase ^ s) :
    ∀ s, ∀ f ∈ fa3ReduceRawB0 K cols s, (f.leafSize : Rat) ≤ (12 : Rat) ^ K * B * aBase ^ s := by
  induction K generalizing cols B with
  | zero =>
    intro s f hf
    simpa [fa3ReduceRawB0, Rat.pow_zero, Rat.one_mul] using hcols s f hf
  | succ K ih =>
    have hB0 : 0 ≤ B := Rat.le_trans (by decide : (0 : Rat) ≤ 1) hB
    have ha12 : (1 : Rat) ≤ 12 * B := by
      have h1 : (1 : Rat) * 1 ≤ 12 * B := rat_mul_le_mul (by decide) hB (by decide) (by decide)
      rwa [Rat.one_mul] at h1
    have hcol_ge1 : ∀ t, 1 ≤ B * aBase ^ t := fun t => by
      have h := rat_mul_le_mul hB (rat_pow_ge_one ha t) (by decide) (by decide)
      rwa [Rat.one_mul] at h
    have hstep : ∀ s, ∀ f ∈ fa3SweepRawB0 cols s, (f.leafSize : Rat) ≤ (12 * B) * aBase ^ s := by
      intro s f hf
      cases s with
      | zero =>
        simp only [fa3SweepRawB0] at hf
        have h1 := (fa3ColB0_leafSize_rat (cols 0) (B * aBase ^ 0) (hcol_ge1 0) (hcols 0)).1 f hf
        rwa [Rat.mul_assoc]
      | succ t =>
        simp only [fa3SweepRawB0, List.mem_append] at hf
        rcases hf with hf1 | hf2
        · have h1 := (fa3ColB0_leafSize_rat (cols (t + 1)) (B * aBase ^ (t + 1))
            (hcol_ge1 (t + 1)) (hcols (t + 1))).1 f hf1
          rwa [Rat.mul_assoc]
        · have h1 := (fa3ColB0_leafSize_rat (cols t) (B * aBase ^ t)
            (hcol_ge1 t) (hcols t)).2 f hf2
          have hgrow : 12 * (B * aBase ^ t) ≤ (12 * B) * aBase ^ (t + 1) := by
            rw [← Rat.mul_assoc]
            exact Rat.mul_le_mul_of_nonneg_left (rat_pow_le_succ ha t)
              (Rat.mul_nonneg (by decide) hB0)
          exact Rat.le_trans h1 hgrow
    have hrec := ih (fa3SweepRawB0 cols) (12 * B) ha12 hstep
    intro s f hf
    have hpow : (12 : Rat) ^ (K + 1) * B * aBase ^ s = (12 : Rat) ^ K * (12 * B) * aBase ^ s := by
      rw [Rat.pow_succ, Rat.mul_assoc ((12 : Rat) ^ K) 12 B]
    rw [hpow]
    exact hrec s f hf

/-- Extract `(rowA, rowB)` lists over columns `0..S` from a reduced `≤ 2`-wire schedule. -/
def extractRow {α : Type} (d : α) (idx : Nat) (cols : Nat → List α) (S : Nat) : List α :=
  (List.range (S + 1)).map fun s => (cols s).getD idx d

/-- `extractRow` length is `S + 1`. -/
theorem length_extractRow {α : Type} (d : α) (idx : Nat) (cols : Nat → List α) (S : Nat) :
    (extractRow d idx cols S).length = S + 1 := by
  simp [extractRow]

/-- Two-element list sum decomposition using `getD 0` and `getD 1`. -/
theorem listSum_le_two {α : Type} (d : α) (w : α → Nat) (hw : w d = 0)
    (l : List α) (hl : l.length ≤ 2) :
    listSum l w = w (l.getD 0 d) + w (l.getD 1 d) := by
  match l with
  | [] => simp [listSum_nil, hw]
  | [a] => simp [listSum_cons, listSum_nil, hw]
  | [a, b] => simp [listSum_cons, listSum_nil]
  | _ :: _ :: _ :: _ => simp at hl

/-- `bitsVal` of `l ++ [b]` appends weighted bit `2 ^ l.length * b.toNat`. -/
theorem bitsVal_append_singleton (l : List Bool) (b : Bool) :
    bitsVal (l ++ [b]) = bitsVal l + 2 ^ l.length * b.toNat := by
  induction l with
  | nil => simp [bitsVal]
  | cons a rest ih =>
    simp only [List.cons_append, bitsVal, List.length_cons, ih, Nat.pow_succ]
    rw [Nat.mul_add, Nat.mul_comm (2 ^ rest.length) 2, Nat.mul_assoc 2]
    omega

/-- Total `bitsVal` of extracted rows `0` and `1` equals `colsWeightedSum`. -/
theorem bitsVal_extractRows_eq {α : Type} (d : α) (ev : α → Bool) (hd : ev d = false)
    (cols : Nat → List α) (S : Nat) (hcols : ∀ s ≤ S, (cols s).length ≤ 2) :
    bitsVal ((extractRow d 0 cols S).map ev) +
      bitsVal ((extractRow d 1 cols S).map ev) =
    colsWeightedSum cols (fun a => (ev a).toNat) S := by
  have hw0 : (fun a => (ev a).toNat) d = 0 := by simp [hd]
  induction S with
  | zero =>
    simp only [extractRow, List.range_succ, List.range_zero, List.nil_append, List.map_singleton,
      bitsVal, colsWeightedSum]
    have h0 := listSum_le_two d (fun a => (ev a).toNat) hw0 (cols 0) (hcols 0 (Nat.le_refl 0))
    omega
  | succ S ih =>
    have hpre := ih (fun s hs => hcols s (Nat.le_succ_of_le hs))
    have hcol := listSum_le_two d (fun a => (ev a).toNat) hw0 (cols (S + 1)) (hcols (S + 1) (Nat.le_refl _))
    dsimp only [extractRow] at hpre ⊢
    rw [List.range_succ (n := S + 1)]
    simp only [List.map_append, List.map_singleton, bitsVal_append_singleton,
      List.length_map, List.length_range]
    rw [colsWeightedSum, hcol, Nat.mul_add (2 ^ (S + 1))]
    omega

/-- `bitsVal` of binary-bit list `(List.range k).map (fun i => decide ((M / 2^i) % 2 = 1))` equals `M % 2^k`. -/
theorem bitsVal_binaryDigits (M k : Nat) :
    bitsVal ((List.range k).map (fun i => decide ((M / 2 ^ i) % 2 = 1))) = M % 2 ^ k := by
  induction k with
  | zero => simp [bitsVal, Nat.mod_one]
  | succ k ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, bitsVal_append_singleton,
      List.length_map, List.length_range, ih]
    have hbit : (decide ((M / 2 ^ k) % 2 = 1)).toNat = (M / 2 ^ k) % 2 := by
      cases Nat.mod_two_eq_zero_or_one (M / 2 ^ k) with
      | inl h0 => simp [h0]
      | inr h1 => simp [h1]
    rw [hbit]
    have hmod_div : M % 2 ^ (k + 1) = M % 2 ^ k + 2 ^ k * ((M / 2 ^ k) % 2) := by
      have hp : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have hd1 := Nat.div_add_mod M (2 ^ k)
      have hd2 := Nat.div_add_mod (M / 2 ^ k) 2
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hlt1 : M % 2 ^ k < 2 ^ k := Nat.mod_lt M hpos
      have hlt2 : (M / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hdecomp : M = 2 ^ (k + 1) * (M / 2 ^ k / 2) + (M % 2 ^ k + 2 ^ k * ((M / 2 ^ k) % 2)) := by
        rw [hp]
        calc
          M = 2 ^ k * (M / 2 ^ k) + M % 2 ^ k := hd1.symm
          _ = 2 ^ k * (2 * (M / 2 ^ k / 2) + (M / 2 ^ k) % 2) + M % 2 ^ k := by rw [hd2]
          _ = 2 ^ k * 2 * (M / 2 ^ k / 2) + (M % 2 ^ k + 2 ^ k * ((M / 2 ^ k) % 2)) := by
              rw [Nat.mul_add, Nat.mul_assoc]; omega
      have hbound : M % 2 ^ k + 2 ^ k * ((M / 2 ^ k) % 2) < 2 ^ (k + 1) := by
        rw [hp]
        have : 2 ^ k * ((M / 2 ^ k) % 2) ≤ 2 ^ k := by
          cases Nat.mod_two_eq_zero_or_one (M / 2 ^ k) with
          | inl h0 => simp [h0]
          | inr h1 => simp [h1]
        omega
      have hml :
          M % 2 ^ (k + 1) =
            (2 ^ (k + 1) * (M / 2 ^ k / 2) + (M % 2 ^ k + 2 ^ k * ((M / 2 ^ k) % 2))) % 2 ^ (k + 1) :=
        congrArg (· % 2 ^ (k + 1)) hdecomp
      rw [hml, Nat.add_comm (2 ^ (k + 1) * (M / 2 ^ k / 2)), Nat.mul_comm (2 ^ (k + 1)),
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbound]
    omega

/-- Full `ADD_2` output bit list over `0..S` (`B_2`) from reduced `≤ 2`-wire columns. -/
def add2ListB2 {n : Nat} (cols : Nat → List (B2Form n)) (S : Nat) : List (B2Form n) :=
  let as := extractRow (.const false) 0 cols S
  let bs := extractRow (.const false) 1 cols S
  (List.range (S + 1)).map (add2BitB2 as bs)

/-- Exact evaluation of `add2ListB2` modulo `2^(S+1)`. -/
theorem eval_add2ListB2 {n : Nat} (cols : Nat → List (B2Form n)) (S : Nat)
    (hcols : ∀ s ≤ S, (cols s).length ≤ 2) (x : Fin n → Bool) :
    bitsVal ((add2ListB2 cols S).map (fun f => f.eval x)) =
      (colsWeightedSum cols (fun f => (f.eval x).toNat) S) % 2 ^ (S + 1) := by
  dsimp only [add2ListB2]
  rw [List.map_map]
  have heq :
      List.map ((fun f => B2Form.eval f x) ∘
          add2BitB2 (extractRow (.const false) 0 cols S) (extractRow (.const false) 1 cols S))
        (List.range (S + 1)) =
      (List.range (S + 1)).map
        (fun k => decide (((colsWeightedSum cols (fun f => (f.eval x).toNat) S) / 2 ^ k) % 2 = 1)) := by
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply, eval_add2BitB2]
    rw [bitsVal_extractRows_eq (.const false) (fun f => f.eval x) rfl cols S hcols]
  rw [heq, bitsVal_binaryDigits]

/-- Leaf-size bound for every bit `k ≤ S` of `add2ListB2` under geometric column bound `C * aBase^s`. -/
theorem leafSize_add2BitB2_extract_le {n : Nat} (cols : Nat → List (B2Form n)) (S k : Nat)
    (C aBase : Rat) (hC : 1 ≤ C) (ha : 1 ≤ aBase)
    (hcols : ∀ s, ∀ f ∈ cols s, (f.leafSize : Rat) ≤ C * aBase ^ s) :
    let as := extractRow (.const false) 0 cols S
    let bs := extractRow (.const false) 1 cols S
    ((add2BitB2 as bs k).leafSize : Rat) ≤
      (4 : Rat) * ((k + 1 : Nat) : Rat) * C * aBase ^ k := by
  intro as bs
  have hC0 : 0 ≤ C := Rat.le_trans (by decide : (0 : Rat) ≤ 1) hC
  have ha0 : 0 ≤ aBase := Rat.le_trans (by decide : (0 : Rat) ≤ 1) ha
  have hget : ∀ idx s, ((extractRow (.const false : B2Form n) idx cols S).getD s (.const false) |>.leafSize : Rat) ≤
      C * aBase ^ s := by
    intro idx s
    by_cases hs : s < S + 1
    · have hmem_range : s ∈ List.range (S + 1) := List.mem_range.mpr hs
      have hlen : s < (extractRow (.const false : B2Form n) idx cols S).length := by
        simpa [length_extractRow]
      have hget_eq : (extractRow (.const false : B2Form n) idx cols S).getD s (.const false) =
          (cols s).getD idx (.const false) := by
        simp [extractRow, List.getD_eq_getElem?_getD, hs]
      rw [hget_eq]
      cases hget_col : (cols s)[idx]? with
      | none =>
        simp only [List.getD, hget_col, Option.getD_none]
        have hcf : ((B2Form.const false : B2Form n).leafSize : Rat) = 0 := rfl
        rw [hcf]
        exact Rat.le_trans (by rw [Rat.one_mul]; decide)
          (rat_mul_le_mul hC (rat_pow_ge_one ha s) (by decide) (by decide))
      | some f =>
        simp only [List.getD, hget_col, Option.getD_some]
        exact hcols s f (List.mem_of_getElem? hget_col)
    · have hget_none : (extractRow (.const false : B2Form n) idx cols S)[s]? = none := by
        apply List.getElem?_eq_none
        simp [length_extractRow]
        omega
      simp only [List.getD, hget_none, Option.getD_none]
      have hcf : ((B2Form.const false : B2Form n).leafSize : Rat) = 0 := rfl
      rw [hcf]
      exact Rat.le_trans (by rw [Rat.one_mul]; decide)
        (rat_mul_le_mul hC (rat_pow_ge_one ha s) (by decide) (by decide))
  have hbit := leafSize_add2BitB2_le as bs k
  have hbit_r : ((add2BitB2 as bs k).leafSize : Rat) ≤
      2 * listRatSum ((List.range (k + 1)).map fun i =>
        ((as.getD i (.const false)).leafSize : Rat) + ((bs.getD i (.const false)).leafSize : Rat)) := by
    have hr := Rat.natCast_le_natCast.mpr hbit
    simp only [Rat.natCast_mul, natCast_listSum] at hr
    have hmap :
        listRatSum ((List.range (k + 1)).map fun a =>
          (((as.getD a (.const false)).leafSize + (bs.getD a (.const false)).leafSize : Nat) : Rat)) =
        listRatSum ((List.range (k + 1)).map fun i =>
          ((as.getD i (.const false)).leafSize : Rat) + ((bs.getD i (.const false)).leafSize : Rat)) := by
      congr 1; apply List.map_congr_left; intro i _; simp [Rat.natCast_add]
    have h2c : ((2 : Nat) : Rat) = 2 := rfl
    simpa only [hmap, h2c] using hr
  have hmono : ∀ i ∈ List.range (k + 1), aBase ^ i ≤ aBase ^ k := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
    clear hbit hbit_r hget hi
    induction hik with
    | refl => exact Rat.le_refl
    | step _ ih => exact Rat.le_trans ih (rat_pow_le_succ ha _)
  have hsum_le :
      listRatSum ((List.range (k + 1)).map fun i =>
        ((as.getD i (.const false)).leafSize : Rat) + ((bs.getD i (.const false)).leafSize : Rat)) ≤
      ((k + 1 : Nat) : Rat) * (2 * (C * aBase ^ k)) := by
    have hconst :
        ((k + 1 : Nat) : Rat) * (2 * (C * aBase ^ k)) =
        listRatSum ((List.range (k + 1)).map fun _ => 2 * (C * aBase ^ k)) := by
      have hlen : ∀ m (v : Rat), listRatSum ((List.range m).map fun _ => v) = (m : Rat) * v := by
        intro m v
        induction m with
        | zero => simp [listRatSum, Rat.zero_mul]
        | succ m ihm =>
          simp only [List.range_succ, List.map_append, List.map_singleton]
          clear hbit hbit_r hget hmono
          have happ : ∀ l (x : Rat), listRatSum (l ++ [x]) = listRatSum l + x := by
            intro l x
            induction l with
            | nil => simp [listRatSum, Rat.add_zero, Rat.zero_add]
            | cons a t ihl => simp [listRatSum, ihl, Rat.add_assoc]
          have h1c : ((1 : Nat) : Rat) = 1 := rfl
          rw [happ, ihm, Rat.natCast_add, Rat.add_mul, h1c, Rat.one_mul]
      exact (hlen (k + 1) _).symm
    rw [hconst]
    apply listRatSum_le_listRatSum
    intro i hi
    have hi_le := hmono i hi
    have ha_i := Rat.le_trans (hget 0 i) (Rat.mul_le_mul_of_nonneg_left hi_le hC0)
    have hb_i := Rat.le_trans (hget 1 i) (Rat.mul_le_mul_of_nonneg_left hi_le hC0)
    have hsum := rat_add_le_add ha_i hb_i
    have h2 : 2 * (C * aBase ^ k) = C * aBase ^ k + C * aBase ^ k := by
      have ht : (2 : Rat) = ((1 + 1 : Nat) : Rat) := rfl
      have h1c : ((1 : Nat) : Rat) = 1 := rfl
      rw [ht, Rat.natCast_add, Rat.add_mul, h1c, Rat.one_mul]
    rwa [← h2] at hsum
  have hmul2 := Rat.mul_le_mul_of_nonneg_left hsum_le (by decide : (0 : Rat) ≤ 2)
  have h224 : 2 * (((k + 1 : Nat) : Rat) * (2 * (C * aBase ^ k))) =
      4 * ((k + 1 : Nat) : Rat) * C * aBase ^ k := by
    have h22 : (4 : Rat) = 2 * 2 := by
      change ((4 : Nat) : Rat) = ((2 : Nat) : Rat) * ((2 : Nat) : Rat)
      exact Rat.natCast_mul 2 2
    rw [Rat.mul_comm ((k + 1 : Nat) : Rat) (2 * (C * aBase ^ k)),
        Rat.mul_assoc 2 (C * aBase ^ k) ((k + 1 : Nat) : Rat),
        ← Rat.mul_assoc 2 2 _, ← h22,
        Rat.mul_comm (C * aBase ^ k) ((k + 1 : Nat) : Rat),
        ← Rat.mul_assoc 4 ((k + 1 : Nat) : Rat) (C * aBase ^ k),
        ← Rat.mul_assoc (4 * ((k + 1 : Nat) : Rat)) C (aBase ^ k)]
  exact Rat.le_trans hbit_r (by rw [← h224]; exact hmul2)

/-- Full `ADD_2` output bit list over `0..S` (`B_0`) from reduced `≤ 2`-wire columns. -/
def add2ListB0 {n : Nat} (cols : Nat → List (B0Form n)) (S : Nat) : List (B0Form n) :=
  let as := extractRow (.const false) 0 cols S
  let bs := extractRow (.const false) 1 cols S
  (List.range (S + 1)).map (add2BitB0 as bs)

/-- Exact evaluation of `add2ListB0` modulo `2^(S+1)`. -/
theorem eval_add2ListB0 {n : Nat} (cols : Nat → List (B0Form n)) (S : Nat)
    (hcols : ∀ s ≤ S, (cols s).length ≤ 2) (x : Fin n → Bool) :
    bitsVal ((add2ListB0 cols S).map (fun f => f.eval x)) =
      (colsWeightedSum cols (fun f => (f.eval x).toNat) S) % 2 ^ (S + 1) := by
  dsimp only [add2ListB0]
  rw [List.map_map]
  have heq :
      List.map ((fun f => B0Form.eval f x) ∘
          add2BitB0 (extractRow (.const false) 0 cols S) (extractRow (.const false) 1 cols S))
        (List.range (S + 1)) =
      (List.range (S + 1)).map
        (fun k => decide (((colsWeightedSum cols (fun f => (f.eval x).toNat) S) / 2 ^ k) % 2 = 1)) := by
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply, eval_add2BitB0]
    rw [bitsVal_extractRows_eq (.const false) (fun f => f.eval x) rfl cols S hcols]
  rw [heq, bitsVal_binaryDigits]

/-- Leaf-size bound for every bit `k ≤ S` of `add2ListB0` under geometric column bound `C * aBase^s`. -/
theorem leafSize_add2BitB0_extract_le {n : Nat} (cols : Nat → List (B0Form n)) (S k : Nat)
    (C aBase : Rat) (hC : 1 ≤ C) (ha : 1 ≤ aBase)
    (hcols : ∀ s, ∀ f ∈ cols s, (f.leafSize : Rat) ≤ C * aBase ^ s) :
    let as := extractRow (.const false) 0 cols S
    let bs := extractRow (.const false) 1 cols S
    ((add2BitB0 as bs k).leafSize : Rat) ≤
      (8 : Rat) * ((k + 1 : Nat) : Rat) * C * aBase ^ k := by
  intro as bs
  have hC0 : 0 ≤ C := Rat.le_trans (by decide : (0 : Rat) ≤ 1) hC
  have ha0 : 0 ≤ aBase := Rat.le_trans (by decide : (0 : Rat) ≤ 1) ha
  have hget : ∀ idx s, ((extractRow (.const false : B0Form n) idx cols S).getD s (.const false) |>.leafSize : Rat) ≤
      C * aBase ^ s := by
    intro idx s
    by_cases hs : s < S + 1
    · have hget_eq : (extractRow (.const false : B0Form n) idx cols S).getD s (.const false) =
          (cols s).getD idx (.const false) := by
        simp [extractRow, List.getD_eq_getElem?_getD, hs]
      rw [hget_eq]
      cases hget_col : (cols s)[idx]? with
      | none =>
        simp only [List.getD, hget_col, Option.getD_none]
        have hcf : ((B0Form.const false : B0Form n).leafSize : Rat) = 0 := rfl
        rw [hcf]
        exact Rat.le_trans (by rw [Rat.one_mul]; decide)
          (rat_mul_le_mul hC (rat_pow_ge_one ha s) (by decide) (by decide))
      | some f =>
        simp only [List.getD, hget_col, Option.getD_some]
        exact hcols s f (List.mem_of_getElem? hget_col)
    · have hget_none : (extractRow (.const false : B0Form n) idx cols S)[s]? = none := by
        apply List.getElem?_eq_none
        simp [length_extractRow]
        omega
      simp only [List.getD, hget_none, Option.getD_none]
      have hcf : ((B0Form.const false : B0Form n).leafSize : Rat) = 0 := rfl
      rw [hcf]
      exact Rat.le_trans (by rw [Rat.one_mul]; decide)
        (rat_mul_le_mul hC (rat_pow_ge_one ha s) (by decide) (by decide))
  have hbit := leafSize_add2BitB0_le as bs k
  have hbit_r : ((add2BitB0 as bs k).leafSize : Rat) ≤
      4 * listRatSum ((List.range (k + 1)).map fun i =>
        ((as.getD i (.const false)).leafSize : Rat) + ((bs.getD i (.const false)).leafSize : Rat)) := by
    have hr := Rat.natCast_le_natCast.mpr hbit
    simp only [Rat.natCast_mul, natCast_listSum] at hr
    have hmap :
        listRatSum ((List.range (k + 1)).map fun a =>
          (((as.getD a (.const false)).leafSize + (bs.getD a (.const false)).leafSize : Nat) : Rat)) =
        listRatSum ((List.range (k + 1)).map fun i =>
          ((as.getD i (.const false)).leafSize : Rat) + ((bs.getD i (.const false)).leafSize : Rat)) := by
      congr 1; apply List.map_congr_left; intro i _; simp [Rat.natCast_add]
    have h4c : ((4 : Nat) : Rat) = 4 := rfl
    simpa only [hmap, h4c] using hr
  have hmono : ∀ i ∈ List.range (k + 1), aBase ^ i ≤ aBase ^ k := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
    clear hbit hbit_r hget hi
    induction hik with
    | refl => exact Rat.le_refl
    | step _ ih => exact Rat.le_trans ih (rat_pow_le_succ ha _)
  have hsum_le :
      listRatSum ((List.range (k + 1)).map fun i =>
        ((as.getD i (.const false)).leafSize : Rat) + ((bs.getD i (.const false)).leafSize : Rat)) ≤
      ((k + 1 : Nat) : Rat) * (2 * (C * aBase ^ k)) := by
    have hconst :
        ((k + 1 : Nat) : Rat) * (2 * (C * aBase ^ k)) =
        listRatSum ((List.range (k + 1)).map fun _ => 2 * (C * aBase ^ k)) := by
      have hlen : ∀ m (v : Rat), listRatSum ((List.range m).map fun _ => v) = (m : Rat) * v := by
        intro m v
        induction m with
        | zero => simp [listRatSum, Rat.zero_mul]
        | succ m ihm =>
          simp only [List.range_succ, List.map_append, List.map_singleton]
          clear hbit hbit_r hget hmono
          have happ : ∀ l (x : Rat), listRatSum (l ++ [x]) = listRatSum l + x := by
            intro l x
            induction l with
            | nil => simp [listRatSum, Rat.add_zero, Rat.zero_add]
            | cons a t ihl => simp [listRatSum, ihl, Rat.add_assoc]
          have h1c : ((1 : Nat) : Rat) = 1 := rfl
          rw [happ, ihm, Rat.natCast_add, Rat.add_mul, h1c, Rat.one_mul]
      exact (hlen (k + 1) _).symm
    rw [hconst]
    apply listRatSum_le_listRatSum
    intro i hi
    have hi_le := hmono i hi
    have ha_i := Rat.le_trans (hget 0 i) (Rat.mul_le_mul_of_nonneg_left hi_le hC0)
    have hb_i := Rat.le_trans (hget 1 i) (Rat.mul_le_mul_of_nonneg_left hi_le hC0)
    have hsum := rat_add_le_add ha_i hb_i
    have h2 : 2 * (C * aBase ^ k) = C * aBase ^ k + C * aBase ^ k := by
      have ht : (2 : Rat) = ((1 + 1 : Nat) : Rat) := rfl
      have h1c : ((1 : Nat) : Rat) = 1 := rfl
      rw [ht, Rat.natCast_add, Rat.add_mul, h1c, Rat.one_mul]
    rwa [← h2] at hsum
  have hmul4 := Rat.mul_le_mul_of_nonneg_left hsum_le (by decide : (0 : Rat) ≤ 4)
  have h428 : 4 * (((k + 1 : Nat) : Rat) * (2 * (C * aBase ^ k))) =
      8 * ((k + 1 : Nat) : Rat) * C * aBase ^ k := by
    have h42 : (4 : Rat) * 2 = 8 := by
      change ((4 : Nat) : Rat) * ((2 : Nat) : Rat) = ((8 : Nat) : Rat)
      exact (Rat.natCast_mul 4 2).symm
    rw [Rat.mul_comm ((k + 1 : Nat) : Rat) (2 * (C * aBase ^ k)),
        Rat.mul_assoc 2 (C * aBase ^ k) ((k + 1 : Nat) : Rat),
        ← Rat.mul_assoc 4 2 _, h42,
        Rat.mul_comm (C * aBase ^ k) ((k + 1 : Nat) : Rat),
        ← Rat.mul_assoc 8 ((k + 1 : Nat) : Rat) (C * aBase ^ k),
        ← Rat.mul_assoc (8 * ((k + 1 : Nat) : Rat)) C (aBase ^ k)]
  exact Rat.le_trans hbit_r (by rw [← h428]; exact hmul4)

/-- Telescoping exact bound: `∑_{s=0}^S (s+1)*(1999/2000)^s + (2000*(S+1)+4000000)*(1999/2000)^(S+1) = 4000000`. -/
theorem geom_1999_2000_telescope (S : Nat) :
    let r : Rat := 1999 / 2000
    listRatSum ((List.range (S + 1)).map fun s => ((s + 1 : Nat) : Rat) * r ^ s) +
      ((2000 * (S + 1) + 4000000 : Nat) : Rat) * r ^ (S + 1) = 4000000 := by
  intro r
  have hr : r = ((1999 : Nat) : Rat) / ((2000 : Nat) : Rat) := rfl
  have hdiv2000 : r * ((2000 : Nat) : Rat) = ((1999 : Nat) : Rat) := by
    have hne : (2000 : Rat) ≠ 0 := by decide
    have h2000c : ((2000 : Nat) : Rat) = 2000 := rfl
    have h1999c : ((1999 : Nat) : Rat) = 1999 := rfl
    rw [hr, h2000c, h1999c, Rat.div_def, Rat.mul_assoc, Rat.mul_comm (2000 : Rat)⁻¹,
        Rat.mul_inv_cancel _ hne, Rat.mul_one]
  have hstep : ∀ k : Nat,
      ((k + 2 : Nat) : Rat) * r ^ (k + 1) + ((2000 * (k + 2) + 4000000 : Nat) : Rat) * r ^ (k + 2) =
      ((2000 * (k + 1) + 4000000 : Nat) : Rat) * r ^ (k + 1) := by
    intro k
    have hcoeff :
        ((k + 2 : Nat) : Rat) + ((2000 * (k + 2) + 4000000 : Nat) : Rat) * r =
        ((2000 * (k + 1) + 4000000 : Nat) : Rat) := by
      have hsp : 2000 * (k + 2) + 4000000 = 2000 * (k + 2 + 2000) := by omega
      rw [hsp, Rat.natCast_mul, Rat.mul_assoc ((2000 : Nat) : Rat),
          Rat.mul_comm ((k + 2 + 2000 : Nat) : Rat) r,
          ← Rat.mul_assoc ((2000 : Nat) : Rat) r,
          Rat.mul_comm ((2000 : Nat) : Rat) r, hdiv2000,
          ← Rat.natCast_mul, ← Rat.natCast_add]
      have hk : k + 1999 * k = 2000 * k := by
        rw [Nat.add_comm k (1999 * k), ← Nat.succ_mul 1999 k]
      have hc : 2 + 1999 * (2 + 2000) = 2000 + 4000000 := by decide
      have hn : k + 2 + 1999 * (k + 2 + 2000) = 2000 * (k + 1) + 4000000 := by
        rw [Nat.add_assoc k 2 2000, Nat.mul_add 1999 k (2 + 2000),
            Nat.add_assoc k 2, ← Nat.add_assoc 2 (1999 * k), Nat.add_comm 2 (1999 * k),
            Nat.add_assoc (1999 * k) 2, ← Nat.add_assoc k (1999 * k),
            hk, hc, ← Nat.add_assoc, ← Nat.mul_succ 2000 k]
      rw [hn]
    rw [Rat.pow_succ r (k + 1), Rat.mul_comm (r ^ (k + 1)) r,
        ← Rat.mul_assoc ((2000 * (k + 2) + 4000000 : Nat) : Rat) r, ← Rat.add_mul, hcoeff]
  have happ : ∀ l (x : Rat), listRatSum (l ++ [x]) = listRatSum l + x := by
    intro l x
    induction l with
    | nil => simp [listRatSum, Rat.add_zero, Rat.zero_add]
    | cons a t ihl => simp [listRatSum, ihl, Rat.add_assoc]
  induction S with
  | zero =>
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_singleton, listRatSum,
      Rat.add_zero, Rat.pow_zero, Rat.mul_one, Nat.zero_add]
    have h1c : ((1 : Nat) : Rat) = 1 := rfl
    have h0 : 1 + ((2000 * 1 + 4000000 : Nat) : Rat) * r = (4000000 : Rat) := by
      have hsp : 2000 * 1 + 4000000 = 2000 * 2001 := by decide
      rw [hsp, Rat.natCast_mul, Rat.mul_assoc ((2000 : Nat) : Rat),
          Rat.mul_comm ((2001 : Nat) : Rat) r,
          ← Rat.mul_assoc ((2000 : Nat) : Rat) r,
          Rat.mul_comm ((2000 : Nat) : Rat) r, hdiv2000,
          ← Rat.natCast_mul, ← h1c, ← Rat.natCast_add]
      have h4m : ((4000000 : Nat) : Rat) = (4000000 : Rat) := rfl
      rw [← h4m]
    rwa [Rat.pow_one]
  | succ S ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, happ, Rat.add_assoc, hstep S]
    exact ih

/-- Explicit `≤ 4000000` cap on `∑_{s=0}^S (s+1) * (1999/2000)^s`. -/
theorem geom_1999_2000_sum_le (S : Nat) :
    listRatSum ((List.range (S + 1)).map fun s =>
      ((s + 1 : Nat) : Rat) * ((1999 : Rat) / 2000) ^ s) ≤ 4000000 := by
  have htel := geom_1999_2000_telescope S
  have hrem0 : 0 ≤ ((2000 * (S + 1) + 4000000 : Nat) : Rat) * ((1999 : Rat) / 2000) ^ (S + 1) :=
    Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
      (Rat.pow_nonneg (rat_div_nonneg (by decide) (by decide)))
  have h1 := rat_add_le_add_left
    (listRatSum ((List.range (S + 1)).map fun s =>
      ((s + 1 : Nat) : Rat) * ((1999 : Rat) / 2000) ^ s)) hrem0
  rw [Rat.add_zero] at h1
  rwa [htel] at h1

/-- Binary-weighted MSB-first pairs `[(2^S, y S), ..., (1, y 0)]` for Shannon expansion. -/
def shannonBits {α : Type} (y : Nat → α) : Nat → List (Nat × α)
  | 0 => [(1, y 0)]
  | s + 1 => (2 ^ (s + 1), y (s + 1)) :: shannonBits y s

/-- Binary-weighted sum over `shannonBits y S` equals `bitsVal` over `0..S`. -/
theorem listSum_shannonBits_eq_bitsVal {α : Type} (y : Nat → α) (ev : α → Bool) (S : Nat) :
    listSum (shannonBits y S) (fun (w, a) => if ev a then w else 0) =
      bitsVal ((List.range (S + 1)).map fun s => ev (y s)) := by
  induction S with
  | zero =>
    simp [shannonBits, listSum_cons, listSum_nil, bitsVal]
    cases ev (y 0) <;> simp
  | succ S ih =>
    simp only [shannonBits, listSum_cons, List.range_succ, List.map_append, List.map_singleton,
      bitsVal_append_singleton, List.length_map, List.length_range, ih]
    cases ev (y (S + 1)) <;> simp <;> omega

/-- Abstract Shannon tree size recurrence `2 * ls S + 2 * prev`. -/
def shannonTreeBound (ls : Nat → Nat) : Nat → Nat
  | 0 => 2 * ls 0 + 2
  | s + 1 => 2 * ls (s + 1) + 2 * shannonTreeBound ls s

/-- Geometric envelope bound `shannonTreeBound ls S ≤ 2^(S+1) * (1 + 4000000 * M)` when
`ls s ≤ M * (s + 1) * (1999/1000)^s`. -/
theorem shannonTreeBound_geom_le (ls : Nat → Nat) (S : Nat) (M : Rat) (hM : 0 ≤ M)
    (hls : ∀ s ≤ S, (ls s : Rat) ≤ M * ((s + 1 : Nat) : Rat) * ((1999 : Rat) / 1000) ^ s) :
    (shannonTreeBound ls S : Rat) ≤
      ((2 ^ (S + 1) : Nat) : Rat) * (1 + 4000000 * M) := by
  have hr_split : ∀ s : Nat,
      (((1999 : Rat) / 1000) ^ s) = ((2 ^ s : Nat) : Rat) * (((1999 : Rat) / 2000) ^ s) := by
    intro s
    have h12 : ((1999 : Rat) / 1000) = (2 : Rat) * ((1999 : Rat) / 2000) := by
      have h1000_ne : (1000 : Rat) ≠ 0 := by decide
      have h2000_ne : (2000 : Rat) ≠ 0 := by decide
      rw [Rat.div_def, Rat.div_def, Rat.mul_comm (2 : Rat), Rat.mul_assoc]
      congr 1
      apply rat_eq_of_mul_eq_right h1000_ne
      apply rat_eq_of_mul_eq_right h2000_ne
      calc
        (1000 : Rat)⁻¹ * (1000 : Rat) * (2000 : Rat)
            = 1 * (2000 : Rat) := by rw [Rat.mul_comm (1000 : Rat)⁻¹, Rat.mul_inv_cancel _ h1000_ne]
        _ = (2000 : Rat) := Rat.one_mul _
        _ = (2 : Rat) * (1000 : Rat) := by
            change ((2000 : Nat) : Rat) = ((2 : Nat) : Rat) * ((1000 : Nat) : Rat)
            exact Rat.natCast_mul 2 1000
        _ = 1 * (2 : Rat) * (1000 : Rat) := by rw [Rat.one_mul]
        _ = (2000 : Rat)⁻¹ * (2 : Rat) * (1000 : Rat) * (2000 : Rat) := by
            rw [Rat.mul_assoc ((2000 : Rat)⁻¹ * 2) 1000 2000,
                Rat.mul_comm (1000 : Rat) 2000,
                ← Rat.mul_assoc ((2000 : Rat)⁻¹ * 2) 2000 1000,
                Rat.mul_assoc (2000 : Rat)⁻¹ 2 2000,
                Rat.mul_comm (2 : Rat) 2000,
                ← Rat.mul_assoc (2000 : Rat)⁻¹ 2000 2,
                Rat.mul_comm (2000 : Rat)⁻¹ 2000,
                Rat.mul_inv_cancel _ h2000_ne]
    rw [h12, rat_mul_pow, rat_two_pow_natCast]
  have hsum_bound : ∀ k : Nat, (∀ s ≤ k, (ls s : Rat) ≤ M * ((s + 1 : Nat) : Rat) * ((1999 : Rat) / 1000) ^ s) →
      (shannonTreeBound ls k : Rat) ≤
        ((2 ^ (k + 1) : Nat) : Rat) *
          (1 + M * listRatSum ((List.range (k + 1)).map fun s =>
            ((s + 1 : Nat) : Rat) * ((1999 : Rat) / 2000) ^ s)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [shannonTreeBound, List.range_succ, List.range_zero, List.nil_append,
        List.map_singleton, listRatSum, Rat.add_zero, Rat.pow_zero, Rat.mul_one, Nat.zero_add,
        Nat.pow_one]
      have h0 := hk 0 (Nat.le_refl 0)
      simp only [Rat.pow_zero, Rat.mul_one] at h0
      have h1c : ((1 : Nat) : Rat) = 1 := rfl
      have h2c : ((2 : Nat) : Rat) = 2 := rfl
      rw [Rat.natCast_add, Rat.natCast_mul, h1c, h2c]
      have hmul := Rat.mul_le_mul_of_nonneg_left h0 (by decide : (0 : Rat) ≤ 2)
      have hadd := rat_add_le_add_right (2 : Rat) hmul
      simp only [Nat.zero_add, h1c] at hadd
      have h2eq : (2 : Rat) * (1 + M * 1) = 2 * (M * 1) + 2 := by
        rw [Rat.mul_add, Rat.mul_one, Rat.add_comm]
      rwa [← h2eq] at hadd
    | succ k ih =>
      have hk_pre := ih (fun s hs => hk s (Nat.le_succ_of_le hs))
      have hk_top := hk (k + 1) (Nat.le_refl _)
      rw [hr_split (k + 1)] at hk_top
      have h2top : (2 : Rat) * (ls (k + 1) : Rat) ≤
          ((2 ^ (k + 2) : Nat) : Rat) * (M * ((k + 2 : Nat) : Rat) * ((1999 : Rat) / 2000) ^ (k + 1)) := by
        have hmul := Rat.mul_le_mul_of_nonneg_left hk_top (by decide : (0 : Rat) ≤ 2)
        have hp : ((2 ^ (k + 2) : Nat) : Rat) = 2 * ((2 ^ (k + 1) : Nat) : Rat) := by
          rw [Nat.pow_succ, Nat.mul_comm, Rat.natCast_mul]; rfl
        have hrhs :
            2 * (M * ((k + 2 : Nat) : Rat) * (((2 ^ (k + 1) : Nat) : Rat) * ((1999 : Rat) / 2000) ^ (k + 1))) =
            ((2 ^ (k + 2) : Nat) : Rat) * (M * ((k + 2 : Nat) : Rat) * ((1999 : Rat) / 2000) ^ (k + 1)) := by
          rw [hp, Rat.mul_comm ((2 ^ (k + 1) : Nat) : Rat) (((1999 : Rat) / 2000) ^ (k + 1)),
              ← Rat.mul_assoc (M * ((k + 2 : Nat) : Rat)),
              Rat.mul_comm (M * ((k + 2 : Nat) : Rat) * _) ((2 ^ (k + 1) : Nat) : Rat),
              ← Rat.mul_assoc 2]
        rwa [hrhs] at hmul
      have h2pre : (2 : Rat) * (shannonTreeBound ls k : Rat) ≤
          ((2 ^ (k + 2) : Nat) : Rat) * (1 + M * listRatSum ((List.range (k + 1)).map fun s =>
            ((s + 1 : Nat) : Rat) * ((1999 : Rat) / 2000) ^ s)) := by
        have hmul := Rat.mul_le_mul_of_nonneg_left hk_pre (by decide : (0 : Rat) ≤ 2)
        have hp : ((2 ^ (k + 2) : Nat) : Rat) = 2 * ((2 ^ (k + 1) : Nat) : Rat) := by
          rw [Nat.pow_succ, Nat.mul_comm, Rat.natCast_mul]; rfl
        rwa [← Rat.mul_assoc 2, ← hp] at hmul
      have happ : ∀ l (x : Rat), listRatSum (l ++ [x]) = listRatSum l + x := by
        intro l x; induction l with
        | nil => simp [listRatSum, Rat.add_zero, Rat.zero_add]
        | cons a t ihl => simp [listRatSum, ihl, Rat.add_assoc]
      simp only [shannonTreeBound, Rat.natCast_add, Rat.natCast_mul]
      have hcomb := rat_add_le_add h2top h2pre
      have hrhs_eq :
          ((2 ^ (k + 2) : Nat) : Rat) * (M * ((k + 2 : Nat) : Rat) * ((1999 : Rat) / 2000) ^ (k + 1)) +
            ((2 ^ (k + 2) : Nat) : Rat) * (1 + M * listRatSum ((List.range (k + 1)).map fun s =>
              ((s + 1 : Nat) : Rat) * ((1999 : Rat) / 2000) ^ s)) =
          ((2 ^ (k + 2) : Nat) : Rat) * (1 + M * listRatSum ((List.range (k + 2)).map fun s =>
              ((s + 1 : Nat) : Rat) * ((1999 : Rat) / 2000) ^ s)) := by
        simp only [List.range_succ, List.map_append, List.map_singleton, happ]
        rw [← Rat.mul_add]
        congr 1
        rw [Rat.add_comm (M * _ * _), Rat.add_assoc 1,
            Rat.mul_assoc M ((k + 2 : Nat) : Rat), ← Rat.mul_add M]
      exact Rat.le_trans hcomb (by rw [hrhs_eq]; simp only [Rat.natCast_add]; exact Rat.le_refl)
  have h1 := hsum_bound S hls
  have hgeom := Rat.mul_le_mul_of_nonneg_left (geom_1999_2000_sum_le S) hM
  have h1p := rat_add_le_add_left (1 : Rat) hgeom
  rw [Rat.mul_comm M 4000000] at h1p
  exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left h1p
    (Rat.natCast_le_natCast.mpr (Nat.zero_le _)))

/-- `B_2` mux `if c then t else e` (`2` gates, `2*c.leafSize + t.leafSize + e.leafSize`). -/
def b2Ite {n : Nat} (c t e : B2Form n) : B2Form n :=
  b2Or (b2And c t) (.gate (fun a b => (!a) && b) c e)

/-- `b2Ite` evaluation. -/
theorem eval_b2Ite {n : Nat} (c t e : B2Form n) (x : Fin n → Bool) :
    (b2Ite c t e).eval x = if c.eval x then t.eval x else e.eval x := by
  simp only [b2Ite, b2Or, b2And, B2Form.eval]
  cases c.eval x <;> simp

/-- Exact `leafSize` of `b2Ite`. -/
theorem leafSize_b2Ite {n : Nat} (c t e : B2Form n) :
    (b2Ite c t e).leafSize = 2 * c.leafSize + t.leafSize + e.leafSize := by
  simp only [b2Ite, b2Or, b2And, B2Form.leafSize]
  omega

/-- MSB-first Shannon expansion of symmetric function `σ : Nat → Bool` over `B_2`. -/
def shannonMSB_B2 {n : Nat} (σ : Nat → Bool) (acc : Nat) : List (Nat × B2Form n) → B2Form n
  | [] => .const (σ acc)
  | (w, bit) :: rest => b2Ite bit (shannonMSB_B2 σ (acc + w) rest) (shannonMSB_B2 σ acc rest)

/-- Exact evaluation of `shannonMSB_B2`. -/
theorem eval_shannonMSB_B2 {n : Nat} (σ : Nat → Bool) (acc : Nat) (ps : List (Nat × B2Form n))
    (x : Fin n → Bool) :
    (shannonMSB_B2 σ acc ps).eval x =
      σ (acc + listSum ps (fun (w, f) => if f.eval x then w else 0)) := by
  induction ps generalizing acc with
  | nil => simp [shannonMSB_B2, B2Form.eval, listSum_nil]
  | cons p rest ih =>
    rcases p with ⟨w, bit⟩
    simp only [shannonMSB_B2, eval_b2Ite, listSum_cons]
    cases h : bit.eval x with
    | true => simp [ih, Nat.add_assoc]
    | false => simp [ih]

/-- Exact `shannonTreeBound` envelope for `shannonMSB_B2 (shannonBits y S)`. -/
theorem leafSize_shannonMSB_B2_le {n : Nat} (σ : Nat → Bool) (acc : Nat) (y : Nat → B2Form n) (S : Nat) :
    (shannonMSB_B2 σ acc (shannonBits y S)).leafSize ≤
      shannonTreeBound (fun s => (y s).leafSize) S := by
  induction S generalizing acc with
  | zero =>
    simp only [shannonBits, shannonMSB_B2, leafSize_b2Ite, B2Form.leafSize, shannonTreeBound]
    omega
  | succ S ih =>
    simp only [shannonBits, shannonMSB_B2, leafSize_b2Ite, shannonTreeBound]
    have h1 := ih (acc + 2 ^ (S + 1))
    have h2 := ih acc
    omega

/-- `B_0` mux `(c ∧ t) ∨ (¬c ∧ e)` (`2*c.leafSize + t.leafSize + e.leafSize`). -/
def b0Ite {n : Nat} (c t e : B0Form n) : B0Form n :=
  .or (.and c t) (.and (.not c) e)

/-- `b0Ite` evaluation. -/
theorem eval_b0Ite {n : Nat} (c t e : B0Form n) (x : Fin n → Bool) :
    (b0Ite c t e).eval x = if c.eval x then t.eval x else e.eval x := by
  simp only [b0Ite, B0Form.eval]
  cases c.eval x <;> simp

/-- Exact `leafSize` of `b0Ite`. -/
theorem leafSize_b0Ite {n : Nat} (c t e : B0Form n) :
    (b0Ite c t e).leafSize = 2 * c.leafSize + t.leafSize + e.leafSize := by
  simp only [b0Ite, B0Form.leafSize]
  omega

/-- MSB-first Shannon expansion of symmetric function `σ : Nat → Bool` over `B_0`. -/
def shannonMSB_B0 {n : Nat} (σ : Nat → Bool) (acc : Nat) : List (Nat × B0Form n) → B0Form n
  | [] => .const (σ acc)
  | (w, bit) :: rest => b0Ite bit (shannonMSB_B0 σ (acc + w) rest) (shannonMSB_B0 σ acc rest)

/-- Exact evaluation of `shannonMSB_B0`. -/
theorem eval_shannonMSB_B0 {n : Nat} (σ : Nat → Bool) (acc : Nat) (ps : List (Nat × B0Form n))
    (x : Fin n → Bool) :
    (shannonMSB_B0 σ acc ps).eval x =
      σ (acc + listSum ps (fun (w, f) => if f.eval x then w else 0)) := by
  induction ps generalizing acc with
  | nil => simp [shannonMSB_B0, B0Form.eval, listSum_nil]
  | cons p rest ih =>
    rcases p with ⟨w, bit⟩
    simp only [shannonMSB_B0, eval_b0Ite, listSum_cons]
    cases h : bit.eval x with
    | true => simp [ih, Nat.add_assoc]
    | false => simp [ih]

/-- Exact `shannonTreeBound` envelope for `shannonMSB_B0 (shannonBits y S)`. -/
theorem leafSize_shannonMSB_B0_le {n : Nat} (σ : Nat → Bool) (acc : Nat) (y : Nat → B0Form n) (S : Nat) :
    (shannonMSB_B0 σ acc (shannonBits y S)).leafSize ≤
      shannonTreeBound (fun s => (y s).leafSize) S := by
  induction S generalizing acc with
  | zero =>
    simp only [shannonBits, shannonMSB_B0, leafSize_b0Ite, B0Form.leafSize, shannonTreeBound]
    omega
  | succ S ih =>
    simp only [shannonBits, shannonMSB_B0, leafSize_b0Ite, shannonTreeBound]
    have h1 := ih (acc + 2 ^ (S + 1))
    have h2 := ih acc
    omega

end PNP.Sergeev12WeightedCSAConstructionCore
