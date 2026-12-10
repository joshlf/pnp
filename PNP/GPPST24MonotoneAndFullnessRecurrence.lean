/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotone and Fullness Recurrences for `Enum(3, t)` (`GPPST '24`)

This module formalizes the exact `ℚ(√3)` algebraic recurrences, closed-form upper bounds, and
numerical base bounds of Gurumukhani, Paturi, Pudlák, Saks, and Talebanfard, *"Local Enumeration
and Majority Lower Bounds"*, *39th Computational Complexity Conference (CCC 2024)*, LIPIcs
Vol. 300, Art. 17 (`doi:10.4230/LIPIcs.CCC.2024.17`, `arXiv:2403.09134`), covering Sections 4.2,
5.3, and 6:

1. **Exact `ℚ(√3)` Constants and Transition Inequalities (`Section 1`):**
   - `lamVal = 1 / √3`, `A1 = 2 + λ`, `A2 = 1 + 2λ`, `A3 = 3λ`, `B1 = 2 + λ²`,
     `B2 = 1 + λ + λ²`, `B3 = 2λ + λ²`, proving all monotonicity, transition (`Claims 49–50`,
     `53–56`), and numerical rounding inequalities cleanly from `√3² = 3` and rational bounds on
     `√3`.

2. **Monotone Closed Form `M'(w, d)` (`Section 2`, `Lemma 32`):**
   - Piecewise closed form `MPrime w d`, positivity (`1 ≤ MPrime w d`), antitonicity in `w`,
     `3 * MPrime w (d - 1) ≤ MPrime w d`, and the three single-step branching bounds (`A1`, `A2`,
     `A3`).

3. **Non-Monotone Recurrences `G(w, d)`, `H(w, d, y)`, and `L(w, d, y)` (`Section 3`):**
   - Piecewise closed forms `G w d` and `H w d y`, together with their exact `ℤ`-exponent `min`
     equivalences (`Propositions 47` and `51`, explicitly including `H1` in `min` and `0 ≤ w ≤ d`
     for `Q1`).
   - Direct inductive recurrence bounds (`Propositions 48` and `52`, `Lemmas 45–46`),
     `G w d ≤ H w d y ≤ MPrime w d`, monotonicity in `y`, and antitonicity in `w`.

4. **Asymptotic and Rational Reductions (`Section 4`, `Lemma 41`, `Theorem 4`, `Prop 57`, `Thm 6`):**
   - Exact `t / 3` integer-quotient reductions for both `3m ≥ t` and `3m < t`, rigorous rational
     bounds `(1164/1000)^n * (19023/10000)^t`, `2 * (11962/10000)^n * (17851/10000)^t`, and
     `(15982/10000)^n * (n + 1)` (`Theorem 4` / `Corollary 5`), corrected binary-entropy binomial
     estimate (`Prop 57` with `-` sign), and `O(1.8204^n)` bounds for bounded-negation SAT
     (`Theorem 6`).
-/

set_option autoImplicit false

namespace PNP.GPPST24MonotoneAndFullnessRecurrence

open Finset

private theorem if_t {c : Prop} [Decidable c] (h : c) {α : Sort*} {a b : α} :
    (if c then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

private theorem if_f {c : Prop} [Decidable c] (h : ¬ c) {α : Sort*} {a b : α} :
    (if c then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

/-! ## Section 1: `ℚ(√3)` Algebraic Constants and Inequalities -/

/-- The branching probability parameter `λ = 1 / √3`. -/
noncomputable def lamVal : ℝ := 1 / Real.sqrt 3

/-- Monotone / single-marked weight factor `A1 = 2 + λ`. -/
noncomputable def A1 : ℝ := 2 + lamVal

/-- Doubly-branching single-marked factor `A2 = 1 + 2λ`. -/
noncomputable def A2 : ℝ := 1 + 2 * lamVal

/-- Triply-marked factor `A3 = 3λ = √3`. -/
noncomputable def A3 : ℝ := 3 * lamVal

/-- Single-doubly-marked factor `B1 = 2 + λ² = 7 / 3`. -/
noncomputable def B1 : ℝ := 2 + lamVal ^ 2

/-- Doubly+singly-marked factor `B2 = 1 + λ + λ² = 4 / 3 + λ`. -/
noncomputable def B2 : ℝ := 1 + lamVal + lamVal ^ 2

/-- Doubly+2-singly-marked factor `B3 = 2λ + λ² = 1 / 3 + 2λ`. -/
noncomputable def B3 : ℝ := 2 * lamVal + lamVal ^ 2

/-- Tight 5-digit rational bounds on `√3` together with `√3 ^ 2 = 3`. -/
theorem sqrt3_bounds :
    (173205 / 100000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < (173206 / 100000 : ℝ) ∧
    Real.sqrt 3 ^ 2 = 3 := by
  refine ⟨?_, ?_, Real.sq_sqrt (by norm_num)⟩
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Basic algebraic properties of `lamVal = 1 / √3`. -/
theorem lamVal_props :
    0 < lamVal ∧ lamVal < 1 ∧ lamVal ^ 2 = 1 / 3 ∧
    (57735 / 100000 : ℝ) < lamVal ∧ lamVal < (57736 / 100000 : ℝ) := by
  obtain ⟨hlo, hhi, hsq⟩ := sqrt3_bounds
  have h3pos : (0 : ℝ) < Real.sqrt 3 := by linarith
  have hlam_sq : lamVal ^ 2 = 1 / 3 := by
    unfold lamVal
    rw [div_pow, one_pow, hsq]
  have hlo' : (57735 / 100000 : ℝ) < lamVal := by
    unfold lamVal
    rw [lt_div_iff₀ h3pos]
    nlinarith
  have hhi' : lamVal < (57736 / 100000 : ℝ) := by
    unfold lamVal
    rw [div_lt_iff₀ h3pos]
    nlinarith
  exact ⟨by positivity, by linarith, hlam_sq, hlo', hhi'⟩

/-- Ordering and strict `> 1` positivity of `A1, A2, A3, B1, B2, B3`. -/
theorem base_order_props :
    1 < B3 ∧ B3 < B2 ∧ B2 < B1 ∧ B1 < A1 ∧ A1 < 3 ∧
    1 < A3 ∧ A3 < A2 ∧ A2 < A1 ∧
    B3 < A3 ∧ B2 < A2 ∧ B1 < A1 := by
  obtain ⟨_, _, hsq, hlo, hhi⟩ := lamVal_props
  unfold A1 A2 A3 B1 B2 B3
  rw [hsq]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Key quadratic and cubic inequalities in `ℚ(√3)` for `Props 47–52` and `Lemma 41`. -/
theorem base_ratio_ineqs :
    B3 * B1 < B2 * B2 ∧
    A1 * B2 < A2 * B1 ∧
    A3 * B1 < A2 * B2 ∧
    A2 * B3 < A3 * B2 ∧
    A3 * A1 < A2 * A2 ∧
    A1 * B3 * B3 < A3 * B2 * B2 ∧
    3 * A2 < A1 * A1 ∧
    3 * A3 < A1 * A2 ∧
    3 * A3 ^ 2 < A2 ^ 3 ∧
    B1 ^ 3 < 3 * A1 ^ 2 ∧
    B1 ^ 3 < 3 * A1 * A2 ∧
    B1 ^ 2 * B2 < 3 * A2 ^ 2 ∧
    B2 ^ 3 < 3 * A3 ^ 2 ∧
    A1 ≤ A2 ^ 2 := by
  obtain ⟨_, _, hsq, hlo, hhi⟩ := lamVal_props
  unfold A1 A2 A3 B1 B2 B3
  rw [hsq]
  have hlam3 : lamVal ^ 3 = lamVal / 3 := by rw [pow_succ, hsq]; ring
  refine ⟨by nlinarith [hsq], by nlinarith [hsq], by nlinarith [hsq], by nlinarith [hsq],
    by nlinarith [hsq], by nlinarith [hsq, sq_nonneg lamVal], by nlinarith [hsq],
    by nlinarith [hsq], by nlinarith [hsq, hlam3], by nlinarith [hsq], by nlinarith [hsq],
    by nlinarith [hsq], by nlinarith [hsq, hlam3], by nlinarith [hsq]⟩

/-! ## Section 2: Monotone Closed Form `M'(w, d)` (`Lemma 32`) -/

/-- Closed-form monotone survival upper bound `M'(w, d)` (`Lemma 32` of GPPST '24). -/
noncomputable def MPrime (w d : ℕ) : ℝ :=
  if w ≤ d then A1 ^ w * (3 : ℝ) ^ (d - w)
  else if w ≤ 2 * d then A2 ^ (w - d) * A1 ^ (2 * d - w)
  else A3 ^ (w - 2 * d) * A2 ^ (3 * d - w)

/-- `MPrime 0 d = 3 ^ d`. -/
@[simp] theorem MPrime_zero_left (d : ℕ) : MPrime 0 d = (3 : ℝ) ^ d := by
  simp [MPrime]

/-- `MPrime 0 0 = 1`. -/
@[simp] theorem MPrime_zero_zero : MPrime 0 0 = 1 := by
  simp [MPrime]

/-- `1 ≤ MPrime w d` for all `w, d`. -/
theorem one_le_MPrime (w d : ℕ) : 1 ≤ MPrime w d := by
  have hb := base_order_props
  have hA1 : 1 ≤ A1 := by linarith
  have hA2 : 1 ≤ A2 := by linarith
  have hA3 : 1 ≤ A3 := by linarith
  unfold MPrime
  split_ifs
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA1) (one_le_pow₀ (by norm_num))
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA2) (one_le_pow₀ hA1)
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA3) (one_le_pow₀ hA2)

/-- `0 < MPrime w d` for all `w, d`. -/
theorem MPrime_pos (w d : ℕ) : 0 < MPrime w d :=
  lt_of_lt_of_le zero_lt_one (one_le_MPrime w d)

private noncomputable def M1z (w d : ℤ) : ℝ := A1 ^ w * (3 : ℝ) ^ (d - w)
private noncomputable def M2z (w d : ℤ) : ℝ := A2 ^ (w - d) * A1 ^ (2 * d - w)
private noncomputable def M3z (w d : ℤ) : ℝ := A3 ^ (w - 2 * d) * A2 ^ (3 * d - w)

private theorem zpow_le_one_of_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {k : ℤ} (hk : 0 ≤ k) : r ^ k ≤ 1 := by
  lift k to ℕ using hk
  rw [zpow_natCast]
  exact pow_le_one₀ hr0 hr1

private theorem one_le_zpow_of_nonpos {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {k : ℤ} (hk : k ≤ 0) : 1 ≤ r ^ k := by
  have hk' : 0 ≤ -k := by omega
  rw [show k = -(-k) by ring, zpow_neg]
  exact (one_le_inv₀ (zpow_pos hr0 _)).mpr (zpow_le_one_of_nonneg hr0.le hr1 hk')

/-- Closed-form equivalence `MPrime w d = min {M1z, M2z, M3z}` for `w ≤ 3 * d`. -/
theorem MPrime_eq_min_zpow {w d : ℕ} (hw : w ≤ 3 * d) :
    MPrime w d = min (M1z w d) (min (M2z w d) (M3z w d)) := by
  have hb := base_order_props
  have hrat := base_ratio_ineqs
  have hA1p : 0 < A1 := by linarith
  have hA2p : 0 < A2 := by linarith
  have hA3p : 0 < A3 := by linarith
  have hA1 : A1 ≠ 0 := hA1p.ne'
  have hA2 : A2 ≠ 0 := hA2p.ne'
  have h3ne : (3 : ℝ) ≠ 0 := by norm_num
  have hM1_pos : ∀ wz dz : ℤ, 0 < M1z wz dz := fun wz dz =>
    mul_pos (zpow_pos hA1p wz) (zpow_pos (by norm_num) (dz - wz))
  have hM2_pos : ∀ wz dz : ℤ, 0 < M2z wz dz := fun wz dz =>
    mul_pos (zpow_pos hA2p _) (zpow_pos hA1p _)
  have hrel12 : ∀ wz dz : ℤ, M2z wz dz = M1z wz dz * ((3 * A2) / (A1 * A1)) ^ (wz - dz) := by
    intro wz dz
    unfold M1z M2z
    rw [div_zpow, mul_zpow, mul_zpow]
    have h3c : (3 : ℝ) ^ (dz - wz) * (3 : ℝ) ^ (wz - dz) = 1 := by
      rw [← zpow_add₀ h3ne, show dz - wz + (wz - dz) = 0 by ring, zpow_zero]
    have ha1 : A1 ^ wz * (A1 ^ (wz - dz) * A1 ^ (wz - dz))⁻¹ = A1 ^ (2 * dz - wz) := by
      rw [← zpow_add₀ hA1, ← zpow_neg, ← zpow_add₀ hA1]
      congr 1; ring
    calc A2 ^ (wz - dz) * A1 ^ (2 * dz - wz)
        = (3 ^ (dz - wz) * 3 ^ (wz - dz)) *
            (A1 ^ wz * (A1 ^ (wz - dz) * A1 ^ (wz - dz))⁻¹) * A2 ^ (wz - dz) := by
            rw [h3c, one_mul, ha1]; ring
      _ = _ := by ring
  have hrel23 : ∀ wz dz : ℤ,
      M3z wz dz = M2z wz dz * ((A3 * A1) / (A2 * A2)) ^ (wz - 2 * dz) := by
    intro wz dz
    unfold M2z M3z
    rw [div_zpow, mul_zpow, mul_zpow]
    have ha1 : A1 ^ (2 * dz - wz) * A1 ^ (wz - 2 * dz) = 1 := by
      rw [← zpow_add₀ hA1, show 2 * dz - wz + (wz - 2 * dz) = 0 by ring, zpow_zero]
    have ha2 : A2 ^ (wz - dz) * (A2 ^ (wz - 2 * dz) * A2 ^ (wz - 2 * dz))⁻¹ =
        A2 ^ (3 * dz - wz) := by
      rw [← zpow_add₀ hA2, ← zpow_neg, ← zpow_add₀ hA2]
      congr 1; ring
    calc A3 ^ (wz - 2 * dz) * A2 ^ (3 * dz - wz)
        = (A1 ^ (2 * dz - wz) * A1 ^ (wz - 2 * dz)) *
            (A2 ^ (wz - dz) * (A2 ^ (wz - 2 * dz) * A2 ^ (wz - 2 * dz))⁻¹) *
            A3 ^ (wz - 2 * dz) := by rw [ha1, one_mul, ha2]; ring
      _ = _ := by ring
  have hr12_pos : 0 < (3 * A2) / (A1 * A1) := div_pos (mul_pos (by norm_num) hA2p) (mul_pos hA1p hA1p)
  have hr12_le1 : (3 * A2) / (A1 * A1) ≤ 1 :=
    (div_le_one (mul_pos hA1p hA1p)).mpr hrat.2.2.2.2.2.2.1.le
  have hr23_pos : 0 < (A3 * A1) / (A2 * A2) := div_pos (mul_pos hA3p hA1p) (mul_pos hA2p hA2p)
  have hr23_le1 : (A3 * A1) / (A2 * A2) ≤ 1 :=
    (div_le_one (mul_pos hA2p hA2p)).mpr hrat.2.2.2.2.1.le
  have h12 : ∀ wz dz : ℤ, wz ≤ dz → M1z wz dz ≤ M2z wz dz := fun wz dz h => by
    rw [hrel12 wz dz]
    exact le_mul_of_one_le_right (hM1_pos wz dz).le
      (one_le_zpow_of_nonpos hr12_pos hr12_le1 (by omega))
  have h21 : ∀ wz dz : ℤ, dz ≤ wz → M2z wz dz ≤ M1z wz dz := fun wz dz h => by
    rw [hrel12 wz dz]
    exact mul_le_of_le_one_right (hM1_pos wz dz).le
      (zpow_le_one_of_nonneg hr12_pos.le hr12_le1 (by omega))
  have h23 : ∀ wz dz : ℤ, wz ≤ 2 * dz → M2z wz dz ≤ M3z wz dz := fun wz dz h => by
    rw [hrel23 wz dz]
    exact le_mul_of_one_le_right (hM2_pos wz dz).le
      (one_le_zpow_of_nonpos hr23_pos hr23_le1 (by omega))
  have h32 : ∀ wz dz : ℤ, 2 * dz ≤ wz → M3z wz dz ≤ M2z wz dz := fun wz dz h => by
    rw [hrel23 wz dz]
    exact mul_le_of_le_one_right (hM2_pos wz dz).le
      (zpow_le_one_of_nonneg hr23_pos.le hr23_le1 (by omega))
  unfold MPrime
  by_cases h1 : w ≤ d
  · rw [if_t h1]
    have hm1 : A1 ^ w * (3 : ℝ) ^ (d - w) = M1z w d := by
      unfold M1z
      rw [← zpow_natCast A1, ← zpow_natCast (3 : ℝ)]
      congr 1; congr 1; omega
    have ha := h12 w d (by omega)
    have hb' := h23 w d (by omega)
    rw [hm1]
    exact (min_eq_left (le_min ha (ha.trans hb'))).symm
  · by_cases h2 : w ≤ 2 * d
    · rw [if_f h1, if_t h2]
      have hm2 : A2 ^ (w - d) * A1 ^ (2 * d - w) = M2z w d := by
        unfold M2z
        rw [← zpow_natCast A2, ← zpow_natCast A1]
        congr 1 <;> congr 1 <;> omega
      have ha := h21 w d (by omega)
      have hb' := h23 w d (by omega)
      rw [hm2, min_eq_left hb', min_eq_right ha]
    · rw [if_f h1, if_f h2]
      have hm3 : A3 ^ (w - 2 * d) * A2 ^ (3 * d - w) = M3z w d := by
        unfold M3z
        rw [← zpow_natCast A3, ← zpow_natCast A2]
        congr 1 <;> congr 1 <;> omega
      have hb' := h32 w d (by omega)
      have ha := h21 w d (by omega)
      rw [hm3, min_eq_right hb', min_eq_right (hb'.trans ha)]

/-- Single-step antitonicity `MPrime (w + 1) d ≤ MPrime w d` when `w + 1 ≤ 3 * d`. -/
theorem MPrime_succ_le {w d : ℕ} (hw : w + 1 ≤ 3 * d) : MPrime (w + 1) d ≤ MPrime w d := by
  have hb := base_order_props
  have hA1 : A1 ≠ 0 := by linarith
  have hA2 : A2 ≠ 0 := by linarith
  have hA3 : A3 ≠ 0 := by linarith
  have hA1p : 0 < A1 := by linarith
  have hA2p : 0 < A2 := by linarith
  have h3p : (0 : ℝ) < 3 := by norm_num
  have h3ne : (3 : ℝ) ≠ 0 := by norm_num
  rw [MPrime_eq_min_zpow hw, MPrime_eq_min_zpow (by omega : w ≤ 3 * d), Nat.cast_succ]
  refine min_le_min ?_ (min_le_min ?_ ?_)
  · unfold M1z
    have ha : A1 ^ ((w : ℤ) + 1) = A1 ^ (w : ℤ) * A1 := by rw [zpow_add_one₀ hA1]
    have h3s : (3 : ℝ) ^ (d - w : ℤ) = 3 * (3 : ℝ) ^ ((d : ℤ) - ((w : ℤ) + 1)) := by
      rw [← zpow_one_add₀ h3ne]; congr 1; ring
    have hnn : 0 ≤ A1 ^ (w : ℤ) * (3 : ℝ) ^ ((d : ℤ) - ((w : ℤ) + 1)) :=
      mul_nonneg (zpow_nonneg hA1p.le _) (zpow_nonneg h3p.le _)
    calc A1 ^ ((w : ℤ) + 1) * (3 : ℝ) ^ ((d : ℤ) - ((w : ℤ) + 1))
        = (A1 ^ (w : ℤ) * (3 : ℝ) ^ ((d : ℤ) - ((w : ℤ) + 1))) * A1 := by rw [ha]; ring
      _ ≤ (A1 ^ (w : ℤ) * (3 : ℝ) ^ ((d : ℤ) - ((w : ℤ) + 1))) * 3 :=
          mul_le_mul_of_nonneg_left (by linarith) hnn
      _ = A1 ^ (w : ℤ) * (3 : ℝ) ^ ((d : ℤ) - (w : ℤ)) := by rw [h3s]; ring
  · unfold M2z
    have ha2 : A2 ^ ((w : ℤ) + 1 - (d : ℤ)) = A2 ^ ((w : ℤ) - (d : ℤ)) * A2 := by
      rw [← zpow_add_one₀ hA2]; congr 1; ring
    have ha1 : A1 ^ (2 * (d : ℤ) - (w : ℤ)) = A1 * A1 ^ (2 * (d : ℤ) - ((w : ℤ) + 1)) := by
      rw [← zpow_one_add₀ hA1]; congr 1; ring
    have hnn : 0 ≤ A2 ^ ((w : ℤ) - (d : ℤ)) * A1 ^ (2 * (d : ℤ) - ((w : ℤ) + 1)) :=
      mul_nonneg (zpow_nonneg hA2p.le _) (zpow_nonneg hA1p.le _)
    calc A2 ^ ((w : ℤ) + 1 - (d : ℤ)) * A1 ^ (2 * (d : ℤ) - ((w : ℤ) + 1))
        = (A2 ^ ((w : ℤ) - (d : ℤ)) * A1 ^ (2 * (d : ℤ) - ((w : ℤ) + 1))) * A2 := by
          rw [ha2]; ring
      _ ≤ (A2 ^ ((w : ℤ) - (d : ℤ)) * A1 ^ (2 * (d : ℤ) - ((w : ℤ) + 1))) * A1 :=
          mul_le_mul_of_nonneg_left (by linarith) hnn
      _ = A2 ^ ((w : ℤ) - (d : ℤ)) * A1 ^ (2 * (d : ℤ) - (w : ℤ)) := by rw [ha1]; ring
  · unfold M3z
    have ha3 : A3 ^ ((w : ℤ) + 1 - 2 * (d : ℤ)) = A3 ^ ((w : ℤ) - 2 * (d : ℤ)) * A3 := by
      rw [← zpow_add_one₀ hA3]; congr 1; ring
    have ha2 : A2 ^ (3 * (d : ℤ) - (w : ℤ)) = A2 * A2 ^ (3 * (d : ℤ) - ((w : ℤ) + 1)) := by
      rw [← zpow_one_add₀ hA2]; congr 1; ring
    have hnn : 0 ≤ A3 ^ ((w : ℤ) - 2 * (d : ℤ)) * A2 ^ (3 * (d : ℤ) - ((w : ℤ) + 1)) :=
      mul_nonneg (zpow_nonneg (by linarith) _) (zpow_nonneg hA2p.le _)
    calc A3 ^ ((w : ℤ) + 1 - 2 * (d : ℤ)) * A2 ^ (3 * (d : ℤ) - ((w : ℤ) + 1))
        = (A3 ^ ((w : ℤ) - 2 * (d : ℤ)) * A2 ^ (3 * (d : ℤ) - ((w : ℤ) + 1))) * A3 := by
          rw [ha3]; ring
      _ ≤ (A3 ^ ((w : ℤ) - 2 * (d : ℤ)) * A2 ^ (3 * (d : ℤ) - ((w : ℤ) + 1))) * A2 :=
          mul_le_mul_of_nonneg_left (by linarith) hnn
      _ = A3 ^ ((w : ℤ) - 2 * (d : ℤ)) * A2 ^ (3 * (d : ℤ) - (w : ℤ)) := by rw [ha2]; ring

/-- Antitonicity of `MPrime w d` in `w` for `w₁ ≤ w₂ ≤ 3 * d`. -/
theorem MPrime_antitone_w {w₁ w₂ d : ℕ} (h12 : w₁ ≤ w₂) (h2 : w₂ ≤ 3 * d) :
    MPrime w₂ d ≤ MPrime w₁ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction k with
  | zero => simp
  | succ k ih => exact (MPrime_succ_le (by omega)).trans (ih (by omega) (by omega))

/-- `3 * MPrime w (d - 1) ≤ MPrime w d` whenever `1 ≤ d` and `w ≤ 3 * (d - 1)`. -/
theorem three_mul_MPrime_pred_le {w d : ℕ} (hd : 1 ≤ d) (hw : w ≤ 3 * (d - 1)) :
    3 * MPrime w (d - 1) ≤ MPrime w d := by
  have hb := base_order_props
  have hrat := base_ratio_ineqs
  have hA1 : A1 ≠ 0 := by linarith
  have hA2 : A2 ≠ 0 := by linarith
  have hA3 : A3 ≠ 0 := by linarith
  have hA1p : 0 < A1 := by linarith
  have hA2p : 0 < A2 := by linarith
  have hA3p : 0 < A3 := by linarith
  have h3ne : (3 : ℝ) ≠ 0 := by norm_num
  have hle3 : (0 : ℝ) ≤ 3 := by norm_num
  rw [MPrime_eq_min_zpow hw, MPrime_eq_min_zpow (by omega : w ≤ 3 * d),
    Int.ofNat_sub hd, Nat.cast_one]
  have hmin : 3 * min (M1z w ((d : ℤ) - 1)) (min (M2z w ((d : ℤ) - 1)) (M3z w ((d : ℤ) - 1))) =
      min (3 * M1z w ((d : ℤ) - 1))
        (min (3 * M2z w ((d : ℤ) - 1)) (3 * M3z w ((d : ℤ) - 1))) := by
    simp only [mul_min_of_nonneg _ _ hle3]
  rw [hmin]
  refine min_le_min ?_ (min_le_min ?_ ?_)
  · unfold M1z
    have h3 : (3 : ℝ) * (3 : ℝ) ^ ((d : ℤ) - 1 - (w : ℤ)) = (3 : ℝ) ^ ((d : ℤ) - (w : ℤ)) := by
      rw [← zpow_one_add₀ h3ne]; congr 1; ring
    exact le_of_eq (calc 3 * (A1 ^ (w : ℤ) * (3 : ℝ) ^ ((d : ℤ) - 1 - (w : ℤ)))
        = A1 ^ (w : ℤ) * (3 * (3 : ℝ) ^ ((d : ℤ) - 1 - (w : ℤ))) := by ring
      _ = A1 ^ (w : ℤ) * (3 : ℝ) ^ ((d : ℤ) - (w : ℤ)) := by rw [h3])
  · unfold M2z
    have ha2 : A2 ^ ((w : ℤ) - ((d : ℤ) - 1)) = A2 * A2 ^ ((w : ℤ) - (d : ℤ)) := by
      rw [← zpow_one_add₀ hA2]; congr 1; ring
    have ha1 : A1 ^ (2 * (d : ℤ) - (w : ℤ)) =
        A1 ^ 2 * A1 ^ (2 * ((d : ℤ) - 1) - (w : ℤ)) := by
      rw [← zpow_natCast A1 2, ← zpow_add₀ hA1]; congr 1; ring
    have hnn : 0 ≤ A2 ^ ((w : ℤ) - (d : ℤ)) * A1 ^ (2 * ((d : ℤ) - 1) - (w : ℤ)) :=
      mul_nonneg (zpow_nonneg hA2p.le _) (zpow_nonneg hA1p.le _)
    calc 3 * (A2 ^ ((w : ℤ) - ((d : ℤ) - 1)) * A1 ^ (2 * ((d : ℤ) - 1) - (w : ℤ)))
        = (3 * A2) * (A2 ^ ((w : ℤ) - (d : ℤ)) * A1 ^ (2 * ((d : ℤ) - 1) - (w : ℤ))) := by
          rw [ha2]; ring
      _ ≤ (A1 * A1) * (A2 ^ ((w : ℤ) - (d : ℤ)) * A1 ^ (2 * ((d : ℤ) - 1) - (w : ℤ))) :=
          mul_le_mul_of_nonneg_right hrat.2.2.2.2.2.2.1.le hnn
      _ = A2 ^ ((w : ℤ) - (d : ℤ)) * A1 ^ (2 * (d : ℤ) - (w : ℤ)) := by
          rw [ha1]; ring
  · unfold M3z
    have ha3 : A3 ^ ((w : ℤ) - 2 * ((d : ℤ) - 1)) = A3 ^ 2 * A3 ^ ((w : ℤ) - 2 * (d : ℤ)) := by
      rw [← zpow_natCast A3 2, ← zpow_add₀ hA3]; congr 1; ring
    have ha2 : A2 ^ (3 * (d : ℤ) - (w : ℤ)) =
        A2 ^ 3 * A2 ^ (3 * ((d : ℤ) - 1) - (w : ℤ)) := by
      rw [← zpow_natCast A2 3, ← zpow_add₀ hA2]; congr 1; ring
    have hnn : 0 ≤ A3 ^ ((w : ℤ) - 2 * (d : ℤ)) * A2 ^ (3 * ((d : ℤ) - 1) - (w : ℤ)) :=
      mul_nonneg (zpow_nonneg hA3p.le _) (zpow_nonneg hA2p.le _)
    calc 3 * (A3 ^ ((w : ℤ) - 2 * ((d : ℤ) - 1)) * A2 ^ (3 * ((d : ℤ) - 1) - (w : ℤ)))
        = (3 * A3 ^ 2) * (A3 ^ ((w : ℤ) - 2 * (d : ℤ)) * A2 ^ (3 * ((d : ℤ) - 1) - (w : ℤ))) := by
          rw [ha3]; ring
      _ ≤ A2 ^ 3 * (A3 ^ ((w : ℤ) - 2 * (d : ℤ)) * A2 ^ (3 * ((d : ℤ) - 1) - (w : ℤ))) :=
          mul_le_mul_of_nonneg_right hrat.2.2.2.2.2.2.2.2.1.le hnn
      _ = A3 ^ ((w : ℤ) - 2 * (d : ℤ)) * A2 ^ (3 * (d : ℤ) - (w : ℤ)) := by
          rw [ha2]; ring

/-- Monotone shift helper: `A1 * MPrime (w - 1) (d - 1) ≤ MPrime w d`. -/
theorem A1_mul_MPrime_le {w d : ℕ} (hd : 1 ≤ d) (hw : w ≤ 3 * d)
    (hw1 : w - 1 ≤ 3 * (d - 1)) :
    A1 * MPrime (w - 1) (d - 1) ≤ MPrime w d := by
  have hb := base_order_props
  have hrat := base_ratio_ineqs
  have hA1 : A1 ≠ 0 := by linarith
  have hA2 : A2 ≠ 0 := by linarith
  have hA3 : A3 ≠ 0 := by linarith
  have hA1p : 0 < A1 := by linarith
  have hA2p : 0 < A2 := by linarith
  have hA3p : 0 < A3 := by linarith
  by_cases hw0 : w = 0
  · rw [hw0, Nat.zero_sub, MPrime_zero_left, MPrime_zero_left]
    have heq : d = (d - 1) + 1 := by omega
    conv_rhs => rw [heq, pow_succ']
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by norm_num) _)
  · rw [MPrime_eq_min_zpow hw1, MPrime_eq_min_zpow hw,
      Int.ofNat_sub (by omega : 1 ≤ w), Int.ofNat_sub hd, Nat.cast_one]
    have hmin : A1 * min (M1z ((w : ℤ) - 1) ((d : ℤ) - 1))
        (min (M2z ((w : ℤ) - 1) ((d : ℤ) - 1)) (M3z ((w : ℤ) - 1) ((d : ℤ) - 1))) =
        min (A1 * M1z ((w : ℤ) - 1) ((d : ℤ) - 1))
          (min (A1 * M2z ((w : ℤ) - 1) ((d : ℤ) - 1))
            (A1 * M3z ((w : ℤ) - 1) ((d : ℤ) - 1))) := by
      simp only [mul_min_of_nonneg _ _ hA1p.le]
    rw [hmin]
    refine min_le_min ?_ (min_le_min ?_ ?_)
    · unfold M1z
      have ha : A1 * A1 ^ ((w : ℤ) - 1) = A1 ^ (w : ℤ) := by
        rw [← zpow_one_add₀ hA1]; congr 1; ring
      have hs : (d : ℤ) - 1 - ((w : ℤ) - 1) = (d : ℤ) - (w : ℤ) := by ring
      rw [hs, ← mul_assoc, ha]
    · unfold M2z
      have hs : (w : ℤ) - 1 - ((d : ℤ) - 1) = (w : ℤ) - (d : ℤ) := by ring
      have ha : A1 * A1 ^ (2 * ((d : ℤ) - 1) - ((w : ℤ) - 1)) = A1 ^ (2 * (d : ℤ) - (w : ℤ)) := by
        rw [← zpow_one_add₀ hA1]; congr 1; ring
      rw [hs, show A1 * (A2 ^ ((w : ℤ) - (d : ℤ)) * A1 ^ (2 * ((d : ℤ) - 1) - ((w : ℤ) - 1))) =
          A2 ^ ((w : ℤ) - (d : ℤ)) * (A1 * A1 ^ (2 * ((d : ℤ) - 1) - ((w : ℤ) - 1))) by ring, ha]
    · unfold M3z
      have ha3 : A3 ^ ((w : ℤ) - 1 - 2 * ((d : ℤ) - 1)) = A3 * A3 ^ ((w : ℤ) - 2 * (d : ℤ)) := by
        rw [← zpow_one_add₀ hA3]; congr 1; ring
      have ha2 : A2 ^ (3 * (d : ℤ) - (w : ℤ)) =
          (A2 * A2) * A2 ^ (3 * ((d : ℤ) - 1) - ((w : ℤ) - 1)) := by
        rw [← zpow_two, ← zpow_add₀ hA2]; congr 1; ring
      have hnn : 0 ≤ A3 ^ ((w : ℤ) - 2 * (d : ℤ)) * A2 ^ (3 * ((d : ℤ) - 1) - ((w : ℤ) - 1)) :=
        mul_nonneg (zpow_nonneg hA3p.le _) (zpow_nonneg hA2p.le _)
      calc A1 * (A3 ^ ((w : ℤ) - 1 - 2 * ((d : ℤ) - 1)) * A2 ^ (3 * ((d : ℤ) - 1) - ((w : ℤ) - 1)))
          = (A3 * A1) * (A3 ^ ((w : ℤ) - 2 * (d : ℤ)) * A2 ^ (3 * ((d : ℤ) - 1) - ((w : ℤ) - 1))) := by
            rw [ha3]; ring
        _ ≤ (A2 * A2) * (A3 ^ ((w : ℤ) - 2 * (d : ℤ)) * A2 ^ (3 * ((d : ℤ) - 1) - ((w : ℤ) - 1))) :=
            mul_le_mul_of_nonneg_right hrat.2.2.2.2.1.le hnn
        _ = A3 ^ ((w : ℤ) - 2 * (d : ℤ)) * A2 ^ (3 * (d : ℤ) - (w : ℤ)) := by rw [ha2]; ring

/-- Monotone shift helper: `A2 * MPrime (w - 2) (d - 1) ≤ MPrime w d`. -/
theorem A2_mul_MPrime_le {w d : ℕ} (hd : 1 ≤ d) (hw : w ≤ 3 * d)
    (hw2 : w - 2 ≤ 3 * (d - 1)) :
    A2 * MPrime (w - 2) (d - 1) ≤ MPrime w d := by
  have hb := base_order_props
  have hrat := base_ratio_ineqs
  have hA1 : A1 ≠ 0 := by linarith
  have hA2 : A2 ≠ 0 := by linarith
  have hA1p : 0 < A1 := by linarith
  have hA2p : 0 < A2 := by linarith
  by_cases hw_lt : w < 2
  · have hsub : w - 2 = 0 := by omega
    rw [hsub, MPrime_zero_left]
    by_cases hw0 : w = 0
    · rw [hw0, MPrime_zero_left]
      have heq : d = (d - 1) + 1 := by omega
      conv_rhs => rw [heq, pow_succ']
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by norm_num) _)
    · have hw1 : w = 1 := by omega
      rw [hw1]
      unfold MPrime
      rw [if_t hd, pow_one]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by norm_num) _)
  · rw [MPrime_eq_min_zpow hw2, MPrime_eq_min_zpow hw,
      Int.ofNat_sub (by omega : 2 ≤ w), Int.ofNat_sub hd, Nat.cast_one, Nat.cast_ofNat]
    have hmin : A2 * min (M1z ((w : ℤ) - 2) ((d : ℤ) - 1))
        (min (M2z ((w : ℤ) - 2) ((d : ℤ) - 1)) (M3z ((w : ℤ) - 2) ((d : ℤ) - 1))) =
        min (A2 * M1z ((w : ℤ) - 2) ((d : ℤ) - 1))
          (min (A2 * M2z ((w : ℤ) - 2) ((d : ℤ) - 1))
            (A2 * M3z ((w : ℤ) - 2) ((d : ℤ) - 1))) := by
      simp only [mul_min_of_nonneg _ _ hA2p.le]
    rw [hmin]
    refine min_le_min ?_ (min_le_min ?_ ?_)
    · unfold M1z
      have h3 : (3 : ℝ) ^ ((d : ℤ) - 1 - ((w : ℤ) - 2)) =
          3 * (3 : ℝ) ^ ((d : ℤ) - (w : ℤ)) := by
        rw [← zpow_one_add₀ (by norm_num)]; congr 1; ring
      have ha1 : A1 ^ (w : ℤ) = (A1 * A1) * A1 ^ ((w : ℤ) - 2) := by
        rw [← zpow_two, ← zpow_add₀ hA1]; congr 1; ring
      have hnn : 0 ≤ A1 ^ ((w : ℤ) - 2) * (3 : ℝ) ^ ((d : ℤ) - (w : ℤ)) :=
        mul_nonneg (zpow_nonneg hA1p.le _) (zpow_nonneg (by norm_num) _)
      calc A2 * (A1 ^ ((w : ℤ) - 2) * (3 : ℝ) ^ ((d : ℤ) - 1 - ((w : ℤ) - 2)))
          = (3 * A2) * (A1 ^ ((w : ℤ) - 2) * (3 : ℝ) ^ ((d : ℤ) - (w : ℤ))) := by rw [h3]; ring
        _ ≤ (A1 * A1) * (A1 ^ ((w : ℤ) - 2) * (3 : ℝ) ^ ((d : ℤ) - (w : ℤ))) :=
            mul_le_mul_of_nonneg_right hrat.2.2.2.2.2.2.1.le hnn
        _ = A1 ^ (w : ℤ) * (3 : ℝ) ^ ((d : ℤ) - (w : ℤ)) := by rw [ha1]; ring
    · unfold M2z
      have hs : 2 * ((d : ℤ) - 1) - ((w : ℤ) - 2) = 2 * (d : ℤ) - (w : ℤ) := by ring
      have ha : A2 * A2 ^ ((w : ℤ) - 2 - ((d : ℤ) - 1)) = A2 ^ ((w : ℤ) - (d : ℤ)) := by
        rw [← zpow_one_add₀ hA2]; congr 1; ring
      rw [hs, ← mul_assoc, ha]
    · unfold M3z
      have hs : (w : ℤ) - 2 - 2 * ((d : ℤ) - 1) = (w : ℤ) - 2 * (d : ℤ) := by ring
      have ha : A2 * A2 ^ (3 * ((d : ℤ) - 1) - ((w : ℤ) - 2)) =
          A2 ^ (3 * (d : ℤ) - (w : ℤ)) := by
        rw [← zpow_one_add₀ hA2]; congr 1; ring
      rw [hs, show A2 * (A3 ^ ((w : ℤ) - 2 * (d : ℤ)) * A2 ^ (3 * ((d : ℤ) - 1) - ((w : ℤ) - 2))) =
          A3 ^ ((w : ℤ) - 2 * (d : ℤ)) * (A2 * A2 ^ (3 * ((d : ℤ) - 1) - ((w : ℤ) - 2))) by ring, ha]

/-- Monotone shift helper: `A3 * MPrime (w - 3) (d - 1) ≤ MPrime w d`. -/
theorem A3_mul_MPrime_le {w d : ℕ} (hd : 1 ≤ d) (hw : w ≤ 3 * d) :
    A3 * MPrime (w - 3) (d - 1) ≤ MPrime w d := by
  have hb := base_order_props
  have hrat := base_ratio_ineqs
  have hA1 : A1 ≠ 0 := by linarith
  have hA2 : A2 ≠ 0 := by linarith
  have hA3 : A3 ≠ 0 := by linarith
  have hA1p : 0 < A1 := by linarith
  have hA2p : 0 < A2 := by linarith
  have hA3p : 0 < A3 := by linarith
  by_cases hw_lt : w < 3
  · have hsub : w - 3 = 0 := by omega
    rw [hsub, MPrime_zero_left]
    by_cases hwd : w ≤ d
    · have hM : MPrime w d = A1 ^ w * (3 : ℝ) ^ (d - w) := by unfold MPrime; rw [if_t hwd]
      rw [hM]
      rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2) with rfl | rfl | rfl
      · have heq : d = (d - 1) + 1 := by omega
        rw [Nat.sub_zero, pow_zero, one_mul]
        conv_rhs => rw [heq, pow_succ']
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by norm_num) _)
      · rw [pow_one]
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by norm_num) _)
      · have heq : d - 1 = (d - 2) + 1 := by omega
        have hineq : A3 * 3 ≤ A1 ^ 2 := by
          have h1 : 3 * A3 < A1 * A2 := hrat.2.2.2.2.2.2.2.1
          have h2 : A1 * A2 ≤ A1 ^ 2 := by
            rw [sq]
            exact mul_le_mul_of_nonneg_left (by linarith) hA1p.le
          linarith
        rw [heq, pow_succ']
        calc A3 * (3 * (3 : ℝ) ^ (d - 2)) = (A3 * 3) * (3 : ℝ) ^ (d - 2) := by ring
          _ ≤ A1 ^ 2 * (3 : ℝ) ^ (d - 2) :=
              mul_le_mul_of_nonneg_right hineq (pow_nonneg (by norm_num) _)
    · have hcase : d = 1 ∧ w = 2 := by omega
      rcases hcase with ⟨rfl, rfl⟩
      have hM : MPrime 2 1 = A2 := by unfold MPrime; simp
      rw [Nat.sub_self, pow_zero, mul_one, hM]
      linarith
  · rw [MPrime_eq_min_zpow (by omega : w - 3 ≤ 3 * (d - 1)), MPrime_eq_min_zpow hw,
      Int.ofNat_sub (by omega : 3 ≤ w), Int.ofNat_sub hd, Nat.cast_one, Nat.cast_ofNat]
    have hmin : A3 * min (M1z ((w : ℤ) - 3) ((d : ℤ) - 1))
        (min (M2z ((w : ℤ) - 3) ((d : ℤ) - 1)) (M3z ((w : ℤ) - 3) ((d : ℤ) - 1))) =
        min (A3 * M1z ((w : ℤ) - 3) ((d : ℤ) - 1))
          (min (A3 * M2z ((w : ℤ) - 3) ((d : ℤ) - 1))
            (A3 * M3z ((w : ℤ) - 3) ((d : ℤ) - 1))) := by
      simp only [mul_min_of_nonneg _ _ hA3p.le]
    rw [hmin]
    refine min_le_min ?_ (min_le_min ?_ ?_)
    · unfold M1z
      have h3 : (3 : ℝ) ^ ((d : ℤ) - 1 - ((w : ℤ) - 3)) =
          9 * (3 : ℝ) ^ ((d : ℤ) - (w : ℤ)) := by
        have h9 : (9 : ℝ) = (3 : ℝ) ^ (2 : ℤ) := by norm_num
        rw [h9, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]; congr 1; ring
      have ha1 : A1 ^ (w : ℤ) = A1 ^ 3 * A1 ^ ((w : ℤ) - 3) := by
        rw [← zpow_natCast A1 3, ← zpow_add₀ hA1]; congr 1; ring
      have hineq : 9 * A3 ≤ A1 ^ 3 := by
        have h1 : 3 * A3 < A1 * A2 := hrat.2.2.2.2.2.2.2.1
        have h2 : 3 * A2 < A1 * A1 := hrat.2.2.2.2.2.2.1
        have h3' : 3 * (A1 * A2) < A1 * (A1 * A1) := by
          calc 3 * (A1 * A2) = A1 * (3 * A2) := by ring
            _ < A1 * (A1 * A1) := mul_lt_mul_of_pos_left h2 hA1p
        linarith [show A1 ^ 3 = A1 * (A1 * A1) by ring]
      have hnn : 0 ≤ A1 ^ ((w : ℤ) - 3) * (3 : ℝ) ^ ((d : ℤ) - (w : ℤ)) :=
        mul_nonneg (zpow_nonneg hA1p.le _) (zpow_nonneg (by norm_num) _)
      calc A3 * (A1 ^ ((w : ℤ) - 3) * (3 : ℝ) ^ ((d : ℤ) - 1 - ((w : ℤ) - 3)))
          = (9 * A3) * (A1 ^ ((w : ℤ) - 3) * (3 : ℝ) ^ ((d : ℤ) - (w : ℤ))) := by rw [h3]; ring
        _ ≤ A1 ^ 3 * (A1 ^ ((w : ℤ) - 3) * (3 : ℝ) ^ ((d : ℤ) - (w : ℤ))) :=
            mul_le_mul_of_nonneg_right hineq hnn
        _ = A1 ^ (w : ℤ) * (3 : ℝ) ^ ((d : ℤ) - (w : ℤ)) := by rw [ha1]; ring
    · unfold M2z
      have ha1 : A1 ^ (2 * ((d : ℤ) - 1) - ((w : ℤ) - 3)) =
          A1 * A1 ^ (2 * (d : ℤ) - (w : ℤ)) := by
        rw [← zpow_one_add₀ hA1]; congr 1; ring
      have ha2 : A2 ^ ((w : ℤ) - (d : ℤ)) =
          (A2 * A2) * A2 ^ ((w : ℤ) - 3 - ((d : ℤ) - 1)) := by
        rw [← zpow_two, ← zpow_add₀ hA2]; congr 1; ring
      have hnn : 0 ≤ A2 ^ ((w : ℤ) - 3 - ((d : ℤ) - 1)) * A1 ^ (2 * (d : ℤ) - (w : ℤ)) :=
        mul_nonneg (zpow_nonneg hA2p.le _) (zpow_nonneg hA1p.le _)
      calc A3 * (A2 ^ ((w : ℤ) - 3 - ((d : ℤ) - 1)) * A1 ^ (2 * ((d : ℤ) - 1) - ((w : ℤ) - 3)))
          = (A3 * A1) * (A2 ^ ((w : ℤ) - 3 - ((d : ℤ) - 1)) * A1 ^ (2 * (d : ℤ) - (w : ℤ))) := by
            rw [ha1]; ring
        _ ≤ (A2 * A2) * (A2 ^ ((w : ℤ) - 3 - ((d : ℤ) - 1)) * A1 ^ (2 * (d : ℤ) - (w : ℤ))) :=
            mul_le_mul_of_nonneg_right hrat.2.2.2.2.1.le hnn
        _ = A2 ^ ((w : ℤ) - (d : ℤ)) * A1 ^ (2 * (d : ℤ) - (w : ℤ)) := by rw [ha2]; ring
    · unfold M3z
      have hs : 3 * ((d : ℤ) - 1) - ((w : ℤ) - 3) = 3 * (d : ℤ) - (w : ℤ) := by ring
      have ha : A3 * A3 ^ ((w : ℤ) - 3 - 2 * ((d : ℤ) - 1)) = A3 ^ ((w : ℤ) - 2 * (d : ℤ)) := by
        rw [← zpow_one_add₀ hA3]; congr 1; ring
      rw [hs, ← mul_assoc, ha]

/-! ## Section 3: Non-Monotone Closed Forms `G(w, d)`, `H(w, d, y)`, and `LRec` -/

/-- Closed-form zero-fullness bound `G(w, d)` over `0 ≤ w ≤ 3d`. -/
noncomputable def G (w d : ℕ) : ℝ :=
  if w ≤ d then B1 ^ d
  else if w ≤ 2 * d then B1 ^ (2 * d - w) * B2 ^ (w - d)
  else B2 ^ (3 * d - w) * B3 ^ (w - 2 * d)

/-- `ℤ`-exponent formulas for `G1, G2, G3` (`Section 5.3.4`), matching `min` without `ℕ` clamping. -/
noncomputable def G1z (_w d : ℤ) : ℝ := B1 ^ d

/-- Second `ℤ`-exponent formula for `G` (`Section 5.3.4`). -/
noncomputable def G2z (w d : ℤ) : ℝ := B1 ^ (2 * d - w) * B2 ^ (w - d)

/-- Third `ℤ`-exponent formula for `G` (`Section 5.3.4`). -/
noncomputable def G3z (w d : ℤ) : ℝ := B2 ^ (3 * d - w) * B3 ^ (w - 2 * d)

/-- **`Proposition 47` (`Claims 49–50`):** `min {G1z, G2z, G3z}` equals `G` on `0 ≤ w ≤ 3d`. -/
theorem G_eq_min_zpow {w d : ℕ} (hw : w ≤ 3 * d) :
    G w d = min (G1z w d) (min (G2z w d) (G3z w d)) := by
  have hb := base_order_props
  have hrat := base_ratio_ineqs
  have hB1p : 0 < B1 := by linarith
  have hB2p : 0 < B2 := by linarith
  have hB3p : 0 < B3 := by linarith
  have hB1 : B1 ≠ 0 := hB1p.ne'
  have hB2 : B2 ≠ 0 := hB2p.ne'
  have hG1_pos : ∀ wz dz : ℤ, 0 < G1z wz dz := fun _ dz => zpow_pos hB1p dz
  have hG2_pos : ∀ wz dz : ℤ, 0 < G2z wz dz :=
    fun wz dz => mul_pos (zpow_pos hB1p _) (zpow_pos hB2p _)
  have hrel12 : ∀ wz dz : ℤ, G2z wz dz = G1z wz dz * (B2 / B1) ^ (wz - dz) := by
    intro wz dz
    unfold G1z G2z
    rw [div_zpow]
    have hsp : B1 ^ dz * (B2 ^ (wz - dz) / B1 ^ (wz - dz)) =
        (B1 ^ dz * (B1 ^ (wz - dz))⁻¹) * B2 ^ (wz - dz) := by ring
    rw [hsp, ← zpow_neg, ← zpow_add₀ hB1]
    congr 2; ring
  have hrel23 : ∀ wz dz : ℤ,
      G3z wz dz = G2z wz dz * ((B1 * B3) / (B2 * B2)) ^ (wz - 2 * dz) := by
    intro wz dz
    unfold G2z G3z
    rw [div_zpow, mul_zpow, mul_zpow]
    have h1 : B1 ^ (2 * dz - wz) * B1 ^ (wz - 2 * dz) = 1 := by
      rw [← zpow_add₀ hB1, show 2 * dz - wz + (wz - 2 * dz) = 0 by ring, zpow_zero]
    have h2 : B2 ^ (wz - dz) * (B2 ^ (wz - 2 * dz) * B2 ^ (wz - 2 * dz))⁻¹ =
        B2 ^ (3 * dz - wz) := by
      rw [← zpow_add₀ hB2, ← zpow_neg, ← zpow_add₀ hB2]
      congr 1; ring
    calc B2 ^ (3 * dz - wz) * B3 ^ (wz - 2 * dz)
        = (B1 ^ (2 * dz - wz) * B1 ^ (wz - 2 * dz)) *
            (B2 ^ (wz - dz) * (B2 ^ (wz - 2 * dz) * B2 ^ (wz - 2 * dz))⁻¹) *
            B3 ^ (wz - 2 * dz) := by rw [h1, one_mul, h2]
      _ = _ := by ring
  have hr12_pos : 0 < B2 / B1 := div_pos hB2p hB1p
  have hr12_le1 : B2 / B1 ≤ 1 := (div_le_one hB1p).mpr (by linarith)
  have hr23_pos : 0 < (B1 * B3) / (B2 * B2) := div_pos (mul_pos hB1p hB3p) (mul_pos hB2p hB2p)
  have hr23_le1 : (B1 * B3) / (B2 * B2) ≤ 1 :=
    (div_le_one (mul_pos hB2p hB2p)).mpr (by linarith [hrat.1])
  have h12 : ∀ wz dz : ℤ, wz ≤ dz → G1z wz dz ≤ G2z wz dz := fun wz dz h => by
    rw [hrel12 wz dz]
    exact le_mul_of_one_le_right (hG1_pos wz dz).le
      (one_le_zpow_of_nonpos hr12_pos hr12_le1 (by omega))
  have h21 : ∀ wz dz : ℤ, dz ≤ wz → G2z wz dz ≤ G1z wz dz := fun wz dz h => by
    rw [hrel12 wz dz]
    exact mul_le_of_le_one_right (hG1_pos wz dz).le
      (zpow_le_one_of_nonneg hr12_pos.le hr12_le1 (by omega))
  have h23 : ∀ wz dz : ℤ, wz ≤ 2 * dz → G2z wz dz ≤ G3z wz dz := fun wz dz h => by
    rw [hrel23 wz dz]
    exact le_mul_of_one_le_right (hG2_pos wz dz).le
      (one_le_zpow_of_nonpos hr23_pos hr23_le1 (by omega))
  have h32 : ∀ wz dz : ℤ, 2 * dz ≤ wz → G3z wz dz ≤ G2z wz dz := fun wz dz h => by
    rw [hrel23 wz dz]
    exact mul_le_of_le_one_right (hG2_pos wz dz).le
      (zpow_le_one_of_nonneg hr23_pos.le hr23_le1 (by omega))
  unfold G
  by_cases h1 : w ≤ d
  · rw [if_t h1]
    have hg1 : B1 ^ d = G1z w d := by unfold G1z; rw [zpow_natCast]
    have ha : G1z w d ≤ G2z w d := h12 w d (by omega)
    have hb' : G2z w d ≤ G3z w d := h23 w d (by omega)
    rw [hg1]
    exact (min_eq_left (le_min ha (ha.trans hb'))).symm
  · by_cases h2 : w ≤ 2 * d
    · rw [if_f h1, if_t h2]
      have hg2 : B1 ^ (2 * d - w) * B2 ^ (w - d) = G2z w d := by
        unfold G2z
        rw [← zpow_natCast B1, ← zpow_natCast B2]
        congr 1 <;> congr 1 <;> omega
      have ha : G2z w d ≤ G1z w d := h21 w d (by omega)
      have hb' : G2z w d ≤ G3z w d := h23 w d (by omega)
      rw [hg2, min_eq_left hb', min_eq_right ha]
    · rw [if_f h1, if_f h2]
      have hg3 : B2 ^ (3 * d - w) * B3 ^ (w - 2 * d) = G3z w d := by
        unfold G3z
        rw [← zpow_natCast B2, ← zpow_natCast B3]
        congr 1 <;> congr 1 <;> omega
      have hb' : G3z w d ≤ G2z w d := h32 w d (by omega)
      have ha : G2z w d ≤ G1z w d := h21 w d (by omega)
      rw [hg3, min_eq_right hb', min_eq_right (hb'.trans ha)]

/-- `1 ≤ G w d` for all `w, d`. -/
theorem one_le_G (w d : ℕ) : 1 ≤ G w d := by
  have hb := base_order_props
  have h1 : 1 ≤ B1 := by linarith
  have h2 : 1 ≤ B2 := by linarith
  have h3 : 1 ≤ B3 := by linarith
  unfold G
  split_ifs
  · exact one_le_pow₀ h1
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h2)
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2) (one_le_pow₀ h3)

/-- `G 0 0 = 1`. -/
@[simp] theorem G_zero_zero : G 0 0 = 1 := by
  simp [G]

/-- `G 0 d = B1 ^ d`. -/
@[simp] theorem G_zero_left (d : ℕ) : G 0 d = B1 ^ d := by
  simp [G]

/-- Single-step antitonicity `G (w + 1) d ≤ G w d` when `w + 1 ≤ 3 * d`. -/
theorem G_succ_le {w d : ℕ} (hw : w + 1 ≤ 3 * d) : G (w + 1) d ≤ G w d := by
  have hb := base_order_props
  have hB1 : B1 ≠ 0 := by linarith
  have hB2 : B2 ≠ 0 := by linarith
  have hB3 : B3 ≠ 0 := by linarith
  have hB1p : 0 < B1 := by linarith
  have hB2p : 0 < B2 := by linarith
  have hB3p : 0 < B3 := by linarith
  rw [G_eq_min_zpow hw, G_eq_min_zpow (by omega : w ≤ 3 * d), Nat.cast_succ]
  refine min_le_min (le_refl _) (min_le_min ?_ ?_)
  · unfold G2z
    have hb1 : B1 ^ (2 * (d : ℤ) - (w : ℤ)) =
        B1 * B1 ^ (2 * (d : ℤ) - ((w : ℤ) + 1)) := by
      rw [← zpow_one_add₀ hB1]; congr 1; ring
    have hb2 : B2 ^ ((w : ℤ) + 1 - (d : ℤ)) = B2 ^ ((w : ℤ) - (d : ℤ)) * B2 := by
      rw [← zpow_add_one₀ hB2]; congr 1; ring
    have hnn : 0 ≤ B1 ^ (2 * (d : ℤ) - ((w : ℤ) + 1)) * B2 ^ ((w : ℤ) - (d : ℤ)) :=
      mul_nonneg (zpow_nonneg hB1p.le _) (zpow_nonneg hB2p.le _)
    calc B1 ^ (2 * (d : ℤ) - ((w : ℤ) + 1)) * B2 ^ ((w : ℤ) + 1 - (d : ℤ))
        = (B1 ^ (2 * (d : ℤ) - ((w : ℤ) + 1)) * B2 ^ ((w : ℤ) - (d : ℤ))) * B2 := by
          rw [hb2]; ring
      _ ≤ (B1 ^ (2 * (d : ℤ) - ((w : ℤ) + 1)) * B2 ^ ((w : ℤ) - (d : ℤ))) * B1 :=
          mul_le_mul_of_nonneg_left (by linarith) hnn
      _ = B1 ^ (2 * (d : ℤ) - (w : ℤ)) * B2 ^ ((w : ℤ) - (d : ℤ)) := by rw [hb1]; ring
  · unfold G3z
    have hb2 : B2 ^ (3 * (d : ℤ) - (w : ℤ)) =
        B2 * B2 ^ (3 * (d : ℤ) - ((w : ℤ) + 1)) := by
      rw [← zpow_one_add₀ hB2]; congr 1; ring
    have hb3 : B3 ^ ((w : ℤ) + 1 - 2 * (d : ℤ)) = B3 ^ ((w : ℤ) - 2 * (d : ℤ)) * B3 := by
      rw [← zpow_add_one₀ hB3]; congr 1; ring
    have hnn : 0 ≤ B2 ^ (3 * (d : ℤ) - ((w : ℤ) + 1)) * B3 ^ ((w : ℤ) - 2 * (d : ℤ)) :=
      mul_nonneg (zpow_nonneg hB2p.le _) (zpow_nonneg hB3p.le _)
    calc B2 ^ (3 * (d : ℤ) - ((w : ℤ) + 1)) * B3 ^ ((w : ℤ) + 1 - 2 * (d : ℤ))
        = (B2 ^ (3 * (d : ℤ) - ((w : ℤ) + 1)) * B3 ^ ((w : ℤ) - 2 * (d : ℤ))) * B3 := by
          rw [hb3]; ring
      _ ≤ (B2 ^ (3 * (d : ℤ) - ((w : ℤ) + 1)) * B3 ^ ((w : ℤ) - 2 * (d : ℤ))) * B2 :=
          mul_le_mul_of_nonneg_left (by linarith) hnn
      _ = B2 ^ (3 * (d : ℤ) - (w : ℤ)) * B3 ^ ((w : ℤ) - 2 * (d : ℤ)) := by rw [hb2]; ring

/-- Antitonicity of `G w d` in `w` for `w₁ ≤ w₂ ≤ 3 * d`. -/
theorem G_antitone_w {w₁ w₂ d : ℕ} (h12 : w₁ ≤ w₂) (h2 : w₂ ≤ 3 * d) :
    G w₂ d ≤ G w₁ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction k with
  | zero => simp
  | succ k ih => exact (G_succ_le (by omega)).trans (ih (by omega) (by omega))

/-- Zero-fullness shift helper: `B1 * G (w - 1) (d - 1) ≤ G w d`. -/
theorem B1_mul_G_le {w d : ℕ} (hd : 1 ≤ d) (hw : w ≤ 3 * d) (hw1 : w - 1 ≤ 3 * (d - 1)) :
    B1 * G (w - 1) (d - 1) ≤ G w d := by
  have hb := base_order_props
  have hrat := base_ratio_ineqs
  have hB1 : B1 ≠ 0 := by linarith
  have hB2 : B2 ≠ 0 := by linarith
  have hB3 : B3 ≠ 0 := by linarith
  have hB1p : 0 < B1 := by linarith
  have hB2p : 0 < B2 := by linarith
  have hB3p : 0 < B3 := by linarith
  by_cases hw0 : w = 0
  · rw [hw0, Nat.zero_sub, G_zero_left, G_zero_left]
    conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  · rw [G_eq_min_zpow hw1, G_eq_min_zpow hw,
      Int.ofNat_sub (by omega : 1 ≤ w), Int.ofNat_sub hd, Nat.cast_one]
    have hmin : B1 * min (G1z ((w : ℤ) - 1) ((d : ℤ) - 1))
        (min (G2z ((w : ℤ) - 1) ((d : ℤ) - 1)) (G3z ((w : ℤ) - 1) ((d : ℤ) - 1))) =
        min (B1 * G1z ((w : ℤ) - 1) ((d : ℤ) - 1))
          (min (B1 * G2z ((w : ℤ) - 1) ((d : ℤ) - 1))
            (B1 * G3z ((w : ℤ) - 1) ((d : ℤ) - 1))) := by
      simp only [mul_min_of_nonneg _ _ hB1p.le]
    rw [hmin]
    refine min_le_min ?_ (min_le_min ?_ ?_)
    · unfold G1z
      apply le_of_eq
      rw [← zpow_one_add₀ hB1]; congr 1; ring
    · unfold G2z
      have hs : (w : ℤ) - 1 - ((d : ℤ) - 1) = (w : ℤ) - (d : ℤ) := by ring
      have hb1 : B1 * B1 ^ (2 * ((d : ℤ) - 1) - ((w : ℤ) - 1)) =
          B1 ^ (2 * (d : ℤ) - (w : ℤ)) := by
        rw [← zpow_one_add₀ hB1]; congr 1; ring
      rw [hs, ← mul_assoc, hb1]
    · unfold G3z
      have hb3 : B3 ^ ((w : ℤ) - 1 - 2 * ((d : ℤ) - 1)) = B3 * B3 ^ ((w : ℤ) - 2 * (d : ℤ)) := by
        rw [← zpow_one_add₀ hB3]; congr 1; ring
      have hb2 : B2 ^ (3 * (d : ℤ) - (w : ℤ)) =
          (B2 * B2) * B2 ^ (3 * ((d : ℤ) - 1) - ((w : ℤ) - 1)) := by
        rw [← zpow_two, ← zpow_add₀ hB2]; congr 1; ring
      have hnn : 0 ≤ B2 ^ (3 * ((d : ℤ) - 1) - ((w : ℤ) - 1)) * B3 ^ ((w : ℤ) - 2 * (d : ℤ)) :=
        mul_nonneg (zpow_nonneg hB2p.le _) (zpow_nonneg hB3p.le _)
      calc B1 * (B2 ^ (3 * ((d : ℤ) - 1) - ((w : ℤ) - 1)) * B3 ^ ((w : ℤ) - 1 - 2 * ((d : ℤ) - 1)))
          = (B3 * B1) * (B2 ^ (3 * ((d : ℤ) - 1) - ((w : ℤ) - 1)) * B3 ^ ((w : ℤ) - 2 * (d : ℤ))) := by
            rw [hb3]; ring
        _ ≤ (B2 * B2) * (B2 ^ (3 * ((d : ℤ) - 1) - ((w : ℤ) - 1)) * B3 ^ ((w : ℤ) - 2 * (d : ℤ))) :=
            mul_le_mul_of_nonneg_right hrat.1.le hnn
        _ = B2 ^ (3 * (d : ℤ) - (w : ℤ)) * B3 ^ ((w : ℤ) - 2 * (d : ℤ)) := by rw [hb2]; ring

/-- Zero-fullness shift helper: `B2 * G (w - 2) (d - 1) ≤ G w d`. -/
theorem B2_mul_G_le {w d : ℕ} (hd : 1 ≤ d) (hw : w ≤ 3 * d) (hw2 : w - 2 ≤ 3 * (d - 1)) :
    B2 * G (w - 2) (d - 1) ≤ G w d := by
  have hb := base_order_props
  have hB1 : B1 ≠ 0 := by linarith
  have hB2 : B2 ≠ 0 := by linarith
  have hB1p : 0 < B1 := by linarith
  have hB2p : 0 < B2 := by linarith
  by_cases hw_lt : w < 2
  · have hsub : w - 2 = 0 := by omega
    rw [hsub, G_zero_left]
    have hGd : G w d = B1 ^ d := by unfold G; rw [if_t (by omega)]
    rw [hGd, show d = (d - 1) + 1 by omega, pow_succ']
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hB1p.le _)
  · rw [G_eq_min_zpow hw2, G_eq_min_zpow hw,
      Int.ofNat_sub (by omega : 2 ≤ w), Int.ofNat_sub hd, Nat.cast_one, Nat.cast_ofNat]
    have hmin : B2 * min (G1z ((w : ℤ) - 2) ((d : ℤ) - 1))
        (min (G2z ((w : ℤ) - 2) ((d : ℤ) - 1)) (G3z ((w : ℤ) - 2) ((d : ℤ) - 1))) =
        min (B2 * G1z ((w : ℤ) - 2) ((d : ℤ) - 1))
          (min (B2 * G2z ((w : ℤ) - 2) ((d : ℤ) - 1))
            (B2 * G3z ((w : ℤ) - 2) ((d : ℤ) - 1))) := by
      simp only [mul_min_of_nonneg _ _ hB2p.le]
    rw [hmin]
    refine min_le_min ?_ (min_le_min ?_ ?_)
    · unfold G1z
      have hb1 : B1 ^ (d : ℤ) = B1 * B1 ^ ((d : ℤ) - 1) := by
        rw [← zpow_one_add₀ hB1]; congr 1; ring
      rw [hb1]
      exact mul_le_mul_of_nonneg_right (by linarith) (zpow_nonneg hB1p.le _)
    · unfold G2z
      have hs : 2 * ((d : ℤ) - 1) - ((w : ℤ) - 2) = 2 * (d : ℤ) - (w : ℤ) := by ring
      have hb2 : B2 * B2 ^ ((w : ℤ) - 2 - ((d : ℤ) - 1)) = B2 ^ ((w : ℤ) - (d : ℤ)) := by
        rw [← zpow_one_add₀ hB2]; congr 1; ring
      rw [hs, show B2 * (B1 ^ (2 * (d : ℤ) - (w : ℤ)) * B2 ^ ((w : ℤ) - 2 - ((d : ℤ) - 1))) =
          B1 ^ (2 * (d : ℤ) - (w : ℤ)) * (B2 * B2 ^ ((w : ℤ) - 2 - ((d : ℤ) - 1))) by ring, hb2]
    · unfold G3z
      have hs : (w : ℤ) - 2 - 2 * ((d : ℤ) - 1) = (w : ℤ) - 2 * (d : ℤ) := by ring
      have hb2 : B2 * B2 ^ (3 * ((d : ℤ) - 1) - ((w : ℤ) - 2)) =
          B2 ^ (3 * (d : ℤ) - (w : ℤ)) := by
        rw [← zpow_one_add₀ hB2]; congr 1; ring
      rw [hs, ← mul_assoc, hb2]

/-- Zero-fullness shift helper: `B3 * G (w - 3) (d - 1) ≤ G w d`. -/
theorem B3_mul_G_le {w d : ℕ} (hd : 1 ≤ d) (hw : w ≤ 3 * d) :
    B3 * G (w - 3) (d - 1) ≤ G w d := by
  have hb := base_order_props
  have hrat := base_ratio_ineqs
  have hB1 : B1 ≠ 0 := by linarith
  have hB2 : B2 ≠ 0 := by linarith
  have hB3 : B3 ≠ 0 := by linarith
  have hB1p : 0 < B1 := by linarith
  have hB2p : 0 < B2 := by linarith
  have hB3p : 0 < B3 := by linarith
  by_cases hw_lt : w < 3
  · have hsub : w - 3 = 0 := by omega
    rw [hsub, G_zero_left]
    by_cases hwd : w ≤ d
    · have hGd : G w d = B1 ^ d := by unfold G; rw [if_t hwd]
      rw [hGd, show d = (d - 1) + 1 by omega, pow_succ']
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hB1p.le _)
    · have hcase : d = 1 ∧ w = 2 := by omega
      rcases hcase with ⟨rfl, rfl⟩
      have hGd : G 2 1 = B2 := by unfold G; simp
      rw [Nat.sub_self, pow_zero, mul_one, hGd]
      linarith
  · rw [G_eq_min_zpow (by omega : w - 3 ≤ 3 * (d - 1)), G_eq_min_zpow hw,
      Int.ofNat_sub (by omega : 3 ≤ w), Int.ofNat_sub hd, Nat.cast_one, Nat.cast_ofNat]
    have hmin : B3 * min (G1z ((w : ℤ) - 3) ((d : ℤ) - 1))
        (min (G2z ((w : ℤ) - 3) ((d : ℤ) - 1)) (G3z ((w : ℤ) - 3) ((d : ℤ) - 1))) =
        min (B3 * G1z ((w : ℤ) - 3) ((d : ℤ) - 1))
          (min (B3 * G2z ((w : ℤ) - 3) ((d : ℤ) - 1))
            (B3 * G3z ((w : ℤ) - 3) ((d : ℤ) - 1))) := by
      simp only [mul_min_of_nonneg _ _ hB3p.le]
    rw [hmin]
    refine min_le_min ?_ (min_le_min ?_ ?_)
    · unfold G1z
      have hb1 : B1 ^ (d : ℤ) = B1 * B1 ^ ((d : ℤ) - 1) := by
        rw [← zpow_one_add₀ hB1]; congr 1; ring
      rw [hb1]
      exact mul_le_mul_of_nonneg_right (by linarith) (zpow_nonneg hB1p.le _)
    · unfold G2z
      have hb1 : B1 ^ (2 * ((d : ℤ) - 1) - ((w : ℤ) - 3)) =
          B1 * B1 ^ (2 * (d : ℤ) - (w : ℤ)) := by
        rw [← zpow_one_add₀ hB1]; congr 1; ring
      have hb2 : B2 ^ ((w : ℤ) - (d : ℤ)) =
          (B2 * B2) * B2 ^ ((w : ℤ) - 3 - ((d : ℤ) - 1)) := by
        rw [← zpow_two, ← zpow_add₀ hB2]; congr 1; ring
      have hnn : 0 ≤ B1 ^ (2 * (d : ℤ) - (w : ℤ)) * B2 ^ ((w : ℤ) - 3 - ((d : ℤ) - 1)) :=
        mul_nonneg (zpow_nonneg hB1p.le _) (zpow_nonneg hB2p.le _)
      calc B3 * (B1 ^ (2 * ((d : ℤ) - 1) - ((w : ℤ) - 3)) * B2 ^ ((w : ℤ) - 3 - ((d : ℤ) - 1)))
          = (B3 * B1) * (B1 ^ (2 * (d : ℤ) - (w : ℤ)) * B2 ^ ((w : ℤ) - 3 - ((d : ℤ) - 1))) := by
            rw [hb1]; ring
        _ ≤ (B2 * B2) * (B1 ^ (2 * (d : ℤ) - (w : ℤ)) * B2 ^ ((w : ℤ) - 3 - ((d : ℤ) - 1))) :=
            mul_le_mul_of_nonneg_right hrat.1.le hnn
        _ = B1 ^ (2 * (d : ℤ) - (w : ℤ)) * B2 ^ ((w : ℤ) - (d : ℤ)) := by rw [hb2]; ring
    · unfold G3z
      have hs : 3 * ((d : ℤ) - 1) - ((w : ℤ) - 3) = 3 * (d : ℤ) - (w : ℤ) := by ring
      have hb3 : B3 * B3 ^ ((w : ℤ) - 3 - 2 * ((d : ℤ) - 1)) = B3 ^ ((w : ℤ) - 2 * (d : ℤ)) := by
        rw [← zpow_one_add₀ hB3]; congr 1; ring
      rw [hs, show B3 * (B2 ^ (3 * (d : ℤ) - (w : ℤ)) * B3 ^ ((w : ℤ) - 3 - 2 * ((d : ℤ) - 1))) =
          B2 ^ (3 * (d : ℤ) - (w : ℤ)) * (B3 * B3 ^ ((w : ℤ) - 3 - 2 * ((d : ℤ) - 1))) by ring, hb3]

/-- Closed-form fullness bound `H(w, d, y)` on `0 ≤ y ≤ d`, `0 ≤ w ≤ 3d` (piecewise over `Q1..Q5`,
with `Q1` covering `0 ≤ w ≤ d`). -/
noncomputable def H (w d y : ℕ) : ℝ :=
  if w ≤ d then A1 ^ y * B1 ^ (d - y)
  else if w ≤ d + y then A1 ^ (y - (w - d)) * A2 ^ (w - d) * B1 ^ (d - y)
  else if w ≤ 2 * d then A2 ^ y * B1 ^ (2 * d - w) * B2 ^ (w - d - y)
  else if w ≤ 2 * d + y then A2 ^ (y - (w - 2 * d)) * A3 ^ (w - 2 * d) * B2 ^ (d - y)
  else A3 ^ y * B2 ^ (3 * d - w) * B3 ^ (w - 2 * d - y)

/-- `H w d 0 = G w d`. -/
theorem H_zero_y (w d : ℕ) : H w d 0 = G w d := by
  unfold H G
  by_cases h1 : w ≤ d
  · simp [h1]
  · by_cases h2 : w ≤ 2 * d
    · simp [h1, h2]
    · simp [h1, h2]

/-- `1 ≤ H w d y` for all `w, d, y`. -/
theorem one_le_H (w d y : ℕ) : 1 ≤ H w d y := by
  have hb := base_order_props
  have h1 : 1 ≤ A1 := by linarith
  have h2 : 1 ≤ A2 := by linarith
  have h3 : 1 ≤ A3 := by linarith
  have h4 : 1 ≤ B1 := by linarith
  have h5 : 1 ≤ B2 := by linarith
  have h6 : 1 ≤ B3 := by linarith
  unfold H
  split_ifs
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h4)
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h2)) (one_le_pow₀ h4)
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2) (one_le_pow₀ h4)) (one_le_pow₀ h5)
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2) (one_le_pow₀ h3)) (one_le_pow₀ h5)
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h3) (one_le_pow₀ h5)) (one_le_pow₀ h6)

/-- `H` is monotonically non-decreasing in `y` (`H w d y ≤ H w d (y + 1)` for `y + 1 ≤ d`). -/
theorem H_mono_succ_y {w d y : ℕ} (hy : y + 1 ≤ d) : H w d y ≤ H w d (y + 1) := by
  have hb := base_order_props
  have hA1 : 0 ≤ A1 := by linarith
  have hA2 : 0 ≤ A2 := by linarith
  have hA3 : 0 ≤ A3 := by linarith
  have hB1 : 0 ≤ B1 := by linarith
  have hB2 : 0 ≤ B2 := by linarith
  have hB3 : 0 ≤ B3 := by linarith
  unfold H
  by_cases h1 : w ≤ d
  · rw [if_t h1, if_t h1]
    have heq : d - y = (d - (y + 1)) + 1 := by omega
    have hle : B1 ≤ A1 := by linarith
    have hnn : 0 ≤ A1 ^ y * B1 ^ (d - (y + 1)) := mul_nonneg (pow_nonneg hA1 _) (pow_nonneg hB1 _)
    calc A1 ^ y * B1 ^ (d - y)
        = (A1 ^ y * B1 ^ (d - (y + 1))) * B1 := by rw [heq, pow_succ]; ring
      _ ≤ (A1 ^ y * B1 ^ (d - (y + 1))) * A1 := mul_le_mul_of_nonneg_left hle hnn
      _ = A1 ^ (y + 1) * B1 ^ (d - (y + 1)) := by rw [pow_succ]; ring
  · by_cases h2 : w ≤ d + y
    · have h2' : w ≤ d + (y + 1) := by omega
      rw [if_f h1, if_t h2, if_f h1, if_t h2']
      have hs1 : y + 1 - (w - d) = (y - (w - d)) + 1 := by omega
      have hs2 : d - y = (d - (y + 1)) + 1 := by omega
      have hle : B1 ≤ A1 := by linarith
      have hnn : 0 ≤ A1 ^ (y - (w - d)) * A2 ^ (w - d) * B1 ^ (d - (y + 1)) :=
        mul_nonneg (mul_nonneg (pow_nonneg hA1 _) (pow_nonneg hA2 _)) (pow_nonneg hB1 _)
      calc A1 ^ (y - (w - d)) * A2 ^ (w - d) * B1 ^ (d - y)
          = (A1 ^ (y - (w - d)) * A2 ^ (w - d) * B1 ^ (d - (y + 1))) * B1 := by
            rw [hs2, pow_succ]; ring
        _ ≤ (A1 ^ (y - (w - d)) * A2 ^ (w - d) * B1 ^ (d - (y + 1))) * A1 :=
            mul_le_mul_of_nonneg_left hle hnn
        _ = A1 ^ (y + 1 - (w - d)) * A2 ^ (w - d) * B1 ^ (d - (y + 1)) := by
            rw [hs1, pow_succ]; ring
    · by_cases h2' : w ≤ d + (y + 1)
      · rw [if_f h1, if_f h2, if_t (by omega : w ≤ 2 * d), if_f h1, if_t h2']
        have hs1 : y + 1 - (w - d) = 0 := by omega
        have hs2 : w - d = y + 1 := by omega
        have hs3 : 2 * d - w = d - (y + 1) := by omega
        have hs4 : w - d - y = 1 := by omega
        rw [hs1, hs4, hs2, hs3, pow_zero, one_mul, pow_one, pow_succ]
        have hle : B2 ≤ A2 := by linarith
        have hnn : 0 ≤ A2 ^ y * B1 ^ (d - (y + 1)) := mul_nonneg (pow_nonneg hA2 _) (pow_nonneg hB1 _)
        calc A2 ^ y * B1 ^ (d - (y + 1)) * B2
            ≤ A2 ^ y * B1 ^ (d - (y + 1)) * A2 := mul_le_mul_of_nonneg_left hle hnn
          _ = A2 ^ y * A2 * B1 ^ (d - (y + 1)) := by ring
      · by_cases h3 : w ≤ 2 * d
        · rw [if_f h1, if_f h2, if_t h3, if_f h1, if_f h2', if_t h3]
          have hs1 : w - d - y = (w - d - (y + 1)) + 1 := by omega
          have hle : B2 ≤ A2 := by linarith
          have hnn : 0 ≤ A2 ^ y * B1 ^ (2 * d - w) * B2 ^ (w - d - (y + 1)) :=
            mul_nonneg (mul_nonneg (pow_nonneg hA2 _) (pow_nonneg hB1 _)) (pow_nonneg hB2 _)
          calc A2 ^ y * B1 ^ (2 * d - w) * B2 ^ (w - d - y)
              = (A2 ^ y * B1 ^ (2 * d - w) * B2 ^ (w - d - (y + 1))) * B2 := by
                rw [hs1, pow_succ]; ring
            _ ≤ (A2 ^ y * B1 ^ (2 * d - w) * B2 ^ (w - d - (y + 1))) * A2 :=
                mul_le_mul_of_nonneg_left hle hnn
            _ = A2 ^ (y + 1) * B1 ^ (2 * d - w) * B2 ^ (w - d - (y + 1)) := by
                rw [pow_succ]; ring
        · by_cases h4 : w ≤ 2 * d + y
          · have h4' : w ≤ 2 * d + (y + 1) := by omega
            rw [if_f h1, if_f h2, if_f h3, if_t h4, if_f h1, if_f h2', if_f h3, if_t h4']
            have hs1 : y + 1 - (w - 2 * d) = (y - (w - 2 * d)) + 1 := by omega
            have hs2 : d - y = (d - (y + 1)) + 1 := by omega
            have hle : B2 ≤ A2 := by linarith
            have hnn : 0 ≤ A2 ^ (y - (w - 2 * d)) * A3 ^ (w - 2 * d) * B2 ^ (d - (y + 1)) :=
              mul_nonneg (mul_nonneg (pow_nonneg hA2 _) (pow_nonneg hA3 _)) (pow_nonneg hB2 _)
            calc A2 ^ (y - (w - 2 * d)) * A3 ^ (w - 2 * d) * B2 ^ (d - y)
                = (A2 ^ (y - (w - 2 * d)) * A3 ^ (w - 2 * d) * B2 ^ (d - (y + 1))) * B2 := by
                  rw [hs2, pow_succ]; ring
              _ ≤ (A2 ^ (y - (w - 2 * d)) * A3 ^ (w - 2 * d) * B2 ^ (d - (y + 1))) * A2 :=
                  mul_le_mul_of_nonneg_left hle hnn
              _ = A2 ^ (y + 1 - (w - 2 * d)) * A3 ^ (w - 2 * d) * B2 ^ (d - (y + 1)) := by
                  rw [hs1, pow_succ]; ring
          · by_cases h4' : w ≤ 2 * d + (y + 1)
            · rw [if_f h1, if_f h2, if_f h3, if_f h4, if_f h1, if_f h2', if_f h3, if_t h4']
              have hs1 : y + 1 - (w - 2 * d) = 0 := by omega
              have hs2 : w - 2 * d = y + 1 := by omega
              have hs3 : 3 * d - w = d - (y + 1) := by omega
              have hs4 : w - 2 * d - y = 1 := by omega
              rw [hs1, hs4, hs2, hs3, pow_zero, one_mul, pow_one, pow_succ]
              have hle : B3 ≤ A3 := by linarith
              have hnn : 0 ≤ A3 ^ y * B2 ^ (d - (y + 1)) :=
                mul_nonneg (pow_nonneg hA3 _) (pow_nonneg hB2 _)
              calc A3 ^ y * B2 ^ (d - (y + 1)) * B3
                  ≤ A3 ^ y * B2 ^ (d - (y + 1)) * A3 := mul_le_mul_of_nonneg_left hle hnn
                _ = A3 ^ y * A3 * B2 ^ (d - (y + 1)) := by ring
            · rw [if_f h1, if_f h2, if_f h3, if_f h4, if_f h1, if_f h2', if_f h3, if_f h4']
              have hs1 : w - 2 * d - y = (w - 2 * d - (y + 1)) + 1 := by omega
              have hle : B3 ≤ A3 := by linarith
              have hnn : 0 ≤ A3 ^ y * B2 ^ (3 * d - w) * B3 ^ (w - 2 * d - (y + 1)) :=
                mul_nonneg (mul_nonneg (pow_nonneg hA3 _) (pow_nonneg hB2 _)) (pow_nonneg hB3 _)
              calc A3 ^ y * B2 ^ (3 * d - w) * B3 ^ (w - 2 * d - y)
                  = (A3 ^ y * B2 ^ (3 * d - w) * B3 ^ (w - 2 * d - (y + 1))) * B3 := by
                    rw [hs1, pow_succ]; ring
                _ ≤ (A3 ^ y * B2 ^ (3 * d - w) * B3 ^ (w - 2 * d - (y + 1))) * A3 :=
                    mul_le_mul_of_nonneg_left hle hnn
                _ = A3 ^ (y + 1) * B2 ^ (3 * d - w) * B3 ^ (w - 2 * d - (y + 1)) := by
                    rw [pow_succ]; ring

/-- Monotonicity of `H w d y` in `y` for `y₁ ≤ y₂ ≤ d`. -/
theorem H_mono_y {w d y₁ y₂ : ℕ} (h12 : y₁ ≤ y₂) (h2 : y₂ ≤ d) :
    H w d y₁ ≤ H w d y₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction k with
  | zero => simp
  | succ k ih => exact (ih (by omega) (by omega)).trans (H_mono_succ_y (by omega))

/-- `G w d ≤ H w d y` for all `y ≤ d`. -/
theorem G_le_H {w d y : ℕ} (hy : y ≤ d) : G w d ≤ H w d y := by
  rw [← H_zero_y w d]
  exact H_mono_y (Nat.zero_le y) hy

/-- `H w d y ≤ MPrime w d` for all `y ≤ d` and `w ≤ 3 * d`. -/
theorem H_le_MPrime {w d y : ℕ} (hy : y ≤ d) (hw : w ≤ 3 * d) : H w d y ≤ MPrime w d := by
  have hb := base_order_props
  have hA1 : 0 ≤ A1 := by linarith
  have hA2 : 0 ≤ A2 := by linarith
  have hA3 : 0 ≤ A3 := by linarith
  have hy_bound : H w d y ≤ H w d d := H_mono_y hy (le_refl d)
  refine hy_bound.trans ?_
  unfold H MPrime
  by_cases h1 : w ≤ d
  · rw [if_t h1, if_t h1, Nat.sub_self, pow_zero, mul_one]
    have heq : d = w + (d - w) := by omega
    conv_lhs => rw [heq, pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA1 (by linarith) _) (pow_nonneg hA1 _)
  · by_cases h2 : w ≤ 2 * d
    · rw [if_f h1, if_t (by omega : w ≤ d + d), if_f h1, if_t h2, Nat.sub_self, pow_zero, mul_one]
      have hs : d - (w - d) = 2 * d - w := by omega
      rw [hs, mul_comm]
    · rw [if_f h1, if_f (by omega : ¬ (w ≤ d + d)), if_f h2, if_t (by omega : w ≤ 2 * d + d),
        if_f h1, if_f h2, Nat.sub_self, pow_zero, mul_one]
      have hs : d - (w - 2 * d) = 3 * d - w := by omega
      rw [hs, mul_comm]

/-- First `ℤ`-exponent formula for `H` (`Section 5.3.5`, explicitly included in `min`). -/
noncomputable def H1z (_w d y : ℤ) : ℝ := A1 ^ y * B1 ^ (d - y)

/-- Second `ℤ`-exponent formula for `H` (`Section 5.3.5`). -/
noncomputable def H2z (w d y : ℤ) : ℝ :=
  A1 ^ (d + y - w) * A2 ^ (w - d) * B1 ^ (d - y)

/-- Third `ℤ`-exponent formula for `H` (`Section 5.3.5`). -/
noncomputable def H3z (w d y : ℤ) : ℝ :=
  A2 ^ y * B1 ^ (2 * d - w) * B2 ^ (w - d - y)

/-- Fourth `ℤ`-exponent formula for `H` (`Section 5.3.5`). -/
noncomputable def H4z (w d y : ℤ) : ℝ :=
  A2 ^ (2 * d + y - w) * A3 ^ (w - 2 * d) * B2 ^ (d - y)

/-- Fifth `ℤ`-exponent formula for `H` (`Section 5.3.5`). -/
noncomputable def H5z (w d y : ℤ) : ℝ :=
  A3 ^ y * B2 ^ (3 * d - w) * B3 ^ (w - 2 * d - y)

private theorem Hz_pos_all (w d y : ℤ) :
    0 < H1z w d y ∧ 0 < H2z w d y ∧ 0 < H3z w d y ∧ 0 < H4z w d y ∧ 0 < H5z w d y := by
  have hb := base_order_props
  have hA1p : 0 < A1 := by linarith
  have hA2p : 0 < A2 := by linarith
  have hA3p : 0 < A3 := by linarith
  have hB1p : 0 < B1 := by linarith
  have hB2p : 0 < B2 := by linarith
  have hB3p : 0 < B3 := by linarith
  unfold H1z H2z H3z H4z H5z
  refine ⟨mul_pos (zpow_pos hA1p _) (zpow_pos hB1p _),
    mul_pos (mul_pos (zpow_pos hA1p _) (zpow_pos hA2p _)) (zpow_pos hB1p _),
    mul_pos (mul_pos (zpow_pos hA2p _) (zpow_pos hB1p _)) (zpow_pos hB2p _),
    mul_pos (mul_pos (zpow_pos hA2p _) (zpow_pos hA3p _)) (zpow_pos hB2p _),
    mul_pos (mul_pos (zpow_pos hA3p _) (zpow_pos hB2p _)) (zpow_pos hB3p _)⟩

private theorem H2z_eq_H1z_mul (w d y : ℤ) :
    H2z w d y = H1z w d y * (A2 / A1) ^ (w - d) := by
  have hb := base_order_props
  have hA1 : A1 ≠ 0 := by linarith
  unfold H1z H2z
  rw [div_zpow]
  have h1 : A1 ^ y * (A1 ^ (w - d))⁻¹ = A1 ^ (d + y - w) := by
    rw [← zpow_neg, ← zpow_add₀ hA1]; congr 1; ring
  calc A1 ^ (d + y - w) * A2 ^ (w - d) * B1 ^ (d - y)
      = (A1 ^ y * (A1 ^ (w - d))⁻¹) * A2 ^ (w - d) * B1 ^ (d - y) := by rw [h1]
    _ = (A1 ^ y * B1 ^ (d - y)) * (A2 ^ (w - d) / A1 ^ (w - d)) := by ring

private theorem H3z_eq_H2z_mul (w d y : ℤ) :
    H3z w d y = H2z w d y * ((A1 * B2) / (A2 * B1)) ^ (w - d - y) := by
  have hb := base_order_props
  have hA1 : A1 ≠ 0 := by linarith
  have hA2 : A2 ≠ 0 := by linarith
  have hB1 : B1 ≠ 0 := by linarith
  unfold H2z H3z
  rw [div_zpow, mul_zpow, mul_zpow]
  have h1 : A1 ^ (d + y - w) * A1 ^ (w - d - y) = 1 := by
    rw [← zpow_add₀ hA1, show d + y - w + (w - d - y) = 0 by ring, zpow_zero]
  have h2 : A2 ^ (w - d) * (A2 ^ (w - d - y))⁻¹ = A2 ^ y := by
    rw [← zpow_neg, ← zpow_add₀ hA2]; congr 1; ring
  have h3 : B1 ^ (d - y) * (B1 ^ (w - d - y))⁻¹ = B1 ^ (2 * d - w) := by
    rw [← zpow_neg, ← zpow_add₀ hB1]; congr 1; ring
  calc A2 ^ y * B1 ^ (2 * d - w) * B2 ^ (w - d - y)
      = (A1 ^ (d + y - w) * A1 ^ (w - d - y)) *
          (A2 ^ (w - d) * (A2 ^ (w - d - y))⁻¹) *
          (B1 ^ (d - y) * (B1 ^ (w - d - y))⁻¹) *
          B2 ^ (w - d - y) := by rw [h1, h2, h3]; ring
    _ = _ := by ring

private theorem H4z_eq_H3z_mul (w d y : ℤ) :
    H4z w d y = H3z w d y * ((A3 * B1) / (A2 * B2)) ^ (w - 2 * d) := by
  have hb := base_order_props
  have hA2 : A2 ≠ 0 := by linarith
  have hB1 : B1 ≠ 0 := by linarith
  have hB2 : B2 ≠ 0 := by linarith
  unfold H3z H4z
  rw [div_zpow, mul_zpow, mul_zpow]
  have h1 : A2 ^ y * (A2 ^ (w - 2 * d))⁻¹ = A2 ^ (2 * d + y - w) := by
    rw [← zpow_neg, ← zpow_add₀ hA2]; congr 1; ring
  have h2 : B1 ^ (2 * d - w) * B1 ^ (w - 2 * d) = 1 := by
    rw [← zpow_add₀ hB1, show 2 * d - w + (w - 2 * d) = 0 by ring, zpow_zero]
  have h3 : B2 ^ (w - d - y) * (B2 ^ (w - 2 * d))⁻¹ = B2 ^ (d - y) := by
    rw [← zpow_neg, ← zpow_add₀ hB2]; congr 1; ring
  calc A2 ^ (2 * d + y - w) * A3 ^ (w - 2 * d) * B2 ^ (d - y)
      = (A2 ^ y * (A2 ^ (w - 2 * d))⁻¹) *
          (B1 ^ (2 * d - w) * B1 ^ (w - 2 * d)) *
          (B2 ^ (w - d - y) * (B2 ^ (w - 2 * d))⁻¹) *
          A3 ^ (w - 2 * d) := by rw [h1, h2, h3]; ring
    _ = _ := by ring

private theorem H5z_eq_H4z_mul (w d y : ℤ) :
    H5z w d y = H4z w d y * ((A2 * B3) / (A3 * B2)) ^ (w - 2 * d - y) := by
  have hb := base_order_props
  have hA2 : A2 ≠ 0 := by linarith
  have hA3 : A3 ≠ 0 := by linarith
  have hB2 : B2 ≠ 0 := by linarith
  unfold H4z H5z
  rw [div_zpow, mul_zpow, mul_zpow]
  have h1 : A2 ^ (2 * d + y - w) * A2 ^ (w - 2 * d - y) = 1 := by
    rw [← zpow_add₀ hA2, show 2 * d + y - w + (w - 2 * d - y) = 0 by ring, zpow_zero]
  have h2 : A3 ^ (w - 2 * d) * (A3 ^ (w - 2 * d - y))⁻¹ = A3 ^ y := by
    rw [← zpow_neg, ← zpow_add₀ hA3]; congr 1; ring
  have h3 : B2 ^ (d - y) * (B2 ^ (w - 2 * d - y))⁻¹ = B2 ^ (3 * d - w) := by
    rw [← zpow_neg, ← zpow_add₀ hB2]; congr 1; ring
  calc A3 ^ y * B2 ^ (3 * d - w) * B3 ^ (w - 2 * d - y)
      = (A2 ^ (2 * d + y - w) * A2 ^ (w - 2 * d - y)) *
          (A3 ^ (w - 2 * d) * (A3 ^ (w - 2 * d - y))⁻¹) *
          (B2 ^ (d - y) * (B2 ^ (w - 2 * d - y))⁻¹) *
          B3 ^ (w - 2 * d - y) := by rw [h1, h2, h3]; ring
    _ = _ := by ring

/-- **`Proposition 51` (`Claims 53–56`, repaired with `H1z` in `min` and `Q1 : 0 ≤ w ≤ d`):**
`H w d y` equals `min {H1z, H2z, H3z, H4z, H5z}` for all `0 ≤ y ≤ d` and `0 ≤ w ≤ 3d`. -/
theorem H_eq_min_zpow {w d y : ℕ} (hy : y ≤ d) (hw : w ≤ 3 * d) :
    H w d y =
      min (H1z w d y) (min (H2z w d y) (min (H3z w d y) (min (H4z w d y) (H5z w d y)))) := by
  have hb := base_order_props
  have hrat := base_ratio_ineqs
  have hA1p : 0 < A1 := by linarith
  have hA2p : 0 < A2 := by linarith
  have hA3p : 0 < A3 := by linarith
  have hB1p : 0 < B1 := by linarith
  have hB2p : 0 < B2 := by linarith
  have hB3p : 0 < B3 := by linarith
  have h12 : ∀ wz dz yz : ℤ, wz ≤ dz → H1z wz dz yz ≤ H2z wz dz yz := fun wz dz yz h => by
    rw [H2z_eq_H1z_mul]
    exact le_mul_of_one_le_right (Hz_pos_all wz dz yz).1.le
      (one_le_zpow_of_nonpos (div_pos hA2p hA1p) ((div_le_one hA1p).mpr (by linarith)) (by omega))
  have h21 : ∀ wz dz yz : ℤ, dz ≤ wz → H2z wz dz yz ≤ H1z wz dz yz := fun wz dz yz h => by
    rw [H2z_eq_H1z_mul]
    exact mul_le_of_le_one_right (Hz_pos_all wz dz yz).1.le
      (zpow_le_one_of_nonneg (div_pos hA2p hA1p).le ((div_le_one hA1p).mpr (by linarith)) (by omega))
  have h23 : ∀ wz dz yz : ℤ, wz ≤ dz + yz → H2z wz dz yz ≤ H3z wz dz yz := fun wz dz yz h => by
    rw [H3z_eq_H2z_mul]
    exact le_mul_of_one_le_right (Hz_pos_all wz dz yz).2.1.le
      (one_le_zpow_of_nonpos (div_pos (mul_pos hA1p hB2p) (mul_pos hA2p hB1p))
        ((div_le_one (mul_pos hA2p hB1p)).mpr hrat.2.1.le) (by omega))
  have h32 : ∀ wz dz yz : ℤ, dz + yz ≤ wz → H3z wz dz yz ≤ H2z wz dz yz := fun wz dz yz h => by
    rw [H3z_eq_H2z_mul]
    exact mul_le_of_le_one_right (Hz_pos_all wz dz yz).2.1.le
      (zpow_le_one_of_nonneg (div_pos (mul_pos hA1p hB2p) (mul_pos hA2p hB1p)).le
        ((div_le_one (mul_pos hA2p hB1p)).mpr hrat.2.1.le) (by omega))
  have h34 : ∀ wz dz yz : ℤ, wz ≤ 2 * dz → H3z wz dz yz ≤ H4z wz dz yz := fun wz dz yz h => by
    rw [H4z_eq_H3z_mul]
    exact le_mul_of_one_le_right (Hz_pos_all wz dz yz).2.2.1.le
      (one_le_zpow_of_nonpos (div_pos (mul_pos hA3p hB1p) (mul_pos hA2p hB2p))
        ((div_le_one (mul_pos hA2p hB2p)).mpr hrat.2.2.1.le) (by omega))
  have h43 : ∀ wz dz yz : ℤ, 2 * dz ≤ wz → H4z wz dz yz ≤ H3z wz dz yz := fun wz dz yz h => by
    rw [H4z_eq_H3z_mul]
    exact mul_le_of_le_one_right (Hz_pos_all wz dz yz).2.2.1.le
      (zpow_le_one_of_nonneg (div_pos (mul_pos hA3p hB1p) (mul_pos hA2p hB2p)).le
        ((div_le_one (mul_pos hA2p hB2p)).mpr hrat.2.2.1.le) (by omega))
  have h45 : ∀ wz dz yz : ℤ, wz ≤ 2 * dz + yz → H4z wz dz yz ≤ H5z wz dz yz := fun wz dz yz h => by
    rw [H5z_eq_H4z_mul]
    exact le_mul_of_one_le_right (Hz_pos_all wz dz yz).2.2.2.1.le
      (one_le_zpow_of_nonpos (div_pos (mul_pos hA2p hB3p) (mul_pos hA3p hB2p))
        ((div_le_one (mul_pos hA3p hB2p)).mpr hrat.2.2.2.1.le) (by omega))
  have h54 : ∀ wz dz yz : ℤ, 2 * dz + yz ≤ wz → H5z wz dz yz ≤ H4z wz dz yz := fun wz dz yz h => by
    rw [H5z_eq_H4z_mul]
    exact mul_le_of_le_one_right (Hz_pos_all wz dz yz).2.2.2.1.le
      (zpow_le_one_of_nonneg (div_pos (mul_pos hA2p hB3p) (mul_pos hA3p hB2p)).le
        ((div_le_one (mul_pos hA3p hB2p)).mpr hrat.2.2.2.1.le) (by omega))
  unfold H
  by_cases h1 : w ≤ d
  · rw [if_t h1]
    have hh : A1 ^ y * B1 ^ (d - y) = H1z w d y := by
      unfold H1z
      rw [← zpow_natCast A1, ← zpow_natCast B1]
      congr 1; congr 1; omega
    have a12 := h12 w d y (by omega)
    have a23 := h23 w d y (by omega)
    have a34 := h34 w d y (by omega)
    have a45 := h45 w d y (by omega)
    rw [hh, min_eq_left a45, min_eq_left a34, min_eq_left a23, min_eq_left a12]
  · by_cases h2 : w ≤ d + y
    · rw [if_f h1, if_t h2]
      have hh : A1 ^ (y - (w - d)) * A2 ^ (w - d) * B1 ^ (d - y) = H2z w d y := by
        unfold H2z
        rw [← zpow_natCast A1, ← zpow_natCast A2, ← zpow_natCast B1]
        congr 1; congr 1
        · congr 1; omega
        · congr 1; omega
        · congr 1; omega
      have a21 := h21 w d y (by omega)
      have a23 := h23 w d y (by omega)
      have a34 := h34 w d y (by omega)
      have a45 := h45 w d y (by omega)
      rw [hh, min_eq_left a45, min_eq_left a34, min_eq_left a23, min_eq_right a21]
    · by_cases h3 : w ≤ 2 * d
      · rw [if_f h1, if_f h2, if_t h3]
        have hh : A2 ^ y * B1 ^ (2 * d - w) * B2 ^ (w - d - y) = H3z w d y := by
          unfold H3z
          rw [← zpow_natCast A2, ← zpow_natCast B1, ← zpow_natCast B2]
          congr 1; congr 1
          · congr 1; omega
          · congr 1; omega
        have a32 := h32 w d y (by omega)
        have a21 := h21 w d y (by omega)
        have a34 := h34 w d y (by omega)
        have a45 := h45 w d y (by omega)
        rw [hh, min_eq_left a45, min_eq_left a34, min_eq_right a32,
          min_eq_right (a32.trans a21)]
      · by_cases h4 : w ≤ 2 * d + y
        · rw [if_f h1, if_f h2, if_f h3, if_t h4]
          have hh : A2 ^ (y - (w - 2 * d)) * A3 ^ (w - 2 * d) * B2 ^ (d - y) = H4z w d y := by
            unfold H4z
            rw [← zpow_natCast A2, ← zpow_natCast A3, ← zpow_natCast B2]
            congr 1; congr 1
            · congr 1; omega
            · congr 1; omega
            · congr 1; omega
          have a43 := h43 w d y (by omega)
          have a32 := h32 w d y (by omega)
          have a21 := h21 w d y (by omega)
          have a45 := h45 w d y (by omega)
          rw [hh, min_eq_left a45, min_eq_right a43, min_eq_right (a43.trans a32),
            min_eq_right (a43.trans (a32.trans a21))]
        · rw [if_f h1, if_f h2, if_f h3, if_f h4]
          have hh : A3 ^ y * B2 ^ (3 * d - w) * B3 ^ (w - 2 * d - y) = H5z w d y := by
            unfold H5z
            rw [← zpow_natCast A3, ← zpow_natCast B2, ← zpow_natCast B3]
            congr 1; congr 1
            · congr 1; omega
            · congr 1; omega
          have a54 := h54 w d y (by omega)
          have a43 := h43 w d y (by omega)
          have a32 := h32 w d y (by omega)
          have a21 := h21 w d y (by omega)
          rw [hh, min_eq_right a54, min_eq_right (a54.trans a43),
            min_eq_right (a54.trans (a43.trans a32)),
            min_eq_right (a54.trans (a43.trans (a32.trans a21)))]

private theorem Hz_antitone_w (w₁ w₂ d y : ℤ) (hw : w₁ ≤ w₂) :
    H1z w₂ d y ≤ H1z w₁ d y ∧ H2z w₂ d y ≤ H2z w₁ d y ∧
    H3z w₂ d y ≤ H3z w₁ d y ∧ H4z w₂ d y ≤ H4z w₁ d y ∧ H5z w₂ d y ≤ H5z w₁ d y := by
  have hb := base_order_props
  have hA1p : 0 < A1 := by linarith
  have hA2p : 0 < A2 := by linarith
  have hA3p : 0 < A3 := by linarith
  have hB1p : 0 < B1 := by linarith
  have hB2p : 0 < B2 := by linarith
  have hB3p : 0 < B3 := by linarith
  have hA1 : A1 ≠ 0 := hA1p.ne'
  have hA2 : A2 ≠ 0 := hA2p.ne'
  have hA3 : A3 ≠ 0 := hA3p.ne'
  have hB1 : B1 ≠ 0 := hB1p.ne'
  have hB2 : B2 ≠ 0 := hB2p.ne'
  have hB3 : B3 ≠ 0 := hB3p.ne'
  have hpos := Hz_pos_all w₁ d y
  refine ⟨le_refl _, ?_, ?_, ?_, ?_⟩
  · have hrat : H2z w₂ d y = H2z w₁ d y * (A2 / A1) ^ (w₂ - w₁) := by
      unfold H2z
      rw [div_zpow]
      have ha1 : A1 ^ (d + y - w₁) * (A1 ^ (w₂ - w₁))⁻¹ = A1 ^ (d + y - w₂) := by
        rw [← zpow_neg, ← zpow_add₀ hA1]; congr 1; ring
      have ha2 : A2 ^ (w₁ - d) * A2 ^ (w₂ - w₁) = A2 ^ (w₂ - d) := by
        rw [← zpow_add₀ hA2]; congr 1; ring
      calc A1 ^ (d + y - w₂) * A2 ^ (w₂ - d) * B1 ^ (d - y)
          = (A1 ^ (d + y - w₁) * (A1 ^ (w₂ - w₁))⁻¹) *
              (A2 ^ (w₁ - d) * A2 ^ (w₂ - w₁)) * B1 ^ (d - y) := by rw [ha1, ha2]
        _ = _ := by ring
    rw [hrat]
    exact mul_le_of_le_one_right hpos.2.1.le
      (zpow_le_one_of_nonneg (div_pos hA2p hA1p).le ((div_le_one hA1p).mpr (by linarith)) (by omega))
  · have hrat : H3z w₂ d y = H3z w₁ d y * (B2 / B1) ^ (w₂ - w₁) := by
      unfold H3z
      rw [div_zpow]
      have hb1 : B1 ^ (2 * d - w₁) * (B1 ^ (w₂ - w₁))⁻¹ = B1 ^ (2 * d - w₂) := by
        rw [← zpow_neg, ← zpow_add₀ hB1]; congr 1; ring
      have hb2 : B2 ^ (w₁ - d - y) * B2 ^ (w₂ - w₁) = B2 ^ (w₂ - d - y) := by
        rw [← zpow_add₀ hB2]; congr 1; ring
      calc A2 ^ y * B1 ^ (2 * d - w₂) * B2 ^ (w₂ - d - y)
          = A2 ^ y * (B1 ^ (2 * d - w₁) * (B1 ^ (w₂ - w₁))⁻¹) *
              (B2 ^ (w₁ - d - y) * B2 ^ (w₂ - w₁)) := by rw [hb1, hb2]
        _ = _ := by ring
    rw [hrat]
    exact mul_le_of_le_one_right hpos.2.2.1.le
      (zpow_le_one_of_nonneg (div_pos hB2p hB1p).le ((div_le_one hB1p).mpr (by linarith)) (by omega))
  · have hrat : H4z w₂ d y = H4z w₁ d y * (A3 / A2) ^ (w₂ - w₁) := by
      unfold H4z
      rw [div_zpow]
      have ha2 : A2 ^ (2 * d + y - w₁) * (A2 ^ (w₂ - w₁))⁻¹ = A2 ^ (2 * d + y - w₂) := by
        rw [← zpow_neg, ← zpow_add₀ hA2]; congr 1; ring
      have ha3 : A3 ^ (w₁ - 2 * d) * A3 ^ (w₂ - w₁) = A3 ^ (w₂ - 2 * d) := by
        rw [← zpow_add₀ hA3]; congr 1; ring
      calc A2 ^ (2 * d + y - w₂) * A3 ^ (w₂ - 2 * d) * B2 ^ (d - y)
          = (A2 ^ (2 * d + y - w₁) * (A2 ^ (w₂ - w₁))⁻¹) *
              (A3 ^ (w₁ - 2 * d) * A3 ^ (w₂ - w₁)) * B2 ^ (d - y) := by rw [ha2, ha3]
        _ = _ := by ring
    rw [hrat]
    exact mul_le_of_le_one_right hpos.2.2.2.1.le
      (zpow_le_one_of_nonneg (div_pos hA3p hA2p).le ((div_le_one hA2p).mpr (by linarith)) (by omega))
  · have hrat : H5z w₂ d y = H5z w₁ d y * (B3 / B2) ^ (w₂ - w₁) := by
      unfold H5z
      rw [div_zpow]
      have hb2 : B2 ^ (3 * d - w₁) * (B2 ^ (w₂ - w₁))⁻¹ = B2 ^ (3 * d - w₂) := by
        rw [← zpow_neg, ← zpow_add₀ hB2]; congr 1; ring
      have hb3 : B3 ^ (w₁ - 2 * d - y) * B3 ^ (w₂ - w₁) = B3 ^ (w₂ - 2 * d - y) := by
        rw [← zpow_add₀ hB3]; congr 1; ring
      calc A3 ^ y * B2 ^ (3 * d - w₂) * B3 ^ (w₂ - 2 * d - y)
          = A3 ^ y * (B2 ^ (3 * d - w₁) * (B2 ^ (w₂ - w₁))⁻¹) *
              (B3 ^ (w₁ - 2 * d - y) * B3 ^ (w₂ - w₁)) := by rw [hb2, hb3]
        _ = _ := by ring
    rw [hrat]
    exact mul_le_of_le_one_right hpos.2.2.2.2.le
      (zpow_le_one_of_nonneg (div_pos hB3p hB2p).le ((div_le_one hB2p).mpr (by linarith)) (by omega))

/-- Antitonicity of `H w d y` in `w` for `w₁ ≤ w₂ ≤ 3 * d` and `y ≤ d`. -/
theorem H_antitone_w {w₁ w₂ d y : ℕ} (h12 : w₁ ≤ w₂) (h2 : w₂ ≤ 3 * d) (hy : y ≤ d) :
    H w₂ d y ≤ H w₁ d y := by
  rw [H_eq_min_zpow hy h2, H_eq_min_zpow hy (h12.trans h2)]
  have ha := Hz_antitone_w w₁ w₂ d y (by omega)
  exact min_le_min ha.1 (min_le_min ha.2.1 (min_le_min ha.2.2.1 (min_le_min ha.2.2.2.1 ha.2.2.2.2)))

private theorem A1_mul_Hz_le (w d y : ℤ) :
    A1 * H1z (w - 1) (d - 1) (y - 1) ≤ H1z w d y ∧
    A1 * H2z (w - 1) (d - 1) (y - 1) ≤ H2z w d y ∧
    A1 * H3z (w - 1) (d - 1) (y - 1) ≤ H3z w d y ∧
    A1 * H4z (w - 1) (d - 1) (y - 1) ≤ H4z w d y ∧
    A1 * H5z (w - 1) (d - 1) (y - 1) ≤ H5z w d y := by
  have hb := base_order_props
  have hrat := base_ratio_ineqs
  have hA1 : A1 ≠ 0 := by linarith
  have hA2 : A2 ≠ 0 := by linarith
  have hA3 : A3 ≠ 0 := by linarith
  have hB1 : B1 ≠ 0 := by linarith
  have hB2 : B2 ≠ 0 := by linarith
  have hB3 : B3 ≠ 0 := by linarith
  have hA1p : 0 < A1 := by linarith
  have hA2p : 0 < A2 := by linarith
  have hA3p : 0 < A3 := by linarith
  have hB1p : 0 < B1 := by linarith
  have hB2p : 0 < B2 := by linarith
  have hB3p : 0 < B3 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold H1z
    have h1 : A1 * A1 ^ (y - 1) = A1 ^ y := by
      rw [← zpow_one_add₀ hA1]; congr 1; ring
    have h2 : d - 1 - (y - 1) = d - y := by ring
    rw [h2, ← mul_assoc, h1]
  · unfold H2z
    rw [show d - 1 + (y - 1) - (w - 1) = (d + y - w) - 1 by ring,
      show w - 1 - (d - 1) = w - d by ring,
      show d - 1 - (y - 1) = d - y by ring]
    have ha1 : A1 * A1 ^ ((d + y - w) - 1) = A1 ^ (d + y - w) := by
      rw [← zpow_one_add₀ hA1]; congr 1; ring
    rw [show A1 * (A1 ^ (d + y - w - 1) * A2 ^ (w - d) * B1 ^ (d - y)) =
        (A1 * A1 ^ (d + y - w - 1)) * A2 ^ (w - d) * B1 ^ (d - y) by ring, ha1]
  · unfold H3z
    rw [show 2 * (d - 1) - (w - 1) = (2 * d - w) - 1 by ring,
      show w - 1 - (d - 1) - (y - 1) = (w - d - y) + 1 by ring]
    have heq : A1 * (A2 ^ (y - 1) * B1 ^ (2 * d - w - 1) * B2 ^ (w - d - y + 1)) =
        (A1 * B2) * (A2 ^ (y - 1) * B1 ^ (2 * d - w - 1) * B2 ^ (w - d - y)) := by
      rw [zpow_add₀ hB2, zpow_one]; ring
    have hrhs : H3z w d y =
        (A2 * B1) * (A2 ^ (y - 1) * B1 ^ (2 * d - w - 1) * B2 ^ (w - d - y)) := by
      unfold H3z
      have ha2' : A2 ^ y = A2 ^ (y - 1) * A2 := by rw [← zpow_add_one₀ hA2]; congr 1; ring
      have hb1' : B1 ^ (2 * d - w) = B1 ^ (2 * d - w - 1) * B1 := by
        rw [← zpow_add_one₀ hB1]; congr 1; ring
      rw [ha2', hb1']; ring
    rw [heq]; change _ ≤ H3z w d y; rw [hrhs]
    have hnn : 0 ≤ A2 ^ (y - 1) * B1 ^ (2 * d - w - 1) * B2 ^ (w - d - y) := by positivity
    exact mul_le_mul_of_nonneg_right hrat.2.1.le hnn
  · unfold H4z
    rw [show 2 * (d - 1) + (y - 1) - (w - 1) = (2 * d + y - w) - 2 by ring,
      show w - 1 - 2 * (d - 1) = (w - 2 * d) + 1 by ring,
      show d - 1 - (y - 1) = d - y by ring]
    have heq : A1 * (A2 ^ (2 * d + y - w - 2) * A3 ^ (w - 2 * d + 1) * B2 ^ (d - y)) =
        (A1 * A3) * (A2 ^ (2 * d + y - w - 2) * A3 ^ (w - 2 * d) * B2 ^ (d - y)) := by
      rw [zpow_add₀ hA3, zpow_one]; ring
    have hrhs : H4z w d y =
        (A2 * A2) * (A2 ^ (2 * d + y - w - 2) * A3 ^ (w - 2 * d) * B2 ^ (d - y)) := by
      unfold H4z
      have ha2' : A2 ^ (2 * d + y - w) = A2 ^ (2 * d + y - w - 2) * A2 ^ 2 := by
        rw [← zpow_natCast A2 2, ← zpow_add₀ hA2]; congr 1; ring
      rw [ha2']; ring
    rw [heq]; change _ ≤ H4z w d y; rw [hrhs]
    have hnn : 0 ≤ A2 ^ (2 * d + y - w - 2) * A3 ^ (w - 2 * d) * B2 ^ (d - y) := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith [hrat.2.2.2.2.1]) hnn
  · unfold H5z
    rw [show 3 * (d - 1) - (w - 1) = (3 * d - w) - 2 by ring,
      show w - 1 - 2 * (d - 1) - (y - 1) = (w - 2 * d - y) + 2 by ring]
    have heq : A1 * (A3 ^ (y - 1) * B2 ^ (3 * d - w - 2) * B3 ^ (w - 2 * d - y + 2)) =
        (A1 * B3 * B3) * (A3 ^ (y - 1) * B2 ^ (3 * d - w - 2) * B3 ^ (w - 2 * d - y)) := by
      rw [zpow_add₀ hB3, zpow_two]; ring
    have hrhs : H5z w d y =
        (A3 * B2 * B2) * (A3 ^ (y - 1) * B2 ^ (3 * d - w - 2) * B3 ^ (w - 2 * d - y)) := by
      unfold H5z
      have ha3' : A3 ^ y = A3 ^ (y - 1) * A3 := by rw [← zpow_add_one₀ hA3]; congr 1; ring
      have hb2' : B2 ^ (3 * d - w) = B2 ^ (3 * d - w - 2) * B2 ^ 2 := by
        rw [← zpow_natCast B2 2, ← zpow_add₀ hB2]; congr 1; ring
      rw [ha3', hb2']; ring
    rw [heq]; change _ ≤ H5z w d y; rw [hrhs]
    have hnn : 0 ≤ A3 ^ (y - 1) * B2 ^ (3 * d - w - 2) * B3 ^ (w - 2 * d - y) := by positivity
    exact mul_le_mul_of_nonneg_right hrat.2.2.2.2.2.1.le hnn

private theorem A2_mul_Hz_le (w d y : ℤ) :
    A2 * H1z (w - 2) (d - 1) (y - 1) ≤ H1z w d y ∧
    A2 * H2z (w - 2) (d - 1) (y - 1) ≤ H2z w d y ∧
    A2 * H3z (w - 2) (d - 1) (y - 1) ≤ H3z w d y ∧
    A2 * H4z (w - 2) (d - 1) (y - 1) ≤ H4z w d y ∧
    A2 * H5z (w - 2) (d - 1) (y - 1) ≤ H5z w d y := by
  have hb := base_order_props
  have hrat := base_ratio_ineqs
  have hA1 : A1 ≠ 0 := by linarith
  have hA2 : A2 ≠ 0 := by linarith
  have hA3 : A3 ≠ 0 := by linarith
  have hB2 : B2 ≠ 0 := by linarith
  have hB3 : B3 ≠ 0 := by linarith
  have hA1p : 0 < A1 := by linarith
  have hA2p : 0 < A2 := by linarith
  have hA3p : 0 < A3 := by linarith
  have hB1p : 0 < B1 := by linarith
  have hB2p : 0 < B2 := by linarith
  have hB3p : 0 < B3 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold H1z
    have ha1' : A1 ^ y = A1 * A1 ^ (y - 1) := by rw [← zpow_one_add₀ hA1]; congr 1; ring
    have hs : d - 1 - (y - 1) = d - y := by ring
    rw [hs, ← mul_assoc, ha1']
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (zpow_nonneg hA1p.le _))
      (zpow_nonneg hB1p.le _)
  · unfold H2z
    rw [show d - 1 + (y - 1) - (w - 2) = d + y - w by ring,
      show w - 2 - (d - 1) = (w - d) - 1 by ring,
      show d - 1 - (y - 1) = d - y by ring]
    have ha : A2 * A2 ^ (w - d - 1) = A2 ^ (w - d) := by
      rw [← zpow_one_add₀ hA2]; congr 1; ring
    rw [show A2 * (A1 ^ (d + y - w) * A2 ^ (w - d - 1) * B1 ^ (d - y)) =
        A1 ^ (d + y - w) * (A2 * A2 ^ (w - d - 1)) * B1 ^ (d - y) by ring, ha]
  · unfold H3z
    rw [show 2 * (d - 1) - (w - 2) = 2 * d - w by ring,
      show w - 2 - (d - 1) - (y - 1) = w - d - y by ring]
    have ha : A2 * A2 ^ (y - 1) = A2 ^ y := by
      rw [← zpow_one_add₀ hA2]; congr 1; ring
    rw [show A2 * (A2 ^ (y - 1) * B1 ^ (2 * d - w) * B2 ^ (w - d - y)) =
        (A2 * A2 ^ (y - 1)) * B1 ^ (2 * d - w) * B2 ^ (w - d - y) by ring, ha]
  · unfold H4z
    rw [show 2 * (d - 1) + (y - 1) - (w - 2) = (2 * d + y - w) - 1 by ring,
      show w - 2 - 2 * (d - 1) = w - 2 * d by ring,
      show d - 1 - (y - 1) = d - y by ring]
    have ha : A2 * A2 ^ (2 * d + y - w - 1) = A2 ^ (2 * d + y - w) := by
      rw [← zpow_one_add₀ hA2]; congr 1; ring
    rw [show A2 * (A2 ^ (2 * d + y - w - 1) * A3 ^ (w - 2 * d) * B2 ^ (d - y)) =
        (A2 * A2 ^ (2 * d + y - w - 1)) * A3 ^ (w - 2 * d) * B2 ^ (d - y) by ring, ha]
  · unfold H5z
    rw [show 3 * (d - 1) - (w - 2) = (3 * d - w) - 1 by ring,
      show w - 2 - 2 * (d - 1) - (y - 1) = (w - 2 * d - y) + 1 by ring]
    have heq : A2 * (A3 ^ (y - 1) * B2 ^ (3 * d - w - 1) * B3 ^ (w - 2 * d - y + 1)) =
        (A2 * B3) * (A3 ^ (y - 1) * B2 ^ (3 * d - w - 1) * B3 ^ (w - 2 * d - y)) := by
      rw [zpow_add₀ hB3, zpow_one]; ring
    have hrhs : H5z w d y =
        (A3 * B2) * (A3 ^ (y - 1) * B2 ^ (3 * d - w - 1) * B3 ^ (w - 2 * d - y)) := by
      unfold H5z
      have ha3' : A3 ^ y = A3 ^ (y - 1) * A3 := by rw [← zpow_add_one₀ hA3]; congr 1; ring
      have hb2' : B2 ^ (3 * d - w) = B2 ^ (3 * d - w - 1) * B2 := by
        rw [← zpow_add_one₀ hB2]; congr 1; ring
      rw [ha3', hb2']; ring
    rw [heq]; change _ ≤ H5z w d y; rw [hrhs]
    have hnn : 0 ≤ A3 ^ (y - 1) * B2 ^ (3 * d - w - 1) * B3 ^ (w - 2 * d - y) := by positivity
    exact mul_le_mul_of_nonneg_right hrat.2.2.2.1.le hnn

private theorem A3_mul_Hz_le (w d y : ℤ) :
    A3 * H1z (w - 3) (d - 1) (y - 1) ≤ H1z w d y ∧
    A3 * H2z (w - 3) (d - 1) (y - 1) ≤ H2z w d y ∧
    A3 * H3z (w - 3) (d - 1) (y - 1) ≤ H3z w d y ∧
    A3 * H4z (w - 3) (d - 1) (y - 1) ≤ H4z w d y ∧
    A3 * H5z (w - 3) (d - 1) (y - 1) ≤ H5z w d y := by
  have hb := base_order_props
  have hrat := base_ratio_ineqs
  have hA1 : A1 ≠ 0 := by linarith
  have hA2 : A2 ≠ 0 := by linarith
  have hA3 : A3 ≠ 0 := by linarith
  have hB1 : B1 ≠ 0 := by linarith
  have hB2 : B2 ≠ 0 := by linarith
  have hA1p : 0 < A1 := by linarith
  have hA2p : 0 < A2 := by linarith
  have hA3p : 0 < A3 := by linarith
  have hB1p : 0 < B1 := by linarith
  have hB2p : 0 < B2 := by linarith
  have hB3p : 0 < B3 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold H1z
    have ha1' : A1 ^ y = A1 * A1 ^ (y - 1) := by rw [← zpow_one_add₀ hA1]; congr 1; ring
    have hs : d - 1 - (y - 1) = d - y := by ring
    rw [hs, ← mul_assoc, ha1']
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (zpow_nonneg hA1p.le _))
      (zpow_nonneg hB1p.le _)
  · unfold H2z
    rw [show d - 1 + (y - 1) - (w - 3) = (d + y - w) + 1 by ring,
      show w - 3 - (d - 1) = (w - d) - 2 by ring,
      show d - 1 - (y - 1) = d - y by ring]
    have heq : A3 * (A1 ^ (d + y - w + 1) * A2 ^ (w - d - 2) * B1 ^ (d - y)) =
        (A3 * A1) * (A1 ^ (d + y - w) * A2 ^ (w - d - 2) * B1 ^ (d - y)) := by
      rw [zpow_add₀ hA1, zpow_one]; ring
    have hrhs : H2z w d y =
        (A2 * A2) * (A1 ^ (d + y - w) * A2 ^ (w - d - 2) * B1 ^ (d - y)) := by
      unfold H2z
      have ha2' : A2 ^ (w - d) = A2 ^ (w - d - 2) * A2 ^ 2 := by
        rw [← zpow_natCast A2 2, ← zpow_add₀ hA2]; congr 1; ring
      rw [ha2']; ring
    rw [heq]; change _ ≤ H2z w d y; rw [hrhs]
    have hnn : 0 ≤ A1 ^ (d + y - w) * A2 ^ (w - d - 2) * B1 ^ (d - y) := by positivity
    exact mul_le_mul_of_nonneg_right hrat.2.2.2.2.1.le hnn
  · unfold H3z
    rw [show 2 * (d - 1) - (w - 3) = (2 * d - w) + 1 by ring,
      show w - 3 - (d - 1) - (y - 1) = (w - d - y) - 1 by ring]
    have heq : A3 * (A2 ^ (y - 1) * B1 ^ (2 * d - w + 1) * B2 ^ (w - d - y - 1)) =
        (A3 * B1) * (A2 ^ (y - 1) * B1 ^ (2 * d - w) * B2 ^ (w - d - y - 1)) := by
      rw [zpow_add₀ hB1, zpow_one]; ring
    have hrhs : H3z w d y =
        (A2 * B2) * (A2 ^ (y - 1) * B1 ^ (2 * d - w) * B2 ^ (w - d - y - 1)) := by
      unfold H3z
      have ha2' : A2 ^ y = A2 ^ (y - 1) * A2 := by rw [← zpow_add_one₀ hA2]; congr 1; ring
      have hb2' : B2 ^ (w - d - y) = B2 ^ (w - d - y - 1) * B2 := by
        rw [← zpow_add_one₀ hB2]; congr 1; ring
      rw [ha2', hb2']; ring
    rw [heq]; change _ ≤ H3z w d y; rw [hrhs]
    have hnn : 0 ≤ A2 ^ (y - 1) * B1 ^ (2 * d - w) * B2 ^ (w - d - y - 1) := by positivity
    exact mul_le_mul_of_nonneg_right hrat.2.2.1.le hnn
  · unfold H4z
    rw [show 2 * (d - 1) + (y - 1) - (w - 3) = 2 * d + y - w by ring,
      show w - 3 - 2 * (d - 1) = (w - 2 * d) - 1 by ring,
      show d - 1 - (y - 1) = d - y by ring]
    have ha : A3 * A3 ^ (w - 2 * d - 1) = A3 ^ (w - 2 * d) := by
      rw [← zpow_one_add₀ hA3]; congr 1; ring
    rw [show A3 * (A2 ^ (2 * d + y - w) * A3 ^ (w - 2 * d - 1) * B2 ^ (d - y)) =
        A2 ^ (2 * d + y - w) * (A3 * A3 ^ (w - 2 * d - 1)) * B2 ^ (d - y) by ring, ha]
  · unfold H5z
    rw [show 3 * (d - 1) - (w - 3) = 3 * d - w by ring,
      show w - 3 - 2 * (d - 1) - (y - 1) = w - 2 * d - y by ring]
    have ha : A3 * A3 ^ (y - 1) = A3 ^ y := by
      rw [← zpow_one_add₀ hA3]; congr 1; ring
    rw [show A3 * (A3 ^ (y - 1) * B2 ^ (3 * d - w) * B3 ^ (w - 2 * d - y)) =
        (A3 * A3 ^ (y - 1)) * B2 ^ (3 * d - w) * B3 ^ (w - 2 * d - y) by ring, ha]

/-- Fullness shift helper: `A1 * H (w - 1) (d - 1) (y - 1) ≤ H w d y`. -/
theorem A1_mul_H_le {w d y : ℕ} (hy1 : 1 ≤ y) (hyd : y ≤ d) (hw : w ≤ 3 * d)
    (hw1 : w - 1 ≤ 3 * (d - 1)) :
    A1 * H (w - 1) (d - 1) (y - 1) ≤ H w d y := by
  have hb := base_order_props
  have hA1 : 0 ≤ A1 := by linarith
  by_cases hw0 : w = 0
  · subst hw0
    have h01 : H 0 (d - 1) (y - 1) = A1 ^ (y - 1) * B1 ^ (d - y) := by
      unfold H; simp [show d - 1 - (y - 1) = d - y by omega]
    have h02 : H 0 d y = A1 ^ y * B1 ^ (d - y) := by unfold H; simp
    have hpow : A1 ^ y = A1 * A1 ^ (y - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hy1, pow_succ']
    rw [Nat.zero_sub, h01, h02, hpow]
    exact le_of_eq (by ring)
  · rw [H_eq_min_zpow (by omega : y - 1 ≤ d - 1) hw1, H_eq_min_zpow hyd hw]
    have hcast : ∀ a b : ℕ, b ≤ a → ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) :=
      fun a b h => Int.ofNat_sub h
    rw [hcast w 1 (by omega), hcast d 1 (by omega), hcast y 1 hy1, Nat.cast_one]
    have ha := A1_mul_Hz_le w d y
    have hmin : A1 * min (H1z ((w : ℤ) - 1) ((d : ℤ) - 1) ((y : ℤ) - 1))
        (min (H2z ((w : ℤ) - 1) ((d : ℤ) - 1) ((y : ℤ) - 1))
          (min (H3z ((w : ℤ) - 1) ((d : ℤ) - 1) ((y : ℤ) - 1))
            (min (H4z ((w : ℤ) - 1) ((d : ℤ) - 1) ((y : ℤ) - 1))
              (H5z ((w : ℤ) - 1) ((d : ℤ) - 1) ((y : ℤ) - 1))))) =
        min (A1 * H1z ((w : ℤ) - 1) ((d : ℤ) - 1) ((y : ℤ) - 1))
          (min (A1 * H2z ((w : ℤ) - 1) ((d : ℤ) - 1) ((y : ℤ) - 1))
            (min (A1 * H3z ((w : ℤ) - 1) ((d : ℤ) - 1) ((y : ℤ) - 1))
              (min (A1 * H4z ((w : ℤ) - 1) ((d : ℤ) - 1) ((y : ℤ) - 1))
                (A1 * H5z ((w : ℤ) - 1) ((d : ℤ) - 1) ((y : ℤ) - 1))))) := by
      simp only [mul_min_of_nonneg _ _ hA1]
    rw [hmin]
    exact min_le_min ha.1 (min_le_min ha.2.1 (min_le_min ha.2.2.1
      (min_le_min ha.2.2.2.1 ha.2.2.2.2)))

/-- Fullness shift helper: `A2 * H (w - 2) (d - 1) (y - 1) ≤ H w d y`. -/
theorem A2_mul_H_le {w d y : ℕ} (hy1 : 1 ≤ y) (hyd : y ≤ d) (hw : w ≤ 3 * d)
    (hw2 : w - 2 ≤ 3 * (d - 1)) :
    A2 * H (w - 2) (d - 1) (y - 1) ≤ H w d y := by
  have hb := base_order_props
  have hA1 : 0 ≤ A1 := by linarith
  have hA2 : 0 ≤ A2 := by linarith
  have hB1 : 0 ≤ B1 := by linarith
  by_cases hw_lt : w < 2
  · have hsub : w - 2 = 0 := by omega
    have h01 : H 0 (d - 1) (y - 1) = A1 ^ (y - 1) * B1 ^ (d - y) := by
      unfold H; simp [show d - 1 - (y - 1) = d - y by omega]
    have h02 : H w d y = A1 ^ y * B1 ^ (d - y) := by
      unfold H; rw [if_t (by omega)]
    have hpow : A1 ^ y = A1 ^ (y - 1) * A1 := by
      conv_lhs => rw [← Nat.sub_add_cancel hy1, pow_succ]
    rw [hsub, h01, h02, hpow]
    have hnn : 0 ≤ A1 ^ (y - 1) * B1 ^ (d - y) := mul_nonneg (pow_nonneg hA1 _) (pow_nonneg hB1 _)
    calc A2 * (A1 ^ (y - 1) * B1 ^ (d - y))
        ≤ A1 * (A1 ^ (y - 1) * B1 ^ (d - y)) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = A1 ^ (y - 1) * A1 * B1 ^ (d - y) := by ring
  · rw [H_eq_min_zpow (by omega : y - 1 ≤ d - 1) hw2, H_eq_min_zpow hyd hw]
    have hcast : ∀ a b : ℕ, b ≤ a → ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) :=
      fun a b h => Int.ofNat_sub h
    rw [hcast w 2 (by omega), hcast d 1 (by omega), hcast y 1 hy1, Nat.cast_one, Nat.cast_ofNat]
    have ha := A2_mul_Hz_le w d y
    have hmin : A2 * min (H1z ((w : ℤ) - 2) ((d : ℤ) - 1) ((y : ℤ) - 1))
        (min (H2z ((w : ℤ) - 2) ((d : ℤ) - 1) ((y : ℤ) - 1))
          (min (H3z ((w : ℤ) - 2) ((d : ℤ) - 1) ((y : ℤ) - 1))
            (min (H4z ((w : ℤ) - 2) ((d : ℤ) - 1) ((y : ℤ) - 1))
              (H5z ((w : ℤ) - 2) ((d : ℤ) - 1) ((y : ℤ) - 1))))) =
        min (A2 * H1z ((w : ℤ) - 2) ((d : ℤ) - 1) ((y : ℤ) - 1))
          (min (A2 * H2z ((w : ℤ) - 2) ((d : ℤ) - 1) ((y : ℤ) - 1))
            (min (A2 * H3z ((w : ℤ) - 2) ((d : ℤ) - 1) ((y : ℤ) - 1))
              (min (A2 * H4z ((w : ℤ) - 2) ((d : ℤ) - 1) ((y : ℤ) - 1))
                (A2 * H5z ((w : ℤ) - 2) ((d : ℤ) - 1) ((y : ℤ) - 1))))) := by
      simp only [mul_min_of_nonneg _ _ hA2]
    rw [hmin]
    exact min_le_min ha.1 (min_le_min ha.2.1 (min_le_min ha.2.2.1
      (min_le_min ha.2.2.2.1 ha.2.2.2.2)))

/-- Fullness shift helper: `A3 * H (w - 3) (d - 1) (y - 1) ≤ H w d y`. -/
theorem A3_mul_H_le {w d y : ℕ} (hy1 : 1 ≤ y) (hyd : y ≤ d) (hw : w ≤ 3 * d) :
    A3 * H (w - 3) (d - 1) (y - 1) ≤ H w d y := by
  have hb := base_order_props
  have hA1 : 0 ≤ A1 := by linarith
  have hA3 : 0 ≤ A3 := by linarith
  have hB1 : 0 ≤ B1 := by linarith
  by_cases hw_lt : w < 3
  · have hsub : w - 3 = 0 := by omega
    rw [hsub]
    have h01 : H 0 (d - 1) (y - 1) = A1 ^ (y - 1) * B1 ^ (d - y) := by
      unfold H; simp [show d - 1 - (y - 1) = d - y by omega]
    by_cases hwd : w ≤ d
    · have h02 : H w d y = A1 ^ y * B1 ^ (d - y) := by unfold H; rw [if_t hwd]
      have hpow : A1 ^ y = A1 ^ (y - 1) * A1 := by
        conv_lhs => rw [← Nat.sub_add_cancel hy1, pow_succ]
      rw [h01, h02, hpow]
      have hnn : 0 ≤ A1 ^ (y - 1) * B1 ^ (d - y) := mul_nonneg (pow_nonneg hA1 _) (pow_nonneg hB1 _)
      calc A3 * (A1 ^ (y - 1) * B1 ^ (d - y))
          ≤ A1 * (A1 ^ (y - 1) * B1 ^ (d - y)) :=
            mul_le_mul_of_nonneg_right (by linarith) hnn
        _ = A1 ^ (y - 1) * A1 * B1 ^ (d - y) := by ring
    · have hcase : d = 1 ∧ y = 1 ∧ w = 2 := by omega
      rcases hcase with ⟨rfl, rfl, rfl⟩
      have h1 : H 0 0 0 = 1 := by unfold H; simp
      have h2 : H 2 1 1 = A2 := by unfold H; simp [pow_one]
      rw [h1, h2, mul_one]
      linarith
  · rw [H_eq_min_zpow (by omega : y - 1 ≤ d - 1) (by omega), H_eq_min_zpow hyd hw]
    have hcast : ∀ a b : ℕ, b ≤ a → ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) :=
      fun a b h => Int.ofNat_sub h
    rw [hcast w 3 (by omega), hcast d 1 (by omega), hcast y 1 hy1, Nat.cast_one, Nat.cast_ofNat]
    have ha := A3_mul_Hz_le w d y
    have hmin : A3 * min (H1z ((w : ℤ) - 3) ((d : ℤ) - 1) ((y : ℤ) - 1))
        (min (H2z ((w : ℤ) - 3) ((d : ℤ) - 1) ((y : ℤ) - 1))
          (min (H3z ((w : ℤ) - 3) ((d : ℤ) - 1) ((y : ℤ) - 1))
            (min (H4z ((w : ℤ) - 3) ((d : ℤ) - 1) ((y : ℤ) - 1))
              (H5z ((w : ℤ) - 3) ((d : ℤ) - 1) ((y : ℤ) - 1))))) =
        min (A3 * H1z ((w : ℤ) - 3) ((d : ℤ) - 1) ((y : ℤ) - 1))
          (min (A3 * H2z ((w : ℤ) - 3) ((d : ℤ) - 1) ((y : ℤ) - 1))
            (min (A3 * H3z ((w : ℤ) - 3) ((d : ℤ) - 1) ((y : ℤ) - 1))
              (min (A3 * H4z ((w : ℤ) - 3) ((d : ℤ) - 1) ((y : ℤ) - 1))
                (A3 * H5z ((w : ℤ) - 3) ((d : ℤ) - 1) ((y : ℤ) - 1))))) := by
      simp only [mul_min_of_nonneg _ _ hA3]
    rw [hmin]
    exact min_le_min ha.1 (min_le_min ha.2.1 (min_le_min ha.2.2.1
      (min_le_min ha.2.2.2.1 ha.2.2.2.2)))

/-! ### Exact `LRec` Definition (`Def 43`) and Unified Inductive Bounds -/

/-- Exact `Def 43` recurrence `L(w, d, y)` over `w : ℤ`, `d y : ℕ`. -/
noncomputable def LRec : ℤ → ℕ → ℕ → ℝ
  | w, 0, _ => if w ≤ 0 then 1 else 0
  | w, d + 1, 0 =>
      max (B1 * LRec (w - 1) d 0) (max (B2 * LRec (w - 2) d 0) (B3 * LRec (w - 3) d 0))
  | w, d + 1, y + 1 =>
      max (A1 * LRec (w - 1) d y) (max (A2 * LRec (w - 2) d y) (A3 * LRec (w - 3) d y))

/-- `LRec` is non-negative everywhere. -/
theorem LRec_nonneg : ∀ (d : ℕ) (w : ℤ) (y : ℕ), 0 ≤ LRec w d y
  | 0, w, _ => by unfold LRec; split_ifs <;> positivity
  | d + 1, w, 0 => by
      have hb := base_order_props
      have hB1 : 0 ≤ B1 := by linarith
      unfold LRec
      exact le_max_of_le_left (mul_nonneg hB1 (LRec_nonneg d (w - 1) 0))
  | d + 1, w, y + 1 => by
      have hb := base_order_props
      have hA1 : 0 ≤ A1 := by linarith
      unfold LRec
      exact le_max_of_le_left (mul_nonneg hA1 (LRec_nonneg d (w - 1) y))

/-- `LRec w d y = 0` whenever `w > 3 * d`. -/
theorem LRec_eq_zero_of_gt : ∀ (d : ℕ) (w : ℤ) (y : ℕ), 3 * (d : ℤ) < w → LRec w d y = 0
  | 0, w, _, hw => by
      unfold LRec
      rw [if_f (by omega)]
  | d + 1, w, 0, hw => by
      have h1 := LRec_eq_zero_of_gt d (w - 1) 0 (by omega)
      have h2 := LRec_eq_zero_of_gt d (w - 2) 0 (by omega)
      have h3 := LRec_eq_zero_of_gt d (w - 3) 0 (by omega)
      simp [LRec, h1, h2, h3]
  | d + 1, w, y + 1, hw => by
      have h1 := LRec_eq_zero_of_gt d (w - 1) y (by omega)
      have h2 := LRec_eq_zero_of_gt d (w - 2) y (by omega)
      have h3 := LRec_eq_zero_of_gt d (w - 3) y (by omega)
      simp [LRec, h1, h2, h3]

/-- `LRec` is invariant in `y` once `d ≤ y`. -/
theorem LRec_eq_self_of_le : ∀ (d : ℕ) (w : ℤ) (y : ℕ), d ≤ y → LRec w d y = LRec w d d
  | 0, _, _, _ => by simp [LRec]
  | d + 1, w, y, h => by
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      unfold LRec
      have h1 := LRec_eq_self_of_le d (w - 1) y' (by omega)
      have h2 := LRec_eq_self_of_le d (w - 2) y' (by omega)
      have h3 := LRec_eq_self_of_le d (w - 3) y' (by omega)
      rw [h1, h2, h3]

/-- **`Lemma 46` / `Proposition 48`:** `LRec w d 0 ≤ G w.toNat d` for all `w : ℤ, d : ℕ`. -/
theorem LRec_le_G : ∀ (d : ℕ) (w : ℤ), LRec w d 0 ≤ G w.toNat d
  | 0, w => by
      unfold LRec
      split_ifs with hw
      · have h0 : w.toNat = 0 := by omega
        rw [h0, G_zero_zero]
      · exact zero_le_one.trans (one_le_G w.toNat 0)
  | d + 1, w => by
      by_cases hw : 3 * ((d + 1 : ℕ) : ℤ) < w
      · rw [LRec_eq_zero_of_gt (d + 1) w 0 hw]
        exact zero_le_one.trans (one_le_G w.toNat (d + 1))
      · have hle : w.toNat ≤ 3 * (d + 1) := by omega
        have hb := base_order_props
        have hB1 : 0 ≤ B1 := by linarith
        have hB2 : 0 ≤ B2 := by linarith
        have hB3 : 0 ≤ B3 := by linarith
        unfold LRec
        refine max_le ?_ (max_le ?_ ?_)
        · by_cases hw1 : 3 * (d : ℤ) < w - 1
          · rw [LRec_eq_zero_of_gt d (w - 1) 0 hw1, mul_zero]
            exact zero_le_one.trans (one_le_G w.toNat (d + 1))
          · have hih := LRec_le_G d (w - 1)
            have hto : (w - 1).toNat = w.toNat - 1 := by omega
            rw [hto] at hih
            have hstep := B1_mul_G_le (Nat.succ_pos d) hle (by omega)
            exact (mul_le_mul_of_nonneg_left hih hB1).trans hstep
        · by_cases hw2 : 3 * (d : ℤ) < w - 2
          · rw [LRec_eq_zero_of_gt d (w - 2) 0 hw2, mul_zero]
            exact zero_le_one.trans (one_le_G w.toNat (d + 1))
          · have hih := LRec_le_G d (w - 2)
            have hto : (w - 2).toNat = w.toNat - 2 := by omega
            rw [hto] at hih
            have hstep := B2_mul_G_le (Nat.succ_pos d) hle (by omega)
            exact (mul_le_mul_of_nonneg_left hih hB2).trans hstep
        · by_cases hw3 : 3 * (d : ℤ) < w - 3
          · rw [LRec_eq_zero_of_gt d (w - 3) 0 hw3, mul_zero]
            exact zero_le_one.trans (one_le_G w.toNat (d + 1))
          · have hih := LRec_le_G d (w - 3)
            have hto : (w - 3).toNat = w.toNat - 3 := by omega
            rw [hto] at hih
            have hstep := B3_mul_G_le (Nat.succ_pos d) hle
            exact (mul_le_mul_of_nonneg_left hih hB3).trans hstep

/-- **`Lemma 45` / `Proposition 52`:** `LRec w d y ≤ H w.toNat d y` whenever `y ≤ d`. -/
theorem LRec_le_H : ∀ (d y : ℕ) (w : ℤ), y ≤ d → LRec w d y ≤ H w.toNat d y
  | d, 0, w, _ => (LRec_le_G d w).trans (by rw [H_zero_y])
  | 0, _ + 1, _, hy => by omega
  | d + 1, y + 1, w, hy => by
      by_cases hw : 3 * ((d + 1 : ℕ) : ℤ) < w
      · rw [LRec_eq_zero_of_gt (d + 1) w (y + 1) hw]
        exact zero_le_one.trans (one_le_H w.toNat (d + 1) (y + 1))
      · have hle : w.toNat ≤ 3 * (d + 1) := by omega
        have hb := base_order_props
        have hA1 : 0 ≤ A1 := by linarith
        have hA2 : 0 ≤ A2 := by linarith
        have hA3 : 0 ≤ A3 := by linarith
        have hy' : y ≤ d := by omega
        unfold LRec
        refine max_le ?_ (max_le ?_ ?_)
        · by_cases hw1 : 3 * (d : ℤ) < w - 1
          · rw [LRec_eq_zero_of_gt d (w - 1) y hw1, mul_zero]
            exact zero_le_one.trans (one_le_H w.toNat (d + 1) (y + 1))
          · have hih := LRec_le_H d y (w - 1) hy'
            have hto : (w - 1).toNat = w.toNat - 1 := by omega
            rw [hto] at hih
            have hstep := A1_mul_H_le (Nat.succ_pos y) hy hle (by omega)
            simpa using (mul_le_mul_of_nonneg_left hih hA1).trans hstep
        · by_cases hw2 : 3 * (d : ℤ) < w - 2
          · rw [LRec_eq_zero_of_gt d (w - 2) y hw2, mul_zero]
            exact zero_le_one.trans (one_le_H w.toNat (d + 1) (y + 1))
          · have hih := LRec_le_H d y (w - 2) hy'
            have hto : (w - 2).toNat = w.toNat - 2 := by omega
            rw [hto] at hih
            have hstep := A2_mul_H_le (Nat.succ_pos y) hy hle (by omega)
            simpa using (mul_le_mul_of_nonneg_left hih hA2).trans hstep
        · by_cases hw3 : 3 * (d : ℤ) < w - 3
          · rw [LRec_eq_zero_of_gt d (w - 3) y hw3, mul_zero]
            exact zero_le_one.trans (one_le_H w.toNat (d + 1) (y + 1))
          · have hih := LRec_le_H d y (w - 3) hy'
            have hto : (w - 3).toNat = w.toNat - 3 := by omega
            rw [hto] at hih
            have hstep := A3_mul_H_le (Nat.succ_pos y) hy hle
            simpa using (mul_le_mul_of_nonneg_left hih hA3).trans hstep

/-- For ALL `(w : ℤ)` and `(d y : ℕ)`, `LRec w d y ≤ MPrime w.toNat d`. -/
theorem LRec_le_MPrime (w : ℤ) (d y : ℕ) : LRec w d y ≤ MPrime w.toNat d := by
  by_cases hw : 3 * (d : ℤ) < w
  · rw [LRec_eq_zero_of_gt d w y hw]
    exact zero_le_one.trans (one_le_MPrime w.toNat d)
  · have hle : w.toNat ≤ 3 * d := by omega
    by_cases hy : y ≤ d
    · exact (LRec_le_H d y w hy).trans (H_le_MPrime hy hle)
    · rw [LRec_eq_self_of_le d w y (by omega)]
      exact (LRec_le_H d d w (le_refl d)).trans (H_le_MPrime (le_refl d) hle)

/-! ## Section 4: `Lemma 41`, `Theorem 4`, `Corollary 5`, `Proposition 57`, and `Theorem 6` -/

private theorem H_le_three_mul_H_step {w d y : ℕ} (hd : 1 ≤ d) (hy2 : y + 2 ≤ d - 1)
    (hw : w ≤ 3 * (d - 1)) :
    H w d y ≤ 3 * H w (d - 1) (y + 2) := by
  have hb := base_order_props
  have hrat := base_ratio_ineqs
  have hA1 : A1 ≠ 0 := by linarith
  have hA2 : A2 ≠ 0 := by linarith
  have hA3 : A3 ≠ 0 := by linarith
  have hB1 : B1 ≠ 0 := by linarith
  have hB2 : B2 ≠ 0 := by linarith
  have hA1p : 0 < A1 := by linarith
  have hA2p : 0 < A2 := by linarith
  have hA3p : 0 < A3 := by linarith
  have hB1p : 0 < B1 := by linarith
  have hB2p : 0 < B2 := by linarith
  have hB3p : 0 < B3 := by linarith
  have hle3 : 0 ≤ (3 : ℝ) := by norm_num
  have h1 : ∀ (wz dz yz : ℤ), H1z wz dz yz ≤ 3 * H1z wz (dz - 1) (yz + 2) := fun wz dz yz => by
    unfold H1z
    have hr : 3 * (A1 ^ (yz + 2) * B1 ^ (dz - 1 - (yz + 2))) =
        (3 * A1 ^ 2) * (A1 ^ yz * B1 ^ (dz - yz - 3)) := by
      rw [show dz - 1 - (yz + 2) = dz - yz - 3 by ring,
        zpow_add₀ hA1, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]; ring
    have hl : A1 ^ yz * B1 ^ (dz - yz) =
        B1 ^ 3 * (A1 ^ yz * B1 ^ (dz - yz - 3)) := by
      have h3p : B1 ^ (3 : ℤ) = B1 ^ 3 := by norm_cast
      conv_lhs => rw [show dz - yz = (dz - yz - 3) + 3 by ring, zpow_add₀ hB1, h3p]
      ring
    rw [hr, hl]
    exact mul_le_mul_of_nonneg_right hrat.2.2.2.2.2.2.2.2.2.1.le (by positivity)
  have h2 : ∀ (wz dz yz : ℤ), H2z wz dz yz ≤ 3 * H2z wz (dz - 1) (yz + 2) := fun wz dz yz => by
    unfold H2z
    rw [show dz - 1 + (yz + 2) - wz = (dz + yz - wz) + 1 by ring,
      show wz - (dz - 1) = (wz - dz) + 1 by ring,
      show dz - 1 - (yz + 2) = (dz - yz) - 3 by ring]
    have hr : 3 * (A1 ^ (dz + yz - wz + 1) * A2 ^ (wz - dz + 1) * B1 ^ (dz - yz - 3)) =
        (3 * A1 * A2) * (A1 ^ (dz + yz - wz) * A2 ^ (wz - dz) * B1 ^ (dz - yz - 3)) := by
      rw [zpow_add₀ hA1, zpow_add₀ hA2, zpow_one, zpow_one]; ring
    have hl : A1 ^ (dz + yz - wz) * A2 ^ (wz - dz) * B1 ^ (dz - yz) =
        B1 ^ 3 * (A1 ^ (dz + yz - wz) * A2 ^ (wz - dz) * B1 ^ (dz - yz - 3)) := by
      have h3p : B1 ^ (3 : ℤ) = B1 ^ 3 := by norm_cast
      conv_lhs => rw [show dz - yz = (dz - yz - 3) + 3 by ring, zpow_add₀ hB1, h3p]
      ring
    rw [hr, hl]
    exact mul_le_mul_of_nonneg_right hrat.2.2.2.2.2.2.2.2.2.2.1.le (by positivity)
  have h3 : ∀ (wz dz yz : ℤ), H3z wz dz yz ≤ 3 * H3z wz (dz - 1) (yz + 2) := fun wz dz yz => by
    unfold H3z
    rw [show 2 * (dz - 1) - wz = (2 * dz - wz) - 2 by ring,
      show wz - (dz - 1) - (yz + 2) = (wz - dz - yz) - 1 by ring]
    have hr : 3 * (A2 ^ (yz + 2) * B1 ^ (2 * dz - wz - 2) * B2 ^ (wz - dz - yz - 1)) =
        (3 * A2 ^ 2) * (A2 ^ yz * B1 ^ (2 * dz - wz - 2) * B2 ^ (wz - dz - yz - 1)) := by
      rw [zpow_add₀ hA2, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]; ring
    have hl : A2 ^ yz * B1 ^ (2 * dz - wz) * B2 ^ (wz - dz - yz) =
        (B1 ^ 2 * B2) * (A2 ^ yz * B1 ^ (2 * dz - wz - 2) * B2 ^ (wz - dz - yz - 1)) := by
      have h2p : B1 ^ (2 : ℤ) = B1 ^ 2 := by norm_cast
      conv_lhs =>
        rw [show 2 * dz - wz = (2 * dz - wz - 2) + 2 by ring,
          show wz - dz - yz = (wz - dz - yz - 1) + 1 by ring, zpow_add₀ hB1, zpow_add₀ hB2,
          h2p, zpow_one]
      ring
    rw [hr, hl]
    exact mul_le_mul_of_nonneg_right hrat.2.2.2.2.2.2.2.2.2.2.2.1.le (by positivity)
  have h4 : ∀ (wz dz yz : ℤ), H4z wz dz yz ≤ 3 * H4z wz (dz - 1) (yz + 2) := fun wz dz yz => by
    unfold H4z
    rw [show 2 * (dz - 1) + (yz + 2) - wz = 2 * dz + yz - wz by ring,
      show wz - 2 * (dz - 1) = (wz - 2 * dz) + 2 by ring,
      show dz - 1 - (yz + 2) = (dz - yz) - 3 by ring]
    have hr : 3 * (A2 ^ (2 * dz + yz - wz) * A3 ^ (wz - 2 * dz + 2) * B2 ^ (dz - yz - 3)) =
        (3 * A3 ^ 2) * (A2 ^ (2 * dz + yz - wz) * A3 ^ (wz - 2 * dz) * B2 ^ (dz - yz - 3)) := by
      rw [zpow_add₀ hA3, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]; ring
    have hl : A2 ^ (2 * dz + yz - wz) * A3 ^ (wz - 2 * dz) * B2 ^ (dz - yz) =
        B2 ^ 3 * (A2 ^ (2 * dz + yz - wz) * A3 ^ (wz - 2 * dz) * B2 ^ (dz - yz - 3)) := by
      have h3p : B2 ^ (3 : ℤ) = B2 ^ 3 := by norm_cast
      conv_lhs => rw [show dz - yz = (dz - yz - 3) + 3 by ring, zpow_add₀ hB2, h3p]
      ring
    rw [hr, hl]
    exact mul_le_mul_of_nonneg_right hrat.2.2.2.2.2.2.2.2.2.2.2.2.1.le (by positivity)
  have h5 : ∀ (wz dz yz : ℤ), H5z wz dz yz ≤ 3 * H5z wz (dz - 1) (yz + 2) := fun wz dz yz => by
    unfold H5z
    rw [show 3 * (dz - 1) - wz = (3 * dz - wz) - 3 by ring,
      show wz - 2 * (dz - 1) - (yz + 2) = wz - 2 * dz - yz by ring]
    have hr : 3 * (A3 ^ (yz + 2) * B2 ^ (3 * dz - wz - 3) * B3 ^ (wz - 2 * dz - yz)) =
        (3 * A3 ^ 2) * (A3 ^ yz * B2 ^ (3 * dz - wz - 3) * B3 ^ (wz - 2 * dz - yz)) := by
      rw [zpow_add₀ hA3, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]; ring
    have hl : A3 ^ yz * B2 ^ (3 * dz - wz) * B3 ^ (wz - 2 * dz - yz) =
        B2 ^ 3 * (A3 ^ yz * B2 ^ (3 * dz - wz - 3) * B3 ^ (wz - 2 * dz - yz)) := by
      have h3p : B2 ^ (3 : ℤ) = B2 ^ 3 := by norm_cast
      conv_lhs => rw [show 3 * dz - wz = (3 * dz - wz - 3) + 3 by ring, zpow_add₀ hB2, h3p]
      ring
    rw [hr, hl]
    exact mul_le_mul_of_nonneg_right hrat.2.2.2.2.2.2.2.2.2.2.2.2.1.le (by positivity)
  rw [H_eq_min_zpow (by omega : y ≤ d) (by omega), H_eq_min_zpow hy2 hw]
  have hcast : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := Int.ofNat_sub hd
  rw [hcast, Nat.cast_add, Nat.cast_ofNat]
  have hmin : 3 * min (H1z w (d - 1) (y + 2)) (min (H2z w (d - 1) (y + 2))
      (min (H3z w (d - 1) (y + 2)) (min (H4z w (d - 1) (y + 2)) (H5z w (d - 1) (y + 2))))) =
      min (3 * H1z w (d - 1) (y + 2)) (min (3 * H2z w (d - 1) (y + 2))
        (min (3 * H3z w (d - 1) (y + 2))
          (min (3 * H4z w (d - 1) (y + 2)) (3 * H5z w (d - 1) (y + 2))))) := by
    simp only [mul_min_of_nonneg _ _ hle3]
  rw [hmin]
  exact min_le_min (h1 w d y) (min_le_min (h2 w d y) (min_le_min (h3 w d y)
    (min_le_min (h4 w d y) (h5 w d y))))

/-- **`Lemma 41` (Case `3m ≥ t`):** `(3 : ℝ) ^ m * MPrime (3 * t - n) (t - m) ≤
(3 : ℝ) ^ (t / 3) * MPrime (3 * t - n) (t - t / 3)` whenever `t ≤ 3 * m` and `3 * m ≤ n`. -/
theorem lemma41_m_ge_t_div_3 {n t m : ℕ} (h3m : t ≤ 3 * m) (hmn : 3 * m ≤ n) (hmt : m ≤ t) :
    (3 : ℝ) ^ m * MPrime (3 * t - n) (t - m) ≤
      (3 : ℝ) ^ (t / 3) * MPrime (3 * t - n) (t - t / 3) := by
  let q := t / 3
  have hqm : q ≤ m := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hqm
  subst hk
  have hloop : ∀ j : ℕ, j ≤ k →
      (3 : ℝ) ^ j * MPrime (3 * t - n) (t - (q + j)) ≤ MPrime (3 * t - n) (t - q) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hjk
        have hstep := three_mul_MPrime_pred_le (w := 3 * t - n) (d := t - (q + j))
          (by omega) (by omega)
        have hsub : t - (q + j) - 1 = t - (q + (j + 1)) := by omega
        rw [hsub] at hstep
        calc (3 : ℝ) ^ (j + 1) * MPrime (3 * t - n) (t - (q + (j + 1)))
            = (3 : ℝ) ^ j * (3 * MPrime (3 * t - n) (t - (q + (j + 1)))) := by
              rw [pow_succ]; ring
          _ ≤ (3 : ℝ) ^ j * MPrime (3 * t - n) (t - (q + j)) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ ≤ MPrime (3 * t - n) (t - q) := ih (by omega)
  have hk_bound := hloop k (le_refl _)
  calc (3 : ℝ) ^ (q + k) * MPrime (3 * t - n) (t - (q + k))
      = (3 : ℝ) ^ q * ((3 : ℝ) ^ k * MPrime (3 * t - n) (t - (q + k))) := by
        rw [pow_add]; ring
    _ ≤ (3 : ℝ) ^ q * MPrime (3 * t - n) (t - q) :=
        mul_le_mul_of_nonneg_left hk_bound (by positivity)

/-- **`Lemma 41` (Case `3m < t`):** `(3 : ℝ) ^ m * H (3 * t - n) (t - m) (2 * m) ≤
(3 : ℝ) ^ (t / 3) * MPrime (3 * t - n) (t - t / 3)` whenever `3 * m < t` and `t ≤ n`. -/
theorem lemma41_m_lt_t_div_3 {n t m : ℕ} (h3m : 3 * m < t) (htn : t ≤ n) :
    (3 : ℝ) ^ m * H (3 * t - n) (t - m) (2 * m) ≤
      (3 : ℝ) ^ (t / 3) * MPrime (3 * t - n) (t - t / 3) := by
  let q := t / 3
  have hmq : m ≤ q := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hmq
  have hloop : ∀ j : ℕ, j ≤ k →
      (3 : ℝ) ^ m * H (3 * t - n) (t - m) (2 * m) ≤
        (3 : ℝ) ^ (m + j) * H (3 * t - n) (t - (m + j)) (2 * (m + j)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hjk
        have hmjq : m + j + 1 ≤ q := by omega
        have hstep := H_le_three_mul_H_step (w := 3 * t - n) (d := t - (m + j)) (y := 2 * (m + j))
          (by omega) (by omega) (by omega)
        have hd1 : t - (m + j) - 1 = t - (m + (j + 1)) := by omega
        have hy1 : 2 * (m + j) + 2 = 2 * (m + (j + 1)) := by ring
        rw [hd1, hy1] at hstep
        calc (3 : ℝ) ^ m * H (3 * t - n) (t - m) (2 * m)
            ≤ (3 : ℝ) ^ (m + j) * H (3 * t - n) (t - (m + j)) (2 * (m + j)) := ih (by omega)
          _ ≤ (3 : ℝ) ^ (m + j) * (3 * H (3 * t - n) (t - (m + (j + 1))) (2 * (m + (j + 1)))) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (3 : ℝ) ^ (m + (j + 1)) * H (3 * t - n) (t - (m + (j + 1))) (2 * (m + (j + 1))) := by
              rw [show m + (j + 1) = (m + j) + 1 by ring, pow_succ]; ring
  have hk_bound := hloop k (le_refl k)
  rw [← hk] at hk_bound
  have hfinal := H_le_MPrime (w := 3 * t - n) (d := t - q) (y := 2 * q) (by omega) (by omega)
  exact hk_bound.trans (mul_le_mul_of_nonneg_left hfinal (by positivity))

private theorem thm4_numerical_bases :
    A1 < (1164 / 1000 : ℝ) ^ 2 * (19023 / 10000 : ℝ) ∧
    (3 : ℝ) < (1164 / 1000 : ℝ) ^ 3 * (19023 / 10000 : ℝ) ∧
    A1 / A2 < (11962 / 10000 : ℝ) ∧
    (3 : ℝ) * A2 ^ 7 / A1 ^ 5 < (17851 / 10000 : ℝ) ^ 3 ∧
    A2 ^ 2 / A1 ≤ 2 * (17851 / 10000 : ℝ) ∧
    (A2 ^ 2 / A1) ^ 2 ≤ 2 * (17851 / 10000 : ℝ) ^ 2 ∧
    3 * A1 * A2 < (15982 / 10000 : ℝ) ^ 6 ∧
    A1 * A2 ≤ 3 * (15982 / 10000 : ℝ) ^ 2 ∧
    (A1 * A2) ^ 2 ≤ 5 * (15982 / 10000 : ℝ) ^ 4 ∧
    (3 : ℝ) < (15982 / 10000 : ℝ) ^ 3 := by
  obtain ⟨hlam_pos, _, hsq, hlo, hhi⟩ := lamVal_props
  have hA1p : 0 < A1 := by unfold A1; linarith
  have hA2p : 0 < A2 := by unfold A2; linarith
  have hlam3 : lamVal ^ 3 = lamVal / 3 := by rw [pow_succ, hsq]; ring
  have hlam4 : lamVal ^ 4 = 1 / 9 := by
    calc lamVal ^ 4 = lamVal ^ 3 * lamVal := pow_succ lamVal 3
      _ = (lamVal / 3) * lamVal := by rw [hlam3]
      _ = lamVal ^ 2 / 3 := by ring
      _ = 1 / 9 := by rw [hsq]; norm_num
  have hlam5 : lamVal ^ 5 = lamVal / 9 := by rw [pow_succ, hlam4]; ring
  have hlam6 : lamVal ^ 6 = 1 / 27 := by
    calc lamVal ^ 6 = lamVal ^ 5 * lamVal := pow_succ lamVal 5
      _ = (lamVal / 9) * lamVal := by rw [hlam5]
      _ = lamVal ^ 2 / 9 := by ring
      _ = 1 / 27 := by rw [hsq]; norm_num
  have hlam7 : lamVal ^ 7 = lamVal / 27 := by rw [pow_succ, hlam6]; ring
  refine ⟨?_, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · unfold A1; linarith
  · rw [div_lt_iff₀ hA2p]; unfold A1 A2; linarith
  · rw [div_lt_iff₀ (pow_pos hA1p 5)]
    unfold A1 A2
    have hpoly : (3 : ℝ) * (1 + 2 * lamVal) ^ 7 <
        (17851 / 10000 : ℝ) ^ 3 * (2 + lamVal) ^ 5 := by
      have hL : (3 : ℝ) * (1 + 2 * lamVal) ^ 7 =
          (3 : ℝ) * (1 + 14 * lamVal + 84 * lamVal ^ 2 + 280 * lamVal ^ 3 +
            560 * lamVal ^ 4 + 672 * lamVal ^ 5 + 448 * lamVal ^ 6 + 128 * lamVal ^ 7) := by ring
      have hR : (2 + lamVal) ^ 5 =
          32 + 80 * lamVal + 80 * lamVal ^ 2 + 40 * lamVal ^ 3 +
            10 * lamVal ^ 4 + lamVal ^ 5 := by ring
      rw [hL, hR, hsq, hlam3, hlam4, hlam5, hlam6, hlam7]
      linarith
    exact hpoly
  · rw [div_le_iff₀ hA1p]; unfold A1 A2; rw [sq]; nlinarith [hsq]
  · rw [div_pow, div_le_iff₀ (pow_pos hA1p 2)]
    unfold A1 A2
    have hL : (1 + 2 * lamVal) ^ 4 =
        1 + 8 * lamVal + 24 * lamVal ^ 2 + 32 * lamVal ^ 3 + 16 * lamVal ^ 4 := by ring
    have hR : (2 + lamVal) ^ 2 = 4 + 4 * lamVal + lamVal ^ 2 := by ring
    rw [show ((1 + 2 * lamVal) ^ 2) ^ 2 = (1 + 2 * lamVal) ^ 4 by ring, hL, hR, hsq, hlam3, hlam4]
    linarith
  · unfold A1 A2
    have hmul : 3 * (2 + lamVal) * (1 + 2 * lamVal) = 6 + 15 * lamVal + 6 * lamVal ^ 2 := by ring
    rw [hmul, hsq]; linarith
  · unfold A1 A2
    have hmul : (2 + lamVal) * (1 + 2 * lamVal) = 2 + 5 * lamVal + 2 * lamVal ^ 2 := by ring
    rw [hmul, hsq]; linarith
  · unfold A1 A2
    have hmul : ((2 + lamVal) * (1 + 2 * lamVal)) ^ 2 =
        4 + 20 * lamVal + 33 * lamVal ^ 2 + 20 * lamVal ^ 3 + 4 * lamVal ^ 4 := by ring
    rw [hmul, hsq, hlam3, hlam4]; linarith

/-- **`Theorem 4` Case 1 numerical bound:** for `3 * t ≤ n`, `(3 : ℝ) ^ t` satisfies Case 1,
Case 2, and `Enum(3, n / 2)` bounds. -/
theorem thm4_case1_bound {n t : ℕ} (h3t : 3 * t ≤ n) :
    (3 : ℝ) ^ t ≤ (1164 / 1000 : ℝ) ^ n * (19023 / 10000 : ℝ) ^ t ∧
    (3 : ℝ) ^ t ≤ (15982 / 10000 : ℝ) ^ n := by
  have hb := thm4_numerical_bases
  have hn : n = 3 * t + (n - 3 * t) := by omega
  refine ⟨?_, ?_⟩
  · conv_rhs => rw [hn, pow_add, pow_mul]
    calc (3 : ℝ) ^ t ≤ ((1164 / 1000 : ℝ) ^ 3 * (19023 / 10000 : ℝ)) ^ t :=
          pow_le_pow_left₀ (by norm_num) hb.2.1.le t
      _ = ((1164 / 1000 : ℝ) ^ 3) ^ t * (19023 / 10000 : ℝ) ^ t := by rw [mul_pow]
      _ ≤ ((1164 / 1000 : ℝ) ^ 3) ^ t * (1164 / 1000 : ℝ) ^ (n - 3 * t) *
            (19023 / 10000 : ℝ) ^ t := by
          have h1 : (1 : ℝ) ≤ (1164 / 1000 : ℝ) ^ (n - 3 * t) := one_le_pow₀ (by norm_num)
          calc ((1164 / 1000 : ℝ) ^ 3) ^ t * (19023 / 10000 : ℝ) ^ t
              = ((1164 / 1000 : ℝ) ^ 3) ^ t * 1 * (19023 / 10000 : ℝ) ^ t := by ring
            _ ≤ ((1164 / 1000 : ℝ) ^ 3) ^ t * (1164 / 1000 : ℝ) ^ (n - 3 * t) *
                  (19023 / 10000 : ℝ) ^ t :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      _ = (((1164 / 1000 : ℝ) ^ 3) ^ t * (1164 / 1000 : ℝ) ^ (n - 3 * t)) *
            (19023 / 10000 : ℝ) ^ t := by ring
  · conv_rhs => rw [hn, pow_add, pow_mul]
    have h1 : (3 : ℝ) ^ t ≤ ((15982 / 10000 : ℝ) ^ 3) ^ t :=
      pow_le_pow_left₀ (by norm_num) hb.2.2.2.2.2.2.2.2.2.le t
    have h2 : (1 : ℝ) ≤ (15982 / 10000 : ℝ) ^ (n - 3 * t) := one_le_pow₀ (by norm_num)
    exact h1.trans (le_mul_of_one_le_right (by positivity) h2)

/-- **`Theorem 4` Case 2 numerical bound:** `(3 : ℝ) ^ (t / 3) * MPrime (3 * t - n) (t - t / 3) ≤
(1164 / 1000 : ℝ) ^ n * (19023 / 10000 : ℝ) ^ t` when `2 * t ≤ n < 3 * t` and `7 * t ≤ 3 * n`. -/
theorem thm4_case2_bound {n t : ℕ} (h2t : 2 * t ≤ n) (h3t : n < 3 * t) (h7t : 7 * t ≤ 3 * n) :
    (3 : ℝ) ^ (t / 3) * MPrime (3 * t - n) (t - t / 3) ≤
      (1164 / 1000 : ℝ) ^ n * (19023 / 10000 : ℝ) ^ t := by
  let q := t / 3
  have hw_le_d : 3 * t - n ≤ t - q := by omega
  have hM : MPrime (3 * t - n) (t - q) = A1 ^ (3 * t - n) * (3 : ℝ) ^ (t - q - (3 * t - n)) := by
    unfold MPrime; rw [if_t hw_le_d]
  have hb := thm4_numerical_bases
  have hA1 : 0 ≤ A1 := by linarith [base_order_props]
  let u := 3 * t - n
  let v := n - 2 * t
  have hn_eq : n = 2 * u + 3 * v := by omega
  have ht_eq : t = u + v := by omega
  have hexp : q + (t - q - (3 * t - n)) = v := by omega
  calc (3 : ℝ) ^ q * MPrime (3 * t - n) (t - q)
      = A1 ^ u * (3 : ℝ) ^ (q + (t - q - (3 * t - n))) := by
        rw [hM]; rw [pow_add]; ring
    _ = A1 ^ u * (3 : ℝ) ^ v := by rw [hexp]
    _ ≤ ((1164 / 1000 : ℝ) ^ 2 * (19023 / 10000 : ℝ)) ^ u *
          ((1164 / 1000 : ℝ) ^ 3 * (19023 / 10000 : ℝ)) ^ v := by
        exact mul_le_mul (pow_le_pow_left₀ hA1 hb.1.le u)
          (pow_le_pow_left₀ (by norm_num) hb.2.1.le v) (by positivity) (by positivity)
    _ = (1164 / 1000 : ℝ) ^ (2 * u + 3 * v) * (19023 / 10000 : ℝ) ^ (u + v) := by
        simp only [mul_pow, pow_add, pow_mul]; ring
    _ = (1164 / 1000 : ℝ) ^ n * (19023 / 10000 : ℝ) ^ t := by rw [← hn_eq, ← ht_eq]

private theorem case3_exact_formula_le {n t : ℕ} (h2t : 2 * t ≤ n) (h3t : n < 3 * t) :
    let q := t / 3
    let r := t % 3
    (3 : ℝ) ^ q * MPrime (3 * t - n) (t - q) ≤
      (A1 / A2) ^ n * ((3 * A2 ^ 7) / A1 ^ 5) ^ q * (A2 ^ 2 / A1) ^ r := by
  intro q r
  have hbo := base_order_props
  have hrat := base_ratio_ineqs
  have hA1p : 0 < A1 := by linarith
  have hA2p : 0 < A2 := by linarith
  have hA1 : A1 ≠ 0 := hA1p.ne'
  have hA2 : A2 ≠ 0 := hA2p.ne'
  have h_w_le_2d : 3 * t - n ≤ 2 * (t - q) := by omega
  have ht_decomp : t = 3 * q + r := by omega
  have hexp_ident : (A1 / A2) ^ (n : ℤ) * ((3 * A2 ^ 7) / A1 ^ 5) ^ (q : ℤ) *
      (A2 ^ 2 / A1) ^ (r : ℤ) =
      (3 : ℝ) ^ (q : ℤ) * A2 ^ ((2 * (t : ℤ) + (q : ℤ) - (n : ℤ))) *
        A1 ^ (((n : ℤ) - (t : ℤ) - 2 * (q : ℤ))) := by
    rw [div_zpow, div_zpow, div_zpow, mul_zpow]
    have ha1 : A1 ^ (n : ℤ) * (A1 ^ (5 * (q : ℤ)))⁻¹ * (A1 ^ (r : ℤ))⁻¹ =
        A1 ^ ((n : ℤ) - (t : ℤ) - 2 * (q : ℤ)) := by
      rw [← zpow_neg, ← zpow_neg, ← zpow_add₀ hA1, ← zpow_add₀ hA1]
      congr 1; omega
    have ha2 : (A2 ^ (n : ℤ))⁻¹ * A2 ^ (7 * (q : ℤ)) * A2 ^ (2 * (r : ℤ)) =
        A2 ^ (2 * (t : ℤ) + (q : ℤ) - (n : ℤ)) := by
      rw [← zpow_neg, ← zpow_add₀ hA2, ← zpow_add₀ hA2]
      congr 1; omega
    have hpow7 : ((A2 ^ 7) ^ (q : ℤ)) = A2 ^ (7 * (q : ℤ)) := by
      rw [← zpow_natCast A2 7, ← zpow_mul, Nat.cast_ofNat]
    have hpow5 : ((A1 ^ 5) ^ (q : ℤ)) = A1 ^ (5 * (q : ℤ)) := by
      rw [← zpow_natCast A1 5, ← zpow_mul, Nat.cast_ofNat]
    have hpow2 : ((A2 ^ 2) ^ (r : ℤ)) = A2 ^ (2 * (r : ℤ)) := by
      rw [← zpow_natCast A2 2, ← zpow_mul, Nat.cast_ofNat]
    rw [hpow7, hpow5, hpow2]
    calc (A1 ^ (n : ℤ) / A2 ^ (n : ℤ)) * ((3 ^ (q : ℤ) * A2 ^ (7 * (q : ℤ))) / A1 ^ (5 * (q : ℤ))) *
          (A2 ^ (2 * (r : ℤ)) / A1 ^ (r : ℤ))
        = (3 : ℝ) ^ (q : ℤ) *
            ((A2 ^ (n : ℤ))⁻¹ * A2 ^ (7 * (q : ℤ)) * A2 ^ (2 * (r : ℤ))) *
            (A1 ^ (n : ℤ) * (A1 ^ (5 * (q : ℤ)))⁻¹ * (A1 ^ (r : ℤ))⁻¹) := by ring
      _ = _ := by rw [ha1, ha2]
  have hcast_rhs : (A1 / A2) ^ n * ((3 * A2 ^ 7) / A1 ^ 5) ^ q * (A2 ^ 2 / A1) ^ r =
      (A1 / A2) ^ (n : ℤ) * ((3 * A2 ^ 7) / A1 ^ 5) ^ (q : ℤ) * (A2 ^ 2 / A1) ^ (r : ℤ) := by
    simp only [zpow_natCast]
  rw [hcast_rhs, hexp_ident]
  unfold MPrime
  by_cases h1 : 3 * t - n ≤ t - q
  · rw [if_t h1]
    have hl : (3 : ℝ) ^ q * (A1 ^ (3 * t - n) * (3 : ℝ) ^ (t - q - (3 * t - n))) =
        (3 : ℝ) ^ (q : ℤ) * (A1 ^ ((3 * (t : ℤ) - (n : ℤ))) *
          (3 : ℝ) ^ ((t : ℤ) - (q : ℤ) - (3 * (t : ℤ) - (n : ℤ)))) := by
      rw [← zpow_natCast (3 : ℝ), ← zpow_natCast A1, ← zpow_natCast (3 : ℝ)]
      simp only [Int.ofNat_sub h1, Int.ofNat_sub (by omega : n ≤ 3 * t),
        Int.ofNat_sub (by omega : q ≤ t), Nat.cast_mul, Nat.cast_ofNat]
    have hrel : (3 : ℝ) ^ (q : ℤ) * (A1 ^ (3 * (t : ℤ) - (n : ℤ)) *
          (3 : ℝ) ^ ((t : ℤ) - (q : ℤ) - (3 * (t : ℤ) - (n : ℤ)))) =
        ((3 * A2) / (A1 * A1)) ^ ((t : ℤ) - (q : ℤ) - (3 * (t : ℤ) - (n : ℤ))) *
          ((3 : ℝ) ^ (q : ℤ) * A2 ^ (2 * (t : ℤ) + (q : ℤ) - (n : ℤ)) *
            A1 ^ ((n : ℤ) - (t : ℤ) - 2 * (q : ℤ))) := by
      rw [div_zpow, mul_zpow, mul_zpow]
      set k : ℤ := (t : ℤ) - (q : ℤ) - (3 * (t : ℤ) - (n : ℤ))
      have ha1 : A1 ^ ((n : ℤ) - (t : ℤ) - 2 * (q : ℤ)) * (A1 ^ k * A1 ^ k)⁻¹ =
          A1 ^ (3 * (t : ℤ) - (n : ℤ)) := by
        rw [← zpow_add₀ hA1, ← zpow_neg, ← zpow_add₀ hA1]; congr 1; simp only [k]; ring
      have ha2 : A2 ^ (2 * (t : ℤ) + (q : ℤ) - (n : ℤ)) * A2 ^ k = 1 := by
        rw [← zpow_add₀ hA2, show 2 * (t : ℤ) + (q : ℤ) - (n : ℤ) + k = 0 by simp only [k]; ring,
          zpow_zero]
      calc (3 : ℝ) ^ (q : ℤ) * (A1 ^ (3 * (t : ℤ) - (n : ℤ)) * (3 : ℝ) ^ k)
          = (3 : ℝ) ^ (q : ℤ) * (3 : ℝ) ^ k *
              (A2 ^ (2 * (t : ℤ) + (q : ℤ) - (n : ℤ)) * A2 ^ k) *
              (A1 ^ ((n : ℤ) - (t : ℤ) - 2 * (q : ℤ)) * (A1 ^ k * A1 ^ k)⁻¹) := by
              rw [ha1, ha2]; ring
        _ = _ := by ring
    rw [hl, hrel]
    have hpos_r : 0 ≤ (3 * A2) / (A1 * A1) := by positivity
    have hle1_r : (3 * A2) / (A1 * A1) ≤ 1 :=
      (div_le_one (mul_pos hA1p hA1p)).mpr hrat.2.2.2.2.2.2.1.le
    exact mul_le_of_le_one_left (by positivity)
      (zpow_le_one_of_nonneg hpos_r hle1_r (by omega))
  · rw [if_f h1, if_t h_w_le_2d]
    rw [← zpow_natCast (3 : ℝ), ← zpow_natCast A2, ← zpow_natCast A1]
    have hmul : (3 : ℝ) ^ (q : ℤ) *
        (A2 ^ ((3 * t - n - (t - q) : ℕ) : ℤ) * A1 ^ ((2 * (t - q) - (3 * t - n) : ℕ) : ℤ)) =
        (3 : ℝ) ^ (q : ℤ) * A2 ^ (2 * (t : ℤ) + (q : ℤ) - (n : ℤ)) *
          A1 ^ ((n : ℤ) - (t : ℤ) - 2 * (q : ℤ)) := by
      have hs_a : ((3 * t - n - (t - q) : ℕ) : ℤ) = 2 * (t : ℤ) + (q : ℤ) - (n : ℤ) := by
        simp only [Int.ofNat_sub (by omega : t - q ≤ 3 * t - n),
          Int.ofNat_sub (by omega : n ≤ 3 * t), Int.ofNat_sub (by omega : q ≤ t),
          Nat.cast_mul, Nat.cast_ofNat]; ring
      have hs_b : ((2 * (t - q) - (3 * t - n) : ℕ) : ℤ) = (n : ℤ) - (t : ℤ) - 2 * (q : ℤ) := by
        simp only [Int.ofNat_sub (by omega : 3 * t - n ≤ 2 * (t - q)),
          Int.ofNat_sub (by omega : n ≤ 3 * t), Int.ofNat_sub (by omega : q ≤ t),
          Nat.cast_mul, Nat.cast_ofNat]; ring
      rw [hs_a, hs_b, ← mul_assoc]
    exact le_of_eq hmul

/-- **`Theorem 4` Case 3 numerical bound:** `(3 : ℝ) ^ (t / 3) * MPrime (3 * t - n) (t - t / 3) ≤
2 * (11962 / 10000 : ℝ) ^ n * (17851 / 10000 : ℝ) ^ t` when `2 * t ≤ n < 3 * t`. -/
theorem thm4_case3_bound {n t : ℕ} (h2t : 2 * t ≤ n) (h3t : n < 3 * t) :
    (3 : ℝ) ^ (t / 3) * MPrime (3 * t - n) (t - t / 3) ≤
      2 * (11962 / 10000 : ℝ) ^ n * (17851 / 10000 : ℝ) ^ t := by
  have hb := thm4_numerical_bases
  have hstep := case3_exact_formula_le h2t h3t
  dsimp only at hstep
  set q := t / 3
  set r := t % 3
  have htr : t = 3 * q + r := by omega
  have hr3 : r < 3 := Nat.mod_lt t (by norm_num)
  have hbo := base_order_props
  have hA1p : 0 < A1 := by linarith
  have hA2p : 0 < A2 := by linarith
  have h1 : (A1 / A2) ^ n ≤ (11962 / 10000 : ℝ) ^ n :=
    pow_le_pow_left₀ (by positivity) hb.2.2.1.le n
  have h2 : ((3 * A2 ^ 7) / A1 ^ 5) ^ q ≤ ((17851 / 10000 : ℝ) ^ 3) ^ q :=
    pow_le_pow_left₀ (by positivity) hb.2.2.2.1.le q
  have h3 : (A2 ^ 2 / A1) ^ r ≤ 2 * (17851 / 10000 : ℝ) ^ r := by
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hr | hr | hr <;> rw [hr]
    · norm_num
    · simpa using hb.2.2.2.2.1
    · simpa using hb.2.2.2.2.2.1
  calc (3 : ℝ) ^ q * MPrime (3 * t - n) (t - q)
      ≤ (A1 / A2) ^ n * ((3 * A2 ^ 7) / A1 ^ 5) ^ q * (A2 ^ 2 / A1) ^ r := hstep
    _ ≤ (11962 / 10000 : ℝ) ^ n * ((17851 / 10000 : ℝ) ^ 3) ^ q *
          (2 * (17851 / 10000 : ℝ) ^ r) := by
        refine mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
          (by positivity) (by positivity)
    _ = 2 * (11962 / 10000 : ℝ) ^ n * (17851 / 10000 : ℝ) ^ t := by
        conv_rhs => rw [htr, pow_add, pow_mul]
        ring

/-- **`Theorem 4` `Enum(3, t)` uniform `1.5982^n * (n + 1)` bound** for all `2 * t ≤ n`. -/
theorem thm4_half_bound {n t : ℕ} (h2t : 2 * t ≤ n) (h3t : n < 3 * t) :
    (3 : ℝ) ^ (t / 3) * MPrime (3 * t - n) (t - t / 3) ≤
      (15982 / 10000 : ℝ) ^ n * ((n : ℝ) + 1) := by
  have hb := thm4_numerical_bases
  have hbo := base_order_props
  have hA1p : 0 < A1 := by linarith
  have hA2p : 0 < A2 := by linarith
  have hA1 : A1 ≠ 0 := hA1p.ne'
  have hA2 : A2 ≠ 0 := hA2p.ne'
  have hstep := case3_exact_formula_le h2t h3t
  dsimp only at hstep
  set q := t / 3
  set r := t % 3
  have hr3 : r < 3 := Nat.mod_lt t (by norm_num)
  have htr : t = 3 * q + r := by omega
  let u := n - 2 * t
  have hn_eq : n = u + 6 * q + 2 * r := by omega
  have hrew : (A1 / A2) ^ n * ((3 * A2 ^ 7) / A1 ^ 5) ^ q * (A2 ^ 2 / A1) ^ r =
      (A1 / A2) ^ u * (3 * A1 * A2) ^ q * A1 ^ r := by
    have hn' : n = u + 6 * q + 2 * r := hn_eq
    rw [hn', pow_add, pow_add, pow_mul ((A1 / A2)) 6 q, pow_mul ((A1 / A2)) 2 r]
    have h6 : (A1 / A2) ^ 6 * ((3 * A2 ^ 7) / A1 ^ 5) = 3 * A1 * A2 := by
      field_simp [hA1, hA2]
    have h2 : (A1 / A2) ^ 2 * (A2 ^ 2 / A1) = A1 := by
      field_simp [hA1, hA2]
    calc (A1 / A2) ^ u * ((A1 / A2) ^ 6) ^ q * ((A1 / A2) ^ 2) ^ r *
          ((3 * A2 ^ 7) / A1 ^ 5) ^ q * (A2 ^ 2 / A1) ^ r
        = (A1 / A2) ^ u * (((A1 / A2) ^ 6 * ((3 * A2 ^ 7) / A1 ^ 5)) ^ q) *
            (((A1 / A2) ^ 2 * (A2 ^ 2 / A1)) ^ r) := by
          simp only [mul_pow]; ring
      _ = _ := by rw [h6, h2]
  have h1 : (A1 / A2) ^ u ≤ (15982 / 10000 : ℝ) ^ u := by
    refine pow_le_pow_left₀ (by positivity) ?_ u
    exact le_trans hb.2.2.1.le (by norm_num)
  have h2 : (3 * A1 * A2) ^ q ≤ ((15982 / 10000 : ℝ) ^ 6) ^ q :=
    pow_le_pow_left₀ (by positivity) hb.2.2.2.2.2.2.1.le q
  have h3 : A1 ^ r ≤ ((15982 / 10000 : ℝ) ^ 2) ^ r * ((n : ℝ) + 1) := by
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hr | hr | hr <;> rw [hr]
    · simp only [pow_zero, one_mul]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · have hn2 : (3 : ℝ) ≤ (n : ℝ) + 1 := by
        have : 2 ≤ n := by omega
        exact_mod_cast (by omega : 3 ≤ n + 1)
      have hm1 : A1 ≤ A1 * A2 := le_mul_of_one_le_right hA1p.le (by linarith : 1 ≤ A2)
      have hm : A1 * A2 ≤ (15982 / 10000 : ℝ) ^ 2 * 3 := by
        linarith [hb.2.2.2.2.2.2.2.1]
      simp only [pow_one]
      exact hm1.trans (hm.trans (mul_le_mul_of_nonneg_left hn2 (by positivity)))
    · have hn4 : (5 : ℝ) ≤ (n : ℝ) + 1 := by
        have : 4 ≤ n := by omega
        exact_mod_cast (by omega : 5 ≤ n + 1)
      have hm1 : A1 ^ 2 ≤ (A1 * A2) ^ 2 :=
        pow_le_pow_left₀ hA1p.le (le_mul_of_one_le_right hA1p.le (by linarith : 1 ≤ A2)) 2
      have hm : (A1 * A2) ^ 2 ≤ ((15982 / 10000 : ℝ) ^ 2) ^ 2 * 5 := by
        linarith [hb.2.2.2.2.2.2.2.2.1]
      exact hm1.trans (hm.trans (mul_le_mul_of_nonneg_left hn4 (by positivity)))
  calc (3 : ℝ) ^ q * MPrime (3 * t - n) (t - q)
      ≤ (A1 / A2) ^ u * (3 * A1 * A2) ^ q * A1 ^ r := by rwa [← hrew]
    _ ≤ (15982 / 10000 : ℝ) ^ u * ((15982 / 10000 : ℝ) ^ 6) ^ q *
          (((15982 / 10000 : ℝ) ^ 2) ^ r * ((n : ℝ) + 1)) := by
        refine mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
          (by positivity) (by positivity)
    _ = (15982 / 10000 : ℝ) ^ n * ((n : ℝ) + 1) := by
        conv_rhs => congr; rw [hn_eq, pow_add, pow_add, pow_mul _ 6 q, pow_mul _ 2 r]
        ring

/-- **`Corollary 5` arithmetic step (`[P2-GPPST24-THM4-TRUNC]`):**
`(1251 / 1000) ^ n / (4 * (n + 1)^2) ≤ 2^n / ((n + 1) * ((15982 / 10000)^n * (n + 1)))`. -/
theorem cor5_arith_step (n : ℕ) :
    (1251 / 1000 : ℝ) ^ n / (4 * ((n : ℝ) + 1) ^ 2) ≤
      (2 : ℝ) ^ n / (((n : ℝ) + 1) * ((15982 / 10000 : ℝ) ^ n * ((n : ℝ) + 1))) := by
  have hprod : (1251 / 1000 : ℝ) * (15982 / 10000 : ℝ) ≤ 2 := by norm_num
  have hp : (1251 / 1000 : ℝ) ^ n * (15982 / 10000 : ℝ) ^ n ≤ (2 : ℝ) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) hprod n
  have hden1 : (0 : ℝ) < 4 * ((n : ℝ) + 1) ^ 2 := by positivity
  have hden2 : (0 : ℝ) < ((n : ℝ) + 1) * ((15982 / 10000 : ℝ) ^ n * ((n : ℝ) + 1)) := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hn : 1 ≤ ((n : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  calc (1251 / 1000 : ℝ) ^ n * (((n : ℝ) + 1) * ((15982 / 10000 : ℝ) ^ n * ((n : ℝ) + 1)))
      = ((1251 / 1000 : ℝ) ^ n * (15982 / 10000 : ℝ) ^ n) * ((n : ℝ) + 1) ^ 2 := by ring
    _ ≤ (2 : ℝ) ^ n * ((n : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ (2 : ℝ) ^ n * (4 * ((n : ℝ) + 1) ^ 2) := by
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]

/-- Binary entropy `H₂(x) = -x log₂(x) - (1 - x) log₂(1 - x)` (repaired `-` sign, `Prop 57`). -/
noncomputable def binEntropy (x : ℝ) : ℝ :=
  -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)

/-- **`Proposition 57` (`[P2-GPPST24-PROOF-TYPOS]`):** For `0 < k` and `2 * k ≤ n`,
`∑_{i ≤ k} choose n i ≤ 2 ^ (n * binEntropy (k / n))`. -/
theorem prop57_binEntropy_bound {n k : ℕ} (hk0 : 0 < k) (hk2 : 2 * k ≤ n) :
    (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ)) ≤
      (2 : ℝ) ^ ((n : ℝ) * binEntropy ((k : ℝ) / (n : ℝ))) := by
  have hn0 : 0 < n := by omega
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  let x : ℝ := (k : ℝ) / (n : ℝ)
  have hx0 : 0 < x := div_pos (Nat.cast_pos.mpr hk0) hnr
  have hx_half : x ≤ 1 / 2 := by
    unfold x
    rw [div_le_div_iff₀ hnr (by norm_num)]
    exact_mod_cast (by omega : k * 2 ≤ 1 * n)
  have h1x : x ≤ 1 - x := by linarith
  have h1x_pos : 0 < 1 - x := by linarith
  have hk_le_n : k ≤ n := by omega
  have hterm : ∀ i ∈ Finset.range (k + 1),
      x ^ k * (1 - x) ^ (n - k) ≤ x ^ i * (1 - x) ^ (n - i) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hin : i ≤ n := hik.trans hk_le_n
    calc x ^ k * (1 - x) ^ (n - k)
        = x ^ i * x ^ (k - i) * (1 - x) ^ (n - k) := by
          rw [← pow_add, Nat.add_sub_cancel' hik]
      _ ≤ x ^ i * (1 - x) ^ (k - i) * (1 - x) ^ (n - k) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le h1x _) (by positivity)
      _ = x ^ i * (1 - x) ^ (n - i) := by
          rw [mul_assoc, ← pow_add, show k - i + (n - k) = n - i by omega]
  have hbinom : (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) * (x ^ i * (1 - x) ^ (n - i))) ≤ 1 := by
    calc ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) * (x ^ i * (1 - x) ^ (n - i))
        ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (x ^ i * (1 - x) ^ (n - i)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · exact Finset.range_mono (by omega)
          · intro i _ _; positivity
      _ = (x + (1 - x)) ^ n := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = 1 := by simp
  have hsum_le : (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ)) * (x ^ k * (1 - x) ^ (n - k)) ≤ 1 := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun i hi => ?_).trans hbinom
    exact mul_le_mul_of_nonneg_left (hterm i hi) (Nat.cast_nonneg _)
  have hbase_eq : x ^ k * (1 - x) ^ (n - k) =
      ((2 : ℝ) ^ ((n : ℝ) * binEntropy x))⁻¹ := by
    have hlog2 : Real.logb 2 (x ^ k * (1 - x) ^ (n - k)) = -((n : ℝ) * binEntropy x) := by
      have hxk_ne : x ^ k ≠ 0 := (pow_pos hx0 k).ne'
      have h1xk_ne : (1 - x) ^ (n - k) ≠ 0 := (pow_pos h1x_pos _).ne'
      rw [Real.logb_mul hxk_ne h1xk_ne, Real.logb_pow, Real.logb_pow]
      have hnx : (k : ℝ) = (n : ℝ) * x := by
        unfold x; field_simp [hnr.ne']
      have hn1x : ((n - k : ℕ) : ℝ) = (n : ℝ) * (1 - x) := by
        rw [Nat.cast_sub hk_le_n, hnx]; ring
      rw [hnx, hn1x]
      unfold binEntropy
      ring
    have hrhs_pos : 0 < x ^ k * (1 - x) ^ (n - k) := mul_pos (pow_pos hx0 k) (pow_pos h1x_pos _)
    calc x ^ k * (1 - x) ^ (n - k)
        = (2 : ℝ) ^ (Real.logb 2 (x ^ k * (1 - x) ^ (n - k))) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hrhs_pos).symm
      _ = (2 : ℝ) ^ (-((n : ℝ) * binEntropy x)) := by rw [hlog2]
      _ = ((2 : ℝ) ^ ((n : ℝ) * binEntropy x))⁻¹ := Real.rpow_neg (by norm_num) _
  rw [hbase_eq] at hsum_le
  have h2pos : 0 < (2 : ℝ) ^ ((n : ℝ) * binEntropy x) := Real.rpow_pos_of_pos (by norm_num) _
  calc ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ)
      = (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ)) *
          ((2 : ℝ) ^ ((n : ℝ) * binEntropy x))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * binEntropy x) := by
        rw [mul_assoc, inv_mul_cancel₀ h2pos.ne', mul_one]
    _ ≤ 1 * (2 : ℝ) ^ ((n : ℝ) * binEntropy x) := mul_le_mul_of_nonneg_right hsum_le h2pos.le
    _ = (2 : ℝ) ^ ((n : ℝ) * binEntropy x) := one_mul _

private theorem thm6_numerical_bases :
    (3 : ℝ) < (18204 / 10000 : ℝ) ^ 3 ∧
    A1 < (18204 / 10000 : ℝ) ^ 2 ∧
    A2 ^ 73 * A1 ^ 49 ≤ (18204 / 10000 : ℝ) ^ 171 ∧
    (171 : ℝ) ^ 171 ≤ ((122 : ℝ) ^ 122 * (49 : ℝ) ^ 49) * (18204 / 10000 : ℝ) ^ 171 := by
  obtain ⟨_, _, _, _, hhi⟩ := lamVal_props
  have hA1 : A1 ≤ (25774 / 10000 : ℝ) := by unfold A1; linarith
  have hA2 : A2 ≤ (21548 / 10000 : ℝ) := by unfold A2; linarith
  have hA1p : 0 ≤ A1 := by linarith [base_order_props]
  have hA2p : 0 ≤ A2 := by linarith [base_order_props]
  refine ⟨by norm_num, by linarith, ?_, by norm_num⟩
  calc A2 ^ 73 * A1 ^ 49
      ≤ (21548 / 10000 : ℝ) ^ 73 * (25774 / 10000 : ℝ) ^ 49 :=
        mul_le_mul (pow_le_pow_left₀ hA2p hA2 73) (pow_le_pow_left₀ hA1p hA1 49)
          (by positivity) (by positivity)
    _ ≤ (18204 / 10000 : ℝ) ^ 171 := by norm_num

/-- **`Theorem 6` low-weight bound (`c = 122 / 171`):**
`MPrime (3 * t - n) t ≤ (18204 / 10000 : ℝ) ^ n` for all `171 * t ≤ 122 * n`. -/
theorem thm6_low_weight_bound {n t : ℕ} (ht : 171 * t ≤ 122 * n) :
    MPrime (3 * t - n) t ≤ (18204 / 10000 : ℝ) ^ n := by
  have hb := thm6_numerical_bases
  have hbo := base_order_props
  have hrat := base_ratio_ineqs
  have hA1 : 0 ≤ A1 := by linarith
  have hA2 : 0 ≤ A2 := by linarith
  by_cases h3t : 3 * t ≤ n
  · have hsub : 3 * t - n = 0 := by omega
    rw [hsub, MPrime_zero_left]
    have hpow : ((3 : ℝ) ^ t) ^ 3 ≤ ((18204 / 10000 : ℝ) ^ n) ^ 3 := by
      calc ((3 : ℝ) ^ t) ^ 3 = (3 : ℝ) ^ (3 * t) := by rw [← pow_mul, mul_comm]
        _ ≤ (3 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) h3t
        _ ≤ ((18204 / 10000 : ℝ) ^ 3) ^ n := pow_le_pow_left₀ (by norm_num) hb.1.le n
        _ = ((18204 / 10000 : ℝ) ^ n) ^ 3 := by rw [← pow_mul, mul_comm 3 n, pow_mul]
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hpow
  · by_cases h2t : 2 * t ≤ n
    · have hM : MPrime (3 * t - n) t = A1 ^ (3 * t - n) * (3 : ℝ) ^ (n - 2 * t) := by
        unfold MPrime; rw [if_t (by omega), show t - (3 * t - n) = n - 2 * t by omega]
      have hn : n = 2 * (3 * t - n) + 3 * (n - 2 * t) := by omega
      rw [hM]
      calc A1 ^ (3 * t - n) * (3 : ℝ) ^ (n - 2 * t)
          ≤ ((18204 / 10000 : ℝ) ^ 2) ^ (3 * t - n) *
              ((18204 / 10000 : ℝ) ^ 3) ^ (n - 2 * t) := by
            exact mul_le_mul (pow_le_pow_left₀ hA1 hb.2.1.le _)
              (pow_le_pow_left₀ (by norm_num) hb.1.le _) (by positivity) (by positivity)
        _ = (18204 / 10000 : ℝ) ^ n := by
            conv_rhs => rw [hn, pow_add, pow_mul, pow_mul]
    · have ht_le_n : t ≤ n := by omega
      have hM : MPrime (3 * t - n) t = A2 ^ (2 * t - n) * A1 ^ (n - t) := by
        unfold MPrime
        rw [if_f (by omega), if_t (by omega), show 3 * t - n - t = 2 * t - n by omega,
          show 2 * t - (3 * t - n) = n - t by omega]
      rw [hM]
      let s := 122 * n - 171 * t
      have hs1 : 171 * (2 * t - n) + 2 * s = 73 * n := by omega
      have hs2 : 171 * (n - t) = 49 * n + s := by omega
      have hpow : (A2 ^ (2 * t - n) * A1 ^ (n - t)) ^ 171 ≤ ((18204 / 10000 : ℝ) ^ n) ^ 171 := by
        calc (A2 ^ (2 * t - n) * A1 ^ (n - t)) ^ 171
            = A2 ^ (171 * (2 * t - n)) * A1 ^ (171 * (n - t)) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm _ 171, mul_comm _ 171]
          _ = A2 ^ (171 * (2 * t - n)) * A1 ^ (49 * n) * A1 ^ s := by
              rw [hs2, pow_add]; ring
          _ ≤ A2 ^ (171 * (2 * t - n)) * A1 ^ (49 * n) * (A2 ^ 2) ^ s := by
              refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA1 hrat.2.2.2.2.2.2.2.2.2.2.2.2.2 s)
                (by positivity)
          _ = A2 ^ (171 * (2 * t - n) + 2 * s) * A1 ^ (49 * n) := by
              rw [← pow_mul, pow_add]; ring
          _ = (A2 ^ 73 * A1 ^ 49) ^ n := by
              rw [hs1, mul_pow, ← pow_mul, ← pow_mul]
          _ ≤ ((18204 / 10000 : ℝ) ^ 171) ^ n :=
              pow_le_pow_left₀ (by positivity) hb.2.2.1 n
          _ = ((18204 / 10000 : ℝ) ^ n) ^ 171 := by
              rw [← pow_mul, mul_comm 171 n, pow_mul]
      exact le_of_pow_le_pow_left₀ (by norm_num : 171 ≠ 0) (by positivity) hpow

/-- **`Theorem 6` high-weight binomial tail (`c = 122 / 171`):**
`∑_{k > 122n/171} choose n k ≤ (n + 1) * (18204 / 10000) ^ n`. -/
theorem thm6_high_weight_bound (n : ℕ) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => 122 * n < 171 * k), (n.choose k : ℝ)) ≤
      ((n : ℝ) + 1) * (18204 / 10000 : ℝ) ^ n := by
  have hb := thm6_numerical_bases
  have hterm : ∀ k ∈ (Finset.range (n + 1)).filter (fun k => 122 * n < 171 * k),
      (n.choose k : ℝ) ≤ (18204 / 10000 : ℝ) ^ n := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp hk.1
    have hbinom : (n.choose k : ℝ) * (122 : ℝ) ^ k * (49 : ℝ) ^ (n - k) ≤ (171 : ℝ) ^ n := by
      have hterm_le : (n.choose k : ℝ) * (122 : ℝ) ^ k * (49 : ℝ) ^ (n - k) ≤
          ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (122 : ℝ) ^ i * (49 : ℝ) ^ (n - i) :=
        Finset.single_le_sum (f := fun i => (n.choose i : ℝ) * (122 : ℝ) ^ i * (49 : ℝ) ^ (n - i))
          (fun i _ => by positivity) (Finset.mem_range.mpr hk.1)
      have h171 : (171 : ℝ) ^ n =
          ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (122 : ℝ) ^ i * (49 : ℝ) ^ (n - i) := by
        rw [show (171 : ℝ) = 122 + 49 by norm_num, add_pow]
        refine Finset.sum_congr rfl fun i _ => by ring
      rwa [h171]
    let s := 171 * k - 122 * n
    have hs1 : 171 * k = 122 * n + s := by omega
    have hs2 : 49 * n = 171 * (n - k) + s := by omega
    have hpow171 : (n.choose k : ℝ) ^ 171 * ((122 : ℝ) ^ 122 * (49 : ℝ) ^ 49) ^ n ≤
        ((18204 / 10000 : ℝ) ^ n) ^ 171 * ((122 : ℝ) ^ 122 * (49 : ℝ) ^ 49) ^ n := by
      calc (n.choose k : ℝ) ^ 171 * ((122 : ℝ) ^ 122 * (49 : ℝ) ^ 49) ^ n
          = (n.choose k : ℝ) ^ 171 * (122 : ℝ) ^ (122 * n) * (49 : ℝ) ^ (49 * n) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]; ring
        _ = (n.choose k : ℝ) ^ 171 * (122 : ℝ) ^ (122 * n) *
              ((49 : ℝ) ^ s * (49 : ℝ) ^ (171 * (n - k))) := by
            rw [hs2, add_comm (171 * (n - k)) s, pow_add]
        _ ≤ (n.choose k : ℝ) ^ 171 * (122 : ℝ) ^ (122 * n) *
              ((122 : ℝ) ^ s * (49 : ℝ) ^ (171 * (n - k))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by norm_num) (by norm_num) s) (by positivity)) (by positivity)
        _ = ((n.choose k : ℝ) * (122 : ℝ) ^ k * (49 : ℝ) ^ (n - k)) ^ 171 := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 171, mul_comm (n - k) 171,
              ← mul_assoc, mul_assoc ((n.choose k : ℝ) ^ 171) _ _, ← pow_add, ← hs1]
        _ ≤ ((171 : ℝ) ^ n) ^ 171 := pow_le_pow_left₀ (by positivity) hbinom 171
        _ = ((171 : ℝ) ^ 171) ^ n := by rw [← pow_mul, mul_comm n 171, pow_mul]
        _ ≤ (((122 : ℝ) ^ 122 * (49 : ℝ) ^ 49) * (18204 / 10000 : ℝ) ^ 171) ^ n :=
            pow_le_pow_left₀ (by positivity) hb.2.2.2 n
        _ = ((18204 / 10000 : ℝ) ^ n) ^ 171 * ((122 : ℝ) ^ 122 * (49 : ℝ) ^ 49) ^ n := by
            rw [mul_pow, ← pow_mul, mul_comm 171 n, pow_mul]; ring
    have hbase_pos : 0 < ((122 : ℝ) ^ 122 * (49 : ℝ) ^ 49) ^ n := by positivity
    have hpow_le := le_of_mul_le_mul_right hpow171 hbase_pos
    exact le_of_pow_le_pow_left₀ (by norm_num : 171 ≠ 0) (by positivity) hpow_le
  calc ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 122 * n < 171 * k), (n.choose k : ℝ)
      ≤ ∑ _k ∈ (Finset.range (n + 1)).filter (fun k => 122 * n < 171 * k),
          (18204 / 10000 : ℝ) ^ n := Finset.sum_le_sum hterm
    _ = (((Finset.range (n + 1)).filter (fun k => 122 * n < 171 * k)).card : ℝ) *
          (18204 / 10000 : ℝ) ^ n := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ) + 1) * (18204 / 10000 : ℝ) ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hc : ((Finset.range (n + 1)).filter (fun k => 122 * n < 171 * k)).card ≤ n + 1 :=
          (Finset.card_filter_le _ _).trans_eq (Finset.card_range (n + 1))
        exact_mod_cast hc

end PNP.GPPST24MonotoneAndFullnessRecurrence
