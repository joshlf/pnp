/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ACHS24HalfplaneHardDistCore
import PNP.HHL20ZpExponentialSumCore
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ahmed–Cheung–Hatami–Sareen (2024): `ZMod p` Convolution, `Lemma 11`, & Repaired `Lemma 12`

This module develops the discrete Fourier analysis over `ZMod p` for `ACHS24` (`SoCG 2024`,
`https://doi.org/10.4230/LIPIcs.SoCG.2024.5`; ECCC `TR23-050`,
`https://eccc.weizmann.ac.il/report/2023/050/`), unconditionally in Lean 4 using only the
standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Factored Fourier Coefficients (`[ACHS24-E4]` `Lemma 11`, `Section 1`):**
   - Defines the second-moment exponential sum `EaB_achs m p B a` and the shift-convolution
     multiplier `W_achs m p a`.
   - Proves `fourierCoeff_nuXB_achs_factored` and `achs24_lemma11_nuXB_fourierCoeff` (with the
     missing frequency factor `a` restored inside `ep p (a * (phInner x₁ y))`).
2. **Parseval Shift-TV Bound & High/Low Frequency Split (`Eqs. (10)–(11)`, `Section 2`):**
   - Applies Cauchy–Schwarz and `fourier_parseval` over `ZMod p` with exact `p²` cancellation
     (`achs24_eq10_shift_tv_parseval`).
   - Proves the tightened `[ACHS24-E4]` high-frequency bound (`p / 2^{2t}` for `‖a‖_p ≥ m`) under
     the Bertrand interval `4 m² + 1 ≤ p ≤ 8 m²` (`achs24_high_freq_sum_bound`), and splits into
     `achs24_eq11_freq_split`.
3. **Repaired `Lemma 12` (`[ACHS24-E3]`) & Dyadic Discrepancy Bound (`Section 3`):**
   - Proves `achs24_lemma12_EaB_interval_sum`: for `1 ≤ L ≤ U < m` and `4 m² + 1 ≤ p ≤ 8 m²`,
     `∑_{a ∈ [L, U]} EaB_achs m p B a ≤ 9 p² m² H_m / (|B|² L)` directly via indicator Fourier
     expansion, Parseval on `ZMod p`, and `∑_y max_{a ∈ [L, U]}` (bypassing the broken
     intermediate swap in `SoCG '24`).
   - Sums dyadic intervals `[2^c, min (2^{c+1} - 1) (m - 1)]` to obtain `achs24_nu_rectDisc_bound`:
     `Disc_ν^{A×B}(phBoolExt m) ≤ 1681 · t · √(H_m) / √m` for all `m ≥ 16384`.
-/

set_option autoImplicit false

namespace PNP.ACHS24ZpConvFourierCore

open scoped BigOperators
open PNP.HHL20SignRankThreeHardDistCore (rectDisc)
open PNP.HHL20ZpExponentialSumCore (ep ep_zero ep_add ep_neg star_ep norm_ep ep_nat_mul
  fourierCoeff fourier_parseval fourierCoeff_shift_sub zpDist two_mul_zpDist_le zpDist_pos_iff
  zpDist_neg zpDist_natCast_of_two_mul_le zpDist_nat_mul_le sum_nonzero_zmod_odd
  norm_ep_sub_one_bounds norm_ep_sub_one_le_two geom_sum_ep norm_geom_sum_ep_bounds harmonicSum
  one_le_harmonicSum)
open PNP.ACHS24HalfplaneHardDistCore (PHDom PHExtAlice PHKVec phPos1 phPos2 phPos1_bounds
  phPos2_bounds phInner phBoolExt achsT achs_log_bound_of_ge phKSum phNuDist nuXB_achs
  phNuDist_rectDisc_le_shift_tv)

/-! ## Section 1: Second-Moment Sum `EaB_achs`, Multiplier `W_achs`, & `Lemma 11` -/

/-- Second-moment exponential sum `E_a(B) = E_{x₁ ∼ [m]} |E_{y ∼ B} ep(a (x₁ y₁ + y₂))|²`. -/
noncomputable def EaB_achs (m p : ℕ) (B : Finset (PHDom m)) (a : ZMod p) : ℝ :=
  (1 / (m : ℝ)) *
    ∑ x1 : Fin m,
      ‖(1 / (B.card : ℂ)) * ∑ y ∈ B, ep p (a * (phInner x1 y : ZMod p))‖ ^ 2

/-- Fourier shift-convolution weight
`W(a) = ‖(1 / (20m)) ∑_{u=1}^{20m} ep(u a)‖^{2t} · ‖ep(20 m t a) - 1‖²`. -/
noncomputable def W_achs (m p : ℕ) (a : ZMod p) : ℝ :=
  ‖(1 / (20 * (m : ℂ))) * ∑ u : Fin (20 * m), ep p (((u.val + 1 : ℕ) : ZMod p) * a)‖ ^
      (2 * achsT m) *
    ‖ep p (((20 * m * achsT m : ℕ) : ZMod p) * a) - 1‖ ^ 2

/-- Nonnegativity of `EaB_achs`. -/
theorem EaB_achs_nonneg (m p : ℕ) (B : Finset (PHDom m)) (a : ZMod p) :
    0 ≤ EaB_achs m p B a :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Trivial bound `EaB_achs m p B a ≤ 1` for `m ≥ 1` and nonempty `B`. -/
theorem EaB_achs_le_one {m p : ℕ} (hm : 1 ≤ m) (B : Finset (PHDom m)) (hB : B.Nonempty)
    (a : ZMod p) : EaB_achs m p B a ≤ 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hpt : ∀ x1 : Fin m,
      ‖(1 / (B.card : ℂ)) * ∑ y ∈ B, ep p (a * (phInner x1 y : ZMod p))‖ ^ 2 ≤ 1 := by
    intro x1
    have hnorm : ‖(1 / (B.card : ℂ)) * ∑ y ∈ B, ep p (a * (phInner x1 y : ZMod p))‖ ≤ 1 := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      calc (1 / (B.card : ℝ)) * ‖∑ y ∈ B, ep p (a * (phInner x1 y : ZMod p))‖
          ≤ (1 / (B.card : ℝ)) * ∑ y ∈ B, ‖ep p (a * (phInner x1 y : ZMod p))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = (1 / (B.card : ℝ)) * (B.card : ℝ) := by simp [norm_ep]
        _ = 1 := by field_simp [hB_pos.ne']
    have h1 : ‖(1 / (B.card : ℂ)) * ∑ y ∈ B, ep p (a * (phInner x1 y : ZMod p))‖ ^ 2 ≤ (1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    simpa using h1
  dsimp only [EaB_achs]
  calc (1 / (m : ℝ)) *
        ∑ x1 : Fin m, ‖(1 / (B.card : ℂ)) * ∑ y ∈ B, ep p (a * (phInner x1 y : ZMod p))‖ ^ 2
      ≤ (1 / (m : ℝ)) * ∑ _x1 : Fin m, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x1 _ => hpt x1) (by positivity)
    _ = (1 / (m : ℝ)) * (m : ℝ) := by simp
    _ = 1 := by field_simp [hm_pos.ne']

/-- Negation symmetry `EaB_achs m p B (-a) = EaB_achs m p B a`. -/
theorem EaB_achs_neg {m p : ℕ} [NeZero p] (B : Finset (PHDom m)) (a : ZMod p) :
    EaB_achs m p B (-a) = EaB_achs m p B a := by
  dsimp only [EaB_achs]
  congr 1
  refine Finset.sum_congr rfl fun x1 _ => ?_
  have hstar :
      ((1 / (B.card : ℂ)) * ∑ y ∈ B, ep p ((-a) * (phInner x1 y : ZMod p))) =
      star ((1 / (B.card : ℂ)) * ∑ y ∈ B, ep p (a * (phInner x1 y : ZMod p))) := by
    have hc : star (1 / (B.card : ℂ)) = 1 / (B.card : ℂ) := by simp
    rw [star_mul', hc, star_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [star_ep, neg_mul]
  rw [hstar, norm_star]

/-- Negation symmetry `W_achs m p (-a) = W_achs m p a`. -/
theorem W_achs_neg {m p : ℕ} [NeZero p] (a : ZMod p) :
    W_achs m p (-a) = W_achs m p a := by
  dsimp only [W_achs]
  have h1 :
      ‖(1 / (20 * (m : ℂ))) * ∑ u : Fin (20 * m), ep p (((u.val + 1 : ℕ) : ZMod p) * (-a))‖ =
      ‖(1 / (20 * (m : ℂ))) * ∑ u : Fin (20 * m), ep p (((u.val + 1 : ℕ) : ZMod p) * a)‖ := by
    have hstar :
        ((1 / (20 * (m : ℂ))) * ∑ u : Fin (20 * m), ep p (((u.val + 1 : ℕ) : ZMod p) * (-a))) =
        star ((1 / (20 * (m : ℂ))) * ∑ u : Fin (20 * m), ep p (((u.val + 1 : ℕ) : ZMod p) * a)) := by
      have hc : star (1 / (20 * (m : ℂ))) = 1 / (20 * (m : ℂ)) := by simp
      rw [star_mul', hc, star_sum]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [star_ep, mul_neg]
    rw [hstar, norm_star]
  have h2 :
      ‖ep p (((20 * m * achsT m : ℕ) : ZMod p) * (-a)) - 1‖ =
      ‖ep p (((20 * m * achsT m : ℕ) : ZMod p) * a) - 1‖ := by
    have hstar :
        ep p (((20 * m * achsT m : ℕ) : ZMod p) * (-a)) - 1 =
        star (ep p (((20 * m * achsT m : ℕ) : ZMod p) * a) - 1) := by
      rw [star_sub, star_one, star_ep, mul_neg]
    rw [hstar, norm_star]
  rw [h1, h2]

/-- Factored Fourier coefficient of `nuXB_achs m p B x1` valid for all `a : ZMod p`. -/
theorem fourierCoeff_nuXB_achs_factored {m p : ℕ} [NeZero p] (hm : 1 ≤ m)
    (B : Finset (PHDom m)) (hB : B.Nonempty) (x1 : Fin m) (a : ZMod p) :
    fourierCoeff p (fun w => (nuXB_achs m p B x1 w : ℂ)) a =
      (1 / (p : ℂ)) *
        ((1 / (20 * (m : ℂ))) * ∑ u : Fin (20 * m), ep p (((u.val + 1 : ℕ) : ZMod p) * a)) ^
          achsT m *
        ((1 / (B.card : ℂ)) * ∑ y ∈ B, ep p (a * (phInner x1 y : ZMod p))) := by
  have hB_ne0 : B.card ≠ 0 := hB.card_pos.ne'
  have hm_ne : (20 * (m : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact_mod_cast (by positivity : (20 * m : ℕ) ≠ 0)
  have hB_ne : (B.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB_ne0
  have hpow_ne : (20 * (m : ℂ)) ^ achsT m ≠ 0 := pow_ne_zero _ hm_ne
  dsimp only [fourierCoeff, nuXB_achs]
  simp only [hB_ne0, ↓reduceIte]
  have hpush : ∀ w : ZMod p,
      (((1 / ((B.card : ℝ) * ((20 * (m : ℝ)) ^ achsT m))) *
          ∑ y ∈ B, ∑ k : PHKVec m,
            if (((phInner x1 y + phKSum k : ℤ) : ZMod p) = w) then (1 : ℝ) else 0 : ℝ) : ℂ) =
      (1 / ((B.card : ℂ) * ((20 * (m : ℂ)) ^ achsT m))) *
        ∑ y ∈ B, ∑ k : PHKVec m,
          if (((phInner x1 y + phKSum k : ℤ) : ZMod p) = w) then (1 : ℂ) else 0 := by
    intro w
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  simp_rw [hpush]
  have hsum_w :
      (∑ w : ZMod p,
        ((1 / ((B.card : ℂ) * ((20 * (m : ℂ)) ^ achsT m))) *
          ∑ y ∈ B, ∑ k : PHKVec m,
            if (((phInner x1 y + phKSum k : ℤ) : ZMod p) = w) then (1 : ℂ) else 0) * ep p (a * w)) =
      (1 / ((B.card : ℂ) * ((20 * (m : ℂ)) ^ achsT m))) *
        ∑ y ∈ B, ∑ k : PHKVec m, ep p (a * ((phInner x1 y + phKSum k : ℤ) : ZMod p)) := by
    have h1 : ∀ w : ZMod p,
        ((1 / ((B.card : ℂ) * ((20 * (m : ℂ)) ^ achsT m))) *
          ∑ y ∈ B, ∑ k : PHKVec m,
            if (((phInner x1 y + phKSum k : ℤ) : ZMod p) = w) then (1 : ℂ) else 0) * ep p (a * w) =
        (1 / ((B.card : ℂ) * ((20 * (m : ℂ)) ^ achsT m))) *
          ∑ y ∈ B, ∑ k : PHKVec m,
            if (((phInner x1 y + phKSum k : ℤ) : ZMod p) = w) then ep p (a * w) else 0 := by
      intro w
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [hsum_w]
  have hprod_ep : ∀ (S : Finset (Fin (achsT m))) (g : Fin (achsT m) → ZMod p),
      ep p (∑ j ∈ S, g j) = ∏ j ∈ S, ep p (g j) := by
    classical
    intro S g
    induction S using Finset.induction_on with
    | empty => simp [ep_zero]
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, ep_add, ih]
  have hsum_k :
      (∑ k : PHKVec m, ep p (a * (phKSum k : ZMod p))) =
      (∑ u : Fin (20 * m), ep p (((u.val + 1 : ℕ) : ZMod p) * a)) ^ achsT m := by
    have hpt : ∀ k : PHKVec m,
        ep p (a * (phKSum k : ZMod p)) =
        ∏ j : Fin (achsT m), ep p ((((k j).val + 1 : ℕ) : ZMod p) * a) := by
      intro k
      have harg : a * (phKSum k : ZMod p) =
          ∑ j : Fin (achsT m), (((k j).val + 1 : ℕ) : ZMod p) * a := by
        dsimp only [phKSum]
        rw [Int.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast; ring
      rw [harg]
      exact hprod_ep Finset.univ _
    simp_rw [hpt]
    rw [(Fintype.prod_sum fun (_j : Fin (achsT m)) (u : Fin (20 * m)) =>
      ep p (((u.val + 1 : ℕ) : ZMod p) * a)).symm]
    simp [Finset.prod_const]
  have hfac :
      (∑ y ∈ B, ∑ k : PHKVec m, ep p (a * ((phInner x1 y + phKSum k : ℤ) : ZMod p))) =
      (∑ u : Fin (20 * m), ep p (((u.val + 1 : ℕ) : ZMod p) * a)) ^ achsT m *
        (∑ y ∈ B, ep p (a * (phInner x1 y : ZMod p))) := by
    have hinner : ∀ y : PHDom m,
        (∑ k : PHKVec m, ep p (a * ((phInner x1 y + phKSum k : ℤ) : ZMod p))) =
        ep p (a * (phInner x1 y : ZMod p)) *
          (∑ u : Fin (20 * m), ep p (((u.val + 1 : ℕ) : ZMod p) * a)) ^ achsT m := by
      intro y
      have hpt : ∀ k : PHKVec m,
          ep p (a * ((phInner x1 y + phKSum k : ℤ) : ZMod p)) =
          ep p (a * (phInner x1 y : ZMod p)) * ep p (a * (phKSum k : ZMod p)) := by
        intro k
        have harg : a * ((phInner x1 y + phKSum k : ℤ) : ZMod p) =
            a * (phInner x1 y : ZMod p) + a * (phKSum k : ZMod p) := by
          push_cast; ring
        rw [harg, ep_add]
      simp_rw [hpt, ← Finset.mul_sum, hsum_k]
    simp_rw [hinner, ← Finset.sum_mul]
    ring
  rw [hfac]
  have hpow_eq :
      ((1 / (20 * (m : ℂ))) * ∑ u : Fin (20 * m), ep p (((u.val + 1 : ℕ) : ZMod p) * a)) ^
        achsT m =
      (1 / ((20 : ℂ) ^ achsT m * (m : ℂ) ^ achsT m)) *
        (∑ u : Fin (20 * m), ep p (((u.val + 1 : ℕ) : ZMod p) * a)) ^ achsT m := by
    rw [mul_pow, one_div, inv_pow, ← mul_pow, one_div]
  rw [hpow_eq]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hm_ne' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h20_ne : (20 : ℂ) ≠ 0 := by norm_num
  field_simp [hp_ne, hm_ne', h20_ne, hB_ne]
  ring

/-- **`[ACHS24-E4]` Repaired `ACHS24` `Lemma 11` (`achs24_lemma11_nuXB_fourierCoeff`):**
For `a ≠ 0` in `ZMod p` and nonempty `B ⊆ [m] × [m²]` (restoring the frequency `a` inside
`ep(a (x₁ y₁ + y₂))` omitted in the `SoCG '24` statement),
`ν̂_{x₁}^B(a) = (1 / p) · ep(t a) · ((ep(20 m a) - 1) / (20 m (ep(a) - 1)))^t · E_{y ∼ B}[ep(a (x₁ y₁ + y₂))]`. -/
theorem achs24_lemma11_nuXB_fourierCoeff {m p : ℕ} [NeZero p] (hm : 1 ≤ m)
    (B : Finset (PHDom m)) (hB : B.Nonempty) (x1 : Fin m) {a : ZMod p} (ha : a ≠ 0) :
    fourierCoeff p (fun w => (nuXB_achs m p B x1 w : ℂ)) a =
      (1 / (p : ℂ)) * ep p ((achsT m : ZMod p) * a) *
        ((ep p ((20 * m : ZMod p) * a) - 1) / ((20 * (m : ℂ)) * (ep p a - 1))) ^ achsT m *
        ((1 / (B.card : ℂ)) * ∑ y ∈ B, ep p (a * (phInner x1 y : ZMod p))) := by
  have hm_ne : (20 * (m : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact_mod_cast (by positivity : (20 * m : ℕ) ≠ 0)
  have hne : ep p a - 1 ≠ 0 := sub_ne_zero.mpr (HHL20ZpExponentialSumCore.ep_ne_one_of_ne_zero ha)
  rw [fourierCoeff_nuXB_achs_factored hm B hB x1 a, geom_sum_ep (20 * m) ha]
  have hta : ep p ((achsT m : ZMod p) * a) = ep p a ^ achsT m := ep_nat_mul (achsT m) a
  rw [hta]
  have hfac :
      (1 / (20 * (m : ℂ)) * (ep p a * ((ep p (((20 * m : ℕ) : ZMod p) * a) - 1) / (ep p a - 1)))) ^ achsT m =
      ep p a ^ achsT m *
        ((ep p ((20 * m : ZMod p) * a) - 1) / ((20 * (m : ℂ)) * (ep p a - 1))) ^ achsT m := by
    rw [← mul_pow]
    congr 1
    push_cast
    field_simp [hm_ne, hne]
  rw [hfac]
  ring

/-! ## Section 2: Parseval Shift-TV Bound (`Eq. (10)`) & High/Low Split (`Eq. (11)`) -/

/-- **Equation `(10)` with Exact `p²` Cancellation (`achs24_eq10_shift_tv_parseval`):**
Squaring `phNuDist_rectDisc_le_shift_tv` and applying Cauchy–Schwarz and `fourier_parseval` cancels
`p²` identically:
`Disc_ν^{A×B}(phBoolExt m)² ≤ (|B|² / (4 m⁶)) ∑_{a ≠ 0} EaB_achs m p B a · W_achs m p a`. -/
theorem achs24_eq10_shift_tv_parseval {m p : ℕ} (hp : Nat.Prime p) (hm : 16384 ≤ m)
    (hp_lo : 4 * m ^ 2 + 1 ≤ p) (A : Finset (PHExtAlice m)) (B : Finset (PHDom m))
    (hB : B.Nonempty) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (rectDisc (phNuDist m hm) (phBoolExt m) A B) ^ 2 ≤
      ((B.card : ℝ) ^ 2 / (4 * (m : ℝ) ^ 6)) *
        ∑ a ∈ Finset.univ.filter (fun a : ZMod p => a ≠ 0),
          EaB_achs m p B a * W_achs m p a := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let s : ℝ :=
    (1 / ((m : ℝ) * (p : ℝ))) *
      ∑ x1 : Fin m, ∑ w : ZMod p,
        |nuXB_achs m p B x1 w -
          nuXB_achs m p B x1 (w + ((20 * m * achsT m : ℕ) : ZMod p))|
  have htv := phNuDist_rectDisc_le_shift_tv hm hp_lo A B hB
  have hdisc_sq :
      (rectDisc (phNuDist m hm) (phBoolExt m) A B) ^ 2 ≤
      ((B.card : ℝ) * (p : ℝ) / (2 * (m : ℝ) ^ 3)) ^ 2 * s ^ 2 := by
    have hs_nn : 0 ≤ s :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hmul_nn : 0 ≤ ((B.card : ℝ) * (p : ℝ) / (2 * (m : ℝ) ^ 3)) * s := by positivity
    have h1 := pow_le_pow_left₀ (abs_nonneg _) htv 2
    rw [mul_pow] at h1
    exact h1
  -- Step 1: Cauchy–Schwarz over `(x₁, w) ∈ Fin m × ZMod p`.
  have hcs :
      s ^ 2 ≤ (1 / ((m : ℝ) * (p : ℝ))) *
        ∑ x1 : Fin m, ∑ w : ZMod p,
          (nuXB_achs m p B x1 w -
            nuXB_achs m p B x1 (w + ((20 * m * achsT m : ℕ) : ZMod p))) ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m × ZMod p)))
      (f := fun q => |nuXB_achs m p B q.1 q.2 -
        nuXB_achs m p B q.1 (q.2 + ((20 * m * achsT m : ℕ) : ZMod p))|)
    have hcard : ((Finset.univ : Finset (Fin m × ZMod p)).card : ℝ) = (m : ℝ) * (p : ℝ) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card]
      push_cast; ring
    rw [hcard] at h1
    have hsum1 :
        (∑ q : Fin m × ZMod p, |nuXB_achs m p B q.1 q.2 -
          nuXB_achs m p B q.1 (q.2 + ((20 * m * achsT m : ℕ) : ZMod p))|) =
        ∑ x1 : Fin m, ∑ w : ZMod p, |nuXB_achs m p B x1 w -
          nuXB_achs m p B x1 (w + ((20 * m * achsT m : ℕ) : ZMod p))| :=
      Fintype.sum_prod_type _
    have hsum2 :
        (∑ q : Fin m × ZMod p, |nuXB_achs m p B q.1 q.2 -
          nuXB_achs m p B q.1 (q.2 + ((20 * m * achsT m : ℕ) : ZMod p))| ^ 2) =
        ∑ x1 : Fin m, ∑ w : ZMod p, (nuXB_achs m p B x1 w -
          nuXB_achs m p B x1 (w + ((20 * m * achsT m : ℕ) : ZMod p))) ^ 2 := by
      simp_rw [sq_abs]
      exact Fintype.sum_prod_type _
    rw [hsum1, hsum2] at h1
    dsimp only [s]
    rw [mul_pow, div_pow, one_pow]
    calc (1 / ((m : ℝ) * (p : ℝ)) ^ 2) *
          (∑ x1 : Fin m, ∑ w : ZMod p, |nuXB_achs m p B x1 w -
            nuXB_achs m p B x1 (w + ((20 * m * achsT m : ℕ) : ZMod p))|) ^ 2
        ≤ (1 / ((m : ℝ) * (p : ℝ)) ^ 2) *
          (((m : ℝ) * (p : ℝ)) *
            ∑ x1 : Fin m, ∑ w : ZMod p, (nuXB_achs m p B x1 w -
              nuXB_achs m p B x1 (w + ((20 * m * achsT m : ℕ) : ZMod p))) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / ((m : ℝ) * (p : ℝ))) *
          ∑ x1 : Fin m, ∑ w : ZMod p, (nuXB_achs m p B x1 w -
            nuXB_achs m p B x1 (w + ((20 * m * achsT m : ℕ) : ZMod p))) ^ 2 := by
          field_simp [hm_pos.ne', hp_pos.ne']
  -- Step 2: Parseval + `fourierCoeff_nuXB_achs_factored`.
  have hparseval :
      (1 / ((m : ℝ) * (p : ℝ))) *
        ∑ x1 : Fin m, ∑ w : ZMod p,
          (nuXB_achs m p B x1 w -
            nuXB_achs m p B x1 (w + ((20 * m * achsT m : ℕ) : ZMod p))) ^ 2 =
      (1 / (p : ℝ) ^ 2) *
        ∑ a ∈ Finset.univ.filter (fun a : ZMod p => a ≠ 0), EaB_achs m p B a * W_achs m p a := by
    have hper_x : ∀ x1 : Fin m,
        (1 / (p : ℝ)) * ∑ w : ZMod p,
          (nuXB_achs m p B x1 w -
            nuXB_achs m p B x1 (w + ((20 * m * achsT m : ℕ) : ZMod p))) ^ 2 =
        (1 / (p : ℝ) ^ 2) *
          ∑ a ∈ Finset.univ.filter (fun a : ZMod p => a ≠ 0),
            ‖(1 / (B.card : ℂ)) * ∑ y ∈ B, ep p (a * (phInner x1 y : ZMod p))‖ ^ 2 * W_achs m p a := by
      intro x1
      have hpv := fourier_parseval (p := p)
        (fun w => (nuXB_achs m p B x1 w : ℂ) -
          (nuXB_achs m p B x1 (w + ((20 * m * achsT m : ℕ) : ZMod p)) : ℂ))
      have hlhs :
          (∑ w : ZMod p, ‖(nuXB_achs m p B x1 w : ℂ) -
            (nuXB_achs m p B x1 (w + ((20 * m * achsT m : ℕ) : ZMod p)) : ℂ)‖ ^ 2) =
          ∑ w : ZMod p, (nuXB_achs m p B x1 w -
            nuXB_achs m p B x1 (w + ((20 * m * achsT m : ℕ) : ZMod p))) ^ 2 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hlhs] at hpv
      rw [hpv]
      have hterm : ∀ a : ZMod p,
          ‖fourierCoeff p (fun w => (nuXB_achs m p B x1 w : ℂ) -
              (nuXB_achs m p B x1 (w + ((20 * m * achsT m : ℕ) : ZMod p)) : ℂ)) a‖ ^ 2 =
          (1 / (p : ℝ) ^ 2) *
            (‖(1 / (B.card : ℂ)) * ∑ y ∈ B, ep p (a * (phInner x1 y : ZMod p))‖ ^ 2 *
              W_achs m p a) := by
        intro a
        rw [fourierCoeff_shift_sub, fourierCoeff_nuXB_achs_factored (by omega) B hB x1 a]
        have hdiff_norm : ‖1 - ep p (-(a * ((20 * m * achsT m : ℕ) : ZMod p)))‖ =
            ‖ep p (((20 * m * achsT m : ℕ) : ZMod p) * a) - 1‖ := by
          have h1 : 1 - ep p (-(a * ((20 * m * achsT m : ℕ) : ZMod p))) =
              ep p (-(a * ((20 * m * achsT m : ℕ) : ZMod p))) *
                (ep p (((20 * m * achsT m : ℕ) : ZMod p) * a) - 1) := by
            rw [mul_sub, mul_one, ← ep_add]
            have h0 : -(a * ((20 * m * achsT m : ℕ) : ZMod p)) +
                ((20 * m * achsT m : ℕ) : ZMod p) * a = 0 := by ring
            rw [h0, ep_zero]
          rw [h1, norm_mul, norm_ep, one_mul]
        rw [norm_mul, norm_mul, norm_mul, hdiff_norm, norm_div, norm_one, Complex.norm_natCast,
          norm_pow]
        dsimp only [W_achs]
        have h2t : (2 * achsT m) = achsT m * 2 := by ring
        rw [h2t, pow_mul]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      have hzero_a :
          ‖(1 / (B.card : ℂ)) * ∑ y ∈ B, ep p ((0 : ZMod p) * (phInner x1 y : ZMod p))‖ ^ 2 *
            W_achs m p 0 = 0 := by
        dsimp only [W_achs]; simp [ep_zero]
      rw [← Finset.sum_subset (Finset.filter_subset (fun a : ZMod p => a ≠ 0) Finset.univ)]
      intro a _ ha_nmem
      have ha0 : a = 0 := by
        by_contra hne
        exact ha_nmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      subst ha0; exact hzero_a
    have hmid :
        (1 / ((m : ℝ) * (p : ℝ))) *
          ∑ x1 : Fin m, ∑ w : ZMod p,
            (nuXB_achs m p B x1 w -
              nuXB_achs m p B x1 (w + ((20 * m * achsT m : ℕ) : ZMod p))) ^ 2 =
        (1 / (p : ℝ) ^ 2) *
          ∑ a ∈ Finset.univ.filter (fun a : ZMod p => a ≠ 0), EaB_achs m p B a * W_achs m p a := by
      calc (1 / ((m : ℝ) * (p : ℝ))) *
            ∑ x1 : Fin m, ∑ w : ZMod p,
              (nuXB_achs m p B x1 w -
                nuXB_achs m p B x1 (w + ((20 * m * achsT m : ℕ) : ZMod p))) ^ 2
          = (1 / (m : ℝ)) * ∑ x1 : Fin m,
              ((1 / (p : ℝ)) * ∑ w : ZMod p,
                (nuXB_achs m p B x1 w -
                  nuXB_achs m p B x1 (w + ((20 * m * achsT m : ℕ) : ZMod p))) ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => by ring
        _ = (1 / (m : ℝ)) * ∑ x1 : Fin m,
              ((1 / (p : ℝ) ^ 2) *
                ∑ a ∈ Finset.univ.filter (fun a : ZMod p => a ≠ 0),
                  ‖(1 / (B.card : ℂ)) * ∑ y ∈ B, ep p (a * (phInner x1 y : ZMod p))‖ ^ 2 *
                    W_achs m p a) := by
            congr 1; exact Finset.sum_congr rfl fun x1 _ => hper_x x1
        _ = (1 / (p : ℝ) ^ 2) *
              ∑ a ∈ Finset.univ.filter (fun a : ZMod p => a ≠ 0), EaB_achs m p B a * W_achs m p a := by
            rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (m : ℝ)), mul_assoc]
            congr 1
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            dsimp only [EaB_achs]
            rw [← Finset.sum_mul, mul_assoc]
    exact hmid
  have hp_cancel :
      ((B.card : ℝ) * (p : ℝ) / (2 * (m : ℝ) ^ 3)) ^ 2 * (1 / (p : ℝ) ^ 2) =
      (B.card : ℝ) ^ 2 / (4 * (m : ℝ) ^ 6) := by
    field_simp [hp_pos.ne', hm_pos.ne']
    ring
  calc (rectDisc (phNuDist m hm) (phBoolExt m) A B) ^ 2
      ≤ ((B.card : ℝ) * (p : ℝ) / (2 * (m : ℝ) ^ 3)) ^ 2 * s ^ 2 := hdisc_sq
    _ ≤ ((B.card : ℝ) * (p : ℝ) / (2 * (m : ℝ) ^ 3)) ^ 2 *
          ((1 / (p : ℝ) ^ 2) *
            ∑ a ∈ Finset.univ.filter (fun a : ZMod p => a ≠ 0),
              EaB_achs m p B a * W_achs m p a) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hparseval]; exact hcs
    _ = ((B.card : ℝ) ^ 2 / (4 * (m : ℝ) ^ 6)) *
          ∑ a ∈ Finset.univ.filter (fun a : ZMod p => a ≠ 0),
            EaB_achs m p B a * W_achs m p a := by
        rw [← mul_assoc, hp_cancel]

/-- **`[ACHS24-E4]` Tightened High-Frequency Bound (`p / 2^{2t}`):**
Under `4 m² + 1 ≤ p ≤ 8 m²`, every nonzero `a : ZMod p` with `m ≤ zpDist p a` satisfies
`W_achs m p a ≤ 4 / 2 ^ (2 * achsT m)`, so the high-frequency tail contributes at most
`p / 2 ^ (2 * achsT m)`. -/
theorem achs24_high_freq_sum_bound {m p : ℕ} [NeZero p] (hm : 1 ≤ m) (hp_hi : p ≤ 8 * m ^ 2)
    (B : Finset (PHDom m)) (hB : B.Nonempty) :
    ((B.card : ℝ) ^ 2 / (4 * (m : ℝ) ^ 6)) *
      ∑ a ∈ Finset.univ.filter (fun a : ZMod p => a ≠ 0 ∧ m ≤ zpDist p a),
        EaB_achs m p B a * W_achs m p a ≤
      (p : ℝ) / (2 : ℝ) ^ (2 * achsT m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hB_le : (B.card : ℝ) ≤ (m : ℝ) ^ 3 := by
    have h1 : B.card ≤ Fintype.card (PHDom m) := Finset.card_le_univ B
    have h2 : Fintype.card (PHDom m) = m ^ 3 := by
      simp [PHDom, Fintype.card_prod, Fintype.card_fin]; ring
    exact_mod_cast h1.trans_eq h2
  have hB_pref : (B.card : ℝ) ^ 2 / (4 * (m : ℝ) ^ 6) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hsq : (B.card : ℝ) ^ 2 ≤ (m : ℝ) ^ 6 := by
      calc (B.card : ℝ) ^ 2 ≤ ((m : ℝ) ^ 3) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le 2
        _ = (m : ℝ) ^ 6 := by ring
    linarith
  have hterm : ∀ a ∈ Finset.univ.filter (fun a : ZMod p => a ≠ 0 ∧ m ≤ zpDist p a),
      EaB_achs m p B a * W_achs m p a ≤ 4 / (2 : ℝ) ^ (2 * achsT m) := by
    intro a ha
    obtain ⟨ha_ne, hge⟩ := (Finset.mem_filter.mp ha).2
    have hd_pos : (0 : ℝ) < (zpDist p a : ℝ) := Nat.cast_pos.mpr ((zpDist_pos_iff a).mpr ha_ne)
    have hgeom : ‖(1 / (20 * (m : ℂ))) *
        ∑ u : Fin (20 * m), ep p (((u.val + 1 : ℕ) : ZMod p) * a)‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
      have h2 := (norm_geom_sum_ep_bounds (20 * m) ha_ne).2
      have hp8 : (p : ℝ) ≤ 8 * (m : ℝ) ^ 2 := by exact_mod_cast hp_hi
      have hm_le_d : (m : ℝ) ≤ (zpDist p a : ℝ) := by exact_mod_cast hge
      calc (1 / (20 * (m : ℝ))) * ‖∑ u : Fin (20 * m), ep p (((u.val + 1 : ℕ) : ZMod p) * a)‖
          ≤ (1 / (20 * (m : ℝ))) * ((p : ℝ) / (2 * (zpDist p a : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ (1 / (20 * (m : ℝ))) * (8 * (m : ℝ) ^ 2 / (2 * (m : ℝ))) := by
            gcongr
        _ = 1 / 5 := by field_simp [hm_pos.ne']; ring
        _ ≤ 1 / 2 := by norm_num
    have hpow2t : ‖(1 / (20 * (m : ℂ))) *
        ∑ u : Fin (20 * m), ep p (((u.val + 1 : ℕ) : ZMod p) * a)‖ ^ (2 * achsT m) ≤
        (1 / 2 : ℝ) ^ (2 * achsT m) :=
      pow_le_pow_left₀ (norm_nonneg _) hgeom (2 * achsT m)
    have hshift : ‖ep p (((20 * m * achsT m : ℕ) : ZMod p) * a) - 1‖ ^ 2 ≤ 4 := by
      calc _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_ep_sub_one_le_two p _) 2
        _ = 4 := by norm_num
    have hW : W_achs m p a ≤ 4 / (2 : ℝ) ^ (2 * achsT m) := by
      dsimp only [W_achs]
      calc _ ≤ (1 / 2 : ℝ) ^ (2 * achsT m) * 4 :=
            mul_le_mul hpow2t hshift (sq_nonneg _) (by positivity)
        _ = 4 / (2 : ℝ) ^ (2 * achsT m) := by rw [one_div, inv_pow]; ring
    have hW_nn : 0 ≤ W_achs m p a := by dsimp only [W_achs]; positivity
    calc EaB_achs m p B a * W_achs m p a
        ≤ 1 * (4 / (2 : ℝ) ^ (2 * achsT m)) :=
          mul_le_mul (EaB_achs_le_one hm B hB a) hW hW_nn (by positivity)
      _ = 4 / (2 : ℝ) ^ (2 * achsT m) := one_mul _
  have hcard : ((Finset.univ.filter (fun a : ZMod p => a ≠ 0 ∧ m ≤ zpDist p a)).card : ℝ) ≤
      (p : ℝ) := by
    have h1 : (Finset.univ.filter (fun a : ZMod p => a ≠ 0 ∧ m ≤ zpDist p a)).card ≤
        (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
    have h2 : (Finset.univ : Finset (ZMod p)).card = p := ZMod.card p
    exact_mod_cast h1.trans_eq h2
  calc ((B.card : ℝ) ^ 2 / (4 * (m : ℝ) ^ 6)) *
        ∑ a ∈ Finset.univ.filter (fun a : ZMod p => a ≠ 0 ∧ m ≤ zpDist p a),
          EaB_achs m p B a * W_achs m p a
      ≤ (1 / 4 : ℝ) *
          ∑ _a ∈ Finset.univ.filter (fun a : ZMod p => a ≠ 0 ∧ m ≤ zpDist p a),
            (4 / (2 : ℝ) ^ (2 * achsT m)) :=
        mul_le_mul hB_pref (Finset.sum_le_sum hterm)
          (Finset.sum_nonneg fun a _ => mul_nonneg (EaB_achs_nonneg m p B a) (by dsimp [W_achs]; positivity))
          (by norm_num)
    _ = (1 / 4 : ℝ) *
          (((Finset.univ.filter (fun a : ZMod p => a ≠ 0 ∧ m ≤ zpDist p a)).card : ℝ) *
            (4 / (2 : ℝ) ^ (2 * achsT m))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 / 4 : ℝ) * ((p : ℝ) * (4 / (2 : ℝ) ^ (2 * achsT m))) := by gcongr
    _ = (p : ℝ) / (2 : ℝ) ^ (2 * achsT m) := by ring

/-- **Equation `(11)` Frequency Split (`achs24_eq11_freq_split`):**
Separates `‖a‖_p ≥ m` (bounded by `p / 2^{2t}`) from `1 ≤ ‖a‖_p < m`, pairing `±d` via
`sum_nonzero_zmod_odd`. -/
theorem achs24_eq11_freq_split {m p : ℕ} (hp : Nat.Prime p) (hm : 16384 ≤ m)
    (hp_lo : 4 * m ^ 2 + 1 ≤ p) (hp_hi : p ≤ 8 * m ^ 2)
    (A : Finset (PHExtAlice m)) (B : Finset (PHDom m)) (hB : B.Nonempty) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (rectDisc (phNuDist m hm) (phBoolExt m) A B) ^ 2 ≤
      (p : ℝ) / (2 : ℝ) ^ (2 * achsT m) +
        ((B.card : ℝ) ^ 2 / (4 * (m : ℝ) ^ 6)) *
          (2450 * ((achsT m : ℝ) ^ 2 / (m : ℝ) ^ 2)) *
          ∑ d ∈ Finset.Icc 1 (m - 1), (d : ℝ) ^ 2 * EaB_achs m p B (d : ZMod p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hodd : p % 2 = 1 := by
    have hgt2 : 2 < p := by nlinarith
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have h10 := achs24_eq10_shift_tv_parseval hp hm hp_lo A B hB
  let S_hi : Finset (ZMod p) := Finset.univ.filter fun a : ZMod p => a ≠ 0 ∧ m ≤ zpDist p a
  let S_lo : Finset (ZMod p) := Finset.univ.filter fun a : ZMod p => a ≠ 0 ∧ zpDist p a < m
  have hpart : Finset.univ.filter (fun a : ZMod p => a ≠ 0) = S_hi ∪ S_lo := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_hi, S_lo]
    exact ⟨fun h => by by_cases hge : m ≤ zpDist p a <;> [exact Or.inl ⟨h, hge⟩; exact Or.inr ⟨h, by omega⟩],
      fun h => h.elim And.left And.left⟩
  have hdisj : Disjoint S_hi S_lo := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [Finset.mem_filter, S_hi, S_lo] at h1 h2
    omega
  rw [hpart, Finset.sum_union hdisj, mul_add] at h10
  have hhi := achs24_high_freq_sum_bound (by omega) hp_hi B hB
  have hW_lo : ∀ a : ZMod p, zpDist p a < m →
      W_achs m p a ≤ 1225 * ((achsT m : ℝ) ^ 2 / (m : ℝ) ^ 2) * (zpDist p a : ℝ) ^ 2 := by
    intro a _
    have hgeom1 : ‖(1 / (20 * (m : ℂ))) *
        ∑ u : Fin (20 * m), ep p (((u.val + 1 : ℕ) : ZMod p) * a)‖ ≤ 1 := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
      have hsum_le : ‖∑ u : Fin (20 * m), ep p (((u.val + 1 : ℕ) : ZMod p) * a)‖ ≤ 20 * (m : ℝ) := by
        calc _ ≤ ∑ _u : Fin (20 * m), (1 : ℝ) :=
              (norm_sum_le _ _).trans_eq (by simp [norm_ep])
          _ = 20 * (m : ℝ) := by simp
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      linarith
    have hpow2t : ‖(1 / (20 * (m : ℂ))) *
        ∑ u : Fin (20 * m), ep p (((u.val + 1 : ℕ) : ZMod p) * a)‖ ^ (2 * achsT m) ≤ 1 := by
      calc _ ≤ (1 : ℝ) ^ (2 * achsT m) := pow_le_pow_left₀ (norm_nonneg _) hgeom1 _
        _ = 1 := one_pow _
    have hshift : ‖ep p (((20 * m * achsT m : ℕ) : ZMod p) * a) - 1‖ ≤
        35 * (achsT m : ℝ) * (zpDist p a : ℝ) / (m : ℝ) := by
      have hb := (norm_ep_sub_one_bounds (((20 * m * achsT m : ℕ) : ZMod p) * a)).2
      have hz : (zpDist p (((20 * m * achsT m : ℕ) : ZMod p) * a) : ℝ) ≤
          20 * (m : ℝ) * (achsT m : ℝ) * (zpDist p a : ℝ) := by
        have h1 := zpDist_nat_mul_le (20 * m * achsT m) a
        have h1r : (zpDist p (((20 * m * achsT m : ℕ) : ZMod p) * a) : ℝ) ≤
            ((20 * m * achsT m : ℕ) : ℝ) * (zpDist p a : ℝ) := by exact_mod_cast h1
        simpa [Nat.cast_mul, mul_assoc] using h1r
      have hp4m : 4 * (m : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast (by omega : 4 * m ^ 2 ≤ p)
      calc ‖ep p (((20 * m * achsT m : ℕ) : ZMod p) * a) - 1‖
          ≤ 7 * (zpDist p (((20 * m * achsT m : ℕ) : ZMod p) * a) : ℝ) / (p : ℝ) := hb
        _ ≤ 7 * (20 * (m : ℝ) * (achsT m : ℝ) * (zpDist p a : ℝ)) / (p : ℝ) := by gcongr
        _ ≤ 7 * (20 * (m : ℝ) * (achsT m : ℝ) * (zpDist p a : ℝ)) / (4 * (m : ℝ) ^ 2) := by
            gcongr
        _ = 35 * (achsT m : ℝ) * (zpDist p a : ℝ) / (m : ℝ) := by
            field_simp [hm_pos.ne']; ring
    have hshift_sq : ‖ep p (((20 * m * achsT m : ℕ) : ZMod p) * a) - 1‖ ^ 2 ≤
        1225 * ((achsT m : ℝ) ^ 2 / (m : ℝ) ^ 2) * (zpDist p a : ℝ) ^ 2 := by
      calc ‖ep p (((20 * m * achsT m : ℕ) : ZMod p) * a) - 1‖ ^ 2
          ≤ (35 * (achsT m : ℝ) * (zpDist p a : ℝ) / (m : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hshift 2
        _ = 1225 * ((achsT m : ℝ) ^ 2 / (m : ℝ) ^ 2) * (zpDist p a : ℝ) ^ 2 := by ring
    dsimp only [W_achs]
    calc _ ≤ 1 * (1225 * ((achsT m : ℝ) ^ 2 / (m : ℝ) ^ 2) * (zpDist p a : ℝ) ^ 2) :=
          mul_le_mul hpow2t hshift_sq (sq_nonneg _) (by positivity)
      _ = 1225 * ((achsT m : ℝ) ^ 2 / (m : ℝ) ^ 2) * (zpDist p a : ℝ) ^ 2 := one_mul _
  have hm_le_half : m ≤ p / 2 := by
    have h16 : 2 * m ≤ 4 * m ^ 2 + 1 := by nlinarith
    have h2m : 2 * m ≤ p := le_trans h16 hp_lo
    omega
  have hlo_sum :
      (∑ a ∈ S_lo, EaB_achs m p B a * W_achs m p a) ≤
      (2450 * ((achsT m : ℝ) ^ 2 / (m : ℝ) ^ 2)) *
        ∑ d ∈ Finset.Icc 1 (m - 1), (d : ℝ) ^ 2 * EaB_achs m p B (d : ZMod p) := by
    have hrew :
        (∑ a ∈ S_lo, EaB_achs m p B a * W_achs m p a) =
        ∑ a ∈ Finset.univ.filter (fun a : ZMod p => a ≠ 0),
          if zpDist p a < m then EaB_achs m p B a * W_achs m p a else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext a
      simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hrew, sum_nonzero_zmod_odd hodd]
    have hsplit : Finset.Icc 1 (p / 2) = Finset.Icc 1 (m - 1) ∪ Finset.Icc m (p / 2) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj_d : Disjoint (Finset.Icc 1 (m - 1)) (Finset.Icc m (p / 2)) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj_d]
    have hhigh0 :
        (∑ d ∈ Finset.Icc m (p / 2),
          ((if zpDist p (d : ZMod p) < m then EaB_achs m p B (d : ZMod p) * W_achs m p (d : ZMod p)
            else 0) +
           (if zpDist p (-(d : ZMod p)) < m then
              EaB_achs m p B (-(d : ZMod p)) * W_achs m p (-(d : ZMod p))
            else 0))) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hd_mem := Finset.mem_Icc.mp hd
      have h2d : 2 * d ≤ p := by omega
      have hzp : zpDist p (d : ZMod p) = d := zpDist_natCast_of_two_mul_le h2d
      rw [zpDist_neg, hzp]
      simp [show ¬ d < m by omega]
    rw [hhigh0, add_zero, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_mem := Finset.mem_Icc.mp hd
    have h2d : 2 * d ≤ p := by omega
    have hzp : zpDist p (d : ZMod p) = d := zpDist_natCast_of_two_mul_le h2d
    have hlt : zpDist p (d : ZMod p) < m := by rw [hzp]; omega
    have hlt_neg : zpDist p (-(d : ZMod p)) < m := by rw [zpDist_neg]; exact hlt
    simp only [hlt, hlt_neg, ↓reduceIte, EaB_achs_neg, W_achs_neg]
    have hW := hW_lo (d : ZMod p) hlt
    rw [hzp] at hW
    have hEa_nn : 0 ≤ EaB_achs m p B (d : ZMod p) := EaB_achs_nonneg m p B _
    nlinarith
  have hmul_lo :
      ((B.card : ℝ) ^ 2 / (4 * (m : ℝ) ^ 6)) * ∑ a ∈ S_lo, EaB_achs m p B a * W_achs m p a ≤
      ((B.card : ℝ) ^ 2 / (4 * (m : ℝ) ^ 6)) * (2450 * ((achsT m : ℝ) ^ 2 / (m : ℝ) ^ 2)) *
        ∑ d ∈ Finset.Icc 1 (m - 1), (d : ℝ) ^ 2 * EaB_achs m p B (d : ZMod p) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlo_sum (by positivity)
  linarith

/-! ## Section 3: Repaired `Lemma 12` (`[ACHS24-E3]`) & Dyadic Discrepancy Bound -/

-- Helper: indicator function `B_{y₁} : ZMod p → ℂ` for fiber `{y₂ ∈ [m²] : (y₁, y₂) ∈ B}`.
private noncomputable def fiberInd {m p : ℕ} (B : Finset (PHDom m)) (y1 : Fin m) (w : ZMod p) : ℂ :=
  by classical
     exact if ∃ y2 : Fin (m ^ 2), (y1, y2) ∈ B ∧ ((y2.val + 1 : ℕ) : ZMod p) = w then 1 else 0

private theorem sum_fiberInd_ep {m p : ℕ} [NeZero p] (hm2 : m ^ 2 < p)
    (B : Finset (PHDom m)) (y1 : Fin m) (a : ZMod p) :
    (∑ w : ZMod p, fiberInd B y1 w * ep p (a * w)) =
      ∑ y2 ∈ Finset.univ.filter (fun y2 : Fin (m ^ 2) => (y1, y2) ∈ B),
        ep p (a * ((y2.val + 1 : ℕ) : ZMod p)) := by
  classical
  let emb : Fin (m ^ 2) ↪ ZMod p :=
    ⟨fun y2 => ((y2.val + 1 : ℕ) : ZMod p), fun u v huv => by
      have hu : u.val + 1 < p := lt_of_le_of_lt u.isLt hm2
      have hv : v.val + 1 < p := lt_of_le_of_lt v.isLt hm2
      have hval := congrArg ZMod.val huv
      rw [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] at hval
      exact Fin.ext (by omega)⟩
  let S : Finset (Fin (m ^ 2)) := Finset.univ.filter fun y2 : Fin (m ^ 2) => (y1, y2) ∈ B
  have hcongr : ∀ w : ZMod p,
      fiberInd B y1 w * ep p (a * w) = if w ∈ S.map emb then ep p (a * w) else 0 := by
    intro w
    dsimp only [fiberInd]
    by_cases hw : w ∈ S.map emb
    · obtain ⟨y2, hy2, rfl⟩ := Finset.mem_map.mp hw
      have hex : ∃ y2' : Fin (m ^ 2), (y1, y2') ∈ B ∧ ((y2'.val + 1 : ℕ) : ZMod p) = emb y2 :=
        ⟨y2, (Finset.mem_filter.mp hy2).2, rfl⟩
      dsimp only [emb] at hw hex ⊢
      simp only [hex, hw, ↓reduceIte, one_mul]
    · have hnex : ¬ ∃ y2' : Fin (m ^ 2), (y1, y2') ∈ B ∧ ((y2'.val + 1 : ℕ) : ZMod p) = w := by
        rintro ⟨y2', hy2', rfl⟩
        exact hw (Finset.mem_map.mpr ⟨y2', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy2'⟩, rfl⟩)
      simp only [hnex, hw, ↓reduceIte, zero_mul]
  simp_rw [hcongr, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_map]
  rfl

private theorem parseval_fiberInd_le_one {m p : ℕ} [NeZero p] (B : Finset (PHDom m)) (y1 : Fin m) :
    ∑ a : ZMod p, ‖fourierCoeff p (fiberInd B y1) a‖ ^ 2 ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  rw [← fourier_parseval (p := p) (fiberInd B y1)]
  have hpt : ∀ w : ZMod p, ‖fiberInd B y1 w‖ ^ 2 ≤ 1 := fun w => by
    dsimp only [fiberInd]
    split_ifs <;> norm_num
  calc (1 / (p : ℝ)) * ∑ w : ZMod p, ‖fiberInd B y1 w‖ ^ 2
      ≤ (1 / (p : ℝ)) * ∑ _w : ZMod p, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hpt w) (by positivity)
    _ = (1 / (p : ℝ)) * (p : ℝ) := by simp [ZMod.card]
    _ = 1 := by field_simp [hp_pos.ne']

/-- **`[ACHS24-E3]` Repaired `ACHS24` `Lemma 12` (`achs24_lemma12_EaB_interval_sum`):**
For `m ≥ 2`, prime `p ∈ [4 m² + 1, 8 m²]` (`2 m² < p`), `1 ≤ L ≤ U < m`, and nonempty
`B ⊆ [m] × [m²]`,
`∑_{a ∈ [L, U]} E_a(B) ≤ 9 p² m² H_m / (|B|² L)`,
proved directly via `∑_y max_{a ∈ [L, U]}` + Parseval over `ZMod p`. -/
theorem achs24_lemma12_EaB_interval_sum {m p L U : ℕ} (hp : Nat.Prime p) (hm : 2 ≤ m)
    (hp_lo : 4 * m ^ 2 + 1 ≤ p) (hp_hi : p ≤ 8 * m ^ 2)
    (hL : 1 ≤ L) (hLU : L ≤ U) (hUm : U < m)
    (B : Finset (PHDom m)) (hB : B.Nonempty) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (∑ a ∈ Finset.Icc L U, EaB_achs m p B (a : ZMod p)) ≤
      9 * (p : ℝ) ^ 2 * (m : ℝ) ^ 2 * harmonicSum m / ((B.card : ℝ) ^ 2 * (L : ℝ)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hm2_lt_p : m ^ 2 < p := by nlinarith
  have hm_lt_p : m < p := by nlinarith
  -- Step 1: Express `E_a(B)` via `fourierCoeff p (fiberInd B y1) a`.
  have hEa_eq : ∀ a : ZMod p,
      EaB_achs m p B a =
      ((p : ℝ) ^ 2 / (B.card : ℝ) ^ 2) *
        ∑ y1 : Fin m, ∑ y1' : Fin m,
          (((1 / (m : ℂ)) *
              ∑ x1 : Fin m, ep p (a * (((phPos1 y1 - phPos1 y1') * phPos1 x1 : ℤ) : ZMod p))) *
            (fourierCoeff p (fiberInd B y1) a * star (fourierCoeff p (fiberInd B y1') a))).re := by
    intro a
    have hinner_eq : ∀ x1 : Fin m,
        (1 / (B.card : ℂ)) * ∑ y ∈ B, ep p (a * (phInner x1 y : ZMod p)) =
        ((p : ℂ) / (B.card : ℂ)) *
          ∑ y1 : Fin m,
            ep p (a * ((phPos1 y1 * phPos1 x1 : ℤ) : ZMod p)) * fourierCoeff p (fiberInd B y1) a := by
      intro x1
      have hfib :
          (∑ y ∈ B, ep p (a * (phInner x1 y : ZMod p))) =
          ∑ y1 : Fin m,
            ep p (a * ((phPos1 y1 * phPos1 x1 : ℤ) : ZMod p)) *
              ∑ y2 ∈ Finset.univ.filter (fun y2 : Fin (m ^ 2) => (y1, y2) ∈ B),
                ep p (a * ((y2.val + 1 : ℕ) : ZMod p)) := by
        have h1 :
            (∑ y ∈ B, ep p (a * (phInner x1 y : ZMod p))) =
            ∑ y1 : Fin m, ∑ y2 ∈ Finset.univ.filter (fun y2 : Fin (m ^ 2) => (y1, y2) ∈ B),
              ep p (a * (phInner x1 (y1, y2) : ZMod p)) := by
          have h2 :
              (∑ y ∈ B, ep p (a * (phInner x1 y : ZMod p))) =
              ∑ y : PHDom m, if y ∈ B then ep p (a * (phInner x1 y : ZMod p)) else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [h2, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun y1 _ => ?_
          rw [← Finset.sum_filter]
        rw [h1]
        refine Finset.sum_congr rfl fun y1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y2 _ => ?_
        have harg : a * (phInner x1 (y1, y2) : ZMod p) =
            a * ((phPos1 y1 * phPos1 x1 : ℤ) : ZMod p) +
              a * ((y2.val + 1 : ℕ) : ZMod p) := by
          dsimp only [phInner, phPos2]
          push_cast; ring
        rw [harg, ep_add]
      have hfc : ∀ y1 : Fin m,
          (∑ y2 ∈ Finset.univ.filter (fun y2 : Fin (m ^ 2) => (y1, y2) ∈ B),
            ep p (a * ((y2.val + 1 : ℕ) : ZMod p))) =
          (p : ℂ) * fourierCoeff p (fiberInd B y1) a := by
        intro y1
        rw [← sum_fiberInd_ep hm2_lt_p B y1 a]
        dsimp only [fourierCoeff]
        field_simp [show (p : ℂ) ≠ 0 by exact_mod_cast hp.ne_zero]
      rw [hfib]
      simp_rw [hfc]
      calc (1 / (B.card : ℂ)) *
            ∑ y1 : Fin m, ep p (a * ((phPos1 y1 * phPos1 x1 : ℤ) : ZMod p)) *
              ((p : ℂ) * fourierCoeff p (fiberInd B y1) a)
          = ∑ y1 : Fin m, ((p : ℂ) / (B.card : ℂ)) *
              (ep p (a * ((phPos1 y1 * phPos1 x1 : ℤ) : ZMod p)) *
                fourierCoeff p (fiberInd B y1) a) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y1 _ => ?_; ring
        _ = ((p : ℂ) / (B.card : ℂ)) *
              ∑ y1 : Fin m, ep p (a * ((phPos1 y1 * phPos1 x1 : ℤ) : ZMod p)) *
                fourierCoeff p (fiberInd B y1) a := (Finset.mul_sum _ _ _).symm
    have hnorm_sq : ∀ x1 : Fin m,
        ‖(1 / (B.card : ℂ)) * ∑ y ∈ B, ep p (a * (phInner x1 y : ZMod p))‖ ^ 2 =
        ((p : ℝ) ^ 2 / (B.card : ℝ) ^ 2) *
          (∑ y1 : Fin m, ∑ y1' : Fin m,
            ep p (a * (((phPos1 y1 - phPos1 y1') * phPos1 x1 : ℤ) : ZMod p)) *
              (fourierCoeff p (fiberInd B y1) a * star (fourierCoeff p (fiberInd B y1') a))).re := by
      intro x1
      rw [hinner_eq x1, norm_mul, mul_pow, norm_div, Complex.norm_natCast, Complex.norm_natCast,
        div_pow]
      congr 1
      set z : ℂ := ∑ y1 : Fin m,
        ep p (a * ((phPos1 y1 * phPos1 x1 : ℤ) : ZMod p)) * fourierCoeff p (fiberInd B y1) a
      have hmul : (z * star z).re = ‖z‖ ^ 2 := by
        change (z * starRingEnd ℂ z).re = ‖z‖ ^ 2
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [← hmul]
      congr 1
      dsimp only [z]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y1' _ => ?_
      rw [star_mul', star_ep]
      have heq_ep : ep p (a * ((phPos1 y1 * phPos1 x1 : ℤ) : ZMod p)) *
          ep p (-(a * ((phPos1 y1' * phPos1 x1 : ℤ) : ZMod p))) =
          ep p (a * (((phPos1 y1 - phPos1 y1') * phPos1 x1 : ℤ) : ZMod p)) := by
        rw [← ep_add]
        congr 1
        push_cast; ring
      calc ep p (a * ((phPos1 y1 * phPos1 x1 : ℤ) : ZMod p)) * fourierCoeff p (fiberInd B y1) a *
            (ep p (-(a * ((phPos1 y1' * phPos1 x1 : ℤ) : ZMod p))) *
              star (fourierCoeff p (fiberInd B y1') a))
          = (ep p (a * ((phPos1 y1 * phPos1 x1 : ℤ) : ZMod p)) *
              ep p (-(a * ((phPos1 y1' * phPos1 x1 : ℤ) : ZMod p)))) *
              (fourierCoeff p (fiberInd B y1) a * star (fourierCoeff p (fiberInd B y1') a)) := by
            ring
        _ = ep p (a * (((phPos1 y1 - phPos1 y1') * phPos1 x1 : ℤ) : ZMod p)) *
              (fourierCoeff p (fiberInd B y1) a * star (fourierCoeff p (fiberInd B y1') a)) := by
            rw [heq_ep]
    dsimp only [EaB_achs]
    simp_rw [hnorm_sq, ← Finset.mul_sum]
    rw [← Complex.re_sum]
    have hswap :
        (∑ x1 : Fin m, ∑ y1 : Fin m, ∑ y1' : Fin m,
          ep p (a * (((phPos1 y1 - phPos1 y1') * phPos1 x1 : ℤ) : ZMod p)) *
            (fourierCoeff p (fiberInd B y1) a * star (fourierCoeff p (fiberInd B y1') a))) =
        ∑ y1 : Fin m, ∑ y1' : Fin m,
          (∑ x1 : Fin m, ep p (a * (((phPos1 y1 - phPos1 y1') * phPos1 x1 : ℤ) : ZMod p))) *
            (fourierCoeff p (fiberInd B y1) a * star (fourierCoeff p (fiberInd B y1') a)) := by
      rw [Finset.sum_comm]
      have h2 : ∀ y1 : Fin m,
          (∑ x1 : Fin m, ∑ y1' : Fin m,
            ep p (a * (((phPos1 y1 - phPos1 y1') * phPos1 x1 : ℤ) : ZMod p)) *
              (fourierCoeff p (fiberInd B y1) a * star (fourierCoeff p (fiberInd B y1') a))) =
          ∑ y1' : Fin m,
            (∑ x1 : Fin m, ep p (a * (((phPos1 y1 - phPos1 y1') * phPos1 x1 : ℤ) : ZMod p))) *
              (fourierCoeff p (fiberInd B y1) a * star (fourierCoeff p (fiberInd B y1') a)) := by
        intro y1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y1' _ => ?_
        rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun y1 _ => h2 y1
    have hre_mul :
        (1 / (m : ℝ)) *
          (∑ y1 : Fin m, ∑ y1' : Fin m,
            (∑ x1 : Fin m, ep p (a * (((phPos1 y1 - phPos1 y1') * phPos1 x1 : ℤ) : ZMod p))) *
              (fourierCoeff p (fiberInd B y1) a * star (fourierCoeff p (fiberInd B y1') a))).re =
        ∑ y1 : Fin m, ∑ y1' : Fin m,
          (((1 / (m : ℂ)) *
              ∑ x1 : Fin m, ep p (a * (((phPos1 y1 - phPos1 y1') * phPos1 x1 : ℤ) : ZMod p))) *
            (fourierCoeff p (fiberInd B y1) a * star (fourierCoeff p (fiberInd B y1') a))).re := by
      have hcast : ((1 / (m : ℝ) : ℝ) : ℂ) = 1 / (m : ℂ) := by push_cast; rfl
      rw [← Complex.re_ofReal_mul, hcast, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun y1 _ => ?_
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun y1' _ => ?_
      congr 1; ring
    rw [hswap]
    rw [show (1 / (m : ℝ)) * (((p : ℝ) ^ 2 / (B.card : ℝ) ^ 2) *
        (∑ y1 : Fin m, ∑ y1' : Fin m,
          (∑ x1 : Fin m, ep p (a * (((phPos1 y1 - phPos1 y1') * phPos1 x1 : ℤ) : ZMod p))) *
            (fourierCoeff p (fiberInd B y1) a * star (fourierCoeff p (fiberInd B y1') a))).re) =
      ((p : ℝ) ^ 2 / (B.card : ℝ) ^ 2) * ((1 / (m : ℝ)) *
        (∑ y1 : Fin m, ∑ y1' : Fin m,
          (∑ x1 : Fin m, ep p (a * (((phPos1 y1 - phPos1 y1') * phPos1 x1 : ℤ) : ZMod p))) *
            (fourierCoeff p (fiberInd B y1) a * star (fourierCoeff p (fiberInd B y1') a))).re) by ring]
    rw [hre_mul]
  -- Step 2: Sum over `a ∈ [L, U]`, swap `(y1, y1')` outside, and apply `M(d)` + Parseval.
  let M : ℤ → ℝ := fun d =>
    Finset.sup' (Finset.Icc L U) ⟨L, Finset.mem_Icc.mpr ⟨le_rfl, hLU⟩⟩
      (fun a => ‖(1 / (m : ℂ)) * ∑ x1 : Fin m, ep p ((a : ZMod p) * ((d * phPos1 x1 : ℤ) : ZMod p))‖)
  have hsum_LU :
      (∑ a ∈ Finset.Icc L U, EaB_achs m p B (a : ZMod p)) ≤
      ((p : ℝ) ^ 2 / (B.card : ℝ) ^ 2) *
        ∑ y1 : Fin m, ∑ y1' : Fin m, M (phPos1 y1 - phPos1 y1') := by
    simp_rw [hEa_eq, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ a ∈ Finset.Icc L U, ∑ y1 : Fin m, ∑ y1' : Fin m,
            (((1 / (m : ℂ)) *
                ∑ x1 : Fin m, ep p ((a : ZMod p) * (((phPos1 y1 - phPos1 y1') * phPos1 x1 : ℤ) : ZMod p))) *
              (fourierCoeff p (fiberInd B y1) (a : ZMod p) *
                star (fourierCoeff p (fiberInd B y1') (a : ZMod p)))).re
        = ∑ y1 : Fin m, ∑ y1' : Fin m, ∑ a ∈ Finset.Icc L U,
            (((1 / (m : ℂ)) *
                ∑ x1 : Fin m, ep p ((a : ZMod p) * (((phPos1 y1 - phPos1 y1') * phPos1 x1 : ℤ) : ZMod p))) *
              (fourierCoeff p (fiberInd B y1) (a : ZMod p) *
                star (fourierCoeff p (fiberInd B y1') (a : ZMod p)))).re := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y1 _ => Finset.sum_comm
      _ ≤ ∑ y1 : Fin m, ∑ y1' : Fin m, M (phPos1 y1 - phPos1 y1') := by
          refine Finset.sum_le_sum fun y1 _ => Finset.sum_le_sum fun y1' _ => ?_
          have hpt : ∀ a ∈ Finset.Icc L U,
              (((1 / (m : ℂ)) *
                  ∑ x1 : Fin m, ep p ((a : ZMod p) * (((phPos1 y1 - phPos1 y1') * phPos1 x1 : ℤ) : ZMod p))) *
                (fourierCoeff p (fiberInd B y1) (a : ZMod p) *
                  star (fourierCoeff p (fiberInd B y1') (a : ZMod p)))).re ≤
              M (phPos1 y1 - phPos1 y1') *
                ((1 / 2 : ℝ) * (‖fourierCoeff p (fiberInd B y1) (a : ZMod p)‖ ^ 2 +
                  ‖fourierCoeff p (fiberInd B y1') (a : ZMod p)‖ ^ 2)) := by
            intro a ha
            have hM : ‖(1 / (m : ℂ)) *
                ∑ x1 : Fin m, ep p ((a : ZMod p) * (((phPos1 y1 - phPos1 y1') * phPos1 x1 : ℤ) : ZMod p))‖ ≤
                M (phPos1 y1 - phPos1 y1') :=
              Finset.le_sup' (s := Finset.Icc L U) (fun b : ℕ => ‖(1 / (m : ℂ)) *
                ∑ x1 : Fin m, ep p ((b : ZMod p) * (((phPos1 y1 - phPos1 y1') * phPos1 x1 : ℤ) : ZMod p))‖) ha
            have hre : ∀ z : ℂ, z.re ≤ ‖z‖ := Complex.re_le_norm
            have h2ab :
                ‖fourierCoeff p (fiberInd B y1) (a : ZMod p)‖ *
                  ‖fourierCoeff p (fiberInd B y1') (a : ZMod p)‖ ≤
                (1 / 2 : ℝ) * (‖fourierCoeff p (fiberInd B y1) (a : ZMod p)‖ ^ 2 +
                  ‖fourierCoeff p (fiberInd B y1') (a : ZMod p)‖ ^ 2) := by
              nlinarith [sq_nonneg (‖fourierCoeff p (fiberInd B y1) (a : ZMod p)‖ -
                ‖fourierCoeff p (fiberInd B y1') (a : ZMod p)‖)]
            calc (((1 / (m : ℂ)) *
                    ∑ x1 : Fin m, ep p ((a : ZMod p) * (((phPos1 y1 - phPos1 y1') * phPos1 x1 : ℤ) : ZMod p))) *
                  (fourierCoeff p (fiberInd B y1) (a : ZMod p) *
                    star (fourierCoeff p (fiberInd B y1') (a : ZMod p)))).re
                ≤ ‖((1 / (m : ℂ)) *
                      ∑ x1 : Fin m, ep p ((a : ZMod p) * (((phPos1 y1 - phPos1 y1') * phPos1 x1 : ℤ) : ZMod p))) *
                    (fourierCoeff p (fiberInd B y1) (a : ZMod p) *
                      star (fourierCoeff p (fiberInd B y1') (a : ZMod p)))‖ := hre _
              _ = ‖(1 / (m : ℂ)) *
                      ∑ x1 : Fin m, ep p ((a : ZMod p) * (((phPos1 y1 - phPos1 y1') * phPos1 x1 : ℤ) : ZMod p))‖ *
                    (‖fourierCoeff p (fiberInd B y1) (a : ZMod p)‖ *
                      ‖fourierCoeff p (fiberInd B y1') (a : ZMod p)‖) := by
                  simp only [norm_mul, norm_star]
              _ ≤ M (phPos1 y1 - phPos1 y1') *
                    ((1 / 2 : ℝ) * (‖fourierCoeff p (fiberInd B y1) (a : ZMod p)‖ ^ 2 +
                      ‖fourierCoeff p (fiberInd B y1') (a : ZMod p)‖ ^ 2)) :=
                  mul_le_mul hM h2ab (by positivity) (le_trans (norm_nonneg _) hM)
          have hIcc_inj : ∀ z1 ∈ Finset.Icc L U, ∀ z2 ∈ Finset.Icc L U,
              (z1 : ZMod p) = (z2 : ZMod p) → z1 = z2 := by
            intro z1 hz1 z2 hz2 heq
            have h1 : z1 < p := lt_of_le_of_lt (Finset.mem_Icc.mp hz1).2 (lt_trans hUm hm_lt_p)
            have h2 : z2 < p := lt_of_le_of_lt (Finset.mem_Icc.mp hz2).2 (lt_trans hUm hm_lt_p)
            have hv := congrArg ZMod.val heq
            rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
            exact hv
          have hsub_le : ∀ y0 : Fin m,
              (∑ a ∈ Finset.Icc L U, ‖fourierCoeff p (fiberInd B y0) (a : ZMod p)‖ ^ 2) ≤ 1 := by
            intro y0
            have hmap :
                (∑ a ∈ Finset.Icc L U, ‖fourierCoeff p (fiberInd B y0) (a : ZMod p)‖ ^ 2) =
                ∑ z ∈ (Finset.Icc L U).image (fun a : ℕ => (a : ZMod p)),
                  ‖fourierCoeff p (fiberInd B y0) z‖ ^ 2 :=
              (Finset.sum_image (f := fun z : ZMod p =>
                ‖fourierCoeff p (fiberInd B y0) z‖ ^ 2) hIcc_inj).symm
            rw [hmap]
            calc ∑ z ∈ (Finset.Icc L U).image (fun a : ℕ => (a : ZMod p)),
                  ‖fourierCoeff p (fiberInd B y0) z‖ ^ 2
                ≤ ∑ z : ZMod p, ‖fourierCoeff p (fiberInd B y0) z‖ ^ 2 :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
              _ ≤ 1 := parseval_fiberInd_le_one B y0
          have hM_nn : 0 ≤ M (phPos1 y1 - phPos1 y1') :=
            le_trans (norm_nonneg _) (Finset.le_sup' (s := Finset.Icc L U) (fun b : ℕ => ‖(1 / (m : ℂ)) *
              ∑ x1 : Fin m, ep p ((b : ZMod p) * (((phPos1 y1 - phPos1 y1') * phPos1 x1 : ℤ) : ZMod p))‖)
              (Finset.mem_Icc.mpr ⟨le_rfl, hLU⟩))
          calc ∑ a ∈ Finset.Icc L U, _
              ≤ ∑ a ∈ Finset.Icc L U, M (phPos1 y1 - phPos1 y1') *
                  ((1 / 2 : ℝ) * (‖fourierCoeff p (fiberInd B y1) (a : ZMod p)‖ ^ 2 +
                    ‖fourierCoeff p (fiberInd B y1') (a : ZMod p)‖ ^ 2)) :=
                Finset.sum_le_sum hpt
            _ = M (phPos1 y1 - phPos1 y1') *
                  ((1 / 2 : ℝ) * ((∑ a ∈ Finset.Icc L U, ‖fourierCoeff p (fiberInd B y1) (a : ZMod p)‖ ^ 2) +
                    (∑ a ∈ Finset.Icc L U, ‖fourierCoeff p (fiberInd B y1') (a : ZMod p)‖ ^ 2))) := by
                rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
            _ ≤ M (phPos1 y1 - phPos1 y1') * ((1 / 2 : ℝ) * (1 + 1)) := by
                gcongr
                · exact hsub_le y1
                · exact hsub_le y1'
            _ = M (phPos1 y1 - phPos1 y1') := by ring
  -- Step 3: Reindex `(y₁, y₁')` by difference `d = y₁ - y₁' ∈ [-m, m]`.
  have hM_nn : ∀ d : ℤ, 0 ≤ M d := fun d =>
    le_trans (norm_nonneg _) (Finset.le_sup' (s := Finset.Icc L U) (fun b : ℕ => ‖(1 / (m : ℂ)) *
      ∑ x1 : Fin m, ep p ((b : ZMod p) * ((d * phPos1 x1 : ℤ) : ZMod p))‖)
      (Finset.mem_Icc.mpr ⟨le_rfl, hLU⟩))
  have hsum_diff :
      (∑ y1 : Fin m, ∑ y1' : Fin m, M (phPos1 y1 - phPos1 y1')) ≤
      (m : ℝ) * ∑ d ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), M d := by
    have hsplit : ∀ y1' : Fin m,
        (∑ y1 : Fin m, M (phPos1 y1 - phPos1 y1')) ≤
        ∑ d ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), M d := by
      intro y1'
      let φ : Fin m → ℤ := fun y1 => phPos1 y1 - phPos1 y1'
      have hinj : Function.Injective φ := by
        intro u v huv
        dsimp only [φ, phPos1] at huv
        exact Fin.ext (by omega)
      have hsub : (Finset.univ : Finset (Fin m)).image φ ⊆ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
        intro d hd
        obtain ⟨y1, _, rfl⟩ := Finset.mem_image.mp hd
        have h1 := phPos1_bounds y1
        have h2 := phPos1_bounds y1'
        exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
      calc (∑ y1 : Fin m, M (phPos1 y1 - phPos1 y1'))
          = ∑ d ∈ (Finset.univ : Finset (Fin m)).image φ, M d :=
            (Finset.sum_image (fun u _ v _ h => hinj h)).symm
        _ ≤ ∑ d ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), M d :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => hM_nn d
    rw [Finset.sum_comm]
    calc ∑ y1' : Fin m, ∑ y1 : Fin m, M (phPos1 y1 - phPos1 y1')
        ≤ ∑ _y1' : Fin m, ∑ d ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), M d :=
          Finset.sum_le_sum fun y1' _ => hsplit y1'
      _ = (m : ℝ) * ∑ d ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), M d := by simp
  -- Step 4: Bound `M 0 ≤ 1`, `M (-d) = M d`, and `M d ≤ 4 * m / (L * d)` for `1 ≤ d ≤ m`.
  have hM_zero : M 0 ≤ 1 := by
    dsimp only [M]
    refine Finset.sup'_le _ _ fun a _ => ?_
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hnorm : ‖∑ x1 : Fin m, ep p ((a : ZMod p) * (((0 : ℤ) * phPos1 x1 : ℤ) : ZMod p))‖ =
        (m : ℝ) := by
      simp [ep_zero]
    rw [hnorm]
    field_simp [hm_pos.ne']
    norm_num
  have hM_neg : ∀ d : ℤ, M (-d) = M d := by
    intro d
    dsimp only [M]
    congr 1
    ext a
    have hstar :
        (1 / (m : ℂ)) * ∑ x1 : Fin m, ep p ((a : ZMod p) * ((-d * phPos1 x1 : ℤ) : ZMod p)) =
        star ((1 / (m : ℂ)) * ∑ x1 : Fin m, ep p ((a : ZMod p) * ((d * phPos1 x1 : ℤ) : ZMod p))) := by
      have hc : star (1 / (m : ℂ)) = 1 / (m : ℂ) := by simp
      rw [star_mul', hc, star_sum]
      congr 1
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [star_ep]
      congr 1; push_cast; ring
    rw [hstar, norm_star]
  have hM_pos_d : ∀ d : ℕ, 1 ≤ d → d ≤ m →
      M (d : ℤ) ≤ 4 * (m : ℝ) / ((L : ℝ) * (d : ℝ)) := by
    intro d hd1 hdm
    dsimp only [M]
    refine Finset.sup'_le _ _ fun a ha => ?_
    obtain ⟨haL, haU⟩ := Finset.mem_Icc.mp ha
    have had_pos : 1 ≤ a * d := Nat.mul_pos (by omega) hd1
    have had_lt : a * d < m ^ 2 := by
      have ha_lt : a < m := lt_of_le_of_lt haU hUm
      calc a * d ≤ a * m := Nat.mul_le_mul_left a hdm
        _ < m * m := Nat.mul_lt_mul_of_pos_right ha_lt (by omega)
        _ = m ^ 2 := by ring
    have had_2 : 2 * (a * d) ≤ p := by omega
    have had_ne : ((a * d : ℕ) : ZMod p) ≠ 0 := by
      rw [← zpDist_pos_iff, zpDist_natCast_of_two_mul_le had_2]
      exact had_pos
    have hzp_eq : zpDist p ((a * d : ℕ) : ZMod p) = a * d :=
      zpDist_natCast_of_two_mul_le had_2
    have hrew :
        (∑ x1 : Fin m, ep p ((a : ZMod p) * (((d : ℤ) * phPos1 x1 : ℤ) : ZMod p))) =
        ∑ x1 : Fin m, ep p (((x1.val + 1 : ℕ) : ZMod p) * ((a * d : ℕ) : ZMod p)) := by
      refine Finset.sum_congr rfl fun x1 _ => ?_
      congr 1; dsimp only [phPos1]; push_cast; ring
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, hrew]
    have hgb := (norm_geom_sum_ep_bounds m had_ne).2
    rw [hzp_eq] at hgb
    have hp8 : (p : ℝ) ≤ 8 * (m : ℝ) ^ 2 := by exact_mod_cast hp_hi
    have had_ge : (L : ℝ) * (d : ℝ) ≤ ((a * d : ℕ) : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast haL) (Nat.cast_nonneg _)
    have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    calc (1 / (m : ℝ)) * ‖∑ x1 : Fin m, ep p (((x1.val + 1 : ℕ) : ZMod p) * ((a * d : ℕ) : ZMod p))‖
        ≤ (1 / (m : ℝ)) * ((p : ℝ) / (2 * ((a * d : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hgb (by positivity)
      _ ≤ (1 / (m : ℝ)) * (8 * (m : ℝ) ^ 2 / (2 * ((L : ℝ) * (d : ℝ)))) := by
          gcongr
      _ = 4 * (m : ℝ) / ((L : ℝ) * (d : ℝ)) := by
          field_simp [hm_pos.ne', hL_pos.ne', hdR_pos.ne']; ring
  -- Step 5: Combine symmetric `d ∈ [-m, m]` sum into `9 * m * harmonicSum m / L`.
  have hsym_sum :
      (∑ d ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), M d) ≤
      9 * (m : ℝ) * harmonicSum m / (L : ℝ) := by
    let Spos : Finset ℤ := Finset.Icc 1 (m : ℤ)
    let Sneg : Finset ℤ := Finset.Icc (-(m : ℤ)) (-1)
    have hpart : Finset.Icc (-(m : ℤ)) (m : ℤ) = insert 0 (Spos ∪ Sneg) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Spos, Sneg]; omega
    have h0_nmem : (0 : ℤ) ∉ Spos ∪ Sneg := by
      simp only [Finset.mem_union, Finset.mem_Icc, Spos, Sneg]; omega
    have hdisj : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [Finset.mem_Icc, Spos, Sneg] at h1 h2; omega
    rw [hpart, Finset.sum_insert h0_nmem, Finset.sum_union hdisj]
    have hneg_eq : (∑ d ∈ Sneg, M d) = ∑ d ∈ Spos, M d := by
      refine Finset.sum_bij (fun d _ => -d) ?_ ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_Icc, Spos, Sneg] at hd ⊢; omega
      · intro _ _ _ _ h; omega
      · intro d hd; exact ⟨-d, by simp only [Finset.mem_Icc, Spos, Sneg] at hd ⊢; omega, neg_neg d⟩
      · intro d _; exact (hM_neg d).symm
    have hpos_eq : (∑ d ∈ Spos, M d) = ∑ d ∈ Finset.Icc 1 m, M (d : ℤ) := by
      refine Finset.sum_bij (fun d hd => d.toNat) ?_ ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_Icc, Spos] at hd ⊢; omega
      · intro d1 hd1 d2 hd2 h
        have h1 := (Finset.mem_Icc.mp hd1).1
        have h2 := (Finset.mem_Icc.mp hd2).1
        omega
      · intro d hd
        have hd' := Finset.mem_Icc.mp hd
        refine ⟨(d : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_natCast d⟩
      · intro d hd
        have h1 := (Finset.mem_Icc.mp hd).1
        rw [Int.toNat_of_nonneg (by omega)]
    have hpos_le : (∑ d ∈ Finset.Icc 1 m, M (d : ℤ)) ≤
        (4 * (m : ℝ) / (L : ℝ)) * harmonicSum m := by
      calc ∑ d ∈ Finset.Icc 1 m, M (d : ℤ)
          ≤ ∑ d ∈ Finset.Icc 1 m, (4 * (m : ℝ) / (L : ℝ)) * (1 / (d : ℝ)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd' := Finset.mem_Icc.mp hd
            have hb := hM_pos_d d hd'.1 hd'.2
            linarith [show 4 * (m : ℝ) / ((L : ℝ) * (d : ℝ)) =
              (4 * (m : ℝ) / (L : ℝ)) * (1 / (d : ℝ)) by ring]
        _ = (4 * (m : ℝ) / (L : ℝ)) * harmonicSum m := by
            rw [← Finset.mul_sum]; rfl
    have hH1 : 1 ≤ harmonicSum m := one_le_harmonicSum (by omega)
    have hL_le_m : (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt (lt_of_le_of_lt hLU hUm)
    have h1_le : (1 : ℝ) ≤ (m : ℝ) * harmonicSum m / (L : ℝ) := by
      rw [one_le_div hL_pos]
      nlinarith
    rw [hneg_eq, hpos_eq]
    calc M 0 + (∑ d ∈ Finset.Icc 1 m, M (d : ℤ) + ∑ d ∈ Finset.Icc 1 m, M (d : ℤ))
        ≤ 1 + 2 * ((4 * (m : ℝ) / (L : ℝ)) * harmonicSum m) := by linarith
      _ ≤ (m : ℝ) * harmonicSum m / (L : ℝ) +
            8 * ((m : ℝ) * harmonicSum m / (L : ℝ)) := by
          have heq : 2 * ((4 * (m : ℝ) / (L : ℝ)) * harmonicSum m) =
              8 * ((m : ℝ) * harmonicSum m / (L : ℝ)) := by ring
          linarith
      _ = 9 * (m : ℝ) * harmonicSum m / (L : ℝ) := by ring
  calc ∑ a ∈ Finset.Icc L U, EaB_achs m p B (a : ZMod p)
      ≤ ((p : ℝ) ^ 2 / (B.card : ℝ) ^ 2) *
          ∑ y1 : Fin m, ∑ y1' : Fin m, M (phPos1 y1 - phPos1 y1') := hsum_LU
    _ ≤ ((p : ℝ) ^ 2 / (B.card : ℝ) ^ 2) *
          ((m : ℝ) * ∑ d ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), M d) :=
        mul_le_mul_of_nonneg_left hsum_diff (by positivity)
    _ ≤ ((p : ℝ) ^ 2 / (B.card : ℝ) ^ 2) *
          ((m : ℝ) * (9 * (m : ℝ) * harmonicSum m / (L : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsym_sum hm_pos.le) (by positivity)
    _ = 9 * (p : ℝ) ^ 2 * (m : ℝ) ^ 2 * harmonicSum m / ((B.card : ℝ) ^ 2 * (L : ℝ)) := by
        ring

/-- **Dyadic `E_a(B)` Second-Moment Sum Bound:**
`∑_{d=1}^{m-1} d² · EaB_achs m p B d ≤ 72 p² m³ H_m / |B|²` via dyadic shells `[2^c, min (2^{c+1}-1) (m-1)]`. -/
theorem achs24_dyadic_EaB_sum_bound {m p : ℕ} (hp : Nat.Prime p) (hm : 2 ≤ m)
    (hp_lo : 4 * m ^ 2 + 1 ≤ p) (hp_hi : p ≤ 8 * m ^ 2)
    (B : Finset (PHDom m)) (hB : B.Nonempty) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (∑ d ∈ Finset.Icc 1 (m - 1), (d : ℝ) ^ 2 * EaB_achs m p B (d : ZMod p)) ≤
      72 * (p : ℝ) ^ 2 * (m : ℝ) ^ 3 * harmonicSum m / (B.card : ℝ) ^ 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  let K : ℕ := Nat.log 2 (m - 1)
  have hm1_pos : m - 1 ≠ 0 := by omega
  have hK_lt : m - 1 < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m - 1)
  have hK_le : 2 ^ K ≤ m - 1 := Nat.pow_log_le_self 2 hm1_pos
  have hcov : Finset.Icc 1 (m - 1) ⊆
      (Finset.Icc 0 K).biUnion (fun c => Finset.Icc (2 ^ c) (min (2 ^ (c + 1) - 1) (m - 1))) := by
    intro d hd
    have hd_mem := Finset.mem_Icc.mp hd
    let c : ℕ := Nat.log 2 d
    have hc_le : c ≤ K := Nat.log_mono_right hd_mem.2
    have hpow_le : 2 ^ c ≤ d := Nat.pow_log_le_self 2 (by omega)
    have hpow_lt : d < 2 ^ (c + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
    refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hc_le⟩, ?_⟩
    exact Finset.mem_Icc.mpr ⟨hpow_le, le_min (by omega) hd_mem.2⟩
  have hshell : ∀ c ∈ Finset.Icc 0 K,
      (∑ d ∈ Finset.Icc (2 ^ c) (min (2 ^ (c + 1) - 1) (m - 1)),
        (d : ℝ) ^ 2 * EaB_achs m p B (d : ZMod p)) ≤
      36 * (p : ℝ) ^ 2 * (m : ℝ) ^ 2 * harmonicSum m / (B.card : ℝ) ^ 2 * (2 : ℝ) ^ c := by
    intro c hc
    have hcK : c ≤ K := (Finset.mem_Icc.mp hc).2
    have h2c_le : 2 ^ c ≤ m - 1 := le_trans (Nat.pow_le_pow_right (by decide) hcK) hK_le
    let U : ℕ := min (2 ^ (c + 1) - 1) (m - 1)
    have hLU : 2 ^ c ≤ U := le_min (by rw [Nat.pow_succ']; have : 1 ≤ 2 ^ c := Nat.one_le_two_pow; omega) h2c_le
    have hUm : U < m := lt_of_le_of_lt (min_le_right _ _) (by omega)
    have h2c_pos : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
    have hd_le : ∀ d ∈ Finset.Icc (2 ^ c) U,
        (d : ℝ) ^ 2 * EaB_achs m p B (d : ZMod p) ≤
        (2 * (2 : ℝ) ^ c) ^ 2 * EaB_achs m p B (d : ZMod p) := by
      intro d hd
      have hd_U : d ≤ U := (Finset.mem_Icc.mp hd).2
      have hd_pow : d ≤ 2 ^ (c + 1) - 1 := le_trans hd_U (min_le_left _ _)
      have hd_2 : (d : ℝ) ≤ 2 * (2 : ℝ) ^ c := by
        have hps : 2 ^ (c + 1) = 2 * 2 ^ c := Nat.pow_succ'
        have hone : 1 ≤ 2 ^ c := Nat.one_le_two_pow
        have hle2 : d ≤ 2 * 2 ^ c := by omega
        exact_mod_cast hle2
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hd_2 2)
        (EaB_achs_nonneg m p B _)
    have h12 := achs24_lemma12_EaB_interval_sum hp hm hp_lo hp_hi
      (Nat.one_le_two_pow (n := c)) hLU hUm B hB
    calc ∑ d ∈ Finset.Icc (2 ^ c) U, (d : ℝ) ^ 2 * EaB_achs m p B (d : ZMod p)
        ≤ ∑ d ∈ Finset.Icc (2 ^ c) U, (2 * (2 : ℝ) ^ c) ^ 2 * EaB_achs m p B (d : ZMod p) :=
          Finset.sum_le_sum hd_le
      _ = (2 * (2 : ℝ) ^ c) ^ 2 * ∑ d ∈ Finset.Icc (2 ^ c) U, EaB_achs m p B (d : ZMod p) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (2 : ℝ) ^ c) ^ 2 *
            (9 * (p : ℝ) ^ 2 * (m : ℝ) ^ 2 * harmonicSum m / ((B.card : ℝ) ^ 2 * ((2 ^ c : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h12 (by positivity)
      _ = 36 * (p : ℝ) ^ 2 * (m : ℝ) ^ 2 * harmonicSum m / (B.card : ℝ) ^ 2 * (2 : ℝ) ^ c := by
          push_cast; field_simp [hB_pos.ne', h2c_pos.ne']; ring
  have hgeom : (∑ c ∈ Finset.Icc 0 K, (2 : ℝ) ^ c) ≤ 2 * (m : ℝ) := by
    have hnat : (∑ c ∈ Finset.Icc 0 K, 2 ^ c) = 2 ^ (K + 1) - 1 := by
      clear hcov hshell hK_lt hK_le hm1_pos hm_pos hB_pos hp_lo hp_hi hB
      induction K with
      | zero => simp
      | succ k ih =>
          have hset : Finset.Icc 0 (k + 1) = insert (k + 1) (Finset.Icc 0 k) := by
            ext c; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hset, Finset.sum_insert (by simp), ih, Nat.pow_succ']
          have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
          omega
    have h2K1 : 2 ^ (K + 1) ≤ 2 * (m - 1) := by
      have hps : 2 ^ (K + 1) = 2 * 2 ^ K := Nat.pow_succ'
      omega
    have hone : 1 ≤ 2 ^ (K + 1) := Nat.one_le_two_pow
    have hle : (∑ c ∈ Finset.Icc 0 K, 2 ^ c) ≤ 2 * m := by omega
    exact_mod_cast hle
  have hbiUnion_le : ∀ (s : Finset ℕ) (f : ℕ → Finset ℕ) (g : ℕ → ℝ),
      (∀ x, 0 ≤ g x) → (∑ x ∈ s.biUnion f, g x) ≤ ∑ i ∈ s, ∑ x ∈ f i, g x := by
    classical
    intro s f g hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu : (∑ x ∈ f a ∪ s.biUnion f, g x) ≤ (∑ x ∈ f a, g x) + ∑ x ∈ s.biUnion f, g x := by
          have hsub : f a ∪ s.biUnion f = f a ∪ (s.biUnion f \ f a) := by
            ext (x : ℕ); simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
          have hdj : Disjoint (f a) (s.biUnion f \ f a) :=
            Finset.disjoint_left.mpr fun _ hx hxd => (Finset.mem_sdiff.mp hxd).2 hx
          rw [hsub, Finset.sum_union hdj]
          exact add_le_add (le_refl _) (Finset.sum_le_sum_of_subset_of_nonneg
            Finset.sdiff_subset fun _ _ _ => hg _)
        exact hu.trans (add_le_add (le_refl _) ih)
  have hH_nn : 0 ≤ harmonicSum m := le_trans (by norm_num) (one_le_harmonicSum (by omega))
  calc (∑ d ∈ Finset.Icc 1 (m - 1), (d : ℝ) ^ 2 * EaB_achs m p B (d : ZMod p))
      ≤ ∑ d ∈ (Finset.Icc 0 K).biUnion
            (fun c => Finset.Icc (2 ^ c) (min (2 ^ (c + 1) - 1) (m - 1))),
          (d : ℝ) ^ 2 * EaB_achs m p B (d : ZMod p) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun d _ _ =>
          mul_nonneg (sq_nonneg _) (EaB_achs_nonneg m p B _)
    _ ≤ ∑ c ∈ Finset.Icc 0 K,
          ∑ d ∈ Finset.Icc (2 ^ c) (min (2 ^ (c + 1) - 1) (m - 1)),
            (d : ℝ) ^ 2 * EaB_achs m p B (d : ZMod p) :=
        hbiUnion_le _ _ _ fun d => mul_nonneg (sq_nonneg _) (EaB_achs_nonneg m p B _)
    _ ≤ ∑ c ∈ Finset.Icc 0 K,
          36 * (p : ℝ) ^ 2 * (m : ℝ) ^ 2 * harmonicSum m / (B.card : ℝ) ^ 2 * (2 : ℝ) ^ c :=
        Finset.sum_le_sum hshell
    _ = (36 * (p : ℝ) ^ 2 * (m : ℝ) ^ 2 * harmonicSum m / (B.card : ℝ) ^ 2) *
          ∑ c ∈ Finset.Icc 0 K, (2 : ℝ) ^ c := (Finset.mul_sum _ _ _).symm
    _ ≤ (36 * (p : ℝ) ^ 2 * (m : ℝ) ^ 2 * harmonicSum m / (B.card : ℝ) ^ 2) * (2 * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 72 * (p : ℝ) ^ 2 * (m : ℝ) ^ 3 * harmonicSum m / (B.card : ℝ) ^ 2 := by ring

/-- **`ACHS24` Extended-Measure Discrepancy Upper Bound (`achs24_nu_rectDisc_bound`):**
For every `m ≥ 16384` and every rectangle `A × B ⊆ PHExtAlice m × PHDom m`,
`Disc_ν^{A×B}(phBoolExt m) ≤ 1681 · t · √(H_m) / √m` (`t = 10 ⌊log₂ m⌋`). -/
theorem achs24_nu_rectDisc_bound {m : ℕ} (hm : 16384 ≤ m)
    (A : Finset (PHExtAlice m)) (B : Finset (PHDom m)) :
    rectDisc (phNuDist m hm) (phBoolExt m) A B ≤
      1681 * (achsT m : ℝ) * Real.sqrt (harmonicSum m) / Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hH1 : 1 ≤ harmonicSum m := one_le_harmonicSum (by omega)
  have ht_ge : 140 ≤ achsT m := by
    dsimp only [achsT]
    have hl : 14 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hm)
    omega
  by_cases hB : B.Nonempty
  · obtain ⟨p, hp, hp_lo, hp_hi⟩ :=
      @PNP.ACHS24HalfplaneHardDistCore.exists_achs_prime m (by omega)
    have : NeZero p := ⟨hp.ne_zero⟩
    have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
    have h11 := achs24_eq11_freq_split hp hm hp_lo hp_hi A B hB
    have hdy := achs24_dyadic_EaB_sum_bound hp (by omega) hp_lo hp_hi B hB
    have hlow_comb :
        ((B.card : ℝ) ^ 2 / (4 * (m : ℝ) ^ 6)) *
          (2450 * ((achsT m : ℝ) ^ 2 / (m : ℝ) ^ 2)) *
          ∑ d ∈ Finset.Icc 1 (m - 1), (d : ℝ) ^ 2 * EaB_achs m p B (d : ZMod p) ≤
        2822400 * (achsT m : ℝ) ^ 2 * harmonicSum m / (m : ℝ) := by
      have hp2 : (p : ℝ) ^ 2 ≤ 64 * (m : ℝ) ^ 4 := by
        have hpr : (p : ℝ) ≤ 8 * (m : ℝ) ^ 2 := by exact_mod_cast hp_hi
        nlinarith
      calc ((B.card : ℝ) ^ 2 / (4 * (m : ℝ) ^ 6)) *
            (2450 * ((achsT m : ℝ) ^ 2 / (m : ℝ) ^ 2)) *
            ∑ d ∈ Finset.Icc 1 (m - 1), (d : ℝ) ^ 2 * EaB_achs m p B (d : ZMod p)
          ≤ ((B.card : ℝ) ^ 2 / (4 * (m : ℝ) ^ 6)) *
              (2450 * ((achsT m : ℝ) ^ 2 / (m : ℝ) ^ 2)) *
              (72 * (p : ℝ) ^ 2 * (m : ℝ) ^ 3 * harmonicSum m / (B.card : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hdy (by positivity)
        _ = 44100 * (p : ℝ) ^ 2 * (achsT m : ℝ) ^ 2 * harmonicSum m / (m : ℝ) ^ 5 := by
            field_simp [hB_pos.ne', hm_pos.ne']; ring
        _ ≤ 44100 * (64 * (m : ℝ) ^ 4) * (achsT m : ℝ) ^ 2 * harmonicSum m / (m : ℝ) ^ 5 := by
            gcongr
        _ = 2822400 * (achsT m : ℝ) ^ 2 * harmonicSum m / (m : ℝ) := by
            field_simp [hm_pos.ne']; ring
    have htail_bound :
        (p : ℝ) / (2 : ℝ) ^ (2 * achsT m) ≤ (achsT m : ℝ) ^ 2 * harmonicSum m / (m : ℝ) := by
      set k : ℕ := Nat.log 2 m
      have hk14 : 14 ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hm)
      have hm_lt : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
      have hpm : p * m < 2 ^ (2 * achsT m) := by
        have h1 : p * m ≤ 8 * m ^ 3 := by
          calc p * m ≤ (8 * m ^ 2) * m := Nat.mul_le_mul_right m hp_hi
            _ = 8 * m ^ 3 := by ring
        have h2 : 8 * m ^ 3 < 8 * (2 ^ (k + 1)) ^ 3 := by
          have hm3 : m ^ 3 < (2 ^ (k + 1)) ^ 3 := Nat.pow_lt_pow_left hm_lt (by omega)
          omega
        have h3 : 8 * (2 ^ (k + 1)) ^ 3 = 2 ^ (3 * k + 6) := by
          have h8 : (8 : ℕ) = 2 ^ 3 := by decide
          rw [h8, ← Nat.pow_mul, ← Nat.pow_add]
          congr 1; omega
        have h4 : 3 * k + 6 ≤ 2 * achsT m := by
          dsimp only [achsT]
          omega
        exact lt_of_lt_of_le (lt_of_le_of_lt h1 (by rw [← h3]; exact h2))
          (Nat.pow_le_pow_right (by decide) h4)
      have hpm_real : (p : ℝ) * (m : ℝ) ≤ (2 : ℝ) ^ (2 * achsT m) := by
        exact_mod_cast le_of_lt hpm
      have hpm_div : (p : ℝ) / (2 : ℝ) ^ (2 * achsT m) ≤ 1 / (m : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hm_pos]
        linarith
      have ht_ge1 : (1 : ℝ) ≤ (achsT m : ℝ) ^ 2 * harmonicSum m := by
        have ht1 : (1 : ℝ) ≤ (achsT m : ℝ) := by exact_mod_cast (by omega : 1 ≤ achsT m)
        nlinarith
      calc (p : ℝ) / (2 : ℝ) ^ (2 * achsT m)
          ≤ 1 / (m : ℝ) := hpm_div
        _ ≤ (achsT m : ℝ) ^ 2 * harmonicSum m / (m : ℝ) :=
            div_le_div_of_nonneg_right ht_ge1 hm_pos.le
    have hsq_le :
        (rectDisc (phNuDist m hm) (phBoolExt m) A B) ^ 2 ≤
        (1681 * (achsT m : ℝ) * Real.sqrt (harmonicSum m) / Real.sqrt (m : ℝ)) ^ 2 := by
      have h1 : (rectDisc (phNuDist m hm) (phBoolExt m) A B) ^ 2 ≤
          2822401 * (achsT m : ℝ) ^ 2 * harmonicSum m / (m : ℝ) := by
        have heq :
            (achsT m : ℝ) ^ 2 * harmonicSum m / (m : ℝ) +
              2822400 * (achsT m : ℝ) ^ 2 * harmonicSum m / (m : ℝ) =
            2822401 * (achsT m : ℝ) ^ 2 * harmonicSum m / (m : ℝ) := by ring
        linarith
      have hrhs :
          (1681 * (achsT m : ℝ) * Real.sqrt (harmonicSum m) / Real.sqrt (m : ℝ)) ^ 2 =
          2825761 * (achsT m : ℝ) ^ 2 * harmonicSum m / (m : ℝ) := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hm_pos.le]
        ring
      rw [hrhs]
      have hnn : 0 ≤ (achsT m : ℝ) ^ 2 * harmonicSum m / (m : ℝ) := by positivity
      have hnum : (2822401 : ℝ) * ((achsT m : ℝ) ^ 2 * harmonicSum m / (m : ℝ)) ≤
          2825761 * ((achsT m : ℝ) ^ 2 * harmonicSum m / (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) hnn
      have h1' : (rectDisc (phNuDist m hm) (phBoolExt m) A B) ^ 2 ≤
          2822401 * ((achsT m : ℝ) ^ 2 * harmonicSum m / (m : ℝ)) := by
        calc (rectDisc (phNuDist m hm) (phBoolExt m) A B) ^ 2
            ≤ 2822401 * (achsT m : ℝ) ^ 2 * harmonicSum m / (m : ℝ) := h1
          _ = 2822401 * ((achsT m : ℝ) ^ 2 * harmonicSum m / (m : ℝ)) := by ring
      have h2' : 2825761 * ((achsT m : ℝ) ^ 2 * harmonicSum m / (m : ℝ)) =
          2825761 * (achsT m : ℝ) ^ 2 * harmonicSum m / (m : ℝ) := by ring
      linarith
    have hrhs_nn : 0 ≤ 1681 * (achsT m : ℝ) * Real.sqrt (harmonicSum m) / Real.sqrt (m : ℝ) := by
      positivity
    have hdisc_nn : 0 ≤ rectDisc (phNuDist m hm) (phBoolExt m) A B := abs_nonneg _
    nlinarith
  · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    subst hBe
    simp only [rectDisc, Finset.sum_empty, Finset.sum_const_zero, abs_zero]
    positivity

end PNP.ACHS24ZpConvFourierCore
