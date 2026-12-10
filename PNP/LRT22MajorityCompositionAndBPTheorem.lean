/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Ajtai05BooleanBPCore
import PNP.Boppana86MonotoneDepthCircuitCore
import PNP.Boppana86ThresholdCollapseCore
import PNP.LRT22EntropyAndInfoTheoryCore
import PNP.LRT22CompositionAndPartialHWCore

/-!
# Majority Composition Complexity and Bounded-Width Branching Program Theorem

This module proves the main majority composition lower bound (`Theorem 4` / `CCC Theorem 28`),
matching sharpness upper bounds for `Parity_n` and `Maj_n`, and the recovered
Alon–Maass / Babai–Pudlák–Rödl–Szemerédi bounded-width branching program lower bound
(`Theorem 2` / `CCC Theorem 3`) from Victor Lecomte, Prasanna Ramakrishnan, and Li-Yang Tan,
*"The Composition Complexity of Majority"*, *37th Computational Complexity Conference (CCC 2022)*,
LIPIcs Vol. 234, Art. 19, pp. 19:1–19:26, `https://doi.org/10.4230/LIPIcs.CCC.2022.19` and
`https://doi.org/10.48550/arXiv.2205.02374`.

## Main Components

1. **Exact Binomial Weight-Shell Counting & Boundary Bound (`Section 1`):**
   - `card_hammingWeight_eq`, central binomial monotonicity around `n / 2`, the uniform
     even/odd boundary inequality `flip_out_of_band_prob_le` (`≤ 2 / (2R + 1) < 2^{-24q}`), and
     the Stirling-free `n_free - log₂ |D| ≤ 2 ln (n + 1)` bound via
     `PNP.Boppana86.two_pow_le_mul_choose_middle`.
2. **Buffer/Control Reduction and Majority Lower Bound (`Section 2`):**
   - `I_control` / `I_buffer` / `I_free` disjoint tripartition on `n' = n / 2` reduced
     coordinates (`3 * 2^{48q+1} * q * k ≤ n' / 2`), exact recovery of partial Hamming weight on
     the central band `D`, `lrt22_theorem28_maj_composition_lb`, strict guard
     `lrt22_theorem28_maj_composition_strict_lb`, and subpolynomial regime
     `lrt22_theorem1_maj_subpoly_lb`.
3. **Matching Sharpness Upper Bounds (`Section 3`):**
   - `parityVec`, `parity_compComplexity_le` (`≤ ⌈n / k⌉`), and `maj_compComplexity_ub`
     (`≤ ⌈n / k⌉ · ⌈log₂ (k + 1)⌉`).
4. **Native Leveled Bounded-Width Branching Programs (`Section 4`):**
   - `LeveledWidthBP`, `LeveledWidthBP.toBoolBP` embedding into `Ajtai05BooleanBPCore.BoolBP`
     without width blowup, `BoolBP.HasLayeredWidth`, segment reductions
     `oblivious_leveledBP_segment_compComplexity_le` (step `k`) and
     `leveledBP_segment_compComplexity_le` (step `⌊k / W⌋`),
     `lrt22_theorem3_leveled_width_bp_lb`, and `lrt22_theorem3_bounded_width_bp_length_lb`.
-/

set_option autoImplicit false

namespace PNP.LRT22MajorityCompositionAndBPTheorem

open scoped BigOperators
open Finset
open PNP.Ajtai05BooleanBPCore
open PNP.Boppana86
open PNP.LRT22EntropyAndInfoTheoryCore
open PNP.LRT22CompositionAndPartialHWCore

/-! ## Section 1: Exact Binomial Weight-Shell Counting and Band Boundary Bounds -/

/-- Exact count of vectors in `{0, 1}^n` of Hamming weight `w`. -/
theorem card_hammingWeight_eq (n w : ℕ) :
    (Finset.univ.filter fun x : Fin n → Bool => hammingWeight x = w).card = n.choose w := by
  have hbij : (Finset.univ.filter fun x : Fin n → Bool => hammingWeight x = w).card =
      ((Finset.univ : Finset (Fin n)).powersetCard w).card := by
    refine Finset.card_bij (fun x _ => Finset.univ.filter fun i : Fin n => x i = true)
      ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hx.2⟩
    · intro x₁ _ x₂ _ h
      ext i
      by_cases hx1 : x₁ i = true
      · have hm : i ∈ Finset.univ.filter (fun j => x₁ j = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx1⟩
        rw [h, Finset.mem_filter] at hm
        rw [hx1, hm.2]
      · have hx1f : x₁ i = false := Bool.eq_false_iff.mpr hx1
        have hnm : i ∉ Finset.univ.filter (fun j => x₁ j = true) := by simp [hx1f]
        rw [h, Finset.mem_filter] at hnm
        have hx2f : x₂ i = false := Bool.eq_false_iff.mpr fun ht => hnm ⟨Finset.mem_univ i, ht⟩
        rw [hx1f, hx2f]
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨indicator S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hammingWeight_indicator, hS.2]
      · ext i; simp [indicator]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Pascal absorption identity `(k + 1) * n.choose (k + 1) = (n - k) * n.choose k`. -/
theorem choose_mul_succ_eq (n k : ℕ) :
    (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
      cases k with
      | zero => simp
      | succ k =>
          rw [Nat.choose_succ_succ, mul_add]
          have h1 := ih (k + 1)
          have h2 := ih k
          by_cases hkn : k + 1 ≤ n
          · have hsub1 : n - k = 1 + (n - (k + 1)) := by omega
            have hsub2 : n + 1 - (k + 1) = n - k := by omega
            rw [hsub2, Nat.choose_succ_succ]
            calc (k + 2) * n.choose (k + 1) + (k + 2) * n.choose (k + 2)
                = n.choose (k + 1) + (k + 1) * n.choose (k + 1) +
                    (n - (k + 1)) * n.choose (k + 1) := by
                    rw [h1]; ring
              _ = n.choose (k + 1) + (n - k) * n.choose k +
                    (n - (k + 1)) * n.choose (k + 1) := by
                    rw [h2]
              _ = (1 + (n - (k + 1))) * n.choose (k + 1) + (n - k) * n.choose k := by ring
              _ = (n - k) * n.choose (k + 1) + (n - k) * n.choose k := by rw [← hsub1]
              _ = (n - k) * (n.choose k + n.choose (k + 1)) := by ring
          · have hlt1 : n < k + 1 := by omega
            have hlt2 : n < k + 2 := by omega
            have hsub : n + 1 - (k + 1) = 0 := by omega
            rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2, hsub]
            simp

/-- Single-step monotonicity up to the middle: `2 * k + 1 ≤ n → n.choose k ≤ n.choose (k + 1)`. -/
theorem choose_le_succ_of_le_half {n k : ℕ} (h : 2 * k + 1 ≤ n) :
    n.choose k ≤ n.choose (k + 1) := by
  have heq := choose_mul_succ_eq n k
  have hk : k + 1 ≤ n - k := by omega
  have hmul : (k + 1) * n.choose k ≤ (k + 1) * n.choose (k + 1) := by
    rw [heq]; exact Nat.mul_le_mul_right _ hk
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)

/-- Single-step antimonotonicity past the middle: `n ≤ 2 * k + 1 → n.choose (k + 1) ≤ n.choose k`. -/
theorem choose_succ_le_of_half_le {n k : ℕ} (h : n ≤ 2 * k + 1) :
    n.choose (k + 1) ≤ n.choose k := by
  have heq := choose_mul_succ_eq n k
  have hk : n - k ≤ k + 1 := by omega
  have hmul : (k + 1) * n.choose (k + 1) ≤ (k + 1) * n.choose k := by
    rw [heq]; exact Nat.mul_le_mul_right _ hk
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)

/-- Monotonicity of binomial coefficients on `[0, (n + 1) / 2]`. -/
theorem choose_mono_le_mid {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ (n + 1) / 2) :
    n.choose a ≤ n.choose b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
      have h1 : n.choose a ≤ n.choose (a + d) := ih (by omega) (by omega)
      have h2 : n.choose (a + d) ≤ n.choose (a + d + 1) :=
        choose_le_succ_of_le_half (by omega)
      exact le_trans h1 h2

/-- Antimonotonicity of binomial coefficients on `[n / 2, ∞)`. -/
theorem choose_antimono_ge_mid {n a b : ℕ} (ha : n / 2 ≤ a) (hab : a ≤ b) :
    n.choose b ≤ n.choose a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
      have h1 : n.choose (a + d + 1) ≤ n.choose (a + d) :=
        choose_succ_le_of_half_le (by omega)
      have h2 : n.choose (a + d) ≤ n.choose a := ih (by omega)
      exact le_trans h1 h2

/-- Central Hamming-weight band `D(m, R) = {x | M - R - 1 ≤ |x| ≤ M + R}` where
`M = (m + 1) / 2`. -/
def centralBand (m R : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun x => (m + 1) / 2 - R - 1 ≤ hammingWeight x ∧
    hammingWeight x ≤ (m + 1) / 2 + R

/-- Middle weight `m / 2` lies in `centralBand m R` whenever `1 ≤ R`. -/
theorem middle_shell_subset_centralBand {m R : ℕ} (_hR : 1 ≤ R) :
    (Finset.univ.filter fun x : Fin m → Bool => hammingWeight x = m / 2) ⊆ centralBand m R := by
  intro x hx
  rw [Finset.mem_filter] at hx
  rw [centralBand, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩ <;> omega

/-- `centralBand m R` is nonempty whenever `1 ≤ R`. -/
theorem centralBand_nonempty {m R : ℕ} (hR : 1 ≤ R) : (centralBand m R).Nonempty := by
  have hcard : 0 < (Finset.univ.filter fun x : Fin m → Bool => hammingWeight x = m / 2).card := by
    rw [card_hammingWeight_eq]
    exact Nat.choose_pos (Nat.div_le_self m 2)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
  exact ⟨x, middle_shell_subset_centralBand hR hx⟩

/-- Elementary bound: `1 / 2 ≤ Real.log 2` proved purely from `Real.add_one_le_exp`. -/
theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    have := Real.add_one_le_exp (-1 / 2 : ℝ)
    linarith
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hneg : Real.exp (-1 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
    rw [hneg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
    rw [mul_inv_cancel₀ (ne_of_gt hpos)] at hmul
    linarith
  have h3 := Real.log_le_log (Real.exp_pos (1 / 2)) h2
  rwa [Real.log_exp] at h3

/-- Logarithm vs `sqrt` bound: `Real.log x ≤ 2 * Real.sqrt x` for all `0 < x`. -/
theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  set t := Real.sqrt x
  have ht : 0 < t := Real.sqrt_pos.mpr hx
  have hlogt : Real.log t ≤ t := by
    have := Real.add_one_le_exp (Real.log t)
    rw [Real.exp_log ht] at this
    linarith
  have hsq : t ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  calc Real.log x = Real.log (t ^ 2) := by rw [hsq]
    _ = 2 * Real.log t := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * t := by linarith

/-- Stirling-free entropy-deficit bound for `centralBand m R` via `two_pow_le_mul_choose_middle`. -/
theorem centralBand_log_deficit_le {m R : ℕ} (hR : 1 ≤ R) :
    (m : ℝ) - log2 ((centralBand m R).card : ℝ) ≤ 2 * Real.log ((m : ℝ) + 1) := by
  have hcard_ge : m.choose (m / 2) ≤ (centralBand m R).card := by
    rw [← card_hammingWeight_eq m (m / 2)]
    exact Finset.card_le_card (middle_shell_subset_centralBand hR)
  have hpow : 2 ^ m ≤ (m + 1) * (centralBand m R).card :=
    le_trans (two_pow_le_mul_choose_middle m) (Nat.mul_le_mul_left (m + 1) hcard_ge)
  have hpow_r : (2 : ℝ) ^ m ≤ ((m : ℝ) + 1) * ((centralBand m R).card : ℝ) := by
    exact_mod_cast hpow
  have hD_pos : (0 : ℝ) < ((centralBand m R).card : ℝ) :=
    Nat.cast_pos.mpr (centralBand_nonempty hR).card_pos
  have hlog2 := log2_le_log2 (by positivity) hpow_r
  rw [log2_pow, log2_two, mul_one, log2_mul (by positivity) (ne_of_gt hD_pos)] at hlog2
  have hlog_def : log2 ((m : ℝ) + 1) ≤ 2 * Real.log ((m : ℝ) + 1) := by
    unfold log2
    have hm_nn : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith)
    rw [div_le_iff₀ log_two_pos]
    nlinarith [half_le_log_two]
  linarith

/-- Uniform even/odd boundary bound for `centralBand m R`: when `1 ≤ R` and `2 * R + 1 ≤ m`,
flipping any coordinate leaves `centralBand m R` with probability `< 1 / R`. -/
theorem flip_out_of_centralBand_prob_le {m R : ℕ} (hR : 1 ≤ R) (hm : 2 * R + 1 ≤ m)
    (i : Fin m) :
    let D := centralBand m R
    let hD := centralBand_nonempty hR
    (FinDist.uniform D hD).probEvent (fun x => flipBit x i ∉ D) < (1 : ℝ) / (R : ℝ) := by
  intro D hD
  let M : ℕ := (m + 1) / 2
  let wL : ℕ := M - R - 1
  let wR : ℕ := M + R
  have hwL_add : wL + 1 = M - R := by dsimp [wL, M]; omega
  have hwR_le : wR ≤ m := by dsimp [wR, M]; omega
  let SL := Finset.univ.filter fun x : Fin m → Bool => hammingWeight x = wL
  let SR := Finset.univ.filter fun x : Fin m → Bool => hammingWeight x = wR
  have hsub : D.filter (fun x => flipBit x i ∉ D) ⊆ SL ∪ SR := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases hx with ⟨hxD, hxnot⟩
    dsimp only [D] at hxD hxnot
    rw [centralBand, Finset.mem_filter] at hxD hxnot
    have hw_bounds := hxD.2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    cases hxbit : x i
    · have hfl := hammingWeight_flipBit_of_false x i hxbit
      right
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hne
      apply hxnot
      refine ⟨Finset.mem_univ _, ?_, ?_⟩ <;> omega
    · have hfl := hammingWeight_flipBit_of_true x i hxbit
      left
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hne
      apply hxnot
      refine ⟨Finset.mem_univ _, ?_, ?_⟩ <;> omega
  have hbad_le_sum : (D.filter fun x => flipBit x i ∉ D).card ≤
      m.choose wL + m.choose wR := by
    calc (D.filter fun x => flipBit x i ∉ D).card ≤ (SL ∪ SR).card := Finset.card_le_card hsub
      _ ≤ SL.card + SR.card := Finset.card_union_le SL SR
      _ = m.choose wL + m.choose wR := by rw [card_hammingWeight_eq, card_hammingWeight_eq]
  let shellSum : Finset ℕ → ℕ := fun W =>
    ∑ w ∈ W, (Finset.univ.filter fun x : Fin m → Bool => hammingWeight x = w).card
  have hband_ge : ∀ W : Finset ℕ, (∀ w ∈ W, wL ≤ w ∧ w ≤ wR) → shellSum W ≤ D.card := by
    intro W hW
    have hdisj : Set.PairwiseDisjoint (W : Set ℕ) fun w =>
        Finset.univ.filter fun x : Fin m → Bool => hammingWeight x = w := by
      intro w₁ _ w₂ _ hne
      exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
        rw [Finset.mem_filter] at hx1 hx2
        exact hne (hx1.2.symm.trans hx2.2)
    have hunion : W.biUnion (fun w => Finset.univ.filter fun x : Fin m → Bool =>
        hammingWeight x = w) ⊆ D := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      rcases hx with ⟨w, hwW, hxw⟩
      rw [Finset.mem_filter] at hxw
      dsimp only [D]
      rw [centralBand, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [hxw.2]; exact hW w hwW⟩
    dsimp only [shellSum]
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hunion
  have hnat_bound : (2 * R + 1) * (m.choose wL + m.choose wR) ≤ 2 * D.card := by
    by_cases hpar : m % 2 = 0
    · have hwL_sym : m.choose wL = m.choose (M + R + 1) := by
        rw [← Nat.choose_symm (by dsimp [wL, M]; omega)]
        congr 1; dsimp [wL, M]; omega
      have hbad_le2 : m.choose wL + m.choose wR ≤ 2 * m.choose wR := by
        have hcmp : m.choose (M + R + 1) ≤ m.choose wR :=
          choose_antimono_ge_mid (by dsimp [wR, M]; omega) (by dsimp [wR, M]; omega)
        omega
      let W := Finset.Icc (M - R) wR
      have hW_card : W.card = 2 * R + 1 := by
        rw [Nat.card_Icc]; dsimp [wR, M]; omega
      have hW_min : ∀ w ∈ W, m.choose wR ≤ m.choose w := fun w hw => by
        rw [Finset.mem_Icc] at hw
        by_cases hmid : w ≤ M
        · have hw_eq : m.choose w = m.choose (m - w) :=
            (Nat.choose_symm (by dsimp [wR, M] at hw ⊢; omega)).symm
          rw [hw_eq]
          exact choose_antimono_ge_mid (by omega) (by omega)
        · exact choose_antimono_ge_mid (by omega) hw.2
      have hD_ge : (2 * R + 1) * m.choose wR ≤ D.card := by
        calc (2 * R + 1) * m.choose wR = W.card * m.choose wR := by rw [hW_card]
          _ = ∑ _w ∈ W, m.choose wR := by simp
          _ ≤ ∑ w ∈ W, m.choose w := Finset.sum_le_sum fun w hw => hW_min w hw
          _ = shellSum W := by
              refine Finset.sum_congr rfl fun w _ => (card_hammingWeight_eq m w).symm
          _ ≤ D.card := hband_ge W fun w hw => by
              rw [Finset.mem_Icc] at hw
              exact ⟨by omega, hw.2⟩
      nlinarith
    · have hwL_sym : m.choose wL = m.choose wR := by
        rw [← Nat.choose_symm (by dsimp [wL, M]; omega)]
        congr 1; dsimp [wL, wR, M]; omega
      let W := Finset.Icc wL wR
      have hW_card : W.card = 2 * R + 2 := by
        rw [Nat.card_Icc]; dsimp [wL, wR, M]; omega
      have hW_min : ∀ w ∈ W, m.choose wL ≤ m.choose w := fun w hw => by
        rw [Finset.mem_Icc] at hw
        by_cases hmid : w ≤ M
        · exact choose_mono_le_mid hw.1 (by omega)
        · rw [hwL_sym]
          exact choose_antimono_ge_mid (by omega) hw.2
      have hD_ge : (2 * R + 2) * m.choose wL ≤ D.card := by
        calc (2 * R + 2) * m.choose wL = W.card * m.choose wL := by rw [hW_card]
          _ = ∑ _w ∈ W, m.choose wL := by simp
          _ ≤ ∑ w ∈ W, m.choose w := Finset.sum_le_sum fun w hw => hW_min w hw
          _ = shellSum W := by
              refine Finset.sum_congr rfl fun w _ => (card_hammingWeight_eq m w).symm
          _ ≤ D.card := hband_ge W fun w hw => Finset.mem_Icc.mp hw
      have h2R : (2 * R + 1) * (m.choose wL + m.choose wR) ≤
          (2 * R + 2) * (m.choose wL + m.choose wR) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith [hwL_sym]
  have hreal_bound : ((2 * (R : ℝ) + 1) * ((D.filter fun x => flipBit x i ∉ D).card : ℝ)) ≤
      2 * (D.card : ℝ) := by
    have h1 : (2 * R + 1) * (D.filter fun x => flipBit x i ∉ D).card ≤ 2 * D.card :=
      le_trans (Nat.mul_le_mul_left _ hbad_le_sum) hnat_bound
    exact_mod_cast h1
  have hDpos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD.card_pos
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hprob : (FinDist.uniform D hD).probEvent (fun x => flipBit x i ∉ D) ≤
      2 / (2 * (R : ℝ) + 1) := by
    rw [FinDist.probEvent_uniform, div_le_div_iff₀ hDpos (by positivity)]
    linarith
  have hlt : 2 / (2 * (R : ℝ) + 1) < (1 : ℝ) / (R : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hRpos]
    linarith
  exact lt_of_le_of_lt hprob hlt

/-! ## Section 2: Buffer/Control Tripartition and Majority Composition Lower Bound (`Theorem 28`) -/

/-- Helper splice reconstructing a `Fin n' → Bool` input from a free vector `x_f`, a fixed buffer
subset `B_sub ⊆ I_buffer`, and a control vector `x_c`. -/
private def spliceVec {n' nF nC : ℕ} (I_free I_ctrl : Finset (Fin n'))
    (e_free : Fin nF ≃ I_free) (e_ctrl : Fin nC ≃ I_ctrl) (B_sub : Finset (Fin n'))
    (x_f : Fin nF → Bool) (x_c : Fin nC → Bool) : Fin n' → Bool := fun i =>
  if hf : i ∈ I_free then x_f (e_free.symm ⟨i, hf⟩)
  else if hc : i ∈ I_ctrl then x_c (e_ctrl.symm ⟨i, hc⟩)
  else decide (i ∈ B_sub)

private lemma hammingWeight_spliceVec {n' nF nC : ℕ} (I_free I_buf I_ctrl : Finset (Fin n'))
    (hfc : Disjoint I_free I_ctrl) (hfb : Disjoint I_free I_buf) (hbc : Disjoint I_buf I_ctrl)
    (B_sub : Finset (Fin n')) (hB : B_sub ⊆ I_buf)
    (e_free : Fin nF ≃ I_free) (e_ctrl : Fin nC ≃ I_ctrl)
    (x_f : Fin nF → Bool) (x_c : Fin nC → Bool) :
    hammingWeight (spliceVec I_free I_ctrl e_free e_ctrl B_sub x_f x_c) =
      hammingWeight x_f + B_sub.card + hammingWeight x_c := by
  let y := spliceVec I_free I_ctrl e_free e_ctrl B_sub x_f x_c
  let S := Finset.univ.filter fun i : Fin n' => y i = true
  let SF := I_free.filter fun i => y i = true
  let SC := I_ctrl.filter fun i => y i = true
  let SB := I_buf.filter fun i => y i = true
  have hsub_u : S ⊆ SF ∪ SC ∪ SB := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    by_cases hf : i ∈ I_free
    · left; left; exact ⟨hf, hi.2⟩
    · by_cases hc : i ∈ I_ctrl
      · left; right; exact ⟨hc, hi.2⟩
      · right
        have hmemB : i ∈ B_sub := by simpa [y, spliceVec, hf, hc] using hi.2
        exact ⟨hB hmemB, hi.2⟩
  have hsub_l : SF ∪ SC ∪ SB ⊆ S := by
    intro i hi
    rw [Finset.mem_filter]
    rcases Finset.mem_union.mp hi with hiFC | hiB
    · rcases Finset.mem_union.mp hiFC with hiF | hiC
      · exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hiF).2⟩
      · exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hiC).2⟩
    · exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hiB).2⟩
  have heqS : S = SF ∪ SC ∪ SB := Finset.Subset.antisymm hsub_u hsub_l
  have hSF_eq : SF.card = hammingWeight x_f := by
    unfold hammingWeight
    refine Finset.card_bij (fun i hi => e_free.symm ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, by simpa [y, spliceVec, hi.1] using hi.2⟩
    · intro i₁ hi₁ i₂ hi₂ h
      exact congrArg Subtype.val (e_free.symm.injective h)
    · intro t ht
      rw [Finset.mem_filter] at ht
      refine ⟨(e_free t).1, Finset.mem_filter.mpr ⟨(e_free t).2, ?_⟩, by simp⟩
      simpa [y, spliceVec, (e_free t).2] using ht.2
  have hSC_eq : SC.card = hammingWeight x_c := by
    unfold hammingWeight
    refine Finset.card_bij (fun i hi => e_ctrl.symm ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      have hnf : i ∉ I_free := Finset.disjoint_right.mp hfc hi.1
      exact ⟨Finset.mem_univ _, by simpa [y, spliceVec, hnf, hi.1] using hi.2⟩
    · intro i₁ hi₁ i₂ hi₂ h
      exact congrArg Subtype.val (e_ctrl.symm.injective h)
    · intro t ht
      rw [Finset.mem_filter] at ht
      have hnf : (e_ctrl t).1 ∉ I_free := Finset.disjoint_right.mp hfc (e_ctrl t).2
      refine ⟨(e_ctrl t).1, Finset.mem_filter.mpr ⟨(e_ctrl t).2, ?_⟩, by simp⟩
      simpa [y, spliceVec, hnf, (e_ctrl t).2] using ht.2
  have hSB_eq : SB = B_sub := by
    ext i
    rw [Finset.mem_filter]
    constructor
    · intro ⟨hiB, hy⟩
      have hnf : i ∉ I_free := Finset.disjoint_right.mp hfb hiB
      have hnc : i ∉ I_ctrl := Finset.disjoint_left.mp hbc hiB
      simpa [y, spliceVec, hnf, hnc] using hy
    · intro hiSub
      have hiB := hB hiSub
      have hnf : i ∉ I_free := Finset.disjoint_right.mp hfb hiB
      have hnc : i ∉ I_ctrl := Finset.disjoint_left.mp hbc hiB
      exact ⟨hiB, by simp [y, spliceVec, hnf, hnc, hiSub]⟩
  have hd1 : Disjoint SF SC :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hfc
  have hd2 : Disjoint (SF ∪ SC) SB := Finset.disjoint_left.mpr fun i h1 h2 => by
    have hiB := (Finset.mem_filter.mp h2).1
    rcases Finset.mem_union.mp h1 with hF | hC
    · exact Finset.disjoint_right.mp hfb hiB (Finset.mem_filter.mp hF).1
    · exact Finset.disjoint_left.mp hbc hiB (Finset.mem_filter.mp hC).1
  change S.card = hammingWeight x_f + B_sub.card + hammingWeight x_c
  rw [heqS, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    hSF_eq, hSC_eq, hSB_eq]
  ring

/-- Canonical control vector of Hamming weight `min c s`. -/
private def ctrlOfCard {s : ℕ} (c : ℕ) : Fin s → Bool := fun b => decide (b.1 < c)

private lemma hammingWeight_ctrlOfCard {s c : ℕ} (hc : c ≤ s) :
    hammingWeight (ctrlOfCard (s := s) c) = c := by
  unfold hammingWeight ctrlOfCard
  have heq : (Finset.univ.filter fun b : Fin s => decide (b.1 < c) = true) =
      (Finset.range c).attach.image fun b => ⟨b.1, lt_of_lt_of_le (Finset.mem_range.mp b.2) hc⟩ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_image, Finset.mem_attach, Fin.ext_iff]
    constructor
    · intro hb
      exact ⟨⟨b.1, Finset.mem_range.mpr hb⟩, rfl⟩
    · rintro ⟨a, ha⟩
      rw [← ha]
      exact Finset.mem_range.mp a.2
  rw [heq, Finset.card_image_of_injective _ (fun a b h => by
    exact Subtype.ext (congrArg Fin.val h)), Finset.card_attach, Finset.card_range]

/-- **Theorem 28 (`Theorem 4` of LRT '22, Majority Composition Lower Bound):**
There is an explicit positive constant `c₀ > 0` (`c₀ = 1 / 120`) such that for all `1 ≤ k ≤ n`,
`CC_k(Maj_n) ≥ c₀ · (n / k) · min(ln k, ln (n / k))`. -/
private lemma thm28_buffer_core {n n' k m q : ℕ} (hq_pos : 1 ≤ q) (hk : 1 ≤ k)
    (hn_le : n' ≤ n) (hn2' : n ≤ 2 * n' + 1)
    (C_mid : CompDecomp k m (maj n')) (hdeg_mid : ∀ i : Fin n', C_mid.varDeg i ≤ q)
    (hbuf_ge : 3 * 2 ^ (48 * q + 1) * q * k ≤ n' / 2) :
    ∃ n_free : ℕ, n' / 2 ≤ n_free ∧ n ≤ 5 * n_free ∧
      (n_free : ℝ) * (2 : ℝ) ^ (-(24 * (q : ℤ))) ≤ (m : ℝ) + 2 * Real.log ((n : ℝ) + 1) := by
  let R : ℕ := 2 ^ (48 * q)
  let s : ℕ := 2 ^ (48 * q + 1)
  have hR_pos : 1 ≤ R := Nat.one_le_pow _ _ (by decide)
  have hs_eq : s = 2 * R := by dsimp [s, R]; rw [pow_succ']
  have hqk_pos : 1 ≤ q * k := Nat.mul_pos hq_pos hk
  have hs_le_sqk : s ≤ s * q * k := by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_right s hqk_pos
  have hs1 : 1 ≤ s := Nat.one_le_pow _ _ (by decide)
  have hs_sqk1 : 1 ≤ s * q * k := Nat.mul_pos (Nat.mul_pos hs1 hq_pos) hk
  have h2s_le_3sqk : 2 * s + 1 ≤ 3 * s * q * k := by
    have h3 : 3 * s * q * k = 2 * (s * q * k) + s * q * k := by ring
    omega
  have hbuf_s : 3 * s * q * k ≤ n' / 2 := hbuf_ge
  have hsqk_3sqk : s * q * k ≤ 3 * s * q * k := by
    have h3 : 3 * s * q * k = 3 * (s * q * k) := by ring
    omega
  have hs_le_n' : s ≤ n' :=
    le_trans hs_le_sqk (le_trans hsqk_3sqk (le_trans hbuf_s (Nat.div_le_self n' 2)))
  obtain ⟨I_ctrl, hI_ctrl_sub, hI_ctrl_card⟩ :=
    Finset.exists_subset_card_eq (show s ≤ (Finset.univ : Finset (Fin n')).card by simpa)
  let J : Finset (Fin m) := Finset.univ.filter fun j => (C_mid.supp j ∩ I_ctrl).Nonempty
  let I_0_raw : Finset (Fin n') := J.biUnion C_mid.supp
  have hJ_card : J.card ≤ s * q := by
    have hsub : J ⊆ I_ctrl.biUnion fun i => Finset.univ.filter fun j : Fin m => i ∈ C_mid.supp j := by
      intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨i, hi⟩ := hj.2
      rw [Finset.mem_inter] at hi
      exact Finset.mem_biUnion.mpr ⟨i, hi.2, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi.1⟩⟩
    calc J.card ≤ (I_ctrl.biUnion fun i =>
          Finset.univ.filter fun j : Fin m => i ∈ C_mid.supp j).card := Finset.card_le_card hsub
      _ ≤ ∑ i ∈ I_ctrl, (Finset.univ.filter fun j : Fin m => i ∈ C_mid.supp j).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ I_ctrl, q := Finset.sum_le_sum fun i _ => hdeg_mid i
      _ = s * q := by rw [Finset.sum_const, hI_ctrl_card, smul_eq_mul]
  have hI0_raw_card : I_0_raw.card ≤ s * q * k := by
    calc I_0_raw.card ≤ ∑ j ∈ J, (C_mid.supp j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ J, k := Finset.sum_le_sum fun j _ => C_mid.supp_card j
      _ = J.card * k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (s * q) * k := Nat.mul_le_mul_right k hJ_card
  let I_base : Finset (Fin n') := I_0_raw ∪ I_ctrl
  have hIbase_card : I_base.card ≤ 2 * s * q * k := by
    have h1 := Finset.card_union_le I_0_raw I_ctrl
    have h2 : I_0_raw.card + I_ctrl.card ≤ s * q * k + s := by omega
    have h3 : s * q * k + s ≤ 2 * s * q * k := by
      have : s * q * k + s * q * k = 2 * s * q * k := by ring
      omega
    exact le_trans h1 (le_trans h2 h3)
  let need : ℕ := (2 * s + 1) - I_base.card
  have h2sqk_le_half : 2 * s * q * k ≤ n' / 2 := by
    calc 2 * s * q * k ≤ 3 * s * q * k := by
          have : 3 * s * q * k = 2 * s * q * k + s * q * k := by ring
          omega
      _ ≤ n' / 2 := hbuf_ge
  have hIbase_le_half : I_base.card ≤ n' / 2 := le_trans hIbase_card h2sqk_le_half
  have hneed_le : need ≤ (Finset.univ \ I_base).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have h2s : 2 * s + 1 ≤ n' / 2 := le_trans h2s_le_3sqk hbuf_ge
    omega
  obtain ⟨I_pad, hI_pad_sub, hI_pad_card⟩ := Finset.exists_subset_card_eq hneed_le
  let I_0 : Finset (Fin n') := I_base ∪ I_pad
  have hI0_disj : Disjoint I_base I_pad := Finset.disjoint_left.mpr fun i h1 h2 =>
    (Finset.mem_sdiff.mp (hI_pad_sub h2)).2 h1
  have hI0_card : I_0.card = max I_base.card (2 * s + 1) := by
    rw [Finset.card_union_of_disjoint hI0_disj, hI_pad_card]
    dsimp [need]; omega
  have hI0_ge : 2 * s + 1 ≤ I_0.card := by omega
  have hI0_le : I_0.card ≤ n' / 2 := by
    have h2s : 2 * s + 1 ≤ n' / 2 := le_trans h2s_le_3sqk hbuf_ge
    omega
  have hIctrl_sub_I0 : I_ctrl ⊆ I_0 :=
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hI0raw_sub_I0 : I_0_raw ⊆ I_0 :=
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  let I_buf : Finset (Fin n') := I_0 \ I_ctrl
  let I_free : Finset (Fin n') := Finset.univ \ I_0
  let n_free : ℕ := I_free.card
  have hIbuf_card : I_buf.card = I_0.card - s := by
    dsimp [I_buf]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIctrl_sub_I0, hI_ctrl_card]
  have hIfree_card : n_free = n' - I_0.card := by
    dsimp [n_free, I_free]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hnfree_ge : n' / 2 ≤ n_free := by omega
  have h6R_le_half : 6 * R ≤ n' / 2 := by
    have h1 : 3 * (2 * R) ≤ 3 * (2 * R) * (q * k) := Nat.le_mul_of_pos_right _ hqk_pos
    have h2 : 3 * (2 * R) * (q * k) = 3 * s * q * k := by rw [hs_eq]; ring
    omega
  have hn_le_5nfree : n ≤ 5 * n_free := by
    have h12 : 6 ≤ n' / 2 := by omega
    have hn'_le : n' ≤ 2 * n_free := by omega
    omega
  have h2R_le_nfree : 2 * R + 1 ≤ n_free := by omega
  have hIbuf_ge : s + 1 ≤ I_buf.card := by omega
  let M : ℕ := (n_free + 1) / 2
  let bufOnes : ℕ := (n' + 1) / 2 - M - R
  have hM_le : M + R ≤ (n' + 1) / 2 := by dsimp [M]; omega
  have hbufOnes_le : bufOnes ≤ I_buf.card := by dsimp [bufOnes, M]; omega
  obtain ⟨B_sub, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hbufOnes_le
  let e_free : Fin n_free ≃ I_free := (Finset.equivFinOfCardEq (rfl : I_free.card = n_free)).symm
  let e_ctrl : Fin s ≃ I_ctrl := (Finset.equivFinOfCardEq hI_ctrl_card).symm
  have hfc : Disjoint I_free I_ctrl := Finset.disjoint_left.mpr fun i h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (hIctrl_sub_I0 h2)
  have hfb : Disjoint I_free I_buf := Finset.disjoint_left.mpr fun i h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hbc : Disjoint I_buf I_ctrl := disjoint_sdiff_self_left
  let evalMajAt : (Fin m → Bool) → ℕ → Bool := fun u c =>
    C_mid.h fun j => if j ∈ J then C_mid.g j (spliceVec I_free I_ctrl e_free e_ctrl B_sub
      (fun _ => false) (ctrlOfCard c)) else u j
  let h_free : (Fin m → Bool) → ℕ := fun u =>
    M + R - ((Finset.range (2 * R + 1)).filter fun c => !evalMajAt u c).card
  let g_free : Fin m → (Fin n_free → Bool) → Bool := fun j x_f =>
    C_mid.g j (spliceVec I_free I_ctrl e_free e_ctrl B_sub x_f (fun _ => false))
  let C_free : CompDecomp k m (fun x_f => h_free (fun j => g_free j x_f)) :=
    { g := g_free
      supp := fun j => (I_free.attach.filter fun t => t.1 ∈ C_mid.supp j).image fun t => e_free.symm t
      supp_card := fun j => by
        calc ((I_free.attach.filter fun t => t.1 ∈ C_mid.supp j).image fun t => e_free.symm t).card
            ≤ (I_free.attach.filter fun t => t.1 ∈ C_mid.supp j).card := Finset.card_image_le
          _ ≤ (C_mid.supp j).card := by
              refine Finset.card_le_card_of_injOn Subtype.val
                (fun t ht => (Finset.mem_filter.mp ht).2) (fun _ _ _ _ h => Subtype.ext h)
          _ ≤ k := C_mid.supp_card j
      g_depends := fun j x_f t ht => by
        dsimp only [g_free]
        have hnot : (e_free t).1 ∉ C_mid.supp j := by
          intro hmem
          apply ht
          rw [Finset.mem_image]
          exact ⟨e_free t, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hmem⟩, e_free.symm_apply_apply t⟩
        have hfl_eq : spliceVec I_free I_ctrl e_free e_ctrl B_sub (flipBit x_f t) (fun _ => false) =
            flipBit (spliceVec I_free I_ctrl e_free e_ctrl B_sub x_f (fun _ => false)) (e_free t).1 := by
          ext i
          by_cases hi : i = (e_free t).1
          · subst hi; simp [spliceVec, (e_free t).2]
          · by_cases hf : i ∈ I_free
            · have hne : e_free.symm ⟨i, hf⟩ ≠ t := by
                intro heq; apply hi
                have := congrArg e_free heq; simp at this; exact congrArg Subtype.val this
              simp [spliceVec, hf, hi, hne]
            · simp [spliceVec, hf, hi]
        rw [hfl_eq]
        exact C_mid.g_depends j _ (e_free t).1 hnot
      h := h_free
      computes := fun _ => rfl }
  have hdeg_free : ∀ t : Fin n_free, C_free.varDeg t ≤ q := fun t => by
    have hdeg_eq : C_free.varDeg t = C_mid.varDeg (e_free t).1 := by
      unfold CompDecomp.varDeg
      dsimp only [C_free]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
      constructor
      · rintro ⟨a, ha, hat⟩
        have hae : a = e_free t := e_free.symm.injective (by simpa using hat)
        simpa [hae] using ha
      · intro hm
        exact ⟨e_free t, hm, e_free.symm_apply_apply t⟩
    rw [hdeg_eq]
    exact hdeg_mid (e_free t).1
  let D := centralBand n_free R
  have hD : D.Nonempty := centralBand_nonempty (m := n_free) hR_pos
  have hf_band : ∀ x_f ∈ D, h_free (fun j => C_free.g j x_f) = hammingWeight x_f := by
    intro x_f hxD
    dsimp only [D] at hxD
    rw [centralBand, Finset.mem_filter] at hxD
    have hwb := hxD.2
    have heval : ∀ c : ℕ, c ≤ 2 * R →
        evalMajAt (fun j => C_free.g j x_f) c =
          decide (M + R ≤ hammingWeight x_f + c) := by
      intro c hc
      dsimp only [evalMajAt]
      have harg : (fun j => if j ∈ J then C_mid.g j (spliceVec I_free I_ctrl e_free e_ctrl B_sub
          (fun _ => false) (ctrlOfCard c)) else C_free.g j x_f) =
          fun j => C_mid.g j (spliceVec I_free I_ctrl e_free e_ctrl B_sub x_f (ctrlOfCard c)) := by
        funext j
        split_ifs with hj
        · refine (C_mid.g_depends j).eq_of_agree _ _ fun i hi => ?_
          have hiI0 : i ∈ I_0 := hI0raw_sub_I0 (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩)
          have hnf : i ∉ I_free := fun h => (Finset.mem_sdiff.mp h).2 hiI0
          simp [spliceVec, hnf]
        · refine (C_mid.g_depends j).eq_of_agree _ _ fun i hi => ?_
          have hnc : i ∉ I_ctrl := fun hc => hj (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨i, Finset.mem_inter.mpr ⟨hi, hc⟩⟩⟩)
          simp [spliceVec, hnc]
      rw [harg, ← C_mid.computes]
      unfold maj thK
      rw [hammingWeight_spliceVec I_free I_buf I_ctrl hfc hfb hbc B_sub hB_sub e_free e_ctrl,
        hB_card, hammingWeight_ctrlOfCard (by omega : c ≤ s)]
      apply decide_eq_decide.mpr
      dsimp [bufOnes, M]
      omega
    have hfilt : (Finset.range (2 * R + 1)).filter (fun c => !evalMajAt (fun j => C_free.g j x_f) c) =
        Finset.range (M + R - hammingWeight x_f) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hc, he⟩
        rw [heval c (by omega)] at he
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at he
        omega
      · intro hlt
        dsimp [M] at hlt
        refine ⟨by omega, ?_⟩
        rw [heval c (by omega)]
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le]
        omega
    dsimp only [h_free]
    rw [hfilt, Finset.card_range]
    dsimp [M]
    omega
  have hflip : ∀ i : Fin n_free,
      (FinDist.uniform D hD).probEvent (fun x => flipBit x i ∉ D) ≤ (2 : ℝ) ^ (-(24 * (q : ℤ))) := by
    intro i
    have hlt := flip_out_of_centralBand_prob_le hR_pos h2R_le_nfree i
    have hRcast : ((1 : ℝ) / (R : ℝ)) = (2 : ℝ) ^ (-(48 * (q : ℤ))) := by
      dsimp [R]
      rw [one_div, show ((2 ^ (48 * q) : ℕ) : ℝ) = (2 : ℝ) ^ (48 * (q : ℤ)) by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat], zpow_neg]
    have hz : (2 : ℝ) ^ (-(48 * (q : ℤ))) ≤ (2 : ℝ) ^ (-(24 * (q : ℤ))) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    exact le_trans (le_of_lt hlt) (by rw [hRcast]; exact hz)
  have hcor := cor27_partial_hw_m_lb hq_pos D hD _ hf_band C_free hdeg_free hflip
  have hdef := centralBand_log_deficit_le (m := n_free) hR_pos
  have hnfree_le_n : n_free ≤ n := by omega
  have hlog_n : 2 * Real.log ((n_free : ℝ) + 1) ≤ 2 * Real.log ((n : ℝ) + 1) := by
    have : 0 < (n_free : ℝ) + 1 := by positivity
    have hle : (n_free : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hnfree_le_n
    linarith [Real.log_le_log this hle]
  refine ⟨n_free, hnfree_ge, hn_le_5nfree, ?_⟩
  dsimp only [D] at hcor
  linarith

private lemma thm28_root_asymptotic {n n_free k m q : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hq_pos : 1 ≤ q) (hn_le_5nfree : n ≤ 5 * n_free)
    (hmk_le : (m : ℝ) * k ≤ 2 * (n : ℝ) * q)
    (hq_mk : (n : ℝ) * q ≤ 2 * (m : ℝ) * k)
    (hmain : (n_free : ℝ) * (2 : ℝ) ^ (-(24 * (q : ℤ))) ≤ (m : ℝ) + 2 * Real.log ((n : ℝ) + 1)) :
    (1 / 120 : ℝ) * ((n : ℝ) / k) * min (Real.log k) (Real.log ((n : ℝ) / k)) ≤ m := by
  have hk_real : (0 : ℝ) < k := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (le_trans hk hkn)
  have hq_pow : q ≤ 2 ^ q := le_trans (Nat.le_succ q) (nat_add_one_le_two_pow q)
  by_cases hm_split : (n_free : ℝ) / 2 * (2 : ℝ) ^ (-(24 * (q : ℤ))) ≤ m
  · have hpow_le : (k : ℝ) ≤ 20 * (q : ℝ) * (2 : ℝ) ^ (24 * (q : ℤ)) := by
      have hm_ub : (m : ℝ) ≤ 2 * (n : ℝ) * q / k := by rw [le_div_iff₀ hk_real]; exact hmk_le
      have h1 : (n : ℝ) / 10 * (2 : ℝ) ^ (-(24 * (q : ℤ))) ≤ (m : ℝ) := by
        have : (n : ℝ) ≤ 5 * (n_free : ℝ) := by exact_mod_cast hn_le_5nfree
        have : (n : ℝ) / 10 ≤ (n_free : ℝ) / 2 := by linarith
        exact le_trans (mul_le_mul_of_nonneg_right this (by positivity)) hm_split
      have h2 := le_trans h1 hm_ub
      have h3 : (2 : ℝ) ^ (-(24 * (q : ℤ))) / 10 ≤ 2 * (q : ℝ) / k := by
        have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (le_of_lt hn_pos))
        field_simp [ne_of_gt hn_pos, ne_of_gt hk_real] at this ⊢; linarith
      have h4 : (k : ℝ) * (2 : ℝ) ^ (-(24 * (q : ℤ))) ≤ 20 * (q : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hk_real] at h3; linarith
      have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (2 : ℝ) ^ (24 * (q : ℤ)))
      rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, mul_one] at h5
      linarith
    have hk_nat : k ≤ 2 ^ (30 * q) := by
      have h6 : 20 * q * 2 ^ (24 * q) ≤ 2 ^ (30 * q) := by
        calc 20 * q * 2 ^ (24 * q) ≤ 32 * 2 ^ q * 2 ^ (24 * q) := by gcongr; norm_num
          _ = 2 ^ 5 * (2 ^ q * 2 ^ (24 * q)) := by ring
          _ = 2 ^ (25 * q + 5) := by rw [← pow_add, ← pow_add]; congr 1; omega
          _ ≤ 2 ^ (30 * q) := Nat.pow_le_pow_right (by decide) (by omega)
      have hcast : ((20 * q * 2 ^ (24 * q) : ℕ) : ℝ) = 20 * (q : ℝ) * (2 : ℝ) ^ (24 * (q : ℤ)) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat,
          ← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
      have hk_r : (k : ℝ) ≤ ((2 ^ (30 * q) : ℕ) : ℝ) :=
        le_trans hpow_le (by rw [← hcast]; exact_mod_cast h6)
      exact_mod_cast hk_r
    have hlog_k : Real.log k ≤ 30 * (q : ℝ) := by
      have h1 := Real.log_le_log hk_real (by exact_mod_cast hk_nat : (k : ℝ) ≤ 2 ^ (30 * q))
      rw [Real.log_pow] at h1
      have h2 := mul_le_mul_of_nonneg_left (le_of_lt log_two_lt_one)
        (by positivity : 0 ≤ ((30 * q : ℕ) : ℝ))
      have h3 : ((30 * q : ℕ) : ℝ) = 30 * (q : ℝ) := by push_cast; rfl
      linarith
    have hmin_le := le_trans (min_le_left (Real.log k) (Real.log ((n : ℝ) / k))) hlog_k
    have h1 := mul_le_mul_of_nonneg_left hmin_le (le_of_lt hn_pos)
    have hrew : (1 / 120 : ℝ) * ((n : ℝ) / k) * min (Real.log k) (Real.log ((n : ℝ) / k)) =
        ((n : ℝ) * min (Real.log k) (Real.log ((n : ℝ) / k))) / (120 * k) := by ring
    rw [hrew, div_le_iff₀ (by positivity)]
    have hmk_nn : 0 ≤ (m : ℝ) * k := by positivity
    have h3 : (n : ℝ) * (30 * (q : ℝ)) ≤ 120 * (m : ℝ) * k := by linarith
    have h4 : 120 * (m : ℝ) * k = (m : ℝ) * (120 * k) := by ring
    linarith
  have hlog_n_dom : (n : ℝ) / 10 * (2 : ℝ) ^ (-(24 * (q : ℤ))) ≤ 2 * Real.log ((n : ℝ) + 1) := by
    have h1 : (n_free : ℝ) / 2 * (2 : ℝ) ^ (-(24 * (q : ℤ))) ≤ 2 * Real.log ((n : ℝ) + 1) := by linarith
    have : (n : ℝ) / 10 ≤ (n_free : ℝ) / 2 := by
      have : (n : ℝ) ≤ 5 * (n_free : ℝ) := by exact_mod_cast hn_le_5nfree
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right this (by positivity)) h1
  have hn_ub_real : (n : ℝ) ≤ 20 * (2 * Real.sqrt ((n : ℝ) + 1)) * (2 : ℝ) ^ (24 * (q : ℤ)) := by
    have h1 := mul_le_mul_of_nonneg_right hlog_n_dom (by positivity : 0 ≤ (2 : ℝ) ^ (24 * (q : ℤ)))
    rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, mul_one] at h1
    have hls := log_le_two_sqrt (by positivity : 0 < (n : ℝ) + 1)
    have h2 : 20 * Real.log ((n : ℝ) + 1) * (2 : ℝ) ^ (24 * (q : ℤ)) ≤
        20 * (2 * Real.sqrt ((n : ℝ) + 1)) * (2 : ℝ) ^ (24 * (q : ℤ)) := by
      gcongr
    linarith
  have hn_sq_le : (n : ℝ) ^ 2 ≤ 3200 * (n : ℝ) * (2 : ℝ) ^ (48 * (q : ℤ)) := by
    have hsq : (n : ℝ) ^ 2 ≤ (40 * Real.sqrt ((n : ℝ) + 1) * (2 : ℝ) ^ (24 * (q : ℤ))) ^ 2 := by
      have hl : 0 ≤ (n : ℝ) := by positivity
      exact pow_le_pow_left₀ hl (by linarith) 2
    have hrhs : (40 * Real.sqrt ((n : ℝ) + 1) * (2 : ℝ) ^ (24 * (q : ℤ))) ^ 2 =
        1600 * ((n : ℝ) + 1) * (2 : ℝ) ^ (48 * (q : ℤ)) := by
      have hsq_rt : (Real.sqrt ((n : ℝ) + 1)) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hpow2 : ((2 : ℝ) ^ (24 * (q : ℤ))) ^ 2 = (2 : ℝ) ^ (48 * (q : ℤ)) := by
        rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
      calc (40 * Real.sqrt ((n : ℝ) + 1) * (2 : ℝ) ^ (24 * (q : ℤ))) ^ 2
          = 1600 * (Real.sqrt ((n : ℝ) + 1)) ^ 2 * ((2 : ℝ) ^ (24 * (q : ℤ))) ^ 2 := by ring
        _ = 1600 * ((n : ℝ) + 1) * (2 : ℝ) ^ (48 * (q : ℤ)) := by rw [hsq_rt, hpow2]
    have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have h1600 : 1600 * ((n : ℝ) + 1) ≤ 3200 * (n : ℝ) := by linarith
    have hmul : 1600 * ((n : ℝ) + 1) * (2 : ℝ) ^ (48 * (q : ℤ)) ≤
        3200 * (n : ℝ) * (2 : ℝ) ^ (48 * (q : ℤ)) :=
      mul_le_mul_of_nonneg_right h1600 (by positivity)
    linarith
  have hn_nat_ub : n ≤ 2 ^ (60 * q) := by
    have h1 : (n : ℝ) ≤ 3200 * (2 : ℝ) ^ (48 * (q : ℤ)) := by
      have hmul := mul_le_mul_of_nonneg_right hn_sq_le (inv_nonneg.mpr (le_of_lt hn_pos))
      have h2 : (n : ℝ) ^ 2 * (n : ℝ)⁻¹ = n := by field_simp [ne_of_gt hn_pos]
      have h3 : 3200 * (n : ℝ) * (2 : ℝ) ^ (48 * (q : ℤ)) * (n : ℝ)⁻¹ =
          3200 * (2 : ℝ) ^ (48 * (q : ℤ)) := by field_simp [ne_of_gt hn_pos]
      linarith
    have hnat_eq : ((3200 * 2 ^ (48 * q) : ℕ) : ℝ) = 3200 * (2 : ℝ) ^ (48 * (q : ℤ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat,
        ← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
    have hle_n : n ≤ 3200 * 2 ^ (48 * q) := by
      have h1_cast : (n : ℝ) ≤ ((3200 * 2 ^ (48 * q) : ℕ) : ℝ) := by rw [hnat_eq]; exact h1
      exact_mod_cast h1_cast
    have hpow_le : 3200 * 2 ^ (48 * q) ≤ 2 ^ (60 * q) := by
      calc 3200 * 2 ^ (48 * q) ≤ 4096 * 2 ^ (48 * q) := by gcongr; norm_num
        _ = 2 ^ 12 * 2 ^ (48 * q) := by norm_num
        _ = 2 ^ (48 * q + 12) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (60 * q) := Nat.pow_le_pow_right (by decide) (by omega)
    exact le_trans hle_n hpow_le
  have hnk_le : (n : ℝ) / k ≤ (2 : ℝ) ^ (60 * q) := by
    have hk1_r : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (n : ℝ) / k ≤ n := div_le_self (by positivity) hk1_r
    exact le_trans this (by exact_mod_cast hn_nat_ub)
  have hlog_nk : Real.log ((n : ℝ) / k) ≤ 60 * (q : ℝ) := by
    have h1 := Real.log_le_log (by positivity : 0 < (n : ℝ) / k) hnk_le
    rw [Real.log_pow] at h1
    have h2 := mul_le_mul_of_nonneg_left (le_of_lt log_two_lt_one)
      (by positivity : 0 ≤ ((60 * q : ℕ) : ℝ))
    have h3 : ((60 * q : ℕ) : ℝ) = 60 * (q : ℝ) := by push_cast; rfl
    linarith
  have hmin_le := le_trans (min_le_right (Real.log k) (Real.log ((n : ℝ) / k))) hlog_nk
  have h1 := mul_le_mul_of_nonneg_left hmin_le (le_of_lt hn_pos)
  have hrew : (1 / 120 : ℝ) * ((n : ℝ) / k) * min (Real.log k) (Real.log ((n : ℝ) / k)) =
      ((n : ℝ) * min (Real.log k) (Real.log ((n : ℝ) / k))) / (120 * k) := by ring
  rw [hrew, div_le_iff₀ (by positivity)]
  have h3 : (n : ℝ) * (60 * (q : ℝ)) ≤ 120 * (m : ℝ) * k := by linarith
  have h4 : 120 * (m : ℝ) * k = (m : ℝ) * (120 * k) := by ring
  linarith

/-- **Theorem 28 (`Theorem 4` of LRT '22, Majority Composition Lower Bound):**
There is an explicit positive constant `c₀ > 0` (`c₀ = 1 / 120`) such that for all `1 ≤ k ≤ n`,
`CC_k(Maj_n) ≥ c₀ · (n / k) · min(ln k, ln (n / k))`. -/
theorem lrt22_theorem28_maj_composition_lb :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
      c₀ * ((n : ℝ) / k) * min (Real.log k) (Real.log ((n : ℝ) / k)) ≤
        (compComplexity k (maj n) : ℝ) := by
  refine ⟨1 / 120, by norm_num, fun n k hk hkn => ?_⟩
  by_cases htrivial : k = 1 ∨ k = n
  · rcases htrivial with rfl | rfl
    · simp only [Nat.cast_one, Real.log_one]
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _))
        (Nat.cast_nonneg _)
    · have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hnn : (k : ℝ) / (k : ℝ) = 1 := div_self hk0
      rw [hnn, Real.log_one]
      have hmin : min (Real.log k) (0 : ℝ) ≤ 0 := min_le_right _ _
      have hm_nn : (0 : ℝ) ≤ compComplexity k (maj k) := Nat.cast_nonneg _
      have hpref : 0 ≤ (1 / 120 : ℝ) * 1 := by norm_num
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos hpref hmin) hm_nn
  have hk2 : 2 ≤ k := by omega
  have hkn_lt : k < n := by omega
  have hn3 : 3 ≤ n := by omega
  obtain ⟨C0⟩ := exists_optimal_compDecomp (maj n) ⟨n, exists_compDecomp_of_pos hk _⟩
  let m := compComplexity k (maj n)
  have hmk_ge_n : n ≤ m * k := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, C0.varDeg i := Finset.sum_le_sum fun i _ => every_var_queried_maj (by omega) C0 i
      _ ≤ m * k := C0.sum_varDeg_le
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm0' : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm0', zero_mul] at hmk_ge_n
    omega
  by_cases hsmall_n : n < 12 * k
  · have hk_real : (0 : ℝ) < k := by positivity
    have hnk_lt : (n : ℝ) / k < 12 := by rw [div_lt_iff₀ hk_real]; exact_mod_cast hsmall_n
    have hnk_le_m : (n : ℝ) / k ≤ m := by rw [div_le_iff₀ hk_real]; exact_mod_cast hmk_ge_n
    have hlog_le : Real.log ((n : ℝ) / k) ≤ 12 := by
      have hle := Real.log_le_log (by positivity : 0 < (n : ℝ) / k) (le_of_lt hnk_lt)
      have h12 : Real.log 12 ≤ 12 := by
        have := Real.add_one_le_exp (Real.log 12)
        rw [Real.exp_log (by norm_num)] at this
        linarith
      linarith
    by_cases hneg : min (Real.log k) (Real.log ((n : ℝ) / k)) ≤ 0
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg) (Nat.cast_nonneg _)
    · have hmin_nn : 0 ≤ min (Real.log k) (Real.log ((n : ℝ) / k)) := le_of_not_ge hneg
      have hmin_le : min (Real.log k) (Real.log ((n : ℝ) / k)) ≤ 12 :=
        le_trans (min_le_right _ _) hlog_le
      calc (1 / 120 : ℝ) * ((n : ℝ) / k) * min (Real.log k) (Real.log ((n : ℝ) / k))
          ≤ (1 / 120 : ℝ) * (m : ℝ) * 12 := by
            have h1 : (1 / 120 : ℝ) * ((n : ℝ) / k) ≤ (1 / 120 : ℝ) * m := by linarith
            exact mul_le_mul h1 hmin_le hmin_nn (by positivity)
        _ ≤ m := by linarith
  have hn_ge_12k : 12 * k ≤ n := Nat.le_of_not_lt hsmall_n
  let n' : ℕ := n / 2
  have hn'_lt : n' < n := by dsimp [n']; omega
  let q : ℕ := (m * k) / (n - n')
  have hq_pos : 1 ≤ q := Nat.div_pos (le_trans (Nat.sub_le n n') hmk_ge_n) (by omega)
  obtain ⟨I_mid, hI_mid_card, hI_mid_deg⟩ := exists_low_deg_subset hn'_lt C0
  obtain ⟨e_mid, c_mid, heq_maj⟩ := maj_selfContaining n' n (Nat.div_le_self n 2) I_mid hI_mid_card
  let C_red := lemma11_query_reduction C0 I_mid e_mid c_mid
  let C_mid : CompDecomp k m (maj n') :=
    { g := C_red.g, supp := C_red.supp, supp_card := C_red.supp_card,
      g_depends := C_red.g_depends, h := C_red.h,
      computes := fun x => by rw [← heq_maj x]; exact C_red.computes x }
  have hdeg_mid : ∀ i : Fin n', C_mid.varDeg i ≤ q := fun i => by
    change C_red.varDeg i ≤ q
    rw [lemma11_varDeg_eq]
    exact hI_mid_deg (e_mid i).1 (e_mid i).2
  have hk_real : (0 : ℝ) < k := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hq_mk : (n : ℝ) * q ≤ 2 * (m : ℝ) * k := by
    have h1 : (n - n') * q ≤ m * k := Nat.mul_div_le (m * k) (n - n')
    have h2 : n ≤ 2 * (n - n') := by dsimp [n']; omega
    have h3 : n * q ≤ 2 * m * k := by
      calc n * q ≤ (2 * (n - n')) * q := Nat.mul_le_mul_right q h2
        _ = 2 * ((n - n') * q) := by ring
        _ ≤ 2 * (m * k) := Nat.mul_le_mul_left 2 h1
        _ = 2 * m * k := by ring
    exact_mod_cast h3
  have hmk_le : (m : ℝ) * k ≤ 2 * (n : ℝ) * q := by
    have hlt : m * k < (n - n') * (q + 1) := Nat.lt_mul_div_succ (m * k) (by omega)
    have h1 : (n - n') * (q + 1) ≤ n * (2 * q) := Nat.mul_le_mul (Nat.sub_le n n') (by omega)
    have h3 : m * k ≤ 2 * n * q := by
      calc m * k ≤ (n - n') * (q + 1) := le_of_lt hlt
        _ ≤ n * (2 * q) := h1
        _ = 2 * n * q := by ring
    exact_mod_cast h3
  let s : ℕ := 2 ^ (48 * q + 1)
  have hq_pow : q ≤ 2 ^ q := le_trans (Nat.le_succ q) (nat_add_one_le_two_pow q)
  by_cases hbuf : n' / 2 < 3 * s * q * k
  · have hn_le : n ≤ 2 ^ (55 * q) * k := by
      have hn3' : n ≤ 3 * n' := by omega
      have hsqk_pos : 1 ≤ s * q * k :=
        Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hq_pos) hk
      have hn'_ub : n' ≤ 7 * s * q * k := by
        have h1 : n' ≤ 2 * (n' / 2) + 1 := by omega
        have h2 : 2 * (n' / 2) + 1 ≤ 2 * (3 * s * q * k) + 1 := by omega
        have h3 : 2 * (3 * s * q * k) + 1 = 6 * (s * q * k) + 1 := by ring
        have h4 : 6 * (s * q * k) + 1 ≤ 6 * (s * q * k) + s * q * k := by omega
        have h5 : 6 * (s * q * k) + s * q * k = 7 * s * q * k := by ring
        omega
      have h21 : n ≤ 21 * s * q * k := by
        calc n ≤ 3 * n' := hn3'
          _ ≤ 3 * (7 * s * q * k) := Nat.mul_le_mul_left 3 hn'_ub
          _ = 21 * s * q * k := by ring
      calc n ≤ 21 * s * q * k := h21
        _ ≤ 32 * 2 ^ (48 * q + 1) * 2 ^ q * k := by
            have h21' : 21 ≤ 32 := by decide
            gcongr
        _ = (2 ^ 5 * 2 ^ (48 * q + 1) * 2 ^ q) * k := by
            have h32 : (32 : ℕ) = 2 ^ 5 := by decide
            rw [h32]
        _ = 2 ^ (5 + (48 * q + 1) + q) * k := by rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ (55 * q) * k :=
            Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by decide) (by omega))
    have hnk_le : (n : ℝ) / k ≤ (2 : ℝ) ^ (55 * q) := by
      rw [div_le_iff₀ hk_real]
      exact_mod_cast hn_le
    have hlog_nk : Real.log ((n : ℝ) / k) ≤ 55 * (q : ℝ) := by
      have h1 := Real.log_le_log (by positivity : 0 < (n : ℝ) / k) hnk_le
      rw [Real.log_pow] at h1
      have h2 := mul_le_mul_of_nonneg_left (le_of_lt log_two_lt_one)
        (by positivity : 0 ≤ ((55 * q : ℕ) : ℝ))
      have h3 : ((55 * q : ℕ) : ℝ) = 55 * (q : ℝ) := by push_cast; rfl
      linarith
    have hmin_le := le_trans (min_le_right (Real.log k) (Real.log ((n : ℝ) / k))) hlog_nk
    have h1 := mul_le_mul_of_nonneg_left hmin_le (le_of_lt hn_pos)
    have hrew : (1 / 120 : ℝ) * ((n : ℝ) / k) * min (Real.log k) (Real.log ((n : ℝ) / k)) =
        ((n : ℝ) * min (Real.log k) (Real.log ((n : ℝ) / k))) / (120 * k) := by ring
    rw [hrew, div_le_iff₀ (by positivity)]
    have hmk_nn : 0 ≤ (m : ℝ) * k := by positivity
    have h3 : (n : ℝ) * (55 * (q : ℝ)) ≤ 120 * (m : ℝ) * k := by linarith
    have h4 : 120 * (m : ℝ) * k = (m : ℝ) * (120 * k) := by ring
    linarith
  have hbuf_ge : 3 * s * q * k ≤ n' / 2 := Nat.le_of_not_lt hbuf
  obtain ⟨n_free, _, hn5, hmain⟩ :=
    thm28_buffer_core hq_pos hk (Nat.div_le_self n 2) (by omega) C_mid hdeg_mid hbuf_ge
  exact thm28_root_asymptotic hk hkn hq_pos hn5 hmk_le hq_mk hmain

/-- Strict positive-regime wrapper for `Theorem 28` (`2 ≤ k` and `2 * k ≤ n`):
guarantees `CC_k(Maj_n) ≥ c₀ · (n / k) · min(ln k, ln (n / k))` with strictly positive minimum. -/
theorem lrt22_theorem28_maj_composition_strict_lb :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (n k : ℕ), 2 ≤ k → 2 * k ≤ n →
      0 < min (Real.log k) (Real.log ((n : ℝ) / k)) ∧
      c₀ * ((n : ℝ) / k) * min (Real.log k) (Real.log ((n : ℝ) / k)) ≤
        (compComplexity k (maj n) : ℝ) := by
  obtain ⟨c₀, hc₀, hthm⟩ := lrt22_theorem28_maj_composition_lb
  refine ⟨c₀, hc₀, fun n k hk hkn => ⟨?_, hthm n k (by omega) (by omega)⟩⟩
  refine lt_min (Real.log_pos (by exact_mod_cast (by omega : 1 < k))) ?_
  apply Real.log_pos
  rw [one_lt_div (by positivity : (0 : ℝ) < k)]
  exact_mod_cast (by omega : k < n)

/-- **Theorem 1 (`Theorem 1` of LRT '22, Subpolynomial Locality Regime):**
Whenever `1 ≤ k` and `k ^ 2 ≤ n`, `CC_k(Maj_n) ≥ c₀ · (n / k) · ln k`. -/
theorem lrt22_theorem1_maj_subpoly_lb :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (n k : ℕ), 1 ≤ k → k ^ 2 ≤ n →
      c₀ * ((n : ℝ) / k) * Real.log k ≤ (compComplexity k (maj n) : ℝ) := by
  obtain ⟨c₀, hc₀, hthm⟩ := lrt22_theorem28_maj_composition_lb
  refine ⟨c₀, hc₀, fun n k hk hsq => ?_⟩
  have hk_pos : (0 : ℝ) < k := by positivity
  have hkn : k ≤ n := le_trans (Nat.le_self_pow (by decide) k) hsq
  have hk_le_nk : (k : ℝ) ≤ (n : ℝ) / k := by
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast (by nlinarith : k * k ≤ n)
  have hlog : Real.log k ≤ Real.log ((n : ℝ) / k) := Real.log_le_log hk_pos hk_le_nk
  have hmin : min (Real.log k) (Real.log ((n : ℝ) / k)) = Real.log k := min_eq_left hlog
  simpa [hmin] using hthm n k hk hkn

/-! ## Section 3: Matching Sharpness Upper Bounds (`Parity_n` and `Maj_n`) -/

/-- Parity of `n` Boolean inputs (`true` iff Hamming weight is odd). -/
def parityVec {n : ℕ} (x : Fin n → Bool) : Bool :=
  decide (hammingWeight x % 2 = 1)

private lemma mod_two_sum_eq {α : Type*} (S : Finset α) (f : α → ℕ) :
    (∑ a ∈ S, f a) % 2 = (∑ a ∈ S, (f a % 2)) % 2 := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, ih]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod]

private def blockPart (n k : ℕ) (j : Fin ((n + k - 1) / k)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.1 / k = j.1

private lemma blockPart_card {n k : ℕ} (hk : 1 ≤ k) (j : Fin ((n + k - 1) / k)) :
    (blockPart n k j).card ≤ k := by
  have hinj : (blockPart n k j).card ≤ (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_le_card_of_injOn (fun i => ⟨i.1 % k, Nat.mod_lt _ hk⟩)
      (fun _ _ => Finset.mem_univ _) (fun i₁ hi₁ i₂ hi₂ h => ?_)
    rw [Finset.mem_coe, blockPart, Finset.mem_filter] at hi₁ hi₂
    have hm : i₁.1 % k = i₂.1 % k := congrArg Fin.val h
    have hv : i₁.1 = i₂.1 := by
      rw [← Nat.div_add_mod i₁.1 k, ← Nat.div_add_mod i₂.1 k, hi₁.2, hi₂.2, hm]
    exact Fin.ext hv
  simpa using hinj

private lemma blockPart_filter_flip {n k : ℕ} (j : Fin ((n + k - 1) / k))
    (x : Fin n → Bool) {i : Fin n} (hi : i ∉ blockPart n k j) :
    (blockPart n k j).filter (fun t => flipBit x i t = true) =
      (blockPart n k j).filter (fun t => x t = true) := by
  refine Finset.filter_congr fun t ht => ?_
  have hti : t ≠ i := fun heq => hi (heq ▸ ht)
  simp [hti]

private lemma blockPart_sum_hw {n k : ℕ} (hk : 1 ≤ k) (x : Fin n → Bool) :
    hammingWeight x = ∑ j : Fin ((n + k - 1) / k),
      ((blockPart n k j).filter fun i => x i = true).card := by
  let b : ℕ := (n + k - 1) / k
  have hn_le_bk : n ≤ b * k := by
    have hlt : n + k - 1 < (b + 1) * k := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ (n + k - 1) hk
    rw [Nat.add_one_mul] at hlt
    omega
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin b))
      fun j => (blockPart n k j).filter fun i => x i = true := by
    intro j₁ _ j₂ _ hne
    exact Finset.disjoint_left.mpr fun i hi₁ hi₂ => by
      rw [Finset.mem_filter, blockPart, Finset.mem_filter] at hi₁ hi₂
      exact hne (Fin.ext (hi₁.1.2.symm.trans hi₂.1.2))
  have hunion : (Finset.univ : Finset (Fin b)).biUnion
      (fun j => (blockPart n k j).filter fun i => x i = true) =
      Finset.univ.filter fun i : Fin n => x i = true := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, blockPart]
    constructor
    · rintro ⟨_, _, hx⟩; exact hx
    · intro hx
      have hdiv_lt : i.1 / k < b :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_le i.isLt (by rw [mul_comm]; exact hn_le_bk))
      exact ⟨⟨i.1 / k, hdiv_lt⟩, rfl, hx⟩
  unfold hammingWeight
  rw [← hunion, Finset.card_biUnion hdisj]

private def encBit (m j : ℕ) : Bool := decide ((m / 2 ^ j) % 2 = 1)

private def decBits {w : ℕ} (u : Fin w → Bool) : ℕ :=
  ∑ b : Fin w, if u b then 2 ^ b.1 else 0

private lemma decBits_encBit {w m : ℕ} (hm : m < 2 ^ w) :
    decBits (fun b : Fin w => encBit m b.1) = m := by
  induction w generalizing m with
  | zero =>
      simp only [pow_zero] at hm
      have hm0 : m = 0 := by omega
      subst hm0; simp [decBits]
  | succ w ih =>
      unfold decBits
      rw [Fin.sum_univ_succ]
      have hm2 : m / 2 < 2 ^ w := by rw [pow_succ'] at hm; omega
      have htail : (∑ x : Fin w, if encBit m x.succ.1 then 2 ^ x.succ.1 else 0) =
          2 * decBits (fun b : Fin w => encBit (m / 2) b.1) := by
        unfold decBits
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have henc : encBit m x.succ.1 = encBit (m / 2) x.1 := by
          unfold encBit
          rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
        rw [henc, Fin.val_succ, pow_succ']
        split_ifs <;> ring
      rw [htail, ih hm2]
      have h0 : encBit m (0 : Fin (w + 1)).1 = decide (m % 2 = 1) := by simp [encBit]
      change (if encBit m (0 : Fin (w + 1)).1 = true then 2 ^ 0 else 0) + 2 * (m / 2) = m
      rw [h0]
      rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod <;> simp [hmod] <;> omega

/-- **Sharpness Contrast (`Parity_n`):** `CC_k(Parity_n) ≤ ⌈n / k⌉` for all `1 ≤ k`, showing
that majority is strictly harder than parity under `k`-local composition (`Θ((n/k) log k)` vs
`O(n/k)`). -/
theorem parity_compComplexity_le (n k : ℕ) (hk : 1 ≤ k) :
    compComplexity k (parityVec (n := n)) ≤ (n + k - 1) / k := by
  let b : ℕ := (n + k - 1) / k
  refine compComplexity_le_of_decomp (m := b)
    { g := fun j x => decide (((blockPart n k j).filter fun i => x i = true).card % 2 = 1)
      supp := blockPart n k
      supp_card := blockPart_card hk
      g_depends := fun j x i hi => by
        dsimp only
        rw [blockPart_filter_flip j x hi]
      h := fun u => decide ((∑ j : Fin b, if u j then 1 else 0) % 2 = 1)
      computes := fun x => by
        unfold parityVec
        rw [blockPart_sum_hw hk x, mod_two_sum_eq]
        apply congrArg (fun z : ℕ => decide (z % 2 = 1))
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases Nat.mod_two_eq_zero_or_one
            ((blockPart n k j).filter fun i => x i = true).card with h0 | h1
        · simp [h0]
        · simp [h1] }

/-- **Sharpness Upper Bound (`Maj_n`):** `CC_k(Maj_n) ≤ ⌈n / k⌉ · ⌈log₂ (k + 1)⌉` for all
`1 ≤ k`, matching `lrt22_theorem28_maj_composition_lb` up to constant factors in `log k`. -/
theorem maj_compComplexity_ub (n k : ℕ) (hk : 1 ≤ k) :
    compComplexity k (maj n) ≤ ((n + k - 1) / k) * Nat.clog 2 (k + 1) := by
  let b : ℕ := (n + k - 1) / k
  let w : ℕ := Nat.clog 2 (k + 1)
  let eqv : (Fin b × Fin w) ≃ Fin (b * w) := finProdFinEquiv
  have hpow : k + 1 ≤ 2 ^ w := Nat.le_pow_clog (by decide) (k + 1)
  let gfn : Fin (b * w) → (Fin n → Bool) → Bool := fun p x =>
    let pair := eqv.symm p
    encBit ((blockPart n k pair.1).filter fun i => x i = true).card pair.2.1
  let suppfn : Fin (b * w) → Finset (Fin n) := fun p => blockPart n k (eqv.symm p).1
  refine compComplexity_le_of_decomp (m := b * w)
    { g := gfn
      supp := suppfn
      supp_card := fun p => blockPart_card hk (eqv.symm p).1
      g_depends := fun p x i hi => by
        dsimp only [gfn, suppfn] at hi ⊢
        rw [blockPart_filter_flip (eqv.symm p).1 x hi]
      h := fun u => decide ((n + 1) / 2 ≤ ∑ j : Fin b, decBits fun t : Fin w => u (eqv (j, t)))
      computes := fun x => by
        unfold maj thK
        rw [blockPart_sum_hw hk x]
        apply congrArg (fun z : ℕ => decide ((n + 1) / 2 ≤ z))
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcard_lt : ((blockPart n k j).filter fun i => x i = true).card < 2 ^ w := by
          have h1 := Finset.card_filter_le (blockPart n k j) fun i => x i = true
          have h2 := le_trans h1 (blockPart_card hk j)
          omega
        symm
        convert decBits_encBit hcard_lt using 2
        funext t
        simp [gfn] }

/-! ## Section 4: Native Leveled Bounded-Width Branching Programs (`Theorem 3`) -/

/-- A native leveled branching program on `n` Boolean inputs of exact per-layer width `W` and
uniform length `L` (avoiding the `(L + 1) · W` width inflation of `leveled_of_boolBP`). -/
structure LeveledWidthBP (n W L : Nat) where
  -- Strict positivity of the layer width.
  W_pos : 0 < W
  -- Initial state in layer `0`.
  start : Fin W
  -- Input variable queried at each `(layer, state)` node.
  var : Fin L → Fin W → Fin n
  -- Transition from `(layer, state)` on input bit `Bool` to next layer state.
  next : Fin L → Fin W → Bool → Fin W
  -- Boolean output bit at sink layer `L`.
  out : Fin W → Bool

namespace LeveledWidthBP

/-- Oblivious predicate: every node in layer `t` queries the same variable `var t 0`. -/
def IsOblivious {n W L : Nat} (B : LeveledWidthBP n W L) : Prop :=
  ∀ (t : Fin L) (s₁ s₂ : Fin W), B.var t s₁ = B.var t s₂

/-- Execute `B` starting from `(t₀, s)` for `d` steps on input `x` (freezing once `t ≥ L`). -/
def stepFromAt {n W L : Nat} (B : LeveledWidthBP n W L) (x : Input n)
    (t₀ : Nat) (s : Fin W) : Nat → Fin W
  | 0 => s
  | d + 1 =>
      let cur := B.stepFromAt x t₀ s d
      let t := t₀ + d
      if ht : t < L then B.next ⟨t, ht⟩ cur (x (B.var ⟨t, ht⟩ cur)) else cur

/-- State visited by `B` at layer `t` on input `x`. -/
def stateAt {n W L : Nat} (B : LeveledWidthBP n W L) (x : Input n) (t : Nat) : Fin W :=
  B.stepFromAt x 0 B.start t

/-- Boolean output produced by `B` on input `x`. -/
def eval {n W L : Nat} (B : LeveledWidthBP n W L) (x : Input n) : Bool :=
  B.out (B.stateAt x L)

/-- Predicate stating that `B` computes `f` on all inputs. -/
def Computes {n W L : Nat} (B : LeveledWidthBP n W L) (f : Input n → Bool) : Prop :=
  ∀ x : Input n, B.eval x = f x

/-- One-step recurrence for `stepFromAt`. -/
@[simp] theorem stepFromAt_succ {n W L : Nat} (B : LeveledWidthBP n W L) (x : Input n)
    (t₀ : Nat) (s : Fin W) (d : Nat) :
    B.stepFromAt x t₀ s (d + 1) =
      let cur := B.stepFromAt x t₀ s d
      if ht : t₀ + d < L then B.next ⟨t₀ + d, ht⟩ cur (x (B.var ⟨t₀ + d, ht⟩ cur)) else cur := rfl

/-- Composition / additivity of `stepFromAt` over consecutive step counts. -/
theorem stepFromAt_add {n W L : Nat} (B : LeveledWidthBP n W L) (x : Input n)
    (t₀ : Nat) (s : Fin W) (d₁ d₂ : Nat) :
    B.stepFromAt x t₀ s (d₁ + d₂) =
      B.stepFromAt x (t₀ + d₁) (B.stepFromAt x t₀ s d₁) d₂ := by
  induction d₂ with
  | zero => rfl
  | succ d₂ ih =>
      rw [← Nat.add_assoc, stepFromAt_succ, stepFromAt_succ, ih]
      simp [Nat.add_assoc]

/-- Once `stepFromAt` reaches or passes layer `L`, state transitions freeze. -/
theorem stepFromAt_freeze {n W L : Nat} (B : LeveledWidthBP n W L) (x : Input n)
    {t₀ : Nat} (ht : L ≤ t₀) (s : Fin W) (d : Nat) :
    B.stepFromAt x t₀ s d = s := by
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [stepFromAt_succ, ih]
      have hnot : ¬ (t₀ + d < L) := by omega
      simp [hnot]

private def toBoolBPIsSink (W L : Nat) (p : Fin ((L + 1) * W)) : Bool :=
  decide (L ≤ p.1 / W)

private def toBoolBPVar {n W L : Nat} (hn : 0 < n) (B : LeveledWidthBP n W L)
    (p : Fin ((L + 1) * W)) : Fin n :=
  if ht : p.1 / W < L then B.var ⟨p.1 / W, ht⟩ ⟨p.1 % W, Nat.mod_lt _ B.W_pos⟩
  else ⟨0, hn⟩

private def toBoolBPNext {n W L : Nat} (B : LeveledWidthBP n W L)
    (p : Fin ((L + 1) * W)) (b : Bool) : Fin ((L + 1) * W) :=
  if ht : p.1 / W < L then
    ⟨(p.1 / W + 1) * W + (B.next ⟨p.1 / W, ht⟩ ⟨p.1 % W, Nat.mod_lt _ B.W_pos⟩ b).1, by
      have hnext := (B.next ⟨p.1 / W, ht⟩ ⟨p.1 % W, Nat.mod_lt _ B.W_pos⟩ b).isLt
      have hmul : (p.1 / W + 1) * W + W ≤ (L + 1) * W := by
        have := Nat.mul_le_mul_right W (by omega : p.1 / W + 2 ≤ L + 1)
        nlinarith
      omega⟩
  else p

private lemma toBoolBPNext_val {n W L : Nat} (B : LeveledWidthBP n W L)
    (p : Fin ((L + 1) * W)) (b : Bool) :
    (toBoolBPNext B p b).1 =
      if ht : p.1 / W < L then
        (p.1 / W + 1) * W + (B.next ⟨p.1 / W, ht⟩ ⟨p.1 % W, Nat.mod_lt _ B.W_pos⟩ b).1
      else p.1 := by
  unfold toBoolBPNext; split_ifs <;> rfl

private lemma toBoolBPIsSink_eq (W L : Nat) (p : Fin ((L + 1) * W)) (t : Nat)
    (hdiv : p.1 / W = t) : toBoolBPIsSink W L p = decide (L ≤ t) := by
  unfold toBoolBPIsSink; rw [hdiv]

private lemma toBoolBPVar_eq {n W L : Nat} (hn : 0 < n) (B : LeveledWidthBP n W L)
    (p : Fin ((L + 1) * W)) (t : Fin L) (s : Fin W)
    (hdiv : p.1 / W = t.1) (hmod : p.1 % W = s.1) :
    toBoolBPVar hn B p = B.var t s := by
  have ht : p.1 / W < L := hdiv ▸ t.isLt
  unfold toBoolBPVar
  simp only [ht, ↓reduceDIte]
  have h1 : (⟨p.1 / W, ht⟩ : Fin L) = t := Fin.ext hdiv
  have h2 : (⟨p.1 % W, Nat.mod_lt _ B.W_pos⟩ : Fin W) = s := Fin.ext hmod
  rw [h1, h2]

private lemma toBoolBPNext_val_eq {n W L : Nat} (B : LeveledWidthBP n W L)
    (p : Fin ((L + 1) * W)) (t : Fin L) (s : Fin W) (b : Bool)
    (hdiv : p.1 / W = t.1) (hmod : p.1 % W = s.1) :
    (toBoolBPNext B p b).1 = (t.1 + 1) * W + (B.next t s b).1 := by
  have ht : p.1 / W < L := hdiv ▸ t.isLt
  rw [toBoolBPNext_val]
  simp only [ht, ↓reduceDIte]
  have h1 : (⟨p.1 / W, ht⟩ : Fin L) = t := Fin.ext hdiv
  have h2 : (⟨p.1 % W, Nat.mod_lt _ B.W_pos⟩ : Fin W) = s := Fin.ext hmod
  rw [h1, h2, hdiv]

private lemma stepFrom_toBoolBP {n W L : Nat} (hn : 0 < n) (B : LeveledWidthBP n W L)
    (x : Input n) : ∀ (t : Nat) (ht : t ≤ L),
    stepFrom (toBoolBPIsSink W L) (toBoolBPVar hn B) (toBoolBPNext B) x
      ⟨B.start.1, by
        have := B.start.isLt
        have hW : W ≤ (L + 1) * W := Nat.le_mul_of_pos_left W (by omega : 0 < L + 1)
        omega⟩ t =
      ⟨t * W + (B.stateAt x t).1, by
        have := (B.stateAt x t).isLt
        have := Nat.mul_le_mul_right W (by omega : t + 1 ≤ L + 1)
        nlinarith⟩
  | 0, _ => Fin.ext (by simp [stateAt, stepFromAt, stepFrom])
  | t + 1, ht => by
      have ih := stepFrom_toBoolBP hn B x t (Nat.le_of_succ_le ht)
      have hst_lt : (B.stateAt x t).1 < W := (B.stateAt x t).isLt
      have hdiv : (t * W + (B.stateAt x t).1) / W = t := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ B.W_pos, Nat.div_eq_of_lt hst_lt, Nat.zero_add]
      have hmod : (t * W + (B.stateAt x t).1) % W = (B.stateAt x t).1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hst_lt]
      have ht_lt : t < L := Nat.lt_of_succ_le ht
      let p : Fin ((L + 1) * W) := ⟨t * W + (B.stateAt x t).1, by
        have := Nat.mul_le_mul_right W (by omega : t + 1 ≤ L + 1)
        nlinarith⟩
      have his : toBoolBPIsSink W L p = false := by
        rw [toBoolBPIsSink_eq W L p t hdiv]
        exact decide_eq_false (by omega)
      rw [stepFrom, ih, his]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply Fin.ext
      rw [toBoolBPNext_val_eq B p ⟨t, ht_lt⟩ (B.stateAt x t) _ hdiv hmod,
        toBoolBPVar_eq hn B p ⟨t, ht_lt⟩ (B.stateAt x t) hdiv hmod]
      have hst_succ : B.stateAt x (t + 1) =
          B.next ⟨t, ht_lt⟩ (B.stateAt x t) (x (B.var ⟨t, ht_lt⟩ (B.stateAt x t))) := by
        change B.stepFromAt x 0 B.start (t + 1) = _
        rw [stepFromAt_succ]
        simp only [Nat.zero_add, ht_lt, ↓reduceDIte]
        rfl
      rw [hst_succ]

/-- Direct width-preserving embedding of a `LeveledWidthBP n W L` into
`Ajtai05BooleanBPCore.BoolBP n` with `(L + 1) * W` total states (layer width stays `W`). -/
def toBoolBP {n W L : Nat} (hn : 0 < n) (B : LeveledWidthBP n W L) : BoolBP n where
  size := (L + 1) * W
  size_pos := Nat.mul_pos (Nat.succ_pos L) B.W_pos
  length := L
  start := ⟨B.start.1, by
    have := B.start.isLt
    have hW : W ≤ (L + 1) * W := Nat.le_mul_of_pos_left W (by omega : 0 < L + 1)
    omega⟩
  isSink := toBoolBPIsSink W L
  var := toBoolBPVar hn B
  next := toBoolBPNext B
  out p := B.out ⟨p.1 % W, Nat.mod_lt _ B.W_pos⟩
  halts x := by
    rw [stepFrom_toBoolBP hn B x L le_rfl]
    dsimp only [toBoolBPIsSink]
    have hdiv : (L * W + (B.stateAt x L).1) / W = L := by
      have := (B.stateAt x L).isLt
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ B.W_pos, Nat.div_eq_of_lt this, Nat.zero_add]
    rw [hdiv]
    exact decide_eq_true le_rfl

/-- `toBoolBP` evaluates identically to the underlying `LeveledWidthBP` on every input. -/
theorem toBoolBP_eval {n W L : Nat} (hn : 0 < n) (B : LeveledWidthBP n W L) (x : Input n) :
    (B.toBoolBP hn).eval x = B.eval x := by
  have hval : ((B.toBoolBP hn).stateAt x L).1 = L * W + (B.stateAt x L).1 :=
    congrArg Fin.val (stepFrom_toBoolBP hn B x L le_rfl)
  apply congrArg B.out
  apply Fin.ext
  change ((B.toBoolBP hn).stateAt x L).1 % W = (B.stateAt x L).1
  rw [hval, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (B.stateAt x L).isLt]

end LeveledWidthBP

/-- Layered-width witness on an `Ajtai05BooleanBPCore.BoolBP n`, capturing exact width `W` and
length `L` without conflating width with total state count `(L + 1) * W`. -/
def BoolBPHasLayeredWidth {n : Nat} (B : BoolBP n) (W L : Nat) : Prop :=
  ∃ (lev : LeveledWidthBP n W L) (emb : Fin (L + 1) → Fin W → Fin B.size),
    B.length = L ∧
    emb ⟨0, Nat.zero_lt_succ L⟩ lev.start = B.start ∧
    (∀ (t : Fin L) (s : Fin W),
      B.isSink (emb t.castSucc s) = false ∧
      B.var (emb t.castSucc s) = lev.var t s ∧
      ∀ b : Bool, B.next (emb t.castSucc s) b = emb t.succ (lev.next t s b)) ∧
    (∀ s : Fin W, B.isSink (emb (Fin.last L) s) = true ∧
      B.out (emb (Fin.last L) s) = lev.out s)

/-- `toBoolBP` embeds any `LeveledWidthBP n W L` cleanly with `BoolBPHasLayeredWidth W L`. -/
theorem leveledWidthBP_toBoolBP_hasLayeredWidth {n W L : Nat} (hn : 0 < n)
    (B : LeveledWidthBP n W L) : BoolBPHasLayeredWidth (B.toBoolBP hn) W L := by
  refine ⟨B, fun t s => ⟨t.1 * W + s.1, by
    change t.1 * W + s.1 < (L + 1) * W
    have h1 := Nat.mul_le_mul_right W (by omega : t.1 + 1 ≤ L + 1)
    have h2 := s.isLt
    nlinarith⟩, rfl, Fin.ext (by simp [LeveledWidthBP.toBoolBP]), ?_, ?_⟩
  · intro t s
    have hps : t.1 * W + s.1 < (L + 1) * W := by
      have h1 := Nat.mul_le_mul_right W (by omega : t.1 + 1 ≤ L + 1)
      have h2 := s.isLt
      nlinarith
    let p : Fin ((L + 1) * W) := ⟨t.1 * W + s.1, hps⟩
    have hdiv : p.1 / W = t.1 := by
      dsimp only [p]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ B.W_pos, Nat.div_eq_of_lt s.isLt, Nat.zero_add]
    have hmod : p.1 % W = s.1 := by
      dsimp only [p]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
    have hns : (B.toBoolBP hn).isSink ⟨t.1 * W + s.1, hps⟩ = false := by
      change LeveledWidthBP.toBoolBPIsSink W L p = false
      rw [LeveledWidthBP.toBoolBPIsSink_eq W L p t.1 hdiv]
      exact decide_eq_false (by omega)
    refine ⟨hns, ?_, ?_⟩
    · exact LeveledWidthBP.toBoolBPVar_eq hn B p t s hdiv hmod
    · intro b
      apply Fin.ext
      change (LeveledWidthBP.toBoolBPNext B p b).1 = t.succ.1 * W + (B.next t s b).1
      rw [LeveledWidthBP.toBoolBPNext_val_eq B p t s b hdiv hmod]
      simp [Fin.succ]
  · intro s
    have hdiv : (L * W + s.1) / W = L := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ B.W_pos, Nat.div_eq_of_lt s.isLt, Nat.zero_add]
    have hmod : (L * W + s.1) % W = s.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
    refine ⟨?_, ?_⟩
    · dsimp only [LeveledWidthBP.toBoolBP, LeveledWidthBP.toBoolBPIsSink, Fin.last]
      rw [hdiv]; exact decide_eq_true le_rfl
    · dsimp only [LeveledWidthBP.toBoolBP, Fin.last]
      have hsfin : (⟨(L * W + s.1) % W, Nat.mod_lt _ B.W_pos⟩ : Fin W) = s := Fin.ext hmod
      rw [hsfin]

/-- Any `BoolBP` witnessing `BoolBPHasLayeredWidth W L` is computed by a `LeveledWidthBP n W L`. -/
theorem exists_leveledWidthBP_of_hasLayeredWidth {n W L : Nat} {B : BoolBP n}
    (hlay : BoolBPHasLayeredWidth B W L) {f : Input n → Bool} (hcomp : B.Computes f) :
    ∃ lev : LeveledWidthBP n W L, lev.Computes f := by
  obtain ⟨lev, emb, hlen, hstart, hstep, hsink⟩ := hlay
  refine ⟨lev, fun x => ?_⟩
  have hinv : ∀ t : Nat, ∀ ht : t ≤ L,
      B.stateAt x t = emb ⟨t, Nat.lt_succ_of_le ht⟩ (lev.stateAt x t) := by
    intro t ht
    induction t with
    | zero => exact hstart.symm
    | succ t ih =>
        have hprev := ih (Nat.le_of_succ_le ht)
        have ht_lt : t < L := Nat.lt_of_succ_le ht
        have hcast : (⟨t, Nat.lt_succ_of_le (Nat.le_of_succ_le ht)⟩ : Fin (L + 1)) =
            (⟨t, ht_lt⟩ : Fin L).castSucc := rfl
        rw [hcast] at hprev
        obtain ⟨hns, hvar, hnext⟩ := hstep ⟨t, ht_lt⟩ (lev.stateAt x t)
        rw [BoolBP.stateAt_succ, BoolBP.step, hprev, hns]
        simp only [Bool.false_eq_true, ↓reduceIte, hvar, hnext]
        congr 1
        change _ = lev.stepFromAt x 0 lev.start (t + 1)
        rw [LeveledWidthBP.stepFromAt_succ]
        simp [ht_lt, LeveledWidthBP.stateAt]
  have hL := hinv L le_rfl
  rw [← hcomp x, BoolBP.eval, hlen, hL]
  change lev.eval x = B.out (emb (Fin.last L) (lev.stateAt x L))
  exact (hsink (lev.stateAt x L)).2.symm

private def evalSegments {n W L : Nat} (B : LeveledWidthBP n W L) (numSegs : Nat)
    (b_bits : Nat) (u : (Fin numSegs × Fin W × Fin b_bits) → Bool) : Fin W :=
  let rec go (r : Nat) (_hr : r ≤ numSegs) (cur : Fin W) : Fin W :=
    if hlt : r < numSegs then
      let val := decBits (fun b : Fin b_bits => u (⟨r, hlt⟩, cur, b))
      let nxt := if hv : val < W then ⟨val, hv⟩ else ⟨0, B.W_pos⟩
      go (r + 1) hlt nxt
    else cur
  go 0 (Nat.zero_le numSegs) B.start

private lemma evalSegments_eq {n W L : Nat} (B : LeveledWidthBP n W L) (step numSegs : Nat)
    (hlen : L ≤ numSegs * step) (x : Input n) (hW_bits : W ≤ 2 ^ (Nat.clog 2 W)) :
    let u : (Fin numSegs × Fin W × Fin (Nat.clog 2 W)) → Bool := fun ⟨r, s, b⟩ =>
      encBit (B.stepFromAt x (r.1 * step) s step).1 b.1
    evalSegments B numSegs (Nat.clog 2 W) u = B.stateAt x L := by
  intro u
  have hdown : ∀ (d : Nat) (_hd : d ≤ numSegs) (hr : numSegs - d ≤ numSegs),
      evalSegments.go B numSegs (Nat.clog 2 W) u (numSegs - d) hr
        (B.stateAt x ((numSegs - d) * step)) =
      B.stateAt x (numSegs * step) := by
    intro d
    induction d with
    | zero =>
        intro _ hr
        simp only [Nat.sub_zero] at hr ⊢
        rw [evalSegments.go]
        simp
    | succ d ih =>
        intro hd hr
        have hlt : numSegs - (d + 1) < numSegs := by omega
        have hstep_succ : numSegs - (d + 1) + 1 = numSegs - d := by omega
        rw [evalSegments.go]
        simp only [hlt, ↓reduceDIte]
        let s_cur := B.stateAt x ((numSegs - (d + 1)) * step)
        have hlt_pow := lt_of_lt_of_le (B.stepFromAt x ((numSegs - (d + 1)) * step) s_cur step).isLt hW_bits
        have heq_val : decBits (fun b : Fin (Nat.clog 2 W) =>
            u (⟨numSegs - (d + 1), hlt⟩, s_cur, b)) =
            (B.stepFromAt x ((numSegs - (d + 1)) * step) s_cur step).1 := decBits_encBit hlt_pow
        have hdec : (if hv : decBits (fun b : Fin (Nat.clog 2 W) =>
              u (⟨numSegs - (d + 1), hlt⟩, s_cur, b)) < W then
            ⟨decBits _, hv⟩ else ⟨0, B.W_pos⟩) =
            B.stepFromAt x ((numSegs - (d + 1)) * step) s_cur step := by
          simp only [heq_val, Fin.isLt, ↓reduceDIte, Fin.eta]
        rw [hdec]
        have hnext_st : B.stepFromAt x ((numSegs - (d + 1)) * step) s_cur step =
            B.stateAt x ((numSegs - d) * step) := by
          have heq : (numSegs - d) * step = (numSegs - (d + 1)) * step + step := by
            rw [← hstep_succ, Nat.add_mul, Nat.one_mul]
          unfold LeveledWidthBP.stateAt
          dsimp only [s_cur]
          rw [heq, B.stepFromAt_add, Nat.zero_add]
          rfl
        have hgo_eq : evalSegments.go B numSegs (Nat.clog 2 W) u (numSegs - (d + 1) + 1) hlt
            (B.stateAt x ((numSegs - d) * step)) =
            evalSegments.go B numSegs (Nat.clog 2 W) u (numSegs - d) (Nat.sub_le _ _)
              (B.stateAt x ((numSegs - d) * step)) := by
          congr 1
        rw [hnext_st, hgo_eq, ih (Nat.le_of_succ_le hd) (Nat.sub_le _ _)]
  have h0 := hdown numSegs le_rfl (Nat.sub_le _ _)
  simp only [Nat.sub_self, Nat.zero_mul] at h0
  change evalSegments B numSegs (Nat.clog 2 W) u = _ at h0
  rw [h0]
  obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le hlen
  calc B.stateAt x (numSegs * step)
      = B.stepFromAt x 0 B.start (L + rem) := by unfold LeveledWidthBP.stateAt; rw [hrem]
    _ = B.stepFromAt x (0 + L) (B.stepFromAt x 0 B.start L) rem := B.stepFromAt_add x 0 B.start L rem
    _ = B.stepFromAt x L (B.stateAt x L) rem := by simp only [Nat.zero_add]; rfl
    _ = B.stateAt x L := B.stepFromAt_freeze x le_rfl (B.stateAt x L) rem

private def segIdxEquiv (R W b_bits : Nat) :
    Fin (R * W * b_bits) ≃ (Fin R × Fin W × Fin b_bits) :=
  (finProdFinEquiv (m := R * W) (n := b_bits)).symm.trans
    (((finProdFinEquiv (m := R) (n := W)).symm.prodCongr (Equiv.refl (Fin b_bits))).trans
      (Equiv.prodAssoc (Fin R) (Fin W) (Fin b_bits)))

/-- Oblivious segment reduction (`step = k`): any oblivious `LeveledWidthBP n W L` computing `f`
satisfies `CC_k(f) ≤ ⌈L / k⌉ · W · ⌈log₂ W⌉`. -/
theorem oblivious_leveledBP_segment_compComplexity_le {n W L k : Nat}
    (hk : 1 ≤ k) (B : LeveledWidthBP n W L) (hobl : B.IsOblivious)
    {f : Input n → Bool} (hcomp : B.Computes f) :
    compComplexity k f ≤ ((L + k - 1) / k) * W * Nat.clog 2 W := by
  let R : Nat := (L + k - 1) / k
  let b_bits : Nat := Nat.clog 2 W
  have hL_le : L ≤ R * k := by
    have hlt : L + k - 1 < (R + 1) * k := by rw [mul_comm]; exact Nat.lt_mul_div_succ (L + k - 1) hk
    rw [Nat.add_one_mul] at hlt
    omega
  let segSupp (r : Fin R) : Finset (Fin n) :=
    ((Finset.range k).filter fun d => r.1 * k + d < L).attach.image fun d =>
      B.var ⟨r.1 * k + d.1, by have h := d.2; rw [Finset.mem_filter] at h; exact h.2⟩ ⟨0, B.W_pos⟩
  have hsupp_card : ∀ r : Fin R, (segSupp r).card ≤ k := fun r =>
    le_trans Finset.card_image_le
      (by rw [Finset.card_attach]; exact le_trans (Finset.card_filter_le _ _) (by simp))
  have hdep : ∀ (r : Fin R) (s : Fin W) (d : Nat) (hd : d ≤ k),
      DependsOn (segSupp r) (fun x => B.stepFromAt x (r.1 * k) s d) := by
    intro r s d hd
    induction d with
    | zero => intro x i _; rfl
    | succ d ih =>
        intro x i hi
        dsimp only
        rw [LeveledWidthBP.stepFromAt_succ, LeveledWidthBP.stepFromAt_succ]
        have hcur := ih (Nat.le_of_succ_le hd) x i hi
        dsimp only at hcur
        rw [hcur]
        split_ifs with ht
        · have hvar_mem : B.var ⟨r.1 * k + d, ht⟩ (B.stepFromAt x (r.1 * k) s d) ∈ segSupp r := by
            rw [hobl ⟨r.1 * k + d, ht⟩ _ ⟨0, B.W_pos⟩]
            refine Finset.mem_image.mpr ⟨⟨d, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hd, ht⟩⟩, Finset.mem_attach _ _, rfl⟩
          have hne : B.var ⟨r.1 * k + d, ht⟩ (B.stepFromAt x (r.1 * k) s d) ≠ i :=
            fun heq => hi (heq ▸ hvar_mem)
          simp [hne]
        · rfl
  let eqv' := segIdxEquiv R W b_bits
  refine compComplexity_le_of_decomp (m := R * W * b_bits)
    { g := fun p x => let q := eqv' p; encBit (B.stepFromAt x (q.1.1 * k) q.2.1 k).1 q.2.2.1
      supp := fun p => segSupp (eqv' p).1
      supp_card := fun p => hsupp_card (eqv' p).1
      g_depends := fun p x i hi => by
        have hst := hdep (eqv' p).1 (eqv' p).2.1 k le_rfl x i hi
        dsimp only at hst ⊢
        rw [hst]
      h := fun u => B.out (evalSegments B R b_bits fun q => u (eqv'.symm q))
      computes := fun x => by
        rw [← hcomp x, LeveledWidthBP.eval]
        congr 1
        symm
        convert evalSegments_eq B k R hL_le x (Nat.le_pow_clog (by decide) W) using 2
        ext ⟨r, s, b⟩
        simp }

/-- General layered segment reduction (`step = ⌊k / W⌋`): any `LeveledWidthBP n W L` computing
`f` satisfies `CC_k(f) ≤ ⌈L / ⌊k / W⌋⌉ · W · ⌈log₂ W⌉` whenever `W ≤ k`. -/
theorem leveledBP_segment_compComplexity_le {n W L k : Nat}
    (hk : W ≤ k) (B : LeveledWidthBP n W L)
    {f : Input n → Bool} (hcomp : B.Computes f) :
    let step := k / W
    compComplexity k f ≤ ((L + step - 1) / step) * W * Nat.clog 2 W := by
  intro step
  have hstep_pos : 1 ≤ step := Nat.div_pos hk B.W_pos
  have hstep_W : step * W ≤ k := Nat.div_mul_le_self k W
  let R : Nat := (L + step - 1) / step
  let b_bits : Nat := Nat.clog 2 W
  have hL_le : L ≤ R * step := by
    have hlt : L + step - 1 < (R + 1) * step := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ (L + step - 1) hstep_pos
    rw [Nat.add_one_mul] at hlt
    omega
  let segSupp (r : Fin R) : Finset (Fin n) :=
    ((Finset.range step ×ˢ Finset.univ).filter fun p : Nat × Fin W => r.1 * step + p.1 < L).attach.image
      fun p => B.var ⟨r.1 * step + p.1.1, by have h := p.2; rw [Finset.mem_filter] at h; exact h.2⟩ p.1.2
  have hsupp_card : ∀ r : Fin R, (segSupp r).card ≤ k := fun r => by
    calc (segSupp r).card
        ≤ ((Finset.range step ×ˢ (Finset.univ : Finset (Fin W))).filter
            fun p : Nat × Fin W => r.1 * step + p.1 < L).attach.card := Finset.card_image_le
      _ = ((Finset.range step ×ˢ (Finset.univ : Finset (Fin W))).filter _).card := Finset.card_attach
      _ ≤ (Finset.range step ×ˢ (Finset.univ : Finset (Fin W))).card := Finset.card_filter_le _ _
      _ = step * W := by simp [Finset.card_product]
      _ ≤ k := hstep_W
  have hdep : ∀ (r : Fin R) (s : Fin W) (d : Nat) (hd : d ≤ step),
      DependsOn (segSupp r) (fun x => B.stepFromAt x (r.1 * step) s d) := by
    intro r s d hd
    induction d with
    | zero => intro x i _; rfl
    | succ d ih =>
        intro x i hi
        dsimp only
        rw [LeveledWidthBP.stepFromAt_succ, LeveledWidthBP.stepFromAt_succ]
        have hcur := ih (Nat.le_of_succ_le hd) x i hi
        dsimp only at hcur
        rw [hcur]
        split_ifs with ht
        · have hmem : B.var ⟨r.1 * step + d, ht⟩ (B.stepFromAt x (r.1 * step) s d) ∈ segSupp r := by
            rw [Finset.mem_image]
            refine ⟨⟨(d, B.stepFromAt x (r.1 * step) s d), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hd, Finset.mem_univ _⟩, ht⟩⟩,
              Finset.mem_attach _ _, rfl⟩
          have hne : B.var ⟨r.1 * step + d, ht⟩ (B.stepFromAt x (r.1 * step) s d) ≠ i :=
            fun heq => hi (heq ▸ hmem)
          simp [hne]
        · rfl
  let eqv' := segIdxEquiv R W b_bits
  refine compComplexity_le_of_decomp (m := R * W * b_bits)
    { g := fun p x => let q := eqv' p; encBit (B.stepFromAt x (q.1.1 * step) q.2.1 step).1 q.2.2.1
      supp := fun p => segSupp (eqv' p).1
      supp_card := fun p => hsupp_card (eqv' p).1
      g_depends := fun p x i hi => by
        have hst := hdep (eqv' p).1 (eqv' p).2.1 step le_rfl x i hi
        dsimp only at hst ⊢
        rw [hst]
      h := fun u => B.out (evalSegments B R b_bits fun q => u (eqv'.symm q))
      computes := fun x => by
        rw [← hcomp x, LeveledWidthBP.eval]
        congr 1
        symm
        convert evalSegments_eq B step R hL_le x (Nat.le_pow_clog (by decide) W) using 2
        ext ⟨r, s, b⟩
        simp }

private lemma leveledWidthBP_maj_half_length {n W L : Nat} (hn : 1 ≤ n)
    (B : LeveledWidthBP n W L) (hcomp : B.Computes (maj n)) : (n + 1) / 2 ≤ L := by
  let t : Nat := (n + 1) / 2
  have ht_le : t ≤ (Finset.univ : Finset (Fin n)).card := by simp [t]; omega
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq ht_le
  let x : Input n := indicator S
  let Q : Finset (Fin n) := (Finset.range L).image fun r =>
    if hr : r < L then B.var ⟨r, hr⟩ (B.stateAt x r) else ⟨0, hn⟩
  have hQ_sub : S ⊆ Q := by
    intro i hiS
    by_contra hiQ
    have hinv : ∀ r : Nat, r ≤ L → B.stateAt (flipBit x i) r = B.stateAt x r := by
      intro r hr
      induction r with
      | zero => rfl
      | succ r ih =>
          have hprev := ih (Nat.le_of_succ_le hr)
          have hr_lt : r < L := Nat.lt_of_succ_le hr
          have hne : B.var ⟨r, hr_lt⟩ (B.stateAt x r) ≠ i := by
            intro heq
            apply hiQ
            rw [Finset.mem_image]
            refine ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
            simp [hr_lt, heq]
          change B.stepFromAt (flipBit x i) 0 B.start (r + 1) = B.stepFromAt x 0 B.start (r + 1)
          rw [LeveledWidthBP.stepFromAt_succ, LeveledWidthBP.stepFromAt_succ]
          have hprev' : B.stepFromAt (flipBit x i) 0 B.start r = B.stepFromAt x 0 B.start r := hprev
          simp only [Nat.zero_add, hr_lt, ↓reduceDIte, hprev']
          have hst : B.stepFromAt x 0 B.start r = B.stateAt x r := rfl
          rw [hst, flipBit_ne _ hne]
    have hev : B.eval (flipBit x i) = B.eval x := by
      unfold LeveledWidthBP.eval
      rw [hinv L le_rfl]
    rw [hcomp, hcomp] at hev
    have hxi : x i = true := by simp [x, indicator, hiS]
    have hmx : maj n x = true := by
      unfold maj thK
      rw [hammingWeight_indicator, hScard]
      exact decide_eq_true le_rfl
    have hmfl : maj n (flipBit x i) = false := by
      unfold maj thK
      have := hammingWeight_flipBit_of_true x i hxi
      rw [hammingWeight_indicator, hScard] at this
      exact decide_eq_false (by omega)
    rw [hmx, hmfl] at hev
    cases hev
  calc t = S.card := hScard.symm
    _ ≤ Q.card := Finset.card_le_card hQ_sub
    _ ≤ (Finset.range L).card := Finset.card_image_le
    _ = L := Finset.card_range L

/-- **Theorem 3 (`Theorem 2` of LRT '22, Bounded-Width Branching Program Lower Bound):**
For every fixed width `W ≥ 2`, there is a constant `cW > 0` such that any leveled width-`W`
branching program computing `Maj_n` (`n ≥ 4`) has length `L ≥ cW · n · ln n`. -/
theorem lrt22_theorem3_leveled_width_bp_lb {W : Nat} (hW : 2 ≤ W) :
    ∃ cW : ℝ, 0 < cW ∧ ∀ (n L : Nat), 4 ≤ n → ∀ (B : LeveledWidthBP n W L),
      B.Computes (maj n) → cW * (n : ℝ) * Real.log (n : ℝ) ≤ (L : ℝ) := by
  obtain ⟨c₀, hc₀, hthm28⟩ := lrt22_theorem28_maj_composition_lb
  let cW : ℝ := min (c₀ / (16 * (W : ℝ) ^ 2 * (Nat.clog 2 W : ℝ))) (1 / (10 * (W : ℝ) ^ 2))
  have hclog_pos : 0 < Nat.clog 2 W := Nat.clog_pos (by decide) (by omega)
  have hcW : 0 < cW := by
    dsimp [cW]
    refine lt_min (div_pos hc₀ (by positivity)) (by positivity)
  refine ⟨cW, hcW, fun n L hn4 B hcomp => ?_⟩
  have hL_half := leveledWidthBP_maj_half_length (by omega) B hcomp
  by_cases hsmall : n < (2 * W) ^ 2
  · have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_ub : Real.log (n : ℝ) ≤ 4 * (W : ℝ) ^ 2 := by
      have h1 : Real.log (n : ℝ) ≤ (n : ℝ) := by
        have := Real.add_one_le_exp (Real.log (n : ℝ))
        rw [Real.exp_log hn_pos] at this
        linarith
      have h2 : (n : ℝ) ≤ 4 * (W : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : n ≤ 4 * W ^ 2)
      linarith
    have hcW_le : cW ≤ 1 / (10 * (W : ℝ) ^ 2) := min_le_right _ _
    have hL_ge : (2 / 5 : ℝ) * (n : ℝ) ≤ (L : ℝ) := by
      have : (2 * n : ℝ) ≤ 5 * L := by exact_mod_cast (by omega : 2 * n ≤ 5 * L)
      linarith
    calc cW * (n : ℝ) * Real.log (n : ℝ)
        ≤ (1 / (10 * (W : ℝ) ^ 2)) * (n : ℝ) * (4 * (W : ℝ) ^ 2) := by
          have h1 : cW * (n : ℝ) ≤ (1 / (10 * (W : ℝ) ^ 2)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hcW_le (le_of_lt hn_pos)
          exact mul_le_mul h1 hlog_ub (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
            (by positivity)
      _ = (2 / 5 : ℝ) * (n : ℝ) := by field_simp [show (W : ℝ) ≠ 0 by positivity]; ring
      _ ≤ (L : ℝ) := hL_ge
  have hn_sq : (2 * W) ^ 2 ≤ n := Nat.le_of_not_lt hsmall
  let k : Nat := Nat.sqrt n
  have hk_ge_2W : 2 * W ≤ k := Nat.le_sqrt.mpr (by nlinarith)
  have hk_ge_W : W ≤ k := by omega
  have hk_ge_4 : 4 ≤ k := by omega
  have hk2_le_n : k ^ 2 ≤ n := Nat.sqrt_le' n
  have hkn : k ≤ n := le_trans (Nat.le_self_pow (by decide) k) hk2_le_n
  have hn_lt_k4 : n ≤ k ^ 4 := by
    have h1 : n < (k + 1) ^ 2 := Nat.lt_succ_sqrt' n
    have h2 : k + 1 ≤ k * k := by nlinarith
    have h3 : (k + 1) ^ 2 ≤ (k * k) ^ 2 := Nat.pow_le_pow_left h2 2
    calc n ≤ (k + 1) ^ 2 := le_of_lt h1
      _ ≤ (k * k) ^ 2 := h3
      _ = k ^ 4 := by ring
  have hlog_n : Real.log (n : ℝ) ≤ 4 * Real.log (k : ℝ) := by
    have hk_pos : (0 : ℝ) < k := by positivity
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < n)
      (by exact_mod_cast hn_lt_k4 : (n : ℝ) ≤ (k : ℝ) ^ 4)
    rw [Real.log_pow] at h1
    push_cast at h1; linarith
  have hseg := leveledBP_segment_compComplexity_le hk_ge_W B hcomp
  dsimp only at hseg
  let step : Nat := k / W
  have hstep_pos : 1 ≤ step := Nat.div_pos hk_ge_W B.W_pos
  have hk_le_2stepW : k ≤ 2 * step * W := by
    have hdiv : k < W * (step + 1) := Nat.lt_mul_div_succ k B.W_pos
    have h1 : step + 1 ≤ 2 * step := by omega
    nlinarith
  have hL_ge_step : step ≤ L := by
    have hk2 : 2 * k ≤ k ^ 2 := by nlinarith
    have hsk : step ≤ k := Nat.div_le_self k W
    omega
  have hR_le : (((L + step - 1) / step : ℕ) : ℝ) ≤ 2 * (L : ℝ) / (step : ℝ) := by
    have hnat : (L + step - 1) / step ≤ 2 * (L / step) := by
      have hL_lt : L < L / step * step + step := by
        simpa [Nat.mul_add, Nat.mul_comm] using Nat.lt_mul_div_succ L hstep_pos
      have hlt2 : L + step - 1 < (L / step + 2) * step := by
        rw [Nat.add_mul]; omega
      have hdiv2 : (L + step - 1) / step ≤ L / step + 1 :=
        Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hstep_pos).mpr hlt2)
      have h1 : 1 ≤ L / step := Nat.div_pos hL_ge_step hstep_pos
      omega
    have h2 : ((L / step : ℕ) : ℝ) ≤ (L : ℝ) / (step : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self L step
    have h1r : (((L + step - 1) / step : ℕ) : ℝ) ≤ 2 * ((L / step : ℕ) : ℝ) := by exact_mod_cast hnat
    have hmul_div : 2 * ((L : ℝ) / (step : ℝ)) = 2 * (L : ℝ) / (step : ℝ) := by ring
    linarith
  have hcc_lb := hthm28 n k (by omega) hkn
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_le_nk : (k : ℝ) ≤ (n : ℝ) / k := by
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast (by rw [← sq]; exact hk2_le_n : k * k ≤ n)
  have hmin_eq : min (Real.log k) (Real.log ((n : ℝ) / k)) = Real.log k :=
    min_eq_left (Real.log_le_log hk_pos hk_le_nk)
  rw [hmin_eq] at hcc_lb
  have hcc_ub : (compComplexity k (maj n) : ℝ) ≤
      2 * (L : ℝ) / (step : ℝ) * (W : ℝ) * (Nat.clog 2 W : ℝ) := by
    have hseg_r : (compComplexity k (maj n) : ℝ) ≤
        (((L + step - 1) / step : ℕ) : ℝ) * (W : ℝ) * (Nat.clog 2 W : ℝ) := by
      exact_mod_cast hseg
    have : (((L + step - 1) / step : ℕ) : ℝ) * (W : ℝ) * (Nat.clog 2 W : ℝ) ≤
        2 * (L : ℝ) / (step : ℝ) * (W : ℝ) * (Nat.clog 2 W : ℝ) := by
      gcongr
    exact le_trans hseg_r this
  have hstep_inv : (1 : ℝ) / (step : ℝ) ≤ 2 * (W : ℝ) / (k : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hk_pos]
    exact_mod_cast (by linarith [hk_le_2stepW] : 1 * k ≤ 2 * W * step)
  have hL_comb : c₀ * ((n : ℝ) / k) * Real.log (k : ℝ) ≤
      4 * (W : ℝ) ^ 2 * (Nat.clog 2 W : ℝ) * (L : ℝ) / (k : ℝ) := by
    have h1 : 2 * (L : ℝ) / (step : ℝ) * (W : ℝ) * (Nat.clog 2 W : ℝ) =
        2 * (L : ℝ) * (1 / (step : ℝ)) * (W : ℝ) * (Nat.clog 2 W : ℝ) := by ring
    have h2 : 2 * (L : ℝ) * (1 / (step : ℝ)) * (W : ℝ) * (Nat.clog 2 W : ℝ) ≤
        2 * (L : ℝ) * (2 * (W : ℝ) / (k : ℝ)) * (W : ℝ) * (Nat.clog 2 W : ℝ) := by
      gcongr
    have h3 : 2 * (L : ℝ) * (2 * (W : ℝ) / (k : ℝ)) * (W : ℝ) * (Nat.clog 2 W : ℝ) =
        4 * (W : ℝ) ^ 2 * (Nat.clog 2 W : ℝ) * (L : ℝ) / (k : ℝ) := by ring
    linarith [hcc_lb, hcc_ub, h1, h2, h3]
  have hcancel : c₀ * (n : ℝ) * Real.log (k : ℝ) ≤
      4 * (W : ℝ) ^ 2 * (Nat.clog 2 W : ℝ) * (L : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hL_comb (le_of_lt hk_pos)
    have hlhs : c₀ * ((n : ℝ) / k) * Real.log (k : ℝ) * k = c₀ * (n : ℝ) * Real.log (k : ℝ) := by
      field_simp [ne_of_gt hk_pos]
    have hrhs : 4 * (W : ℝ) ^ 2 * (Nat.clog 2 W : ℝ) * (L : ℝ) / (k : ℝ) * k =
        4 * (W : ℝ) ^ 2 * (Nat.clog 2 W : ℝ) * (L : ℝ) := by
      field_simp [ne_of_gt hk_pos]
    linarith
  have hlog_comb : (c₀ / 4) * (n : ℝ) * Real.log (n : ℝ) ≤
      4 * (W : ℝ) ^ 2 * (Nat.clog 2 W : ℝ) * (L : ℝ) := by
    nlinarith [hcancel, hlog_n, show 0 ≤ c₀ * (n : ℝ) by positivity]
  have hden_pos : 0 < 4 * (W : ℝ) ^ 2 * (Nat.clog 2 W : ℝ) := by positivity
  have hcW_le : cW ≤ c₀ / (16 * (W : ℝ) ^ 2 * (Nat.clog 2 W : ℝ)) := min_le_left _ _
  have h1 : (c₀ / (16 * (W : ℝ) ^ 2 * (Nat.clog 2 W : ℝ))) * (n : ℝ) * Real.log (n : ℝ) ≤ (L : ℝ) := by
    rw [show (c₀ / (16 * (W : ℝ) ^ 2 * (Nat.clog 2 W : ℝ))) * (n : ℝ) * Real.log (n : ℝ) =
      ((c₀ / 4) * (n : ℝ) * Real.log (n : ℝ)) / (4 * (W : ℝ) ^ 2 * (Nat.clog 2 W : ℝ)) by ring,
      div_le_iff₀ hden_pos]
    linarith
  have hn_log_nn : 0 ≤ (n : ℝ) * Real.log (n : ℝ) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
  have h2 : cW * ((n : ℝ) * Real.log (n : ℝ)) ≤
      (c₀ / (16 * (W : ℝ) ^ 2 * (Nat.clog 2 W : ℝ))) * ((n : ℝ) * Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_right hcW_le hn_log_nn
  linarith

/-- **Theorem 3 (`Ajtai05BooleanBPCore.BoolBP` Corollary):** any general `BoolBP n` with
`BoolBPHasLayeredWidth W L` (`2 ≤ W`, `n ≥ 4`) computing `Maj_n` must have length `L ≥ cW · n · ln n`. -/
theorem lrt22_theorem3_bounded_width_bp_length_lb {W : Nat} (hW : 2 ≤ W) :
    ∃ cW : ℝ, 0 < cW ∧ ∀ (n L : Nat), 4 ≤ n → ∀ (B : BoolBP n),
      BoolBPHasLayeredWidth B W L → B.Computes (maj n) →
      cW * (n : ℝ) * Real.log (n : ℝ) ≤ (L : ℝ) := by
  obtain ⟨cW, hcW, hthm⟩ := lrt22_theorem3_leveled_width_bp_lb hW
  refine ⟨cW, hcW, fun n L hn B hlay hcomp => ?_⟩
  obtain ⟨lev, hlev⟩ := exists_leveledWidthBP_of_hasLayeredWidth hlay hcomp
  exact hthm n L hn lev hlev

end PNP.LRT22MajorityCompositionAndBPTheorem
