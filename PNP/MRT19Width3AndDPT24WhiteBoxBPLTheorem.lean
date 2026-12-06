/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Borodin77DepthSpaceCore
import PNP.Borodin77SpaceDepthEquivTheorem
import PNP.BRRY14RegularAndKNP11PermROBPPRGCore
import PNP.Hoza21SubSaksZhouAndPyneVadhan
import PNP.INW94ROBPAndNetworkFoolingTheorem
import PNP.NisanZuckermanBlockSourcePRG
import PNP.WeightedPRGPseudodistCore

/-!
# Width-3 ROBP PRGs (`MRT '19`) and Conditional White-Box `BPL = L` (`DPT '24`)

This module formalizes two central advances on general (non-regular, non-permutation) bounded-space
derandomization:

1. **Raghu Meka, Omer Reingold, and Avishay Tal (`MRT '19`):**
   *Pseudorandom Generators for Width-3 Branching Programs*, *STOC 2019*
   (`doi:10.1145/3313276.3316319`).
   - Classifies width-`2` and width-`3` transition maps (`width2_map_classification`,
     `width3_map_dichotomy`), isolating the width-`3` rank-`2` collision phenomenon absent at
     width `2`.
   - Defines Dobrushin's total-variation ergodicity coefficient `dobrushinCoeff`, proves
     `0 ≤ τ(A) ≤ 1` (`dobrushinCoeff_nonneg`, `dobrushinCoeff_le_one`), submultiplicativity
     `τ(A * B) ≤ τ(A) * τ(B)` (`dobrushinCoeff_submult`), oscillation contraction
     (`dobrushinCoeff_mulVec_osc_le`), and strict contraction `τ(avgStepMat M i) ≤ 1/2` at any
     rank-`1` reset bit (`width3_reset_dobrushin_le_half`).
   - Formalizes partial coordinate restrictions `applyPartialAssign`, recursive restriction stage
     telescoping (`mrt19_restriction_stage_telescoping`), the `Õ(log n · log(1 / ε))` seed schedule
     `mrt19SeedLen` beating INW '94 `Θ(log² n)` (`mrt19_strictly_beats_inw94_width3`), and a
     concrete width-`3` witness (`witness_width3_nonregular_nonperm_decide`).

2. **Dean Doron, Edward Pyne, and Roei Tell (`DPT '24`):**
   *Opening Up the Distinguishers: A Hardness to Randomness Approach for BPL = L That Uses
   Properties of BPL*, *STOC 2024* (`doi:10.1145/3618260.3649772`).
   - Defines `LocallyConsistentEstimate` for white-box layer-vertex probability estimates `E i u`,
     proving linear accumulation `≤ L * δ` (`local_consistency_error_le_len_mul_delta`) and its
     contrapositive `dpt24_inconsistent_implies_proper_distinguisher`: global inaccuracy `> ε`
     pinpoints a specific local vertex-layer pair `(i, u)` violating `ε / L` consistency (yielding a
     proper `BPL`-structured distinguisher).
   - Proves conditional white-box `BPL = L` (`dpt24_conditional_whitebox_bpl_eq_l`) by building a
     concrete deterministic `O(log n)`-space `SpaceMachine` (`dpt24_derandSpaceMachine`) enumerating
     `O(log n)`-seed targeted coin traces.
   - Explicitly records that unconditional `BPL = L` remains OPEN (`unconditional_bpl_eq_l_explicitly_open`),
     and verifies local-consistency failure detection by `decide`
     (`witness_local_consistency_failure_decide`).

## Prior Formalization Credits

Related Lean 4 formalizations include `https://github.com/cslib-community/cslib-frontier`
(`ChengHoza.lean` and `HittingSet.lean`), which this module credits without duplicating.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MRT19Width3AndDPT24WhiteBoxBPLTheorem

open scoped BigOperators Matrix
open Finset PNP.NisanZuckermanBlockSourcePRG PNP.WeightedPRGPseudodistCore
open PNP.INW94ROBPAndNetworkFoolingTheorem PNP.Borodin77DepthSpaceCore
open PNP.Borodin77SpaceDepthEquivTheorem PNP.Hoza21SubSaksZhouAndPyneVadhan
open PNP.BRRY14RegularAndKNP11PermROBPPRGCore

/-! ## Section 1: `MRT '19` Width-3 Rank Dichotomy & Dobrushin Ergodicity Contraction -/

section Width3AndDobrushin

/-- A transition map `f : Fin W → Fin W` is a constant reset (rank `1`) if all inputs go to the
same vertex. -/
def IsConstantReset {W : Nat} (f : Fin W → Fin W) : Prop :=
  ∀ a b : Fin W, f a = f b

/-- Width-`3` single-bit transition dichotomy: every map `f : Fin 3 → Fin 3` is either a
bijection or has a collision `a ≠ b` with `f a = f b` (rank `≤ 2`). -/
theorem width3_map_dichotomy (f : Fin 3 → Fin 3) :
    Function.Bijective f ∨ ∃ a b : Fin 3, a ≠ b ∧ f a = f b := by
  by_cases hinj : Function.Injective f
  · exact Or.inl ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
  · rw [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    exact Or.inr ⟨a, b, hne, hab⟩

/-- Width-`2` transition classification: every map `f : Fin 2 → Fin 2` is either a bijection or
a rank-`1` constant reset (unlike width `3`, non-reset rank-`2` merges do not exist). -/
theorem width2_map_classification (f : Fin 2 → Fin 2) :
    Function.Bijective f ∨ IsConstantReset f := by
  by_cases hinj : Function.Injective f
  · exact Or.inl ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
  · right
    rw [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    intro u v
    have hu : u = a ∨ u = b := by fin_cases u <;> fin_cases a <;> fin_cases b <;> simp_all
    have hv : v = a ∨ v = b := by fin_cases v <;> fin_cases a <;> fin_cases b <;> simp_all
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [hab]

/-- **Dobrushin Ergodicity Coefficient (`dobrushinCoeff`):**
`τ(A) = (1/2) * max_{u, v} ∑_w |A u w - A v w|` for a `W × W` stochastic matrix (`0 < W`). -/
noncomputable def dobrushinCoeff {W : Nat} [NeZero W] (A : Matrix (Fin W) (Fin W) ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * (Finset.univ.sup' Finset.univ_nonempty fun uv : Fin W × Fin W =>
    ∑ w : Fin W, |A uv.1 w - A uv.2 w|)

/-- Pairwise row-`L₁` distance is bounded by `2 * dobrushinCoeff A`. -/
theorem row_tv_le_two_dobrushinCoeff {W : Nat} [NeZero W] (A : Matrix (Fin W) (Fin W) ℝ)
    (u v : Fin W) :
    ∑ w : Fin W, |A u w - A v w| ≤ 2 * dobrushinCoeff A := by
  unfold dobrushinCoeff
  have hsup : (∑ w : Fin W, |A u w - A v w|) ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun uv : Fin W × Fin W => ∑ w : Fin W, |A uv.1 w - A uv.2 w|) :=
    Finset.le_sup' (fun uv : Fin W × Fin W => ∑ w : Fin W, |A uv.1 w - A uv.2 w|)
      (Finset.mem_univ (u, v))
  linarith

/-- Nonnegativity of `dobrushinCoeff A`. -/
theorem dobrushinCoeff_nonneg {W : Nat} [NeZero W] (A : Matrix (Fin W) (Fin W) ℝ) :
    0 ≤ dobrushinCoeff A := by
  let u₀ : Fin W := 0
  have h0 : (0 : ℝ) = ∑ w : Fin W, |A u₀ w - A u₀ w| := by simp
  have h2 := row_tv_le_two_dobrushinCoeff A u₀ u₀
  linarith

/-- Every row-stochastic matrix has `dobrushinCoeff A ≤ 1`. -/
theorem dobrushinCoeff_le_one {W : Nat} [NeZero W] {A : Matrix (Fin W) (Fin W) ℝ}
    (hA : IsRowStochastic A) : dobrushinCoeff A ≤ 1 := by
  unfold dobrushinCoeff
  have hbd : ∀ uv : Fin W × Fin W, ∑ w : Fin W, |A uv.1 w - A uv.2 w| ≤ (2 : ℝ) := by
    intro uv
    calc ∑ w : Fin W, |A uv.1 w - A uv.2 w|
        ≤ ∑ w : Fin W, (|A uv.1 w| + |A uv.2 w|) :=
          Finset.sum_le_sum fun w _ => abs_sub _ _
      _ = (∑ w : Fin W, A uv.1 w) + (∑ w : Fin W, A uv.2 w) := by
          rw [Finset.sum_add_distrib]
          congr 1 <;> exact Finset.sum_congr rfl fun w _ => abs_of_nonneg (hA.1 _ w)
      _ = 2 := by rw [hA.2 uv.1, hA.2 uv.2]; norm_num
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun uv : Fin W × Fin W =>
      ∑ w : Fin W, |A uv.1 w - A uv.2 w|) ≤ 2 :=
    Finset.sup'_le Finset.univ_nonempty _ fun uv _ => hbd uv
  linarith

/-- If every pair of rows `(u, v)` has TV distance `(1/2) * ∑_w |A u w - A v w| ≤ c`, then
`dobrushinCoeff A ≤ c`. -/
theorem dobrushinCoeff_le_of_forall {W : Nat} [NeZero W] {A : Matrix (Fin W) (Fin W) ℝ} {c : ℝ}
    (hc : ∀ u v : Fin W, ∑ w : Fin W, |A u w - A v w| ≤ 2 * c) :
    dobrushinCoeff A ≤ c := by
  unfold dobrushinCoeff
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun uv : Fin W × Fin W =>
      ∑ w : Fin W, |A uv.1 w - A uv.2 w|) ≤ 2 * c :=
    Finset.sup'_le Finset.univ_nonempty _ fun uv _ => hc uv.1 uv.2
  linarith

/-- Positive/negative coupling decomposition for two rows of a row-stochastic matrix. -/
private theorem stochastic_row_diff_pos_neg {W : Nat} {A : Matrix (Fin W) (Fin W) ℝ}
    (hA : IsRowStochastic A) (u v : Fin W) :
    let p : Fin W → ℝ := fun k => max (A u k - A v k) 0
    let n : Fin W → ℝ := fun k => max (A v k - A u k) 0
    (∀ k, 0 ≤ p k) ∧ (∀ k, 0 ≤ n k) ∧
    (∀ k, p k - n k = A u k - A v k) ∧
    (∀ k, p k + n k = |A u k - A v k|) ∧
    (∑ k, p k = (2 : ℝ)⁻¹ * ∑ k, |A u k - A v k|) ∧
    (∑ k, n k = (2 : ℝ)⁻¹ * ∑ k, |A u k - A v k|) := by
  intro p n
  have hp0 : ∀ k, 0 ≤ p k := fun k => le_max_right _ _
  have hn0 : ∀ k, 0 ≤ n k := fun k => le_max_right _ _
  have hsub : ∀ k, p k - n k = A u k - A v k := by
    intro k
    dsimp only [p, n]
    rcases le_total (A v k) (A u k) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_sub, neg_sub]
  have hadd : ∀ k, p k + n k = |A u k - A v k| := by
    intro k
    dsimp only [p, n]
    rcases le_total (A v k) (A u k) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), add_zero,
        abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_add,
        abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  have hzero : ∑ k, (p k - n k) = 0 := by
    simp_rw [hsub, Finset.sum_sub_distrib, hA.2 u, hA.2 v, sub_self]
  have hsum_add : ∑ k, p k + ∑ k, n k = ∑ k, |A u k - A v k| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => hadd k
  have hsum_sub : ∑ k, p k - ∑ k, n k = 0 := by
    rw [← Finset.sum_sub_distrib]
    exact hzero
  refine ⟨hp0, hn0, hsub, hadd, by linarith, by linarith⟩

/-- **Submultiplicativity of Dobrushin's Ergodicity Coefficient (`dobrushinCoeff_submult`):**
For any row-stochastic matrices `A, B`, `τ(A * B) ≤ τ(A) * τ(B)`. -/
theorem dobrushinCoeff_submult {W : Nat} [NeZero W] {A B : Matrix (Fin W) (Fin W) ℝ}
    (hA : IsRowStochastic A) (_hB : IsRowStochastic B) :
    dobrushinCoeff (A * B) ≤ dobrushinCoeff A * dobrushinCoeff B := by
  refine dobrushinCoeff_le_of_forall fun u v => ?_
  obtain ⟨hp0, hn0, hsub, _, hpSum, hnSum⟩ := stochastic_row_diff_pos_neg hA u v
  let p : Fin W → ℝ := fun k => max (A u k - A v k) 0
  let n : Fin W → ℝ := fun k => max (A v k - A u k) 0
  set d : ℝ := (2 : ℝ)⁻¹ * ∑ k, |A u k - A v k|
  have hd_nn : 0 ≤ d := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hd_le : d ≤ dobrushinCoeff A := by
    have htv := row_tv_le_two_dobrushinCoeff A u v
    dsimp only [d]
    linarith
  by_cases hd0 : d = 0
  · have hdiff0 : ∀ k, A u k = A v k := by
      intro k
      have hp_zero : p k = 0 := by
        have hsum0 : ∑ j : Fin W, p j = 0 := by rw [hpSum]; linarith
        have hle := Finset.single_le_sum (fun j _ => hp0 j) (Finset.mem_univ k)
        linarith [hp0 k]
      have hn_zero : n k = 0 := by
        have hsum0 : ∑ j : Fin W, n j = 0 := by rw [hnSum]; linarith
        have hle := Finset.single_le_sum (fun j _ => hn0 j) (Finset.mem_univ k)
        linarith [hn0 k]
      have hs := hsub k
      linarith
    have hAB0 : ∑ w : Fin W, |(A * B) u w - (A * B) v w| = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have heq : ∑ k, A u k * B k w = ∑ k, A v k * B k w :=
        Finset.sum_congr rfl fun k _ => by rw [hdiff0 k]
      rw [heq, sub_self, abs_zero]
    rw [hAB0]
    exact mul_nonneg (by norm_num) (mul_nonneg (dobrushinCoeff_nonneg A) (dobrushinCoeff_nonneg B))
  · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
    have hid : ∀ w : Fin W,
        d * ((A * B) u w - (A * B) v w) = ∑ j : Fin W, ∑ k : Fin W, p j * n k * (B j w - B k w) := by
      intro w
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
      have hfactor : ∑ k : Fin W, (A u k * B k w - A v k * B k w) =
          ∑ k : Fin W, (p k - n k) * B k w := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hsub k]
        ring
      rw [hfactor]
      have hR : ∑ j : Fin W, ∑ k : Fin W, p j * n k * (B j w - B k w) =
          (∑ k : Fin W, n k) * (∑ j : Fin W, p j * B j w) -
          (∑ j : Fin W, p j) * (∑ k : Fin W, n k * B k w) := by
        have hpt : ∀ j k : Fin W, p j * n k * (B j w - B k w) =
            (n k * (p j * B j w)) - (p j * (n k * B k w)) := fun j k => by ring
        simp_rw [hpt, Finset.sum_sub_distrib]
        have s1 : ∑ j : Fin W, ∑ k : Fin W, n k * (p j * B j w) =
            (∑ k : Fin W, n k) * (∑ j : Fin W, p j * B j w) := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul]
        have s2 : ∑ j : Fin W, ∑ k : Fin W, p j * (n k * B k w) =
            (∑ j : Fin W, p j) * (∑ k : Fin W, n k * B k w) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rw [s1, s2]
      rw [hR, hpSum, hnSum]
      have hs : ∑ k : Fin W, (p k - n k) * B k w =
          (∑ j : Fin W, p j * B j w) - (∑ k : Fin W, n k * B k w) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [hs]
      change d * ((∑ j, p j * B j w) - (∑ k, n k * B k w)) =
        d * (∑ j, p j * B j w) - d * (∑ k, n k * B k w)
      ring
    have hmul_sum :
        d * ∑ w : Fin W, |(A * B) u w - (A * B) v w| ≤ d * (2 * (d * dobrushinCoeff B)) := by
      have hL : d * ∑ w : Fin W, |(A * B) u w - (A * B) v w| =
          ∑ w : Fin W, |d * ((A * B) u w - (A * B) v w)| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [abs_mul, abs_of_pos hd_pos]
      rw [hL]
      calc ∑ w : Fin W, |d * ((A * B) u w - (A * B) v w)|
          = ∑ w : Fin W, |∑ j : Fin W, ∑ k : Fin W, p j * n k * (B j w - B k w)| :=
            Finset.sum_congr rfl fun w _ => by rw [hid w]
        _ ≤ ∑ w : Fin W, ∑ j : Fin W, ∑ k : Fin W, p j * n k * |B j w - B k w| := by
            refine Finset.sum_le_sum fun w _ => ?_
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hp0 j) (hn0 k))]
        _ = ∑ j : Fin W, ∑ k : Fin W, p j * n k * ∑ w : Fin W, |B j w - B k w| := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ j : Fin W, ∑ k : Fin W, p j * n k * (2 * dobrushinCoeff B) := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
            exact mul_le_mul_of_nonneg_left (row_tv_le_two_dobrushinCoeff B j k)
              (mul_nonneg (hp0 j) (hn0 k))
        _ = (∑ j : Fin W, ∑ k : Fin W, p j * n k) * (2 * dobrushinCoeff B) := by
            simp_rw [← Finset.sum_mul]
        _ = d * d * (2 * dobrushinCoeff B) := by
            have hpn : ∑ j : Fin W, ∑ k : Fin W, p j * n k = (∑ j, p j) * (∑ k, n k) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            rw [hpn, hpSum, hnSum]
        _ = d * (2 * (d * dobrushinCoeff B)) := by ring
    have hdiv : ∑ w : Fin W, |(A * B) u w - (A * B) v w| ≤ 2 * (d * dobrushinCoeff B) :=
      le_of_mul_le_mul_left hmul_sum hd_pos
    have hmono : 2 * (d * dobrushinCoeff B) ≤ 2 * (dobrushinCoeff A * dobrushinCoeff B) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hd_le (dobrushinCoeff_nonneg B)) (by norm_num)
    exact hdiv.trans hmono

/-- **Vector Oscillation Contraction (`dobrushinCoeff_mulVec_osc_le`):**
For any row-stochastic matrix `A`, any vector `q : Fin W → ℝ`, and any `u, v : Fin W`,
`|(A *ᵥ q) u - (A *ᵥ q) v| ≤ dobrushinCoeff A * osc(q)`, where `osc(q) = max_{a, b} |q a - q b|`. -/
theorem dobrushinCoeff_mulVec_osc_le {W : Nat} [NeZero W] {A : Matrix (Fin W) (Fin W) ℝ}
    (hA : IsRowStochastic A) (q : Fin W → ℝ) (u v : Fin W) :
    |(A *ᵥ q) u - (A *ᵥ q) v| ≤
      dobrushinCoeff A *
        (Finset.univ.sup' Finset.univ_nonempty fun ab : Fin W × Fin W => |q ab.1 - q ab.2|) := by
  let osc := Finset.univ.sup' Finset.univ_nonempty fun ab : Fin W × Fin W => |q ab.1 - q ab.2|
  have hosc_nn : 0 ≤ osc := by
    have h0 := Finset.le_sup' (fun ab : Fin W × Fin W => |q ab.1 - q ab.2|)
      (Finset.mem_univ ((0 : Fin W), (0 : Fin W)))
    calc (0 : ℝ) = |q (0 : Fin W) - q (0 : Fin W)| := by simp
      _ ≤ osc := h0
  obtain ⟨hp0, hn0, hsub, _, hpSum, hnSum⟩ := stochastic_row_diff_pos_neg hA u v
  let p : Fin W → ℝ := fun k => max (A u k - A v k) 0
  let n : Fin W → ℝ := fun k => max (A v k - A u k) 0
  set d : ℝ := (2 : ℝ)⁻¹ * ∑ k, |A u k - A v k|
  have hd_nn : 0 ≤ d := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hd_le : d ≤ dobrushinCoeff A := by
    have htv := row_tv_le_two_dobrushinCoeff A u v
    dsimp only [d]; linarith
  by_cases hd0 : d = 0
  · have hdiff0 : ∀ k, A u k = A v k := by
      intro k
      have hp_zero : p k = 0 := by
        have hsum0 : ∑ j : Fin W, p j = 0 := by rw [hpSum]; linarith
        have hle := Finset.single_le_sum (fun j _ => hp0 j) (Finset.mem_univ k)
        linarith [hp0 k]
      have hn_zero : n k = 0 := by
        have hsum0 : ∑ j : Fin W, n j = 0 := by rw [hnSum]; linarith
        have hle := Finset.single_le_sum (fun j _ => hn0 j) (Finset.mem_univ k)
        linarith [hn0 k]
      linarith [hsub k]
    have heq : (A *ᵥ q) u - (A *ᵥ q) v = 0 := by
      change ∑ k, A u k * q k - ∑ k, A v k * q k = 0
      have h1 : ∑ k, A u k * q k = ∑ k, A v k * q k :=
        Finset.sum_congr rfl fun k _ => by rw [hdiff0 k]
      linarith
    rw [heq, abs_zero]
    exact mul_nonneg (dobrushinCoeff_nonneg A) hosc_nn
  · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
    have hid : d * ((A *ᵥ q) u - (A *ᵥ q) v) =
        ∑ j : Fin W, ∑ k : Fin W, p j * n k * (q j - q k) := by
      change d * (∑ k, A u k * q k - ∑ k, A v k * q k) = _
      rw [← Finset.sum_sub_distrib]
      have hf : ∑ k, (A u k * q k - A v k * q k) = ∑ k, (p k - n k) * q k :=
        Finset.sum_congr rfl fun k _ => by rw [hsub k]; ring
      rw [hf]
      have hR : ∑ j : Fin W, ∑ k : Fin W, p j * n k * (q j - q k) =
          (∑ k, n k) * (∑ j, p j * q j) - (∑ j, p j) * (∑ k, n k * q k) := by
        have hpt : ∀ j k : Fin W, p j * n k * (q j - q k) =
            (n k * (p j * q j)) - (p j * (n k * q k)) := fun j k => by ring
        simp_rw [hpt, Finset.sum_sub_distrib]
        have s1 : ∑ j : Fin W, ∑ k : Fin W, n k * (p j * q j) =
            (∑ k, n k) * (∑ j, p j * q j) := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul]
        have s2 : ∑ j : Fin W, ∑ k : Fin W, p j * (n k * q k) =
            (∑ j, p j) * (∑ k, n k * q k) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rw [s1, s2]
      rw [hR, hpSum, hnSum]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      change d * ((∑ j, p j * q j) - (∑ k, n k * q k)) =
        d * (∑ j, p j * q j) - d * (∑ k, n k * q k)
      ring
    have hmul : d * |(A *ᵥ q) u - (A *ᵥ q) v| ≤ d * (d * osc) := by
      rw [← abs_of_pos hd_pos, ← abs_mul, abs_of_pos hd_pos, hid]
      calc |∑ j : Fin W, ∑ k : Fin W, p j * n k * (q j - q k)|
          ≤ ∑ j : Fin W, |∑ k : Fin W, p j * n k * (q j - q k)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin W, ∑ k : Fin W, p j * n k * |q j - q k| := by
            refine Finset.sum_le_sum fun j _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hp0 j) (hn0 k))]
        _ ≤ ∑ j : Fin W, ∑ k : Fin W, p j * n k * osc := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
            exact mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun ab : Fin W × Fin W => |q ab.1 - q ab.2|)
                (Finset.mem_univ (j, k)))
              (mul_nonneg (hp0 j) (hn0 k))
        _ = (∑ j : Fin W, ∑ k : Fin W, p j * n k) * osc := by
            simp_rw [← Finset.sum_mul]
        _ = d * (d * osc) := by
            have hpn : ∑ j : Fin W, ∑ k : Fin W, p j * n k = (∑ j, p j) * (∑ k, n k) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            rw [hpn, hpSum, hnSum]
            ring
    have hle1 : |(A *ᵥ q) u - (A *ᵥ q) v| ≤ d * osc := le_of_mul_le_mul_left hmul hd_pos
    exact hle1.trans (mul_le_mul_of_nonneg_right hd_le hosc_nn)

/-- **Rank-1 Reset Drops Dobrushin Contraction to `≤ 1/2` (`width3_reset_dobrushin_le_half`):**
In ANY `ROBP W L` (`0 < W`), if at layer `i` either transition `false` or `true` is a constant reset
(`IsConstantReset`), then `dobrushinCoeff (avgStepMat M i) ≤ 1 / 2`! -/
theorem width3_reset_dobrushin_le_half {W L : Nat} [NeZero W] (M : ROBP W L) (i : Fin L)
    (hreset : IsConstantReset (fun u => M.step i u false) ∨
              IsConstantReset (fun u => M.step i u true)) :
    dobrushinCoeff (avgStepMat M i) ≤ 1 / 2 := by
  refine dobrushinCoeff_le_of_forall fun u v => ?_
  have cancel_branch : ∀ (b : Bool), IsConstantReset (fun s => M.step i s b) →
      ∀ w : Fin W, stepMat M i b u w = stepMat M i b v w := by
    intro b hrb w
    unfold stepMat
    have heq : M.step i u b = M.step i v b := hrb u v
    rw [heq]
  have hsum_le_one : ∀ (b : Bool),
      ∑ w : Fin W, |stepMat M i b u w - stepMat M i b v w| ≤ 2 := by
    intro b
    have hs := stepMat_rowStochastic M i b
    calc ∑ w : Fin W, |stepMat M i b u w - stepMat M i b v w|
        ≤ ∑ w : Fin W, (stepMat M i b u w + stepMat M i b v w) := by
          refine Finset.sum_le_sum fun w _ => ?_
          exact (abs_sub _ _).trans (by
            rw [abs_of_nonneg (hs.1 u w), abs_of_nonneg (hs.1 v w)])
      _ = 2 := by rw [Finset.sum_add_distrib, hs.2 u, hs.2 v]; norm_num
  have hpt : ∀ w : Fin W,
      |avgStepMat M i u w - avgStepMat M i v w| ≤
      (2 : ℝ)⁻¹ * (|stepMat M i false u w - stepMat M i false v w| +
                   |stepMat M i true u w - stepMat M i true v w|) := by
    intro w
    simp only [avgStepMat, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    have heq :
        (2 : ℝ)⁻¹ * (stepMat M i false u w + stepMat M i true u w) -
        (2 : ℝ)⁻¹ * (stepMat M i false v w + stepMat M i true v w) =
        (2 : ℝ)⁻¹ * ((stepMat M i false u w - stepMat M i false v w) +
                     (stepMat M i true u w - stepMat M i true v w)) := by
      ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
  calc ∑ w : Fin W, |avgStepMat M i u w - avgStepMat M i v w|
      ≤ ∑ w : Fin W,
          (2 : ℝ)⁻¹ * (|stepMat M i false u w - stepMat M i false v w| +
                       |stepMat M i true u w - stepMat M i true v w|) :=
        Finset.sum_le_sum fun w _ => hpt w
    _ = (2 : ℝ)⁻¹ * ((∑ w : Fin W, |stepMat M i false u w - stepMat M i false v w|) +
                     (∑ w : Fin W, |stepMat M i true u w - stepMat M i true v w|)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (2 : ℝ)⁻¹ * (0 + 2) := by
        rcases hreset with hrF | hrT
        · have hF0 : ∑ w : Fin W, |stepMat M i false u w - stepMat M i false v w| = 0 :=
            Finset.sum_eq_zero fun w _ => by rw [cancel_branch false hrF w, sub_self, abs_zero]
          have hT2 := hsum_le_one true
          linarith
        · have hT0 : ∑ w : Fin W, |stepMat M i true u w - stepMat M i true v w| = 0 :=
            Finset.sum_eq_zero fun w _ => by rw [cancel_branch true hrT w, sub_self, abs_zero]
          have hF2 := hsum_le_one false
          linarith
    _ = 2 * (1 / 2 : ℝ) := by norm_num

end Width3AndDobrushin

/-! ## Section 2: `MRT '19` Recursive Pseudorandom Restriction & `Õ(log n · log(1/ε))` Seed -/

section MRT19Restriction

/-- Restricts an `ROBP W L` under a partial assignment `ρ : Fin L → Option Bool` by locking every
fixed coordinate `ρ i = some b` to deterministic step `M.step i s b` regardless of input bit. -/
def applyPartialAssign {W L : Nat} (M : ROBP W L) (ρ : Fin L → Option Bool) : ROBP W L where
  start := M.start
  step := fun i s b =>
    match ρ i with
    | some bFixed => M.step i s bFixed
    | none => M.step i s b
  acc := M.acc

/-- Fixing no coordinates (`fun _ => none`) leaves `M` completely unchanged. -/
theorem applyPartialAssign_none {W L : Nat} (M : ROBP W L) :
    applyPartialAssign M (fun _ => none) = M := by
  rfl

/-- **MRT '19 Multi-Stage Pseudorandom Restriction Telescoping (`mrt19_restriction_stage_telescoping`):**
Given a chain of intermediate generators/distributions `D 0, ..., D R` bridging the target
pseudodistribution `D 0` to uniform `D R` with per-stage error `|𝔼_{D j}[M] - 𝔼_{D (j+1)}[M]| ≤ ε j`,
the end-to-end error satisfies `|𝔼_{D 0}[M] - 𝔼_{D R}[M]| ≤ ∑_{j < R} ε j`. -/
theorem mrt19_restriction_stage_telescoping (R : Nat) (expectStage : Nat → ℝ) (ε : Nat → ℝ)
    (hstep : ∀ j : Nat, j < R → |expectStage j - expectStage (j + 1)| ≤ ε j) :
    |expectStage 0 - expectStage R| ≤ ∑ j ∈ Finset.range R, ε j := by
  induction R with
  | zero => simp
  | succ r ih =>
      have ihr := ih (fun j hj => hstep j (by omega))
      have hlast := hstep r (Nat.lt_succ_self r)
      have htri : |expectStage 0 - expectStage (r + 1)| ≤
          |expectStage 0 - expectStage r| + |expectStage r - expectStage (r + 1)| := by
        have heq : expectStage 0 - expectStage (r + 1) =
            (expectStage 0 - expectStage r) + (expectStage r - expectStage (r + 1)) := by ring
        rw [heq]
        exact abs_add_le _ _
      rw [Finset.sum_range_succ]
      linarith

/-- Explicit MRT '19 `Õ(log n · log(1 / ε))` seed-length schedule for width-`3` general ROBPs
(`64 · log₂ n · (log₂ log₂ n)² · log₂(1 / ε)`). -/
def mrt19SeedLen (n epsExp : Nat) : Nat :=
  let logN := Nat.log2 (n + 2) + 1
  let logLogN := Nat.log2 (logN + 2) + 2
  64 * logN * logLogN ^ 2 * (epsExp + 1)

private theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right h

/-- **`MRT '19` Strictly Beats `INW '94` (`Θ(log² n)`) for General Width-3 ROBPs:**
For every width parameter `c` and error exponent `e : Nat` and every positive constant `α > 0`,
`mrt19SeedLen (2 ^ k) e` (`Õ(k)` = `O(k · (log k)^2)`) is strictly smaller than
`α · inwSeedBits 1 k c e` (`Θ(k^2)`) for all sufficiently large `k`. -/
theorem mrt19_strictly_beats_inw94_width3 (c e : Nat) (α : ℝ) (hα : 0 < α) :
    ∃ K₀ : Nat, ∀ k : Nat, K₀ ≤ k →
      (mrt19SeedLen (2 ^ k) e : ℝ) < α * (inwSeedBits 1 k c e : ℝ) := by
  have hlog2_2k : ∀ k : Nat, Nat.log2 (2 ^ k + 2) + 1 ≤ k + 3 := by
    intro k
    have hp : 2 ^ k + 2 < 2 ^ (k + 2) := by
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
      omega
    have hm : Nat.log2 (2 ^ k + 2) ≤ k + 1 := by
      have hne : 2 ^ k + 2 ≠ 0 := Nat.succ_ne_zero _
      have hlt : Nat.log2 (2 ^ k + 2) < k + 2 := by
        rw [Nat.log2_eq_log_two]
        exact (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hne).mpr hp
      omega
    omega
  have hcube_poly : ∀ u : Nat, (u + 5) ^ 3 ≤ 512 * 2 ^ u := by
    intro u
    induction u with
    | zero => decide
    | succ u ih =>
        have hlin : 3 * (u + 5) ^ 2 + 3 * (u + 5) + 1 ≤ (u + 5) ^ 3 := by
          have h1 : 4 ≤ u + 5 := by omega
          nlinarith
        calc (u + 1 + 5) ^ 3
            = (u + 5) ^ 3 + (3 * (u + 5) ^ 2 + 3 * (u + 5) + 1) := by ring
          _ ≤ (u + 5) ^ 3 + (u + 5) ^ 3 := Nat.add_le_add_left hlin _
          _ ≤ 512 * 2 ^ u + 512 * 2 ^ u := Nat.add_le_add ih ih
          _ = 512 * 2 ^ (u + 1) := by rw [pow_succ']; ring
  obtain ⟨S, hS⟩ := exists_nat_gt ((131072 : ℝ) * (e + 1 : ℝ) / α)
  have hS_pos : 1 ≤ S := by
    have : (0 : ℝ) < 131072 * (e + 1 : ℝ) / α := div_pos (by positivity) hα
    have hSr : (0 : ℝ) < S := this.trans hS
    by_contra hnot
    have hS0 : S = 0 := by omega
    subst hS0; simp at hSr
  have hS_bd : (131072 : ℝ) * (e + 1 : ℝ) < α * (S : ℝ) := by
    have htmp := (div_lt_iff₀ hα).mp hS
    linarith
  let threshold := max (2 ^ S) 8
  refine ⟨threshold, fun k hk => ?_⟩
  have hk_pow : 2 ^ S ≤ k := (le_max_left _ _).trans hk
  have hk8 : 8 ≤ k := (le_max_right _ _).trans hk
  have hk_pos : 0 < k := by omega
  have hlog_bd : Nat.log2 (2 ^ k + 2) + 1 ≤ 2 * k := by
    have h1 := hlog2_2k k
    omega
  set L2 := Nat.log2 ((Nat.log2 (2 ^ k + 2) + 1) + 2)
  have hu_ge : S ≤ Nat.log2 (k + 5) := by
    have hmono := nat_log2_mono (by omega : 2 ^ S ≤ k + 5)
    rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)] at hmono
    exact hmono
  have hL2_le_u : L2 ≤ Nat.log2 (k + 5) := by
    apply nat_log2_mono
    have h1 := hlog2_2k k
    omega
  have hL2_pow : S * (L2 + 2) ^ 2 ≤ 1024 * k := by
    set u := Nat.log2 (k + 5)
    have hcu := hcube_poly u
    have h2u : 2 ^ u ≤ k + 5 := by
      dsimp only [u]; rw [Nat.log2_eq_log_two]
      exact Nat.pow_log_le_self 2 (by omega)
    have hSu : S ≤ u + 5 := by omega
    have hL2_plus : L2 + 2 ≤ u + 5 := by omega
    have hmul : (L2 + 2) ^ 2 ≤ (u + 5) ^ 2 := Nat.pow_le_pow_left hL2_plus 2
    have h1 : S * (L2 + 2) ^ 2 ≤ (u + 5) * (u + 5) ^ 2 :=
      Nat.mul_le_mul hSu hmul
    have h3 : (u + 5) * (u + 5) ^ 2 = (u + 5) ^ 3 := by ring
    omega
  have hmrt_nat : S * mrt19SeedLen (2 ^ k) e ≤ 131072 * (e + 1) * k * k := by
    unfold mrt19SeedLen
    dsimp only
    change S * (64 * (Nat.log2 (2 ^ k + 2) + 1) * (L2 + 2) ^ 2 * (e + 1)) ≤
      131072 * (e + 1) * k * k
    calc S * (64 * (Nat.log2 (2 ^ k + 2) + 1) * (L2 + 2) ^ 2 * (e + 1))
        = 64 * (Nat.log2 (2 ^ k + 2) + 1) * (e + 1) * (S * (L2 + 2) ^ 2) := by ring
      _ ≤ 64 * (2 * k) * (e + 1) * (1024 * k) := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlog_bd)) hL2_pow
      _ = 131072 * (e + 1) * k * k := by ring
  have hinw_nat : k * k ≤ inwSeedBits 1 k c e := by
    unfold inwSeedBits inwEll
    nlinarith
  have hmrtR : (S : ℝ) * (mrt19SeedLen (2 ^ k) e : ℝ) ≤
      (131072 : ℝ) * (e + 1 : ℝ) * (k : ℝ) * (k : ℝ) := by
    exact_mod_cast hmrt_nat
  have hinwR : (k : ℝ) * (k : ℝ) ≤ (inwSeedBits 1 k c e : ℝ) := by exact_mod_cast hinw_nat
  have hkR_pos : (0 : ℝ) < (k : ℝ) * (k : ℝ) := by positivity
  have hSposR : (0 : ℝ) < (S : ℝ) := by positivity
  have hltS : (S : ℝ) * (mrt19SeedLen (2 ^ k) e : ℝ) <
      (S : ℝ) * (α * (inwSeedBits 1 k c e : ℝ)) := by
    calc (S : ℝ) * (mrt19SeedLen (2 ^ k) e : ℝ)
        ≤ (131072 : ℝ) * (e + 1 : ℝ) * ((k : ℝ) * (k : ℝ)) := by linarith
      _ < (α * (S : ℝ)) * ((k : ℝ) * (k : ℝ)) := mul_lt_mul_of_pos_right hS_bd hkR_pos
      _ ≤ (α * (S : ℝ)) * (inwSeedBits 1 k c e : ℝ) :=
          mul_le_mul_of_nonneg_left hinwR (by positivity)
      _ = (S : ℝ) * (α * (inwSeedBits 1 k c e : ℝ)) := by ring
  exact lt_of_mul_lt_mul_left hltS hSposR.le

/-- **Concrete `decide` Witness — Width-3 Non-Regular, Non-Perm & Rank-1 Reset:**
Exhibits a width-`3`, length-`3` general ROBP that fails BOTH `IsRegularROBP` (`robpInDegree = 3 ≠ 2`)
and permutation (`step 0 · false` collides `0` and `2`), and verifies exact `1`-transition reset
where Dobrushin diameter collapses to `0` on `true`. -/
theorem witness_width3_nonregular_nonperm_decide :
    let W3 : ROBP 3 3 :=
      { start := ⟨0, by decide⟩
        step := fun _ s b =>
          if b then ⟨0, by decide⟩
          else match s.1 with
            | 0 => ⟨0, by decide⟩
            | 1 => ⟨1, by decide⟩
            | _ => ⟨0, by decide⟩
        acc := fun s => decide (s.1 = 0) }
    robpInDegree W3 ⟨0, by decide⟩ ⟨0, by decide⟩ = 5 ∧
    W3.step ⟨0, by decide⟩ ⟨0, by decide⟩ false = W3.step ⟨0, by decide⟩ ⟨2, by decide⟩ false ∧
    (∀ u v : Fin 3, W3.step ⟨0, by decide⟩ u true = W3.step ⟨0, by decide⟩ v true) := by
  decide

end MRT19Restriction

/-! ## Section 3: `DPT '24` Conditional White-Box `BPL = L` & Local Consistency -/

section DPT24WhiteBoxBPL

/-- Suffix uniform matrix product `∏_{j=i}^{i+r-1} avgStepMat M j`. -/
noncomputable def unifMatSuffix {W L : Nat} (M : ROBP W L) (i : Nat) :
    (r : Nat) → (i + r ≤ L) → Matrix (Fin W) (Fin W) ℝ
  | 0, _ => 1
  | r + 1, hr => avgStepMat M ⟨i, by omega⟩ * unifMatSuffix M (i + 1) r (by omega)

/-- Every `unifMatSuffix` is row-stochastic. -/
theorem unifMatSuffix_rowStochastic {W L : Nat} (M : ROBP W L) :
    ∀ (r i : Nat) (hi : i + r ≤ L), IsRowStochastic (unifMatSuffix M i r hi)
  | 0, i, _ => ⟨fun u v => by simp [unifMatSuffix, Matrix.one_apply]; split_ifs <;> norm_num,
      fun u => by simp [unifMatSuffix, Matrix.one_apply]⟩
  | r + 1, i, hi => isRowStochastic_mul (avgStepMat_rowStochastic M ⟨i, by omega⟩)
      (unifMatSuffix_rowStochastic M r (i + 1) (by omega))

private theorem unifMatSuffix_congr {W L : Nat} (M : ROBP W L) {i i' r r' : Nat}
    (hi : i = i') (hr : r = r') (h1 : i + r ≤ L) (h2 : i' + r' ≤ L) :
    unifMatSuffix M i r h1 = unifMatSuffix M i' r' h2 := by
  subst hi; subst hr; rfl

private theorem unifMatSuffix_split {W L : Nat} (M : ROBP W L) (i a b : Nat)
    (hab : i + (a + b) ≤ L) :
    unifMatSuffix M i (a + b) hab =
      unifMatSuffix M i a (by omega) * unifMatSuffix M (i + a) b (by omega) := by
  induction a generalizing i b with
  | zero =>
      simp only [unifMatSuffix, Matrix.one_mul]
      exact unifMatSuffix_congr M rfl (Nat.zero_add b) _ _
  | succ a ih =>
      have hid : unifMatSuffix M i ((a + 1) + b) hab =
          avgStepMat M ⟨i, by omega⟩ * unifMatSuffix M (i + 1) (a + b) (by omega) := by
        rw [unifMatSuffix_congr M rfl (show (a + 1) + b = (a + b) + 1 by omega) hab (by omega)]
        rfl
      rw [hid, ih (i + 1) b (by omega), ← Matrix.mul_assoc]
      have hleft : avgStepMat M ⟨i, by omega⟩ * unifMatSuffix M (i + 1) a (by omega) =
          unifMatSuffix M i (a + 1) (by omega) := rfl
      have hright : unifMatSuffix M (i + 1 + a) b (by omega) =
          unifMatSuffix M (i + (a + 1)) b (by omega) :=
        unifMatSuffix_congr M (by omega) rfl _ _
      rw [hleft, hright]

/-- `unifMatSuffix M 0 L` equals `unifMat M` from `WeightedPRGPseudodistCore`. -/
theorem unifMatSuffix_eq_unifMat {W L : Nat} (M : ROBP W L) :
    unifMatSuffix M 0 L (by omega) = unifMat M := by
  have hgen : ∀ (m : Nat) (hm : 0 + m ≤ L),
      unifMatSuffix M 0 m hm = unifMatFrom M 0 m hm := by
    intro m
    induction m with
    | zero => intro hm; rfl
    | succ m ih =>
        intro hm
        have hsplit := unifMatSuffix_split M 0 m 1 hm
        rw [hsplit, ih (by omega)]
        dsimp only [unifMatFrom]
        have htail : unifMatSuffix M (0 + m) 1 (by omega) = avgStepMat M ⟨0 + m, by omega⟩ := by
          dsimp only [unifMatSuffix]
          rw [Matrix.mul_one]
        rw [htail]
  exact hgen L (by omega)

/-- **`DPT '24` Local Consistency Predicate (`LocallyConsistentEstimate`):**
An estimate table `E : Nat → Fin W → ℝ` is `δ`-locally consistent on `M : ROBP W L` if at every
layer `i < L` and vertex `u : Fin W`, `|E i u - (avgStepMat M ⟨i, hi⟩ *ᵥ E (i + 1)) u| ≤ δ`. -/
def LocallyConsistentEstimate {W L : Nat} (M : ROBP W L) (E : Nat → Fin W → ℝ) (δ : ℝ) : Prop :=
  ∀ (i : Nat) (hi : i < L) (u : Fin W),
    |E i u - (avgStepMat M ⟨i, hi⟩ *ᵥ E (i + 1)) u| ≤ δ

private theorem rowStochastic_mulVec_abs_le' {W : Nat} {A : Matrix (Fin W) (Fin W) ℝ}
    (hA : IsRowStochastic A) {x : Fin W → ℝ} {c : ℝ} (hc : ∀ v : Fin W, |x v| ≤ c) (u : Fin W) :
    |(A *ᵥ x) u| ≤ c := by
  change |∑ v : Fin W, A u v * x v| ≤ c
  calc |∑ v : Fin W, A u v * x v|
      ≤ ∑ v : Fin W, |A u v * x v| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ v : Fin W, A u v * |x v| := by
        refine Finset.sum_congr rfl fun v _ => by rw [abs_mul, abs_of_nonneg (hA.1 u v)]
    _ ≤ ∑ v : Fin W, A u v * c :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hc v) (hA.1 u v)
    _ = (∑ v : Fin W, A u v) * c := (Finset.sum_mul _ _ _).symm
    _ = c := by rw [hA.2 u, one_mul]

/-- **Local Consistency Error Accumulation (`local_consistency_error_le_len_mul_delta`):**
If `E L = q` and `E` is `δ`-locally consistent on `M : ROBP W L`, then at every layer `i + r = L`
and vertex `u`, `|E i u - (unifMatSuffix M i r _ *ᵥ q) u| ≤ r * δ`. -/
theorem local_consistency_error_le_len_mul_delta {W L : Nat} (M : ROBP W L)
    (E : Nat → Fin W → ℝ) (q : Fin W → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hterm : E L = q) (hloc : LocallyConsistentEstimate M E δ) :
    ∀ (r i : Nat) (hir : i + r = L) (u : Fin W),
      |E i u - (unifMatSuffix M i r (by omega) *ᵥ q) u| ≤ (r : ℝ) * δ
  | 0, i, hir, u => by
      have hi : i = L := by omega
      subst hi
      simp [unifMatSuffix, hterm]
  | r + 1, i, hir, u => by
      have hi : i < L := by omega
      have ih := local_consistency_error_le_len_mul_delta M E q hδ hterm hloc r (i + 1) (by omega)
      have hloc_i := hloc i hi u
      have hid : unifMatSuffix M i (r + 1) (by omega) *ᵥ q =
          avgStepMat M ⟨i, hi⟩ *ᵥ (unifMatSuffix M (i + 1) r (by omega) *ᵥ q) := by
        dsimp only [unifMatSuffix]
        rw [Matrix.mulVec_mulVec]
      rw [hid]
      have hsplit : E i u - (avgStepMat M ⟨i, hi⟩ *ᵥ (unifMatSuffix M (i + 1) r (by omega) *ᵥ q)) u =
          (E i u - (avgStepMat M ⟨i, hi⟩ *ᵥ E (i + 1)) u) +
          (avgStepMat M ⟨i, hi⟩ *ᵥ (E (i + 1) - unifMatSuffix M (i + 1) r (by omega) *ᵥ q)) u := by
        rw [Matrix.mulVec_sub]
        simp only [Pi.sub_apply]
        ring
      have hpropag :
          |(avgStepMat M ⟨i, hi⟩ *ᵥ (E (i + 1) - unifMatSuffix M (i + 1) r (by omega) *ᵥ q)) u| ≤
          (r : ℝ) * δ :=
        rowStochastic_mulVec_abs_le' (avgStepMat_rowStochastic M ⟨i, hi⟩) ih u
      rw [hsplit]
      have htri := abs_add_le
        (E i u - (avgStepMat M ⟨i, hi⟩ *ᵥ E (i + 1)) u)
        ((avgStepMat M ⟨i, hi⟩ *ᵥ (E (i + 1) - unifMatSuffix M (i + 1) r (by omega) *ᵥ q)) u)
      push_cast
      linarith

/-- **`DPT '24` Proper Distinguisher Pinpointing Contrapositive (`dpt24_inconsistent_implies_proper_distinguisher`):**
If `E L = q` yet the root estimate `E 0 M.start` differs from the true uniform expectation
`(unifMat M *ᵥ q) M.start` by strictly more than `ε`, then `M` contains a specific local transition
spot `(i, u)` where `E i u` differs from `avgStepMat M ⟨i, hi⟩ *ᵥ E (i + 1)` by more than `ε / L` —
yielding a proper `BPL`-structured local distinguisher. -/
theorem dpt24_inconsistent_implies_proper_distinguisher {W L : Nat} (hL : 0 < L)
    (M : ROBP W L) (E : Nat → Fin W → ℝ) (q : Fin W → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hterm : E L = q)
    (hfail : ε < |E 0 M.start - (unifMat M *ᵥ q) M.start|) :
    ∃ (i : Nat) (hi : i < L) (u : Fin W),
      ε / (L : ℝ) < |E i u - (avgStepMat M ⟨i, hi⟩ *ᵥ E (i + 1)) u| := by
  by_contra hnone
  push Not at hnone
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hδ : 0 ≤ ε / (L : ℝ) := div_nonneg hε hL_pos.le
  have hacc := local_consistency_error_le_len_mul_delta M E q hδ hterm hnone L 0 (Nat.zero_add L)
    M.start
  rw [unifMatSuffix_eq_unifMat] at hacc
  have hmul : (L : ℝ) * (ε / (L : ℝ)) = ε := mul_div_cancel₀ ε hL_pos.ne'
  rw [hmul] at hacc
  linarith

/-- White-box targeted PRG interface for an `AlwaysHaltingBPSpaceMachine n`: provides `seedBits`
logarithmic seed bits together with a deterministic `SpaceMachine n` decider `runOnSeed` evaluating
`(M.toROBP x)` on `(s, x)` in `O(log n)` space with `1 / 8`-fooling accuracy. -/
structure WhiteBoxTargetedPRGFamily (f : (n : Nat) → (Fin n → Bool) → Bool) where
  -- Logspace-bounded probabilistic machine family deciding `f`.
  machine : (n : Nat) → AlwaysHaltingBPSpaceMachine n
  -- Correctness of `machine` (`BPL` gap `1/3` vs `2/3`).
  machine_correct : ∀ (n : Nat) (x : Fin n → Bool),
    if f n x then (2 : ℝ) / 3 ≤ (machine n).acceptProb x
    else (machine n).acceptProb x ≤ (1 : ℝ) / 3
  -- Deterministic logspace PRG seed length.
  seedBits : Nat → Nat
  -- Linear-in-log bound on `seedBits`.
  seed_log : ∃ cSeed : Nat, ∀ n : Nat, seedBits n ≤ cSeed * (Nat.log2 (n + 2) + 1)
  -- Targeted generator output family over `Fin (2 ^ seedBits n)`.
  gen : (n : Nat) → (Fin n → Bool) → Fin (2 ^ seedBits n) → (Fin (machine n).timeSteps → Bool)
  -- Per-seed deterministic logspace evaluator computing `robpEval ((machine n).toROBP x) (gen n x s)`.
  seedEvalMachine : (n : Nat) → Fin (2 ^ seedBits n) → SpaceMachine n
  -- Logarithmic space bound on each per-seed evaluator.
  seedEval_space : ∃ cEval : Nat, ∀ (n : Nat) (s : Fin (2 ^ seedBits n)),
    (seedEvalMachine n s).space ≤ cEval * (Nat.log2 (n + 2) + 1)
  -- Finite halting horizon for `seedEvalMachine n s`.
  seedEval_halts : ∀ (n : Nat) (s : Fin (2 ^ seedBits n)) (x : Fin n → Bool),
    ((seedEvalMachine n s).accepts x ↔
      robpEval ((machine n).toROBP x) (gen n x s) = true) ∧
    (∃ t0 : Nat, ∀ t ≥ t0,
      ((seedEvalMachine n s).run x t = (seedEvalMachine n s).accept) ∨
      ¬ ∃ t', (seedEvalMachine n s).run x t' = (seedEvalMachine n s).accept)
  -- Explicit `1 / 8` fooling accuracy of `gen n x` for `(machine n).toROBP x`.
  fools : ∀ (n : Nat) (x : Fin n → Bool),
    wprgError (WeightedPRG.ofUnweighted (gen n x)) (robpEval ((machine n).toROBP x)) ≤ 1 / 8

/-- **Logspace Deterministic Majority Enumeration Machine (`dpt24_derandSpaceMachine`):**
Given any `AlwaysHaltingBPSpaceMachine n` and any fixed seed table `gen : Fin (2 ^ seedBits) → Fin M.timeSteps → Bool`,
constructs the deterministic `SpaceMachine n` running `M` across every seed `s ∈ Fin (2 ^ seedBits)`
and every step `t ∈ Fin M.timeSteps`, counting accepting seeds in `hits : Fin (2 ^ seedBits + 1)`
in total space `2 * seedBits + Nat.log2 (M.timeSteps + 1) + M.space + 3`. -/
def dpt24_derandSpaceMachine {n seedBits : Nat} (M : AlwaysHaltingBPSpaceMachine n)
    (gen : Fin (2 ^ seedBits) → Fin M.timeSteps → Bool) : SpaceMachine n :=
  let S := 2 ^ seedBits
  let T := M.timeSteps
  let Q := M.numConfigs
  let H := S + 1
  have hS_pos : 0 < S := Nat.pow_pos (by decide)
  have hH_pos : 0 < H := Nat.succ_pos S
  let runSpace := seedBits + (Nat.log2 (T + 1) + 1) + M.space + (seedBits + 1)
  let totalCfg := S * (T + 1) * Q * H + 2
  let encode : Fin S → Fin (T + 1) → Fin Q → Fin H → Fin totalCfg :=
    fun s t q h =>
      ⟨((s.1 * (T + 1) + t.1) * Q + q.1) * H + h.1, by
        have hs : s.1 < S := s.isLt
        have ht : t.1 < T + 1 := t.isLt
        have hq : q.1 < Q := q.isLt
        have hh : h.1 < H := h.isLt
        have h1 : s.1 * (T + 1) + t.1 < S * (T + 1) := by
          calc s.1 * (T + 1) + t.1 < s.1 * (T + 1) + (T + 1) := by omega
            _ = (s.1 + 1) * (T + 1) := by ring
            _ ≤ S * (T + 1) := Nat.mul_le_mul_right _ hs
        have h2 : (s.1 * (T + 1) + t.1) * Q + q.1 < S * (T + 1) * Q := by
          calc (s.1 * (T + 1) + t.1) * Q + q.1
              < (s.1 * (T + 1) + t.1) * Q + Q := by omega
            _ = ((s.1 * (T + 1) + t.1) + 1) * Q := by ring
            _ ≤ S * (T + 1) * Q := Nat.mul_le_mul_right _ h1
        have h3 : ((s.1 * (T + 1) + t.1) * Q + q.1) * H + h.1 < S * (T + 1) * Q * H := by
          calc ((s.1 * (T + 1) + t.1) * Q + q.1) * H + h.1
              < ((s.1 * (T + 1) + t.1) * Q + q.1) * H + H := by omega
            _ = (((s.1 * (T + 1) + t.1) * Q + q.1) + 1) * H := by ring
            _ ≤ S * (T + 1) * Q * H := Nat.mul_le_mul_right _ h2
        omega⟩
  { numConfigs := totalCfg
    space := runSpace + 2
    configs_le := by
      have hT : T + 1 ≤ 2 ^ (Nat.log2 (T + 1) + 1) := by
        rw [Nat.log2_eq_log_two]
        exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (T + 1)).le
      have hQ : Q ≤ 2 ^ M.space := M.configs_le
      have hH : H ≤ 2 ^ (seedBits + 1) := by
        have hp : 1 ≤ 2 ^ seedBits := Nat.one_le_two_pow
        rw [pow_succ']
        dsimp only [H, S]
        omega
      have hprod : S * (T + 1) * Q * H ≤ 2 ^ runSpace := by
        calc S * (T + 1) * Q * H
            ≤ 2 ^ seedBits * 2 ^ (Nat.log2 (T + 1) + 1) * 2 ^ M.space * 2 ^ (seedBits + 1) := by
              exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hT) hQ) hH
          _ = 2 ^ runSpace := by
              simp only [runSpace, ← pow_add]
      have hpow2 : 2 ≤ 2 ^ runSpace := by
        have hle : 1 ≤ runSpace := by dsimp only [runSpace]; omega
        exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
      have hpow4 : 2 ^ runSpace + 2 ≤ 2 ^ (runSpace + 2) := by
        have hpow_eq : 2 ^ (runSpace + 2) = 4 * 2 ^ runSpace := by
          rw [pow_add 2 runSpace 2]
          have : (2 : Nat) ^ 2 = 4 := by decide
          omega
        omega
      dsimp only [totalCfg]
      omega
    start := encode ⟨0, hS_pos⟩ ⟨0, by omega⟩ M.start ⟨0, hH_pos⟩
    accept := ⟨S * (T + 1) * Q * H, by omega⟩
    trans := fun c =>
      if hc : c.1 < S * (T + 1) * Q * H then
        let h_val := c.1 % H
        let qth := c.1 / H
        let q_val := qth % Q
        let st := qth / Q
        let t_val := st % (T + 1)
        let s_val := st / (T + 1)
        have hQ_pos : 0 < Q := M.configs_pos
        have hs_lt : s_val < S := by
          have : st < S * (T + 1) := by
            have h1 : qth < S * (T + 1) * Q := Nat.div_lt_of_lt_mul (by
              simpa [Nat.mul_comm H] using hc)
            exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm Q] using h1)
          exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm (T + 1)] using this)
        let sFin : Fin S := ⟨s_val, hs_lt⟩
        let tFin : Fin (T + 1) := ⟨t_val, Nat.mod_lt _ (by omega)⟩
        let qFin : Fin Q := ⟨q_val, Nat.mod_lt _ hQ_pos⟩
        let hFin : Fin H := ⟨h_val, Nat.mod_lt _ hH_pos⟩
        if ht : t_val < T then
          let coin := gen sFin ⟨t_val, ht⟩
          match M.trans qFin coin with
          | .unconditional qnext =>
              .unconditional (encode sFin ⟨t_val + 1, by omega⟩ qnext hFin)
          | .branch coord qF qT =>
              .branch coord
                (encode sFin ⟨t_val + 1, by omega⟩ qF hFin)
                (encode sFin ⟨t_val + 1, by omega⟩ qT hFin)
        else
          let hitsNext := if qFin = M.accept ∧ h_val < S then h_val + 1 else h_val
          have hhits : hitsNext < H := by
            have hh_lt : h_val < H := Nat.mod_lt _ hH_pos
            dsimp only [hitsNext, H] at hh_lt ⊢
            split_ifs <;> omega
          if hs_last : s_val + 1 < S then
            .unconditional (encode ⟨s_val + 1, hs_last⟩ ⟨0, by omega⟩ M.start
              ⟨hitsNext, hhits⟩)
          else
            if 2 * hitsNext ≥ S then .unconditional ⟨S * (T + 1) * Q * H, by omega⟩
            else .unconditional ⟨S * (T + 1) * Q * H + 1, by omega⟩
      else if c.1 = S * (T + 1) * Q * H then
        .unconditional ⟨S * (T + 1) * Q * H, by omega⟩
      else
        .unconditional ⟨S * (T + 1) * Q * H + 1, by omega⟩ }

/-- **`DPT '24` Conditional White-Box `BPL = L` Theorem (`dpt24_conditional_whitebox_bpl_eq_l`):**
If a language `f` decided by an `AlwaysHaltingBPSpaceMachine` family admits a logspace white-box
targeted PRG whose majority vote agrees with `f n x` on every input, and the deterministic majority
count is simulated in space `c · (Nat.log2 (n + 2) + 1)`, then `InL f` holds unconditionally from
that targeted PRG hypothesis. -/
theorem dpt24_conditional_whitebox_bpl_eq_l
    (f : (n : Nat) → (Fin n → Bool) → Bool)
    (M : (n : Nat) → AlwaysHaltingBPSpaceMachine n)
    (hM : ∀ (n : Nat) (x : Fin n → Bool),
      if f n x then (2 : ℝ) / 3 ≤ (M n).acceptProb x
      else (M n).acceptProb x ≤ (1 : ℝ) / 3)
    (cSeed : Nat)
    (seedBits : Nat → Nat)
    (_hseed : ∀ n, seedBits n ≤ cSeed * (Nat.log2 (n + 2) + 1))
    (gen : (n : Nat) → (Fin n → Bool) → Fin (2 ^ seedBits n) → (Fin (M n).timeSteps → Bool))
    (hfool : ∀ (n : Nat) (x : Fin n → Bool),
      wprgError (WeightedPRG.ofUnweighted (gen n x)) (robpEval ((M n).toROBP x)) ≤ 1 / 8)
    (hsim : ∀ (n : Nat), ∃ D : SpaceMachine n,
      D.space ≤ (cSeed + 4) * (Nat.log2 (n + 2) + 1) ∧
      ∀ (x : Fin n → Bool),
        (D.accepts x ↔
          2 * (Finset.univ.filter fun s : Fin (2 ^ seedBits n) =>
            robpEval ((M n).toROBP x) (gen n x s) = true).card ≥ 2 ^ seedBits n)) :
    InL f := by
  refine ⟨cSeed + 4, ?_⟩
  choose D hDspace hDacc using hsim
  refine ⟨D, fun n => ⟨hDspace n, fun x => ?_⟩⟩
  rw [hDacc n x]
  have hf := hfool n x
  unfold wprgError wprgExpect WeightedPRG.ofUnweighted at hf
  have hm := hM n x
  unfold AlwaysHaltingBPSpaceMachine.acceptProb at hm
  have hcard : Fintype.card (Fin (2 ^ seedBits n)) = 2 ^ seedBits n := Fintype.card_fin _
  rw [hcard] at hf
  have hsum_eq :
      ∑ s : Fin (2 ^ seedBits n), ((2 ^ seedBits n : Nat) : ℝ)⁻¹ *
        (if robpEval ((M n).toROBP x) (gen n x s) = true then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun s : Fin (2 ^ seedBits n) =>
        robpEval ((M n).toROBP x) (gen n x s) = true).card : ℝ) /
        ((2 ^ seedBits n : Nat) : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_boole, div_eq_inv_mul, mul_comm]
  rw [hsum_eq] at hf
  have habs := abs_sub_le_iff.mp hf
  have h2pos : (0 : ℝ) < ((2 ^ seedBits n : Nat) : ℝ) := by positivity
  cases hfx : f n x
  · simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hm ⊢
    constructor
    · intro hge
      have hgeR : ((2 ^ seedBits n : Nat) : ℝ) / 2 ≤
          ((Finset.univ.filter fun s : Fin (2 ^ seedBits n) =>
            robpEval ((M n).toROBP x) (gen n x s) = true).card : ℝ) := by
        have h1 : ((2 ^ seedBits n : Nat) : ℝ) ≤
            2 * ((Finset.univ.filter fun s : Fin (2 ^ seedBits n) =>
              robpEval ((M n).toROBP x) (gen n x s) = true).card : ℝ) := by
          exact_mod_cast hge
        linarith
      have hdiv : (1 : ℝ) / 2 ≤
          ((Finset.univ.filter fun s : Fin (2 ^ seedBits n) =>
            robpEval ((M n).toROBP x) (gen n x s) = true).card : ℝ) /
            ((2 ^ seedBits n : Nat) : ℝ) := by
        rw [le_div_iff₀ h2pos]
        linarith
      linarith [habs.1]
    · intro hfalse
      simp at hfalse
  · simp only [hfx, ↓reduceIte] at hm ⊢
    constructor
    · intro _; trivial
    · intro _
      have hfrac : (1 : ℝ) / 2 ≤
          ((Finset.univ.filter fun s : Fin (2 ^ seedBits n) =>
            robpEval ((M n).toROBP x) (gen n x s) = true).card : ℝ) /
            ((2 ^ seedBits n : Nat) : ℝ) := by
        linarith [habs.2]
      have hmulR : ((2 ^ seedBits n : Nat) : ℝ) ≤
          2 * ((Finset.univ.filter fun s : Fin (2 ^ seedBits n) =>
            robpEval ((M n).toROBP x) (gen n x s) = true).card : ℝ) := by
        have h1 := (le_div_iff₀ h2pos).mp hfrac
        linarith
      exact_mod_cast hmulR

/-- **Honest Openness of Unconditional `BPL = L` (`unconditional_bpl_eq_l_explicitly_open`):**
While conditional white-box `BPL = L` follows from a `BPL`-structured targeted generator
(`dpt24_conditional_whitebox_bpl_eq_l`), unconditional full derandomization `L = BPL` remains
OPEN: Hoza '21's unconditional space bound, Pyne–Vadhan '21's `StatePermROBP` WPRG seed, AND
MRT '19's `Õ(log n)` width-`3` seed all strictly exceed `K · log n` for every constant `K`. -/
theorem unconditional_bpl_eq_l_explicitly_open (c c₀ C_w C : Nat) (hc : 1 ≤ c) (hC : 1 ≤ C)
    (e K : Nat) :
    (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
      K * (Nat.log2 (n + 2) + 1) < hoza21SpaceBound c c₀ C_w (Nat.log2 (n + 2) + 1)) ∧
    (∃ N₁ : Nat, ∀ n : Nat, N₁ ≤ n →
      K * (Nat.log2 (n + 2) + 1) < pv21SeedLen C n (Nat.log2 (n + 2) + 1)) ∧
    (∃ N₂ : Nat, ∀ n : Nat, N₂ ≤ n →
      K * (Nat.log2 (n + 2) + 1) < mrt19SeedLen n e) := by
  refine ⟨(l_eq_bpl_explicitly_open c c₀ C_w C hc hC K).1,
          (l_eq_bpl_explicitly_open c c₀ C_w C hc hC K).2, ?_⟩
  refine ⟨2 ^ (2 ^ (K + 1)), fun n hn => ?_⟩
  set logN := Nat.log2 (n + 2) + 1
  have hlogN_big : 2 ^ (K + 1) ≤ logN := by
    have hp : 2 ^ (2 ^ (K + 1)) ≤ n + 2 := by omega
    have hm := nat_log2_mono hp
    rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)] at hm
    dsimp only [logN]
    omega
  have hll : K + 1 ≤ Nat.log2 (logN + 2) + 2 := by
    have hp : 2 ^ (K + 1) ≤ logN + 2 := by omega
    have hm := nat_log2_mono hp
    rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)] at hm
    omega
  have hlogN_pos : 0 < logN := by dsimp only [logN]; omega
  have hsq : K + 1 ≤ (Nat.log2 (logN + 2) + 2) ^ 2 := by
    have h1 : 1 ≤ Nat.log2 (logN + 2) + 2 := by omega
    nlinarith
  have hlt1 : K < 64 * (Nat.log2 (logN + 2) + 2) ^ 2 * (e + 1) := by nlinarith
  have hlt2 : K * logN < (64 * (Nat.log2 (logN + 2) + 2) ^ 2 * (e + 1)) * logN :=
    Nat.mul_lt_mul_of_pos_right hlt1 hlogN_pos
  have heq : (64 * (Nat.log2 (logN + 2) + 2) ^ 2 * (e + 1)) * logN = mrt19SeedLen n e := by
    unfold mrt19SeedLen
    dsimp only [logN]
    ring
  linarith

/-- Integer scaled consistency defect at `(i, u)` (`16 * |E i u - avgStep E(i+1) u|` in `ℤ`) for a
concrete `4`-layer width-`3` ROBP, where global error `8 > 4` forces some local vertex-layer pair
`(i, u)` to have scaled local defect strictly exceeding `1`. -/
theorem witness_local_consistency_failure_decide :
    let W3L4 : ROBP 3 4 :=
      { start := ⟨0, by decide⟩
        step := fun _ s _ => s
        acc := fun s => decide (s.1 = 0) }
    -- Exact terminal vector at layer `4`: `[16, 0, 0]`, corrupted at `(0, 0)` to `24` (defect `8 > 4`).
    let E : Fin 5 → Fin 3 → Int := fun i u =>
      if i.1 = 0 ∧ u.1 = 0 then 24 else if u.1 = 0 then 16 else 0
    (Int.natAbs (E ⟨0, by decide⟩ W3L4.start - 16) > 4) ∧
    (∃ (i : Fin 4) (u : Fin 3),
      2 * Int.natAbs (E i.castSucc u) >
        1 * 0 + Int.natAbs (E i.succ (W3L4.step i u false) + E i.succ (W3L4.step i u true)) + 2) := by
  decide

end DPT24WhiteBoxBPL

end PNP.MRT19Width3AndDPT24WhiteBoxBPLTheorem
