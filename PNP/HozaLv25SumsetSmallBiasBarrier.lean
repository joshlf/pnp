/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.INW94SpectralExpanderCore
import PNP.INW94RecursiveGeneratorCore
import PNP.INW94ROBPAndNetworkFoolingTheorem
import PNP.HPV24SpectralINWLowerBoundCore
import PNP.HPV24WidthHSGAndOptimalINWExistence
import PNP.HPV24GeneralROBPsAndPRGLowerBounds
import PNP.HozaLv25SumOfINWRobustCore

/-!
# Unconditional `Ω(log² n)` Seed Barrier for `INW^{⊕ t}` (`Hoza–Lv '25`, Section 4 & Appendix A)

This module formalizes Section 2.8, Appendix A, and Section 4 (`Theorem 1.8` / `Theorem 4.5`)
of William M. Hoza and Zelin Lv, *On Sums of INW Pseudorandom Generators* (*APPROX/RANDOM '25*,
`doi:10.4230/LIPIcs.APPROX/RANDOM.2025.67`, ECCC TR25-050):

1. **Binary Entropy, GV Bound, and Dual `k`-Wise Uniformity (`Theorem 2.16`, `Corollary 2.17`,
   Appendix A):**
   - Formalizes `binaryEntropy`, proves monotonicity on `[0, 1 / 2]` and `H(1 / 25) < 1 / 4` via
     `25 ^ 100 < 2 ^ 25 * 24 ^ 96`, and proves the Hamming-ball binomial upper bound
     `∑_{i ≤ k} C(m, i) ≤ 2 ^ (m * H(k / m))` without calculus.
   - Proves `Theorem 2.16` (GV bound for random `𝔽₂`-linear generator matrices `M : Fin m → Fin r → ZMod 2`)
     and `Corollary 2.17` (`k`-wise uniformity of the dual subspace `C^⊥ = ker(M^T)`) using
     character orthogonality (`sum_chi`).
2. **Lee–Viola Small-Sumset Small-Bias Distributions (`Lemma 4.2`, `Remark 4.3`, `[F-HOZALV25-3]`):**
   - Constructs rational noisy-codeword distributions `X ⊕ Y_i` (`C^⊥` plus `r_i = ⌈25 ln(1/ε_i)⌉`
     random coordinate perturbations), proves each `D_i` is `ε_i`-biased, and proves
     `|Supp(D_1) + ... + Supp(D_t)| ≤ 2^{⌈H(1/25) m⌉} * ∑_{j ≤ m/25} C(m, j) < 2 * 2^{2 H(1/25) m} < 2 * 2^{m/2}`.
   - Proves the `|Supp(D)| ≥ m` lower bound behind `Remark 4.3` via pigeonhole over `𝔽₂^m`.
3. **`INW^{⊕ t}` Width-3 Separator and Unconditional `Ω(log² n)` Barrier (`Proposition 2.7`,
   `Lemma 4.4`, `Theorem 1.8 / 4.5`, `[F-HOZALV25-4]`):**
   - Wraps `HPV24` Proposition 2.6 (`Prop 2.7` in Hoza–Lv), constructs `T'` and the width-3
     periodic reset ROBP separating `(1 - 1 / √n)^{n^{3/4}} ≤ exp(-n^{1/4})` random acceptance from
     `0` generator acceptance at every column `j* ∈ [log log n, 1/4 log n]`, and derives the
     unconditional `Ω(log² n)` seed lower bound for ALL `t : ℕ` and ALL `Λ ∈ [0, 1]^{t × log n}`.
-/

set_option autoImplicit false

namespace PNP.HozaLv25SumsetSmallBiasBarrier

open scoped BigOperators
open Finset PNP.INW94SpectralExpanderCore PNP.INW94RecursiveGeneratorCore
open PNP.INW94ROBPAndNetworkFoolingTheorem PNP.HPV24SpectralINWLowerBoundCore
open PNP.HPV24WidthHSGAndOptimalINWExistence PNP.HPV24GeneralROBPsAndPRGLowerBounds
open PNP.HozaLv25SumOfINWRobustCore

/-! ## Section 1: Appendix A — Entropy, GV Bound (`Thm 2.16`), and Dual Uniformity (`Cor 2.17`) -/

section AppendixAGV

/-- Hamming weight of `u : Cube m = Fin m → ZMod 2`. -/
def hammingWeight {m : ℕ} (u : Cube m) : ℕ :=
  (Finset.univ.filter fun i : Fin m => u i ≠ 0).card

/-- `hammingWeight u ≤ m` for every `u : Cube m`. -/
theorem hammingWeight_le {m : ℕ} (u : Cube m) : hammingWeight u ≤ m :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)

/-- `hammingWeight u = 0 ↔ u = 0`. -/
theorem hammingWeight_eq_zero_iff {m : ℕ} (u : Cube m) : hammingWeight u = 0 ↔ u = 0 := by
  unfold hammingWeight
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [funext_iff]

/-- Triangle inequality for Hamming weight on `Cube m`. -/
theorem hammingWeight_add_le {m : ℕ} (u v : Cube m) :
    hammingWeight (u + v) ≤ hammingWeight u + hammingWeight v := by
  unfold hammingWeight
  have hsub : (Finset.univ.filter fun i : Fin m => (u + v) i ≠ 0) ⊆
      (Finset.univ.filter fun i : Fin m => u i ≠ 0) ∪
        (Finset.univ.filter fun i : Fin m => v i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
      Finset.mem_union] at hi ⊢
    by_contra hboth
    push Not at hboth
    exact hi (by simp [hboth.1, hboth.2])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Hamming ball `{u : Cube m | hammingWeight u ≤ k}`. -/
def hammingBall (m k : ℕ) : Finset (Cube m) :=
  Finset.univ.filter fun u : Cube m => hammingWeight u ≤ k

/-- The number of vectors in `Cube m` of exact Hamming weight `i` equals `m.choose i`. -/
theorem card_hammingWeight_eq (m i : ℕ) :
    (Finset.univ.filter fun u : Cube m => hammingWeight u = i).card = m.choose i := by
  let e : { u : Cube m // hammingWeight u = i } ≃ { S : Finset (Fin m) // S.card = i } :=
    { toFun := fun u => ⟨Finset.univ.filter fun j : Fin m => u.1 j ≠ 0, u.2⟩
      invFun := fun S => ⟨fun j => if j ∈ S.1 then 1 else 0, by
        unfold hammingWeight
        have hfilt : (Finset.univ.filter fun j : Fin m =>
            (if j ∈ S.1 then (1 : ZMod 2) else 0) ≠ 0) = S.1 := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hj
          · simp [hj]
          · simp [hj]
        rw [hfilt, S.2]⟩
      left_inv := fun u => Subtype.ext (funext fun j => by
        dsimp only
        rcases zmod2_cases (u.1 j) with h | h <;> simp [h])
      right_inv := fun S => Subtype.ext (by
        ext j
        dsimp only
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hj
        · simp [hj]
        · simp [hj]) }
  have h1 : (Finset.univ.filter fun u : Cube m => hammingWeight u = i).card =
      Fintype.card { u : Cube m // hammingWeight u = i } := (Fintype.card_subtype _).symm
  have h2 : (Finset.univ.powersetCard i : Finset (Finset (Fin m))).card =
      Fintype.card { S : Finset (Fin m) // S.card = i } := by
    rw [Fintype.card_subtype]
    congr 1
    ext S
    simp [Finset.mem_powersetCard]
  rw [h1, Fintype.card_congr e, ← h2, Finset.card_powersetCard, Finset.card_fin]

/-- Exact cardinality of `hammingBall m k` as `∑ i ≤ k, m.choose i`. -/
theorem card_hammingBall_eq (m k : ℕ) :
    (hammingBall m k).card = ∑ i ∈ Finset.range (k + 1), m.choose i := by
  have hpart : hammingBall m k =
      (Finset.range (k + 1)).biUnion (fun i => Finset.univ.filter fun u : Cube m => hammingWeight u = i) := by
    ext u
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨hammingWeight u, h, rfl⟩, fun ⟨_, hi, hu⟩ => hu ▸ hi⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => card_hammingWeight_eq m i
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hui huj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hui huj
    exact hij (hui.symm.trans huj)

/-- **Binary Entropy Function (`Definition 2.15`):**
`H(δ) = -δ log₂(δ) - (1 - δ) log₂(1 - δ)` for `δ ∈ (0, 1)`, extended by `0` outside `(0, 1)`. -/
noncomputable def binaryEntropy (δ : ℝ) : ℝ :=
  if δ ≤ 0 ∨ 1 ≤ δ then 0 else -δ * Real.logb 2 δ - (1 - δ) * Real.logb 2 (1 - δ)

/-- `binaryEntropy δ ≥ 0` for all `δ : ℝ`. -/
theorem binaryEntropy_nonneg (δ : ℝ) : 0 ≤ binaryEntropy δ := by
  unfold binaryEntropy
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have h0 : 0 < δ := h.1
    have h1 : 0 < 1 - δ := sub_pos.mpr h.2
    have hl1 : Real.logb 2 δ ≤ 0 :=
      Real.logb_nonpos (by norm_num) h0.le h.2.le
    have hl2 : Real.logb 2 (1 - δ) ≤ 0 :=
      Real.logb_nonpos (by norm_num) h1.le (by linarith)
    nlinarith

/-- Explicit positive-interior formula for `binaryEntropy`. -/
theorem binaryEntropy_eq_of_mem_Ioo {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    binaryEntropy δ = -δ * Real.logb 2 δ - (1 - δ) * Real.logb 2 (1 - δ) := by
  unfold binaryEntropy
  split_ifs with h
  · exfalso
    rcases h with hle | hge <;> linarith
  · rfl

/-- Monotonicity of `binaryEntropy` on `[0, 1 / 2]`. -/
theorem binaryEntropy_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    binaryEntropy a ≤ binaryEntropy b := by
  by_cases ha0 : a = 0
  · subst ha0
    have h0 : binaryEntropy 0 = 0 := by unfold binaryEntropy; simp
    rw [h0]
    exact binaryEntropy_nonneg b
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    let g : ℝ → ℝ := fun x => (-(x * Real.log x) - (1 - x) * Real.log (1 - x)) / Real.log 2
    have hg_eq : ∀ x ∈ Set.Icc a b, binaryEntropy x = g x := by
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le ha_pos hx.1
      have hx1 : x < 1 := lt_of_le_of_lt (hx.2.trans hb) (by norm_num)
      rw [binaryEntropy_eq_of_mem_Ioo hx0 hx1]
      dsimp only [g]
      simp only [Real.logb]
      ring
    have hg_cont : ContinuousOn g (Set.Icc a b) := by
      refine ContinuousOn.div_const ?_ _
      refine ContinuousOn.sub ?_ ?_
      · refine (ContinuousOn.mul continuousOn_id (ContinuousOn.log continuousOn_id fun x hx => ?_)).neg
        exact (lt_of_lt_of_le ha_pos hx.1).ne'
      · refine ContinuousOn.mul ((continuousOn_const).sub continuousOn_id)
          (ContinuousOn.log ((continuousOn_const).sub continuousOn_id) fun x hx => ?_)
        have hx1 : x < 1 := lt_of_le_of_lt (hx.2.trans hb) (by norm_num)
        linarith
    have hg_deriv : ∀ x ∈ interior (Set.Icc a b),
        HasDerivAt g ((Real.log (1 - x) - Real.log x) / Real.log 2) x := by
      intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := lt_of_lt_of_le ha_pos hx.1.le
      have hx1 : x < 1 := lt_of_le_of_lt (hx.2.le.trans hb) (by norm_num)
      have h1x : 1 - x ≠ 0 := by linarith
      have hd1_pos : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x :=
        ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')).congr_deriv (by
          change 1 * Real.log x + x * x⁻¹ = Real.log x + 1
          field_simp [hx0.ne'])
      have hd1 : HasDerivAt (fun t : ℝ => -(t * Real.log t)) (-Real.log x - 1) x :=
        hd1_pos.neg.congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-Real.log (1 - x) - 1) x := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
        have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
          (Real.hasDerivAt_log h1x).comp x hsub
        exact (hsub.mul hlog).congr_deriv (by field_simp [h1x]; ring)
      exact ((hd1.sub hd2).div_const (Real.log 2)).congr_deriv (by ring)
    have hg_mono : MonotoneOn g (Set.Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hg_cont ?_ ?_
      · intro x hx
        exact (hg_deriv x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hg_deriv x (by simpa [interior_Icc] using hx)).deriv]
        have hx0 : 0 < x := lt_of_lt_of_le ha_pos hx.1.le
        have hxb : x ≤ 1 - x := by linarith [hx.2.le.trans hb]
        have hlog_le : Real.log x ≤ Real.log (1 - x) := Real.log_le_log hx0 hxb
        exact div_nonneg (sub_nonneg.mpr hlog_le) (Real.log_pos (by norm_num)).le
    rw [hg_eq a (Set.left_mem_Icc.mpr hab), hg_eq b (Set.right_mem_Icc.mpr hab)]
    exact hg_mono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

/-- Exact entropy separation `H(1 / 25) < 1 / 4` via `25 ^ 100 < 2 ^ 25 * 24 ^ 96`. -/
theorem binaryEntropy_one_25th_lt_quarter : binaryEntropy (1 / 25) < 1 / 4 := by
  have h1 : (0 : ℝ) < 1 / 25 := by norm_num
  have h2 : (1 / 25 : ℝ) < 1 := by norm_num
  rw [binaryEntropy_eq_of_mem_Ioo h1 h2]
  have hnum : (25 : ℝ) ^ 100 < (2 : ℝ) ^ 25 * (24 : ℝ) ^ 96 := by norm_num
  have hlog : Real.logb 2 ((25 : ℝ) ^ 100) < Real.logb 2 ((2 : ℝ) ^ 25 * (24 : ℝ) ^ 96) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hnum
  have hpow2 : Real.logb 2 ((2 : ℝ) ^ 25 * (24 : ℝ) ^ 96) =
      25 + 96 * Real.logb 2 24 := by
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    ring
  rw [Real.logb_pow, hpow2] at hlog
  norm_num at hlog
  have h125 : Real.logb 2 (1 / 25 : ℝ) = -Real.logb 2 25 := by
    rw [one_div, Real.logb_inv]
  have h24 : Real.logb 2 (1 - 1 / 25 : ℝ) = Real.logb 2 24 - Real.logb 2 25 := by
    rw [show (1 - 1 / 25 : ℝ) = 24 / 25 by norm_num, Real.logb_div (by norm_num) (by norm_num)]
  rw [h125, h24]
  linarith

/-- Elementary binomial tail bound (`Lemma A.1` / `Theorem 2.16`):
`∑_{i ≤ k} C(m, i) ≤ 2 ^ (m * H(k / m))` for `0 < m` and `2 * k ≤ m`, proved without calculus. -/
theorem sum_choose_le_two_pow_binaryEntropy {m k : ℕ} (hm : 0 < m) (hk : 2 * k ≤ m) :
    ((∑ i ∈ Finset.range (k + 1), m.choose i : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((m : ℝ) * binaryEntropy ((k : ℝ) / m)) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
      Nat.cast_one, Nat.cast_zero, zero_div]
    have h0 : binaryEntropy 0 = 0 := by unfold binaryEntropy; simp
    rw [h0, mul_zero, Real.rpow_zero]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    let p : ℝ := (k : ℝ) / m
    have hp_pos : 0 < p := div_pos (by exact_mod_cast hk_pos) hm_pos
    have hp_le_half : p ≤ 1 / 2 := by
      dsimp only [p]
      rw [div_le_iff₀ hm_pos]
      have h2k : (2 : ℝ) * k ≤ m := by exact_mod_cast hk
      linarith
    have hp_lt_one : p < 1 := lt_of_le_of_lt hp_le_half (by norm_num)
    have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
    have hratio : 1 ≤ (1 - p) / p := by
      rw [one_le_div hp_pos]
      linarith
    have hk_le_m : k ≤ m := by omega
    have hterm_le : ∀ i ∈ Finset.range (k + 1),
        p ^ k * (1 - p) ^ (m - k) ≤ p ^ i * (1 - p) ^ (m - i) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have him : i ≤ m := hik.trans hk_le_m
      have hpow_ge : (1 : ℝ) ≤ ((1 - p) / p) ^ (k - i) := one_le_pow₀ hratio
      have hcalc : p ^ k * (1 - p) ^ (m - k) * ((1 - p) / p) ^ (k - i) =
          p ^ i * (1 - p) ^ (m - i) := by
        rw [div_pow (1 - p) p (k - i)]
        have hk_split : k = i + (k - i) := (Nat.add_sub_of_le hik).symm
        have hm_split : m - i = (m - k) + (k - i) := by omega
        have hpk : p ^ k = p ^ i * p ^ (k - i) := by
          conv_lhs => rw [hk_split]
          rw [pow_add]
        have h1mk : (1 - p) ^ (m - i) = (1 - p) ^ (m - k) * (1 - p) ^ (k - i) := by
          conv_lhs => rw [hm_split]
          rw [pow_add]
        rw [hpk, h1mk]
        field_simp [hp_pos.ne']
      calc p ^ k * (1 - p) ^ (m - k)
          = p ^ k * (1 - p) ^ (m - k) * 1 := by ring
        _ ≤ p ^ k * (1 - p) ^ (m - k) * ((1 - p) / p) ^ (k - i) :=
            mul_le_mul_of_nonneg_left hpow_ge (mul_nonneg (pow_nonneg hp_pos.le _)
              (pow_nonneg h1mp_pos.le _))
        _ = p ^ i * (1 - p) ^ (m - i) := hcalc
    have hsum_le : (p ^ k * (1 - p) ^ (m - k)) *
          ((∑ i ∈ Finset.range (k + 1), m.choose i : ℕ) : ℝ) ≤ 1 := by
      calc (p ^ k * (1 - p) ^ (m - k)) *
            ((∑ i ∈ Finset.range (k + 1), m.choose i : ℕ) : ℝ)
          = ∑ i ∈ Finset.range (k + 1), (m.choose i : ℝ) * (p ^ k * (1 - p) ^ (m - k)) := by
            push_cast
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i ∈ Finset.range (k + 1), (m.choose i : ℝ) * (p ^ i * (1 - p) ^ (m - i)) :=
            Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_left (hterm_le i hi) (Nat.cast_nonneg _)
        _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (p ^ i * (1 - p) ^ (m - i)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.succ_le_succ hk_le_m)) fun i _ _ => by positivity
        _ = (p + (1 - p)) ^ m := by
            rw [add_pow]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = 1 := by norm_num
    have hexact : p ^ k * (1 - p) ^ (m - k) = (2 : ℝ) ^ (-(m : ℝ) * binaryEntropy p) := by
      have hp_eq : p = (2 : ℝ) ^ (Real.logb 2 p) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hp_pos).symm
      have h1_eq : 1 - p = (2 : ℝ) ^ (Real.logb 2 (1 - p)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) h1mp_pos).symm
      rw [binaryEntropy_eq_of_mem_Ioo hp_pos hp_lt_one]
      have hkp : (k : ℝ) = (m : ℝ) * p := by dsimp only [p]; field_simp [hm_pos.ne']
      have hm_sub : ((m - k : ℕ) : ℝ) = (m : ℝ) * (1 - p) := by
        rw [Nat.cast_sub hk_le_m, hkp]; ring
      have hpk_pow : p ^ k = ((2 : ℝ) ^ (Real.logb 2 p)) ^ (k : ℝ) := by
        rw [Real.rpow_natCast, ← hp_eq]
      have h1mk_pow : (1 - p) ^ (m - k) =
          ((2 : ℝ) ^ (Real.logb 2 (1 - p))) ^ ((m - k : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, ← h1_eq]
      calc p ^ k * (1 - p) ^ (m - k)
          = ((2 : ℝ) ^ (Real.logb 2 p)) ^ (k : ℝ) *
              ((2 : ℝ) ^ (Real.logb 2 (1 - p))) ^ ((m - k : ℕ) : ℝ) := by rw [hpk_pow, h1mk_pow]
        _ = (2 : ℝ) ^ (Real.logb 2 p * (k : ℝ) + Real.logb 2 (1 - p) * ((m - k : ℕ) : ℝ)) := by
            rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_add (by norm_num)]
        _ = (2 : ℝ) ^ (-(m : ℝ) * (-p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p))) := by
            congr 1; rw [hkp, hm_sub]; ring
    rw [hexact] at hsum_le
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((m : ℝ) * binaryEntropy p) := by positivity
    calc ((∑ i ∈ Finset.range (k + 1), m.choose i : ℕ) : ℝ)
        ≤ 1 / (2 : ℝ) ^ (-(m : ℝ) * binaryEntropy p) :=
          (le_div_iff₀' (by positivity)).mpr hsum_le
      _ = (2 : ℝ) ^ ((m : ℝ) * binaryEntropy p) := by
          rw [one_div, ← Real.rpow_neg (by norm_num), neg_mul, neg_neg]

/-- Matrix-vector multiplication `M x` over `ZMod 2` for `M : Fin m → Fin r → ZMod 2`. -/
def f2MatMul {m r : ℕ} (M : Fin m → Fin r → ZMod 2) (x : Cube r) : Cube m :=
  fun i => ∑ j : Fin r, M i j * x j

/-- Transpose matrix-vector multiplication `Mᵀ u` over `ZMod 2`. -/
def f2MatTMul {m r : ℕ} (M : Fin m → Fin r → ZMod 2) (u : Cube m) : Cube r :=
  fun j => ∑ i : Fin m, M i j * u i

/-- Adjoint identity `dot (M x) u = dot x (Mᵀ u)`. -/
theorem dot_f2MatMul {m r : ℕ} (M : Fin m → Fin r → ZMod 2) (x : Cube r) (u : Cube m) :
    dot (f2MatMul M x) u = dot x (f2MatTMul M u) := by
  unfold dot f2MatMul f2MatTMul
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- Dual linear code `C⊥ = {u : Cube m | Mᵀ u = 0}`. -/
def dualCode {m r : ℕ} (M : Fin m → Fin r → ZMod 2) : Finset (Cube m) :=
  Finset.univ.filter fun u : Cube m => f2MatTMul M u = 0

/-- `0 ∈ dualCode M`. -/
theorem zero_mem_dualCode {m r : ℕ} (M : Fin m → Fin r → ZMod 2) : (0 : Cube m) ∈ dualCode M := by
  simp only [dualCode, Finset.mem_filter, Finset.mem_univ, true_and]
  funext j
  simp [f2MatTMul]

/-- `dualCode M` is closed under addition (`𝔽₂`-linear subspace). -/
theorem add_mem_dualCode {m r : ℕ} (M : Fin m → Fin r → ZMod 2) {u v : Cube m}
    (hu : u ∈ dualCode M) (hv : v ∈ dualCode M) : u + v ∈ dualCode M := by
  simp only [dualCode, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv ⊢
  funext j
  have h1 : f2MatTMul M u j = 0 := congrFun hu j
  have h2 : f2MatTMul M v j = 0 := congrFun hv j
  unfold f2MatTMul at h1 h2 ⊢
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.zero_apply] at h1 h2 ⊢
  rw [h1, h2, add_zero]

/-- Uniformity of `M ↦ M x` for any fixed nonzero `x : Cube r`. -/
theorem f2MatMul_uniform {m r : ℕ} (x : Cube r) (hx : x ≠ 0) (f : Cube m → ℝ) :
    avg (fun M : Fin m → Fin r → ZMod 2 => f (f2MatMul M x)) = avg f := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
  have hj1 : x j₀ = 1 := by
    rcases zmod2_cases (x j₀) with h | h
    · exact absurd h hj₀
    · exact h
  let col0Equiv : (Fin m → Fin r → ZMod 2) ≃
      Cube m × (Fin m → { j : Fin r // j ≠ j₀ } → ZMod 2) :=
    { toFun := fun M => (fun i => M i j₀, fun i j => M i j.1)
      invFun := fun p i j => if h : j = j₀ then p.1 i else p.2 i ⟨j, h⟩
      left_inv := fun M => by funext i j; dsimp only; split_ifs with h <;> simp [h]
      right_inv := fun ⟨c, rest⟩ => Prod.ext (funext fun i => by dsimp only; simp)
        (funext fun i => funext fun j => by dsimp only; simp [j.2]) }
  rw [← avg_equiv col0Equiv.symm, avg_prod, avg_comm]
  have hinner : ∀ rest : Fin m → { j : Fin r // j ≠ j₀ } → ZMod 2,
      avg (fun c : Cube m => f (f2MatMul (col0Equiv.symm (c, rest)) x)) = avg f := by
    intro rest
    let baseMat : Fin m → Fin r → ZMod 2 := fun i j =>
      if h : j = j₀ then 0 else rest i ⟨j, h⟩
    let baseVec : Cube m := f2MatMul baseMat x
    have hmul : ∀ c : Cube m, f2MatMul (col0Equiv.symm (c, rest)) x = c + baseVec := by
      intro c
      funext i
      simp only [f2MatMul, baseVec, baseMat, col0Equiv, Equiv.coe_fn_symm_mk, Pi.add_apply]
      have hterm : ∀ j : Fin r,
          (if h : j = j₀ then c i else rest i ⟨j, h⟩) * x j =
          (if j = j₀ then c i else 0) + (if h : j = j₀ then 0 else rest i ⟨j, h⟩) * x j := by
        intro j
        by_cases hj : j = j₀
        · subst hj; simp [hj1]
        · simp [hj]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      simp [Finset.sum_ite_eq']
    simp_rw [hmul]
    exact avg_equiv (Equiv.addRight baseVec) f
  simp_rw [hinner]
  exact avg_const _

/-- **Gilbert–Varshamov Bound (`Theorem 2.16`, Appendix A):**
for every `m k r : ℕ` with `0 < m`, `2 * k ≤ m`, and `(r : ℝ) ≤ (1 - binaryEntropy ((k : ℝ) / m)) * m`,
there exists a binary generator matrix `M : Fin m → Fin r → ZMod 2` such that every nonzero message
`x : Cube r` maps to `f2MatMul M x` of Hamming weight at least `k + 1`. -/
theorem gv_binary_linear_code_thm2_16 {m k r : ℕ} (hm : 0 < m) (hk : 2 * k ≤ m)
    (hr : (r : ℝ) ≤ (1 - binaryEntropy ((k : ℝ) / m)) * m) :
    ∃ M : Fin m → Fin r → ZMod 2, ∀ x : Cube r, x ≠ 0 → k + 1 ≤ hammingWeight (f2MatMul M x) := by
  by_contra hnone
  push Not at hnone
  have hind : ∀ M : Fin m → Fin r → ZMod 2,
      (1 : ℝ) ≤ ∑ x ∈ Finset.univ.erase (0 : Cube r),
        if hammingWeight (f2MatMul M x) ≤ k then (1 : ℝ) else 0 := by
    intro M
    obtain ⟨x, hx0, hxk⟩ := hnone M
    have hxmem : x ∈ Finset.univ.erase (0 : Cube r) := Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩
    have hlt : k + 1 > hammingWeight (f2MatMul M x) := hxk
    have hle : hammingWeight (f2MatMul M x) ≤ k := by omega
    have hnn : ∀ x' ∈ Finset.univ.erase (0 : Cube r),
        (0 : ℝ) ≤ if hammingWeight (f2MatMul M x') ≤ k then (1 : ℝ) else 0 :=
      fun _ _ => by split_ifs <;> norm_num
    calc (1 : ℝ) = if hammingWeight (f2MatMul M x) ≤ k then (1 : ℝ) else 0 := by simp [hle]
      _ ≤ ∑ x' ∈ Finset.univ.erase (0 : Cube r),
            if hammingWeight (f2MatMul M x') ≤ k then (1 : ℝ) else 0 :=
          Finset.single_le_sum hnn hxmem
  have havg1 : (1 : ℝ) ≤ avg (fun M : Fin m → Fin r → ZMod 2 =>
      ∑ x ∈ Finset.univ.erase (0 : Cube r),
        if hammingWeight (f2MatMul M x) ≤ k then (1 : ℝ) else 0) :=
    (avg_const 1).symm.trans_le (avg_mono hind)
  rw [avg_sum] at havg1
  have hterm : ∀ x ∈ Finset.univ.erase (0 : Cube r),
      avg (fun M : Fin m → Fin r → ZMod 2 =>
        if hammingWeight (f2MatMul M x) ≤ k then (1 : ℝ) else 0) ≤
        (2 : ℝ) ^ (-(m : ℝ) * (1 - binaryEntropy ((k : ℝ) / m))) := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    rw [f2MatMul_uniform x hx0 (fun y : Cube m => if hammingWeight y ≤ k then (1 : ℝ) else 0)]
    unfold avg
    have hsum : (∑ y : Cube m, if hammingWeight y ≤ k then (1 : ℝ) else 0) =
        ((hammingBall m k).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp [hammingBall]
    rw [hsum, card_cube, card_hammingBall_eq]
    have hball := sum_choose_le_two_pow_binaryEntropy hm hk
    have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hpow_eq : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m : ℝ) := by push_cast; rw [Real.rpow_natCast]
    rw [hpow_eq, div_le_iff₀ (by positivity)]
    calc ((∑ i ∈ Finset.range (k + 1), m.choose i : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ ((m : ℝ) * binaryEntropy ((k : ℝ) / m)) := hball
      _ = (2 : ℝ) ^ (-(m : ℝ) * (1 - binaryEntropy ((k : ℝ) / m))) * (2 : ℝ) ^ (m : ℝ) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1
          ring
  have hcard_erase : (Finset.univ.erase (0 : Cube r)).card = 2 ^ r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, card_cube]
  have h2r : (2 : ℝ) ^ (r : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * (1 - binaryEntropy ((k : ℝ) / m))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlt1 : ((2 ^ r - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ) * (1 - binaryEntropy ((k : ℝ) / m))) < 1 := by
    have hsub : ((2 ^ r - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (r : ℝ) := by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        Real.rpow_natCast]
      linarith
    calc ((2 ^ r - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ) * (1 - binaryEntropy ((k : ℝ) / m)))
        < (2 : ℝ) ^ (r : ℝ) * (2 : ℝ) ^ (-(m : ℝ) * (1 - binaryEntropy ((k : ℝ) / m))) :=
          mul_lt_mul_of_pos_right hsub (by positivity)
      _ ≤ (2 : ℝ) ^ ((m : ℝ) * (1 - binaryEntropy ((k : ℝ) / m))) *
            (2 : ℝ) ^ (-(m : ℝ) * (1 - binaryEntropy ((k : ℝ) / m))) :=
          mul_le_mul_of_nonneg_right h2r (by positivity)
      _ = 1 := by
          rw [← Real.rpow_add (by norm_num)]
          simp
  have hle_sum := (Finset.sum_le_sum hterm).trans_eq (by
    rw [Finset.sum_const, hcard_erase, nsmul_eq_mul])
  linarith

/-- Exact cardinality `|dualCode M| = 2 ^ (m - r)` whenever `f2MatMul M` is injective. -/
theorem card_dualCode_of_inj {m r : ℕ} {M : Fin m → Fin r → ZMod 2}
    (hinj : ∀ x : Cube r, x ≠ 0 → f2MatMul M x ≠ 0) :
    (dualCode M).card = 2 ^ (m - r) := by
  have hcard_le : r ≤ m := by
    have hinj_map : Function.Injective (f2MatMul M) := by
      intro x y hxy
      have h0 : f2MatMul M (x + y) = 0 := by
        funext i
        unfold f2MatMul
        have hi := congrFun hxy i
        unfold f2MatMul at hi
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.zero_apply]
        rw [hi]
        rcases zmod2_cases (∑ j : Fin r, M i j * y j) with h | h
        · simp [h]
        · simp [h]; decide
      by_contra hne
      have hadd_ne : x + y ≠ 0 := fun h => hne ((cube_add_eq_zero_iff x y).mp h)
      exact hinj (x + y) hadd_ne h0
    have hcard := Fintype.card_le_of_injective (f2MatMul M) hinj_map
    rw [card_cube, card_cube] at hcard
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard
  have hsum1 : (∑ x : Cube r, ∑ u : Cube m, chi (f2MatMul M x) u) = (2 : ℝ) ^ m := by
    have hterm : ∀ x : Cube r, ∑ u : Cube m, chi (f2MatMul M x) u =
        if x = 0 then (2 : ℝ) ^ m else 0 := by
      intro x
      rw [sum_chi]
      by_cases hx : x = 0
      · subst hx
        have hz : f2MatMul M 0 = 0 := by funext i; simp [f2MatMul]
        simp [hz]
      · simp [hx, hinj x hx]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ (0 : Cube r)]
    simp
  have hsum2 : (∑ u : Cube m, ∑ x : Cube r, chi x (f2MatTMul M u)) =
      ((dualCode M).card : ℝ) * (2 : ℝ) ^ r := by
    have hterm : ∀ u : Cube m, ∑ x : Cube r, chi x (f2MatTMul M u) =
        if u ∈ dualCode M then (2 : ℝ) ^ r else 0 := by
      intro u
      have hcomm : ∑ x : Cube r, chi x (f2MatTMul M u) = ∑ x : Cube r, chi (f2MatTMul M u) x :=
        Finset.sum_congr rfl fun x _ => chi_comm x (f2MatTMul M u)
      rw [hcomm, sum_chi]
      simp [dualCode]
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hswap : (∑ x : Cube r, ∑ u : Cube m, chi (f2MatMul M x) u) =
      ∑ u : Cube m, ∑ x : Cube r, chi x (f2MatTMul M u) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [chi, dot_f2MatMul]
  have hreal : ((dualCode M).card : ℝ) * (2 : ℝ) ^ r = (2 : ℝ) ^ m := by linarith
  have hnat : (dualCode M).card * 2 ^ r = 2 ^ m := by exact_mod_cast hreal
  have hmul : 2 ^ (m - r) * 2 ^ r = 2 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hcard_le]
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos r) (hnat.trans hmul.symm)

/-- Character vanishing on `dualCode M`: every nonzero `w : Cube m` of Hamming weight at most `k`
is orthogonal to `dualCode M` whenever `f2MatMul M` has minimum distance at least `k + 1`. -/
theorem dualCode_char_ortho {m r k : ℕ} {M : Fin m → Fin r → ZMod 2}
    (hdist : ∀ x : Cube r, x ≠ 0 → k + 1 ≤ hammingWeight (f2MatMul M x))
    {w : Cube m} (hw0 : w ≠ 0) (hwk : hammingWeight w ≤ k) :
    ∑ u ∈ dualCode M, chi w u = 0 := by
  have hne_all : ∀ x : Cube r, f2MatMul M x + w ≠ 0 := by
    intro x h0
    have heq : f2MatMul M x = w := (cube_add_eq_zero_iff (f2MatMul M x) w).mp h0
    by_cases hx0 : x = 0
    · subst hx0
      apply hw0
      rw [← heq]
      funext i; simp [f2MatMul]
    · have hge := hdist x hx0
      rw [heq] at hge
      omega
  have hdouble : (2 : ℝ) ^ r * (∑ u ∈ dualCode M, chi w u) =
      ∑ x : Cube r, ∑ u : Cube m, chi (f2MatMul M x + w) u := by
    calc (2 : ℝ) ^ r * (∑ u ∈ dualCode M, chi w u)
        = ∑ u ∈ dualCode M, (2 : ℝ) ^ r * chi w u := Finset.mul_sum _ _ _
      _ = ∑ u : Cube m, if u ∈ dualCode M then (2 : ℝ) ^ r * chi w u else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ u : Cube m, (∑ x : Cube r, chi x (f2MatTMul M u)) * chi w u := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hcomm : ∑ x : Cube r, chi x (f2MatTMul M u) = ∑ x : Cube r, chi (f2MatTMul M u) x :=
            Finset.sum_congr rfl fun x _ => chi_comm x (f2MatTMul M u)
          rw [hcomm, sum_chi]
          by_cases hu : u ∈ dualCode M
          · have hu0 : f2MatTMul M u = 0 := by simpa [dualCode] using hu
            simp [hu, hu0]
          · have hu0 : f2MatTMul M u ≠ 0 := by simpa [dualCode] using hu
            simp [hu, hu0]
      _ = ∑ x : Cube r, ∑ u : Cube m, chi (f2MatMul M x + w) u := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
          simp only [chi, ← sgn_add]
          congr 1
          rw [dot_comm (f2MatMul M x + w) u, dot_add_right, dot_comm u (f2MatMul M x),
            dot_f2MatMul, dot_comm u w]
  have hzero : (∑ x : Cube r, ∑ u : Cube m, chi (f2MatMul M x + w) u) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [sum_chi]
    split_ifs with h
    · exact absurd h (hne_all x)
    · rfl
  have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
  exact (mul_eq_zero.mp (hdouble.trans hzero)).resolve_left h2r

/-- **Dual `k`-Wise Uniformity (`Corollary 2.17`):**
for every `m ≥ 1` and `δ ∈ (0, 1 / 2)`, setting `k = ⌊δ m⌋` gives a nonempty additive subgroup
`Cperp ⊆ Cube m` of cardinality at most `2 ^ ⌈H(δ) * m⌉` whose uniform distribution is `k`-wise
uniform and annihilates every nonzero character `χ_w` of weight `≤ k`. -/
theorem cor2_17_dual_k_wise_uniform {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    let k := Nat.floor (δ * m)
    ∃ Cperp : Finset (Cube m),
      (0 : Cube m) ∈ Cperp ∧
      (∀ {u v : Cube m}, u ∈ Cperp → v ∈ Cperp → u + v ∈ Cperp) ∧
      Cperp.card ≤ 2 ^ Nat.ceil (binaryEntropy δ * m) ∧
      (∀ w : Cube m, w ≠ 0 → hammingWeight w ≤ k →
        avg (fun u : { u : Cube m // u ∈ Cperp } => chi w u.1) = 0) ∧
      (∀ (S : Finset (Fin m)), S.card ≤ k → ∀ (v : Fin m → ZMod 2),
        avg (fun u : { u : Cube m // u ∈ Cperp } => if (∀ i ∈ S, u.1 i = v i) then (1 : ℝ) else 0) =
          1 / (2 ^ S.card : ℝ)) := by
  intro k
  have hk_le_delta : (k : ℝ) ≤ δ * m := Nat.floor_le (mul_nonneg hδ0.le (Nat.cast_nonneg m))
  have hk2 : 2 * k ≤ m := by
    have hk_r : (2 * k : ℝ) < m := by nlinarith [show (0 : ℝ) < m from by exact_mod_cast hm]
    exact (Nat.lt_of_not_le (fun hge => absurd hk_r (not_lt.mpr (by exact_mod_cast hge)))).le
  have hH_le : binaryEntropy ((k : ℝ) / m) ≤ binaryEntropy δ := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    exact binaryEntropy_mono (by positivity) ((div_le_iff₀ hm_pos).mpr hk_le_delta) hδhalf.le
  have h1mH_nn : 0 ≤ (1 - binaryEntropy ((k : ℝ) / m)) * m := by
    have hH_lt : binaryEntropy ((k : ℝ) / m) ≤ 1 := by
      have h12 : binaryEntropy (1 / 2) = 1 := by
        rw [binaryEntropy_eq_of_mem_Ioo (by norm_num) (by norm_num)]
        have : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
        rw [this]
        have hhlf : Real.logb 2 (1 / 2 : ℝ) = -1 := by
          rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
        rw [hhlf]
        ring
      exact (binaryEntropy_mono (by positivity) (by
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
        rw [div_le_iff₀ hm_pos]
        have hk2_r : (2 : ℝ) * k ≤ m := by exact_mod_cast hk2
        linarith) le_rfl).trans_eq h12
    exact mul_nonneg (sub_nonneg.mpr hH_lt) (Nat.cast_nonneg m)
  let r := Nat.floor ((1 - binaryEntropy ((k : ℝ) / m)) * m)
  have hr_le : (r : ℝ) ≤ (1 - binaryEntropy ((k : ℝ) / m)) * m := Nat.floor_le h1mH_nn
  obtain ⟨M, hM⟩ := gv_binary_linear_code_thm2_16 hm hk2 hr_le
  have hinj : ∀ x : Cube r, x ≠ 0 → f2MatMul M x ≠ 0 := by
    intro x hx h0
    have hwt := hM x hx
    rw [h0] at hwt
    have hz : hammingWeight (0 : Cube m) = 0 := (hammingWeight_eq_zero_iff 0).mpr rfl
    omega
  let Cperp := dualCode M
  have hcardC := card_dualCode_of_inj hinj
  have hcard_le : Cperp.card ≤ 2 ^ Nat.ceil (binaryEntropy δ * m) := by
    rw [hcardC]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have hr_le_m : r ≤ m := by
      have hr_r : (r : ℝ) ≤ m := hr_le.trans (mul_le_of_le_one_left (Nat.cast_nonneg m)
        (sub_le_self 1 (binaryEntropy_nonneg _)))
      exact_mod_cast hr_r
    have hm_sub : ((m - r : ℕ) : ℝ) < binaryEntropy ((k : ℝ) / m) * m + 1 := by
      have hr_gt : (1 - binaryEntropy ((k : ℝ) / m)) * m - 1 < (r : ℝ) := Nat.sub_one_lt_floor _
      rw [Nat.cast_sub hr_le_m]
      linarith
    have hlt_ceil : ((m - r : ℕ) : ℝ) < (Nat.ceil (binaryEntropy δ * m) : ℝ) + 1 := by
      have hc := Nat.le_ceil (binaryEntropy δ * m)
      have hmul : binaryEntropy ((k : ℝ) / m) * m ≤ binaryEntropy δ * m :=
        mul_le_mul_of_nonneg_right hH_le (Nat.cast_nonneg m)
      linarith
    have hnat_lt : m - r < Nat.ceil (binaryEntropy δ * m) + 1 := by exact_mod_cast hlt_ceil
    omega
  have hortho : ∀ w : Cube m, w ≠ 0 → hammingWeight w ≤ k →
      avg (fun u : { u : Cube m // u ∈ Cperp } => chi w u.1) = 0 := by
    intro w hw0 hwk
    unfold avg
    have hsum : (∑ u : { u : Cube m // u ∈ Cperp }, chi w u.1) = ∑ u ∈ Cperp, chi w u :=
      Finset.sum_coe_sort Cperp (fun u => chi w u)
    rw [hsum, dualCode_char_ortho hM hw0 hwk, zero_div]
  refine ⟨Cperp, zero_mem_dualCode M, add_mem_dualCode M, hcard_le, hortho, fun S hSk v => ?_⟩
  have : Nonempty { u : Cube m // u ∈ Cperp } := ⟨⟨0, zero_mem_dualCode M⟩⟩
  have hprod_ind : ∀ u : Cube m,
      (if ∀ i ∈ S, u i = v i then (1 : ℝ) else 0) =
        ∏ i ∈ S, ((1 + sgn (u i + v i)) / 2) := by
    intro u
    by_cases hall : ∀ i ∈ S, u i = v i
    · have hite : (if ∀ i ∈ S, u i = v i then (1 : ℝ) else 0) = 1 := by split_ifs; rfl
      rw [hite]
      refine (Finset.prod_eq_one fun i hi => ?_).symm
      have heq : u i + v i = 0 := by
        rw [hall i hi]
        rcases zmod2_cases (v i) with h | h <;> rw [h] <;> decide
      simp [heq, sgn_zero]
    · have hite : (if ∀ i ∈ S, u i = v i then (1 : ℝ) else 0) = 0 := by split_ifs; rfl
      rw [hite]
      push Not at hall
      obtain ⟨i₀, hi₀S, hi₀ne⟩ := hall
      refine (Finset.prod_eq_zero hi₀S ?_).symm
      have hne : u i₀ + v i₀ = 1 := by
        rcases zmod2_cases (u i₀) with hu | hu <;> rcases zmod2_cases (v i₀) with hv | hv
        · exact absurd (hu.trans hv.symm) hi₀ne
        · rw [hu, hv]; decide
        · rw [hu, hv]; decide
        · exact absurd (hu.trans hv.symm) hi₀ne
      simp [hne, sgn_one]
  have hfactor : ∀ u : Cube m,
      (∏ i ∈ S, ((1 + sgn (u i + v i)) / 2)) =
        (1 / (2 ^ S.card : ℝ)) * ∑ T ∈ S.powerset,
          (∏ i ∈ T, sgn (v i)) * chi (fun i => if i ∈ T then 1 else 0) u := by
    intro u
    have hterm : ∀ i ∈ S, ((1 + sgn (u i + v i)) / 2) =
        (1 / 2 : ℝ) * (1 + sgn (v i) * sgn (u i)) := fun i _ => by
      rw [add_comm (u i) (v i), sgn_add]
      ring
    have hcast : (1 / (2 : ℝ) ^ S.card : ℝ) = 1 / ((2 ^ S.card : ℕ) : ℝ) := by push_cast; rfl
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, one_div_pow,
      hcast, Finset.prod_one_add]
    congr 1
    refine Finset.sum_congr rfl fun T hTp => ?_
    have hT_sub : T ⊆ S := Finset.mem_powerset.mp hTp
    rw [Finset.prod_mul_distrib]
    congr 1
    have hchi_T : chi (fun i => if i ∈ T then 1 else 0) u = ∏ i ∈ T, sgn (u i) := by
      have hdot : dot (fun i => if i ∈ T then 1 else 0) u = ∑ i ∈ T, u i := by
        unfold dot
        have hsub : ∑ i ∈ T, (if i ∈ T then (1 : ZMod 2) else 0) * u i =
            ∑ i : Fin m, (if i ∈ T then (1 : ZMod 2) else 0) * u i :=
          Finset.sum_subset (Finset.subset_univ T) fun i _ hnot => by simp [hnot]
        rw [← hsub]
        refine Finset.sum_congr rfl fun i hi => by simp [hi]
      unfold chi
      rw [hdot]
      clear hdot hT_sub hTp
      induction T using Finset.induction with
      | empty => simp [sgn_zero]
      | @insert a T' ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]
    exact hchi_T.symm
  simp_rw [hprod_ind, hfactor, avg_const_mul, avg_sum]
  have hsum_terms : (∑ T ∈ S.powerset, avg (fun u : { u : Cube m // u ∈ Cperp } =>
      (∏ i ∈ T, sgn (v i)) * chi (fun i => if i ∈ T then 1 else 0) u.1)) = 1 := by
    have hsplit : ∀ T ∈ S.powerset, avg (fun u : { u : Cube m // u ∈ Cperp } =>
        (∏ i ∈ T, sgn (v i)) * chi (fun i => if i ∈ T then 1 else 0) u.1) =
        if T = ∅ then 1 else 0 := by
      intro T hTp
      have hT_sub : T ⊆ S := Finset.mem_powerset.mp hTp
      rw [avg_const_mul]
      by_cases hT : T = ∅
      · subst hT
        have hch0 : (fun i : Fin m => if i ∈ (∅ : Finset (Fin m)) then (1 : ZMod 2) else 0) = 0 := by
          funext i; simp
        simp only [↓reduceIte, Finset.prod_empty, one_mul, hch0, chi_zero_left, avg_const]
      · obtain ⟨i₀, hi₀T⟩ := Finset.nonempty_iff_ne_empty.mpr hT
        have hw0 : (fun i : Fin m => if i ∈ T then (1 : ZMod 2) else 0) ≠ 0 := by
          intro h
          have hi := congrFun h i₀
          simp [hi₀T] at hi
        have hwk : hammingWeight (fun i : Fin m => if i ∈ T then (1 : ZMod 2) else 0) ≤ k := by
          have hwt : hammingWeight (fun i : Fin m => if i ∈ T then (1 : ZMod 2) else 0) = T.card := by
            unfold hammingWeight
            congr 1
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with hi
            · simp [hi]
            · simp [hi]
          exact hwt ▸ (Finset.card_le_card hT_sub).trans hSk
        rw [hortho _ hw0 hwk, mul_zero]
        split_ifs
        rfl
    rw [Finset.sum_congr rfl hsplit, Finset.sum_ite_eq']
    simp
  rw [hsum_terms, mul_one]

end AppendixAGV

/-! ## Section 2: Lee–Viola Small-Sumset Distributions (`Lemma 4.2`, `Remark 4.3`) -/

section LeeViolaSmallSumset

/-- Set sumset `S + T = {s + t | s ∈ S, t ∈ T}` on `Cube m` (`Definition 4.1`). -/
def cubeSumset {m : ℕ} (S T : Finset (Cube m)) : Finset (Cube m) :=
  (S ×ˢ T).image fun p => p.1 + p.2

/-- Iterated `t`-fold sumset `Supp 0 + ... + Supp (t - 1)` in `Cube m`. -/
def finCubeSumset {m t : ℕ} (Supp : Fin t → Finset (Cube m)) : Finset (Cube m) :=
  (Fintype.piFinset Supp).image fun f : Fin t → Cube m => ∑ i : Fin t, f i

/-- A single coordinate noise vector supported at coordinate `p : Fin m` with bit `b : ZMod 2`. -/
def cubeBit {m : ℕ} (p : Fin m) (b : ZMod 2) : Cube m :=
  fun i => if i = p then b else 0

/-- Noise vector formed by XORing `r` coordinate flips `noise : Fin r → Fin m × ZMod 2`. -/
def noiseVec {m r : ℕ} (noise : Fin r → Fin m × ZMod 2) : Cube m :=
  ∑ j : Fin r, cubeBit (noise j).1 (noise j).2

/-- Every `r`-step noise vector has Hamming weight at most `r`. -/
theorem hammingWeight_noiseVec_le {m r : ℕ} (noise : Fin r → Fin m × ZMod 2) :
    hammingWeight (noiseVec noise) ≤ r := by
  unfold noiseVec
  have hsub : (Finset.univ.filter fun i : Fin m =>
      (∑ j : Fin r, cubeBit (noise j).1 (noise j).2) i ≠ 0) ⊆
      Finset.univ.image (fun j : Fin r => (noise j).1) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.sum_apply,
      cubeBit, Finset.mem_image] at hi ⊢
    by_contra hnone
    push Not at hnone
    apply hi
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : i = (noise j).1
    · exact absurd h.symm (hnone j)
    · simp [h]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Fintype.card_fin r))

/-- Single-step noise bias: `𝔼_{p, b}[χ_a(cubeBit p b)] = 1 - hammingWeight a / m`. -/
theorem avg_chi_cubeBit {m : ℕ} (hm : 0 < m) (a : Cube m) :
    avg (fun pb : Fin m × ZMod 2 => chi a (cubeBit pb.1 pb.2)) =
      1 - (hammingWeight a : ℝ) / m := by
  have h1 : ∀ pb : Fin m × ZMod 2, chi a (cubeBit pb.1 pb.2) = sgn (a pb.1 * pb.2) := by
    intro ⟨p, b⟩
    have hdot : dot a (cubeBit p b) = a p * b := by
      unfold dot cubeBit
      have hterm : ∀ i : Fin m, a i * (if i = p then b else 0) = if i = p then a p * b else 0 := by
        intro i; split_ifs with h <;> simp [h]
      simp [hterm]
    unfold chi
    rw [hdot]
  simp_rw [h1]
  rw [avg_prod]
  have hinner : ∀ p : Fin m, avg (fun b : ZMod 2 => sgn (a p * b)) =
      if a p = 0 then (1 : ℝ) else 0 := by
    intro p
    rcases zmod2_cases (a p) with hp | hp
    · simp only [hp, zero_mul, sgn_zero, ↓reduceIte]
      exact avg_const 1
    · simp only [hp, one_mul, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
      unfold avg
      have hcard2 : Fintype.card (ZMod 2) = 2 := by decide
      rw [hcard2]
      have hsum : ∑ b : ZMod 2, sgn b = 0 := by
        have h2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
        rw [h2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), sgn_zero, sgn_one]
        ring
      rw [hsum, zero_div]
  simp_rw [hinner]
  unfold avg hammingWeight
  have hfilt : (∑ p : Fin m, if a p = 0 then (1 : ℝ) else 0) =
      (m : ℝ) - ((Finset.univ.filter fun i : Fin m => a i ≠ 0).card : ℝ) := by
    have hsum1 : ∑ p : Fin m, (1 : ℝ) = (m : ℝ) := by simp
    have hpt : ∀ p : Fin m, (if a p = 0 then (1 : ℝ) else 0) =
        1 - (if a p ≠ 0 then (1 : ℝ) else 0) := fun p => by
      by_cases h : a p = 0 <;> simp [h]
    simp_rw [hpt, Finset.sum_sub_distrib, hsum1, Finset.sum_boole]
  rw [hfilt, Fintype.card_fin]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp [hm0]

/-- Exact `r`-step noise character expectation `(1 - hammingWeight a / m) ^ r`. -/
theorem avg_chi_noiseVec {m : ℕ} (hm : 0 < m) (a : Cube m) (r : ℕ) :
    avg (fun noise : Fin r → Fin m × ZMod 2 => chi a (noiseVec noise)) =
      (1 - (hammingWeight a : ℝ) / m) ^ r := by
  have : Nonempty (Fin m × ZMod 2) := ⟨(⟨0, hm⟩, 0)⟩
  have hprod : ∀ noise : Fin r → Fin m × ZMod 2,
      chi a (noiseVec noise) = ∏ j : Fin r, chi a (cubeBit (noise j).1 (noise j).2) := by
    intro noise
    have hchi_sum : ∀ (S : Finset (Fin r)) (f : Fin r → Cube m),
        chi a (∑ j ∈ S, f j) = ∏ j ∈ S, chi a (f j) := by
      intro S f
      induction S using Finset.induction with
      | empty => simp [chi, dot, sgn_zero]
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.prod_insert hx, chi_add_right, ih]
    exact hchi_sum Finset.univ (fun j => cubeBit (noise j).1 (noise j).2)
  simp_rw [hprod]
  exact (avg_fin_pi_prod r (fun (_ : Fin r) (pb : Fin m × ZMod 2) =>
    chi a (cubeBit pb.1 pb.2))).trans (by rw [avg_chi_cubeBit hm a, Finset.prod_const, Finset.card_fin])

/-- Arithmetic bridge for `Lemma 4.2`: `⌈25 * ln(1/ε)⌉ ≤ 25 * ⌈ln(1/ε)⌉`. -/
theorem ceil_25_mul_le (x : ℝ) : Nat.ceil (25 * x) ≤ 25 * Nat.ceil x := by
  refine Nat.ceil_le.mpr ?_
  have hc := Nat.le_ceil x
  push_cast
  linarith

/-- Helper: finite sumset cardinality bound inside a coset sum `Cperp + B(0, k)` where
`0 ∈ Cperp`, `Cperp` is additive-closed, and every noise vector has Hamming weight `≤ r`. -/
theorem card_finCubeSumset_le {m t : ℕ} {Cperp : Finset (Cube m)}
    (hadd : ∀ {u v : Cube m}, u ∈ Cperp → v ∈ Cperp → u + v ∈ Cperp) (h0 : (0 : Cube m) ∈ Cperp)
    {rBound : ℕ} (noiseSupp : Fin t → Finset (Cube m))
    (hnoise_wt : ∀ i : Fin t, ∀ y ∈ noiseSupp i, hammingWeight y ≤ rBound)
    (hwt_sum : ∀ (y : Fin t → Cube m), (∀ i, y i ∈ noiseSupp i) →
      hammingWeight (∑ i : Fin t, y i) ≤ rBound) :
    let Supp : Fin t → Finset (Cube m) := fun i => cubeSumset Cperp (noiseSupp i)
    (finCubeSumset Supp).card ≤ Cperp.card * (hammingBall m rBound).card := by
  intro Supp
  have hsub : finCubeSumset Supp ⊆ cubeSumset Cperp (hammingBall m rBound) := by
    intro v hv
    rw [finCubeSumset, Finset.mem_image] at hv
    obtain ⟨f, hfSupp, rfl⟩ := hv
    rw [Fintype.mem_piFinset] at hfSupp
    have hsplit : ∀ i : Fin t, ∃ (ci ni : Cube m), ci ∈ Cperp ∧ ni ∈ noiseSupp i ∧ f i = ci + ni := by
      intro i
      have hfi := hfSupp i
      rw [show Supp i = cubeSumset Cperp (noiseSupp i) from rfl, cubeSumset, Finset.mem_image] at hfi
      obtain ⟨⟨ci, ni⟩, hmem, heq⟩ := hfi
      rw [Finset.mem_product] at hmem
      exact ⟨ci, ni, hmem.1, hmem.2, heq.symm⟩
    choose c n hc hn hfn using hsplit
    have hc_sum : (∑ i : Fin t, c i) ∈ Cperp := by
      have hsub_sum : ∀ (S : Finset (Fin t)), (∑ i ∈ S, c i) ∈ Cperp := by
        intro S
        induction S using Finset.induction with
        | empty => simpa using h0
        | @insert a S ha ih =>
          rw [Finset.sum_insert ha]
          exact hadd (hc a) ih
      exact hsub_sum Finset.univ
    have hn_ball : (∑ i : Fin t, n i) ∈ hammingBall m rBound := by
      simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hwt_sum n hn
    have hsum_eq : (∑ i : Fin t, f i) = (∑ i : Fin t, c i) + (∑ i : Fin t, n i) := by
      simp_rw [hfn, Finset.sum_add_distrib]
    rw [hsum_eq, cubeSumset, Finset.mem_image]
    exact ⟨(∑ i, c i, ∑ i, n i), Finset.mem_product.mpr ⟨hc_sum, hn_ball⟩, rfl⟩
  have hunused := hnoise_wt
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_product _ _))

/-- **Lee–Viola Noisy-Codeword Small-Sumset Small-Bias Lemma (`Lemma 4.2`, `[F-HOZALV25-3]`):**
for every `m ≥ 25`, `t : ℕ`, and `eps : Fin t → ℝ` (`0 < eps i ≤ 1`) satisfying
`∑ i, ⌈25 ln(1 / eps i)⌉ ≤ m / 25` (which holds automatically whenever `∑ i, ⌈ln(1 / eps i)⌉ < m / 625`),
there exist finite label spaces `L i` and rational-PMF generator families `SB i : L i → Cube m`
such that every `SB i` is `eps i`-biased and
`|Supp(D_1) + ... + Supp(D_t)| ≤ 2 ^ ⌈H(1/25) m⌉ * 2 ^ (m H(1/25)) < 2 * 2 ^ (2 H(1/25) m) < 2 * 2 ^ (m/2)`. -/
theorem hozaLv25_lemma4_2 {m t : ℕ} (hm : 25 ≤ m) (eps : Fin t → ℝ)
    (heps0 : ∀ i, 0 < eps i) (_heps1 : ∀ i, eps i ≤ 1)
    (hrSum : (∑ i : Fin t, Nat.ceil (25 * Real.log (1 / eps i))) ≤ m / 25) :
    ∃ (L : Fin t → Type) (_ : ∀ i, Fintype (L i)) (_ : ∀ i, Nonempty (L i))
      (SB : ∀ i : Fin t, L i → Cube m) (Supp : Fin t → Finset (Cube m)),
      (∀ i l, SB i l ∈ Supp i) ∧
      (∀ i, ∀ a : Cube m, a ≠ 0 → |bias (SB i) a| ≤ eps i) ∧
      ((finCubeSumset Supp).card : ℝ) ≤
        (2 : ℝ) ^ Nat.ceil (binaryEntropy (1 / 25) * m) *
          (2 : ℝ) ^ ((m : ℝ) * binaryEntropy (1 / 25)) ∧
      ((finCubeSumset Supp).card : ℝ) < 2 * (2 : ℝ) ^ (2 * binaryEntropy (1 / 25) * m) ∧
      ((finCubeSumset Supp).card : ℝ) < 2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
  have hm_pos : 0 < m := by omega
  have h125_0 : (0 : ℝ) < 1 / 25 := by norm_num
  have h125_h : (1 / 25 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨Cperp, hC0, hCadd, hCcard, hCortho, _⟩ := cor2_17_dual_k_wise_uniform hm_pos h125_0 h125_h
  have hk_floor : Nat.floor ((1 / 25 : ℝ) * m) = m / 25 := by
    have hlt1 : ((m / 25 : ℕ) : ℝ) ≤ (1 / 25 : ℝ) * m := by
      have : ((m / 25 : ℕ) : ℝ) ≤ (m : ℝ) / 25 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self m 25
      linarith
    have hlt2 : (1 / 25 : ℝ) * m < ((m / 25 : ℕ) : ℝ) + 1 := by
      have hmod : m < 25 * (m / 25 + 1) := by omega
      have : (m : ℝ) < 25 * (((m / 25 : ℕ) : ℝ) + 1) := by exact_mod_cast hmod
      linarith
    exact (Nat.floor_eq_iff (by positivity)).mpr ⟨hlt1, hlt2⟩
  have : Nonempty { u : Cube m // u ∈ Cperp } := ⟨⟨0, hC0⟩⟩
  let r : Fin t → ℕ := fun i => Nat.ceil (25 * Real.log (1 / eps i))
  let L : Fin t → Type := fun i => { u : Cube m // u ∈ Cperp } × (Fin (r i) → Fin m × ZMod 2)
  have hN : ∀ i, Nonempty (L i) := fun i => ⟨(⟨0, hC0⟩, fun _ => (⟨0, hm_pos⟩, 0))⟩
  let SB : ∀ i : Fin t, L i → Cube m := fun i p => p.1.1 + noiseVec p.2
  let noiseSupp : Fin t → Finset (Cube m) := fun i =>
    (Finset.univ : Finset (Fin (r i) → Fin m × ZMod 2)).image noiseVec
  let Supp : Fin t → Finset (Cube m) := fun i => cubeSumset Cperp (noiseSupp i)
  refine ⟨L, (fun _ => inferInstance), hN, SB, Supp, ?_, ?_, ?_, ?_, ?_⟩
  · intro i ⟨u, noise⟩
    rw [show Supp i = cubeSumset Cperp (noiseSupp i) from rfl, cubeSumset, Finset.mem_image]
    exact ⟨(u.1, noiseVec noise), Finset.mem_product.mpr ⟨u.2, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, rfl⟩
  · intro i a ha0
    have hbias_eq : bias (SB i) a =
        avg (fun u : { u : Cube m // u ∈ Cperp } => chi a u.1) *
          avg (fun noise : Fin (r i) → Fin m × ZMod 2 => chi a (noiseVec noise)) := by
      have h0 : bias (SB i) a = avg (fun e : { u : Cube m // u ∈ Cperp } ×
          (Fin (r i) → Fin m × ZMod 2) => chi a (e.1.1 + noiseVec e.2)) := rfl
      rw [h0, avg_prod]
      have hterm : ∀ u : { u : Cube m // u ∈ Cperp },
          avg (fun noise : Fin (r i) → Fin m × ZMod 2 => chi a (u.1 + noiseVec noise)) =
            chi a u.1 * avg (fun noise : Fin (r i) → Fin m × ZMod 2 => chi a (noiseVec noise)) := by
        intro u
        simp_rw [chi_add_right]
        exact avg_const_mul _ _
      simp_rw [hterm]
      exact avg_mul_const _ _
    rw [hbias_eq, abs_mul]
    by_cases hwt : hammingWeight a ≤ m / 25
    · rw [← hk_floor] at hwt
      rw [hCortho a ha0 hwt, abs_zero, zero_mul]
      exact (heps0 i).le
    · push Not at hwt
      have hc_bd : |avg (fun u : { u : Cube m // u ∈ Cperp } => chi a u.1)| ≤ 1 := by
        refine (abs_avg_le _).trans ((avg_mono fun u => ?_).trans (avg_const 1).le)
        unfold chi sgn
        split_ifs <;> norm_num
      have hm_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
      have hw_ge : (m : ℝ) / 25 ≤ (hammingWeight a : ℝ) := by
        have hnat : m < 25 * hammingWeight a := by omega
        have hr : (m : ℝ) < 25 * (hammingWeight a : ℝ) := by exact_mod_cast hnat
        linarith
      have hw_le : (hammingWeight a : ℝ) ≤ m := by exact_mod_cast hammingWeight_le a
      have hstep_nn : 0 ≤ 1 - (hammingWeight a : ℝ) / m := by
        rw [sub_nonneg, div_le_one hm_r]; exact hw_le
      have hstep_le : 1 - (hammingWeight a : ℝ) / m ≤ Real.exp (-(1 / 25 : ℝ)) := by
        have hexp : 1 - (hammingWeight a : ℝ) / m ≤ Real.exp (-((hammingWeight a : ℝ) / m)) := by
          linarith [Real.add_one_le_exp (-((hammingWeight a : ℝ) / m))]
        have harg : -((hammingWeight a : ℝ) / m) ≤ -(1 / 25 : ℝ) := by
          have : (1 / 25 : ℝ) ≤ (hammingWeight a : ℝ) / m := by
            rw [le_div_iff₀ hm_r]; linarith
          linarith
        exact hexp.trans (Real.exp_le_exp.mpr harg)
      rw [avg_chi_noiseVec hm_pos a (r i), abs_of_nonneg (pow_nonneg hstep_nn _)]
      calc |avg (fun u : { u : Cube m // u ∈ Cperp } => chi a u.1)| *
            (1 - (hammingWeight a : ℝ) / m) ^ r i
          ≤ 1 * (Real.exp (-(1 / 25 : ℝ))) ^ r i :=
            mul_le_mul hc_bd (pow_le_pow_left₀ hstep_nn hstep_le _) (pow_nonneg hstep_nn _) zero_le_one
        _ = Real.exp (-((r i : ℝ) / 25)) := by
            rw [one_mul, ← Real.exp_nat_mul]
            congr 1; ring
        _ ≤ Real.exp (-Real.log (1 / eps i)) := by
            refine Real.exp_le_exp.mpr ?_
            have hr_ge : 25 * Real.log (1 / eps i) ≤ (r i : ℝ) := Nat.le_ceil _
            linarith
        _ = eps i := by
            rw [Real.exp_neg, Real.exp_log (div_pos one_pos (heps0 i)), one_div, inv_inv]
  · have hbound := card_finCubeSumset_le hCadd hC0 (rBound := m / 25) noiseSupp
      (fun i y hy => by
        rw [Finset.mem_image] at hy
        obtain ⟨noise, _, rfl⟩ := hy
        exact (hammingWeight_noiseVec_le noise).trans (le_trans (Finset.single_le_sum
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hrSum))
      (fun y hy => by
        have hsum_wt : hammingWeight (∑ i : Fin t, y i) ≤ ∑ i : Fin t, hammingWeight (y i) := by
          have hsub : ∀ S : Finset (Fin t),
              hammingWeight (∑ i ∈ S, y i) ≤ ∑ i ∈ S, hammingWeight (y i) := by
            intro S
            induction S using Finset.induction with
            | empty => simp [(hammingWeight_eq_zero_iff 0).mpr rfl]
            | @insert x s hx ih =>
              rw [Finset.sum_insert hx, Finset.sum_insert hx]
              exact (hammingWeight_add_le _ _).trans (Nat.add_le_add_left ih _)
          exact hsub Finset.univ
        have hpt : ∀ i : Fin t, hammingWeight (y i) ≤ r i := fun i => by
          obtain ⟨noise, _, heq⟩ := Finset.mem_image.mp (hy i)
          exact heq ▸ hammingWeight_noiseVec_le noise
        exact hsum_wt.trans ((Finset.sum_le_sum fun i _ => hpt i).trans hrSum))
    have hball_bd : ((hammingBall m (m / 25)).card : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * binaryEntropy (1 / 25)) := by
      rw [card_hammingBall_eq]
      have hk2 : 2 * (m / 25) ≤ m := by omega
      have hgv := sum_choose_le_two_pow_binaryEntropy hm_pos hk2
      have hm_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
      have hmono : binaryEntropy (((m / 25 : ℕ) : ℝ) / m) ≤ binaryEntropy (1 / 25) :=
        binaryEntropy_mono (by positivity) (by
          rw [div_le_iff₀ hm_r]
          have : 25 * ((m / 25 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.mul_div_le m 25
          linarith) (by norm_num)
      exact hgv.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left hmono hm_r.le))
    have hC_r : (Cperp.card : ℝ) ≤ (2 : ℝ) ^ Nat.ceil (binaryEntropy (1 / 25) * m) := by
      exact_mod_cast hCcard
    have hbound_r : ((finCubeSumset Supp).card : ℝ) ≤
        (Cperp.card : ℝ) * ((hammingBall m (m / 25)).card : ℝ) := by
      exact_mod_cast hbound
    exact hbound_r.trans (mul_le_mul hC_r hball_bd (Nat.cast_nonneg _) (by positivity))
  · have hbound := card_finCubeSumset_le hCadd hC0 (rBound := m / 25) noiseSupp
      (fun i y hy => by
        rw [Finset.mem_image] at hy
        obtain ⟨noise, _, rfl⟩ := hy
        exact (hammingWeight_noiseVec_le noise).trans (le_trans (Finset.single_le_sum
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hrSum))
      (fun y hy => by
        have hsum_wt : hammingWeight (∑ i : Fin t, y i) ≤ ∑ i : Fin t, hammingWeight (y i) := by
          have hsub : ∀ S : Finset (Fin t),
              hammingWeight (∑ i ∈ S, y i) ≤ ∑ i ∈ S, hammingWeight (y i) := by
            intro S
            induction S using Finset.induction with
            | empty => simp [(hammingWeight_eq_zero_iff 0).mpr rfl]
            | @insert x s hx ih =>
              rw [Finset.sum_insert hx, Finset.sum_insert hx]
              exact (hammingWeight_add_le _ _).trans (Nat.add_le_add_left ih _)
          exact hsub Finset.univ
        have hpt : ∀ i : Fin t, hammingWeight (y i) ≤ r i := fun i => by
          obtain ⟨noise, _, heq⟩ := Finset.mem_image.mp (hy i)
          exact heq ▸ hammingWeight_noiseVec_le noise
        exact hsum_wt.trans ((Finset.sum_le_sum fun i _ => hpt i).trans hrSum))
    have hm_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
    have hC_lt : (Cperp.card : ℝ) < 2 * (2 : ℝ) ^ (binaryEntropy (1 / 25) * m) := by
      have hceil_lt : (Nat.ceil (binaryEntropy (1 / 25) * m) : ℝ) <
          binaryEntropy (1 / 25) * m + 1 := Nat.ceil_lt_add_one (mul_nonneg (binaryEntropy_nonneg _) hm_r.le)
      have hC_r : (Cperp.card : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (binaryEntropy (1 / 25) * m) : ℝ) := by
        simpa only [Real.rpow_natCast] using (show (Cperp.card : ℝ) ≤ (2 : ℝ) ^ Nat.ceil (binaryEntropy (1 / 25) * m) by
          exact_mod_cast hCcard)
      calc (Cperp.card : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (binaryEntropy (1 / 25) * m) : ℝ) := hC_r
        _ < (2 : ℝ) ^ (binaryEntropy (1 / 25) * m + 1) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hceil_lt
        _ = 2 * (2 : ℝ) ^ (binaryEntropy (1 / 25) * m) := by
            rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    have hball_bd : ((hammingBall m (m / 25)).card : ℝ) ≤ (2 : ℝ) ^ (binaryEntropy (1 / 25) * m) := by
      rw [card_hammingBall_eq]
      have hk2 : 2 * (m / 25) ≤ m := by omega
      have hgv := sum_choose_le_two_pow_binaryEntropy hm_pos hk2
      have hmono : binaryEntropy (((m / 25 : ℕ) : ℝ) / m) ≤ binaryEntropy (1 / 25) :=
        binaryEntropy_mono (by positivity) (by
          rw [div_le_iff₀ hm_r]
          have : 25 * ((m / 25 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.mul_div_le m 25
          linarith) (by norm_num)
      calc ((∑ i ∈ Finset.range (m / 25 + 1), m.choose i : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ ((m : ℝ) * binaryEntropy (((m / 25 : ℕ) : ℝ) / m)) := hgv
        _ ≤ (2 : ℝ) ^ ((m : ℝ) * binaryEntropy (1 / 25)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hmono hm_r.le)
        _ = (2 : ℝ) ^ (binaryEntropy (1 / 25) * m) := by ring_nf
    have hbound_r : ((finCubeSumset Supp).card : ℝ) ≤
        (Cperp.card : ℝ) * ((hammingBall m (m / 25)).card : ℝ) := by
      exact_mod_cast hbound
    have hball_pos : (0 : ℝ) < ((hammingBall m (m / 25)).card : ℝ) := by
      have : (0 : Cube m) ∈ hammingBall m (m / 25) := by
        simp [hammingBall, (hammingWeight_eq_zero_iff 0).mpr rfl]
      exact_mod_cast Finset.card_pos.mpr ⟨0, this⟩
    calc ((finCubeSumset Supp).card : ℝ)
        ≤ (Cperp.card : ℝ) * ((hammingBall m (m / 25)).card : ℝ) := hbound_r
      _ ≤ (Cperp.card : ℝ) * (2 : ℝ) ^ (binaryEntropy (1 / 25) * m) :=
          mul_le_mul_of_nonneg_left hball_bd (Nat.cast_nonneg _)
      _ < (2 * (2 : ℝ) ^ (binaryEntropy (1 / 25) * m)) * (2 : ℝ) ^ (binaryEntropy (1 / 25) * m) :=
          mul_lt_mul_of_pos_right hC_lt (by positivity)
      _ = 2 * (2 : ℝ) ^ (2 * binaryEntropy (1 / 25) * m) := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num)]
          congr 2; ring
  · have hbound := card_finCubeSumset_le hCadd hC0 (rBound := m / 25) noiseSupp
      (fun i y hy => by
        rw [Finset.mem_image] at hy
        obtain ⟨noise, _, rfl⟩ := hy
        exact (hammingWeight_noiseVec_le noise).trans (le_trans (Finset.single_le_sum
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hrSum))
      (fun y hy => by
        have hsum_wt : hammingWeight (∑ i : Fin t, y i) ≤ ∑ i : Fin t, hammingWeight (y i) := by
          have hsub : ∀ S : Finset (Fin t),
              hammingWeight (∑ i ∈ S, y i) ≤ ∑ i ∈ S, hammingWeight (y i) := by
            intro S
            induction S using Finset.induction with
            | empty => simp [(hammingWeight_eq_zero_iff 0).mpr rfl]
            | @insert x s hx ih =>
              rw [Finset.sum_insert hx, Finset.sum_insert hx]
              exact (hammingWeight_add_le _ _).trans (Nat.add_le_add_left ih _)
          exact hsub Finset.univ
        have hpt : ∀ i : Fin t, hammingWeight (y i) ≤ r i := fun i => by
          obtain ⟨noise, _, heq⟩ := Finset.mem_image.mp (hy i)
          exact heq ▸ hammingWeight_noiseVec_le noise
        exact hsum_wt.trans ((Finset.sum_le_sum fun i _ => hpt i).trans hrSum))
    have hm_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
    have hC_r : (Cperp.card : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (binaryEntropy (1 / 25) * m) : ℝ) := by
      simpa only [Real.rpow_natCast] using (show (Cperp.card : ℝ) ≤ (2 : ℝ) ^ Nat.ceil (binaryEntropy (1 / 25) * m) by
        exact_mod_cast hCcard)
    have hceil_lt : (Nat.ceil (binaryEntropy (1 / 25) * m) : ℝ) <
        binaryEntropy (1 / 25) * m + 1 := Nat.ceil_lt_add_one (mul_nonneg (binaryEntropy_nonneg _) hm_r.le)
    have hball_bd : ((hammingBall m (m / 25)).card : ℝ) ≤ (2 : ℝ) ^ (binaryEntropy (1 / 25) * m) := by
      rw [card_hammingBall_eq]
      have hk2 : 2 * (m / 25) ≤ m := by omega
      have hgv := sum_choose_le_two_pow_binaryEntropy hm_pos hk2
      have hmono : binaryEntropy (((m / 25 : ℕ) : ℝ) / m) ≤ binaryEntropy (1 / 25) :=
        binaryEntropy_mono (by positivity) (by
          rw [div_le_iff₀ hm_r]
          have : 25 * ((m / 25 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.mul_div_le m 25
          linarith) (by norm_num)
      calc ((∑ i ∈ Finset.range (m / 25 + 1), m.choose i : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ ((m : ℝ) * binaryEntropy (((m / 25 : ℕ) : ℝ) / m)) := hgv
        _ ≤ (2 : ℝ) ^ ((m : ℝ) * binaryEntropy (1 / 25)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hmono hm_r.le)
        _ = (2 : ℝ) ^ (binaryEntropy (1 / 25) * m) := by ring_nf
    have hexp_lt : 2 * binaryEntropy (1 / 25) * m + 1 < (m : ℝ) / 2 + 1 := by
      have hH4 := binaryEntropy_one_25th_lt_quarter
      nlinarith
    have hbound_r : ((finCubeSumset Supp).card : ℝ) ≤
        (Cperp.card : ℝ) * ((hammingBall m (m / 25)).card : ℝ) := by
      exact_mod_cast hbound
    calc ((finCubeSumset Supp).card : ℝ)
        ≤ (Cperp.card : ℝ) * ((hammingBall m (m / 25)).card : ℝ) := hbound_r
      _ ≤ (2 : ℝ) ^ (Nat.ceil (binaryEntropy (1 / 25) * m) : ℝ) * (2 : ℝ) ^ (binaryEntropy (1 / 25) * m) :=
          mul_le_mul hC_r hball_bd (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ ((Nat.ceil (binaryEntropy (1 / 25) * m) : ℝ) + binaryEntropy (1 / 25) * m) :=
          (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ < (2 : ℝ) ^ ((m : ℝ) / 2 + 1) := by
          exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring

/-- Sufficient `m / 625` condition from `Lemma 4.2` implies the `m / 25` noise-budget bound. -/
theorem noise_budget_of_log_lt_625 {m t : ℕ} {eps : Fin t → ℝ}
    (h625 : (∑ i : Fin t, (Nat.ceil (Real.log (1 / eps i)) : ℝ)) < (m : ℝ) / 625) :
    (∑ i : Fin t, Nat.ceil (25 * Real.log (1 / eps i))) ≤ m / 25 := by
  have h1 : (∑ i : Fin t, (Nat.ceil (25 * Real.log (1 / eps i)) : ℝ)) ≤
      25 * ∑ i : Fin t, (Nat.ceil (Real.log (1 / eps i)) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact_mod_cast ceil_25_mul_le (Real.log (1 / eps i))
  have hlt : ((∑ i : Fin t, Nat.ceil (25 * Real.log (1 / eps i)) : ℕ) : ℝ) < (m : ℝ) / 25 := by
    push_cast at h1 ⊢
    linarith
  have hlt2 : 25 * (∑ i : Fin t, Nat.ceil (25 * Real.log (1 / eps i))) < m := by
    have : ((25 * ∑ i : Fin t, Nat.ceil (25 * Real.log (1 / eps i)) : ℕ) : ℝ) < (m : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  omega

/-- **`[F-HOZALV25-3]` `Lemma 4.2` (`L1192`) Arithmetic & `Λ = 1` Witness:**
shows `⌈H(1/25) m⌉ + H(1/25) m < 2 H(1/25) m + 1 < m/2 + 1` (not `< 2 H(1/25) m` for `H(1/25) m ∉ ℤ`),
and verifies `Nat.ceil (25 * Real.log (1 / 1)) = 0` for `Λ = 1`. -/
theorem hozalv25_f3_l1192_and_lambda1_witness :
    Nat.ceil (25 * Real.log (1 / (1 : ℝ))) = 0 ∧
    (∀ m : ℕ, 1 ≤ m →
      (Nat.ceil (binaryEntropy (1 / 25) * m) : ℝ) + binaryEntropy (1 / 25) * m <
        2 * binaryEntropy (1 / 25) * m + 1 ∧
      2 * binaryEntropy (1 / 25) * m + 1 < (m : ℝ) / 2 + 1) := by
  refine ⟨by simp, fun m hm => ⟨?_, ?_⟩⟩
  · have hm0 : (0 : ℝ) ≤ binaryEntropy (1 / 25) * m :=
      mul_nonneg (binaryEntropy_nonneg _) (Nat.cast_nonneg m)
    linarith [Nat.ceil_lt_add_one hm0]
  · have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hH := binaryEntropy_one_25th_lt_quarter
    nlinarith

/-- **`Remark 4.3` Support Lower Bound (`[AGHP92]`):**
every `ε`-biased distribution `SB : L → Cube m` with `ε < 1` must have at least `m` distinct
strings in its support (`|Supp| ≥ m`), so the naive product bound `∏_{i < t} |Supp(D_i)|` exceeds
`2 ^ m` once `m ^ t ≥ 2 ^ m`. -/
theorem hozaLv25_remark4_3_support_ge {m : ℕ} {L : Type} [Fintype L] [Nonempty L]
    (SB : L → Cube m) (Supp : Finset (Cube m)) (hSupp : ∀ l, SB l ∈ Supp)
    {ε : ℝ} (hε : ε < 1) (hbias : ∀ a : Cube m, a ≠ 0 → |bias SB a| ≤ ε) :
    m ≤ Supp.card := by
  by_contra hlt
  push Not at hlt
  let proj : Cube m → ({ s : Cube m // s ∈ Supp } → ZMod 2) := fun a s => dot a s.1
  have hcard : Fintype.card ({ s : Cube m // s ∈ Supp } → ZMod 2) < Fintype.card (Cube m) := by
    rw [Fintype.card_fun, Fintype.card_coe Supp, show Fintype.card (ZMod 2) = 2 by decide, card_cube]
    exact Nat.pow_lt_pow_right (by norm_num) hlt
  obtain ⟨a₁, a₂, hne, hproj⟩ := Fintype.exists_ne_map_eq_of_card_lt proj hcard
  let a := a₁ + a₂
  have ha0 : a ≠ 0 := fun h => hne ((cube_add_eq_zero_iff a₁ a₂).mp h)
  have hdot0 : ∀ l : L, dot a (SB l) = 0 := by
    intro l
    have heq := congrFun hproj ⟨SB l, hSupp l⟩
    dsimp only [proj] at heq
    have hadd : dot (a₁ + a₂) (SB l) = dot a₁ (SB l) + dot a₂ (SB l) := by
      rw [dot_comm, dot_add_right, dot_comm (SB l) a₁, dot_comm (SB l) a₂]
    change dot (a₁ + a₂) (SB l) = 0
    rw [hadd, heq]
    rcases zmod2_cases (dot a₂ (SB l)) with h | h <;> rw [h] <;> decide
  have hbias1 : bias SB a = 1 := by
    unfold bias
    have hfun : (fun l : L => chi a (SB l)) = fun _ => 1 := funext fun l => by
      unfold chi; rw [hdot0 l, sgn_zero]
    rw [hfun]
    exact avg_const 1
  have hbd := hbias a ha0
  rw [hbias1, abs_one] at hbd
  linarith

end LeeViolaSmallSumset

/-! ## Section 3: `Proposition 2.7`, `Lemma 4.4`, and Unconditional `Theorem 1.8 / 4.5` -/

section Width3Barrier

/-- **`Proposition 2.7` (`Hoza–Lv '25`, wrapping `HPV24 Proposition 2.6`):**
every undirected regular `λ`-expander on `V` (`|V| ≥ 2`) with degree `D` satisfies:
1. `D ≥ min(1 / (2 λ²), (|V| + 1) / 2)` for `λ > 0` (`D ≥ |V| ≥ (|V| + 1) / 2` for `λ = 0`);
2. if `λ < 1` then `D ≥ 2`. -/
theorem hozaLv25_prop2_7 {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty L]
    {G : LabelledGraph V L} {lam : ℝ} (hG : IsUndirectedSpectral G lam) (hV : 2 ≤ Fintype.card V) :
    (0 < lam → min (1 / (2 * lam ^ 2)) (((Fintype.card V : ℝ) + 1) / 2) ≤ (Fintype.card L : ℝ)) ∧
    (lam = 0 → ((Fintype.card V : ℝ) + 1) / 2 ≤ (Fintype.card L : ℝ)) ∧
    (lam < 1 → 2 ≤ Fintype.card L) := by
  refine ⟨fun hl => prop2_6_deg_lower_bound hG.2 hV hl, fun hz => ?_,
    fun hl1 => prop2_6_deg_ge_two_of_lam_lt_one hG.2 hV hl1⟩
  have hsq := prop2_6_sq_lower_bound hG.2 hV
  rw [hz] at hsq
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq
  have hLpos : (0 : ℝ) < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos
  have hVm1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
    linarith
  rw [div_le_iff₀ (mul_pos hLpos hVm1)] at hsq
  have hle : (Fintype.card V : ℝ) ≤ (Fintype.card L : ℝ) := by linarith
  have hV1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  linarith

private theorem sum_word_fin2_helper : True := trivial

/-- Convert `Fin 2` into `ZMod 2`. -/
def fin2ToZMod2 (a : Fin 2) : ZMod 2 := (a.1 : ZMod 2)

/-- Convert `ZMod 2` into `Fin 2`. -/
def zmod2ToFin2 (a : ZMod 2) : Fin 2 := ⟨a.val, ZMod.val_lt a⟩

/-- Equivalence `(Fin m → Fin 2) ≃ Cube m` preserving componentwise addition/XOR. -/
def cubeEquivFin2 (m : ℕ) : (Fin m → Fin 2) ≃ Cube m where
  toFun x i := fin2ToZMod2 (x i)
  invFun u i := zmod2ToFin2 (u i)
  left_inv x := by
    funext i
    have h2 : ∀ a : Fin 2, zmod2ToFin2 (fin2ToZMod2 a) = a := by decide
    exact h2 (x i)
  right_inv u := by
    funext i
    dsimp only [fin2ToZMod2, zmod2ToFin2]
    rcases zmod2_cases (u i) with h | h <;> rw [h] <;> decide

/-- `fin2ToZMod2` maps `xorFin2` to addition in `ZMod 2`. -/
theorem fin2ToZMod2_xorFin2 (a b : Fin 2) :
    fin2ToZMod2 (xorFin2 a b) = fin2ToZMod2 a + fin2ToZMod2 b := by
  fin_cases a <;> fin_cases b <;> decide

/-- `wordPrefix` commutes with `wordXor`. -/
theorem wordPrefix_wordXor {m : ℕ} :
    ∀ {r : ℕ} (hm : m ≤ 2 ^ r) (x y : Word (Fin 2) r) (j : Fin m),
      wordPrefix hm (wordXor x y) j = xorFin2 (wordPrefix hm x j) (wordPrefix hm y j)
  | 0, hm, x, y, j => by rfl
  | r + 1, hm, x, y, j => by
    obtain ⟨x₁, x₂⟩ := (x : Word (Fin 2) r × Word (Fin 2) r)
    obtain ⟨y₁, y₂⟩ := (y : Word (Fin 2) r × Word (Fin 2) r)
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ', two_mul]
    by_cases hj : j.1 < 2 ^ r
    · have h1 : wordPrefix hm (wordXor ((x₁, x₂) : Word (Fin 2) (r + 1)) (y₁, y₂)) j =
          wordIdx (wordXor x₁ y₁) ⟨j.1, hj⟩ := by
        simp [wordPrefix, wordIdx, wordXor, hj]
      have h2 : wordPrefix hm ((x₁, x₂) : Word (Fin 2) (r + 1)) j = wordIdx x₁ ⟨j.1, hj⟩ := by
        simp [wordPrefix, wordIdx, hj]
      have h3 : wordPrefix hm ((y₁, y₂) : Word (Fin 2) (r + 1)) j = wordIdx y₁ ⟨j.1, hj⟩ := by
        simp [wordPrefix, wordIdx, hj]
      rw [h1, h2, h3]
      have jlt := wordPrefix_wordXor (r := r) (le_rfl) x₁ y₁ ⟨j.1, hj⟩
      exact jlt
    · have hj2 : j.1 - 2 ^ r < 2 ^ r := by have := j.2; omega
      have h1 : wordPrefix hm (wordXor ((x₁, x₂) : Word (Fin 2) (r + 1)) (y₁, y₂)) j =
          wordIdx (wordXor x₂ y₂) ⟨j.1 - 2 ^ r, hj2⟩ := by
        simp [wordPrefix, wordIdx, wordXor, hj]
      have h2 : wordPrefix hm ((x₁, x₂) : Word (Fin 2) (r + 1)) j =
          wordIdx x₂ ⟨j.1 - 2 ^ r, hj2⟩ := by
        simp [wordPrefix, wordIdx, hj]
      have h3 : wordPrefix hm ((y₁, y₂) : Word (Fin 2) (r + 1)) j =
          wordIdx y₂ ⟨j.1 - 2 ^ r, hj2⟩ := by
        simp [wordPrefix, wordIdx, hj]
      rw [h1, h2, h3]
      exact wordPrefix_wordXor (r := r) (le_rfl) x₂ y₂ ⟨j.1 - 2 ^ r, hj2⟩

/-- Every bit of `wordZero r` is `0 : Fin 2`. -/
theorem wordIdx_wordZero : ∀ (r : ℕ) (j : Fin (2 ^ r)), wordIdx (wordZero r) j = ⟨0, by decide⟩
  | 0, _ => rfl
  | r + 1, j => by
    change wordIdx (k := r + 1) ((wordZero r, wordZero r) : Word (Fin 2) r × Word (Fin 2) r) j = _
    by_cases hj : j.1 < 2 ^ r
    · simp only [wordIdx, hj, ↓reduceDIte]
      exact wordIdx_wordZero r ⟨j.1, hj⟩
    · simp only [wordIdx, hj, ↓reduceDIte]
      have hjlt := j.2
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ', two_mul]
      exact wordIdx_wordZero r ⟨j.1 - 2 ^ r, by omega⟩

/-- `cubeEquivFin2 m ∘ wordPrefix hm` maps `finXorWord` to the finite sum in `Cube m`. -/
theorem cubeEquiv_wordPrefix_finXorWord {m r : ℕ} (hm : m ≤ 2 ^ r) :
    ∀ {t : ℕ} (x : Fin t → Word (Fin 2) r),
      cubeEquivFin2 m (wordPrefix hm (finXorWord x)) =
        ∑ i : Fin t, cubeEquivFin2 m (wordPrefix hm (x i))
  | 0, _ => by
    funext j
    simp only [cubeEquivFin2, finXorWord, Equiv.coe_fn_mk, Finset.univ_eq_empty,
      Finset.sum_empty, Pi.zero_apply, wordPrefix, fin2ToZMod2]
    rw [wordIdx_wordZero r ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩]
    simp
  | t + 1, x => by
    simp only [finXorWord, Fin.sum_univ_castSucc]
    rw [← cubeEquiv_wordPrefix_finXorWord hm (fun i => x i.castSucc)]
    funext j
    simp only [cubeEquivFin2, Equiv.coe_fn_mk, Pi.add_apply]
    rw [wordPrefix_wordXor, fin2ToZMod2_xorFin2]

/-- Card recursion extending a prefix degree sequence `baseDeg : Fin (r.1 + 1) → ℕ` with complete
graphs above `r.1`. -/
def extendCard (ℓ : ℕ) (r : Fin ℓ) (baseDeg : Fin (r.1 + 1) → ℕ) : ℕ → ℕ
  | 0 => 2
  | k + 1 => extendCard ℓ r baseDeg k *
      (if hk : k ≤ r.1 then baseDeg ⟨k, Nat.lt_succ_of_le hk⟩ else extendCard ℓ r baseDeg k)

/-- `extendCard` is strictly positive everywhere whenever `baseDeg` is positive. -/
theorem extendCard_pos {ℓ : ℕ} (r : Fin ℓ) {baseDeg : Fin (r.1 + 1) → ℕ}
    (hpos : ∀ j, 0 < baseDeg j) : ∀ k : ℕ, 0 < extendCard ℓ r baseDeg k
  | 0 => by norm_num [extendCard]
  | k + 1 => by
    dsimp only [extendCard]
    split_ifs
    · exact Nat.mul_pos (extendCard_pos r hpos k) (hpos _)
    · exact Nat.mul_pos (extendCard_pos r hpos k) (extendCard_pos r hpos k)

/-- Full `Fin ℓ → ℕ` degree sequence extending `baseDeg : Fin (r.1 + 1) → ℕ`. -/
def extendDeg (ℓ : ℕ) (r : Fin ℓ) (baseDeg : Fin (r.1 + 1) → ℕ) (j : Fin ℓ) : ℕ :=
  if hj : j.1 ≤ r.1 then baseDeg ⟨j.1, Nat.lt_succ_of_le hj⟩ else extendCard ℓ r baseDeg j.1

/-- `extendDeg` is strictly positive everywhere. -/
theorem extendDeg_pos {ℓ : ℕ} (r : Fin ℓ) {baseDeg : Fin (r.1 + 1) → ℕ}
    (hpos : ∀ j, 0 < baseDeg j) (j : Fin ℓ) : 0 < extendDeg ℓ r baseDeg j := by
  dsimp only [extendDeg]
  split_ifs
  · exact hpos _
  · exact extendCard_pos r hpos _

/-- Seed cardinality at level `k ≤ ℓ` for `extendDeg` equals `extendCard`. -/
theorem seedCard_extendDeg {ℓ : ℕ} (r : Fin ℓ) (baseDeg : Fin (r.1 + 1) → ℕ) :
    ∀ k : ℕ, k ≤ ℓ →
      Fintype.card (Seed (Fin 2) (extLab ℓ (extendDeg ℓ r baseDeg)) k) =
        extendCard ℓ r baseDeg k
  | 0, _ => by simp [Seed.card_zero, extendCard]
  | k + 1, hk => by
    rw [Seed.card_succ, seedCard_extendDeg r baseDeg k (by omega),
      card_extLab_of_lt _ ⟨k, hk⟩]
    dsimp only [extendDeg, extendCard]

/-- Assemble an `INWGraphTower 2 ℓ` from prefix graphs `< r.1`, level-`r.1` graph `Gr`, and complete
graphs above `r.1` (avoiding casts at `j = r`). -/
noncomputable def extendTowerAtR {ℓ : ℕ} (r : Fin ℓ) (baseDeg : Fin (r.1 + 1) → ℕ)
    (hpos : ∀ j, 0 < baseDeg j)
    (Glt : ∀ j : Fin r.1,
      LabelledGraph (Seed (Fin 2) (extLab ℓ (extendDeg ℓ r baseDeg)) j.1)
        (Fin (baseDeg ⟨j.1, by omega⟩)))
    (Gr : LabelledGraph (Seed (Fin 2) (extLab ℓ (extendDeg ℓ r baseDeg)) r.1)
      (Fin (baseDeg ⟨r.1, Nat.lt_succ_self r.1⟩))) :
    INWGraphTower 2 ℓ where
  deg := extendDeg ℓ r baseDeg
  deg_pos := extendDeg_pos r hpos
  graph j :=
    if hjlt : j.1 < r.1 then
      have hdeg : extendDeg ℓ r baseDeg j = baseDeg ⟨j.1, by omega⟩ := by
        simp [extendDeg, hjlt.le]
      relabelEdges (Glt ⟨j.1, hjlt⟩) (finCongr hdeg)
    else if hjeq : j.1 = r.1 then
      have heqr : r = j := Fin.ext hjeq.symm
      have hdeg : extendDeg ℓ r baseDeg j = baseDeg ⟨r.1, Nat.lt_succ_self r.1⟩ := by
        simp [extendDeg, hjeq]
      relabelEdges (heqr ▸ Gr) (finCongr hdeg)
    else
      have hdeg : extendDeg ℓ r baseDeg j =
          Fintype.card (Seed (Fin 2) (extLab ℓ (extendDeg ℓ r baseDeg)) j.1) := by
        rw [seedCard_extendDeg r baseDeg j.1 j.2.le]
        simp only [extendDeg, show ¬ j.1 ≤ r.1 by omega, ↓reduceDIte]
      relabelEdges (completeGraph _) (finCongr hdeg)

/-- Prefix equivalence between truncated `t2TruncTower` seeds and `T` seeds for `k ≤ r.1 + 1`. -/
def t2SeedEqv {ℓ : ℕ} (r : Fin ℓ) (T : INWGraphTower 2 ℓ) :
    (k : ℕ) → k ≤ r.1 + 1 →
      Seed (Fin 2) (extLab ℓ (extendDeg ℓ r fun j => T.deg ⟨j.1, by have := j.2; omega⟩)) k ≃
        Seed (Fin 2) (extLab ℓ T.deg) k
  | 0, _ => Equiv.refl _
  | k + 1, hk =>
    have hkr : k ≤ r.1 := by omega
    have hdeg_eq : extendDeg ℓ r (fun j => T.deg ⟨j.1, by have := j.2; omega⟩) ⟨k, by omega⟩ =
        T.deg ⟨k, by omega⟩ := by
      simp [extendDeg, hkr]
    Equiv.prodCongr (t2SeedEqv r T k (by omega))
      ((extLabEquiv _ ⟨k, by omega⟩).trans
        ((finCongr hdeg_eq).trans (extLabEquiv T.deg ⟨k, by omega⟩).symm))

/-- Prefix-agreeing `T₂` tower completion: agrees with `T` on levels `≤ r.1` and uses complete
graphs above `r.1`. -/
noncomputable def t2TruncTower {ℓ : ℕ} (r : Fin ℓ) (T : INWGraphTower 2 ℓ) : INWGraphTower 2 ℓ :=
  let baseDeg : Fin (r.1 + 1) → ℕ := fun j => T.deg ⟨j.1, by have := j.2; omega⟩
  extendTowerAtR r baseDeg (fun j => T.deg_pos _)
    (fun j => (T.graph ⟨j.1, by omega⟩).transport (t2SeedEqv r T j.1 (by omega)).symm)
    ((T.graph r).transport (t2SeedEqv r T r.1 (by omega)).symm)

private theorem t2SeedEqv_snd_eq {ℓ : ℕ} (r : Fin ℓ) (T : INWGraphTower 2 ℓ)
    (k : ℕ) (hk : k + 1 ≤ r.1 + 1) (hkℓ : k < ℓ)
    (z₁ : Seed (Fin 2) (extLab ℓ (extendDeg ℓ r fun j => T.deg ⟨j.1, by have := j.2; omega⟩)) k)
    (e : extLab ℓ (extendDeg ℓ r fun j => T.deg ⟨j.1, by have := j.2; omega⟩) k)
    (hdeg : extendDeg ℓ r (fun j => T.deg ⟨j.1, by have := j.2; omega⟩) ⟨k, hkℓ⟩ =
      T.deg ⟨k, hkℓ⟩) :
    extLabEquiv T.deg ⟨k, hkℓ⟩
      ((t2SeedEqv r T (k + 1) hk (z₁, e) :
        Seed (Fin 2) (extLab ℓ T.deg) k × extLab ℓ T.deg k).2) =
      finCongr hdeg (extLabEquiv (extendDeg ℓ r fun j => T.deg ⟨j.1, by have := j.2; omega⟩)
        ⟨k, hkℓ⟩ e) := by
  have hsnd : (t2SeedEqv r T (k + 1) hk (z₁, e) :
      Seed (Fin 2) (extLab ℓ T.deg) k × extLab ℓ T.deg k).2 =
      (extLabEquiv T.deg ⟨k, hkℓ⟩).symm
        (finCongr hdeg (extLabEquiv (extendDeg ℓ r fun j => T.deg ⟨j.1, by have := j.2; omega⟩)
          ⟨k, hkℓ⟩ e)) := rfl
  rw [hsnd, Equiv.apply_symm_apply]

/-- Exact prefix output equality `(t2TruncTower r T).genAt k = T.genAt k ∘ t2SeedEqv` for
`k ≤ r.1 + 1`. -/
theorem t2TruncTower_genAt_eq {ℓ : ℕ} (r : Fin ℓ) (T : INWGraphTower 2 ℓ) :
    ∀ (k : ℕ) (hk : k ≤ r.1 + 1) (hkℓ : k ≤ ℓ)
      (z : Seed (Fin 2) (extLab ℓ (t2TruncTower r T).deg) k),
      (t2TruncTower r T).genAt k hkℓ z = T.genAt k hkℓ (t2SeedEqv r T k hk z)
  | 0, _, _, z => rfl
  | k + 1, hk, hkℓ, z => by
    obtain ⟨z₁, e⟩ := (z : Seed (Fin 2) (extLab ℓ (t2TruncTower r T).deg) k ×
      extLab ℓ (t2TruncTower r T).deg k)
    have hkr : k ≤ r.1 := by omega
    have hk_lt_ell : k < ℓ := by omega
    have hk_le_succ : k ≤ r.1 + 1 := Nat.le_succ_of_le hkr
    have hnbr : t2SeedEqv r T k hk_le_succ
        (((t2TruncTower r T).graph ⟨k, hk_lt_ell⟩).nbr z₁
          (extLabEquiv (t2TruncTower r T).deg ⟨k, hk_lt_ell⟩ e)) =
        (T.graph ⟨k, hk_lt_ell⟩).nbr (t2SeedEqv r T k hk_le_succ z₁)
          (extLabEquiv T.deg ⟨k, hk_lt_ell⟩
            ((t2SeedEqv r T (k + 1) hk (z₁, e) :
              Seed (Fin 2) (extLab ℓ T.deg) k × extLab ℓ T.deg k).2)) := by
      have hdeg_rT : (t2TruncTower r T).deg ⟨k, hk_lt_ell⟩ = T.deg ⟨k, hk_lt_ell⟩ := by
        simp [t2TruncTower, extendTowerAtR, extendDeg, hkr]
      rw [t2SeedEqv_snd_eq r T k hk hk_lt_ell z₁ e hdeg_rT]
      clear hk
      dsimp only [t2TruncTower, extendTowerAtR]
      by_cases hlt : k < r.1
      · simp only [hlt, ↓reduceDIte, relabelEdges, LabelledGraph.transport,
          Equiv.apply_symm_apply, finCongr_apply]
        rfl
      · have heqr : r = ⟨k, hk_lt_ell⟩ := Fin.ext (Nat.le_antisymm (Nat.not_lt.mp hlt) hkr)
        subst heqr
        simp only [lt_irrefl, ↓reduceDIte, relabelEdges, LabelledGraph.transport,
          Equiv.apply_symm_apply, finCongr_apply]
        rfl
    have h1 := t2TruncTower_genAt_eq r T k hk_le_succ hk_lt_ell.le z₁
    have h2 := (t2TruncTower_genAt_eq r T k hk_le_succ hk_lt_ell.le
      (((t2TruncTower r T).graph ⟨k, hk_lt_ell⟩).nbr z₁
        (extLabEquiv (t2TruncTower r T).deg ⟨k, hk_lt_ell⟩ e))).trans
      (congrArg (T.genAt k hk_lt_ell.le) hnbr)
    exact Prod.ext h1 h2

/-- Spectral constraint transfer for `t2TruncTower`. -/
theorem t2TruncTower_sat {ℓ : ℕ} (r : Fin ℓ) {T : INWGraphTower 2 ℓ} {Λ : Fin ℓ → ℝ}
    (hT : SatisfiesConstraint T Λ) : SatisfiesConstraint (t2TruncTower r T) Λ := by
  intro j
  dsimp only [t2TruncTower, extendTowerAtR]
  by_cases hjlt : j.1 < r.1
  · simp only [hjlt, ↓reduceDIte]
    exact ((hT ⟨j.1, by omega⟩).transport _).relabelEdges _
  · by_cases hjeq : j.1 = r.1
    · have heqr : r = j := Fin.ext hjeq.symm
      subst heqr
      simp only [lt_irrefl, ↓reduceDIte]
      exact ((hT r).transport _).relabelEdges _
    · simp only [hjlt, hjeq, ↓reduceDIte]
      have : Nonempty (Seed (Fin 2) (extLab ℓ (extendDeg ℓ r fun j => T.deg ⟨j.1, by omega⟩)) j.1) :=
        @Seed.instNonempty (Fin 2) _ inferInstance
          (extLabNonempty (extendDeg_pos r fun j => T.deg_pos _)) j.1
      exact ((completeGraph_isUndirectedSpectral _).relabelEdges _).mono (hT j).2.1

/-- Level-`j` base degree for `T₁` rows: `2 ^ (2 ^ j)` for `j < r.1`, and `Lcard * 2 ^ (2 ^ r.1 - m)`
at `j = r.1`. -/
def t1BaseDeg {ℓ : ℕ} (Lcard m : ℕ) (r : Fin ℓ) (j : Fin (r.1 + 1)) : ℕ :=
  if j.1 < r.1 then 2 ^ (2 ^ j.1) else Lcard * 2 ^ (2 ^ r.1 - m)

/-- At levels `k ≤ r.1`, `extendCard` on `t1BaseDeg` equals `2 ^ (2 ^ k)`. -/
theorem extendCard_t1BaseDeg {ℓ : ℕ} (Lcard m : ℕ) (r : Fin ℓ) :
    ∀ k : ℕ, k ≤ r.1 → extendCard ℓ r (t1BaseDeg Lcard m r) k = 2 ^ (2 ^ k)
  | 0, _ => by simp [extendCard]
  | k + 1, hk => by
    have hkr : k < r.1 := by omega
    rw [extendCard, extendCard_t1BaseDeg Lcard m r k hkr.le]
    simp only [hkr.le, ↓reduceDIte, t1BaseDeg, hkr, ↓reduceIte]
    rw [← pow_add, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by rw [pow_succ', two_mul]]

/-- Prefix complete graph on `Seed ... j.1` for `j : Fin r.1`. -/
noncomputable def t1PrefixCompleteGraph {ℓ : ℕ} (Lcard m : ℕ) (r : Fin ℓ)
    (j : Fin r.1) :
    LabelledGraph (Seed (Fin 2) (extLab ℓ (extendDeg ℓ r (t1BaseDeg Lcard m r))) j.1)
      (Fin (t1BaseDeg Lcard m r ⟨j.1, by omega⟩)) :=
  have hcard : t1BaseDeg Lcard m r ⟨j.1, by omega⟩ =
      Fintype.card (Seed (Fin 2) (extLab ℓ (extendDeg ℓ r (t1BaseDeg Lcard m r))) j.1) := by
    rw [seedCard_extendDeg r _ j.1 (by omega), extendCard_t1BaseDeg Lcard m r j.1 j.2.le]
    simp only [t1BaseDeg, j.2, ↓reduceIte]
  relabelEdges (completeGraph _) (finCongr hcard)

/-- Prefix generator `genAt` computed purely from prefix graphs `j < r.1` (used to build the
`r`-th graph without circularity). -/
def genAtPrefix {ℓ : ℕ} (r : Fin ℓ) (deg : Fin ℓ → ℕ)
    (Gpref : ∀ j : Fin r.1, LabelledGraph (Seed (Fin 2) (extLab ℓ deg) j.1) (Fin (deg ⟨j.1, by omega⟩))) :
    (k : ℕ) → k ≤ r.1 → Seed (Fin 2) (extLab ℓ deg) k → Word (Fin 2) k
  | 0, _, z => z
  | k + 1, hk, z =>
    let p := (z : Seed (Fin 2) (extLab ℓ deg) k × extLab ℓ deg k)
    ((genAtPrefix r deg Gpref k (by omega) p.1,
      genAtPrefix r deg Gpref k (by omega)
        ((Gpref ⟨k, hk⟩).nbr p.1 (extLabEquiv deg ⟨k, by omega⟩ p.2))) :
      Word (Fin 2) k × Word (Fin 2) k)

/-- `genAtPrefix` agrees with `T.genAt` whenever `T.graph ⟨j.1, _⟩ = Gpref j`. -/
theorem genAtPrefix_eq_genAt {ℓ : ℕ} (r : Fin ℓ) (T : INWGraphTower 2 ℓ)
    (Gpref : ∀ j : Fin r.1, LabelledGraph (Seed (Fin 2) (extLab ℓ T.deg) j.1) (Fin (T.deg ⟨j.1, by omega⟩)))
    (hG : ∀ j : Fin r.1, T.graph ⟨j.1, by omega⟩ = Gpref j) :
    ∀ k : ℕ, ∀ (hk : k ≤ r.1) (z : Seed (Fin 2) (extLab ℓ T.deg) k),
      genAtPrefix r T.deg Gpref k hk z = T.genAt k (hk.trans r.2.le) z
  | 0, _, _ => rfl
  | k + 1, hk, z => by
    obtain ⟨z₁, e⟩ := (z : Seed (Fin 2) (extLab ℓ T.deg) k × extLab ℓ T.deg k)
    change ((genAtPrefix r T.deg Gpref k (by omega) z₁,
      genAtPrefix r T.deg Gpref k (by omega)
        ((Gpref ⟨k, hk⟩).nbr z₁ (extLabEquiv T.deg ⟨k, by omega⟩ e))) : Word (Fin 2) k × Word (Fin 2) k) =
      ((T.genAt k (by omega) z₁,
        T.genAt k (by omega) ((T.graph ⟨k, by omega⟩).nbr z₁ (extLabEquiv T.deg ⟨k, by omega⟩ e))) :
        Word (Fin 2) k × Word (Fin 2) k)
    rw [genAtPrefix_eq_genAt r T Gpref hG k (by omega) z₁, hG ⟨k, hk⟩,
      genAtPrefix_eq_genAt r T Gpref hG k (by omega) _]

/-- `genAtPrefix` is bijective whenever every prefix graph `j < r.1` is a transported complete graph. -/
theorem genAtPrefix_bijective {ℓ : ℕ} (r : Fin ℓ) (deg : Fin ℓ → ℕ)
    (Gpref : ∀ j : Fin r.1, LabelledGraph (Seed (Fin 2) (extLab ℓ deg) j.1) (Fin (deg ⟨j.1, by omega⟩)))
    (hpref : ∀ j : Fin r.1, ∃ e : Fin (deg ⟨j.1, by omega⟩) ≃ Seed (Fin 2) (extLab ℓ deg) j.1,
      ∀ u l, (Gpref j).nbr u l = e l) :
    ∀ k : ℕ, ∀ (hk : k ≤ r.1), Function.Bijective (genAtPrefix r deg Gpref k hk)
  | 0, _ => Function.bijective_id
  | k + 1, hk => by
    have ih := genAtPrefix_bijective r deg Gpref hpref k (by omega)
    obtain ⟨e, he⟩ := hpref ⟨k, hk⟩
    have hcomp : Function.Bijective (fun l : extLab ℓ deg k =>
        genAtPrefix r deg Gpref k (by omega) (e (extLabEquiv deg ⟨k, by omega⟩ l))) :=
      ih.comp (e.bijective.comp (extLabEquiv deg ⟨k, by omega⟩).bijective)
    have hfn : genAtPrefix r deg Gpref (k + 1) hk =
        Prod.map (genAtPrefix r deg Gpref k (by omega))
          (fun l => genAtPrefix r deg Gpref k (by omega) (e (extLabEquiv deg ⟨k, by omega⟩ l))) := by
      funext ⟨z₁, l⟩
      change ((genAtPrefix r deg Gpref k (by omega) z₁,
        genAtPrefix r deg Gpref k (by omega)
          ((Gpref ⟨k, hk⟩).nbr z₁ (extLabEquiv deg ⟨k, by omega⟩ l))) : Word (Fin 2) k × Word (Fin 2) k) = _
      rw [he]
      rfl
    rw [hfn]
    exact ih.prodMap hcomp

/-- Canonical level-`r.1` bijection `Seed (Fin 2) ... r.1 ≃ Word (Fin 2) r.1` induced by
`genAtPrefix` over the complete-graph prefix. -/
noncomputable def t1WordEquiv {ℓ m : ℕ} (r : Fin ℓ) (Lcard : ℕ) :
    Seed (Fin 2) (extLab ℓ (extendDeg ℓ r (t1BaseDeg Lcard m r))) r.1 ≃ Word (Fin 2) r.1 :=
  let Glt : ∀ j : Fin r.1,
      LabelledGraph (Seed (Fin 2) (extLab ℓ (extendDeg ℓ r (t1BaseDeg Lcard m r))) j.1)
        (Fin (extendDeg ℓ r (t1BaseDeg Lcard m r) ⟨j.1, by omega⟩)) := fun j =>
    relabelEdges (t1PrefixCompleteGraph Lcard m r j)
      (finCongr (by simp [extendDeg, j.2.le]))
  Equiv.ofBijective (genAtPrefix r (extendDeg ℓ r (t1BaseDeg Lcard m r)) Glt r.1 le_rfl)
    (genAtPrefix_bijective r _ Glt (fun j => by
      have hcard : extendDeg ℓ r (t1BaseDeg Lcard m r) ⟨j.1, by omega⟩ =
          Fintype.card (Seed (Fin 2) (extLab ℓ (extendDeg ℓ r (t1BaseDeg Lcard m r))) j.1) := by
        rw [seedCard_extendDeg r _ j.1 (by omega), extendCard_t1BaseDeg Lcard m r j.1 j.2.le]
        simp [extendDeg, t1BaseDeg, j.2, j.2.le]
      exact ⟨(finCongr hcard).trans (Fintype.equivFin _).symm,
        fun _ _ => rfl⟩) r.1 le_rfl)

/-- Helper graph placed at level `r` in `t1ConstructTower` (`cayley SB ⊗ completeGraph`). -/
noncomputable def t1LevelRGraph {ℓ m : ℕ} (r : Fin ℓ) (hm : m ≤ 2 ^ r.1)
    {L : Type} [Fintype L] [Nonempty L] (SB : L → Cube m) :
    LabelledGraph (Seed (Fin 2) (extLab ℓ (extendDeg ℓ r (t1BaseDeg (Fintype.card L) m r))) r.1)
      (Fin (t1BaseDeg (Fintype.card L) m r ⟨r.1, Nat.lt_succ_self r.1⟩)) :=
  let sufType := Fin (2 ^ r.1 - m) → Fin 2
  have : Nonempty sufType := ⟨fun _ => ⟨0, by decide⟩⟩
  let eSplit : Word (Fin 2) r.1 ≃ Cube m × sufType :=
    (wordPrefixSplit hm).trans (Equiv.prodCongr (cubeEquivFin2 m) (Equiv.refl _))
  let W_word : LabelledGraph (Word (Fin 2) r.1) (L × Fin (Fintype.card sufType)) :=
    (tensorGraph (cayley SB) (completeGraph sufType)).transport eSplit.symm
  have hL_card : Fintype.card (Fin (t1BaseDeg (Fintype.card L) m r ⟨r.1, Nat.lt_succ_self r.1⟩)) =
      Fintype.card (L × Fin (Fintype.card sufType)) := by
    simp [t1BaseDeg, sufType, Fintype.card_prod]
  let eL : Fin (t1BaseDeg (Fintype.card L) m r ⟨r.1, Nat.lt_succ_self r.1⟩) ≃
      L × Fin (Fintype.card sufType) :=
    Fintype.equivOfCardEq hL_card
  relabelEdges (W_word.transport (t1WordEquiv r (Fintype.card L)).symm) eL

/-- Full `T₁` tower at level `r`: complete graphs below `r`, `t1LevelRGraph` at `r`, complete
graphs above `r`. -/
noncomputable def t1ConstructTower {ℓ m : ℕ} (r : Fin ℓ) (hm : m ≤ 2 ^ r.1)
    {L : Type} [Fintype L] [Nonempty L] (SB : L → Cube m) : INWGraphTower 2 ℓ :=
  have hL : 0 < Fintype.card L := Fintype.card_pos
  have hpos : ∀ j, 0 < t1BaseDeg (Fintype.card L) m r j := fun j => by
    dsimp only [t1BaseDeg]
    split_ifs
    · exact Nat.two_pow_pos _
    · exact Nat.mul_pos hL (Nat.two_pow_pos _)
  extendTowerAtR r (t1BaseDeg (Fintype.card L) m r) hpos
    (fun j => t1PrefixCompleteGraph (Fintype.card L) m r j)
    (t1LevelRGraph r hm SB)

/-- Spectral constraint verification for `t1ConstructTower` whenever `SB` is `Λ r`-biased. -/
theorem t1ConstructTower_sat {ℓ m : ℕ} (r : Fin ℓ) (hm : m ≤ 2 ^ r.1)
    {L : Type} [Fintype L] [Nonempty L] (SB : L → Cube m)
    {Λ : Fin ℓ → ℝ} (hΛ0 : ∀ j, 0 ≤ Λ j)
    (hbias : ∀ a : Cube m, a ≠ 0 → |bias SB a| ≤ Λ r) :
    SatisfiesConstraint (t1ConstructTower r hm SB) Λ := by
  have hpos : ∀ j, 0 < t1BaseDeg (Fintype.card L) m r j := fun j => by
    dsimp only [t1BaseDeg]
    split_ifs
    · exact Nat.two_pow_pos _
    · exact Nat.mul_pos Fintype.card_pos (Nat.two_pow_pos _)
  intro j
  dsimp only [t1ConstructTower, extendTowerAtR]
  have : Nonempty (Seed (Fin 2) (extLab ℓ (extendDeg ℓ r (t1BaseDeg (Fintype.card L) m r))) j.1) :=
    @Seed.instNonempty (Fin 2) _ inferInstance (extLabNonempty (extendDeg_pos r hpos)) j.1
  by_cases hjlt : j.1 < r.1
  · simp only [hjlt, ↓reduceDIte]
    exact (((completeGraph_isUndirectedSpectral _).relabelEdges _).relabelEdges _).mono (hΛ0 j)
  · by_cases hjeq : j.1 = r.1
    · have heqr : r = j := Fin.ext hjeq.symm
      subst heqr
      simp only [lt_irrefl, ↓reduceDIte]
      let sufType := Fin (2 ^ r.1 - m) → Fin 2
      have : Nonempty sufType := ⟨fun _ => ⟨0, by decide⟩⟩
      have hcay : IsUndirectedSpectral (cayley SB) (Λ r) :=
        ⟨cayley_isSymmetricWalk SB, cayley_isSpectral SB (hΛ0 r) hbias⟩
      have htens := tensorGraph_isUndirectedSpectral hcay (completeGraph_isUndirectedSpectral sufType)
      rw [max_eq_left (hΛ0 r)] at htens
      exact (((htens.transport _).transport _).relabelEdges _).relabelEdges _
    · simp only [hjlt, hjeq, ↓reduceDIte]
      exact ((completeGraph_isUndirectedSpectral _).relabelEdges _).mono (hΛ0 j)

private theorem t1LevelRGraph_pref_xor_mem {ℓ m : ℕ} (r : Fin ℓ) (hm : m ≤ 2 ^ r.1)
    {L : Type} [Fintype L] [Nonempty L] (SB : L → Cube m) (Supp : Finset (Cube m))
    (hSupp : ∀ l, SB l ∈ Supp)
    (z₁ : Seed (Fin 2) (extLab ℓ (extendDeg ℓ r (t1BaseDeg (Fintype.card L) m r))) r.1)
    (l : Fin (t1BaseDeg (Fintype.card L) m r ⟨r.1, Nat.lt_succ_self r.1⟩)) :
    cubeEquivFin2 m (wordPrefix hm (t1WordEquiv r (Fintype.card L) z₁)) +
      cubeEquivFin2 m (wordPrefix hm (t1WordEquiv r (Fintype.card L)
        ((t1LevelRGraph r hm SB).nbr z₁ l))) ∈ Supp := by
  dsimp only [t1LevelRGraph, relabelEdges, LabelledGraph.transport, Equiv.symm_symm,
    tensorGraph, cayley, completeGraph]
  rw [Equiv.apply_symm_apply]
  let eSplit : Word (Fin 2) r.1 ≃ Cube m × (Fin (2 ^ r.1 - m) → Fin 2) :=
    (wordPrefixSplit hm).trans (Equiv.prodCongr (cubeEquivFin2 m) (Equiv.refl _))
  have h1 : ∀ (a : Cube m) (b : Fin (2 ^ r.1 - m) → Fin 2),
      cubeEquivFin2 m (wordPrefix hm (eSplit.symm (a, b))) = a := by
    intro a b
    have hp : wordPrefix hm (eSplit.symm (a, b)) = (cubeEquivFin2 m).symm a :=
      congrArg Prod.fst ((wordPrefixSplit hm).apply_symm_apply ((cubeEquivFin2 m).symm a, b))
    rw [hp, Equiv.apply_symm_apply]
  have hf : (eSplit (t1WordEquiv r (Fintype.card L) z₁)).1 =
      cubeEquivFin2 m (wordPrefix hm (t1WordEquiv r (Fintype.card L) z₁)) := rfl
  change cubeEquivFin2 m (wordPrefix hm (t1WordEquiv r (Fintype.card L) z₁)) +
      cubeEquivFin2 m (wordPrefix hm (eSplit.symm
        ((eSplit (t1WordEquiv r (Fintype.card L) z₁)).1 + SB _, _))) ∈ Supp
  rw [h1, hf]
  have hcancel : ∀ a b : Cube m, a + (a + b) = b := fun a b => by
    rw [← add_assoc, cube_add_self, zero_add]
  rw [hcancel]
  exact hSupp _

/-- Exact prefix XOR property for `t1ConstructTower`: on level `r.1 + 1`, the XOR of the `m`-bit
prefixes of the two halves always belongs to `Supp` (`SB l`). -/
theorem t1ConstructTower_prefix_xor_mem {ℓ m : ℕ} (r : Fin ℓ) (hm : m ≤ 2 ^ r.1)
    {L : Type} [Fintype L] [Nonempty L] (SB : L → Cube m) (Supp : Finset (Cube m))
    (hSupp : ∀ l, SB l ∈ Supp)
    (z : Seed (Fin 2) (extLab ℓ (t1ConstructTower r hm SB).deg) (r.1 + 1)) :
    cubeEquivFin2 m (wordPrefix hm ((t1ConstructTower r hm SB).genAt (r.1 + 1) r.2 z :
        Word (Fin 2) r.1 × Word (Fin 2) r.1).1) +
      cubeEquivFin2 m (wordPrefix hm ((t1ConstructTower r hm SB).genAt (r.1 + 1) r.2 z :
        Word (Fin 2) r.1 × Word (Fin 2) r.1).2) ∈ Supp := by
  let T := t1ConstructTower r hm SB
  let Glt : ∀ j : Fin r.1,
      LabelledGraph (Seed (Fin 2) (extLab ℓ T.deg) j.1) (Fin (T.deg ⟨j.1, by omega⟩)) := fun j =>
    relabelEdges (t1PrefixCompleteGraph (Fintype.card L) m r j)
      (finCongr (by simp [T, t1ConstructTower, extendTowerAtR, extendDeg, j.2.le]))
  have hG : ∀ j : Fin r.1, T.graph ⟨j.1, by omega⟩ = Glt j := fun j => by
    dsimp only [T, t1ConstructTower, extendTowerAtR, Glt]
    simp [j.2]
  have hgen_r : ∀ w, T.genAt r.1 r.2.le w = t1WordEquiv r (Fintype.card L) w := fun w =>
    (genAtPrefix_eq_genAt r T Glt hG r.1 le_rfl w).symm
  obtain ⟨z₁, e⟩ := (z : Seed (Fin 2) (extLab ℓ T.deg) r.1 × extLab ℓ T.deg r.1)
  have hL_eq : ((T.genAt (r.1 + 1) r.2 (z₁, e) : Word (Fin 2) r.1 × Word (Fin 2) r.1).1) =
      t1WordEquiv r (Fintype.card L) z₁ := hgen_r z₁
  have hR_eq : ((T.genAt (r.1 + 1) r.2 (z₁, e) : Word (Fin 2) r.1 × Word (Fin 2) r.1).2) =
      t1WordEquiv r (Fintype.card L) ((T.graph r).nbr z₁ (extLabEquiv T.deg r e)) :=
    hgen_r ((T.graph r).nbr z₁ (extLabEquiv T.deg r e))
  have hr_nbr : (T.graph r).nbr z₁ (extLabEquiv T.deg r e) =
      (t1LevelRGraph r hm SB).nbr z₁
        (finCongr (by simp [T, t1ConstructTower, extendTowerAtR, extendDeg])
          (extLabEquiv T.deg r e)) := by
    dsimp only [T, t1ConstructTower, extendTowerAtR]
    simp only [lt_irrefl, ↓reduceDIte, relabelEdges]
    rfl
  change cubeEquivFin2 m (wordPrefix hm (T.genAt (r.1 + 1) r.2 (z₁, e) :
      Word (Fin 2) r.1 × Word (Fin 2) r.1).1) +
    cubeEquivFin2 m (wordPrefix hm (T.genAt (r.1 + 1) r.2 (z₁, e) :
      Word (Fin 2) r.1 × Word (Fin 2) r.1).2) ∈ Supp
  rw [hL_eq, hR_eq, hr_nbr]
  exact t1LevelRGraph_pref_xor_mem r hm SB Supp hSupp z₁ _

/-- Analytic helper for `Lemma 4.4`: when `4096 ≤ ℓ`, `m = (ℓ + 7) / 8`, and `4 * (r + 1) ≤ ℓ`,
the uniform block acceptance deficit `(1 - 2^{-2m}) ^ (2 ^ (ℓ - (r + 1)))` is at most
`(1 - 1 / √n) ^ (n ^ (3 / 4))`, `exp(-n ^ (1 / 4))`, and strictly below `exp(-2 ^ (ℓ / 4))`. -/
theorem block_fail_le_rpow_and_exp {ℓ r : ℕ} (hℓ : 4096 ≤ ℓ) (hr : 4 * (r + 1) ≤ ℓ) :
    let m := (ℓ + 7) / 8
    let gap := ℓ - (r + 1)
    let n : ℝ := ((2 ^ ℓ : ℕ) : ℝ)
    (1 - (1 : ℝ) / ((2 ^ (2 * m) : ℕ) : ℝ)) ^ (2 ^ gap) ≤
      (1 - 1 / Real.sqrt n) ^ (n ^ (3 / 4 : ℝ)) ∧
    (1 - 1 / Real.sqrt n) ^ (n ^ (3 / 4 : ℝ)) ≤ Real.exp (-(n ^ (1 / 4 : ℝ))) ∧
    (1 - (1 : ℝ) / ((2 ^ (2 * m) : ℕ) : ℝ)) ^ (2 ^ gap) < Real.exp (-((2 ^ (ℓ / 4) : ℕ) : ℝ)) := by
  intro m gap n
  have hn_pos : 0 < n := by positivity
  have hm_sq : 2 ^ (4 * m) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (by dsimp only [m]; omega)
  have h2m_sqrt : ((2 ^ (2 * m) : ℕ) : ℝ) ≤ Real.sqrt n := by
    have h4 : (((2 ^ (2 * m) : ℕ) : ℝ)) ^ 2 ≤ n := by
      dsimp only [n]
      rw [← Nat.cast_pow, ← pow_mul, show 2 * m * 2 = 4 * m by ring]
      exact_mod_cast hm_sq
    exact Real.le_sqrt_of_sq_le h4
  have hdiv_ge : 1 / Real.sqrt n ≤ (1 : ℝ) / ((2 ^ (2 * m) : ℕ) : ℝ) :=
    one_div_le_one_div_of_le (by positivity) h2m_sqrt
  have hbase_nn : 0 ≤ 1 - (1 : ℝ) / ((2 ^ (2 * m) : ℕ) : ℝ) := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast Nat.one_le_two_pow
  have hbase_le : 1 - (1 : ℝ) / ((2 ^ (2 * m) : ℕ) : ℝ) ≤ 1 - 1 / Real.sqrt n := by linarith
  have hr_pos : 0 < 1 - 1 / Real.sqrt n := by
    have hn4 : (4 : ℝ) ≤ n := by
      dsimp only [n]
      have h4le : 4 ≤ 2 ^ ℓ := le_trans (by decide : 4 ≤ 2 ^ 12) (two_pow_le_two_pow (by omega))
      exact_mod_cast h4le
    have h2s : (2 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by norm_num) hn_pos.le]; linarith
    have : 1 / Real.sqrt n ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2s
    linarith
  have hr_le1 : 1 - 1 / Real.sqrt n ≤ 1 := by
    have : 0 ≤ 1 / Real.sqrt n := by positivity
    linarith
  have h34_le_gap : n ^ (3 / 4 : ℝ) ≤ ((2 ^ gap : ℕ) : ℝ) := by
    have hgap_ge : 3 * ℓ ≤ 4 * gap := by dsimp only [gap]; omega
    have hpow1 : (2 : ℝ) ^ (3 * (ℓ : ℝ) / 4) ≤ (2 : ℝ) ^ (gap : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : 3 * (ℓ : ℝ) ≤ 4 * (gap : ℝ) := by exact_mod_cast hgap_ge
      linarith
    have heq1 : n ^ (3 / 4 : ℝ) = (2 : ℝ) ^ (3 * (ℓ : ℝ) / 4) := by
      dsimp only [n]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      ring_nf
    have heq2 : ((2 ^ gap : ℕ) : ℝ) = (2 : ℝ) ^ (gap : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    linarith
  have hp1 : (1 - (1 : ℝ) / ((2 ^ (2 * m) : ℕ) : ℝ)) ^ (2 ^ gap) ≤
      (1 - 1 / Real.sqrt n) ^ (n ^ (3 / 4 : ℝ)) := by
    calc (1 - (1 : ℝ) / ((2 ^ (2 * m) : ℕ) : ℝ)) ^ (2 ^ gap)
        ≤ (1 - 1 / Real.sqrt n) ^ (2 ^ gap) := pow_le_pow_left₀ hbase_nn hbase_le _
      _ = (1 - 1 / Real.sqrt n) ^ ((2 ^ gap : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (1 - 1 / Real.sqrt n) ^ (n ^ (3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 h34_le_gap
  have hp2 : (1 - 1 / Real.sqrt n) ^ (n ^ (3 / 4 : ℝ)) ≤ Real.exp (-(n ^ (1 / 4 : ℝ))) := by
    have h1m : 1 - 1 / Real.sqrt n ≤ Real.exp (-(1 / Real.sqrt n)) := by
      linarith [Real.add_one_le_exp (-(1 / Real.sqrt n))]
    have h34_nn : (0 : ℝ) ≤ n ^ (3 / 4 : ℝ) := by positivity
    calc (1 - 1 / Real.sqrt n) ^ (n ^ (3 / 4 : ℝ))
        ≤ (Real.exp (-(1 / Real.sqrt n))) ^ (n ^ (3 / 4 : ℝ)) :=
          Real.rpow_le_rpow hr_pos.le h1m h34_nn
      _ = Real.exp (-(1 / Real.sqrt n) * (n ^ (3 / 4 : ℝ))) := (Real.exp_mul _ _).symm
      _ = Real.exp (-(n ^ (1 / 4 : ℝ))) := by
          congr 1
          rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hn_pos.le, neg_mul,
            ← Real.rpow_add hn_pos]
          congr 2; norm_num
  refine ⟨hp1, hp2, ?_⟩
  have h1 : 1 - (1 : ℝ) / ((2 ^ (2 * m) : ℕ) : ℝ) ≤
      Real.exp (-((1 : ℝ) / ((2 ^ (2 * m) : ℕ) : ℝ))) := by
    linarith [Real.add_one_le_exp (-((1 : ℝ) / ((2 ^ (2 * m) : ℕ) : ℝ)))]
  have hpow := pow_le_pow_left₀ hbase_nn h1 (2 ^ gap)
  rw [← Real.exp_nat_mul] at hpow
  have h2m : 2 ^ (ℓ / 4 + 1) * 2 ^ (2 * m) ≤ 2 ^ gap := by
    rw [← pow_add]; exact two_pow_le_two_pow (by dsimp only [m, gap]; omega)
  have h2r : ((2 ^ (ℓ / 4) : ℕ) : ℝ) < ((2 ^ (ℓ / 4 + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by rw [pow_succ', two_mul]; have := Nat.two_pow_pos (ℓ / 4); omega)
  have hexp_lt : ((2 ^ (ℓ / 4) : ℕ) : ℝ) < ((2 ^ gap : ℕ) : ℝ) * (1 / ((2 ^ (2 * m) : ℕ) : ℝ)) :=
    calc ((2 ^ (ℓ / 4) : ℕ) : ℝ) < ((2 ^ (ℓ / 4 + 1) : ℕ) : ℝ) := h2r
      _ ≤ ((2 ^ gap : ℕ) : ℝ) / ((2 ^ (2 * m) : ℕ) : ℝ) :=
          (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h2m)
      _ = ((2 ^ gap : ℕ) : ℝ) * (1 / ((2 ^ (2 * m) : ℕ) : ℝ)) := by ring
  exact hpow.trans_lt (Real.exp_lt_exp.mpr (by linarith))

private theorem transport_prog_accept {w : ℕ} {Sym : Type} [Fintype Sym] [Nonempty Sym]
    {m n : ℕ} (h : m = n) (P : Prog w Sym m) (s : Fin w) (acc : Finset (Fin w)) :
    uniAccept (h ▸ P) s acc = uniAccept P s acc ∧
    ∀ x : Word Sym n, run (h ▸ P) s x = run P s (cast (congrArg (Word Sym) h.symm) x) := by
  subst h; exact ⟨rfl, fun _ => rfl⟩

private theorem xor_genAt_cast {t ℓ m n : ℕ} (T : Fin t → INWGraphTower 2 ℓ)
    (h : m = n) (hm : m ≤ ℓ) (hn : n ≤ ℓ)
    (z : ∀ i : Fin t, Seed (Fin 2) (extLab ℓ (T i).deg) n) :
    cast (congrArg (Word (Fin 2)) h.symm) (inwXorGenAt T n hn z) =
      inwXorGenAt T m hm (fun i => cast (congrArg (Seed (Fin 2) (extLab ℓ (T i).deg)) h.symm) (z i)) := by
  subst h; rfl

private theorem inwTower_genAt_congr {d₀ ℓ : ℕ} {T₁ T₂ : INWGraphTower d₀ ℓ} (h : T₁ = T₂)
    (k : ℕ) (hk₁ : k ≤ ℓ) (hk₂ : k ≤ ℓ) (z : Seed (Fin d₀) (extLab ℓ T₁.deg) k) :
    T₁.genAt k hk₁ z =
      T₂.genAt k hk₂ (cast (congrArg (fun T : INWGraphTower d₀ ℓ => Seed (Fin d₀) (extLab ℓ T.deg) k) h) z) := by
  subst h; rfl

private theorem xor_prefix_avoid_noMatch {t ℓ m r₀ : ℕ} (hr : r₀ + 1 ≤ ℓ) (hm : m ≤ 2 ^ r₀)
    (T' : Fin t → INWGraphTower 2 ℓ) (px₀ py₀ : Fin m → Fin 2)
    (havoid : ∀ (w : ∀ i : Fin t, Seed (Fin 2) (extLab ℓ (T' i).deg) (r₀ + 1)),
      let xL : Fin t → Word (Fin 2) r₀ := fun i =>
        ((T' i).genAt (r₀ + 1) hr (w i) : Word (Fin 2) r₀ × Word (Fin 2) r₀).1
      let xR : Fin t → Word (Fin 2) r₀ := fun i =>
        ((T' i).genAt (r₀ + 1) hr (w i) : Word (Fin 2) r₀ × Word (Fin 2) r₀).2
      wordPrefix hm (finXorWord xL) = px₀ → wordPrefix hm (finXorWord xR) = py₀ → False) :
    ∀ (b : ℕ) (hb : r₀ + 1 + b ≤ ℓ)
      (w : ∀ i : Fin t, Seed (Fin 2) (extLab ℓ (T' i).deg) (r₀ + 1 + b)),
      NoMatchInBlocks hm px₀ py₀ b (inwXorGenAt T' (r₀ + 1 + b) hb w)
  | 0, hb, w => fun ⟨hp1, hp2⟩ => by
    let xL : Fin t → Word (Fin 2) r₀ := fun i =>
      ((T' i).genAt (r₀ + 1) hb (w i) : Word (Fin 2) r₀ × Word (Fin 2) r₀).1
    let xR : Fin t → Word (Fin 2) r₀ := fun i =>
      ((T' i).genAt (r₀ + 1) hb (w i) : Word (Fin 2) r₀ × Word (Fin 2) r₀).2
    have hsplit : inwXorGenAt T' (r₀ + 1) hb w =
        ((finXorWord xL, finXorWord xR) : Word (Fin 2) r₀ × Word (Fin 2) r₀) := by
      unfold inwXorGenAt xL xR
      exact finXorWord_succ _
    rw [hsplit] at hp1 hp2
    exact havoid w hp1 hp2
  | b + 1, hb, w => by
    have hsucc := inwXorGenAt_succ T' (r₀ + 1 + b) hb w
    change NoMatchInBlocks hm px₀ py₀ (b + 1) (inwXorGenAt T' (r₀ + 1 + b + 1) hb w)
    rw [hsucc]
    exact ⟨xor_prefix_avoid_noMatch hr hm T' px₀ py₀ havoid b (by omega) _,
      xor_prefix_avoid_noMatch hr hm T' px₀ py₀ havoid b (by omega) _⟩

private theorem lemma4_4_hrSum1 {ℓ t : ℕ} (hℓ : 4096 ≤ ℓ) (r : Fin ℓ)
    {Λ : Fin t → Fin ℓ → ℝ} (hΛ1 : ∀ i j, Λ i j ≤ 1)
    (T : Fin t → INWGraphTower 2 ℓ) (hT : ∀ i : Fin t, SatisfiesConstraint (T i) (Λ i))
    (hdeg_sum : (∑ i : Fin t, Real.logb 2 ((T i).deg r : ℝ)) < (ℓ : ℝ) / 20000)
    (T1Fin : Finset (Fin t)) (hT1_spec : ∀ i ∈ T1Fin, 0 < Λ i r ∧
      1 / (2 * (Λ i r) ^ 2) ≤ ((T i).deg r : ℝ))
    (n1 : ℕ) (e1Fin : { i : Fin t // i ∈ T1Fin } ≃ Fin n1) :
    let m := (ℓ + 7) / 8
    (∑ k : Fin n1, Nat.ceil (25 * Real.log (1 / Λ (e1Fin.symm k).1 r))) ≤ m / 25 := by
  intro m
  let eps1 : Fin n1 → ℝ := fun k => Λ (e1Fin.symm k).1 r
  have heps1_0 : ∀ k, 0 < eps1 k := fun k => (hT1_spec _ (e1Fin.symm k).2).1
  have heps1_1 : ∀ k, eps1 k ≤ 1 := fun k => hΛ1 _ _
  have hm_ge : 512 ≤ m := by dsimp only [m]; omega
  have hterm_le : ∀ k : Fin n1,
      (Nat.ceil (25 * Real.log (1 / eps1 k)) : ℝ) ≤
        51 * Real.logb 2 ((T (e1Fin.symm k).1).deg r : ℝ) := by
    intro k
    by_cases h1 : eps1 k = 1
    · simp only [h1, div_one, Real.log_one, mul_zero, Nat.ceil_zero, Nat.cast_zero]
      exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num)
        (by exact_mod_cast (T (e1Fin.symm k).1).deg_pos r))
    · have hlt1 : eps1 k < 1 := lt_of_le_of_ne (heps1_1 k) h1
      have : Nonempty (Fin ((T (e1Fin.symm k).1).deg r)) :=
        ⟨⟨0, (T (e1Fin.symm k).1).deg_pos r⟩⟩
      have hV2 : 2 ≤ Fintype.card (Seed (Fin 2) (extLab ℓ (T (e1Fin.symm k).1).deg) r.1) :=
        (by norm_num : 2 ≤ 2).trans ((T (e1Fin.symm k).1).d0_le_seedCardAt r.2.le)
      have hd2 : 2 ≤ (T (e1Fin.symm k).1).deg r := by
        simpa only [Fintype.card_fin] using (hozaLv25_prop2_7 (hT (e1Fin.symm k).1 r) hV2).2.2 hlt1
      have hlog1 : 1 ≤ Real.logb 2 ((T (e1Fin.symm k).1).deg r : ℝ) := by
        have : (2 : ℝ) ≤ ((T (e1Fin.symm k).1).deg r : ℝ) := by exact_mod_cast hd2
        calc (1 : ℝ) = Real.logb 2 2 := by simp
          _ ≤ Real.logb 2 ((T (e1Fin.symm k).1).deg r : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) this
      have hinv_le : 1 / eps1 k ≤ 2 * ((T (e1Fin.symm k).1).deg r : ℝ) := by
        have hmem := (hT1_spec _ (e1Fin.symm k).2).2
        have hsq : eps1 k ^ 2 ≤ eps1 k := by
          have := heps1_0 k; have := heps1_1 k; nlinarith
        have h1e : 1 / eps1 k ≤ 1 / (eps1 k) ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos (heps1_0 k)) hsq
        calc 1 / eps1 k ≤ 1 / (eps1 k) ^ 2 := h1e
          _ = 2 * (1 / (2 * (eps1 k) ^ 2)) := by ring
          _ ≤ 2 * ((T (e1Fin.symm k).1).deg r : ℝ) := by linarith
      have hln_le : Real.log (1 / eps1 k) ≤ 2 * Real.logb 2 ((T (e1Fin.symm k).1).deg r : ℝ) := by
        have hlog_bd := Real.log_le_log (div_pos one_pos (heps1_0 k)) hinv_le
        have hlog2_lt : Real.log 2 ≤ 1 := by
          have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
          exact (Real.log_lt_log (by norm_num) he2).le.trans_eq (by simp)
        have hlogb_eq : Real.log (2 * ((T (e1Fin.symm k).1).deg r : ℝ)) =
            Real.log 2 * (1 + Real.logb 2 ((T (e1Fin.symm k).1).deg r : ℝ)) := by
          rw [Real.log_mul (by norm_num) (by exact_mod_cast ((T (e1Fin.symm k).1).deg_pos r).ne'),
            Real.logb]
          have h20 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
          field_simp [h20]
        have h1log_nn : 0 ≤ 1 + Real.logb 2 ((T (e1Fin.symm k).1).deg r : ℝ) := by linarith
        calc Real.log (1 / eps1 k) ≤ Real.log 2 * (1 + Real.logb 2 ((T (e1Fin.symm k).1).deg r : ℝ)) :=
              hlog_bd.trans_eq hlogb_eq
          _ ≤ 1 * (1 + Real.logb 2 ((T (e1Fin.symm k).1).deg r : ℝ)) :=
              mul_le_mul_of_nonneg_right hlog2_lt h1log_nn
          _ ≤ 2 * Real.logb 2 ((T (e1Fin.symm k).1).deg r : ℝ) := by linarith
      have hceil_lt : (Nat.ceil (25 * Real.log (1 / eps1 k)) : ℝ) <
          25 * Real.log (1 / eps1 k) + 1 := by
        have hln_nn : 0 ≤ Real.log (1 / eps1 k) :=
          Real.log_nonneg ((one_le_div (heps1_0 k)).mpr (heps1_1 k))
        exact Nat.ceil_lt_add_one (by positivity)
      linarith
  have hsum_r : ((∑ k : Fin n1, Nat.ceil (25 * Real.log (1 / eps1 k)) : ℕ) : ℝ) ≤
      51 * (ℓ : ℝ) / 20000 := by
    have hsub : (∑ k : Fin n1, Real.logb 2 ((T (e1Fin.symm k).1).deg r : ℝ)) ≤
        ∑ i : Fin t, Real.logb 2 ((T i).deg r : ℝ) := by
      rw [Fintype.sum_equiv e1Fin.symm _ (fun i : {i // i ∈ T1Fin} =>
        Real.logb 2 ((T i.1).deg r : ℝ)) fun _ => rfl,
        Finset.sum_coe_sort T1Fin (fun i => Real.logb 2 ((T i).deg r : ℝ))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (T i).deg_pos r)
    calc ((∑ k : Fin n1, Nat.ceil (25 * Real.log (1 / eps1 k)) : ℕ) : ℝ)
        = ∑ k : Fin n1, (Nat.ceil (25 * Real.log (1 / eps1 k)) : ℝ) := by push_cast; rfl
      _ ≤ ∑ k : Fin n1, 51 * Real.logb 2 ((T (e1Fin.symm k).1).deg r : ℝ) :=
          Finset.sum_le_sum fun k _ => hterm_le k
      _ = 51 * ∑ k : Fin n1, Real.logb 2 ((T (e1Fin.symm k).1).deg r : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ 51 * ∑ i : Fin t, Real.logb 2 ((T i).deg r : ℝ) := by gcongr
      _ ≤ 51 * ((ℓ : ℝ) / 20000) := by linarith
      _ = 51 * (ℓ : ℝ) / 20000 := by ring
  have hlt_m25 : ((∑ k : Fin n1, Nat.ceil (25 * Real.log (1 / eps1 k)) : ℕ) : ℝ) <
      ((m / 25 + 1 : ℕ) : ℝ) := by
    have hℓ_r : (ℓ : ℝ) ≤ 8 * (m : ℝ) := by exact_mod_cast (by dsimp only [m]; omega : ℓ ≤ 8 * m)
    have hm512 : (512 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have h25m : (m : ℝ) / 25 ≤ ((m / 25 + 1 : ℕ) : ℝ) := by
      have : (m : ℝ) < 25 * ((m / 25 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m < 25 * (m / 25 + 1))
      linarith
    nlinarith
  have hnat_lt : (∑ k : Fin n1, Nat.ceil (25 * Real.log (1 / eps1 k))) < m / 25 + 1 := by
    exact_mod_cast hlt_m25
  dsimp only [eps1] at hnat_lt
  omega

private theorem lemma4_4_R_all_card {ℓ t m : ℕ} (hℓ : 4096 ≤ ℓ) (hm_eq : m = (ℓ + 7) / 8)
    (r : Fin ℓ) (T : Fin t → INWGraphTower 2 ℓ)
    (hdeg_sum : (∑ i : Fin t, Real.logb 2 ((T i).deg r : ℝ)) < (ℓ : ℝ) / 20000)
    (T2Fin : Finset (Fin t)) (n2 : ℕ) (e2Fin : { i : Fin t // i ∈ T2Fin } ≃ Fin n2)
    (hn2 : n2 = T2Fin.card)
    (hT2_deg2 : ∀ i ∈ T2Fin, 2 ≤ (T i).deg r)
    (hT2_seed : ∀ i ∈ T2Fin, (T i).seedCardAt r.1 < 2 * (T i).deg r)
    (Supp1Sum : Finset (Cube m)) (hT1Sum_lt : (Supp1Sum.card : ℝ) < 2 * (2 : ℝ) ^ ((m : ℝ) / 2))
    (R2 : Fin n2 → Finset (Cube m))
    (hR2_card : ∀ k : Fin n2, (R2 k).card ≤ (T (e2Fin.symm k).1).seedCardAt (r.1 + 1)) :
    (cubeSumset Supp1Sum (finCubeSumset R2)).card < 2 ^ m := by
  have hm_ge : 512 ≤ m := by omega
  have hT2_card_le : (T2Fin.card : ℝ) < (ℓ : ℝ) / 20000 := by
    have h1 : (T2Fin.card : ℝ) ≤ ∑ i ∈ T2Fin, Real.logb 2 ((T i).deg r : ℝ) := by
      calc (T2Fin.card : ℝ) = ∑ _i ∈ T2Fin, (1 : ℝ) := by simp
        _ ≤ ∑ i ∈ T2Fin, Real.logb 2 ((T i).deg r : ℝ) := Finset.sum_le_sum fun i hi => by
            have hd2 : (2 : ℝ) ≤ ((T i).deg r : ℝ) := by exact_mod_cast hT2_deg2 i hi
            calc (1 : ℝ) = Real.logb 2 2 := by simp
              _ ≤ Real.logb 2 ((T i).deg r : ℝ) :=
                  Real.logb_le_logb_of_le (by norm_num) (by norm_num) hd2
    have h2 : ∑ i ∈ T2Fin, Real.logb 2 ((T i).deg r : ℝ) ≤
        ∑ i : Fin t, Real.logb 2 ((T i).deg r : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (T i).deg_pos r)
    linarith
  have hT2_prod_lt : ((finCubeSumset R2).card : ℝ) ≤ (2 : ℝ) ^ (3 * (ℓ : ℝ) / 20000) := by
    have hcard_sum : (finCubeSumset R2).card ≤ ∏ k : Fin n2, (R2 k).card :=
      (Finset.card_image_le).trans_eq (Fintype.card_piFinset R2)
    have hR2_le : ∀ k : Fin n2, ((R2 k).card : ℝ) ≤
        2 * ((T (e2Fin.symm k).1).deg r : ℝ) ^ 2 := fun k => by
      let i := (e2Fin.symm k).1
      have h1 : (R2 k).card ≤ (T i).seedCardAt (r.1 + 1) := hR2_card k
      have h2 : (T i).seedCardAt (r.1 + 1) = (T i).seedCardAt r.1 * (T i).deg r :=
        (T i).seedCardAt_succ r
      have h3 : (T i).seedCardAt r.1 < 2 * (T i).deg r := hT2_seed i (e2Fin.symm k).2
      have hnat : (R2 k).card ≤ 2 * (T i).deg r * (T i).deg r :=
        h1.trans (h2 ▸ Nat.mul_le_mul_right _ h3.le)
      exact_mod_cast (by simpa [sq, mul_assoc] using hnat)
    have hprod_aux : ∀ S : Finset (Fin n2),
        ∏ k ∈ S, ((R2 k).card : ℝ) ≤ ∏ k ∈ S, (2 * ((T (e2Fin.symm k).1).deg r : ℝ) ^ 2) := by
      intro S
      induction S using Finset.induction with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hR2_le a) ih (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
          (by positivity)
    have hprod_le : ((finCubeSumset R2).card : ℝ) ≤
        (2 : ℝ) ^ T2Fin.card * (∏ i ∈ T2Fin, ((T i).deg r : ℝ)) ^ 2 := by
      calc ((finCubeSumset R2).card : ℝ)
          ≤ ∏ k : Fin n2, ((R2 k).card : ℝ) := by exact_mod_cast hcard_sum
        _ ≤ ∏ k : Fin n2, (2 * ((T (e2Fin.symm k).1).deg r : ℝ) ^ 2) :=
            hprod_aux Finset.univ
        _ = (2 : ℝ) ^ T2Fin.card * ∏ k : Fin n2, ((T (e2Fin.symm k).1).deg r : ℝ) ^ 2 := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
            congr 1
            rw [hn2]
        _ = (2 : ℝ) ^ T2Fin.card * (∏ i ∈ T2Fin, ((T i).deg r : ℝ)) ^ 2 := by
            congr 1
            rw [← Finset.prod_pow, Fintype.prod_equiv e2Fin.symm _
              (fun i : {i // i ∈ T2Fin} => ((T i.1).deg r : ℝ) ^ 2) (fun _ => rfl),
              Finset.prod_coe_sort T2Fin (fun i => ((T i).deg r : ℝ) ^ 2)]
    have hprod_deg : ∏ i ∈ T2Fin, ((T i).deg r : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 20000) := by
      have hpos_prod : 0 < ∏ i ∈ T2Fin, ((T i).deg r : ℝ) :=
        Finset.prod_pos fun i _ => by exact_mod_cast (T i).deg_pos r
      have hlog_prod : Real.logb 2 (∏ i ∈ T2Fin, ((T i).deg r : ℝ)) ≤ (ℓ : ℝ) / 20000 := by
        have hlog_eq : Real.logb 2 (∏ i ∈ T2Fin, ((T i).deg r : ℝ)) =
            ∑ i ∈ T2Fin, Real.logb 2 ((T i).deg r : ℝ) := by
          rw [Real.logb, Real.log_prod fun i _ => by exact_mod_cast ((T i).deg_pos r).ne',
            Finset.sum_div]
          rfl
        rw [hlog_eq]
        have h2 : ∑ i ∈ T2Fin, Real.logb 2 ((T i).deg r : ℝ) ≤
            ∑ i : Fin t, Real.logb 2 ((T i).deg r : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
            Real.logb_nonneg (by norm_num) (by exact_mod_cast (T i).deg_pos r)
        linarith
      calc ∏ i ∈ T2Fin, ((T i).deg r : ℝ)
          = (2 : ℝ) ^ Real.logb 2 (∏ i ∈ T2Fin, ((T i).deg r : ℝ)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hpos_prod).symm
        _ ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 20000) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_prod
    calc ((finCubeSumset R2).card : ℝ)
        ≤ (2 : ℝ) ^ T2Fin.card * (∏ i ∈ T2Fin, ((T i).deg r : ℝ)) ^ 2 := hprod_le
      _ ≤ (2 : ℝ) ^ ((T2Fin.card : ℝ)) * ((2 : ℝ) ^ ((ℓ : ℝ) / 20000)) ^ (2 : ℕ) := by
          rw [Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.prod_nonneg fun i _ =>
            Nat.cast_nonneg _) hprod_deg 2) (by positivity)
      _ ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 20000) * (2 : ℝ) ^ (2 * ((ℓ : ℝ) / 20000)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            show ((2 : ℕ) : ℝ) = 2 by norm_num, mul_comm ((ℓ : ℝ) / 20000) 2]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hT2_card_le.le) (by positivity)
      _ = (2 : ℝ) ^ (3 * (ℓ : ℝ) / 20000) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1; ring
  have h1 : ((cubeSumset Supp1Sum (finCubeSumset R2)).card : ℝ) ≤
      (Supp1Sum.card : ℝ) * ((finCubeSumset R2).card : ℝ) := by
    exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_product _ _))
  have h2 : ((cubeSumset Supp1Sum (finCubeSumset R2)).card : ℝ) <
      (2 : ℝ) ^ (1 + (m : ℝ) / 2 + 3 * (ℓ : ℝ) / 20000) := by
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (3 * (ℓ : ℝ) / 20000) := by positivity
    calc ((cubeSumset Supp1Sum (finCubeSumset R2)).card : ℝ)
        ≤ (Supp1Sum.card : ℝ) * ((finCubeSumset R2).card : ℝ) := h1
      _ ≤ (Supp1Sum.card : ℝ) * (2 : ℝ) ^ (3 * (ℓ : ℝ) / 20000) :=
          mul_le_mul_of_nonneg_left hT2_prod_lt (Nat.cast_nonneg _)
      _ < (2 * (2 : ℝ) ^ ((m : ℝ) / 2)) * (2 : ℝ) ^ (3 * (ℓ : ℝ) / 20000) :=
          mul_lt_mul_of_pos_right hT1Sum_lt hpos2
      _ = (2 : ℝ) ^ (1 + (m : ℝ) / 2 + 3 * (ℓ : ℝ) / 20000) := by
          have h2split : (2 : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 2) = (2 : ℝ) ^ (1 + (m : ℝ) / 2) := by
            rw [Real.rpow_add (by norm_num), Real.rpow_one]
          rw [h2split, ← Real.rpow_add (by norm_num)]
  have hexp_lt : 1 + (m : ℝ) / 2 + 3 * (ℓ : ℝ) / 20000 < (m : ℝ) := by
    have hℓ_r : (ℓ : ℝ) ≤ 8 * (m : ℝ) := by exact_mod_cast (by omega : ℓ ≤ 8 * m)
    have hm_r : (512 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    linarith
  have hlt_r : ((cubeSumset Supp1Sum (finCubeSumset R2)).card : ℝ) < (2 : ℝ) ^ (m : ℝ) :=
    h2.trans (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt)
  rw [Real.rpow_natCast] at hlt_r
  exact_mod_cast (by simpa using hlt_r :
    ((cubeSumset Supp1Sum (finCubeSumset R2)).card : ℝ) < ((2 ^ m : ℕ) : ℝ))

private theorem lemma4_4_avoid_contradiction {t m r₀ n1 n2 : ℕ} (hm : m ≤ 2 ^ r₀)
    (px₀ : Fin m → Fin 2) (hpx₀ : px₀ = fun _ => ⟨0, by decide⟩)
    (vStarCube : Cube m)
    (T1Fin T2Fin : Finset (Fin t)) (hdisj : Disjoint T1Fin T2Fin)
    (hunion : T1Fin ∪ T2Fin = Finset.univ)
    (e1Fin : { i : Fin t // i ∈ T1Fin } ≃ Fin n1)
    (e2Fin : { i : Fin t // i ∈ T2Fin } ≃ Fin n2)
    (Supp1 : Fin n1 → Finset (Cube m)) (R2 : Fin n2 → Finset (Cube m))
    (hvStar : vStarCube ∉ cubeSumset (finCubeSumset Supp1) (finCubeSumset R2))
    (xL xR : Fin t → Word (Fin 2) r₀)
    (hT1 : ∀ k : Fin n1,
      cubeEquivFin2 m (wordPrefix hm (xL (e1Fin.symm k).1)) +
        cubeEquivFin2 m (wordPrefix hm (xR (e1Fin.symm k).1)) ∈ Supp1 k)
    (hT2 : ∀ k : Fin n2,
      cubeEquivFin2 m (wordPrefix hm (xL (e2Fin.symm k).1)) +
        cubeEquivFin2 m (wordPrefix hm (xR (e2Fin.symm k).1)) ∈ R2 k)
    (hp1 : wordPrefix hm (finXorWord xL) = px₀)
    (hp2 : wordPrefix hm (finXorWord xR) = (cubeEquivFin2 m).symm vStarCube) : False := by
  have hp1' : cubeEquivFin2 m (wordPrefix hm (finXorWord xL)) = 0 := by
    rw [hp1, hpx₀]; funext j; simp [cubeEquivFin2, fin2ToZMod2]
  have hp2' : cubeEquivFin2 m (wordPrefix hm (finXorWord xR)) = vStarCube := by
    rw [hp2]; exact (cubeEquivFin2 m).apply_symm_apply vStarCube
  let d : Fin t → Cube m := fun i =>
    cubeEquivFin2 m (wordPrefix hm (xL i)) + cubeEquivFin2 m (wordPrefix hm (xR i))
  have hxor_eq : vStarCube = ∑ i : Fin t, d i := by
    calc vStarCube = 0 + vStarCube := (zero_add _).symm
      _ = cubeEquivFin2 m (wordPrefix hm (finXorWord xL)) +
            cubeEquivFin2 m (wordPrefix hm (finXorWord xR)) := by rw [hp1', hp2']
      _ = (∑ i : Fin t, cubeEquivFin2 m (wordPrefix hm (xL i))) +
            (∑ i : Fin t, cubeEquivFin2 m (wordPrefix hm (xR i))) := by
          rw [cubeEquiv_wordPrefix_finXorWord, cubeEquiv_wordPrefix_finXorWord]
      _ = ∑ i : Fin t, d i := (Finset.sum_add_distrib).symm
  have hpart : (∑ i : Fin t, d i) = (∑ i ∈ T1Fin, d i) + ∑ i ∈ T2Fin, d i := by
    rw [← Finset.sum_union hdisj, hunion]
  have hT1_mem : (∑ i ∈ T1Fin, d i) ∈ finCubeSumset Supp1 := by
    have hs1 : (∑ i ∈ T1Fin, d i) = ∑ k : Fin n1, d (e1Fin.symm k).1 := by
      rw [Fintype.sum_equiv e1Fin.symm _ (fun i : {i // i ∈ T1Fin} => d i.1) fun _ => rfl,
        Finset.sum_coe_sort T1Fin (fun i => d i)]
    rw [hs1, finCubeSumset, Finset.mem_image]
    exact ⟨fun k => d (e1Fin.symm k).1, Fintype.mem_piFinset.mpr hT1, rfl⟩
  have hT2_mem : (∑ i ∈ T2Fin, d i) ∈ finCubeSumset R2 := by
    have hs2 : (∑ i ∈ T2Fin, d i) = ∑ k : Fin n2, d (e2Fin.symm k).1 := by
      rw [Fintype.sum_equiv e2Fin.symm _ (fun i : {i // i ∈ T2Fin} => d i.1) fun _ => rfl,
        Finset.sum_coe_sort T2Fin (fun i => d i)]
    rw [hs2, finCubeSumset, Finset.mem_image]
    exact ⟨fun k => d (e2Fin.symm k).1, Fintype.mem_piFinset.mpr hT2, rfl⟩
  apply hvStar
  rw [hxor_eq, hpart, cubeSumset, Finset.mem_image]
  exact ⟨(∑ i ∈ T1Fin, d i, ∑ i ∈ T2Fin, d i), Finset.mem_product.mpr ⟨hT1_mem, hT2_mem⟩, rfl⟩

/-- **Hoza–Lv '25 `Lemma 4.4` (`[F-HOZALV25-3]`, `[F-HOZALV25-4]`):**
for every `4096 ≤ ℓ` (`n = 2 ^ ℓ`), `r : Fin ℓ` (`Nat.log 2 ℓ ≤ r.1`, `4 * (r.1 + 1) ≤ ℓ`), `t : ℕ`,
`Λ : Fin t → Fin ℓ → ℝ` (`Λ i j ≤ 1`), and every `T ∈ INW^{⊕ t}(Λ)` with column-`r` log-degree
sum `< ℓ / 20000`, there exist `T' ∈ INW^{⊕ t}(Λ)` and a width-`3`, length-`n` standard-order
`ROBP` `B` (`start = ⟨0, _⟩`, explicit `acc`) such that:
1. `uniAccept B s₀ acc ≥ 1 - (1 - 1 / √n) ^ (n ^ (3 / 4)) ≥ 1 - exp(-n ^ (1 / 4))` and
   `uniAccept B s₀ acc > 1 - exp(-2 ^ (ℓ / 4))`,
2. `B` rejects `inwXorGen T' z` for EVERY seed `z`. -/
theorem hozaLv25_lemma4_4 {ℓ t : ℕ} (hℓ : 4096 ≤ ℓ) (r : Fin ℓ)
    (hr_lo : Nat.log 2 ℓ ≤ r.1) (hr_hi : 4 * (r.1 + 1) ≤ ℓ)
    {Λ : Fin t → Fin ℓ → ℝ} (hΛ1 : ∀ i j, Λ i j ≤ 1)
    (T : Fin t → INWGraphTower 2 ℓ) (hT : ∀ i : Fin t, SatisfiesConstraint (T i) (Λ i))
    (hdeg_sum : (∑ i : Fin t, Real.logb 2 ((T i).deg r : ℝ)) < (ℓ : ℝ) / 20000) :
    ∃ (T' : Fin t → INWGraphTower 2 ℓ) (B : Prog 3 (Fin 2) ℓ) (acc : Finset (Fin 3)),
      (∀ i : Fin t, SatisfiesConstraint (T' i) (Λ i)) ∧
      (1 - (1 - 1 / Real.sqrt ((2 ^ ℓ : ℕ) : ℝ)) ^ (((2 ^ ℓ : ℕ) : ℝ) ^ (3 / 4 : ℝ)) ≤
        uniAccept B ⟨0, Nat.succ_pos 2⟩ acc) ∧
      (1 - Real.exp (-((2 ^ ℓ : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ≤
        uniAccept B ⟨0, Nat.succ_pos 2⟩ acc) ∧
      (1 - Real.exp (-((2 ^ (ℓ / 4) : ℕ) : ℝ)) <
        uniAccept B ⟨0, Nat.succ_pos 2⟩ acc) ∧
      ∀ z : ∀ i : Fin t, Seed (Fin 2) (extLab ℓ (T' i).deg) ℓ,
        run B ⟨0, Nat.succ_pos 2⟩ (inwXorGen T' z) ∉ acc := by
  classical
  let m := (ℓ + 7) / 8
  have hm_ge : 512 ≤ m := by dsimp only [m]; omega
  have hm_lt : m < 2 ^ r.1 := by
    have hℓ_lt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ℓ
    have h2log : 2 ^ (Nat.log 2 ℓ + 1) ≤ 2 * 2 ^ r.1 := by
      rw [pow_succ', two_mul]; have := two_pow_le_two_pow hr_lo; omega
    dsimp only [m]; omega
  let inT1 : Fin t → Prop := fun i => 0 < Λ i r ∧ 1 / (2 * (Λ i r) ^ 2) ≤ ((T i).deg r : ℝ)
  let T1Fin : Finset (Fin t) := Finset.univ.filter inT1
  let T2Fin : Finset (Fin t) := Finset.univ.filter fun i => ¬ inT1 i
  have hT2_deg2 : ∀ i ∈ T2Fin, 2 ≤ (T i).deg r := by
    intro i hi
    have hnot : ¬ inT1 i := (Finset.mem_filter.mp hi).2
    have hΛlt1 : Λ i r < 1 := by
      by_contra hge
      push Not at hge
      have h1 : Λ i r = 1 := le_antisymm (hΛ1 i r) hge
      apply hnot
      refine ⟨by linarith, ?_⟩
      rw [h1]
      have hd1 : (1 : ℝ) ≤ ((T i).deg r : ℝ) := by exact_mod_cast (T i).deg_pos r
      linarith
    have : Nonempty (Fin ((T i).deg r)) := ⟨⟨0, (T i).deg_pos r⟩⟩
    have hV2 : 2 ≤ Fintype.card (Seed (Fin 2) (extLab ℓ (T i).deg) r.1) :=
      (by norm_num : 2 ≤ 2).trans ((T i).d0_le_seedCardAt r.2.le)
    simpa only [Fintype.card_fin] using (hozaLv25_prop2_7 (hT i r) hV2).2.2 hΛlt1
  have hT2_seed : ∀ i ∈ T2Fin, (T i).seedCardAt r.1 < 2 * (T i).deg r := by
    intro i hi
    have hnot : ¬ inT1 i := (Finset.mem_filter.mp hi).2
    have : Nonempty (Fin ((T i).deg r)) := ⟨⟨0, (T i).deg_pos r⟩⟩
    have hV2 : 2 ≤ Fintype.card (Seed (Fin 2) (extLab ℓ (T i).deg) r.1) :=
      (by norm_num : 2 ≤ 2).trans ((T i).d0_le_seedCardAt r.2.le)
    have hprop := hozaLv25_prop2_7 (hT i r) hV2
    have hcard_eq : Fintype.card (Seed (Fin 2) (extLab ℓ (T i).deg) r.1) = (T i).seedCardAt r.1 := rfl
    rw [Fintype.card_fin, hcard_eq] at hprop
    have hle : (((T i).seedCardAt r.1 : ℝ) + 1) / 2 ≤ ((T i).deg r : ℝ) := by
      by_cases h0 : Λ i r = 0
      · exact hprop.2.1 h0
      · have hpos : 0 < Λ i r := lt_of_le_of_ne (hT i r).2.1 (Ne.symm h0)
        have hlt_inv : ((T i).deg r : ℝ) < 1 / (2 * (Λ i r) ^ 2) := by
          by_contra hge
          push Not at hge
          exact hnot ⟨hpos, hge⟩
        have hmin := hprop.1 hpos
        rcases min_choice (1 / (2 * (Λ i r) ^ 2)) ((((T i).seedCardAt r.1 : ℝ) + 1) / 2) with
          hminL | hminR
        · have : 1 / (2 * (Λ i r) ^ 2) ≤ ((T i).deg r : ℝ) := hminL ▸ hmin
          linarith
        · rwa [hminR] at hmin
    have hnat : (T i).seedCardAt r.1 + 1 ≤ 2 * (T i).deg r := by
      have : (((T i).seedCardAt r.1 : ℝ) + 1) ≤ 2 * ((T i).deg r : ℝ) := by linarith
      exact_mod_cast this
    omega
  let e1Fin := Fintype.equivFin { i : Fin t // i ∈ T1Fin }
  let n1 := Fintype.card { i : Fin t // i ∈ T1Fin }
  let eps1 : Fin n1 → ℝ := fun k => Λ (e1Fin.symm k).1 r
  have heps1_0 : ∀ k, 0 < eps1 k := fun k => (Finset.mem_filter.mp (e1Fin.symm k).2).2.1
  have heps1_1 : ∀ k, eps1 k ≤ 1 := fun k => hΛ1 _ _
  have hrSum1 : (∑ k : Fin n1, Nat.ceil (25 * Real.log (1 / eps1 k))) ≤ m / 25 :=
    lemma4_4_hrSum1 hℓ r hΛ1 T hT hdeg_sum T1Fin (fun _ hi => (Finset.mem_filter.mp hi).2)
      n1 e1Fin
  obtain ⟨L1, hL1F, hL1N, SB1, Supp1, hSupp1, hbias1, _, _, hT1Sum_lt⟩ :=
    hozaLv25_lemma4_2 (by omega : 25 ≤ m) eps1 heps1_0 heps1_1 hrSum1
  let e2Fin := Fintype.equivFin { i : Fin t // i ∈ T2Fin }
  let n2 := Fintype.card { i : Fin t // i ∈ T2Fin }
  have hn2 : n2 = T2Fin.card := Fintype.card_coe T2Fin
  let R2 : Fin n2 → Finset (Cube m) := fun k =>
    let i := (e2Fin.symm k).1
    (Finset.univ : Finset (Seed (Fin 2) (extLab ℓ (T i).deg) (r.1 + 1))).image fun z =>
      cubeEquivFin2 m (wordPrefix hm_lt.le ((T i).genAt (r.1 + 1) r.2 z :
        Word (Fin 2) r.1 × Word (Fin 2) r.1).1) +
      cubeEquivFin2 m (wordPrefix hm_lt.le ((T i).genAt (r.1 + 1) r.2 z :
        Word (Fin 2) r.1 × Word (Fin 2) r.1).2)
  let R_all := cubeSumset (finCubeSumset Supp1) (finCubeSumset R2)
  have hRall_lt : R_all.card < 2 ^ m :=
    lemma4_4_R_all_card hℓ rfl r T hdeg_sum T2Fin n2 e2Fin hn2 hT2_deg2 hT2_seed
      (finCubeSumset Supp1) hT1Sum_lt R2 fun _ => (Finset.card_image_le).trans_eq Finset.card_univ
  have hrem_ne : (Finset.univ \ R_all).Nonempty := by
    rw [← Finset.card_pos]
    have hsub := Finset.card_sdiff (s := R_all) (t := (Finset.univ : Finset (Cube m)))
    simp only [Finset.inter_univ, Finset.card_univ, card_cube] at hsub
    omega
  obtain ⟨vStarCube, hvStar_mem⟩ := hrem_ne
  have hvStar_not : vStarCube ∉ R_all := (Finset.mem_sdiff.mp hvStar_mem).2
  let vStar : Fin m → Fin 2 := (cubeEquivFin2 m).symm vStarCube
  have hT'_ex : ∃ T' : Fin t → INWGraphTower 2 ℓ,
      (∀ i : Fin t, SatisfiesConstraint (T' i) (Λ i)) ∧
      (∀ (i : Fin t) (hi : i ∈ T1Fin)
        (z : Seed (Fin 2) (extLab ℓ (T' i).deg) (r.1 + 1)),
        cubeEquivFin2 m (wordPrefix hm_lt.le ((T' i).genAt (r.1 + 1) r.2 z :
            Word (Fin 2) r.1 × Word (Fin 2) r.1).1) +
          cubeEquivFin2 m (wordPrefix hm_lt.le ((T' i).genAt (r.1 + 1) r.2 z :
            Word (Fin 2) r.1 × Word (Fin 2) r.1).2) ∈ Supp1 (e1Fin ⟨i, hi⟩)) ∧
      (∀ (i : Fin t) (hi : i ∈ T2Fin)
        (z : Seed (Fin 2) (extLab ℓ (T' i).deg) (r.1 + 1)),
        ∃ z0 : Seed (Fin 2) (extLab ℓ (T i).deg) (r.1 + 1),
          (T' i).genAt (r.1 + 1) r.2 z = (T i).genAt (r.1 + 1) r.2 z0) := by
    let T'₀ : Fin t → INWGraphTower 2 ℓ := fun i =>
      if hi : i ∈ T1Fin then
        let := hL1F (e1Fin ⟨i, hi⟩)
        let := hL1N (e1Fin ⟨i, hi⟩)
        t1ConstructTower r hm_lt.le (SB1 (e1Fin ⟨i, hi⟩))
      else t2TruncTower r (T i)
    refine ⟨T'₀, ?_, ?_, ?_⟩
    · intro i
      dsimp only [T'₀]
      split_ifs with hi
      · let := hL1F (e1Fin ⟨i, hi⟩)
        let := hL1N (e1Fin ⟨i, hi⟩)
        refine t1ConstructTower_sat r hm_lt.le (SB1 (e1Fin ⟨i, hi⟩))
          (fun j => (hT i j).2.1) (fun a ha0 => ?_)
        have hb := hbias1 (e1Fin ⟨i, hi⟩) a ha0
        simpa only [eps1, Equiv.symm_apply_apply] using hb
      · exact t2TruncTower_sat r (hT i)
    · intro i hi z
      let := hL1F (e1Fin ⟨i, hi⟩)
      let := hL1N (e1Fin ⟨i, hi⟩)
      have hTi_eq : T'₀ i = t1ConstructTower r hm_lt.le (SB1 (e1Fin ⟨i, hi⟩)) := by
        simp only [T'₀, hi, ↓reduceDIte]
      have hcongr := inwTower_genAt_congr hTi_eq (r.1 + 1) r.2 r.2 z
      have hmem_s := t1ConstructTower_prefix_xor_mem r hm_lt.le (SB1 (e1Fin ⟨i, hi⟩))
        (Supp1 (e1Fin ⟨i, hi⟩)) (hSupp1 _)
        (cast (congrArg (fun T₀ : INWGraphTower 2 ℓ =>
          Seed (Fin 2) (extLab ℓ T₀.deg) (r.1 + 1)) hTi_eq) z)
      rw [hcongr]
      exact hmem_s
    · intro i hi z
      have hnot1 : i ∉ T1Fin := fun h1 => (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp h1).2
      have hTi_eq : T'₀ i = t2TruncTower r (T i) := by simp only [T'₀, hnot1, ↓reduceDIte]
      let zi' : Seed (Fin 2) (extLab ℓ (t2TruncTower r (T i)).deg) (r.1 + 1) :=
        cast (congrArg (fun T₀ : INWGraphTower 2 ℓ =>
          Seed (Fin 2) (extLab ℓ T₀.deg) (r.1 + 1)) hTi_eq) z
      let z0 : Seed (Fin 2) (extLab ℓ (T i).deg) (r.1 + 1) :=
        t2SeedEqv r (T i) (r.1 + 1) le_rfl zi'
      exact ⟨z0, (inwTower_genAt_congr hTi_eq (r.1 + 1) r.2 r.2 z).trans
        (t2TruncTower_genAt_eq r (T i) (r.1 + 1) le_rfl r.2 zi')⟩
  obtain ⟨T', hT'_sat, hT1_prop, hT2_prop⟩ := hT'_ex
  let px₀ : Fin m → Fin 2 := fun _ => ⟨0, by decide⟩
  let P_core := seqProg (blockLayer m r.1 px₀ vStar) (r.1 + 1) 0
  let gap := ℓ - (r.1 + 1)
  have hEq : r.1 + 1 + gap = ℓ := by omega
  let B_aux := repeatProgAux P_core gap
  let B : Prog 3 (Fin 2) ℓ := hEq ▸ B_aux
  let acc : Finset (Fin 3) := {⟨2, by omega⟩}
  have hfail_eq : uniAccept B ⟨0, Nat.succ_pos 2⟩ acc =
      1 - (1 - (1 : ℝ) / ((2 ^ (2 * m) : ℕ) : ℝ)) ^ (2 ^ gap) := by
    have huni_eq : uniAccept B ⟨0, Nat.succ_pos 2⟩ acc =
        1 - avg (fun w : Word (Fin 2) (r.1 + 1 + gap) =>
          if run B_aux ⟨0, by omega⟩ w = ⟨2, by omega⟩ then (0 : ℝ) else 1) := by
      rw [(transport_prog_accept hEq B_aux ⟨0, by omega⟩ acc).1]
      unfold uniAccept
      rw [show (fun w : Word (Fin 2) (r.1 + 1 + gap) =>
          if run B_aux ⟨0, by omega⟩ w ∈ acc then (1 : ℝ) else 0) =
          fun w => 1 - (if run B_aux ⟨0, by omega⟩ w = ⟨2, by omega⟩ then (0 : ℝ) else 1) from
          funext fun w => by simp only [acc, Finset.mem_singleton]; split_ifs <;> norm_num,
        avg_sub, avg_const]
    rw [huni_eq, (repeatProgAux_properties (by omega) hm_lt px₀ vStar gap).2.2.2]
  obtain ⟨hb1, hb2, hb3⟩ := block_fail_le_rpow_and_exp hℓ hr_hi
  refine ⟨T', B, acc, hT'_sat, ?_, ?_, ?_, ?_⟩
  · rw [hfail_eq]; linarith
  · rw [hfail_eq]; linarith
  · rw [hfail_eq]; linarith
  · intro z hmem
    have hrun := (transport_prog_accept hEq B_aux ⟨0, by omega⟩ acc).2 (inwXorGen T' z)
    dsimp only [B] at hmem
    rw [hrun] at hmem
    change run B_aux ⟨0, by omega⟩ (cast (congrArg (Word (Fin 2)) hEq.symm)
      (inwXorGenAt T' ℓ le_rfl z)) ∈ acc at hmem
    rw [xor_genAt_cast T' hEq (by omega) le_rfl z] at hmem
    have hdisj : Disjoint T1Fin T2Fin := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi1).2
    have hunion : T1Fin ∪ T2Fin = Finset.univ := by
      ext i
      simp only [T1Fin, T2Fin, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have havoid : ∀ (w : ∀ i : Fin t, Seed (Fin 2) (extLab ℓ (T' i).deg) (r.1 + 1)),
        let xL : Fin t → Word (Fin 2) r.1 := fun i =>
          ((T' i).genAt (r.1 + 1) r.2 (w i) : Word (Fin 2) r.1 × Word (Fin 2) r.1).1
        let xR : Fin t → Word (Fin 2) r.1 := fun i =>
          ((T' i).genAt (r.1 + 1) r.2 (w i) : Word (Fin 2) r.1 × Word (Fin 2) r.1).2
        wordPrefix hm_lt.le (finXorWord xL) = px₀ →
        wordPrefix hm_lt.le (finXorWord xR) = vStar → False := by
      intro w xL xR hp1 hp2
      refine lemma4_4_avoid_contradiction hm_lt.le px₀ rfl vStarCube T1Fin T2Fin hdisj hunion
        e1Fin e2Fin Supp1 R2 hvStar_not xL xR ?_ ?_ hp1 hp2
      · intro k
        have hmem_s := hT1_prop (e1Fin.symm k).1 (e1Fin.symm k).2 (w (e1Fin.symm k).1)
        rwa [Equiv.apply_symm_apply] at hmem_s
      · intro k
        obtain ⟨z0, hgen_eq⟩ := hT2_prop (e2Fin.symm k).1 (e2Fin.symm k).2 (w (e2Fin.symm k).1)
        have hd_eq : cubeEquivFin2 m (wordPrefix hm_lt.le (xL (e2Fin.symm k).1)) +
            cubeEquivFin2 m (wordPrefix hm_lt.le (xR (e2Fin.symm k).1)) =
            cubeEquivFin2 m (wordPrefix hm_lt.le
              ((T (e2Fin.symm k).1).genAt (r.1 + 1) r.2 z0 :
                Word (Fin 2) r.1 × Word (Fin 2) r.1).1) +
            cubeEquivFin2 m (wordPrefix hm_lt.le
              ((T (e2Fin.symm k).1).genAt (r.1 + 1) r.2 z0 :
                Word (Fin 2) r.1 × Word (Fin 2) r.1).2) := by
          dsimp only [xL, xR]; rw [hgen_eq]
        rw [hd_eq, Finset.mem_image]
        exact ⟨z0, Finset.mem_univ z0, rfl⟩
    let z' := fun i : Fin t =>
      cast (congrArg (Seed (Fin 2) (extLab ℓ (T' i).deg)) hEq.symm) (z i)
    have h0 := (repeatProgAux_properties (by omega) hm_lt px₀ vStar gap).2.2.1
      (inwXorGenAt T' (r.1 + 1 + gap) hEq.le z')
      (xor_prefix_avoid_noMatch r.2 hm_lt.le T' px₀ vStar havoid gap hEq.le z')
    rw [h0] at hmem
    simp only [acc, Finset.mem_singleton, Fin.ext_iff] at hmem
    omega

/-- Total seed length `∑ i, (T i).seedLen` of an `INW^{⊕ t}` generator family `T`. -/
noncomputable def inwXorSeedLen {t ℓ : ℕ} (T : Fin t → INWGraphTower 2 ℓ) : ℝ :=
  ∑ i : Fin t, (T i).seedLen

/-- An `INW^{⊕ t}(Λ)` family `ε`-fools width-`w`, length-`2 ^ ℓ` standard-order ROBPs when every
tower family `T` satisfying `Λ` has `|genAccept - uniAccept| ≤ ε` for every width-`w` `ROBP`. -/
def INWXorFoolsROBP (t ℓ w : ℕ) (Λ : Fin t → Fin ℓ → ℝ) (ε : ℝ) : Prop :=
  ∀ (T : Fin t → INWGraphTower 2 ℓ), (∀ i : Fin t, SatisfiesConstraint (T i) (Λ i)) →
    ∀ (B : Prog w (Fin 2) ℓ) (s : Fin w) (acc : Finset (Fin w)),
      |avg (fun z : ∀ i : Fin t, Seed (Fin 2) (extLab ℓ (T i).deg) ℓ =>
          if run B s (inwXorGen T z) ∈ acc then (1 : ℝ) else 0) - uniAccept B s acc| ≤ ε

/-- **Hoza–Lv '25 `Theorem 1.8` / `Theorem 4.5` (Unconditional `Ω(log² n)` Barrier):**
for EVERY `4096 ≤ ℓ` (`n = 2 ^ ℓ`), EVERY `t : ℕ`, and EVERY spectral constraint matrix
`Λ : Fin t → Fin ℓ → ℝ` (`Λ i j ≤ 1`), if `INW^{⊕ t}(Λ)` `(0.99)`-fools width-`3`, length-`n`
standard-order ROBPs, then EVERY tower family `T` satisfying `Λ` has total seed length
`inwXorSeedLen T ≥ (log₂ n)² / 160000` (`Ω(log² n)`). -/
theorem hozaLv25_thm1_8 {ℓ t : ℕ} (hℓ : 4096 ≤ ℓ) {Λ : Fin t → Fin ℓ → ℝ}
    (hΛ1 : ∀ i j, Λ i j ≤ 1) (hfools : INWXorFoolsROBP t ℓ 3 Λ (99 / 100))
    (T : Fin t → INWGraphTower 2 ℓ) (hT : ∀ i : Fin t, SatisfiesConstraint (T i) (Λ i)) :
    (ℓ : ℝ) ^ 2 / 160000 ≤ inwXorSeedLen T := by
  let I : Finset (Fin ℓ) := Finset.univ.filter fun r : Fin ℓ =>
    Nat.log 2 ℓ ≤ r.1 ∧ 4 * (r.1 + 1) ≤ ℓ
  have hcol : ∀ r ∈ I, (ℓ : ℝ) / 20000 ≤ ∑ i : Fin t, Real.logb 2 ((T i).deg r : ℝ) := by
    intro r hr
    rw [Finset.mem_filter] at hr
    by_contra hlt
    push Not at hlt
    obtain ⟨T', B, acc, hT'_sat, _, _, huni, hmiss⟩ :=
      hozaLv25_lemma4_4 hℓ r hr.2.1 hr.2.2 hΛ1 T hT hlt
    have hgen0 : avg (fun z : ∀ i : Fin t, Seed (Fin 2) (extLab ℓ (T' i).deg) ℓ =>
        if run B ⟨0, Nat.succ_pos 2⟩ (inwXorGen T' z) ∈ acc then (1 : ℝ) else 0) = 0 := by
      have hfn : (fun z : ∀ i : Fin t, Seed (Fin 2) (extLab ℓ (T' i).deg) ℓ =>
          if run B ⟨0, Nat.succ_pos 2⟩ (inwXorGen T' z) ∈ acc then (1 : ℝ) else 0) =
          fun _ => 0 := funext fun z => by simpa only [ite_eq_right_iff] using fun h => absurd h (hmiss z)
      rw [hfn]
      unfold avg
      simp
    have hbd := hfools T' hT'_sat B ⟨0, Nat.succ_pos 2⟩ acc
    rw [hgen0, zero_sub, abs_neg] at hbd
    have huni_nn : 0 ≤ uniAccept B ⟨0, Nat.succ_pos 2⟩ acc := by
      unfold uniAccept; exact avg_nonneg fun _ => by split_ifs <;> norm_num
    rw [abs_of_nonneg huni_nn] at hbd
    have hexp_lt : Real.exp (-((2 ^ (ℓ / 4) : ℕ) : ℝ)) < 1 / 100 := by
      have h2_ge : (100 : ℝ) < ((2 ^ (ℓ / 4) : ℕ) : ℝ) := by
        have hnat : 100 < 2 ^ (ℓ / 4) := lt_of_lt_of_le (by decide : 100 < 2 ^ 10)
          (two_pow_le_two_pow (by omega))
        exact_mod_cast hnat
      have hlin : (100 : ℝ) < Real.exp ((2 ^ (ℓ / 4) : ℕ) : ℝ) := by
        linarith [Real.add_one_le_exp ((2 ^ (ℓ / 4) : ℕ) : ℝ)]
      rw [Real.exp_neg, ← one_div]
      exact (div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
    linarith
  have hI_card : (ℓ + 7) / 8 ≤ I.card := by
    have hlog_le : Nat.log 2 ℓ + 4 ≤ ℓ / 64 := by
      have h64k : ∀ k : ℕ, 12 ≤ k → 64 * (k + 4) ≤ 2 ^ k := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk12 : k < 12
          · have hk11 : k = 11 := by omega
            subst hk11
            decide
          · have := ih (by omega); rw [pow_succ', two_mul]; omega
      have h12 : 12 ≤ Nat.log 2 ℓ := Nat.le_log_of_pow_le (by norm_num) (le_trans (by decide) hℓ)
      have := (h64k (Nat.log 2 ℓ) h12).trans (Nat.pow_log_le_self 2 (by omega))
      omega
    let hi := ℓ / 4 - 1
    let lo := Nat.log 2 ℓ
    have heq : { r : Fin ℓ // lo ≤ r.1 ∧ r.1 ≤ hi } ≃ Fin (hi + 1 - lo) :=
      { toFun := fun r => ⟨r.1.1 - lo, by have := r.2; dsimp only [lo, hi] at *; omega⟩
        invFun := fun k => ⟨⟨lo + k.1, by have := k.2; dsimp only [lo, hi] at *; omega⟩,
          Nat.le_add_right _ _, by have := k.2; dsimp only [lo, hi] at *; omega⟩
        left_inv := fun r => Subtype.ext (Fin.ext (by have := r.2; dsimp only; omega))
        right_inv := fun k => Fin.ext (by dsimp only; omega) }
    have hsub : Finset.univ.filter (fun r : Fin ℓ => lo ≤ r.1 ∧ r.1 ≤ hi) ⊆ I := fun r hr => by
      rw [Finset.mem_filter] at hr ⊢
      exact ⟨Finset.mem_univ _, hr.2.1, by dsimp only [hi] at *; omega⟩
    have hcard_f : (Finset.univ.filter fun r : Fin ℓ => lo ≤ r.1 ∧ r.1 ≤ hi).card = hi + 1 - lo := by
      simpa [Fintype.card_subtype] using Fintype.card_congr heq
    have hge := hcard_f ▸ Finset.card_le_card hsub
    dsimp only [hi, lo] at hge
    omega
  have hsum_ge : (ℓ : ℝ) ^ 2 / 160000 ≤
      ∑ i : Fin t, ∑ r : Fin ℓ, Real.logb 2 ((T i).deg r : ℝ) := by
    have hcard_r : (ℓ : ℝ) / 8 ≤ (I.card : ℝ) := by
      have : ℓ ≤ 8 * I.card := by omega
      have : (ℓ : ℝ) ≤ 8 * (I.card : ℝ) := by exact_mod_cast this
      linarith
    have h1 : (I.card : ℝ) * ((ℓ : ℝ) / 20000) ≤
        ∑ r ∈ I, ∑ i : Fin t, Real.logb 2 ((T i).deg r : ℝ) := by
      calc (I.card : ℝ) * ((ℓ : ℝ) / 20000)
          = ∑ _r ∈ I, (ℓ : ℝ) / 20000 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r ∈ I, ∑ i : Fin t, Real.logb 2 ((T i).deg r : ℝ) := Finset.sum_le_sum hcol
    have h2 : ∑ r ∈ I, ∑ i : Fin t, Real.logb 2 ((T i).deg r : ℝ) ≤
        ∑ i : Fin t, ∑ r : Fin ℓ, Real.logb 2 ((T i).deg r : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ =>
        Finset.sum_nonneg fun i _ => Real.logb_nonneg (by norm_num)
          (by exact_mod_cast (T i).deg_pos r)).trans_eq Finset.sum_comm
    calc (ℓ : ℝ) ^ 2 / 160000 = ((ℓ : ℝ) / 8) * ((ℓ : ℝ) / 20000) := by ring
      _ ≤ (I.card : ℝ) * ((ℓ : ℝ) / 20000) := mul_le_mul_of_nonneg_right hcard_r (by positivity)
      _ ≤ ∑ i : Fin t, ∑ r : Fin ℓ, Real.logb 2 ((T i).deg r : ℝ) := h1.trans h2
  refine hsum_ge.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [(T i).seedLen_eq_sum (by norm_num : 0 < 2)]
  exact le_add_of_nonneg_left (Real.logb_nonneg (by norm_num) (by norm_num))

end Width3Barrier

end PNP.HozaLv25SumsetSmallBiasBarrier
