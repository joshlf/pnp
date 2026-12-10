/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CSS16ThresholdNoiseCore
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# CSS '16 Regular LTF Anti-Concentration (`Lemma 4.10`), Critical Index, and Structural `Lemma 4.1`

This module formalizes Section 4.2 and Appendix C of Ruiwen Chen, Rahul Santhanam, and Srikanth
Srinivasan, *Average-Case Lower Bounds and Satisfiability Algorithms for Small Threshold Circuits*
(*CCC 2016*, LIPIcs Vol. 50, pp. 1:1–1:35, `https://doi.org/10.4230/LIPIcs.CCC.2016.1`; ECCC
`TR15-191`), discharging the random-restriction imbalance structural theorem (`Lemma 4.1`) with zero
external black-boxes (zero Berry–Esseen, zero improper Gaussian measure integrals).

## Main Contents and Verified Repairs

1. **Scale-Invariant Fejér Anti-Concentration and 2-Piece Elementary FTC Bound (`Sections 1–2`,
   `[CSS16-P2-E1]`):**
   - Evaluates the real Fejér kernel `K_T(y) = (2 / T) ∫_0^T (1 - u / T) cos(u y) du` via the
     Fundamental Theorem of Calculus (`fejerKernel_eq_intervalIntegral`) and proves
     `K_T(y) ≥ 529 / 576` on `|y| ≤ r` whenever `T r / 2 ≤ 1 / 2` (`fejerKernel_ge_529_div_576`).
   - Proves `0 < cos z ≤ 1 - (11 / 24) z^2 ≤ exp(-z^2 / 3)` on `|z| ≤ 1`
     (`cos_le_exp_neg_sq_div_three`) and bounds `∫_0^T exp(-c_w u^2) du ≤ (1 + 1/(2 e)) / √c_w` by
     splitting at `c_w^{-1/2}` and applying elementary FTC to `√c_w u exp(-c_w u^2)`
     (`two_piece_ftc_gaussian_bound`).
   - Chooses the dimensionally scale-invariant bandwidth `T = min(1 / (ε ‖w‖_2), 2 / |J|)` (`|J| = 2r`)
     to prove **`Lemma 4.10` (`css16_lemma_4_10_fejer_anticonc`)**:
     `Pr_x[⟨w, x⟩ ∈ J] ≤ 5 (|J| / (2 ‖w‖_2) + ε)` for every `ε`-regular `w` with `‖w‖_2 > 0`, paired
     with the finite scaling counterexample `css16_fejer_unscaled_bandwidth_counterexample` refuting
     the unscaled formula `min(1 / ε, 2 ‖w‖_2 / |J|)` at `w = (100, 100, 100, 100), J = [-100, 100]`.
2. **Rademacher Hoeffding (`Theorem 2.21`), Imbalance (`Definition 2.22`), and Regular Case
   (`Lemma 4.11`, `Section 3`):**
   - Proves `cosh z ≤ exp(z^2 / 2)` (`cosh_le_exp_sq_div_two`), one-sided and two-sided Rademacher
     Hoeffding (`css16_theorem_2_21_rademacher_hoeffding`), constant approximation of `t`-imbalanced
     gates (`imbalanced_gate_const_approx`), and **`Lemma 4.11` (`css16_lemma_4_11_regular_case`)**.
3. **Critical-Index Decomposition, Repaired `Proposition 4.12` (`[CSS16-P2-E2]`), and `Lemma 4.1`
   (`Section 4`):**
   - Repairs Appendix C `Proposition 4.12` (`css16_proposition_4_12_repaired`) under `0 < ε ≤ 1 / 9`
     with off-by-one step `idx_{j+1} = idx_j + L'_0 + 1`, establishing strict `1 / 3` geometric
     decay (`|w_{idx_{j+1}}| ≤ |w_{idx_j}| / 3`) and unique interval landing (`≤ 2^{-r}`), paired
     with `css16_prop_4_12_two_thirds_typo_refuted_at_r3` and `css16_prop_4_12_eps_half_decay_fails`.
   - Proves **`Lemma 4.1` (`css16_lemma_4_1`)**: for every `φ : LTFGate n` and `0 < p ≤ 1`,
     `Pr_{ρ ∼ R_p^n}[φ|_ρ is p^{-1/16}-balanced] ≤ 22 · p^{1/8}`.

## References

- Ruiwen Chen, Rahul Santhanam, and Srikanth Srinivasan (2016), *Average-Case Lower Bounds and
  Satisfiability Algorithms for Small Threshold Circuits*, *CCC 2016*, LIPIcs Vol. 50, pp. 1:1–1:35
  (`https://doi.org/10.4230/LIPIcs.CCC.2016.1`).
- Ilias Diakonikolas, Parikshit Gopalan, Ragesh Jaiswal, Rocco A. Servedio, and Emanuele Viola
  (2010), *Bounded independence fools halfspaces*, *SIAM J. Comput.* 39(8):3441–3462
  (`https://doi.org/10.1137/100783030`).
-/

set_option autoImplicit false

namespace PNP.CSS16LTFRegularAntiConcCore

open scoped BigOperators
open Classical
open Finset
open PNP.KOS04PeresHalfspaceNoiseCore
open PNP.CSS16ThresholdNoiseCore

/-! ## Section 1: Elementary Fejér Kernel, Cosine-Exponential, and 2-Piece FTC Bounds -/

/-- Rewrite `if P then a else b` to `a` when `P` holds. -/
theorem ite_true_of {α : Type} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  simp [h]

/-- Rewrite `if P then a else b` to `b` when `¬ P` holds. -/
theorem ite_false_of {α : Type} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  simp [h]

/-- Monotonicity of finite products of nonnegative real numbers. -/
theorem finset_prod_le_prod_nonneg {ι : Type} (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
      have hga : 0 ≤ g a := hfa.trans (hle a (Finset.mem_insert_self a s))
      have hfs : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul (hle a (Finset.mem_insert_self a s))
        (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hle i (Finset.mem_insert_of_mem hi))) hfs hga

/-- The real Fejér kernel `K_T(y) = (sin(T y / 2) / (T y / 2))^2` (with continuous value `1` at
`y = 0`). -/
noncomputable def fejerKernel (T y : ℝ) : ℝ :=
  if y = 0 then 1 else (Real.sin (T * y / 2) / (T * y / 2)) ^ 2

/-- `fejerKernel T y` is nonnegative for all `T, y : ℝ`. -/
theorem fejerKernel_nonneg (T y : ℝ) : 0 ≤ fejerKernel T y := by
  unfold fejerKernel
  split_ifs
  · norm_num
  · exact sq_nonneg _

/-- On `0 < |z| ≤ 1 / 2`, `(sin z / z)^2 ≥ (23 / 24)^2 = 529 / 576`. -/
theorem sin_div_sq_ge_of_abs_le_half {z : ℝ} (hz : |z| ≤ 1 / 2) (hne : z ≠ 0) :
    (529 / 576 : ℝ) ≤ (Real.sin z / z) ^ 2 := by
  have hpos_case : ∀ u : ℝ, 0 < u → u ≤ 1 / 2 → (529 / 576 : ℝ) ≤ (Real.sin u / u) ^ 2 := by
    intro u hu0 hu_half
    have hsin : u - u ^ 3 / 6 ≤ Real.sin u := Real.sin_ge_sub_cube hu0.le
    have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
    have hlow : (23 / 24 : ℝ) * u ≤ Real.sin u := by nlinarith
    have hdiv : (23 / 24 : ℝ) ≤ Real.sin u / u := by
      rw [le_div_iff₀ hu0]
      exact hlow
    have hsq : (23 / 24 : ℝ) ^ 2 ≤ (Real.sin u / u) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hdiv 2
    norm_num at hsq
    exact hsq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hu0 : 0 < -z := by linarith
    have hu_half : -z ≤ 1 / 2 := by
      rw [abs_of_neg hlt] at hz
      exact hz
    have h1 := hpos_case (-z) hu0 hu_half
    have heven : Real.sin (-z) / (-z) = Real.sin z / z := by
      rw [Real.sin_neg, neg_div_neg_eq]
    rwa [heven] at h1
  · rw [abs_of_pos hgt] at hz
    exact hpos_case z hgt hz

/-- Lower bound `K_T(y) ≥ 529 / 576` on `|y| ≤ r` whenever `0 < T` and `T r / 2 ≤ 1 / 2`. -/
theorem fejerKernel_ge_529_div_576 {T y r : ℝ} (hT : 0 < T) (hy : |y| ≤ r)
    (hTr : T * r / 2 ≤ 1 / 2) :
    (529 / 576 : ℝ) ≤ fejerKernel T y := by
  unfold fejerKernel
  split_ifs with hy0
  · norm_num
  · have hne : T * y / 2 ≠ 0 := by
      have hTne : T ≠ 0 := hT.ne'
      intro h
      apply hy0
      have hTy : T * y = 0 := by linarith
      exact (mul_eq_zero.mp hTy).resolve_left hTne
    have habs : |T * y / 2| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hT, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hmul : T * |y| ≤ T * r := mul_le_mul_of_nonneg_left hy hT.le
      linarith
    exact sin_div_sq_ge_of_abs_le_half habs hne

/-- On `|z| ≤ 1`, `0 < cos z ≤ 1 - (11 / 24) z^2 ≤ exp(-z^2 / 3)`. -/
theorem cos_le_exp_neg_sq_div_three {z : ℝ} (hz : |z| ≤ 1) :
    0 < Real.cos z ∧
      Real.cos z ≤ 1 - (11 / 24 : ℝ) * z ^ 2 ∧
      1 - (11 / 24 : ℝ) * z ^ 2 ≤ Real.exp (- z ^ 2 / 3) := by
  have hz2 : z ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg z]
  have hcos_pos : 0 < Real.cos z := by
    have hlow := Real.one_sub_sq_div_two_le_cos (x := z)
    linarith
  have hcos_poly : Real.cos z ≤ 1 - (11 / 24 : ℝ) * z ^ 2 := by
    set a : ℝ := |z|
    have ha0 : 0 ≤ a := abs_nonneg z
    have hmono : ∫ t in (0 : ℝ)..a, (- Real.sin t) ≤
        ∫ t in (0 : ℝ)..a, (- t + t ^ 3 / 6) := by
      refine intervalIntegral.integral_mono_on ha0
        (Real.continuous_sin.neg.intervalIntegrable 0 a)
        ((continuous_id.neg.add ((continuous_pow 3).div_const 6)).intervalIntegrable 0 a)
        (fun t ht => ?_)
      have hs := Real.sin_ge_sub_cube ht.1
      linarith
    have hcos_ftc : ∫ t in (0 : ℝ)..a, (- Real.sin t) = Real.cos a - 1 := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) a, HasDerivAt Real.cos (- Real.sin t) t :=
        fun t _ => Real.hasDerivAt_cos t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Real.continuous_sin.neg.intervalIntegrable 0 a), Real.cos_zero]
    have hpoly_ftc : ∫ t in (0 : ℝ)..a, (- t + t ^ 3 / 6) = - a ^ 2 / 2 + a ^ 4 / 24 := by
      let P : ℝ → ℝ := fun t => - (t ^ 2 / 2) + t ^ 4 / 24
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) a, HasDerivAt P (- t + t ^ 3 / 6) t := by
        intro t _
        have hd1 := ((hasDerivAt_pow 2 t).div_const 2).neg
        have hd2 := (hasDerivAt_pow 4 t).div_const 24
        refine (hd1.add hd2).congr_deriv ?_
        norm_num
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.neg.add ((continuous_pow 3).div_const 6)).intervalIntegrable 0 a)]
      dsimp [P]
      ring
    have hcosa : Real.cos a = Real.cos z := Real.cos_abs z
    have ha2 : a ^ 2 = z ^ 2 := sq_abs z
    have ha4 : a ^ 4 = z ^ 4 := by
      calc a ^ 4 = (a ^ 2) ^ 2 := by ring
        _ = (z ^ 2) ^ 2 := by rw [ha2]
        _ = z ^ 4 := by ring
    rw [hcos_ftc, hpoly_ftc, hcosa, ha2, ha4] at hmono
    have hz4 : z ^ 4 ≤ z ^ 2 := by nlinarith [sq_nonneg z]
    linarith
  have hexp_le : 1 - (11 / 24 : ℝ) * z ^ 2 ≤ Real.exp (- z ^ 2 / 3) := by
    have hstep1 : 1 - (11 / 24 : ℝ) * z ^ 2 ≤ - z ^ 2 / 3 + 1 := by
      nlinarith [sq_nonneg z]
    exact hstep1.trans (Real.add_one_le_exp (- z ^ 2 / 3))
  exact ⟨hcos_pos, hcos_poly, hexp_le⟩

/-- **Real Fejér Integral Identity (`fejerKernel_eq_intervalIntegral`):** for every `T > 0` and
`y : ℝ`, `K_T(y) = (2 / T) ∫_0^T (1 - u / T) cos(u y) du`. -/
theorem fejerKernel_eq_intervalIntegral {T : ℝ} (hT : 0 < T) (y : ℝ) :
    fejerKernel T y =
      (2 / T) * ∫ u in (0 : ℝ)..T, (1 - u / T) * Real.cos (u * y) := by
  have hTne : T ≠ 0 := hT.ne'
  by_cases hy : y = 0
  · subst hy
    simp only [fejerKernel, ite_true, mul_zero, Real.cos_zero, mul_one]
    let F : ℝ → ℝ := fun u => u - u ^ 2 / (2 * T)
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F (1 - u / T) u := by
      intro u _
      have hd1 := hasDerivAt_id' u
      have hd2 := (hasDerivAt_pow 2 u).div_const (2 * T)
      refine (hd1.sub hd2).congr_deriv ?_
      dsimp
      norm_num
      field_simp
    have hint : IntervalIntegrable (fun u : ℝ => 1 - u / T) MeasureTheory.volume 0 T :=
      (continuous_const.sub (continuous_id.div_const T)).intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    field_simp
    ring
  · unfold fejerKernel
    rw [ite_false_of hy]
    let F : ℝ → ℝ := fun u =>
      (1 - u / T) * (Real.sin (u * y) / y) - Real.cos (u * y) / (T * y ^ 2)
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt F ((1 - u / T) * Real.cos (u * y)) u := by
      intro u _
      have hlin := (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id' u).div_const T)
      have hmul_y := (hasDerivAt_id' u).mul_const y
      have hsin := (hmul_y.sin).div_const y
      have hcos := (hmul_y.cos).div_const (T * y ^ 2)
      refine ((hlin.mul hsin).sub hcos).congr_deriv ?_
      dsimp
      field_simp
      ring
    have hint : IntervalIntegrable (fun u : ℝ => (1 - u / T) * Real.cos (u * y))
        MeasureTheory.volume 0 T :=
      ((continuous_const.sub (continuous_id.div_const T)).mul
        (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    have hhalf := Real.sin_sq_eq_half_sub (T * y / 2)
    have h2 : 2 * (T * y / 2) = T * y := by ring
    rw [h2] at hhalf
    have h1_sub_cos : 1 - Real.cos (T * y) = 2 * Real.sin (T * y / 2) ^ 2 := by
      linarith
    simp only [zero_div, sub_zero, zero_mul, Real.sin_zero, mul_zero, Real.cos_zero,
      div_self hTne, sub_self]
    have hdiff : 0 - Real.cos (T * y) / (T * y ^ 2) - (0 - 1 / (T * y ^ 2)) =
        (1 - Real.cos (T * y)) / (T * y ^ 2) := by ring
    rw [hdiff, h1_sub_cos]
    field_simp

/-- Elementary FTC lower bound `5 / 2 ≤ exp 1` obtained by integrating `1 + t ≤ exp t` on `[0, 1]`.
-/
theorem exp_one_ge_five_halves : (5 / 2 : ℝ) ≤ Real.exp 1 := by
  have hmono : ∫ t in (0 : ℝ)..1, (1 + t) ≤ ∫ t in (0 : ℝ)..1, Real.exp t := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_const.add continuous_id).intervalIntegrable 0 1)
      (Real.continuous_exp.intervalIntegrable 0 1) (fun t _ => ?_)
    linarith [Real.add_one_le_exp t]
  have hpoly : ∫ t in (0 : ℝ)..1, (1 + t) = 3 / 2 := by
    let P : ℝ → ℝ := fun t => t + t ^ 2 / 2
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt P (1 + t) t := by
      intro t _
      have hd1 := hasDerivAt_id' t
      have hd2 := (hasDerivAt_pow 2 t).div_const 2
      refine (hd1.add hd2).congr_deriv ?_
      dsimp
      norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.add continuous_id).intervalIntegrable 0 1)]
    dsimp [P]
    norm_num
  have hexp : ∫ t in (0 : ℝ)..1, Real.exp t = Real.exp 1 - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => Real.hasDerivAt_exp t) (Real.continuous_exp.intervalIntegrable 0 1)]
    simp
  linarith

/-- **2-Piece Elementary FTC Gaussian Bound (`[CSS16-P2-E1]`):** for every `c_w > 0` and `T ≥ 0`,
`∫_0^T exp(-c_w u^2) du ≤ (1 + 1 / (2 e)) / √c_w`, proved strictly via elementary FTC on `[0, a]`
and `[a, T]` (`a = 1 / √c_w`) with zero improper `MeasureTheory` Gaussian integrals. -/
theorem two_piece_ftc_gaussian_bound {c_w T : ℝ} (hc : 0 < c_w) (hT : 0 ≤ T) :
    ∫ u in (0 : ℝ)..T, Real.exp (- c_w * u ^ 2) ≤
      (1 + 1 / (2 * Real.exp 1)) / Real.sqrt c_w := by
  set s : ℝ := Real.sqrt c_w
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hc
  set a : ℝ := 1 / s
  have ha_pos : 0 < a := by positivity
  have hexp_cont : Continuous (fun u : ℝ => Real.exp (- c_w * u ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  have h1_bound : ∀ b : ℝ, 0 ≤ b → ∫ u in (0 : ℝ)..b, Real.exp (- c_w * u ^ 2) ≤ b := by
    intro b hb
    have hle : ∫ u in (0 : ℝ)..b, Real.exp (- c_w * u ^ 2) ≤ ∫ _u in (0 : ℝ)..b, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on hb (hexp_cont.intervalIntegrable 0 b)
        (continuous_const.intervalIntegrable 0 b) (fun u _ => ?_)
      rw [Real.exp_le_one_iff]
      have : 0 ≤ c_w * u ^ 2 := by positivity
      linarith
    have hconst : ∫ _u in (0 : ℝ)..b, (1 : ℝ) = b := by simp
    linarith
  have he1_pos : 0 < 1 / (2 * Real.exp 1) := by positivity
  by_cases hTa : T ≤ a
  · calc ∫ u in (0 : ℝ)..T, Real.exp (- c_w * u ^ 2)
        ≤ T := h1_bound T hT
      _ ≤ a := hTa
      _ ≤ (1 + 1 / (2 * Real.exp 1)) * a := by nlinarith
      _ = (1 + 1 / (2 * Real.exp 1)) / s := by dsimp [a]; ring
  · have haT' : a ≤ T := (not_le.mp hTa).le
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hexp_cont.intervalIntegrable 0 a) (hexp_cont.intervalIntegrable a T)).symm
    rw [hsplit]
    have hpiece1 : ∫ u in (0 : ℝ)..a, Real.exp (- c_w * u ^ 2) ≤ a := h1_bound a ha_pos.le
    have htail_cont : Continuous (fun u : ℝ => s * u * Real.exp (- c_w * u ^ 2)) :=
      (continuous_const.mul continuous_id).mul hexp_cont
    have hpiece2_dom : ∫ u in a..T, Real.exp (- c_w * u ^ 2) ≤
        ∫ u in a..T, s * u * Real.exp (- c_w * u ^ 2) := by
      refine intervalIntegral.integral_mono_on haT' (hexp_cont.intervalIntegrable a T)
        (htail_cont.intervalIntegrable a T) (fun u hu => ?_)
      have hau : a ≤ u := hu.1
      have hsu : 1 ≤ s * u := by
        have h1 : s * a = 1 := by
          dsimp [a]
          exact mul_one_div_cancel hs_pos.ne'
        nlinarith
      have hexp_nn : 0 ≤ Real.exp (- c_w * u ^ 2) := (Real.exp_pos _).le
      nlinarith
    let G : ℝ → ℝ := fun u => - (a / 2) * Real.exp (- c_w * u ^ 2)
    have hcs_eq : c_w * a = s := by
      dsimp [a, s]
      have hsq : Real.sqrt c_w * Real.sqrt c_w = c_w := Real.mul_self_sqrt hc.le
      field_simp
      linarith
    have hG_deriv : ∀ u ∈ Set.uIcc a T,
        HasDerivAt G (s * u * Real.exp (- c_w * u ^ 2)) u := by
      intro u _
      have hquad := (hasDerivAt_pow 2 u).const_mul (- c_w)
      have hexp_d := hquad.exp
      refine (hexp_d.const_mul (- (a / 2))).congr_deriv ?_
      calc - (a / 2) * (Real.exp (- c_w * u ^ 2) * (- c_w * ((2 : ℕ) * u ^ (2 - 1))))
          = (c_w * a) * u * Real.exp (- c_w * u ^ 2) := by norm_num; ring
        _ = s * u * Real.exp (- c_w * u ^ 2) := by rw [hcs_eq]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
      (htail_cont.intervalIntegrable a T)
    have hca2 : - c_w * a ^ 2 = -1 := by
      have hrew : - c_w * a ^ 2 = - ((c_w * a) * a) := by ring
      rw [hrew, hcs_eq]
      dsimp [a]
      have : s * (1 / s) = 1 := mul_one_div_cancel hs_pos.ne'
      linarith
    have hG_bound : G T - G a ≤ a / (2 * Real.exp 1) := by
      dsimp [G]
      rw [hca2, Real.exp_neg]
      have hexpT_pos : 0 < Real.exp (- c_w * T ^ 2) := Real.exp_pos _
      have hrew : a / (2 * Real.exp 1) = (a / 2) * (Real.exp 1)⁻¹ := by ring
      rw [hrew]
      nlinarith
    have hpiece2 : ∫ u in a..T, Real.exp (- c_w * u ^ 2) ≤ a / (2 * Real.exp 1) :=
      hpiece2_dom.trans (hftc.le.trans hG_bound)
    calc (∫ u in (0 : ℝ)..a, Real.exp (- c_w * u ^ 2)) +
          (∫ u in a..T, Real.exp (- c_w * u ^ 2))
        ≤ a + a / (2 * Real.exp 1) := add_le_add hpiece1 hpiece2
      _ = (1 + 1 / (2 * Real.exp 1)) / s := by
          dsimp [a]
          ring

/-! ## Section 2: Scale-Invariant Fejér Anti-Concentration (`Lemma 4.10`, `[CSS16-P2-E1]`) -/

/-- A weight vector `w : Fin n → ℝ` is `ε`-regular if `|w_i| ≤ ε · ‖w‖_2` for every coordinate `i`.
-/
def IsEpsRegular {n : ℕ} (w : Fin n → ℝ) (ε : ℝ) : Prop :=
  ∀ i : Fin n, |w i| ≤ ε * Real.sqrt (∑ j : Fin n, w j ^ 2)

/-- Summing `sin(u · ⟨w, x⟩)` over the cube vanishes by the antipodal involution `x ↦ !x`. -/
theorem sum_sin_linForm_eq_zero {n : ℕ} (w : Fin n → ℝ) (u : ℝ) :
    ∑ x : Cube n, Real.sin (u * linForm w x) = 0 := by
  let allTrue : Cube n := fun _ => true
  have hflip := sum_flip allTrue (fun x => Real.sin (u * linForm w x))
  have hlin : ∀ x : Cube n,
      linForm w (KOS04PeresHalfspaceNoiseCore.flip x allTrue) = - linForm w x := by
    intro x
    unfold linForm
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp [KOS04PeresHalfspaceNoiseCore.flip, allTrue]
    rw [Bool.xor_true, sgn_not]
    ring
  simp only [hlin, mul_neg, Real.sin_neg, Finset.sum_neg_distrib] at hflip
  linarith

/-- Summing `cos(u · ⟨w, x⟩)` over the cube factors as `2^n · ∏_j cos(u w_j)`. -/
theorem sum_cos_linForm_eq_prod {n : ℕ} (w : Fin n → ℝ) (u : ℝ) :
    ∑ x : Cube n, Real.cos (u * linForm w x) =
      2 ^ n * ∏ j : Fin n, Real.cos (u * w j) := by
  induction n with
  | zero =>
      have hcard : Fintype.card (Cube 0) = 1 := by simp [Cube]
      have hlin0 : ∀ x : Cube 0, linForm w x = 0 := fun _ => by simp [linForm]
      simp [hlin0]
  | succ n ih =>
      let splitEquiv : Cube (n + 1) ≃ (Cube n × Bool) :=
        { toFun := fun x => (Fin.init x, x (Fin.last n))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun x => Fin.snoc_init_self x
          right_inv := fun ⟨y, b⟩ => by simp }
      have hbij : ∑ x : Cube (n + 1), Real.cos (u * linForm w x) =
          ∑ p : Cube n × Bool, Real.cos (u * linForm w (Fin.snoc p.1 p.2)) :=
        Fintype.sum_equiv splitEquiv _ _ (fun x => by
          change Real.cos (u * linForm w x) =
            Real.cos (u * linForm w (Fin.snoc (Fin.init x) (x (Fin.last n))))
          rw [Fin.snoc_init_self])
      rw [hbij, Fintype.sum_prod_type]
      let wInit : Fin n → ℝ := fun i => w i.castSucc
      have hsnoc : ∀ (y : Cube n) (b : Bool),
          linForm w (Fin.snoc y b) = linForm wInit y + w (Fin.last n) * sgn b := by
        intro y b
        unfold linForm
        rw [Fin.sum_univ_castSucc]
        simp [wInit]
      have hbool : ∀ y : Cube n,
          ∑ b : Bool, Real.cos (u * linForm w (Fin.snoc y b)) =
            2 * Real.cos (u * w (Fin.last n)) * Real.cos (u * linForm wInit y) := by
        intro y
        simp only [Fintype.sum_bool, hsnoc, sgn_true, sgn_false, mul_neg, mul_one, mul_add]
        rw [Real.cos_add, Real.cos_add, Real.cos_neg, Real.sin_neg]
        ring
      simp only [hbool, ← Finset.mul_sum, ih wInit, Fin.prod_univ_castSucc]
      dsimp [wInit]
      ring

/-- Shifted cosine average `(1 / 2^n) ∑_x cos(u (⟨w, x⟩ - c)) = cos(u c) ∏_j cos(u w_j)`. -/
theorem avg_cos_linForm_sub {n : ℕ} (w : Fin n → ℝ) (u c : ℝ) :
    (∑ x : Cube n, Real.cos (u * (linForm w x - c))) / 2 ^ n =
      Real.cos (u * c) * ∏ j : Fin n, Real.cos (u * w j) := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hpt : ∀ x : Cube n,
      Real.cos (u * (linForm w x - c)) =
        Real.cos (u * linForm w x) * Real.cos (u * c) +
          Real.sin (u * linForm w x) * Real.sin (u * c) := by
    intro x
    rw [mul_sub, Real.cos_sub]
  simp only [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, sum_sin_linForm_eq_zero, zero_mul,
    add_zero, sum_cos_linForm_eq_prod]
  field_simp

/-- Scale-invariant Fejér bandwidth `T(w, ε, r) = min(1 / (ε ‖w‖_2), 1 / r)` for `J = [c - r, c + r]`
(`|J| = 2 r > 0`, i.e. `2 / |J| = 1 / r`), with continuous limit `1 / (ε ‖w‖_2)` at `r = 0`. -/
noncomputable def fejerBandwidth {n : ℕ} (w : Fin n → ℝ) (ε r : ℝ) : ℝ :=
  let normW := Real.sqrt (∑ i : Fin n, w i ^ 2)
  if r ≤ 0 then 1 / (ε * normW) else min (1 / (ε * normW)) (1 / r)

/-- Exact scale invariance `fejerBandwidth (α • w) ε (α r) = α⁻¹ · fejerBandwidth w ε r` for all
`α > 0`. -/
theorem fejerBandwidth_scale_invariant {n : ℕ} (w : Fin n → ℝ) {ε r α : ℝ}
    (hα : 0 < α) (hr : 0 < r) :
    fejerBandwidth (fun i => α * w i) ε (α * r) =
      (1 / α) * fejerBandwidth w ε r := by
  have hα_ne : α ≠ 0 := hα.ne'
  have hnorm : Real.sqrt (∑ i : Fin n, (α * w i) ^ 2) =
      α * Real.sqrt (∑ i : Fin n, w i ^ 2) := by
    have hpull : ∑ i : Fin n, (α * w i) ^ 2 = α ^ 2 * ∑ i : Fin n, w i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hpull, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
  have hαr : ¬ (α * r ≤ 0) := not_le.mpr (mul_pos hα hr)
  have hr' : ¬ (r ≤ 0) := not_le.mpr hr
  unfold fejerBandwidth
  dsimp only
  rw [ite_false_of hαr, ite_false_of hr', hnorm]
  have h1 : 1 / (ε * (α * Real.sqrt (∑ i : Fin n, w i ^ 2))) =
      (1 / α) * (1 / (ε * Real.sqrt (∑ i : Fin n, w i ^ 2))) := by
    field_simp
  have h2 : 1 / (α * r) = (1 / α) * (1 / r) := by
    field_simp
  rw [h1, h2, mul_min_of_nonneg _ _ (by positivity)]

/-- **Finite Scaling Counterexample (`[CSS16-P2-E1]`,
`css16_fejer_unscaled_bandwidth_counterexample`):**
At `n = 4`, `w = (100, 100, 100, 100)` (`‖w‖_2 = 200`), `ε = 1 / 2`, and `J = [-100, 100]`
(`|J| = 200`, `r = 100`), `w` is `(1 / 2)`-regular, yet the dimensionally unscaled bandwidth
`T_bad = min(1 / ε, 2 ‖w‖_2 / |J|) = 2` violates BOTH `|T_bad · w_0| ≤ 1` (`200 > 1`) and
`T_bad · r / 2 ≤ 1 / 2` (`100 > 1 / 2`), whereas `fejerBandwidth w ε r = 1 / 100` satisfies both
invariants cleanly. -/
theorem css16_fejer_unscaled_bandwidth_counterexample :
    let w : Fin 4 → ℝ := fun _ => 100
    let ε : ℝ := 1 / 2
    let r : ℝ := 100
    let normW : ℝ := Real.sqrt (∑ i : Fin 4, w i ^ 2)
    let T_bad : ℝ := min (1 / ε) (2 * normW / (2 * r))
    let T_good : ℝ := fejerBandwidth w ε r
    IsEpsRegular w ε ∧
      normW = 200 ∧
      T_bad = 2 ∧
      ¬ (|T_bad * w 0| ≤ 1) ∧
      ¬ (T_bad * r / 2 ≤ 1 / 2) ∧
      T_good = 1 / 100 ∧
      |T_good * w 0| ≤ 1 ∧
      T_good * r / 2 ≤ 1 / 2 := by
  dsimp only
  have hsum : ∑ _i : Fin 4, (100 : ℝ) ^ 2 = 40000 := by norm_num
  have hsqrt : Real.sqrt 40000 = (200 : ℝ) := by
    have : (40000 : ℝ) = 200 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hsum, hsqrt]
    norm_num
  · rw [hsum, hsqrt]
  · rw [hsum, hsqrt]
    norm_num
  · rw [hsum, hsqrt]
    norm_num
  · rw [hsum, hsqrt]
    norm_num
  · unfold fejerBandwidth
    dsimp only
    rw [hsum, hsqrt]
    norm_num
  · unfold fejerBandwidth
    dsimp only
    rw [hsum, hsqrt]
    norm_num
  · unfold fejerBandwidth
    dsimp only
    rw [hsum, hsqrt]
    norm_num

/-- **CSS '16 `Lemma 4.10` (`[CSS16-P2-E1]`, `css16_lemma_4_10_fejer_anticonc`):**
For every `ε`-regular weight vector `w : Fin n → ℝ` with `‖w‖_2 > 0`, `ε > 0`, center `c : ℝ`,
and half-width `r ≥ 0` (`J = [c - r, c + r]`, `|J| = 2 r`),
`Pr_x[⟨w, x⟩ ∈ [c - r, c + r]] ≤ 5 · (|J| / (2 ‖w‖_2) + ε)`. -/
theorem css16_lemma_4_10_fejer_anticonc {n : ℕ} {w : Fin n → ℝ} {ε : ℝ}
    (hnorm_pos : 0 < Real.sqrt (∑ i : Fin n, w i ^ 2)) (hε : 0 < ε)
    (hreg : IsEpsRegular w ε) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∑ x : Cube n,
        if linForm w x ∈ Set.Icc (c - r) (c + r) then (1 : ℝ) else 0) / 2 ^ n ≤
      5 * ((2 * r) / (2 * Real.sqrt (∑ i : Fin n, w i ^ 2)) + ε) := by
  set normW : ℝ := Real.sqrt (∑ i : Fin n, w i ^ 2)
  have hnorm_sq : normW ^ 2 = ∑ i : Fin n, w i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (w i)))
  have hsum_pos : 0 < ∑ i : Fin n, w i ^ 2 := by nlinarith
  set T : ℝ := fejerBandwidth w ε r
  have hT_pos : 0 < T := by
    unfold T fejerBandwidth
    dsimp only
    split_ifs with hr0
    · positivity
    · have hr_pos : 0 < r := not_le.mp hr0
      exact lt_min (by positivity) (by positivity)
  have hT_le_eps : T ≤ 1 / (ε * normW) := by
    unfold T fejerBandwidth
    dsimp only
    split_ifs
    · exact le_refl _
    · exact min_le_left _ _
  have hTr_half : T * r / 2 ≤ 1 / 2 := by
    unfold T fejerBandwidth
    dsimp only
    split_ifs with hr0
    · have hr_eq : r = 0 := le_antisymm hr0 hr
      rw [hr_eq]
      norm_num
    · have hr_pos : 0 < r := not_le.mp hr0
      have hle : min (1 / (ε * normW)) (1 / r) ≤ 1 / r := min_le_right _ _
      have hmul : min (1 / (ε * normW)) (1 / r) * r ≤ 1 := by
        calc min (1 / (ε * normW)) (1 / r) * r
            ≤ (1 / r) * r := mul_le_mul_of_nonneg_right hle hr
          _ = 1 := one_div_mul_cancel hr_pos.ne'
      linarith
  -- Step 1: Pointwise majorization of the interval indicator by `(576 / 529) * fejerKernel T`.
  have hpt_ind : ∀ x : Cube n,
      (529 / 576 : ℝ) * (if linForm w x ∈ Set.Icc (c - r) (c + r) then (1 : ℝ) else 0) ≤
        fejerKernel T (linForm w x - c) := by
    intro x
    split_ifs with hx
    · rw [mul_one]
      have habs : |linForm w x - c| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact fejerKernel_ge_529_div_576 hT_pos habs hTr_half
    · rw [mul_zero]
      exact fejerKernel_nonneg T _
  -- Step 2: Average over `Cube n` and interchange the finite sum with `∫_0^T`.
  have h2_pos : (0 : ℝ) < 2 ^ n := by positivity
  have hprob_le_fejer :
      (529 / 576 : ℝ) *
        ((∑ x : Cube n, if linForm w x ∈ Set.Icc (c - r) (c + r) then (1 : ℝ) else 0) / 2 ^ n) ≤
      (2 / T) * ∫ u in (0 : ℝ)..T,
        (1 - u / T) * (Real.cos (u * c) * ∏ j : Fin n, Real.cos (u * w j)) := by
    rw [← mul_div_assoc, Finset.mul_sum]
    have hsum_le : (∑ x : Cube n,
        (529 / 576 : ℝ) * (if linForm w x ∈ Set.Icc (c - r) (c + r) then (1 : ℝ) else 0)) / 2 ^ n ≤
        (∑ x : Cube n, fejerKernel T (linForm w x - c)) / 2 ^ n :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => hpt_ind x)) h2_pos.le
    refine hsum_le.trans (le_of_eq ?_)
    simp only [fejerKernel_eq_intervalIntegral hT_pos]
    rw [← Finset.mul_sum, mul_div_assoc]
    congr 1
    have hint_x : ∀ x ∈ (Finset.univ : Finset (Cube n)),
        IntervalIntegrable (fun u : ℝ => (1 - u / T) * Real.cos (u * (linForm w x - c)))
          MeasureTheory.volume 0 T := fun x _ =>
      ((continuous_const.sub (continuous_id.div_const T)).mul
        (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 T
    rw [← intervalIntegral.integral_finsetSum hint_x, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    rw [← Finset.mul_sum, mul_div_assoc, avg_cos_linForm_sub]
  -- Step 3: Bound the integrand on `[0, T]` by `exp(- (‖w‖_2^2 / 3) u^2)`.
  set c_w : ℝ := normW ^ 2 / 3
  have hcw_pos : 0 < c_w := by positivity
  have hint_prod : Continuous (fun u : ℝ =>
      (1 - u / T) * (Real.cos (u * c) * ∏ j : Fin n, Real.cos (u * w j))) := by
    refine (continuous_const.sub (continuous_id.div_const T)).mul
      ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).mul ?_)
    exact continuous_finsetProd Finset.univ (fun j _ =>
      Real.continuous_cos.comp (continuous_id.mul continuous_const))
  have hint_exp : Continuous (fun u : ℝ => Real.exp (- c_w * u ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  have hint_bound :
      ∫ u in (0 : ℝ)..T,
        (1 - u / T) * (Real.cos (u * c) * ∏ j : Fin n, Real.cos (u * w j)) ≤
      ∫ u in (0 : ℝ)..T, Real.exp (- c_w * u ^ 2) := by
    refine intervalIntegral.integral_mono_on hT_pos.le
      (hint_prod.intervalIntegrable 0 T) (hint_exp.intervalIntegrable 0 T) (fun u hu => ?_)
    have hu0 : 0 ≤ u := hu.1
    have huT : u ≤ T := hu.2
    have htri1 : 0 ≤ 1 - u / T := by
      rw [sub_nonneg, div_le_one hT_pos]
      exact huT
    have htri2 : 1 - u / T ≤ 1 := by
      have : 0 ≤ u / T := div_nonneg hu0 hT_pos.le
      linarith
    have hprod_pos : ∀ j : Fin n,
        0 ≤ Real.cos (u * w j) ∧ Real.cos (u * w j) ≤ Real.exp (- (u * w j) ^ 2 / 3) := by
      intro j
      have huw : |u * w j| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hu0]
        calc u * |w j|
            ≤ T * (ε * normW) :=
              mul_le_mul huT (hreg j) (abs_nonneg _) hT_pos.le
          _ ≤ (1 / (ε * normW)) * (ε * normW) :=
              mul_le_mul_of_nonneg_right hT_le_eps (by positivity)
          _ = 1 := one_div_mul_cancel (by positivity)
      obtain ⟨hc1, hc2, hc3⟩ := cos_le_exp_neg_sq_div_three huw
      exact ⟨hc1.le, hc2.trans hc3⟩
    have hprod_exp : ∏ j : Fin n, Real.cos (u * w j) ≤ Real.exp (- c_w * u ^ 2) := by
      calc ∏ j : Fin n, Real.cos (u * w j)
          ≤ ∏ j : Fin n, Real.exp (- (u * w j) ^ 2 / 3) :=
            finset_prod_le_prod_nonneg Finset.univ
              (fun j _ => (hprod_pos j).1) (fun j _ => (hprod_pos j).2)
        _ = Real.exp (∑ j : Fin n, (- (u * w j) ^ 2 / 3)) := (Real.exp_sum _ _).symm
        _ = Real.exp (- c_w * u ^ 2) := by
            congr 1
            have hsum_eq : ∑ j : Fin n, (- (u * w j) ^ 2 / 3) =
                (- (u ^ 2 / 3)) * ∑ j : Fin n, w j ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun _ _ => by ring)
            rw [hsum_eq, ← hnorm_sq]
            dsimp [c_w]
            ring
    have hprod_nn : 0 ≤ ∏ j : Fin n, Real.cos (u * w j) :=
      Finset.prod_nonneg (fun j _ => (hprod_pos j).1)
    have hcos_le1 : Real.cos (u * c) ≤ 1 := Real.cos_le_one _
    calc (1 - u / T) * (Real.cos (u * c) * ∏ j : Fin n, Real.cos (u * w j))
        ≤ (1 - u / T) * (1 * ∏ j : Fin n, Real.cos (u * w j)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcos_le1 hprod_nn) htri1
      _ = (1 - u / T) * ∏ j : Fin n, Real.cos (u * w j) := by ring
      _ ≤ 1 * Real.exp (- c_w * u ^ 2) :=
          mul_le_mul htri2 hprod_exp hprod_nn (by norm_num)
      _ = Real.exp (- c_w * u ^ 2) := one_mul _
  -- Step 4: Apply the 2-piece FTC Gaussian bound and close the universal constant `< 5`.
  have hgauss := two_piece_ftc_gaussian_bound hcw_pos hT_pos.le
  have hsqrt_cw : Real.sqrt c_w = normW / Real.sqrt 3 := by
    dsimp [c_w]
    rw [Real.sqrt_div (sq_nonneg normW), Real.sqrt_sq hnorm_pos.le]
  rw [hsqrt_cw] at hgauss
  have he1 : 1 + 1 / (2 * Real.exp 1) ≤ 6 / 5 := by
    have he52 := exp_one_ge_five_halves
    have hinv : 1 / (2 * Real.exp 1) ≤ 1 / 5 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hsqrt3 : Real.sqrt 3 ≤ 7 / 4 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  have hT_inv : 1 / (T * normW) ≤ (2 * r) / (2 * normW) + ε := by
    unfold T fejerBandwidth
    dsimp only
    split_ifs with hr0
    · have hr_eq : r = 0 := le_antisymm hr0 hr
      rw [hr_eq]
      dsimp [normW] at hnorm_pos ⊢
      field_simp
      linarith
    · have hr_pos : 0 < r := not_le.mp hr0
      rcases min_cases (1 / (ε * normW)) (1 / r) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin]
        have heq : 1 / ((1 / (ε * normW)) * normW) = ε := by field_simp
        rw [heq]
        have hnn : 0 ≤ (2 * r) / (2 * normW) := by positivity
        linarith
      · rw [hmin]
        have heq : 1 / ((1 / r) * normW) = (2 * r) / (2 * normW) := by field_simp
        rw [heq]
        linarith
  have hcomb :
      (529 / 576 : ℝ) *
        ((∑ x : Cube n, if linForm w x ∈ Set.Icc (c - r) (c + r) then (1 : ℝ) else 0) / 2 ^ n) ≤
      (2 / T) * ((6 / 5 : ℝ) * (7 / 4 : ℝ) / normW) := by
    have hg2 : (1 + 1 / (2 * Real.exp 1)) / (normW / Real.sqrt 3) ≤
        (6 / 5 : ℝ) * (7 / 4 : ℝ) / normW := by
      have hrew : (1 + 1 / (2 * Real.exp 1)) / (normW / Real.sqrt 3) =
          ((1 + 1 / (2 * Real.exp 1)) * Real.sqrt 3) / normW := by
        field_simp
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ hnorm_pos.le
      exact mul_le_mul he1 hsqrt3 (Real.sqrt_nonneg _) (by norm_num)
    calc (529 / 576 : ℝ) *
          ((∑ x : Cube n, if linForm w x ∈ Set.Icc (c - r) (c + r) then (1 : ℝ) else 0) / 2 ^ n)
        ≤ (2 / T) * ∫ u in (0 : ℝ)..T, Real.exp (- c_w * u ^ 2) :=
          hprob_le_fejer.trans (mul_le_mul_of_nonneg_left hint_bound (by positivity))
      _ ≤ (2 / T) * ((6 / 5 : ℝ) * (7 / 4 : ℝ) / normW) :=
          mul_le_mul_of_nonneg_left (hgauss.trans hg2) (by positivity)
  have hrew_rhs : (2 / T) * ((6 / 5 : ℝ) * (7 / 4 : ℝ) / normW) =
      (21 / 5 : ℝ) * (1 / (T * normW)) := by
    field_simp
    ring
  rw [hrew_rhs] at hcomb
  have hprob_step :
      (∑ x : Cube n, if linForm w x ∈ Set.Icc (c - r) (c + r) then (1 : ℝ) else 0) / 2 ^ n ≤
        ((576 / 529 : ℝ) * (21 / 5 : ℝ)) * (1 / (T * normW)) := by
    linarith
  have hconst_lt5 : (576 / 529 : ℝ) * (21 / 5 : ℝ) ≤ 5 := by norm_num
  have hinv_pos : 0 ≤ 1 / (T * normW) := by positivity
  calc (∑ x : Cube n, if linForm w x ∈ Set.Icc (c - r) (c + r) then (1 : ℝ) else 0) / 2 ^ n
      ≤ 5 * (1 / (T * normW)) :=
        hprob_step.trans (mul_le_mul_of_nonneg_right hconst_lt5 hinv_pos)
    _ ≤ 5 * ((2 * r) / (2 * normW) + ε) :=
        mul_le_mul_of_nonneg_left hT_inv (by norm_num)

/-- General-interval corollary of `Lemma 4.10`: for every `a ≤ b`,
`Pr_x[⟨w, x⟩ ∈ [a, b]] ≤ 5 · ((b - a) / (2 ‖w‖_2) + ε)`. -/
theorem css16_lemma_4_10_Icc {n : ℕ} {w : Fin n → ℝ} {ε : ℝ}
    (hnorm_pos : 0 < Real.sqrt (∑ i : Fin n, w i ^ 2)) (hε : 0 < ε)
    (hreg : IsEpsRegular w ε) {a b : ℝ} (hab : a ≤ b) :
    (∑ x : Cube n, if linForm w x ∈ Set.Icc a b then (1 : ℝ) else 0) / 2 ^ n ≤
      5 * ((b - a) / (2 * Real.sqrt (∑ i : Fin n, w i ^ 2)) + ε) := by
  have hset : ∀ x : Cube n,
      (linForm w x ∈ Set.Icc a b) ↔
        (linForm w x ∈ Set.Icc ((a + b) / 2 - (b - a) / 2) ((a + b) / 2 + (b - a) / 2)) := by
    intro x
    simp only [Set.mem_Icc]
    constructor <;> (intro h; constructor <;> linarith)
  have hcongr : (∑ x : Cube n, if linForm w x ∈ Set.Icc a b then (1 : ℝ) else 0) =
      ∑ x : Cube n,
        if linForm w x ∈ Set.Icc ((a + b) / 2 - (b - a) / 2) ((a + b) / 2 + (b - a) / 2)
          then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : linForm w x ∈ Set.Icc a b
    · rw [ite_true_of hx, ite_true_of ((hset x).mp hx)]
    · rw [ite_false_of hx, ite_false_of (mt (hset x).mpr hx)]
  have hlen : 2 * ((b - a) / 2) = b - a := by ring
  have hmain := css16_lemma_4_10_fejer_anticonc hnorm_pos hε hreg ((a + b) / 2)
    (r := (b - a) / 2) (by linarith)
  rw [hlen] at hmain
  rwa [hcongr]

/-! ## Section 3: Rademacher Hoeffding (`Theorem 2.21`), Imbalance, and Regular Case (`Lemma 4.11`) -/

/-- Elementary sub-Gaussian inequality `(exp z + exp (-z)) / 2 ≤ exp (z^2 / 2)` for all `z : ℝ`,
proved from `1 - 2 u ≤ exp (-2 u)` without power series. -/
theorem cosh_le_exp_sq_div_two (z : ℝ) :
    (Real.exp z + Real.exp (-z)) / 2 ≤ Real.exp (z ^ 2 / 2) := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u → (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
    intro u hu
    -- Step 1: `(1 - t) * exp (2 t) ≤ 1 + t` for `t ≥ 0` via derivative `≥ 0` on `[0, u]`.
    let g : ℝ → ℝ := fun t => (1 + t) - (1 - t) * Real.exp (2 * t)
    have hg_deriv : ∀ t : ℝ,
        HasDerivAt g (1 - (1 - 2 * t) * Real.exp (2 * t)) t := by
      intro t
      have h1 := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)
      have h2 := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
      have h3 := ((hasDerivAt_id' t).const_mul (2 : ℝ)).exp
      refine (h1.sub (h2.mul h3)).congr_deriv ?_
      dsimp
      ring
    have hg_deriv_nn : ∀ t : ℝ, 0 ≤ 1 - (1 - 2 * t) * Real.exp (2 * t) := by
      intro t
      have hexp_le := Real.add_one_le_exp (- 2 * t)
      have hprod : (1 - 2 * t) * Real.exp (2 * t) ≤
          Real.exp (- 2 * t) * Real.exp (2 * t) := by
        have hpos : 0 < Real.exp (2 * t) := Real.exp_pos _
        nlinarith
      rw [← Real.exp_add] at hprod
      have hz0 : - 2 * t + 2 * t = 0 := by ring
      rw [hz0, Real.exp_zero] at hprod
      linarith
    have hg_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t := by
      intro t ht
      have hint : IntervalIntegrable (fun x : ℝ => 1 - (1 - 2 * x) * Real.exp (2 * x))
          MeasureTheory.volume 0 t :=
        (continuous_const.sub ((continuous_const.sub (continuous_const.mul continuous_id)).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 t
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hg_deriv x) hint
      have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..t, (1 - (1 - 2 * x) * Real.exp (2 * x)) :=
        intervalIntegral.integral_nonneg ht (fun x _ => hg_deriv_nn x)
      have hg0 : g 0 = 0 := by simp [g]
      linarith
    -- Step 2: `f(t) = exp(-t^2 / 2) * (exp t + exp(-t))` has derivative `≤ 0` on `[0, u]`.
    let f : ℝ → ℝ := fun t => Real.exp (- (t ^ 2) / 2) * (Real.exp t + Real.exp (-t))
    have hf_deriv : ∀ t : ℝ,
        HasDerivAt f (- Real.exp (- t ^ 2 / 2 - t) * g t) t := by
      intro t
      have hq := ((hasDerivAt_pow 2 t).neg).div_const 2
      have he1 := hq.exp
      have he2 := (Real.hasDerivAt_exp t).add ((hasDerivAt_id' t).neg).exp
      refine (he1.mul he2).congr_deriv ?_
      dsimp only [g]
      have hexp1 : Real.exp (- t ^ 2 / 2 - t) * Real.exp (2 * t) =
          Real.exp (- (t ^ 2) / 2) * Real.exp t := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have hexp2 : Real.exp (- t ^ 2 / 2 - t) =
          Real.exp (- (t ^ 2) / 2) * Real.exp (-t) := by
        rw [← Real.exp_add]
        congr 1
      norm_num
      calc Real.exp (- t ^ 2 / 2) * (- (2 * t) / 2) * (Real.exp t + Real.exp (-t)) +
            Real.exp (- t ^ 2 / 2) * (Real.exp t + - Real.exp (-t))
          = (1 - t) * (Real.exp (- (t ^ 2) / 2) * Real.exp t) -
              (1 + t) * (Real.exp (- (t ^ 2) / 2) * Real.exp (-t)) := by ring
        _ = (1 - t) * (Real.exp (- t ^ 2 / 2 - t) * Real.exp (2 * t)) -
              (1 + t) * Real.exp (- t ^ 2 / 2 - t) := by rw [← hexp1, ← hexp2]
        _ = - (Real.exp (- t ^ 2 / 2 - t) * (1 + t - (1 - t) * Real.exp (2 * t))) := by ring
    have hf_int : IntervalIntegrable (fun t : ℝ => - Real.exp (- t ^ 2 / 2 - t) * g t)
        MeasureTheory.volume 0 u := by
      have hc1 : Continuous (fun t : ℝ => - Real.exp (- t ^ 2 / 2 - t)) :=
        (Real.continuous_exp.comp
          (((continuous_pow 2).neg.div_const 2).sub continuous_id)).neg
      have hc2 : Continuous g :=
        (continuous_const.add continuous_id).sub
          ((continuous_const.sub continuous_id).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      exact (hc1.mul hc2).intervalIntegrable 0 u
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hf_deriv t) hf_int
    have hint_nonpos : ∫ t in (0 : ℝ)..u, (- Real.exp (- t ^ 2 / 2 - t) * g t) ≤ 0 := by
      have h0 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hu
        (f := fun t : ℝ => Real.exp (- t ^ 2 / 2 - t) * g t) (fun t ht =>
          mul_nonneg (Real.exp_pos _).le (hg_nonneg t ht.1))
      have hneg : ∫ t in (0 : ℝ)..u, (- Real.exp (- t ^ 2 / 2 - t) * g t) =
          - ∫ t in (0 : ℝ)..u, (Real.exp (- t ^ 2 / 2 - t) * g t) := by
        simp_rw [neg_mul]
        exact intervalIntegral.integral_neg
      linarith
    have hf0 : f 0 = 2 := by
      dsimp [f]
      norm_num
    have hfu_le : f u ≤ 2 := by linarith
    dsimp [f] at hfu_le
    have hmul := mul_le_mul_of_nonneg_left hfu_le (Real.exp_pos (u ^ 2 / 2)).le
    have hexp_canc : Real.exp (u ^ 2 / 2) *
        (Real.exp (- u ^ 2 / 2) * (Real.exp u + Real.exp (-u))) =
        Real.exp u + Real.exp (-u) := by
      rw [← mul_assoc, ← Real.exp_add]
      have hz0 : u ^ 2 / 2 + (- u ^ 2 / 2) = 0 := by ring
      rw [hz0, Real.exp_zero, one_mul]
    rw [hexp_canc] at hmul
    linarith
  rcases le_total 0 z with hz | hz
  · exact hnonneg z hz
  · have h := hnonneg (-z) (by linarith)
    have hsym : (Real.exp (-z) + Real.exp (- -z)) / 2 = (Real.exp z + Real.exp (-z)) / 2 := by
      rw [neg_neg, add_comm]
    have hsq : (-z) ^ 2 / 2 = z ^ 2 / 2 := by ring
    rwa [hsym, hsq] at h

/-- Sub-Gaussian moment generating function bound on `Cube n`:
`𝔼_x[exp(λ · ⟨w, x⟩)] ≤ exp(λ^2 ‖w‖_2^2 / 2)`. -/
theorem mgf_linForm_le {n : ℕ} (w : Fin n → ℝ) (lam : ℝ) :
    (∑ x : Cube n, Real.exp (lam * linForm w x)) / 2 ^ n ≤
      Real.exp (lam ^ 2 * (∑ i : Fin n, w i ^ 2) / 2) := by
  have hpt : ∀ x : Cube n,
      Real.exp (lam * linForm w x) = ∏ i : Fin n, Real.exp (lam * w i * sgn (x i)) := by
    intro x
    unfold linForm
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl (fun _ _ => by ring_nf)
  simp only [hpt]
  rw [sum_cube_prod (fun i b => Real.exp (lam * w i * sgn b))]
  have h2pow : (2 : ℝ) ^ n = ∏ _i : Fin n, (2 : ℝ) := by simp
  rw [h2pow, ← Finset.prod_div_distrib]
  calc ∏ i : Fin n, (Real.exp (lam * w i * sgn true) + Real.exp (lam * w i * sgn false)) / 2
      ≤ ∏ i : Fin n, Real.exp ((lam * w i) ^ 2 / 2) := by
        refine finset_prod_le_prod_nonneg Finset.univ (fun i _ => by positivity) (fun i _ => ?_)
        simp only [sgn_true, sgn_false, mul_neg, mul_one]
        rw [add_comm]
        exact cosh_le_exp_sq_div_two (lam * w i)
    _ = Real.exp (∑ i : Fin n, (lam * w i) ^ 2 / 2) := (Real.exp_sum _ _).symm
    _ = Real.exp (lam ^ 2 * (∑ i : Fin n, w i ^ 2) / 2) := by
        congr 1
        rw [← Finset.sum_div, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- **CSS '16 `Theorem 2.21` (One-Sided Rademacher Hoeffding):** for every `w : Fin n → ℝ`,
`t ≥ 0`, and `‖w‖_2 > 0`, `Pr_x[⟨w, x⟩ ≥ t · ‖w‖_2] ≤ exp(-t^2 / 2)`. -/
theorem rademacher_hoeffding_one_sided {n : ℕ} {w : Fin n → ℝ} {t : ℝ}
    (hnorm_pos : 0 < Real.sqrt (∑ i : Fin n, w i ^ 2)) (ht : 0 ≤ t) :
    (∑ x : Cube n,
        if t * Real.sqrt (∑ i : Fin n, w i ^ 2) ≤ linForm w x then (1 : ℝ) else 0) / 2 ^ n ≤
      Real.exp (- t ^ 2 / 2) := by
  set normW : ℝ := Real.sqrt (∑ i : Fin n, w i ^ 2)
  have hsq : normW ^ 2 = ∑ i : Fin n, w i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (w i)))
  set lam : ℝ := t / normW
  have hlam_nn : 0 ≤ lam := div_nonneg ht hnorm_pos.le
  have hpt : ∀ x : Cube n,
      Real.exp (t ^ 2) * (if t * normW ≤ linForm w x then (1 : ℝ) else 0) ≤
        Real.exp (lam * linForm w x) := by
    intro x
    split_ifs with hx
    · rw [mul_one, Real.exp_le_exp]
      have hmul := mul_le_mul_of_nonneg_left hx hlam_nn
      have h1 : lam * (t * normW) = t ^ 2 := by
        dsimp [lam]
        field_simp
      linarith
    · rw [mul_zero]
      exact (Real.exp_pos _).le
  have h2_pos : (0 : ℝ) < 2 ^ n := by positivity
  have hmarkov : Real.exp (t ^ 2) *
      ((∑ x : Cube n, if t * normW ≤ linForm w x then (1 : ℝ) else 0) / 2 ^ n) ≤
      Real.exp (t ^ 2 / 2) := by
    rw [← mul_div_assoc, Finset.mul_sum]
    have hle : (∑ x : Cube n,
        Real.exp (t ^ 2) * (if t * normW ≤ linForm w x then (1 : ℝ) else 0)) / 2 ^ n ≤
        (∑ x : Cube n, Real.exp (lam * linForm w x)) / 2 ^ n :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => hpt x)) h2_pos.le
    refine hle.trans ((mgf_linForm_le w lam).trans (le_of_eq ?_))
    congr 1
    rw [← hsq]
    dsimp [lam]
    field_simp
  have hmul := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos (- t ^ 2)).le
  have h1 : Real.exp (- t ^ 2) * (Real.exp (t ^ 2) *
      ((∑ x : Cube n, if t * normW ≤ linForm w x then (1 : ℝ) else 0) / 2 ^ n)) =
      (∑ x : Cube n, if t * normW ≤ linForm w x then (1 : ℝ) else 0) / 2 ^ n := by
    rw [← mul_assoc, ← Real.exp_add]
    have hz : - t ^ 2 + t ^ 2 = 0 := by ring
    rw [hz, Real.exp_zero, one_mul]
  have h2 : Real.exp (- t ^ 2) * Real.exp (t ^ 2 / 2) = Real.exp (- t ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h1, h2] at hmul
  exact hmul

/-- **CSS '16 `Theorem 2.21` (Two-Sided Rademacher Hoeffding):** for every `w : Fin n → ℝ`,
`t ≥ 0`, and `‖w‖_2 > 0`, `Pr_x[|⟨w, x⟩| ≥ t · ‖w‖_2] ≤ 2 · exp(-t^2 / 2)`. -/
theorem css16_theorem_2_21_rademacher_hoeffding {n : ℕ} {w : Fin n → ℝ} {t : ℝ}
    (hnorm_pos : 0 < Real.sqrt (∑ i : Fin n, w i ^ 2)) (ht : 0 ≤ t) :
    (∑ x : Cube n,
        if t * Real.sqrt (∑ i : Fin n, w i ^ 2) ≤ |linForm w x| then (1 : ℝ) else 0) / 2 ^ n ≤
      2 * Real.exp (- t ^ 2 / 2) := by
  set normW : ℝ := Real.sqrt (∑ i : Fin n, w i ^ 2)
  have hneg_norm : Real.sqrt (∑ i : Fin n, (-w i) ^ 2) = normW := by
    simp [normW]
  have hpos_side := rademacher_hoeffding_one_sided hnorm_pos ht
  have hneg_side := rademacher_hoeffding_one_sided (w := fun i => -w i)
    (by rw [hneg_norm]; exact hnorm_pos) ht
  rw [hneg_norm] at hneg_side
  have hpt : ∀ x : Cube n,
      (if t * normW ≤ |linForm w x| then (1 : ℝ) else 0) ≤
        (if t * normW ≤ linForm w x then (1 : ℝ) else 0) +
          (if t * normW ≤ linForm (fun i => -w i) x then (1 : ℝ) else 0) := by
    intro x
    rw [linForm_neg]
    by_cases h1 : t * normW ≤ linForm w x
    · rw [ite_true_of (le_trans h1 (le_abs_self _)), ite_true_of h1]
      split_ifs <;> norm_num
    · by_cases h2 : t * normW ≤ - linForm w x
      · have habs : t * normW ≤ |linForm w x| := le_trans h2 (neg_le_abs _)
        rw [ite_true_of habs, ite_false_of h1, ite_true_of h2]
        norm_num
      · have habs : ¬ (t * normW ≤ |linForm w x|) := by
          intro ha
          rcases le_abs.mp ha with hpos | hneg
          · exact h1 hpos
          · exact h2 hneg
        rw [ite_false_of habs, ite_false_of h1, ite_false_of h2]
        norm_num
  have h2_pos : (0 : ℝ) < 2 ^ n := by positivity
  have hsum := div_le_div_of_nonneg_right
    (Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => hpt x)) h2_pos.le
  rw [Finset.sum_add_distrib, add_div] at hsum
  linarith

/-- **CSS '16 `Definition 2.22` (`IsTImbalanced`):** an `LTFGate` `(w, θ)` is `t`-imbalanced if
`|θ| ≥ t · ‖w‖_2`. -/
def IsTImbalanced {n : ℕ} (φ : LTFGate n) (t : ℝ) : Prop :=
  t * φ.norm2 ≤ |φ.θ|

/-- **CSS '16 `Definition 2.22` (`IsTBalanced`):** an `LTFGate` `(w, θ)` is `t`-balanced if it is
not `t`-imbalanced, i.e., `|θ| < t · ‖w‖_2`. -/
def IsTBalanced {n : ℕ} (φ : LTFGate n) (t : ℝ) : Prop :=
  |φ.θ| < t * φ.norm2

/-- `IsTBalanced` is the exact negation of `IsTImbalanced`. -/
theorem isTBalanced_iff_not_isTImbalanced {n : ℕ} (φ : LTFGate n) (t : ℝ) :
    IsTBalanced φ t ↔ ¬ IsTImbalanced φ t :=
  lt_iff_not_ge

/-- If `IsTBalanced φ t` holds for `t > 0`, then `φ.norm2 > 0`. -/
theorem norm2_pos_of_isTBalanced {n : ℕ} {φ : LTFGate n} {t : ℝ}
    (ht : 0 < t) (hb : IsTBalanced φ t) : 0 < φ.norm2 := by
  unfold IsTBalanced at hb
  have h0 : 0 ≤ |φ.θ| := abs_nonneg _
  nlinarith

/-- Preferred constant approximation bit `decide (φ.θ ≤ 0)` of a `t`-imbalanced `LTFGate`. -/
noncomputable def imbalancedConst {n : ℕ} (φ : LTFGate n) : Bool :=
  decide (φ.θ ≤ 0)

/-- **Constant Approximation of `t`-Imbalanced Gates (`imbalanced_gate_const_approx`):**
every `t`-imbalanced gate `φ : LTFGate n` (`t > 0`) differs from its constant bit
`imbalancedConst φ` on at most `exp(-t^2 / 2)` fraction of inputs. -/
theorem imbalanced_gate_const_approx {n : ℕ} {φ : LTFGate n} {t : ℝ}
    (ht : 0 < t) (himb : IsTImbalanced φ t) :
    fracDist φ.eval (fun _ => imbalancedConst φ) ≤ Real.exp (- t ^ 2 / 2) := by
  by_cases hnorm0 : φ.norm2 = 0
  · have hw0 : ∀ i : Fin n, φ.w i = 0 := by
      have hsq : ∑ i : Fin n, φ.w i ^ 2 = 0 := by
        have h1 := φ.sq_norm2
        unfold LTFGate.normSq at h1
        rw [hnorm0] at h1
        linarith
      intro i
      have hi : φ.w i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (φ.w j))).mp hsq i
          (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    have hconst : ∀ x : Cube n, φ.eval x = imbalancedConst φ := by
      intro x
      unfold LTFGate.eval imbalancedConst ltf linForm
      simp [hw0]
    have hzero : fracDist φ.eval (fun _ => imbalancedConst φ) = 0 := by
      unfold fracDist
      simp [hconst]
    rw [hzero]
    exact (Real.exp_pos _).le
  · have hnorm_pos : 0 < φ.norm2 :=
      lt_of_le_of_ne φ.norm2_nonneg (Ne.symm hnorm0)
    unfold IsTImbalanced at himb
    have h2_pos : (0 : ℝ) < 2 ^ n := by positivity
    rcases le_abs.mp himb with hpos_θ | hneg_θ
    · have hθ_pos : 0 < φ.θ := lt_of_lt_of_le (mul_pos ht hnorm_pos) hpos_θ
      have hb_false : imbalancedConst φ = false := by
        unfold imbalancedConst
        exact decide_eq_false (not_le.mpr hθ_pos)
      rw [hb_false]
      have hpt : ∀ x : Cube n,
          (if φ.eval x = false then (0 : ℝ) else 1) ≤
            (if t * φ.norm2 ≤ linForm φ.w x then (1 : ℝ) else 0) := by
        intro x
        unfold LTFGate.eval ltf
        by_cases hlin : φ.θ ≤ linForm φ.w x
        · have ht_lin : t * φ.norm2 ≤ linForm φ.w x := hpos_θ.trans hlin
          simp [hlin, ht_lin]
        · simp [hlin]
          split_ifs <;> norm_num
      have hle := div_le_div_of_nonneg_right
        (Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => hpt x)) h2_pos.le
      exact hle.trans (rademacher_hoeffding_one_sided hnorm_pos ht.le)
    · have hθ_neg : φ.θ < 0 := by
        have : 0 < t * φ.norm2 := mul_pos ht hnorm_pos
        linarith
      have hb_true : imbalancedConst φ = true := by
        unfold imbalancedConst
        exact decide_eq_true hθ_neg.le
      rw [hb_true]
      have hneg_norm : Real.sqrt (∑ i : Fin n, (-φ.w i) ^ 2) = φ.norm2 := by
        simp [LTFGate.norm2, LTFGate.normSq]
      have hpt : ∀ x : Cube n,
          (if φ.eval x = true then (0 : ℝ) else 1) ≤
            (if t * Real.sqrt (∑ i : Fin n, (-φ.w i) ^ 2) ≤ linForm (fun i => -φ.w i) x
              then (1 : ℝ) else 0) := by
        intro x
        rw [hneg_norm, linForm_neg]
        unfold LTFGate.eval ltf
        by_cases hlin : φ.θ ≤ linForm φ.w x
        · simp [hlin]
          split_ifs <;> norm_num
        · have hlt : linForm φ.w x < φ.θ := not_le.mp hlin
          have ht_lin : t * φ.norm2 ≤ - linForm φ.w x := by linarith
          simp [hlin, ht_lin]
      have hle := div_le_div_of_nonneg_right
        (Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => hpt x)) h2_pos.le
      exact hle.trans (rademacher_hoeffding_one_sided
        (by rw [hneg_norm]; exact hnorm_pos) ht.le)

/-- Explicit formulas for the weights and threshold of `φ.restrict I z`. -/
theorem restrict_w_and_θ {n : ℕ} (φ : LTFGate n) (I : Finset (Fin n)) (z : Cube n) :
    (∀ j : Fin I.card, (φ.restrict I z).w j = φ.w (I.orderEmbOfFin rfl j)) ∧
      (φ.restrict I z).θ = φ.θ - ∑ i ∈ Finset.univ \ I, φ.w i * sgn (z i) := by
  constructor
  · intro j
    dsimp [LTFGate.restrict, LTFGate.subst]
    rw [Finset.sum_eq_single (I.orderEmbOfFin rfl j)]
    · have hj : I.orderEmbOfFin rfl j ∈ I := (I.orderIsoOfFin rfl j).2
      simp [subcubeSubst, litWeightContrib, hj]
    · intro u _ hu_ne
      by_cases hu : u ∈ I
      · simp only [subcubeSubst, hu, dite_true, litWeightContrib]
        have hne' : (I.orderIsoOfFin rfl).symm ⟨u, hu⟩ ≠ j := by
          intro heq
          apply hu_ne
          have h1 := congrArg (fun k => ((I.orderIsoOfFin rfl k : ↥I) : Fin n)) heq
          simpa using h1
        exact ite_false_of hne'
      · simp [subcubeSubst, hu, litWeightContrib]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · dsimp [LTFGate.restrict, LTFGate.subst]
    congr 1
    rw [← Finset.sum_sdiff (Finset.subset_univ I)]
    have hI0 : ∑ i ∈ I, litConstContrib φ.w (subcubeSubst I z) i = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      simp [subcubeSubst, hi, litConstContrib]
    have hIc : ∑ i ∈ Finset.univ \ I, litConstContrib φ.w (subcubeSubst I z) i =
        ∑ i ∈ Finset.univ \ I, φ.w i * sgn (z i) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hni : i ∉ I := (Finset.mem_sdiff.mp hi).2
      simp [subcubeSubst, hni, litConstContrib]
    linarith

/-- Exact `normSq` of `φ.restrict I z`: `‖(φ.restrict I z).w‖_2^2 = ∑_{i ∈ I} φ.w_i^2`. -/
theorem restrict_normSq {n : ℕ} (φ : LTFGate n) (I : Finset (Fin n)) (z : Cube n) :
    (φ.restrict I z).normSq = ∑ i ∈ I, φ.w i ^ 2 := by
  unfold LTFGate.normSq
  simp only [(restrict_w_and_θ φ I z).1]
  rw [← Finset.sum_coe_sort I (fun i => φ.w i ^ 2)]
  refine Fintype.sum_equiv (I.orderIsoOfFin rfl).toEquiv _ _ (fun j => ?_)
  rfl

/-- Expected surviving weight squared under `I ∼ Ber(p)^n`:
`∑_I setWeight p I · (∑_{i ∈ I} w_i^2) = p · ∑_i w_i^2`. -/
theorem sum_setWeight_mul_normSq {n : ℕ} (p : ℝ) (w : Fin n → ℝ) :
    ∑ I : Finset (Fin n), setWeight p I * (∑ i ∈ I, w i ^ 2) =
      p * ∑ i : Fin n, w i ^ 2 := by
  have hrew : ∀ I : Finset (Fin n),
      setWeight p I * (∑ i ∈ I, w i ^ 2) =
        ∑ i : Fin n, w i ^ 2 * (if i ∈ I then setWeight p I else 0) := by
    intro I
    calc setWeight p I * (∑ i ∈ I, w i ^ 2)
        = ∑ i ∈ I, setWeight p I * w i ^ 2 := Finset.mul_sum _ _ _
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ I), setWeight p I * w i ^ 2 := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ i : Fin n, (if i ∈ I then setWeight p I * w i ^ 2 else 0) := by
          rw [Finset.sum_filter]
      _ = ∑ i : Fin n, w i ^ 2 * (if i ∈ I then setWeight p I else 0) :=
          Finset.sum_congr rfl (fun _ _ => by split_ifs <;> ring)
  simp only [hrew]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.mul_sum]
  have hi_prob : ∑ I : Finset (Fin n), (if i ∈ I then setWeight p I else 0) = p := by
    have hpt : ∀ I : Finset (Fin n),
        (if i ∈ I then setWeight p I else 0) =
          ∏ j : Fin n, (if j ∈ I then p else (if j = i then 0 else 1 - p)) := by
      intro I
      by_cases hi : i ∈ I
      · rw [ite_true_of hi]
        unfold setWeight
        refine Finset.prod_congr rfl (fun j _ => ?_)
        by_cases hj : j = i
        · subst hj
          simp [hi]
        · simp [hj]
      · rw [ite_false_of hi]
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [hi]
    simp only [hpt]
    have hfin := sum_finset_prod (n := n) (fun j b =>
      if b = true then p else (if j = i then 0 else 1 - p))
    have hprod : ∏ j : Fin n,
        ((if (true : Bool) = true then p else if j = i then 0 else 1 - p) +
          (if (false : Bool) = true then p else if j = i then 0 else 1 - p)) = p := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · intro hnot
        exact absurd (Finset.mem_univ i) hnot
    simpa using hfin.trans hprod
  rw [hi_prob]
  ring

/-- **CSS '16 `Lemma 4.11` (`css16_lemma_4_11_regular_case`):**
For every `ε`-regular threshold gate `φ : LTFGate n` and `0 < p ≤ 9^{-8}` (`ε = p^{1/8}`,
`t = p^{-1/16}`), `Pr_{ρ ∼ R_p^n}[φ|_ρ is t-balanced] ≤ 21 · p^{1/8}`. -/
theorem css16_lemma_4_11_regular_case {n : ℕ} (φ : LTFGate n) {p : ℝ}
    (hp_pos : 0 < p) (hp_small : p ≤ (1 / 9 : ℝ) ^ 8)
    (hreg : IsEpsRegular φ.w (p ^ (1 / 8 : ℝ))) :
    expectRestrict p
        (fun I z => if IsTBalanced (φ.restrict I z) (p ^ (- (1 / 16 : ℝ))) then (1 : ℝ) else 0) ≤
      21 * p ^ (1 / 8 : ℝ) := by
  set ε : ℝ := p ^ (1 / 8 : ℝ)
  set t : ℝ := p ^ (- (1 / 16 : ℝ))
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hp_pos _
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hp_pos _
  have hp_le1 : p ≤ 1 := hp_small.trans (by norm_num)
  have hε_le : ε ≤ 1 / 9 := by
    dsimp [ε]
    calc p ^ (1 / 8 : ℝ)
        ≤ ((1 / 9 : ℝ) ^ 8) ^ (1 / 8 : ℝ) :=
          Real.rpow_le_rpow hp_pos.le hp_small (by norm_num)
      _ = 1 / 9 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
  by_cases hnorm0 : φ.norm2 = 0
  · have hzero : ∀ (I : Finset (Fin n)) (z : Cube n),
        ¬ IsTBalanced (φ.restrict I z) t := by
      intro I z hb
      have hpos := norm2_pos_of_isTBalanced ht_pos hb
      have hsq_le : (φ.restrict I z).normSq ≤ φ.normSq := by
        rw [restrict_normSq]
        exact Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg (φ.w i))
      have hsq0 : φ.normSq = 0 := by
        have h1 := φ.sq_norm2
        rw [hnorm0] at h1
        linarith
      have hpos_sq : 0 < (φ.restrict I z).normSq := by
        have h1 := (φ.restrict I z).sq_norm2
        nlinarith
      linarith
    have hexp0 : expectRestrict p
        (fun I z => if IsTBalanced (φ.restrict I z) t then (1 : ℝ) else 0) = 0 := by
      unfold expectRestrict
      simp [hzero]
    rw [hexp0]
    positivity
  · have hnorm_pos : 0 < φ.norm2 := lt_of_le_of_ne φ.norm2_nonneg (Ne.symm hnorm0)
    have hnormSq_pos : 0 < φ.normSq := by
      have h1 := φ.sq_norm2
      nlinarith
    have hsqrt_p_le_eps : Real.sqrt p ≤ ε := by
      rw [Real.sqrt_eq_rpow]
      dsimp [ε]
      exact Real.rpow_le_rpow_of_exponent_ge hp_pos hp_le1 (by norm_num)
    have hsqrt_p_le_34 : Real.sqrt p ≤ 3 / 4 := hsqrt_p_le_eps.trans (by linarith)
    -- Partition `I` into `B1 = { I | ∑_{i ∈ I} w_i^2 ≥ √p · ‖w‖_2^2 }` and its complement.
    let isB1 : Finset (Fin n) → Prop := fun I =>
      Real.sqrt p * φ.normSq ≤ ∑ i ∈ I, φ.w i ^ 2
    have hB1_markov :
        ∑ I : Finset (Fin n), setWeight p I * (if isB1 I then (1 : ℝ) else 0) ≤ Real.sqrt p := by
      have hsp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
      have hpt : ∀ I : Finset (Fin n),
          (Real.sqrt p * φ.normSq) * (setWeight p I * (if isB1 I then (1 : ℝ) else 0)) ≤
            setWeight p I * (∑ i ∈ I, φ.w i ^ 2) := by
        intro I
        have hsw := setWeight_nonneg hp_pos.le hp_le1 I
        split_ifs with hI
        · rw [mul_one]
          nlinarith [hI]
        · rw [mul_zero, mul_zero]
          exact mul_nonneg hsw (Finset.sum_nonneg (fun i _ => sq_nonneg _))
      have hsum_le : (Real.sqrt p * φ.normSq) *
          (∑ I : Finset (Fin n), setWeight p I * (if isB1 I then (1 : ℝ) else 0)) ≤
          p * φ.normSq := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum (fun I _ => hpt I)).trans ?_
        rw [sum_setWeight_mul_normSq]
        rfl
      have hp_eq : p * φ.normSq = Real.sqrt p * (Real.sqrt p * φ.normSq) := by
        have hsqp := Real.mul_self_sqrt hp_pos.le
        nlinarith
      rw [hp_eq] at hsum_le
      exact le_of_mul_le_mul_right (by linarith) (by positivity : 0 < Real.sqrt p * φ.normSq)
    -- Conditioned on `¬ isB1 I`, apply scale-invariant Fejér `Lemma 4.10` on `(Finset.univ \ I)`.
    have hgood_I : ∀ I : Finset (Fin n), ¬ isB1 I →
        (∑ z : Cube n, if IsTBalanced (φ.restrict I z) t then (1 : ℝ) else 0) / 2 ^ n ≤
          20 * ε := by
      intro I hnotB1
      have hI_lt : ∑ i ∈ I, φ.w i ^ 2 < Real.sqrt p * φ.normSq := not_le.mp hnotB1
      let Jc : Finset (Fin n) := Finset.univ \ I
      have hsplit_norm : (∑ i ∈ I, φ.w i ^ 2) + (∑ i ∈ Jc, φ.w i ^ 2) = φ.normSq := by
        dsimp [Jc]
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ I)]
        rfl
      have hJc_ge : (1 / 4 : ℝ) * φ.normSq ≤ ∑ i ∈ Jc, φ.w i ^ 2 := by nlinarith
      let wJc : Fin Jc.card → ℝ := fun k => φ.w (Jc.orderEmbOfFin rfl k)
      have hwJc_sq : ∑ k : Fin Jc.card, wJc k ^ 2 = ∑ i ∈ Jc, φ.w i ^ 2 := by
        rw [← Finset.sum_coe_sort Jc (fun i => φ.w i ^ 2)]
        exact Fintype.sum_equiv (Jc.orderIsoOfFin rfl).toEquiv _ _ (fun _ => rfl)
      set normJc : ℝ := Real.sqrt (∑ k : Fin Jc.card, wJc k ^ 2)
      have hnormJc_ge : (1 / 2 : ℝ) * φ.norm2 ≤ normJc := by
        have h1 : ((1 / 2 : ℝ) * φ.norm2) ^ 2 ≤ ∑ k : Fin Jc.card, wJc k ^ 2 := by
          rw [hwJc_sq]
          have h2 := φ.sq_norm2
          nlinarith
        exact Real.le_sqrt_of_sq_le h1
      have hnormJc_pos : 0 < normJc := by linarith
      have hwJc_reg : IsEpsRegular wJc (2 * ε) := by
        intro k
        dsimp [wJc]
        calc |φ.w (Jc.orderEmbOfFin rfl k)|
            ≤ ε * φ.norm2 := hreg _
          _ ≤ (2 * ε) * normJc := by nlinarith
      have hnormI_le : Real.sqrt (∑ i ∈ I, φ.w i ^ 2) ≤ 2 * (p ^ (1 / 4 : ℝ)) * normJc := by
        have hsp_eq : Real.sqrt p = (p ^ (1 / 4 : ℝ)) ^ 2 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
          norm_num
        have h1 : Real.sqrt (∑ i ∈ I, φ.w i ^ 2) ≤ (p ^ (1 / 4 : ℝ)) * φ.norm2 := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          rw [mul_pow, φ.sq_norm2, ← hsp_eq]
          exact hI_lt.le
        have hp14_nn : 0 ≤ p ^ (1 / 4 : ℝ) := Real.rpow_nonneg hp_pos.le _
        calc Real.sqrt (∑ i ∈ I, φ.w i ^ 2)
            ≤ (p ^ (1 / 4 : ℝ)) * φ.norm2 := h1
          _ ≤ (p ^ (1 / 4 : ℝ)) * (2 * normJc) :=
              mul_le_mul_of_nonneg_left (by linarith) hp14_nn
          _ = 2 * (p ^ (1 / 4 : ℝ)) * normJc := by ring
      set rad : ℝ := 2 * t * (p ^ (1 / 4 : ℝ)) * normJc
      have hrad_nn : 0 ≤ rad := by positivity
      -- Convert the `z : Cube n` average into the `Cube Jc.card` average via `avg_z_avg_subcube_eq_avg`.
      have hpt_z : ∀ z : Cube n,
          (if IsTBalanced (φ.restrict I z) t then (1 : ℝ) else 0) ≤
            (if ∑ i ∈ Jc, φ.w i * sgn (z i) ∈ Set.Icc (φ.θ - rad) (φ.θ + rad)
              then (1 : ℝ) else 0) := by
        intro z
        by_cases hb : IsTBalanced (φ.restrict I z) t
        · rw [ite_true_of hb]
          unfold IsTBalanced LTFGate.norm2 at hb
          rw [(restrict_w_and_θ φ I z).2, restrict_normSq] at hb
          have hle_rad : |φ.θ - ∑ i ∈ Jc, φ.w i * sgn (z i)| ≤ rad := by
            dsimp [rad]
            have hmul := mul_le_mul_of_nonneg_left hnormI_le ht_pos.le
            linarith
          have hmem : ∑ i ∈ Jc, φ.w i * sgn (z i) ∈ Set.Icc (φ.θ - rad) (φ.θ + rad) := by
            have hab := abs_le.mp hle_rad
            exact ⟨by linarith, by linarith⟩
          rw [ite_true_of hmem]
        · rw [ite_false_of hb]
          split_ifs <;> norm_num
      have h2_pos : (0 : ℝ) < 2 ^ n := by positivity
      have hle1 : (∑ z : Cube n, if IsTBalanced (φ.restrict I z) t then (1 : ℝ) else 0) / 2 ^ n ≤
          (∑ z : Cube n,
            if ∑ i ∈ Jc, φ.w i * sgn (z i) ∈ Set.Icc (φ.θ - rad) (φ.θ + rad)
              then (1 : ℝ) else 0) / 2 ^ n :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun z _ => hpt_z z)) h2_pos.le
      have hsub_Jc := (avg_z_avg_subcube_eq_avg Jc (fun z : Cube n =>
        if ∑ i ∈ Jc, φ.w i * sgn (z i) ∈ Set.Icc (φ.θ - rad) (φ.θ + rad)
          then (1 : ℝ) else 0)).symm
      have hexp_Jc : ∀ (z0 : Cube n) (v : Cube Jc.card),
          ∑ i ∈ Jc, φ.w i * sgn (expandSubcube Jc z0 v i) = linForm wJc v := by
        intro z0 v
        unfold linForm
        rw [← Finset.sum_coe_sort Jc (fun i => φ.w i * sgn (expandSubcube Jc z0 v i))]
        refine Fintype.sum_equiv (Jc.orderIsoOfFin rfl).symm.toEquiv _ _ (fun x => ?_)
        have hx_eq : Jc.orderEmbOfFin rfl ((Jc.orderIsoOfFin rfl).symm x) = x.1 := by
          change ((Jc.orderIsoOfFin rfl ((Jc.orderIsoOfFin rfl).symm x) : ↥Jc) : Fin n) = x.1
          simp
        dsimp [wJc]
        rw [hx_eq]
        simp [expandSubcube, x.2]
      simp only [hexp_Jc] at hsub_Jc
      have hconst_z0 :
          (∑ _z0 : Cube n,
            (∑ v : Cube Jc.card,
              if linForm wJc v ∈ Set.Icc (φ.θ - rad) (φ.θ + rad) then (1 : ℝ) else 0) /
                2 ^ Jc.card) / 2 ^ n =
          (∑ v : Cube Jc.card,
            if linForm wJc v ∈ Set.Icc (φ.θ - rad) (φ.θ + rad) then (1 : ℝ) else 0) /
              2 ^ Jc.card := by
        have h2_ne : (2 : ℝ) ^ n ≠ 0 := h2_pos.ne'
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [card_cube, mul_div_cancel_left₀ _ h2_ne]
      rw [hsub_Jc, hconst_z0] at hle1
      have hfej := css16_lemma_4_10_fejer_anticonc hnormJc_pos (by positivity : 0 < 2 * ε)
        hwJc_reg φ.θ hrad_nn
      have hrad_div : (2 * rad) / (2 * normJc) = 2 * (t * p ^ (1 / 4 : ℝ)) := by
        dsimp [rad]
        field_simp
      have htp_le_eps : t * p ^ (1 / 4 : ℝ) ≤ ε := by
        dsimp [t, ε]
        rw [← Real.rpow_add hp_pos]
        have hexp_eq : (- (1 / 16 : ℝ)) + (1 / 4 : ℝ) = 3 / 16 := by norm_num
        rw [hexp_eq]
        exact Real.rpow_le_rpow_of_exponent_ge hp_pos hp_le1 (by norm_num)
      rw [hrad_div] at hfej
      linarith
    -- Combine `isB1` and `¬ isB1` across `expectRestrict p`.
    unfold expectRestrict
    have hsplit_I : ∀ I : Finset (Fin n),
        setWeight p I *
          ((∑ z : Cube n, if IsTBalanced (φ.restrict I z) t then (1 : ℝ) else 0) / 2 ^ n) ≤
        setWeight p I * (if isB1 I then (1 : ℝ) else 0) +
          setWeight p I * (20 * ε) := by
      intro I
      have hsw := setWeight_nonneg hp_pos.le hp_le1 I
      by_cases hI : isB1 I
      · rw [ite_true_of hI]
        have hle1 : (∑ z : Cube n,
            if IsTBalanced (φ.restrict I z) t then (1 : ℝ) else 0) / 2 ^ n ≤ 1 := by
          have h2 : (0 : ℝ) < 2 ^ n := by positivity
          rw [div_le_one h2]
          calc ∑ z : Cube n, (if IsTBalanced (φ.restrict I z) t then (1 : ℝ) else 0)
              ≤ ∑ _z : Cube n, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
            _ = 2 ^ n := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
                exact card_cube n
        nlinarith
      · rw [ite_false_of hI, mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_left (hgood_I I hI) hsw
    calc ∑ I : Finset (Fin n), setWeight p I *
          ((∑ z : Cube n, if IsTBalanced (φ.restrict I z) t then (1 : ℝ) else 0) / 2 ^ n)
        ≤ ∑ I : Finset (Fin n),
            (setWeight p I * (if isB1 I then (1 : ℝ) else 0) + setWeight p I * (20 * ε)) :=
          Finset.sum_le_sum (fun I _ => hsplit_I I)
      _ = (∑ I : Finset (Fin n), setWeight p I * (if isB1 I then (1 : ℝ) else 0)) +
            (∑ I : Finset (Fin n), setWeight p I) * (20 * ε) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ Real.sqrt p + 1 * (20 * ε) := by
          rw [sum_setWeight]
          linarith
      _ ≤ 21 * ε := by linarith

/-! ## Section 4: Critical Index, Repaired `Proposition 4.12` (`[CSS16-P2-E2]`), and `Lemma 4.1` -/

/-- Permute the coordinates of an `LTFGate n` along `π : Equiv.Perm (Fin n)`. -/
def permGate {n : ℕ} (φ : LTFGate n) (π : Equiv.Perm (Fin n)) : LTFGate n where
  w := fun i => φ.w (π i)
  θ := φ.θ

/-- Coordinate permutation preserves the `expectRestrict` balance probability identically. -/
theorem expectRestrict_isTBalanced_perm {n : ℕ} (φ : LTFGate n) (π : Equiv.Perm (Fin n))
    (p t : ℝ) :
    expectRestrict p (fun I z => if IsTBalanced (φ.restrict I z) t then (1 : ℝ) else 0) =
      expectRestrict p
        (fun I z => if IsTBalanced ((permGate φ π).restrict I z) t then (1 : ℝ) else 0) := by
  unfold expectRestrict
  let permSet : Finset (Fin n) ≃ Finset (Fin n) :=
    { toFun := fun I => I.image π.symm
      invFun := fun J => J.image π
      left_inv := fun I => by
        ext i
        simp
      right_inv := fun J => by
        ext j
        simp }
  let permCube : Cube n ≃ Cube n :=
    { toFun := fun z j => z (π j)
      invFun := fun w i => w (π.symm i)
      left_inv := fun z => by funext i; simp
      right_inv := fun w => by funext j; simp }
  refine Fintype.sum_equiv permSet _ _ (fun I => ?_)
  dsimp [permSet]
  have hsw : setWeight p I = setWeight p (I.image π.symm) := by
    unfold setWeight
    refine Fintype.prod_equiv π.symm _ _ (fun i => ?_)
    have hmem : π.symm i ∈ I.image π.symm ↔ i ∈ I := by simp
    by_cases hi : i ∈ I <;> simp [hi]
  rw [hsw]
  congr 2
  refine Fintype.sum_equiv permCube _ _ (fun z => ?_)
  dsimp [permCube]
  have hbal : IsTBalanced (φ.restrict I z) t ↔
      IsTBalanced ((permGate φ π).restrict (I.image π.symm) (fun j => z (π j))) t := by
    unfold IsTBalanced LTFGate.norm2
    rw [restrict_normSq, restrict_normSq, (restrict_w_and_θ φ I z).2,
      (restrict_w_and_θ (permGate φ π) (I.image π.symm) (fun j => z (π j))).2]
    dsimp [permGate]
    have hsq : ∑ j ∈ I.image π.symm, φ.w (π j) ^ 2 = ∑ i ∈ I, φ.w i ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ hab => π.symm.injective hab)]
      simp
    have hcompl : Finset.univ \ I.image π.symm = (Finset.univ \ I).image π.symm := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hnot
        refine ⟨π j, ⟨?_, by simp⟩⟩
        intro hi
        exact hnot ⟨π j, hi, by simp⟩
      · rintro ⟨i, hi, rfl⟩ ⟨k, hk, hEq⟩
        have hik : k = i := π.symm.injective hEq
        exact hi (hik ▸ hk)
    have hθ : ∑ j ∈ Finset.univ \ I.image π.symm, φ.w (π j) * sgn (z (π j)) =
        ∑ i ∈ Finset.univ \ I, φ.w i * sgn (z i) := by
      rw [hcompl, Finset.sum_image (fun a _ b _ hab => π.symm.injective hab)]
      simp
    rw [hsq, hθ]
  by_cases h : IsTBalanced (φ.restrict I z) t
  · rw [ite_true_of h, ite_true_of (hbal.mp h)]
  · rw [ite_false_of h, ite_false_of (mt hbal.mpr h)]

/-- A weight vector `w : Fin n → ℝ` is sorted in non-increasing order of absolute value. -/
def IsAbsSorted {n : ℕ} (w : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, i ≤ j → |w j| ≤ |w i|

/-- For every `φ : LTFGate n`, `Tuple.sort (fun i => -|φ.w i|)` permutes `φ` into an `IsAbsSorted`
gate. -/
theorem exists_absSorted_perm {n : ℕ} (φ : LTFGate n) :
    ∃ π : Equiv.Perm (Fin n), IsAbsSorted (permGate φ π).w := by
  let π := Tuple.sort (fun i : Fin n => - |φ.w i|)
  refine ⟨π, fun i j hij => ?_⟩
  have hmono := Tuple.monotone_sort (fun k : Fin n => - |φ.w k|) hij
  dsimp [permGate, Function.comp] at hmono ⊢
  linarith

/-- Squared `L_2` norm `∑_{m ≥ k} w_m^2` of the tail of `w` starting at index `k`. -/
def tailSq {n : ℕ} (w : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ m : Fin n, if k ≤ m.1 then w m ^ 2 else 0

/-- `tailSq w k` is nonnegative. -/
theorem tailSq_nonneg {n : ℕ} (w : Fin n → ℝ) (k : ℕ) : 0 ≤ tailSq w k :=
  Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)

/-- `tailSq w` is antitone in `k`. -/
theorem tailSq_anti {n : ℕ} (w : Fin n → ℝ) {k1 k2 : ℕ} (hk : k1 ≤ k2) :
    tailSq w k2 ≤ tailSq w k1 := by
  refine Finset.sum_le_sum (fun m _ => ?_)
  by_cases h2 : k2 ≤ m.1
  · have h1 : k1 ≤ m.1 := hk.trans h2
    simp [h1, h2]
  · simp only [h2, ite_false]
    split_ifs <;> positivity

/-- Single-step splitting `tailSq w k = w ⟨k, hk⟩^2 + tailSq w (k + 1)` for `k < n`. -/
theorem tailSq_eq_add_succ {n : ℕ} (w : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    tailSq w k = w ⟨k, hk⟩ ^ 2 + tailSq w (k + 1) := by
  unfold tailSq
  let idx : Fin n := ⟨k, hk⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)]
  conv_rhs =>
    rw [← Finset.add_sum_erase Finset.univ
      (fun m : Fin n => if k + 1 ≤ m.1 then w m ^ 2 else 0) (Finset.mem_univ idx)]
  have hidx1 : (if k ≤ idx.1 then w idx ^ 2 else 0) = w idx ^ 2 := by simp [idx]
  have hidx2 : (if k + 1 ≤ idx.1 then w idx ^ 2 else 0) = 0 := by simp [idx]
  have hrest : ∑ m ∈ Finset.univ.erase idx, (if k ≤ m.1 then w m ^ 2 else 0) =
      ∑ m ∈ Finset.univ.erase idx, (if k + 1 ≤ m.1 then w m ^ 2 else 0) := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hne : m.1 ≠ k := fun hEq => (Finset.ne_of_mem_erase hm) (Fin.ext hEq)
    have hiff : (k ≤ m.1) ↔ (k + 1 ≤ m.1) := by omega
    by_cases h : k + 1 ≤ m.1
    · simp [h, hiff.mpr h]
    · have h' : ¬ (k ≤ m.1) := mt hiff.mp h
      simp [h, h']
  rw [hidx1, hidx2, hrest]
  ring

/-- The `0`-indexed tail `{m ≥ k}` of `w` is `ε`-regular. -/
def IsTailRegular {n : ℕ} (w : Fin n → ℝ) (ε : ℝ) (k : ℕ) : Prop :=
  ∀ m : Fin n, k ≤ m.1 → |w m| ≤ ε * Real.sqrt (tailSq w k)

/-- `IsTailRegular w ε n` holds vacuously because every `m : Fin n` has `m.1 < n`. -/
theorem isTailRegular_self {n : ℕ} (w : Fin n → ℝ) (ε : ℝ) : IsTailRegular w ε n :=
  fun m hm => absurd hm (not_le.mpr m.2)

/-- The `ε`-critical index `K ∈ {0, …, n}` of `w`: the least `k ≤ n` such that `IsTailRegular w ε k`.
-/
noncomputable def critIndex {n : ℕ} (w : Fin n → ℝ) (ε : ℝ) : ℕ :=
  Nat.find (⟨n, le_refl n, fun m hm => absurd hm (not_le.mpr m.2)⟩ :
    ∃ k : ℕ, k ≤ n ∧ IsTailRegular w ε k)

/-- `critIndex w ε ≤ n` and `IsTailRegular w ε (critIndex w ε)`. -/
theorem critIndex_spec {n : ℕ} (w : Fin n → ℝ) (ε : ℝ) :
    critIndex w ε ≤ n ∧ IsTailRegular w ε (critIndex w ε) :=
  Nat.find_spec (⟨n, le_refl n, fun m hm => absurd hm (not_le.mpr m.2)⟩ :
    ∃ k : ℕ, k ≤ n ∧ IsTailRegular w ε k)

/-- Every `k < critIndex w ε` satisfies `k < n` and `¬ IsTailRegular w ε k`. -/
theorem not_isTailRegular_of_lt_critIndex {n : ℕ} {w : Fin n → ℝ} {ε : ℝ} {k : ℕ}
    (hk : k < critIndex w ε) : k < n ∧ ¬ IsTailRegular w ε k := by
  have hle : critIndex w ε ≤ n := (critIndex_spec w ε).1
  have hk_lt_n : k < n := lt_of_lt_of_le hk hle
  have hmin := Nat.find_min
    (⟨n, le_refl n, fun m hm => absurd hm (not_le.mpr m.2)⟩ :
      ∃ k : ℕ, k ≤ n ∧ IsTailRegular w ε k) hk
  exact ⟨hk_lt_n, fun hreg => hmin ⟨hk_lt_n.le, hreg⟩⟩

/-- For `IsAbsSorted w`, `ε ≥ 0`, and `k < critIndex w ε` (`hk_n : k < n`),
`ε^2 · tailSq w k < w ⟨k, hk_n⟩^2` and `tailSq w (k + 1) ≤ (1 - ε^2) · tailSq w k`. -/
theorem tailSq_step_of_lt_critIndex {n : ℕ} {w : Fin n → ℝ} {ε : ℝ}
    (hsort : IsAbsSorted w) (hε : 0 ≤ ε) {k : ℕ} (hk : k < critIndex w ε) :
    let hk_n : k < n := (not_isTailRegular_of_lt_critIndex hk).1
    ε ^ 2 * tailSq w k < w ⟨k, hk_n⟩ ^ 2 ∧
      0 < |w ⟨k, hk_n⟩| ∧
      tailSq w (k + 1) ≤ (1 - ε ^ 2) * tailSq w k := by
  obtain ⟨hk_n, hnot_reg⟩ := not_isTailRegular_of_lt_critIndex hk
  dsimp only
  have hgt : ε * Real.sqrt (tailSq w k) < |w ⟨k, hk_n⟩| := by
    by_contra hle
    have hle' : |w ⟨k, hk_n⟩| ≤ ε * Real.sqrt (tailSq w k) := not_lt.mp hle
    apply hnot_reg
    intro m hm
    have hkm : (⟨k, hk_n⟩ : Fin n) ≤ m := hm
    exact (hsort ⟨k, hk_n⟩ m hkm).trans hle'
  have hnn : 0 ≤ ε * Real.sqrt (tailSq w k) := by positivity
  have habs_pos : 0 < |w ⟨k, hk_n⟩| := lt_of_le_of_lt hnn hgt
  have hsq_lt : ε ^ 2 * tailSq w k < w ⟨k, hk_n⟩ ^ 2 := by
    have h1 : (ε * Real.sqrt (tailSq w k)) ^ 2 < |w ⟨k, hk_n⟩| ^ 2 :=
      pow_lt_pow_left₀ hgt hnn (by norm_num)
    rw [mul_pow, Real.sq_sqrt (tailSq_nonneg w k), sq_abs] at h1
    exact h1
  have hsplit := tailSq_eq_add_succ w hk_n
  refine ⟨hsq_lt, habs_pos, ?_⟩
  linarith

/-- Multi-step geometric decay of `tailSq` below `critIndex w ε`: if `0 ≤ ε ≤ 1` and
`k + m ≤ critIndex w ε`, then `tailSq w (k + m) ≤ (1 - ε^2)^m · tailSq w k`. -/
theorem tailSq_add_le_pow_mul {n : ℕ} {w : Fin n → ℝ} {ε : ℝ}
    (hsort : IsAbsSorted w) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {k m : ℕ}
    (hkm : k + m ≤ critIndex w ε) :
    tailSq w (k + m) ≤ (1 - ε ^ 2) ^ m * tailSq w k := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hkm' : k + m < critIndex w ε := by omega
      have hstep := (tailSq_step_of_lt_critIndex hsort hε0 hkm').2.2
      have hih := ih hkm'.le
      have h1_nn : 0 ≤ 1 - ε ^ 2 := by nlinarith
      calc tailSq w (k + (m + 1))
          = tailSq w (k + m + 1) := by ring_nf
        _ ≤ (1 - ε ^ 2) * tailSq w (k + m) := hstep
        _ ≤ (1 - ε ^ 2) * ((1 - ε ^ 2) ^ m * tailSq w k) :=
            mul_le_mul_of_nonneg_left hih h1_nn
        _ = (1 - ε ^ 2) ^ (m + 1) * tailSq w k := by rw [pow_succ']; ring

/-- Block step parameter `L'_0(ε) = ⌈3 ln(1 / ε) / ε^2⌉₊` for `Proposition 4.12`. -/
noncomputable def blockStep (ε : ℝ) : ℕ :=
  Nat.ceil (3 * Real.log (1 / ε) / ε ^ 2)

/-- **Key `[CSS16-P2-E2]` Guard Lemma:** for `0 < ε ≤ 1 / 9`, `(1 - ε^2)^{blockStep ε} ≤ ε^2 / 9`.
-/
theorem pow_blockStep_le_eps_sq_div_nine {ε : ℝ} (hε0 : 0 < ε) (hε9 : ε ≤ 1 / 9) :
    (1 - ε ^ 2) ^ blockStep ε ≤ ε ^ 2 / 9 := by
  have h1_nn : 0 ≤ 1 - ε ^ 2 := by nlinarith
  have h1_exp : 1 - ε ^ 2 ≤ Real.exp (- ε ^ 2) := by
    have h := Real.add_one_le_exp (- ε ^ 2)
    linarith
  have hpow_exp : (1 - ε ^ 2) ^ blockStep ε ≤ Real.exp (- ε ^ 2 * (blockStep ε : ℝ)) := by
    calc (1 - ε ^ 2) ^ blockStep ε
        ≤ (Real.exp (- ε ^ 2)) ^ blockStep ε := pow_le_pow_left₀ h1_nn h1_exp _
      _ = Real.exp ((blockStep ε : ℝ) * (- ε ^ 2)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (- ε ^ 2 * (blockStep ε : ℝ)) := by ring_nf
  have hceil : 3 * Real.log (1 / ε) / ε ^ 2 ≤ (blockStep ε : ℝ) := Nat.le_ceil _
  have hmul : 3 * Real.log (1 / ε) ≤ ε ^ 2 * (blockStep ε : ℝ) := by
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
    linarith [(div_le_iff₀ hε2_pos).mp hceil]
  have hexp_le : Real.exp (- ε ^ 2 * (blockStep ε : ℝ)) ≤ ε ^ 3 := by
    have hle : Real.exp (- ε ^ 2 * (blockStep ε : ℝ)) ≤
        Real.exp (- 3 * Real.log (1 / ε)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hinv_pos : 0 < 1 / ε := one_div_pos.mpr hε0
    have heq : Real.exp (- 3 * Real.log (1 / ε)) = ε ^ 3 := by
      have hlog : - 3 * Real.log (1 / ε) = Real.log (ε ^ 3) := by
        rw [one_div, Real.log_inv, Real.log_pow]
        push_cast
        ring
      rw [hlog, Real.exp_log (pow_pos hε0 3)]
    rwa [heq] at hle
  have heps3 : ε ^ 3 ≤ ε ^ 2 / 9 := by
    have hε2_nn : 0 ≤ ε ^ 2 := sq_nonneg ε
    nlinarith
  exact (hpow_exp.trans hexp_le).trans heps3

/-- **Finite Erratum Witness (`[CSS16-P2-E2]`, `css16_prop_4_12_eps_half_decay_fails`):**
At `ε = 1 / 2 > 1 / 9`, `(1 - ε^2)^{12} = (3 / 4)^{12} > ε^2 / 9 = 1 / 36` (and
`blockStep (1 / 2) ≤ 12`), demonstrating why the `ε ≤ 1 / 9` guard in `[CSS16-P2-E2]` is
essential. -/
theorem css16_prop_4_12_eps_half_decay_fails :
    blockStep (1 / 2 : ℝ) ≤ 12 ∧
      (1 / 2 : ℝ) ^ 2 / 9 < (1 - (1 / 2 : ℝ) ^ 2) ^ 12 := by
  refine ⟨?_, by norm_num⟩
  unfold blockStep
  refine Nat.ceil_le.mpr ?_
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) he2
      _ = 1 := Real.log_exp 1
  have hrew : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
  rw [hrew]
  norm_num
  linarith

/-- **Finite Erratum Refutation (`css16_prop_4_12_two_thirds_typo_refuted_at_r3`):**
For the `3`-coordinate vector `u = (1, 2/3, 4/9)` obeying the paper's printed ratio `2 / 3`, the
distinct sign vectors `y1 = (false, true, true)` (`(+1, -1, -1)`) and `y2 = (true, false, false)`
(`(-1, +1, +1)`) produce `⟨u, y1⟩ = -1 / 9` and `⟨u, y2⟩ = 1 / 9`, both landing inside
`[-1 / 9, 1 / 9]` of width `2 / 9 = (1 / 2) · |u_2|`, refuting unique landing under ratio `2 / 3`.
-/
theorem css16_prop_4_12_two_thirds_typo_refuted_at_r3 :
    let u : Fin 3 → ℝ := ![1, 2 / 3, 4 / 9]
    let y1 : Cube 3 := ![false, true, true]
    let y2 : Cube 3 := ![true, false, false]
    (|u 1| ≤ (2 / 3 : ℝ) * |u 0| ∧ |u 2| ≤ (2 / 3 : ℝ) * |u 1|) ∧
      y1 ≠ y2 ∧
      linForm u y1 ∈ Set.Icc (- (1 / 9 : ℝ)) (1 / 9 : ℝ) ∧
      linForm u y2 ∈ Set.Icc (- (1 / 9 : ℝ)) (1 / 9 : ℝ) ∧
      ((1 / 9 : ℝ) - (- (1 / 9 : ℝ))) ≤ |u 2| / 2 := by
  dsimp only
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, by norm_num⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · simp [linForm, Fin.sum_univ_three]
    norm_num
  · simp [linForm, Fin.sum_univ_three]
    norm_num

/-- Telescoping geometric sum `2 · ∑_{m = 1}^{k - 1} (1 / 3)^m = 1 - (1 / 3)^{k - 1}` for `k ≥ 1`.
-/
theorem two_mul_sum_one_third_pow :
    ∀ k : ℕ, 1 ≤ k →
      2 * (∑ m ∈ Finset.Ico 1 k, (1 / 3 : ℝ) ^ m) = 1 - (1 / 3 : ℝ) ^ (k - 1)
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), mul_add,
        two_mul_sum_one_third_pow (k + 1) (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [pow_succ]
      norm_num
      ring

/-- Under `1 / 3` geometric decay (`|v_{j+1}| ≤ |v_j| / 3`) and `|v_{r-1}| > 0` (`r ≥ 1`), at most
one `y : Cube r` satisfies `linForm v y ∈ [c - R, c + R]` whenever `2 R < |v_{r-1}|`. -/
theorem card_sign_sum_in_small_interval_le_one {r : ℕ} (hr : 1 ≤ r) (v : Fin r → ℝ)
    (hdecay : ∀ (j : ℕ) (hj1 : j + 1 < r),
      |v ⟨j + 1, hj1⟩| ≤ |v ⟨j, Nat.lt_of_succ_lt hj1⟩| / 3)
    (hlast_pos : 0 < |v ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩|)
    (c R : ℝ) (hR : 2 * R < |v ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩|) :
    (Finset.univ.filter (fun y : Cube r =>
      linForm v y ∈ Set.Icc (c - R) (c + R))).card ≤ 1 := by
  -- Step-by-step power decay `|v ⟨a + d, _⟩| ≤ |v ⟨a, _⟩| * (1 / 3)^d`.
  have hpow_decay : ∀ (a d : ℕ) (had : a + d < r),
      |v ⟨a + d, had⟩| ≤ |v ⟨a, by omega⟩| * (1 / 3 : ℝ) ^ d := by
    intro a d
    induction d with
    | zero =>
        intro had
        simp
    | succ d ih =>
        intro had
        have h1 := hdecay (a + d) (by omega)
        have h2 := ih (by omega)
        have heq : (⟨a + d + 1, by omega⟩ : Fin r) = ⟨a + (d + 1), had⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq] at h1
        calc |v ⟨a + (d + 1), had⟩|
            ≤ |v ⟨a + d, by omega⟩| / 3 := h1
          _ ≤ (|v ⟨a, by omega⟩| * (1 / 3 : ℝ) ^ d) / 3 := by linarith
          _ = |v ⟨a, by omega⟩| * (1 / 3 : ℝ) ^ (d + 1) := by rw [pow_succ]; ring
  -- In particular `|v ⟨r - 1, _⟩| ≤ |v j|` for every `j : Fin r`.
  have hge_last : ∀ j : Fin r, |v ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩| ≤ |v j| := by
    intro j
    have hd : j.1 + (r - 1 - j.1) < r := by omega
    have h1 := hpow_decay j.1 (r - 1 - j.1) hd
    have heq : (⟨j.1 + (r - 1 - j.1), hd⟩ : Fin r) = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ :=
      Fin.ext (by dsimp; omega)
    have hpow_le1 : (1 / 3 : ℝ) ^ (r - 1 - j.1) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    rw [heq] at h1
    calc |v ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩|
        ≤ |v j| * (1 / 3 : ℝ) ^ (r - 1 - j.1) := h1
      _ ≤ |v j| * 1 := mul_le_mul_of_nonneg_left hpow_le1 (abs_nonneg _)
      _ = |v j| := mul_one _
  -- Tail sum bound `∑_{j > j0} |v j| < |v j0| / 2`.
  have htail_lt : ∀ j0 : Fin r,
      (∑ j ∈ Finset.univ.filter (fun j : Fin r => j0 < j), |v j|) < |v j0| / 2 := by
    intro j0
    have hv_pos : 0 < |v j0| := lt_of_lt_of_le hlast_pos (hge_last j0)
    have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin r => j0 < j), |v j| ≤
        ∑ m ∈ Finset.Ico 1 (r - j0.1), |v j0| * (1 / 3 : ℝ) ^ m := by
      refine Finset.sum_le_sum_of_injOn (fun j : Fin r => j.1 - j0.1) ?_ ?_ ?_ ?_
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        dsimp only at hab
        have ha' : j0.1 < a.1 := ha
        have hb' : j0.1 < b.1 := hb
        exact Fin.ext (by omega)
      · intro m hm
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
        have hlt : j0.1 < j.1 := (Finset.mem_filter.mp hj).2
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro j hj
        have hlt : j0.1 < j.1 := (Finset.mem_filter.mp hj).2
        have hd : j0.1 + (j.1 - j0.1) < r := by omega
        have h1 := hpow_decay j0.1 (j.1 - j0.1) hd
        have heq : (⟨j0.1 + (j.1 - j0.1), hd⟩ : Fin r) = j := Fin.ext (by dsimp; omega)
        rwa [heq] at h1
      · intro m _ _
        positivity
    rw [← Finset.mul_sum] at hsum_le
    have hk_ge1 : 1 ≤ r - j0.1 := by omega
    have htel := two_mul_sum_one_third_pow (r - j0.1) hk_ge1
    have hpow_pos : (0 : ℝ) < (1 / 3 : ℝ) ^ (r - j0.1 - 1) := by positivity
    have hgeom_lt : ∑ m ∈ Finset.Ico 1 (r - j0.1), (1 / 3 : ℝ) ^ m < 1 / 2 := by linarith
    have hmul_lt : |v j0| * (∑ m ∈ Finset.Ico 1 (r - j0.1), (1 / 3 : ℝ) ^ m) <
        |v j0| * (1 / 2) := mul_lt_mul_of_pos_left hgeom_lt hv_pos
    linarith
  -- Conclude `card ≤ 1`: any two distinct `y1 ≠ y2` differ in `linForm v` by `> |v_{r-1}| > 2 R`.
  refine Finset.card_le_one.mpr (fun y1 hy1 y2 hy2 => ?_)
  by_contra hne
  rw [Finset.mem_filter] at hy1 hy2
  have hdist_le : |linForm v y1 - linForm v y2| ≤ 2 * R :=
    abs_le.mpr ⟨by linarith [hy1.2.1, hy2.2.2], by linarith [hy1.2.2, hy2.2.1]⟩
  let diffSet : Finset (Fin r) := Finset.univ.filter (fun j : Fin r => y1 j ≠ y2 j)
  have hdiff_ne : diffSet.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    funext j
    by_contra hj
    have hmem : j ∈ diffSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty j hmem
  let j0 : Fin r := diffSet.min' hdiff_ne
  have hj0_mem : j0 ∈ diffSet := Finset.min'_mem diffSet hdiff_ne
  have hj0_ne : y1 j0 ≠ y2 j0 := (Finset.mem_filter.mp hj0_mem).2
  have hlt_eq : ∀ j : Fin r, j < j0 → y1 j = y2 j := by
    intro j hj
    by_contra hne_j
    have hmem : j ∈ diffSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩
    exact not_le.mpr hj (Finset.min'_le diffSet j hmem)
  have hlin_diff : linForm v y1 - linForm v y2 =
      v j0 * (sgn (y1 j0) - sgn (y2 j0)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin r => j0 < j),
          v j * (sgn (y1 j) - sgn (y2 j)) := by
    unfold linForm
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j0) (fun j : Fin r => j0 < j)]
    have hzero_low : ∑ j ∈ (Finset.univ.erase j0).filter (fun j : Fin r => ¬ (j0 < j)),
        v j * (sgn (y1 j) - sgn (y2 j)) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      rw [Finset.mem_filter, Finset.mem_erase] at hj
      have hj_lt : j < j0 := lt_of_le_of_ne (not_lt.mp hj.2) hj.1.1
      rw [hlt_eq j hj_lt, sub_self, mul_zero]
    have hhigh_eq : (Finset.univ.erase j0).filter (fun j : Fin r => j0 < j) =
        Finset.univ.filter (fun j : Fin r => j0 < j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      exact ⟨fun h => h.2, fun h => ⟨ne_of_gt h, h⟩⟩
    rw [hzero_low, add_zero, hhigh_eq]
  have hhead_abs : |v j0 * (sgn (y1 j0) - sgn (y2 j0))| = 2 * |v j0| := by
    rw [abs_mul]
    have hsgn : |sgn (y1 j0) - sgn (y2 j0)| = 2 := by
      revert hj0_ne
      cases y1 j0 <;> cases y2 j0 <;> norm_num
    rw [hsgn]
    ring
  have htail_abs :
      |∑ j ∈ Finset.univ.filter (fun j : Fin r => j0 < j), v j * (sgn (y1 j) - sgn (y2 j))| ≤
        2 * ∑ j ∈ Finset.univ.filter (fun j : Fin r => j0 < j), |v j| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    rw [abs_mul]
    have hsgn_le : |sgn (y1 j) - sgn (y2 j)| ≤ 2 := by
      cases y1 j <;> cases y2 j <;> norm_num
    calc |v j| * |sgn (y1 j) - sgn (y2 j)|
        ≤ |v j| * 2 := mul_le_mul_of_nonneg_left hsgn_le (abs_nonneg _)
      _ = 2 * |v j| := mul_comm _ _
  have hrev_tri :
      |v j0 * (sgn (y1 j0) - sgn (y2 j0))| -
        |∑ j ∈ Finset.univ.filter (fun j : Fin r => j0 < j), v j * (sgn (y1 j) - sgn (y2 j))| ≤
      |linForm v y1 - linForm v y2| := by
    rw [hlin_diff]
    have htr := abs_add_le
      (linForm v y1 - linForm v y2)
      (- ∑ j ∈ Finset.univ.filter (fun j : Fin r => j0 < j), v j * (sgn (y1 j) - sgn (y2 j)))
    rw [hlin_diff] at htr
    have hcanc : (v j0 * (sgn (y1 j0) - sgn (y2 j0)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin r => j0 < j), v j * (sgn (y1 j) - sgn (y2 j))) +
        (- ∑ j ∈ Finset.univ.filter (fun j : Fin r => j0 < j), v j * (sgn (y1 j) - sgn (y2 j))) =
        v j0 * (sgn (y1 j0) - sgn (y2 j0)) := by ring
    rw [hcanc, abs_neg] at htr
    linarith
  have htail_strict := htail_lt j0
  have hlast_le := hge_last j0
  linarith

/-- Two strictly monotone maps `Fin m → Fin n` with identical range are equal at every index. -/
theorem strictMono_eq_of_range_eq {m n : ℕ} {f g : Fin m → Fin n}
    (hf : StrictMono f) (hg : StrictMono g) (hrange : Set.range f = Set.range g) :
    ∀ k : Fin m, f k = g k := by
  intro k
  induction hk_val : k.1 using Nat.strong_induction_on generalizing k with
  | h v ih =>
    subst hk_val
    have hmem_g : f k ∈ Set.range g := hrange ▸ ⟨k, rfl⟩
    obtain ⟨j, hj⟩ := hmem_g
    have hmem_f : g k ∈ Set.range f := hrange.symm ▸ ⟨k, rfl⟩
    obtain ⟨i, hi⟩ := hmem_f
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · have hfj : f j = g j := ih j.1 hjk j rfl
      have hlt : f j < f k := hf hjk
      rw [hfj, hj] at hlt
      exact absurd hlt (lt_irrefl _)
    · exact hj.symm
    · rcases lt_trichotomy i k with hik | rfl | hki
      · have hfi : f i = g i := ih i.1 hik i rfl
        have hlt : g i < g k := hg hik
        rw [← hfi, hi] at hlt
        exact absurd hlt (lt_irrefl _)
      · exact hi
      · have h1 : g k < g j := hg hkj
        have h2 : f k < f i := hf hki
        rw [hj] at h1
        rw [hi] at h2
        exact absurd (lt_trans h1 h2) (lt_irrefl _)

/-- **Repaired CSS '16 `Proposition 4.12` (`[CSS16-P2-E2]`, `css16_proposition_4_12_repaired`):**
Let `0 < ε ≤ 1 / 9`, `r ≥ 1`, `L'_0 = blockStep ε`, off-by-one step `idx_j = j · (L'_0 + 1)`, and
`L = (r + 1) · (L'_0 + 1) + 1`. For every `φ : LTFGate n` with `IsAbsSorted φ.w`,
`L ≤ critIndex φ.w ε`, and every free-set `I : Finset (Fin n)` avoiding the first `L` coordinates
(`∀ i ∈ I, L ≤ i.1`):
1. Every adjacent block step satisfies strict `1 / 3` decay
   `|φ.w ⟨(j + 1)(L'_0 + 1), _⟩| ≤ |φ.w ⟨j(L'_0 + 1), _⟩| / 3` (`j ≤ r`), and
2. `Pr_{z ∼ Cube n}[φ.restrict I z is (1 / ε)-balanced] ≤ 2^{-r}`. -/
theorem css16_proposition_4_12_repaired {n r : ℕ} (hr : 1 ≤ r) {ε : ℝ}
    (hε0 : 0 < ε) (hε9 : ε ≤ 1 / 9) (φ : LTFGate n) (hsort : IsAbsSorted φ.w)
    (hK : (r + 1) * (blockStep ε + 1) + 1 ≤ critIndex φ.w ε)
    {I : Finset (Fin n)} (hI_avoid : ∀ i ∈ I, (r + 1) * (blockStep ε + 1) + 1 ≤ i.1) :
    (∀ (j : ℕ) (hj : j ≤ r),
      have h1 : (j + 1) * (blockStep ε + 1) < n :=
        lt_of_lt_of_le (by nlinarith) (hK.trans (critIndex_spec φ.w ε).1)
      have h0 : j * (blockStep ε + 1) < n :=
        lt_of_lt_of_le (by nlinarith) (hK.trans (critIndex_spec φ.w ε).1)
      |φ.w ⟨(j + 1) * (blockStep ε + 1), h1⟩| ≤
        |φ.w ⟨j * (blockStep ε + 1), h0⟩| / 3) ∧
    ((∑ z : Cube n, if IsTBalanced (φ.restrict I z) (1 / ε) then (1 : ℝ) else 0) / 2 ^ n ≤
      (1 / 2 : ℝ) ^ r) := by
  set s0 : ℕ := blockStep ε
  set L : ℕ := (r + 1) * (s0 + 1) + 1
  have hK_le_n : critIndex φ.w ε ≤ n := (critIndex_spec φ.w ε).1
  have hL_le_n : L ≤ n := hK.trans hK_le_n
  have hε1 : ε ≤ 1 := hε9.trans (by norm_num)
  have hpow_s0 : (1 - ε ^ 2) ^ s0 ≤ ε ^ 2 / 9 := pow_blockStep_le_eps_sq_div_nine hε0 hε9
  -- Prove the block tail decay and `1 / 3` ratio for all `j ≤ r`.
  have hblock_tail : ∀ (j : ℕ) (hj : j ≤ r),
      tailSq φ.w ((j + 1) * (s0 + 1)) ≤ (ε ^ 2 / 9) * tailSq φ.w (j * (s0 + 1) + 1) := by
    intro j hj
    have hidx_eq : (j + 1) * (s0 + 1) = (j * (s0 + 1) + 1) + s0 := by ring
    rw [hidx_eq]
    have hle_K : (j * (s0 + 1) + 1) + s0 ≤ critIndex φ.w ε := by
      have : (j + 1) * (s0 + 1) < L := by
        dsimp [L]
        nlinarith
      omega
    calc tailSq φ.w ((j * (s0 + 1) + 1) + s0)
        ≤ (1 - ε ^ 2) ^ s0 * tailSq φ.w (j * (s0 + 1) + 1) :=
          tailSq_add_le_pow_mul hsort hε0.le hε1 hle_K
      _ ≤ (ε ^ 2 / 9) * tailSq φ.w (j * (s0 + 1) + 1) :=
          mul_le_mul_of_nonneg_right hpow_s0 (tailSq_nonneg _ _)
  have hratio : ∀ (j : ℕ) (hj : j ≤ r),
      have h1 : (j + 1) * (s0 + 1) < n := lt_of_lt_of_le (by dsimp [L] at hL_le_n ⊢; nlinarith) hL_le_n
      have h0 : j * (s0 + 1) < n := lt_of_lt_of_le (by dsimp [L] at hL_le_n ⊢; nlinarith) hL_le_n
      |φ.w ⟨(j + 1) * (s0 + 1), h1⟩| ≤ |φ.w ⟨j * (s0 + 1), h0⟩| / 3 := by
    intro j hj h1 h0
    have hj_K : j * (s0 + 1) < critIndex φ.w ε := by
      have : j * (s0 + 1) < L := by dsimp [L]; nlinarith
      omega
    have hcrit_j := (tailSq_step_of_lt_critIndex hsort hε0.le hj_K).1
    have hanti := tailSq_anti φ.w (Nat.le_succ (j * (s0 + 1)))
    have hw1_le_tail : φ.w ⟨(j + 1) * (s0 + 1), h1⟩ ^ 2 ≤ tailSq φ.w ((j + 1) * (s0 + 1)) := by
      rw [tailSq_eq_add_succ φ.w h1]
      linarith [tailSq_nonneg φ.w ((j + 1) * (s0 + 1) + 1)]
    have hbt := hblock_tail j hj
    have hsq_le : |φ.w ⟨(j + 1) * (s0 + 1), h1⟩| ^ 2 ≤ (|φ.w ⟨j * (s0 + 1), h0⟩| / 3) ^ 2 := by
      rw [sq_abs, div_pow, sq_abs]
      have hε2_nn : 0 ≤ ε ^ 2 := sq_nonneg ε
      nlinarith
    exact le_of_sq_le_sq hsq_le (by positivity)
  refine ⟨hratio, ?_⟩
  -- Bound surviving weight norm `(1 / ε) * ‖w_I‖_2 ≤ |w_{idx_{r-1}}| / 9`.
  have hr1_lt_K : (r - 1) * (s0 + 1) < critIndex φ.w ε := by
    have : (r - 1) * (s0 + 1) < L := by
      dsimp [L]
      have hr' : r - 1 < r + 1 := by omega
      nlinarith
    omega
  have hr1_lt_n : (r - 1) * (s0 + 1) < n := lt_of_lt_of_le hr1_lt_K hK_le_n
  obtain ⟨hcrit_r1, hw_r1_pos, _⟩ := tailSq_step_of_lt_critIndex hsort hε0.le hr1_lt_K
  have htail_I : ∑ i ∈ I, φ.w i ^ 2 ≤ (ε ^ 2 / 81) * φ.w ⟨(r - 1) * (s0 + 1), hr1_lt_n⟩ ^ 2 := by
    have hI_le_tailL : ∑ i ∈ I, φ.w i ^ 2 ≤ tailSq φ.w L := by
      unfold tailSq
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hI_avoid i hi⟩
    have hL_ge : (r + 1) * (s0 + 1) ≤ L := by dsimp [L]; omega
    have hbt_r := hblock_tail r (le_refl r)
    have hbt_r1 := hblock_tail (r - 1) (by omega)
    have hr_sub : r - 1 + 1 = r := Nat.sub_add_cancel hr
    rw [hr_sub] at hbt_r1
    have hanti1 := tailSq_anti φ.w hL_ge
    have hanti2 := tailSq_anti φ.w (Nat.le_succ (r * (s0 + 1)))
    have hanti3 := tailSq_anti φ.w (Nat.le_succ ((r - 1) * (s0 + 1)))
    have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith
    have hε2_nn : 0 ≤ ε ^ 2 := sq_nonneg ε
    calc ∑ i ∈ I, φ.w i ^ 2
        ≤ tailSq φ.w ((r + 1) * (s0 + 1)) := hI_le_tailL.trans hanti1
      _ ≤ (ε ^ 2 / 9) * tailSq φ.w (r * (s0 + 1)) :=
          hbt_r.trans (mul_le_mul_of_nonneg_left hanti2 (by positivity))
      _ ≤ (ε ^ 2 / 9) * ((ε ^ 2 / 9) * tailSq φ.w ((r - 1) * (s0 + 1) + 1)) :=
          mul_le_mul_of_nonneg_left hbt_r1 (by positivity)
      _ = (ε ^ 2 / 81) * (ε ^ 2 * tailSq φ.w ((r - 1) * (s0 + 1) + 1)) := by ring
      _ ≤ (ε ^ 2 / 81) * (ε ^ 2 * tailSq φ.w ((r - 1) * (s0 + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hanti3 hε2_nn) (by positivity)
      _ ≤ (ε ^ 2 / 81) * φ.w ⟨(r - 1) * (s0 + 1), hr1_lt_n⟩ ^ 2 :=
          mul_le_mul_of_nonneg_left hcrit_r1.le (by positivity)
  set R_rad : ℝ := |φ.w ⟨(r - 1) * (s0 + 1), hr1_lt_n⟩| / 9
  have hnorm_rad : ∀ z : Cube n, (1 / ε) * (φ.restrict I z).norm2 ≤ R_rad := by
    intro z
    unfold LTFGate.norm2
    rw [restrict_normSq]
    have hsqrt_le : Real.sqrt (∑ i ∈ I, φ.w i ^ 2) ≤
        (ε / 9) * |φ.w ⟨(r - 1) * (s0 + 1), hr1_lt_n⟩| := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      calc ∑ i ∈ I, φ.w i ^ 2
          ≤ (ε ^ 2 / 81) * φ.w ⟨(r - 1) * (s0 + 1), hr1_lt_n⟩ ^ 2 := htail_I
        _ = ((ε / 9) * |φ.w ⟨(r - 1) * (s0 + 1), hr1_lt_n⟩|) ^ 2 := by
            rw [mul_pow, sq_abs]
            ring
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 1 / ε)
    have heq : (1 / ε) * ((ε / 9) * |φ.w ⟨(r - 1) * (s0 + 1), hr1_lt_n⟩|) = R_rad := by
      dsimp [R_rad]
      field_simp
    rwa [heq] at hmul
  -- Embed the `r` geometric indices `idx_0, …, idx_{r-1}` into `Fin n` via a strictly monotone map.
  let idxFun : Fin r → Fin n := fun j =>
    ⟨j.1 * (s0 + 1), lt_of_lt_of_le (by
      dsimp [L]
      have hj_lt : j.1 < r + 1 := by omega
      nlinarith) hL_le_n⟩
  have hidx_strict : StrictMono idxFun := by
    intro a b hab
    change a.1 * (s0 + 1) < b.1 * (s0 + 1)
    exact Nat.mul_lt_mul_of_pos_right hab (Nat.succ_pos s0)
  let Sr : Finset (Fin n) := Finset.univ.image idxFun
  have hSr_card : Sr.card = r := by
    dsimp [Sr]
    rw [Finset.card_image_of_injective _ hidx_strict.injective, Finset.card_univ, Fintype.card_fin]
  have hSr_sub_Jc : Sr ⊆ Finset.univ \ I := by
    intro i hi
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ i, fun hiI => ?_⟩
    have hge := hI_avoid i hiI
    rw [Finset.mem_image] at hi
    obtain ⟨j, _, rfl⟩ := hi
    change j.1 * (s0 + 1) ≥ L at hge
    have hlt : j.1 * (s0 + 1) < L := by
      dsimp [L]
      have : j.1 < r + 1 := by omega
      nlinarith
    omega
  -- Average over `z : Cube n` by conditioning outside `Sr` via `avg_z_avg_subcube_eq_avg Sr`.
  have havg_Sr := (avg_z_avg_subcube_eq_avg Sr (fun z : Cube n =>
    if IsTBalanced (φ.restrict I z) (1 / ε) then (1 : ℝ) else 0)).symm
  rw [havg_Sr]
  have h2_pos : (0 : ℝ) < 2 ^ n := by positivity
  -- Identify `Sr.orderEmbOfFin rfl` with `idxFun` via `strictMono_eq_of_range_eq`.
  let e2 : Fin Sr.card → Fin n := fun k => idxFun ⟨k.1, by omega⟩
  have he2_strict : StrictMono e2 := by
    intro a b hab
    exact hidx_strict (show (⟨a.1, by omega⟩ : Fin r) < ⟨b.1, by omega⟩ from hab)
  have hrange1 : Set.range (Sr.orderEmbOfFin rfl) = (Sr : Set (Fin n)) :=
    Finset.range_orderEmbOfFin Sr rfl
  have hrange2 : Set.range e2 = (Sr : Set (Fin n)) := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      have hk_lt : k.1 < r := by omega
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨k.1, hk_lt⟩, Finset.mem_univ _, rfl⟩)
    · intro hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      have hj_lt : j.1 < Sr.card := by omega
      exact ⟨⟨j.1, hj_lt⟩, rfl⟩
  have hiso_idx : ∀ k : Fin Sr.card,
      Sr.orderEmbOfFin rfl k = idxFun ⟨k.1, by omega⟩ :=
    strictMono_eq_of_range_eq (Sr.orderEmbOfFin rfl).strictMono he2_strict
      (hrange1.trans hrange2.symm)
  let vSr : Fin Sr.card → ℝ := fun k => φ.w (Sr.orderEmbOfFin rfl k)
  have hr_Sr : 1 ≤ Sr.card := by omega
  have hvSr_decay : ∀ (j : ℕ) (hj1 : j + 1 < Sr.card),
      |vSr ⟨j + 1, hj1⟩| ≤ |vSr ⟨j, Nat.lt_of_succ_lt hj1⟩| / 3 := by
    intro j hj1
    have hj_le : j ≤ r := by omega
    dsimp [vSr]
    rw [hiso_idx ⟨j + 1, hj1⟩, hiso_idx ⟨j, Nat.lt_of_succ_lt hj1⟩]
    exact hratio j hj_le
  have hvSr_last_eq : vSr ⟨Sr.card - 1, Nat.sub_lt hr_Sr Nat.one_pos⟩ =
      φ.w ⟨(r - 1) * (s0 + 1), hr1_lt_n⟩ := by
    dsimp [vSr]
    rw [hiso_idx ⟨Sr.card - 1, Nat.sub_lt hr_Sr Nat.one_pos⟩]
    congr 1
    apply Fin.ext
    change (Sr.card - 1) * (s0 + 1) = (r - 1) * (s0 + 1)
    rw [hSr_card]
  have hvSr_last_pos : 0 < |vSr ⟨Sr.card - 1, Nat.sub_lt hr_Sr Nat.one_pos⟩| := by
    rw [hvSr_last_eq]
    exact hw_r1_pos
  have h2R_lt : 2 * R_rad < |vSr ⟨Sr.card - 1, Nat.sub_lt hr_Sr Nat.one_pos⟩| := by
    rw [hvSr_last_eq]
    dsimp [R_rad]
    linarith
  -- Bound the conditional `Sr`-subcube average for each fixed background `z0 : Cube n`.
  have hz0_le : ∀ z0 : Cube n,
      (∑ u : Cube Sr.card,
        if IsTBalanced (φ.restrict I (expandSubcube Sr z0 u)) (1 / ε) then (1 : ℝ) else 0) /
          2 ^ Sr.card ≤ (1 / 2 : ℝ) ^ r := by
    intro z0
    let bgSum : ℝ := ∑ i ∈ (Finset.univ \ I) \ Sr, φ.w i * sgn (z0 i)
    have hpt_u : ∀ u : Cube Sr.card,
        (if IsTBalanced (φ.restrict I (expandSubcube Sr z0 u)) (1 / ε) then (1 : ℝ) else 0) ≤
          (if linForm vSr u ∈ Set.Icc ((φ.θ - bgSum) - R_rad) ((φ.θ - bgSum) + R_rad)
            then (1 : ℝ) else 0) := by
      intro u
      by_cases hb : IsTBalanced (φ.restrict I (expandSubcube Sr z0 u)) (1 / ε)
      · rw [ite_true_of hb]
        have hrad_u := hnorm_rad (expandSubcube Sr z0 u)
        unfold IsTBalanced at hb
        have hθ_le : |(φ.restrict I (expandSubcube Sr z0 u)).θ| ≤ R_rad := hb.le.trans hrad_u
        rw [(restrict_w_and_θ φ I (expandSubcube Sr z0 u)).2] at hθ_le
        have hsplit : ∑ i ∈ Finset.univ \ I, φ.w i * sgn (expandSubcube Sr z0 u i) =
            bgSum + linForm vSr u := by
          rw [← Finset.sum_sdiff hSr_sub_Jc]
          have hoff : ∑ i ∈ (Finset.univ \ I) \ Sr, φ.w i * sgn (expandSubcube Sr z0 u i) = bgSum := by
            refine Finset.sum_congr rfl (fun i hi => ?_)
            have hni : i ∉ Sr := (Finset.mem_sdiff.mp hi).2
            simp [expandSubcube, hni]
          have hon : ∑ i ∈ Sr, φ.w i * sgn (expandSubcube Sr z0 u i) = linForm vSr u := by
            unfold linForm
            rw [← Finset.sum_coe_sort Sr (fun i => φ.w i * sgn (expandSubcube Sr z0 u i))]
            refine Fintype.sum_equiv (Sr.orderIsoOfFin rfl).symm.toEquiv _ _ (fun x => ?_)
            have hx_eq : Sr.orderEmbOfFin rfl ((Sr.orderIsoOfFin rfl).symm x) = x.1 := by
              change ((Sr.orderIsoOfFin rfl ((Sr.orderIsoOfFin rfl).symm x) : ↥Sr) : Fin n) = x.1
              simp
            dsimp [vSr]
            rw [hx_eq]
            simp [expandSubcube, x.2]
          rw [hoff, hon]
        rw [hsplit] at hθ_le
        have hab := abs_le.mp hθ_le
        have hmem : linForm vSr u ∈ Set.Icc ((φ.θ - bgSum) - R_rad) ((φ.θ - bgSum) + R_rad) :=
          ⟨by linarith, by linarith⟩
        rw [ite_true_of hmem]
      · rw [ite_false_of hb]
        split_ifs <;> norm_num
    have hcard_le1 := card_sign_sum_in_small_interval_le_one hr_Sr vSr hvSr_decay hvSr_last_pos
      (φ.θ - bgSum) R_rad h2R_lt
    have hsum_le1 : (∑ u : Cube Sr.card,
        if IsTBalanced (φ.restrict I (expandSubcube Sr z0 u)) (1 / ε) then (1 : ℝ) else 0) ≤ 1 := by
      calc (∑ u : Cube Sr.card,
            if IsTBalanced (φ.restrict I (expandSubcube Sr z0 u)) (1 / ε) then (1 : ℝ) else 0)
          ≤ ∑ u : Cube Sr.card,
              (if linForm vSr u ∈ Set.Icc ((φ.θ - bgSum) - R_rad) ((φ.θ - bgSum) + R_rad)
                then (1 : ℝ) else 0) := Finset.sum_le_sum (fun u _ => hpt_u u)
        _ = ((Finset.univ.filter (fun u : Cube Sr.card =>
              linForm vSr u ∈ Set.Icc ((φ.θ - bgSum) - R_rad) ((φ.θ - bgSum) + R_rad))).card : ℝ) := by
            rw [← Finset.sum_filter]
            simp
        _ ≤ 1 := by exact_mod_cast hcard_le1
    have h2Sr_pos : (0 : ℝ) < 2 ^ Sr.card := by positivity
    calc (∑ u : Cube Sr.card,
          if IsTBalanced (φ.restrict I (expandSubcube Sr z0 u)) (1 / ε) then (1 : ℝ) else 0) /
            2 ^ Sr.card
        ≤ 1 / 2 ^ Sr.card := div_le_div_of_nonneg_right hsum_le1 h2Sr_pos.le
      _ = (1 / 2 : ℝ) ^ r := by rw [hSr_card, one_div_pow]
  calc (∑ z0 : Cube n,
        (∑ u : Cube Sr.card,
          if IsTBalanced (φ.restrict I (expandSubcube Sr z0 u)) (1 / ε) then (1 : ℝ) else 0) /
            2 ^ Sr.card) / 2 ^ n
      ≤ (∑ _z0 : Cube n, (1 / 2 : ℝ) ^ r) / 2 ^ n :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun z0 _ => hz0_le z0)) h2_pos.le
    _ = (1 / 2 : ℝ) ^ r := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [card_cube, mul_div_cancel_left₀ _ h2_pos.ne']

/-- Marginal inclusion probability `∑_I (if i ∈ I then setWeight p I else 0) = p`. -/
theorem sum_setWeight_mem {n : ℕ} (p : ℝ) (i : Fin n) :
    ∑ I : Finset (Fin n), (if i ∈ I then setWeight p I else 0) = p := by
  have hpt : ∀ I : Finset (Fin n),
      (if i ∈ I then setWeight p I else 0) =
        ∏ j : Fin n, (if j ∈ I then p else (if j = i then 0 else 1 - p)) := by
    intro I
    by_cases hi : i ∈ I
    · rw [ite_true_of hi]
      unfold setWeight
      refine Finset.prod_congr rfl (fun j _ => ?_)
      by_cases hj : j = i
      · subst hj
        simp [hi]
      · simp [hj]
    · rw [ite_false_of hi]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi]
  simp only [hpt]
  have hfin := sum_finset_prod (n := n) (fun j b =>
    if b = true then p else (if j = i then 0 else 1 - p))
  have hprod : ∏ j : Fin n,
      ((if (true : Bool) = true then p else if j = i then 0 else 1 - p) +
        (if (false : Bool) = true then p else if j = i then 0 else 1 - p)) = p := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  simpa using hfin.trans hprod

/-- Union bound on prefix survival: for `0 ≤ p ≤ 1` and `M : ℕ`,
`Pr_{I ∼ Ber(p)^n}[∃ i ∈ I, i.1 < M] ≤ p · M`. -/
theorem setWeight_exists_lt_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (M : ℕ) :
    ∑ I : Finset (Fin n), setWeight p I * (if ∃ i ∈ I, i.1 < M then (1 : ℝ) else 0) ≤
      p * (M : ℝ) := by
  let pref : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < M)
  have hpref_card : pref.card ≤ M := by
    calc pref.card
        ≤ (Finset.range M).card :=
          Finset.card_le_card_of_injOn Fin.val
            (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h => Fin.ext h)
      _ = M := Finset.card_range M
  have hpt : ∀ I : Finset (Fin n),
      setWeight p I * (if ∃ i ∈ I, i.1 < M then (1 : ℝ) else 0) ≤
        ∑ i ∈ pref, (if i ∈ I then setWeight p I else 0) := by
    intro I
    have hsw := setWeight_nonneg hp0 hp1 I
    by_cases hex : ∃ i ∈ I, i.1 < M
    · rw [ite_true_of hex, mul_one]
      obtain ⟨i0, hi0I, hi0M⟩ := hex
      have hi0_pref : i0 ∈ pref := Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0M⟩
      calc setWeight p I
          = (if i0 ∈ I then setWeight p I else 0) := (ite_true_of hi0I).symm
        _ ≤ ∑ i ∈ pref, (if i ∈ I then setWeight p I else 0) :=
            Finset.single_le_sum (f := fun i : Fin n => if i ∈ I then setWeight p I else 0)
              (fun i _ => by split_ifs; exact hsw; norm_num) hi0_pref
    · rw [ite_false_of hex, mul_zero]
      exact Finset.sum_nonneg (fun i _ => by split_ifs <;> positivity)
  calc ∑ I : Finset (Fin n), setWeight p I * (if ∃ i ∈ I, i.1 < M then (1 : ℝ) else 0)
      ≤ ∑ I : Finset (Fin n), ∑ i ∈ pref, (if i ∈ I then setWeight p I else 0) :=
        Finset.sum_le_sum (fun I _ => hpt I)
    _ = ∑ i ∈ pref, ∑ I : Finset (Fin n), (if i ∈ I then setWeight p I else 0) :=
        Finset.sum_comm
    _ = ∑ _i ∈ pref, p := Finset.sum_congr rfl (fun i _ => sum_setWeight_mem p i)
    _ = (pref.card : ℝ) * p := by simp [nsmul_eq_mul]
    _ ≤ (M : ℝ) * p := mul_le_mul_of_nonneg_right (by exact_mod_cast hpref_card) hp0
    _ = p * (M : ℝ) := mul_comm _ _

/-- **CSS '16 `Lemma 4.1` (`css16_lemma_4_1`, Random-Restriction Imbalance of Arbitrary LTFs):**
For every threshold gate `φ : LTFGate n` and every survival probability `0 < p ≤ 1`, under a
`p`-random restriction `(I, z) ∼ R_p^n`, the restricted gate `φ.restrict I z` is
`p^{-1/16}`-balanced (`IsTBalanced (φ.restrict I z) (p ^ (- (1 / 16 : ℝ)))`) with probability at
most `22 · p^{1/8}`. -/
theorem css16_lemma_4_1 {n : ℕ} (φ : LTFGate n) {p : ℝ}
    (hp_pos : 0 < p) (hp_le1 : p ≤ 1) :
    expectRestrict p
        (fun I z => if IsTBalanced (φ.restrict I z) (p ^ (- (1 / 16 : ℝ))) then (1 : ℝ) else 0) ≤
      22 * p ^ (1 / 8 : ℝ) := by
  by_cases hp_small : p ≤ (1 / 9 : ℝ) ^ 8
  · -- Main regime `0 < p ≤ 9^{-8}` (`ε = p^{1/8} ≤ 1/9`).
    set ε : ℝ := p ^ (1 / 8 : ℝ)
    set t : ℝ := p ^ (- (1 / 16 : ℝ))
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos hp_pos _
    have hε9 : ε ≤ 1 / 9 := by
      dsimp [ε]
      calc p ^ (1 / 8 : ℝ)
          ≤ ((1 / 9 : ℝ) ^ 8) ^ (1 / 8 : ℝ) :=
            Real.rpow_le_rpow hp_pos.le hp_small (by norm_num)
        _ = 1 / 9 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
    have hp_eq_eps8 : p = ε ^ 8 := by
      dsimp [ε]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      norm_num
    have ht_le_inv_eps : t ≤ 1 / ε := by
      dsimp [t, ε]
      rw [one_div (p ^ (1 / 8 : ℝ)), ← Real.rpow_neg hp_pos.le]
      exact Real.rpow_le_rpow_of_exponent_ge hp_pos hp_le1 (by norm_num)
    -- Permute `φ` so its weights are sorted in non-increasing order of absolute value.
    obtain ⟨π, hsort⟩ := exists_absSorted_perm φ
    rw [expectRestrict_isTBalanced_perm φ π p t]
    set ψ : LTFGate n := permGate φ π
    -- Set `r = ⌈1 / ε⌉₊` (so `2^{-r} ≤ ε` and `r ≥ 9`) and `L = (r + 1)(blockStep ε + 1) + 1`.
    let r : ℕ := Nat.ceil (1 / ε)
    have hinv_ge9 : (9 : ℝ) ≤ 1 / ε := by
      rw [le_div_iff₀ hε_pos]
      linarith
    have hr_ge1 : 1 ≤ r := by
      have h9 : (9 : ℝ) ≤ (r : ℝ) := hinv_ge9.trans (Nat.le_ceil (1 / ε))
      have h9' : 9 ≤ r := by exact_mod_cast h9
      omega
    have h2r_le_eps : (1 / 2 : ℝ) ^ r ≤ ε := by
      have hr_lt_2r : (r : ℝ) < (2 : ℝ) ^ r := by exact_mod_cast Nat.lt_two_pow_self
      have hinv_le_2r : 1 / ε ≤ (2 : ℝ) ^ r := (Nat.le_ceil (1 / ε)).trans hr_lt_2r.le
      rw [one_div_pow]
      have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      rw [div_le_iff₀ h2r_pos]
      have hmul := (div_le_iff₀ hε_pos).mp hinv_le_2r
      linarith
    set s0 : ℕ := blockStep ε
    set L : ℕ := (r + 1) * (s0 + 1) + 1
    have hpL_le_eps : p * (L : ℝ) ≤ ε := by
      have hr_lt : (r : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ 2 / ε := by
        push_cast
        have h2e : (2 : ℝ) ≤ 1 / ε := by linarith
        have h2div : 2 / ε = 1 / ε + 1 / ε := by ring
        linarith
      have hlog_le : Real.log (1 / ε) ≤ 1 / ε := by
        have h1 := Real.add_one_le_exp (Real.log (1 / ε))
        rw [Real.exp_log (by positivity)] at h1
        linarith
      have harg_nn : 0 ≤ 3 * Real.log (1 / ε) / ε ^ 2 := by
        have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by linarith)
        positivity
      have hs0_lt : (s0 : ℝ) < 3 * Real.log (1 / ε) / ε ^ 2 + 1 := Nat.ceil_lt_add_one harg_nn
      have hdiv_le : 3 * Real.log (1 / ε) / ε ^ 2 ≤ 3 / ε ^ 3 := by
        have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
        calc 3 * Real.log (1 / ε) / ε ^ 2
            ≤ 3 * (1 / ε) / ε ^ 2 :=
              div_le_div_of_nonneg_right (by linarith) hε2_pos.le
          _ = 3 / ε ^ 3 := by field_simp
      have hinv3_ge : (2 : ℝ) ≤ 1 / ε ^ 3 := by
        rw [le_div_iff₀ (pow_pos hε_pos 3)]
        have hε3 : ε ^ 3 ≤ (1 / 9 : ℝ) ^ 3 := pow_le_pow_left₀ hε_pos.le hε9 3
        linarith
      have hs01_le : ((s0 + 1 : ℕ) : ℝ) ≤ 4 / ε ^ 3 := by
        push_cast
        have : 3 / ε ^ 3 + 2 ≤ 4 / ε ^ 3 := by
          have hsub : 4 / ε ^ 3 - (3 / ε ^ 3 + 2) = 1 / ε ^ 3 - 2 := by ring
          linarith
        linarith
      have hL_le : (L : ℝ) ≤ 9 / ε ^ 4 := by
        have hprod : ((r + 1 : ℕ) : ℝ) * ((s0 + 1 : ℕ) : ℝ) ≤ (2 / ε) * (4 / ε ^ 3) :=
          mul_le_mul hr1_le hs01_le (by positivity) (by positivity)
        have hrew : (2 / ε) * (4 / ε ^ 3) = 8 / ε ^ 4 := by field_simp; ring
        have hinv4_ge1 : (1 : ℝ) ≤ 1 / ε ^ 4 := by
          rw [le_div_iff₀ (pow_pos hε_pos 4)]
          have : ε ^ 4 ≤ (1 / 9 : ℝ) ^ 4 := pow_le_pow_left₀ hε_pos.le hε9 4
          linarith
        have hadd1 : 8 / ε ^ 4 + 1 ≤ 9 / ε ^ 4 := by
          have : 9 / ε ^ 4 - (8 / ε ^ 4 + 1) = 1 / ε ^ 4 - 1 := by ring
          linarith
        dsimp [L]
        push_cast at hprod ⊢
        linarith
      calc p * (L : ℝ)
          ≤ ε ^ 8 * (9 / ε ^ 4) := by
            rw [hp_eq_eps8]
            exact mul_le_mul_of_nonneg_left hL_le (pow_nonneg hε_pos.le 8)
        _ = (9 * ε ^ 3) * ε := by field_simp
        _ ≤ 1 * ε := by
            refine mul_le_mul_of_nonneg_right ?_ hε_pos.le
            have : ε ^ 3 ≤ (1 / 9 : ℝ) ^ 3 := pow_le_pow_left₀ hε_pos.le hε9 3
            linarith
        _ = ε := one_mul ε
    set K : ℕ := critIndex ψ.w ε
    have h2_pos : (0 : ℝ) < 2 ^ n := by positivity
    have havg_le1 : ∀ I : Finset (Fin n),
        (∑ z : Cube n, if IsTBalanced (ψ.restrict I z) t then (1 : ℝ) else 0) / 2 ^ n ≤ 1 := by
      intro I
      rw [div_le_one h2_pos]
      calc ∑ z : Cube n, (if IsTBalanced (ψ.restrict I z) t then (1 : ℝ) else 0)
          ≤ ∑ _z : Cube n, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
        _ = 2 ^ n := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            exact card_cube n
    by_cases hLK : L ≤ K
    · -- Case 2a (`L ≤ critIndex ψ.w ε`): union bound on `i.1 < L` + `Proposition 4.12` (`≤ 2 ε`).
      unfold expectRestrict
      have hsplit_I : ∀ I : Finset (Fin n),
          setWeight p I *
            ((∑ z : Cube n, if IsTBalanced (ψ.restrict I z) t then (1 : ℝ) else 0) / 2 ^ n) ≤
          setWeight p I * (if ∃ i ∈ I, i.1 < L then (1 : ℝ) else 0) +
            setWeight p I * ε := by
        intro I
        have hsw := setWeight_nonneg hp_pos.le hp_le1 I
        by_cases hex : ∃ i ∈ I, i.1 < L
        · rw [ite_true_of hex]
          have h1 := havg_le1 I
          nlinarith
        · rw [ite_false_of hex, mul_zero, zero_add]
          have havoid : ∀ i ∈ I, L ≤ i.1 := fun i hi => not_lt.mp (fun hlt => hex ⟨i, hi, hlt⟩)
          have hprop := (css16_proposition_4_12_repaired hr_ge1 hε_pos hε9 ψ hsort hLK havoid).2
          have hpt_t : ∀ z : Cube n,
              (if IsTBalanced (ψ.restrict I z) t then (1 : ℝ) else 0) ≤
                (if IsTBalanced (ψ.restrict I z) (1 / ε) then (1 : ℝ) else 0) := by
            intro z
            by_cases hb : IsTBalanced (ψ.restrict I z) t
            · rw [ite_true_of hb]
              have hb' : IsTBalanced (ψ.restrict I z) (1 / ε) := by
                unfold IsTBalanced at hb ⊢
                have hnn := (ψ.restrict I z).norm2_nonneg
                exact lt_of_lt_of_le hb (mul_le_mul_of_nonneg_right ht_le_inv_eps hnn)
              rw [ite_true_of hb']
            · rw [ite_false_of hb]
              split_ifs <;> norm_num
          have hle_inv : (∑ z : Cube n,
              if IsTBalanced (ψ.restrict I z) t then (1 : ℝ) else 0) / 2 ^ n ≤
              (∑ z : Cube n,
                if IsTBalanced (ψ.restrict I z) (1 / ε) then (1 : ℝ) else 0) / 2 ^ n :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum (fun z _ => hpt_t z)) h2_pos.le
          exact mul_le_mul_of_nonneg_left ((hle_inv.trans hprop).trans h2r_le_eps) hsw
      calc ∑ I : Finset (Fin n), setWeight p I *
            ((∑ z : Cube n, if IsTBalanced (ψ.restrict I z) t then (1 : ℝ) else 0) / 2 ^ n)
          ≤ ∑ I : Finset (Fin n),
              (setWeight p I * (if ∃ i ∈ I, i.1 < L then (1 : ℝ) else 0) +
                setWeight p I * ε) :=
            Finset.sum_le_sum (fun I _ => hsplit_I I)
        _ = (∑ I : Finset (Fin n), setWeight p I * (if ∃ i ∈ I, i.1 < L then (1 : ℝ) else 0)) +
              (∑ I : Finset (Fin n), setWeight p I) * ε := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ ≤ p * (L : ℝ) + 1 * ε := by
            rw [sum_setWeight]
            exact add_le_add (setWeight_exists_lt_le (n := n) hp_pos.le hp_le1 L) (le_refl (1 * ε))
        _ ≤ 22 * ε := by linarith
    · -- Case 2b (`critIndex ψ.w ε < L`): union bound on `i.1 < K` + `Lemma 4.11` on `n`-var tail gate.
      have hKL : K < L := not_le.mp hLK
      have hpK_le_eps : p * (K : ℝ) ≤ ε := by
        have hK_le_L : (K : ℝ) ≤ (L : ℝ) := by exact_mod_cast hKL.le
        exact (mul_le_mul_of_nonneg_left hK_le_L hp_pos.le).trans hpL_le_eps
      let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => K ≤ i.1)
      let H : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < K)
      let ψTail : Cube n → LTFGate n := fun z0 =>
        { w := fun i => if K ≤ i.1 then ψ.w i else 0
          θ := ψ.θ - ∑ i ∈ H, ψ.w i * sgn (z0 i) }
      have hTail_normSq : ∀ z0 : Cube n, (ψTail z0).normSq = tailSq ψ.w K := by
        intro z0
        unfold LTFGate.normSq tailSq
        refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp [ψTail]
        split_ifs <;> ring
      have hTail_reg : ∀ z0 : Cube n, IsEpsRegular (ψTail z0).w ε := by
        intro z0 i
        change |(ψTail z0).w i| ≤ ε * Real.sqrt ((ψTail z0).normSq)
        rw [hTail_normSq z0]
        dsimp [ψTail]
        by_cases hi : K ≤ i.1
        · rw [ite_true_of hi]
          exact (critIndex_spec ψ.w ε).2 i hi
        · rw [ite_false_of hi, abs_zero]
          positivity
      -- When `I` avoids `{i | i.1 < K}`, `ψ.restrict I (patch T z0 x)` and `(ψTail z0).restrict I x`
      -- have identical `.norm2` and `.θ`!
      have hbal_patch : ∀ (I : Finset (Fin n)) (_havoid : ∀ i ∈ I, K ≤ i.1) (z0 x : Cube n),
          IsTBalanced (ψ.restrict I (patch T z0 x)) t ↔
            IsTBalanced ((ψTail z0).restrict I x) t := by
        intro I havoid z0 x
        unfold IsTBalanced LTFGate.norm2
        rw [restrict_normSq, restrict_normSq,
          (restrict_w_and_θ ψ I (patch T z0 x)).2,
          (restrict_w_and_θ (ψTail z0) I x).2]
        have hsq_eq : ∑ i ∈ I, (ψTail z0).w i ^ 2 = ∑ i ∈ I, ψ.w i ^ 2 := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          dsimp [ψTail]
          rw [ite_true_of (havoid i hi)]
        have hH_sub : H ⊆ Finset.univ \ I := by
          intro i hi
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ i, fun hiI => ?_⟩
          have h1 := (Finset.mem_filter.mp hi).2
          have h2 := havoid i hiI
          omega
        have hθ_eq : ψ.θ - ∑ i ∈ Finset.univ \ I, ψ.w i * sgn (patch T z0 x i) =
            (ψTail z0).θ - ∑ i ∈ Finset.univ \ I, (ψTail z0).w i * sgn (x i) := by
          dsimp [ψTail]
          rw [← Finset.sum_sdiff hH_sub]
          conv_rhs => rw [← Finset.sum_sdiff hH_sub]
          have hH_lhs : ∑ i ∈ H, ψ.w i * sgn (patch T z0 x i) =
              ∑ i ∈ H, ψ.w i * sgn (z0 i) := by
            refine Finset.sum_congr rfl (fun i hi => ?_)
            have hlt : i.1 < K := (Finset.mem_filter.mp hi).2
            have hniT : i ∉ T := by
              simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            simp [patch, hniT]
          have hH_rhs : ∑ i ∈ H, (if K ≤ i.1 then ψ.w i else 0) * sgn (x i) = 0 := by
            refine Finset.sum_eq_zero (fun i hi => ?_)
            have hlt : ¬ (K ≤ i.1) := not_le.mpr (Finset.mem_filter.mp hi).2
            simp [hlt]
          have hrest : ∑ i ∈ (Finset.univ \ I) \ H, ψ.w i * sgn (patch T z0 x i) =
              ∑ i ∈ (Finset.univ \ I) \ H, (if K ≤ i.1 then ψ.w i else 0) * sgn (x i) := by
            refine Finset.sum_congr rfl (fun i hi => ?_)
            have hnotH : i ∉ H := (Finset.mem_sdiff.mp hi).2
            have hgeK : K ≤ i.1 := by
              simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hnotH
              omega
            have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgeK⟩
            simp [patch, hiT, hgeK]
          rw [hH_lhs, hH_rhs, hrest]
          ring
        rw [hsq_eq, hθ_eq]
      unfold expectRestrict
      have hsplit_I : ∀ I : Finset (Fin n),
          setWeight p I *
            ((∑ z : Cube n, if IsTBalanced (ψ.restrict I z) t then (1 : ℝ) else 0) / 2 ^ n) ≤
          setWeight p I * (if ∃ i ∈ I, i.1 < K then (1 : ℝ) else 0) +
            (∑ z0 : Cube n,
              setWeight p I *
                ((∑ x : Cube n,
                  if IsTBalanced ((ψTail z0).restrict I x) t then (1 : ℝ) else 0) / 2 ^ n)) /
              2 ^ n := by
        intro I
        have hsw := setWeight_nonneg hp_pos.le hp_le1 I
        have hrhs_nn : 0 ≤ (∑ z0 : Cube n,
            setWeight p I *
              ((∑ x : Cube n,
                if IsTBalanced ((ψTail z0).restrict I x) t then (1 : ℝ) else 0) / 2 ^ n)) /
            2 ^ n :=
          div_nonneg (Finset.sum_nonneg (fun _ _ => mul_nonneg hsw
            (div_nonneg (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) h2_pos.le)))
            h2_pos.le
        by_cases hex : ∃ i ∈ I, i.1 < K
        · rw [ite_true_of hex]
          have h1 := havg_le1 I
          nlinarith
        · rw [ite_false_of hex, mul_zero, zero_add]
          have havoid : ∀ i ∈ I, K ≤ i.1 := fun i hi => not_lt.mp (fun hlt => hex ⟨i, hi, hlt⟩)
          have hpatch_avg :
              (∑ z : Cube n, if IsTBalanced (ψ.restrict I z) t then (1 : ℝ) else 0) / 2 ^ n =
                (∑ z0 : Cube n,
                  (∑ x : Cube n,
                    if IsTBalanced ((ψTail z0).restrict I x) t then (1 : ℝ) else 0) / 2 ^ n) /
                  2 ^ n := by
            have h1 := (avg_z_avg_subcube_eq_avg T
              (fun z : Cube n => if IsTBalanced (ψ.restrict I z) t then (1 : ℝ) else 0)).symm
            rw [h1]
            congr 1
            refine Finset.sum_congr rfl (fun z0 _ => ?_)
            have hsub := avg_subcube_eq_avg_patch T z0
              (fun z : Cube n => if IsTBalanced (ψ.restrict I z) t then (1 : ℝ) else 0)
            rw [hsub]
            congr 1
            refine Finset.sum_congr rfl (fun x _ => ?_)
            by_cases hb : IsTBalanced (ψ.restrict I (patch T z0 x)) t
            · rw [ite_true_of hb, ite_true_of ((hbal_patch I havoid z0 x).mp hb)]
            · rw [ite_false_of hb, ite_false_of (mt (hbal_patch I havoid z0 x).mpr hb)]
          rw [hpatch_avg, ← mul_div_assoc, Finset.mul_sum]
      calc ∑ I : Finset (Fin n), setWeight p I *
            ((∑ z : Cube n, if IsTBalanced (ψ.restrict I z) t then (1 : ℝ) else 0) / 2 ^ n)
          ≤ ∑ I : Finset (Fin n),
              (setWeight p I * (if ∃ i ∈ I, i.1 < K then (1 : ℝ) else 0) +
                (∑ z0 : Cube n,
                  setWeight p I *
                    ((∑ x : Cube n,
                      if IsTBalanced ((ψTail z0).restrict I x) t then (1 : ℝ) else 0) / 2 ^ n)) /
                  2 ^ n) :=
            Finset.sum_le_sum (fun I _ => hsplit_I I)
        _ = (∑ I : Finset (Fin n), setWeight p I * (if ∃ i ∈ I, i.1 < K then (1 : ℝ) else 0)) +
              (∑ z0 : Cube n,
                expectRestrict p
                  (fun I x => if IsTBalanced ((ψTail z0).restrict I x) t then (1 : ℝ) else 0)) /
                2 ^ n := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_comm]
            rfl
        _ ≤ p * (K : ℝ) + (∑ _z0 : Cube n, (21 * ε)) / 2 ^ n := by
            have h1 := setWeight_exists_lt_le (n := n) hp_pos.le hp_le1 K
            have h2 : (∑ z0 : Cube n,
                expectRestrict p
                  (fun I x => if IsTBalanced ((ψTail z0).restrict I x) t then (1 : ℝ) else 0)) /
                2 ^ n ≤ (∑ _z0 : Cube n, (21 * ε)) / 2 ^ n :=
              div_le_div_of_nonneg_right
                (Finset.sum_le_sum (fun z0 _ =>
                  css16_lemma_4_11_regular_case (ψTail z0) hp_pos hp_small (hTail_reg z0)))
                h2_pos.le
            exact add_le_add h1 h2
        _ = p * (K : ℝ) + 21 * ε := by
            congr 1
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rw [card_cube, mul_div_cancel_left₀ _ h2_pos.ne']
        _ ≤ 22 * ε := by linarith
  · -- Large-`p` regime `9^{-8} < p ≤ 1`: `22 · p^{1/8} > 22 / 9 > 1 ≥ expectRestrict p (...)`.
    have hp_gt : (1 / 9 : ℝ) ^ 8 ≤ p := (not_le.mp hp_small).le
    have hp18_ge : (1 / 9 : ℝ) ≤ p ^ (1 / 8 : ℝ) := by
      calc (1 / 9 : ℝ)
          = ((1 / 9 : ℝ) ^ 8) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ p ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by norm_num) hp_gt (by norm_num)
    have hle1 : expectRestrict p
        (fun I z => if IsTBalanced (φ.restrict I z) (p ^ (- (1 / 16 : ℝ))) then (1 : ℝ) else 0) ≤
        1 := by
      calc expectRestrict p
            (fun I z => if IsTBalanced (φ.restrict I z) (p ^ (- (1 / 16 : ℝ))) then (1 : ℝ) else 0)
          ≤ expectRestrict (n := n) p (fun _ _ => (1 : ℝ)) :=
            expectRestrict_mono hp_pos.le hp_le1 (fun _ _ => by split_ifs <;> norm_num)
        _ = 1 := expectRestrict_const p 1
    linarith

end PNP.CSS16LTFRegularAntiConcCore

