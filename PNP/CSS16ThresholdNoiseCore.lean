/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KOS04PeresHalfspaceNoiseCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.NormNum

/-!
# CSS '16 Threshold-Circuit Noise Sensitivity, Random Restrictions, and Gate-Complexity Parity Bounds

This module develops the threshold-circuit foundation, random-restriction variance calculus, and
tight gate-complexity noise-sensitivity and `Parity_n` correlation bounds of Ruiwen Chen, Rahul
Santhanam, and Srikanth Srinivasan, *Average-Case Lower Bounds and Satisfiability Algorithms for
Small Threshold Circuits* (*31st Conference on Computational Complexity (CCC 2016)*, LIPIcs Vol. 50,
pp. 1:1–1:35, `https://doi.org/10.4230/LIPIcs.CCC.2016.1`; ECCC `TR15-191`), building directly on
Peres's halfspace noise-sensitivity theorem in `PNP.KOS04PeresHalfspaceNoiseCore`.

## Main Contents

1. **Boolean Correlation, Fractional Distance, Variance, and `Parity_n` (`Section 1`):**
   - Defines `parityBool`, `fracDist`, `boolCorr`, `boolVar` (`2 * NS_{1/2}(f)`), and the majority
     constant `majBit`.
   - Proves `Fact 2.3` (`boolCorr_mem_Icc`, `boolCorr_eq_abs_one_sub_two_dist`,
     `boolCorr_triangle_dist`) and `Fact 2.6` (`fracDist_majBit_le_half_boolVar`,
     `boolVar_le_four_mul_fracDist_majBit`).
   - Repairs the published constant typo in Appendix A `Proposition 2.5` (`Corr(Par_m, g) ≤ Var(g)`
     via `boolCorr_parity_le_boolVar`, paired with the sharp `m = 1` refutation
     `css16_prop_2_5_half_var_typo_refuted_at_m1` showing `Corr(Par_1, Par_1) = 1 > Var(Par_1)/2`).
2. **Random Restrictions `R_q^n`, Subcube Bijections, `Proposition 2.5`, and `Proposition 3.2`
   (`Section 2`):**
   - Formalizes `R_q^n` via coordinate survival weights `setWeight q I` and subcube maps `patch` /
     `expandSubcube` / `restrictSubcube`, proving exact subcube averaging
     (`avg_subcube_eq_avg_patch`) and restriction-noise composition
     (`noiseSens_mul_eq_expect_restrict`).
   - Proves `Proposition 2.5(1)` (`css16_prop_2_5_part1`), repaired `Proposition 2.5(2)`
     (`css16_prop_2_5_part2`: `Corr(f, Par_n) ≤ 4 * NS_p(f)` for `n ≥ 2` and `1/n ≤ p ≤ 1/2`, paired
     with `css16_prop_2_5_p_gt_half_counterexample` at `n = 2, p = 1`), `Corollary 2.12`
     (`css16_cor_2_12_halfspace_parity_corr`), and `Proposition 3.2` (`css16_prop_3_2`).
3. **Arbitrary-Real-Weight DAG Threshold Circuits and Bottom-Layer Collapse (`Section 3`):**
   - Defines `InputLit`, `LTFGate`, and `ThresholdCircuit n d` allowing non-layered direct wires
     from input variables into arbitrary higher-depth gates, together with literal substitution
     (`subst`) and depth-reducing bottom-layer replacement (`collapseBottom`).
4. **Gate-Complexity Noise Sensitivity and Tight `Parity_n` Correlation (`Section 4`):**
   - **`Theorem 3.1` (`css16_theorem_3_1`):** Every depth-`d` (`d ≥ 1`) threshold circuit `C` with
     `k` threshold gates and all `p, q ∈ [0, 1]` satisfies
     `NS_{p^{d-1} q}(C) ≤ 2 k √p + √(2 q)` with an explicit depth-independent constant.
   - **`Corollary 3.3` (`css16_corollary_3_3`):** For `d ≥ 2`, `n ≥ 2`, `δ ≥ 0`, and
     `k ≤ δ n^{1/(2(d-1))}`, `Corr(C, Par_n) ≤ 14 · δ^{1 - 1/d}`.

## References

- Ruiwen Chen, Rahul Santhanam, and Srikanth Srinivasan (2016), *Average-Case Lower Bounds and
  Satisfiability Algorithms for Small Threshold Circuits*, *CCC 2016*, LIPIcs Vol. 50, pp. 1:1–1:35
  (`https://doi.org/10.4230/LIPIcs.CCC.2016.1`).
- Adam R. Klivans, Ryan O'Donnell, and Rocco A. Servedio (2004), *Learning intersections and
  thresholds of halfspaces*, *J. Comput. System Sci.* 68(4):808–840
  (`https://doi.org/10.1016/j.jcss.2003.11.002`).
- Kai-Yeung Siu, Vwani P. Roychowdhury, and Thomas Kailath (1994), *Rational approximation
  techniques for analysis of neural networks*, *IEEE Trans. Inform. Theory* 40(2):455–466
  (`https://doi.org/10.1109/18.312168`).
-/

set_option autoImplicit false

namespace PNP.CSS16ThresholdNoiseCore

open scoped BigOperators
open Finset
open PNP.KOS04PeresHalfspaceNoiseCore

/-! ## Section 1: Parity, Fractional Distance, Correlation, and Variance -/

/-- The Boolean parity function `Par_n` on `Cube n`, encoded so that `sgn (parityBool x)` equals the
full character `χ_{univ}(x) = ∏_i sgn (x i)`. -/
noncomputable def parityBool {n : ℕ} (x : Cube n) : Bool :=
  decide (chi (Finset.univ : Finset (Fin n)) x < 0)

/-- Every character takes values in `{1, -1}`. -/
theorem chi_eq_one_or_neg_one {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    chi S x = 1 ∨ chi S x = -1 :=
  sq_eq_one_iff.mp (chi_sq S x)

/-- The sign encoding of `parityBool` is the full-cube character `χ_{univ}`. -/
@[simp] theorem sgn_parityBool {n : ℕ} (x : Cube n) :
    sgn (parityBool x) = chi (Finset.univ : Finset (Fin n)) x := by
  rcases chi_eq_one_or_neg_one (Finset.univ : Finset (Fin n)) x with h | h
  · rw [parityBool, h]
    norm_num
  · rw [parityBool, h]
    norm_num

/-- `signFn parityBool` is the full-cube character `χ_{univ}`. -/
theorem signFn_parityBool {n : ℕ} :
    signFn (parityBool (n := n)) = chi (Finset.univ : Finset (Fin n)) := by
  funext x
  exact sgn_parityBool x

/-- `parityBool` on the all-`false` (`+1`) vector is `false`. -/
@[simp] theorem parityBool_false {n : ℕ} : parityBool (fun _ : Fin n => false) = false := by
  have h : chi (Finset.univ : Finset (Fin n)) (fun _ : Fin n => false) = 1 := by
    simp [chi]
  rw [parityBool, h]
  norm_num

/-- `parityBool` turns coordinatewise `flip` (`xor`) into Boolean `xor`. -/
theorem parityBool_flip {n : ℕ} (x e : Cube n) :
    parityBool (KOS04PeresHalfspaceNoiseCore.flip x e) =
      xor (parityBool x) (parityBool e) := by
  have h : sgn (parityBool (KOS04PeresHalfspaceNoiseCore.flip x e)) =
      sgn (xor (parityBool x) (parityBool e)) := by
    rw [sgn_parityBool, chi_flip, sgn_xor, sgn_parityBool, sgn_parityBool]
  revert h
  cases parityBool (KOS04PeresHalfspaceNoiseCore.flip x e) <;>
    cases xor (parityBool x) (parityBool e) <;> norm_num

/-- Fractional Hamming distance `δ(f, g) = Pr_x[f(x) ≠ g(x)]` under the uniform distribution on
`Cube n`. -/
noncomputable def fracDist {n : ℕ} (f g : Cube n → Bool) : ℝ :=
  (∑ x : Cube n, if f x = g x then (0 : ℝ) else 1) / 2 ^ n

/-- Correlation `Corr(f, g) = |𝔼_x[sgn(f(x)) · sgn(g(x))]|` between two Boolean functions on
`Cube n`. -/
noncomputable def boolCorr {n : ℕ} (f g : Cube n → Bool) : ℝ :=
  |(∑ x : Cube n, sgn (f x) * sgn (g x)) / 2 ^ n|

/-- Boolean variance `Var(f) = 2 · NS_{1/2}(f) = 1 - (𝔼_x[sgn(f(x))])^2` as in CSS '16
`Definition 2.4`. -/
noncomputable def boolVar {n : ℕ} (f : Cube n → Bool) : ℝ :=
  2 * noiseSens (1 / 2) f

/-- Fractional distance is nonnegative. -/
theorem fracDist_nonneg {n : ℕ} (f g : Cube n → Bool) : 0 ≤ fracDist f g := by
  refine div_nonneg (Finset.sum_nonneg (fun x _ => ?_)) (by positivity)
  split_ifs <;> norm_num

/-- Fractional distance is at most `1`. -/
theorem fracDist_le_one {n : ℕ} (f g : Cube n → Bool) : fracDist f g ≤ 1 := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [fracDist, div_le_one h2]
  calc ∑ x : Cube n, (if f x = g x then (0 : ℝ) else 1)
      ≤ ∑ _x : Cube n, (1 : ℝ) := Finset.sum_le_sum (fun x _ => by split_ifs <;> norm_num)
    _ = 2 ^ n := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact card_cube n

/-- Fractional distance is symmetric. -/
theorem fracDist_symm {n : ℕ} (f g : Cube n → Bool) : fracDist f g = fracDist g f := by
  unfold fracDist
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases h : f x = g x
  · simp [h]
  · have h' : g x ≠ f x := Ne.symm h
    simp [h, h']

/-- Fractional distance of a function with itself is zero. -/
@[simp] theorem fracDist_self {n : ℕ} (f : Cube n → Bool) : fracDist f f = 0 := by
  simp [fracDist]

/-- Pointwise triangle inequality for disagreement indicators on `Bool`. -/
theorem disagree_triangle (a b c : Bool) :
    (if a = c then (0 : ℝ) else 1) ≤
      (if a = b then (0 : ℝ) else 1) + (if b = c then (0 : ℝ) else 1) := by
  cases a <;> cases b <;> cases c <;> norm_num

/-- Triangle inequality for `fracDist`. -/
theorem fracDist_triangle {n : ℕ} (f g h : Cube n → Bool) :
    fracDist f h ≤ fracDist f g + fracDist g h := by
  unfold fracDist
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun x _ => disagree_triangle (f x) (g x) (h x))

/-- Union-bound inequality for `fracDist` across a combined Boolean function `G(h_1, …, h_m)`. -/
theorem fracDist_comp_le_sum {n m : ℕ} (G : (Fin m → Bool) → Bool)
    (h1 h2 : Fin m → Cube n → Bool) :
    fracDist (fun x => G (fun j => h1 j x)) (fun x => G (fun j => h2 j x)) ≤
      ∑ j : Fin m, fracDist (h1 j) (h2 j) := by
  unfold fracDist
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun x _ => ?_)
  dsimp only
  by_cases hEq : (fun j => h1 j x) = (fun j => h2 j x)
  · have hg : G (fun j => h1 j x) = G (fun j => h2 j x) := congrArg G hEq
    change (if G (fun j => h1 j x) = G (fun j => h2 j x) then (0 : ℝ) else 1) ≤ _
    rw [ite_eq_left hg]
    exact Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)
  · obtain ⟨j, hj⟩ : ∃ j, h1 j x ≠ h2 j x := by
      by_contra hcon
      push Not at hcon
      exact hEq (funext hcon)
    calc (if G (fun j => h1 j x) = G (fun j => h2 j x) then (0 : ℝ) else 1)
        ≤ 1 := by split_ifs <;> norm_num
      _ = (if h1 j x = h2 j x then (0 : ℝ) else 1) := by rw [ite_eq_right hj]
      _ ≤ ∑ i : Fin m, (if h1 i x = h2 i x then (0 : ℝ) else 1) :=
          Finset.single_le_sum (f := fun i => if h1 i x = h2 i x then (0 : ℝ) else 1)
            (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ j)

/-- Correlation is symmetric. -/
theorem boolCorr_symm {n : ℕ} (f g : Cube n → Bool) : boolCorr f g = boolCorr g f := by
  unfold boolCorr
  congr 2
  exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)

/-- Exact identity `𝔼_x[sgn(f x) sgn(g x)] = 1 - 2 · δ(f, g)`. -/
theorem inner_sign_eq_one_sub_two_fracDist {n : ℕ} (f g : Cube n → Bool) :
    (∑ x : Cube n, sgn (f x) * sgn (g x)) / 2 ^ n = 1 - 2 * fracDist f g := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hpt : ∀ x : Cube n, sgn (f x) * sgn (g x) =
      1 - 2 * (if f x = g x then (0 : ℝ) else 1) := by
    intro x
    rw [ite_eq_zero_one]
    ring
  simp only [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [card_cube, sub_div, mul_div_assoc, div_self h2]
  rfl

/-- `Corr(f, g) = |1 - 2 · δ(f, g)|`. -/
theorem boolCorr_eq_abs_one_sub_two_dist {n : ℕ} (f g : Cube n → Bool) :
    boolCorr f g = |1 - 2 * fracDist f g| := by
  rw [boolCorr, inner_sign_eq_one_sub_two_fracDist]

/-- **CSS '16 `Fact 2.3(1)`:** `Corr(f, g) ∈ [0, 1]`. -/
theorem boolCorr_mem_Icc {n : ℕ} (f g : Cube n → Bool) :
    0 ≤ boolCorr f g ∧ boolCorr f g ≤ 1 := by
  rw [boolCorr_eq_abs_one_sub_two_dist]
  refine ⟨abs_nonneg _, abs_le.mpr ?_⟩
  have h0 := fracDist_nonneg f g
  have h1 := fracDist_le_one f g
  constructor <;> linarith

/-- **CSS '16 `Fact 2.3(2)`:** if `Corr(f, g) ≤ ε` and `δ(g, h) ≤ δ`, then
`Corr(f, h) ≤ ε + 2 δ`. -/
theorem boolCorr_triangle_dist {n : ℕ} {f g h : Cube n → Bool} {ε δ : ℝ}
    (hfg : boolCorr f g ≤ ε) (hgh : fracDist g h ≤ δ) :
    boolCorr f h ≤ ε + 2 * δ := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hdiff : |((∑ x : Cube n, sgn (f x) * sgn (h x)) / 2 ^ n) -
      ((∑ x : Cube n, sgn (f x) * sgn (g x)) / 2 ^ n)| ≤ 2 * fracDist g h := by
    rw [← sub_div, abs_div, abs_of_pos h2, fracDist, ← mul_div_assoc]
    rw [← Finset.sum_sub_distrib]
    refine div_le_div_of_nonneg_right ?_ h2.le
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
    have hpt : |sgn (f x) * sgn (h x) - sgn (f x) * sgn (g x)| =
        2 * (if g x = h x then (0 : ℝ) else 1) := by
      cases f x <;> cases g x <;> cases h x <;> norm_num
    rw [hpt]
  have habs : boolCorr f h ≤ boolCorr f g + 2 * fracDist g h := by
    unfold boolCorr
    have htr := abs_add_le
      ((∑ x : Cube n, sgn (f x) * sgn (g x)) / 2 ^ n)
      (((∑ x : Cube n, sgn (f x) * sgn (h x)) / 2 ^ n) -
        ((∑ x : Cube n, sgn (f x) * sgn (g x)) / 2 ^ n))
    rw [add_sub_cancel] at htr
    linarith
  linarith

/-- Correlation of `f` with `parityBool` equals `|f̂(univ)|`. -/
theorem boolCorr_parity_eq_abs_fourierCoeff {n : ℕ} (f : Cube n → Bool) :
    boolCorr f parityBool = |fourierCoeff (signFn f) Finset.univ| := by
  simp only [boolCorr, fourierCoeff, signFn_apply, sgn_parityBool]

/-- Every Boolean function agreeing identically with `parityBool ⊕ b` has correlation `1` with
`parityBool`. -/
theorem boolCorr_eq_one_of_eq_xor_parity {n : ℕ} (f : Cube n → Bool) (b : Bool)
    (hf : ∀ x : Cube n, f x = xor (parityBool x) b) :
    boolCorr f parityBool = 1 := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  unfold boolCorr
  have hpt : ∀ x : Cube n, sgn (f x) * sgn (parityBool x) = sgn b := by
    intro x
    rw [hf x, sgn_xor]
    calc sgn (parityBool x) * sgn b * sgn (parityBool x)
        = (sgn (parityBool x) * sgn (parityBool x)) * sgn b := by ring
      _ = 1 * sgn b := by rw [sgn_mul_self]
      _ = sgn b := one_mul _
  simp only [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [card_cube, mul_comm, mul_div_cancel_right₀ _ h2, abs_sgn]

/-- For `n ≥ 1`, `parityBool` has correlation `0` with any constant Boolean function. -/
theorem boolCorr_const_parity_eq_zero {n : ℕ} (hn : 1 ≤ n) (b : Bool) :
    boolCorr (fun _ : Cube n => b) parityBool = 0 := by
  unfold boolCorr
  simp only [sgn_parityBool]
  have hne : (∅ : Finset (Fin n)) ≠ Finset.univ := by
    intro h
    have hc : (∅ : Finset (Fin n)).card = (Finset.univ : Finset (Fin n)).card := congrArg card h
    simp at hc
    omega
  have hsum : ∑ x : Cube n, sgn b * chi (Finset.univ : Finset (Fin n)) x = 0 := by
    rw [← Finset.mul_sum]
    have hchi : ∑ x : Cube n, chi (Finset.univ : Finset (Fin n)) x =
        ∑ x : Cube n, chi (∅ : Finset (Fin n)) x * chi (Finset.univ : Finset (Fin n)) x := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp
    rw [hchi, sum_chi_mul_chi, ite_eq_right hne, mul_zero]
  rw [hsum, zero_div, abs_zero]

/-- For `n ≥ 2`, `parityBool` has correlation `0` with any single coordinate literal `x_i` or
`!x_i`. -/
theorem boolCorr_single_var_parity_eq_zero {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (neg : Bool) :
    boolCorr (fun x : Cube n => xor (x i) neg) parityBool = 0 := by
  unfold boolCorr
  have hne : ({i} : Finset (Fin n)) ≠ Finset.univ := by
    intro h
    have hc : ({i} : Finset (Fin n)).card = (Finset.univ : Finset (Fin n)).card := congrArg card h
    simp at hc
    omega
  have hsum : ∑ x : Cube n, sgn (xor (x i) neg) * sgn (parityBool x) = 0 := by
    have hpt : ∀ x : Cube n, sgn (xor (x i) neg) * sgn (parityBool x) =
        sgn neg * (chi ({i} : Finset (Fin n)) x * chi (Finset.univ : Finset (Fin n)) x) := by
      intro x
      rw [sgn_xor, sgn_parityBool, chi_singleton]
      ring
    simp only [hpt, ← Finset.mul_sum, sum_chi_mul_chi, ite_eq_right hne, mul_zero]
  rw [hsum, zero_div, abs_zero]

/-- **Spectral identity for `boolVar`:** `Var(f) = 1 - f̂(∅)^2`. -/
theorem boolVar_eq_one_sub_fourierCoeff_empty_sq {n : ℕ} (f : Cube n → Bool) :
    boolVar f = 1 - fourierCoeff (signFn f) ∅ ^ 2 := by
  rw [boolVar, noiseSens_eq_fourier_sum]
  have hp := parseval_signFn f
  have hsplit : ∑ S : Finset (Fin n),
      (1 - (1 - 2 * (1 / 2 : ℝ)) ^ S.card) * fourierCoeff (signFn f) S ^ 2 =
      ∑ S : Finset (Fin n), fourierCoeff (signFn f) S ^ 2 -
        fourierCoeff (signFn f) ∅ ^ 2 := by
    have hterm : ∀ S : Finset (Fin n),
        (1 - (1 - 2 * (1 / 2 : ℝ)) ^ S.card) * fourierCoeff (signFn f) S ^ 2 =
          fourierCoeff (signFn f) S ^ 2 -
            (if S = ∅ then fourierCoeff (signFn f) ∅ ^ 2 else 0) := by
      intro S
      by_cases hS : S = ∅
      · subst hS
        norm_num
      · have hcard : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
        simp [hS, zero_pow hcard]
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsplit, hp]
  ring

/-- `boolVar f` is always in `[0, 1]`. -/
theorem boolVar_mem_Icc {n : ℕ} (f : Cube n → Bool) :
    0 ≤ boolVar f ∧ boolVar f ≤ 1 := by
  rw [boolVar_eq_one_sub_fourierCoeff_empty_sq]
  have h1 := fourierCoeff_signFn_sq_le_one f ∅
  have h0 := sq_nonneg (fourierCoeff (signFn f) ∅)
  constructor <;> linarith

/-- The majority bit of `f : Cube n → Bool` (`false` if `𝔼[sgn(f)] ≥ 0`, `true` otherwise). -/
noncomputable def majBit {n : ℕ} (f : Cube n → Bool) : Bool :=
  decide (fourierCoeff (signFn f) ∅ < 0)

/-- Exact distance from `f` to a constant bit `b` in terms of `f̂(∅)`:
`δ(f, b) = (1 - sgn(b) · f̂(∅)) / 2`. -/
theorem fracDist_const_eq {n : ℕ} (f : Cube n → Bool) (b : Bool) :
    fracDist f (fun _ => b) = (1 - sgn b * fourierCoeff (signFn f) ∅) / 2 := by
  have h := inner_sign_eq_one_sub_two_fracDist f (fun _ => b)
  have hfc : (∑ x : Cube n, sgn (f x) * sgn b) / 2 ^ n =
      sgn b * fourierCoeff (signFn f) ∅ := by
    simp only [fourierCoeff, signFn_apply, chi_empty, mul_one, ← Finset.sum_mul]
    ring
  linarith

/-- Distance from `f` to `majBit f` is `(1 - |f̂(∅)|) / 2 ≤ 1 / 2`. -/
theorem fracDist_majBit_eq {n : ℕ} (f : Cube n → Bool) :
    fracDist f (fun _ => majBit f) = (1 - |fourierCoeff (signFn f) ∅|) / 2 := by
  rw [fracDist_const_eq]
  by_cases h : fourierCoeff (signFn f) ∅ < 0
  · simp [majBit, h, abs_of_neg h]
  · have hnn : 0 ≤ fourierCoeff (signFn f) ∅ := not_lt.mp h
    simp [majBit, h, abs_of_nonneg hnn]

/-- **CSS '16 `Fact 2.6` (Lower & Upper Bounds):** let `p = δ(f, majBit f) = min(Pr[f=0], Pr[f=1])`.
Then `2 p ≤ Var(f) ≤ 4 p`, so in particular `δ(f, majBit f) ≤ Var(f) / 2`. -/
theorem fracDist_majBit_le_half_boolVar {n : ℕ} (f : Cube n → Bool) :
    fracDist f (fun _ => majBit f) ≤ boolVar f / 2 ∧
      boolVar f ≤ 4 * fracDist f (fun _ => majBit f) := by
  rw [fracDist_majBit_eq, boolVar_eq_one_sub_fourierCoeff_empty_sq]
  set μ : ℝ := |fourierCoeff (signFn f) ∅|
  have hsq : fourierCoeff (signFn f) ∅ ^ 2 = μ ^ 2 := (sq_abs _).symm
  rw [hsq]
  have h0 : 0 ≤ μ := abs_nonneg _
  have h1 : μ ≤ 1 := by
    have hs := fourierCoeff_signFn_sq_le_one f ∅
    rw [hsq] at hs
    nlinarith
  constructor <;> nlinarith

/-- **Repaired Appendix A Bound (`boolCorr_parity_le_boolVar`):** for every `m ≥ 1` and every
`g : Cube m → Bool`, `Corr(g, Par_m) ≤ Var(g)` (repairing the missing factor of `2` in CSS '16
p. 1:33 line 2340). -/
theorem boolCorr_parity_le_boolVar {m : ℕ} (hm : 1 ≤ m) (g : Cube m → Bool) :
    boolCorr g parityBool ≤ boolVar g := by
  rw [boolCorr_symm]
  have h0 : boolCorr parityBool (fun _ : Cube m => majBit g) ≤ 0 := by
    rw [boolCorr_symm, boolCorr_const_parity_eq_zero hm]
  have hd : fracDist (fun _ : Cube m => majBit g) g ≤ boolVar g / 2 := by
    rw [fracDist_symm]
    exact (fracDist_majBit_le_half_boolVar g).1
  have htr := boolCorr_triangle_dist h0 hd
  linarith

/-- **Finite Erratum Refutation (`css16_prop_2_5_half_var_typo_refuted_at_m1`):** at `m = 1` and
`g = Par_1`, `Corr(Par_1, Par_1) = 1` and `Var(Par_1) = 1`, refuting the printed Appendix A
inequality `Corr(Par_m, g) ≤ Var(g) / 2`. -/
theorem css16_prop_2_5_half_var_typo_refuted_at_m1 :
    boolCorr (parityBool (n := 1)) parityBool = 1 ∧
      boolVar (parityBool (n := 1)) = 1 ∧
      ¬ (boolCorr (parityBool (n := 1)) parityBool ≤ boolVar (parityBool (n := 1)) / 2) := by
  have hc : boolCorr (parityBool (n := 1)) parityBool = 1 :=
    boolCorr_eq_one_of_eq_xor_parity parityBool false (fun x => by simp)
  have hf0 : fourierCoeff (signFn (parityBool (n := 1))) ∅ = 0 := by
    rw [signFn_parityBool, fourierCoeff_chi, ite_eq_right]
    intro h
    have hcard := congrArg Finset.card h
    simp at hcard
  have hv : boolVar (parityBool (n := 1)) = 1 := by
    rw [boolVar_eq_one_sub_fourierCoeff_empty_sq, hf0]
    norm_num
  refine ⟨hc, hv, ?_⟩
  rw [hc, hv]
  norm_num

/-! ## Section 2: Random Restrictions `R_q^n`, Subcube Averaging, and `Proposition 2.5` -/

/-- The coordinate-survival probability weight `∏_i (if i ∈ I then q else 1 - q)` of the free-set
`I ⊆ [n]` under `R_q^n`. -/
def setWeight {n : ℕ} (q : ℝ) (I : Finset (Fin n)) : ℝ :=
  ∏ i : Fin n, if i ∈ I then q else 1 - q

/-- `setWeight q I` is nonnegative for `q ∈ [0, 1]`. -/
theorem setWeight_nonneg {n : ℕ} {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (I : Finset (Fin n)) :
    0 ≤ setWeight q I := by
  refine Finset.prod_nonneg (fun i _ => ?_)
  split_ifs <;> linarith

/-- Closed form `setWeight q I = q^{|I|} · (1 - q)^{n - |I|}`. -/
theorem setWeight_eq_pow_mul_pow {n : ℕ} (q : ℝ) (I : Finset (Fin n)) :
    setWeight q I = q ^ I.card * (1 - q) ^ (n - I.card) := by
  unfold setWeight
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const,
    Finset.prod_const]
  have hcompl : (Finset.univ.filter (fun i : Fin n => i ∉ I)).card = n - I.card := by
    have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n => i ∈ I)
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  rw [hcompl]

/-- Product-sum identity over all `2^n` subsets `I : Finset (Fin n)`. -/
theorem sum_finset_prod {n : ℕ} (g : Fin n → Bool → ℝ) :
    ∑ I : Finset (Fin n), ∏ i : Fin n, (if i ∈ I then g i true else g i false) =
      ∏ i : Fin n, (g i true + g i false) := by
  rw [← sum_cube_prod g]
  refine Fintype.sum_bijective (fun I : Finset (Fin n) => (fun i : Fin n => decide (i ∈ I)))
    ⟨?_, ?_⟩ _ _ (fun I => ?_)
  · intro I1 I2 h
    ext i
    have hi := congrFun h i
    simpa using hi
  · intro e
    refine ⟨Finset.univ.filter (fun i => e i = true), ?_⟩
    funext i
    simp
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ I <;> simp [hi]

/-- The survival weights `setWeight q` sum to `1` over `Finset (Fin n)`. -/
theorem sum_setWeight {n : ℕ} (q : ℝ) : ∑ I : Finset (Fin n), setWeight q I = 1 := by
  have h : ∑ I : Finset (Fin n),
      ∏ i : Fin n, (if i ∈ I then (if (true : Bool) = true then q else 1 - q)
        else (if (false : Bool) = true then q else 1 - q)) =
      ∏ _i : Fin n, ((if (true : Bool) = true then q else 1 - q) +
        (if (false : Bool) = true then q else 1 - q)) :=
    sum_finset_prod (fun _ b => if b = true then q else 1 - q)
  simpa [setWeight] using h

/-- At `I = ∅`, `setWeight q ∅ = (1 - q)^n`. -/
theorem setWeight_empty {n : ℕ} (q : ℝ) : setWeight q (∅ : Finset (Fin n)) = (1 - q) ^ n := by
  simp [setWeight_eq_pow_mul_pow]

/-- Elementary Bernoulli bound `(1 - 2 / n)^n ≤ 1 / 2` for every `n ≥ 2` (using zero transcendental
functions). -/
theorem one_sub_two_div_pow_le_half {n : ℕ} (hn : 2 ≤ n) :
    (1 - 2 / (n : ℝ)) ^ n ≤ 1 / 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · norm_num
  · have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      linarith
    have hn_pos : (0 : ℝ) < n := by linarith
    have hbern : (2 : ℝ) ≤ (1 + 2 / ((n : ℝ) - 2)) ^ n := by
      have hnn_div : (0 : ℝ) ≤ 2 / ((n : ℝ) - 2) := by positivity
      have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 2 / ((n : ℝ) - 2)) n
      have hgt : (2 : ℝ) ≤ 1 + (n : ℝ) * (2 / ((n : ℝ) - 2)) := by
        have hpos : (0 : ℝ) < (n : ℝ) * (2 / ((n : ℝ) - 2)) - 1 := by
          have : (n : ℝ) * (2 / ((n : ℝ) - 2)) - 1 = ((n : ℝ) + 2) / ((n : ℝ) - 2) := by
            field_simp
            ring
          rw [this]
          positivity
        linarith
      exact hgt.trans hb
    have hrec : (1 - 2 / (n : ℝ)) * (1 + 2 / ((n : ℝ) - 2)) = 1 := by
      field_simp
      ring
    have hmul : (1 - 2 / (n : ℝ)) ^ n * (1 + 2 / ((n : ℝ) - 2)) ^ n = 1 := by
      rw [← mul_pow, hrec, one_pow]
    have hnn : 0 ≤ (1 - 2 / (n : ℝ)) ^ n := by
      refine pow_nonneg ?_ n
      rw [sub_nonneg, div_le_one hn_pos]
      exact_mod_cast hn
    nlinarith

/-- Patch an ambient input `x : Cube n` on `I` with fixed background `z : Cube n` outside `I`. -/
def patch {n : ℕ} (I : Finset (Fin n)) (z x : Cube n) : Cube n :=
  fun i => if i ∈ I then x i else z i

/-- Expand a compressed assignment `u : Cube I.card` into `Cube n` using the canonical order
isomorphism `Fin I.card ≃o I` on `I` and `z` on `Iᶜ`. -/
noncomputable def expandSubcube {n : ℕ} (I : Finset (Fin n)) (z : Cube n)
    (u : Cube I.card) : Cube n :=
  fun i => if h : i ∈ I then u ((I.orderIsoOfFin rfl).symm ⟨i, h⟩) else z i

/-- Compress an ambient assignment `x : Cube n` to `Cube I.card` along `I.orderEmbOfFin rfl`. -/
noncomputable def compressSubcube {n : ℕ} (I : Finset (Fin n)) (x : Cube n) : Cube I.card :=
  fun j => x (I.orderEmbOfFin rfl j)

/-- Restrict a Boolean function `f : Cube n → Bool` to the compressed subcube `Cube I.card` with
off-`I` coordinates fixed to `z`. -/
noncomputable def restrictSubcube {n : ℕ} (f : Cube n → Bool) (I : Finset (Fin n))
    (z : Cube n) : Cube I.card → Bool :=
  fun u => f (expandSubcube I z u)

/-- Expanding a compressed assignment after patching recovers `patch I z x`. -/
theorem expandSubcube_compressSubcube {n : ℕ} (I : Finset (Fin n)) (z x : Cube n) :
    expandSubcube I z (compressSubcube I x) = patch I z x := by
  funext i
  by_cases hi : i ∈ I
  · simp only [expandSubcube, hi, dite_true, compressSubcube, patch, ite_true]
    have h1 : I.orderEmbOfFin rfl ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩) = i := by
      change ((I.orderIsoOfFin rfl ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩) : I) : Fin n) = i
      simp
    rw [h1]
  · simp [expandSubcube, patch, hi]

/-- Canonical inverse cancellation `(I.orderIsoOfFin rfl).symm ⟨I.orderEmbOfFin rfl j, hj⟩ = j`. -/
@[simp] theorem orderIsoOfFin_symm_orderEmbOfFin {n : ℕ} (I : Finset (Fin n))
    (j : Fin I.card) (hj : I.orderEmbOfFin rfl j ∈ I) :
    (I.orderIsoOfFin rfl).symm ⟨I.orderEmbOfFin rfl j, hj⟩ = j := by
  have h : (⟨I.orderEmbOfFin rfl j, hj⟩ : ↥I) = I.orderIsoOfFin rfl j := rfl
  rw [h]
  exact (I.orderIsoOfFin rfl).symm_apply_apply j

/-- Compressing `expandSubcube I z u` recovers `u`. -/
@[simp] theorem compressSubcube_expandSubcube {n : ℕ} (I : Finset (Fin n)) (z : Cube n)
    (u : Cube I.card) : compressSubcube I (expandSubcube I z u) = u := by
  funext j
  simp only [compressSubcube, expandSubcube]
  have hj : I.orderEmbOfFin rfl j ∈ I := (I.orderIsoOfFin rfl j).2
  simp [hj]

/-- **Exact Subcube Averaging Identity (`avg_subcube_eq_avg_patch`):** averaging any real-valued
function over the `2^{|I|}` points of `Cube I.card` via `expandSubcube I z` equals averaging over
all `2^n` points of `Cube n` via `patch I z`. -/
theorem avg_subcube_eq_avg_patch {n : ℕ} (I : Finset (Fin n)) (z : Cube n) (G : Cube n → ℝ) :
    (∑ u : Cube I.card, G (expandSubcube I z u)) / 2 ^ I.card =
      (∑ x : Cube n, G (patch I z x)) / 2 ^ n := by
  let equiv : Cube n ≃ (Cube I.card × Cube (Finset.univ \ I).card) :=
    { toFun := fun x => (compressSubcube I x, compressSubcube (Finset.univ \ I) x)
      invFun := fun p i =>
        if hi : i ∈ I then p.1 ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩)
        else p.2 (((Finset.univ \ I).orderIsoOfFin rfl).symm
          ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      left_inv := fun x => by
        funext i
        by_cases hi : i ∈ I
        · simp only [hi, dite_true, compressSubcube]
          change x ((I.orderIsoOfFin rfl ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩) : I) : Fin n) = x i
          simp
        · simp only [hi, dite_false, compressSubcube]
          have hi' : i ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
          change x (((Finset.univ \ I).orderIsoOfFin rfl
            (((Finset.univ \ I).orderIsoOfFin rfl).symm ⟨i, hi'⟩) :
              ↥(Finset.univ \ I)) : Fin n) = x i
          simp
      right_inv := fun ⟨u, v⟩ => by
        apply Prod.ext
        · funext j
          simp only [compressSubcube]
          have hj : I.orderEmbOfFin rfl j ∈ I := (I.orderIsoOfFin rfl j).2
          simp [hj]
        · funext j
          simp only [compressSubcube]
          have hj : (Finset.univ \ I).orderEmbOfFin rfl j ∈ Finset.univ \ I :=
            ((Finset.univ \ I).orderIsoOfFin rfl j).2
          have hni : (Finset.univ \ I).orderEmbOfFin rfl j ∉ I := (Finset.mem_sdiff.mp hj).2
          simp [hni] }
  have hsum : ∑ x : Cube n, G (patch I z x) =
      2 ^ (Finset.univ \ I).card * ∑ u : Cube I.card, G (expandSubcube I z u) := by
    have hbij : ∑ x : Cube n, G (patch I z x) =
        ∑ p : Cube I.card × Cube (Finset.univ \ I).card, G (expandSubcube I z p.1) := by
      refine Fintype.sum_equiv equiv _ _ (fun x => ?_)
      dsimp [equiv]
      rw [expandSubcube_compressSubcube]
    rw [hbij, Fintype.sum_prod_type]
    have hconst : ∀ u : Cube I.card,
        ∑ _v : Cube (Finset.univ \ I).card, G (expandSubcube I z u) =
          2 ^ (Finset.univ \ I).card * G (expandSubcube I z u) := by
      intro u
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [card_cube]
    simp only [hconst, ← Finset.mul_sum]
  have hcards : I.card + (Finset.univ \ I).card = n := by
    have hsub : I ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ I
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hc
    omega
  have h2pow : (2 : ℝ) ^ n = 2 ^ I.card * 2 ^ (Finset.univ \ I).card := by
    rw [← pow_add, hcards]
  rw [hsum, h2pow]
  have hpow : (2 : ℝ) ^ (Finset.univ \ I).card ≠ 0 := by positivity
  field_simp

/-- Averaging `patch I z x` symmetrically over both `z : Cube n` and `x : Cube n` recovers the
uniform average over `Cube n`. -/
theorem avg_z_avg_subcube_eq_avg {n : ℕ} (I : Finset (Fin n)) (G : Cube n → ℝ) :
    (∑ z : Cube n, (∑ u : Cube I.card, G (expandSubcube I z u)) / 2 ^ I.card) / 2 ^ n =
      (∑ w : Cube n, G w) / 2 ^ n := by
  simp only [avg_subcube_eq_avg_patch]
  rw [← Finset.sum_div]
  let swapEquiv : (Cube n × Cube n) ≃ (Cube n × Cube n) :=
    { toFun := fun p => (patch I p.1 p.2, patch I p.2 p.1)
      invFun := fun p => (patch I p.1 p.2, patch I p.2 p.1)
      left_inv := fun ⟨z, x⟩ => by
        apply Prod.ext <;> (funext i; by_cases hi : i ∈ I <;> simp [patch, hi])
      right_inv := fun ⟨w, v⟩ => by
        apply Prod.ext <;> (funext i; by_cases hi : i ∈ I <;> simp [patch, hi]) }
  have hsum : ∑ z : Cube n, ∑ x : Cube n, G (patch I z x) =
      2 ^ n * ∑ w : Cube n, G w := by
    rw [← Fintype.sum_prod_type (fun p : Cube n × Cube n => G (patch I p.1 p.2))]
    have hbij : ∑ p : Cube n × Cube n, G (patch I p.1 p.2) =
        ∑ q : Cube n × Cube n, G q.1 := by
      refine Fintype.sum_equiv swapEquiv _ _ (fun p => rfl)
    rw [hbij, Fintype.sum_prod_type]
    have hconst : ∀ w : Cube n, ∑ _v : Cube n, G w = 2 ^ n * G w := by
      intro w
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [card_cube]
    simp only [hconst, ← Finset.mul_sum]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [hsum]
  field_simp

/-- Expectation of a real-valued functional `Φ I z` under a random restriction `(I, z) ∼ R_q^n`. -/
noncomputable def expectRestrict {n : ℕ} (q : ℝ)
    (Φ : Finset (Fin n) → Cube n → ℝ) : ℝ :=
  ∑ I : Finset (Fin n), setWeight q I * ((∑ z : Cube n, Φ I z) / 2 ^ n)

/-- Linearity / constant expectation under `expectRestrict`: `𝔼_{ρ ∼ R_q^n}[c] = c`. -/
theorem expectRestrict_const {n : ℕ} (q c : ℝ) :
    expectRestrict (n := n) q (fun _ _ => c) = c := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  unfold expectRestrict
  have hz : (∑ _z : Cube n, c) / 2 ^ n = c := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [card_cube, mul_div_cancel_left₀ _ h2]
  simp only [hz, ← Finset.sum_mul, sum_setWeight, one_mul]

/-- Monotonicity of `expectRestrict` for `q ∈ [0, 1]`. -/
theorem expectRestrict_mono {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {Φ Ψ : Finset (Fin n) → Cube n → ℝ} (h : ∀ I z, Φ I z ≤ Ψ I z) :
    expectRestrict q Φ ≤ expectRestrict q Ψ := by
  refine Finset.sum_le_sum (fun I _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (setWeight_nonneg hq0 hq1 I)
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun z _ => h I z)) (by positivity)

/-- Addition under `expectRestrict`. -/
theorem expectRestrict_add {n : ℕ} (q : ℝ) (Φ Ψ : Finset (Fin n) → Cube n → ℝ) :
    expectRestrict q (fun I z => Φ I z + Ψ I z) = expectRestrict q Φ + expectRestrict q Ψ := by
  unfold expectRestrict
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [Finset.sum_add_distrib, add_div, mul_add]

/-- Finite sum interchange under `expectRestrict`. -/
theorem expectRestrict_finset_sum {n : ℕ} {ι : Type} (s : Finset ι) (q : ℝ)
    (Φ : ι → Finset (Fin n) → Cube n → ℝ) :
    expectRestrict q (fun I z => ∑ j ∈ s, Φ j I z) =
      ∑ j ∈ s, expectRestrict q (Φ j) := by
  unfold expectRestrict
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := s), Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_comm

/-- Factorization of the full character `χ_{univ}` across `expandSubcube I z u`. -/
theorem chi_univ_expandSubcube {n : ℕ} (I : Finset (Fin n)) (z : Cube n) (u : Cube I.card) :
    chi (Finset.univ : Finset (Fin n)) (expandSubcube I z u) =
      (∏ i ∈ Finset.univ \ I, sgn (z i)) *
        chi (Finset.univ : Finset (Fin I.card)) u := by
  unfold chi
  rw [← Finset.prod_sdiff (Finset.subset_univ I)]
  have hoff : ∏ i ∈ Finset.univ \ I, sgn (expandSubcube I z u i) =
      ∏ i ∈ Finset.univ \ I, sgn (z i) := by
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hni : i ∉ I := (Finset.mem_sdiff.mp hi).2
    simp [expandSubcube, hni]
  have hon : ∏ i ∈ I, sgn (expandSubcube I z u i) =
      ∏ j : Fin I.card, sgn (u j) := by
    have hbij : ∏ x : ↥I, sgn (expandSubcube I z u x.1) =
        ∏ j : Fin I.card, sgn (u j) := by
      refine Fintype.prod_equiv (I.orderIsoOfFin rfl).symm.toEquiv _ _ (fun x => ?_)
      simp [expandSubcube, x.2]
    rw [← Finset.prod_coe_sort I (fun i => sgn (expandSubcube I z u i)), hbij]
  rw [hoff, hon]

/-- **Fixed-`I` Parity Restriction Inequality:** for every subset `I : Finset (Fin n)`,
`Corr(f, Par_n) ≤ 𝔼_z[Corr(f|_{I, z}, Par_{|I|})]`. -/
theorem boolCorr_parity_le_avg_restrictSubcube {n : ℕ} (f : Cube n → Bool)
    (I : Finset (Fin n)) :
    boolCorr f parityBool ≤
      (∑ z : Cube n, boolCorr (restrictSubcube f I z) parityBool) / 2 ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [boolCorr]
  have havg := avg_z_avg_subcube_eq_avg I (fun w => sgn (f w) * sgn (parityBool w))
  rw [← havg, abs_div, abs_of_pos h2]
  refine div_le_div_of_nonneg_right ?_ h2.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun z _ => ?_))
  have hfac : (∑ u : Cube I.card,
      sgn (f (expandSubcube I z u)) * sgn (parityBool (expandSubcube I z u))) / 2 ^ I.card =
      (∏ i ∈ Finset.univ \ I, sgn (z i)) *
        ((∑ u : Cube I.card, sgn (restrictSubcube f I z u) * sgn (parityBool u)) / 2 ^ I.card) := by
    simp only [sgn_parityBool, chi_univ_expandSubcube, restrictSubcube]
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun u _ => by ring)
  rw [hfac, abs_mul]
  have hprod_abs : |∏ i ∈ Finset.univ \ I, sgn (z i)| = 1 := by
    rw [Finset.abs_prod]
    simp [abs_sgn]
  rw [hprod_abs, one_mul]
  rfl

/-- Mask a flip vector `e' : Cube n` to act only on coordinates in `I`. -/
def maskFlip {n : ℕ} (I : Finset (Fin n)) (e' : Cube n) : Cube n :=
  fun i => decide (i ∈ I) && e' i

/-- Expanding a flipped subcube vector equals flipping `expandSubcube I z u` by `maskFlip`. -/
theorem expandSubcube_flip {n : ℕ} (I : Finset (Fin n)) (z : Cube n)
    (u d : Cube I.card) :
    expandSubcube I z (KOS04PeresHalfspaceNoiseCore.flip u d) =
      KOS04PeresHalfspaceNoiseCore.flip
        (expandSubcube I z u) (expandSubcube I (fun _ => false) d) := by
  funext i
  by_cases hi : i ∈ I
  · simp [expandSubcube, KOS04PeresHalfspaceNoiseCore.flip, hi]
  · simp [expandSubcube, KOS04PeresHalfspaceNoiseCore.flip, hi]

/-- Subcube noise sensitivity equals masked-flip expectation on `patch I z x`. -/
theorem noiseSens_restrictSubcube_eq_patch {n : ℕ} (r : ℝ) (f : Cube n → Bool)
    (I : Finset (Fin n)) (z : Cube n) :
    noiseSens r (restrictSubcube f I z) =
      (∑ x : Cube n, ∑ e' : Cube n, noiseWeight r e' *
        (if f (patch I z x) =
            f (KOS04PeresHalfspaceNoiseCore.flip (patch I z x) (maskFlip I e'))
          then (0 : ℝ) else 1)) / 2 ^ n := by
  unfold noiseSens
  have hinner : ∀ u : Cube I.card,
      ∑ d : Cube I.card, noiseWeight r d *
        (if restrictSubcube f I z u =
            restrictSubcube f I z (KOS04PeresHalfspaceNoiseCore.flip u d)
          then (0 : ℝ) else 1) =
      ∑ e' : Cube n, noiseWeight r e' *
        (if f (expandSubcube I z u) =
            f (KOS04PeresHalfspaceNoiseCore.flip (expandSubcube I z u) (maskFlip I e'))
          then (0 : ℝ) else 1) := by
    intro u
    let equiv : Cube n ≃ (Cube I.card × Cube (Finset.univ \ I).card) :=
      { toFun := fun e' => (compressSubcube I e', compressSubcube (Finset.univ \ I) e')
        invFun := fun p i =>
          if hi : i ∈ I then p.1 ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩)
          else p.2 (((Finset.univ \ I).orderIsoOfFin rfl).symm
            ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
        left_inv := fun e' => by
          funext i
          by_cases hi : i ∈ I
          · simp only [hi, dite_true, compressSubcube]
            change e' ((I.orderIsoOfFin rfl ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩) : I) : Fin n) =
              e' i
            simp
          · simp only [hi, dite_false, compressSubcube]
            have hi' : i ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
            change e' (((Finset.univ \ I).orderIsoOfFin rfl
              (((Finset.univ \ I).orderIsoOfFin rfl).symm ⟨i, hi'⟩) :
                ↥(Finset.univ \ I)) : Fin n) = e' i
            simp
        right_inv := fun ⟨d1, d2⟩ => by
          apply Prod.ext
          · funext j
            simp only [compressSubcube]
            have hj : I.orderEmbOfFin rfl j ∈ I := (I.orderIsoOfFin rfl j).2
            simp [hj]
          · funext j
            simp only [compressSubcube]
            have hj : (Finset.univ \ I).orderEmbOfFin rfl j ∈ Finset.univ \ I :=
              ((Finset.univ \ I).orderIsoOfFin rfl j).2
            have hni : (Finset.univ \ I).orderEmbOfFin rfl j ∉ I := (Finset.mem_sdiff.mp hj).2
            simp [hni] }
    have hbij : ∑ e' : Cube n, noiseWeight r e' *
        (if f (expandSubcube I z u) =
            f (KOS04PeresHalfspaceNoiseCore.flip (expandSubcube I z u) (maskFlip I e'))
          then (0 : ℝ) else 1) =
        ∑ p : Cube I.card × Cube (Finset.univ \ I).card,
          (noiseWeight r p.1 * noiseWeight r p.2) *
            (if restrictSubcube f I z u =
                restrictSubcube f I z (KOS04PeresHalfspaceNoiseCore.flip u p.1)
              then (0 : ℝ) else 1) := by
      refine Fintype.sum_equiv equiv _ _ (fun e' => ?_)
      have hmask : maskFlip I e' = expandSubcube I (fun _ => false) (compressSubcube I e') := by
        rw [expandSubcube_compressSubcube]
        funext i
        by_cases hi : i ∈ I <;> simp [maskFlip, patch, hi]
      have hnw : noiseWeight r e' =
          noiseWeight r (compressSubcube I e') *
            noiseWeight r (compressSubcube (Finset.univ \ I) e') := by
        unfold noiseWeight
        rw [← Finset.prod_sdiff (Finset.subset_univ I)]
        have hp1 : ∏ i ∈ I, (if e' i then r else 1 - r) =
            ∏ j : Fin I.card, (if compressSubcube I e' j then r else 1 - r) := by
          rw [← Finset.prod_coe_sort I]
          refine Fintype.prod_equiv (I.orderIsoOfFin rfl).symm.toEquiv _ _ (fun x => ?_)
          simp only [compressSubcube]
          change (if e' x.1 then r else 1 - r) =
            (if e' ((I.orderIsoOfFin rfl ((I.orderIsoOfFin rfl).symm x) : I) : Fin n)
              then r else 1 - r)
          simp
        have hp2 : ∏ i ∈ Finset.univ \ I, (if e' i then r else 1 - r) =
            ∏ j : Fin (Finset.univ \ I).card,
              (if compressSubcube (Finset.univ \ I) e' j then r else 1 - r) := by
          rw [← Finset.prod_coe_sort (Finset.univ \ I)]
          refine Fintype.prod_equiv ((Finset.univ \ I).orderIsoOfFin rfl).symm.toEquiv _ _
            (fun x => ?_)
          simp only [compressSubcube]
          change (if e' x.1 then r else 1 - r) =
            (if e' (((Finset.univ \ I).orderIsoOfFin rfl
              (((Finset.univ \ I).orderIsoOfFin rfl).symm x) : ↥(Finset.univ \ I)) : Fin n)
              then r else 1 - r)
          simp
        rw [hp1, hp2, mul_comm]
      change noiseWeight r e' *
          (if f (expandSubcube I z u) =
              f (KOS04PeresHalfspaceNoiseCore.flip (expandSubcube I z u) (maskFlip I e'))
            then (0 : ℝ) else 1) =
        (noiseWeight r (compressSubcube I e') *
          noiseWeight r (compressSubcube (Finset.univ \ I) e')) *
          (if f (expandSubcube I z u) =
              f (expandSubcube I z
                (KOS04PeresHalfspaceNoiseCore.flip u (compressSubcube I e')))
            then (0 : ℝ) else 1)
      rw [hmask, ← expandSubcube_flip, hnw]
    rw [hbij, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun d1 _ => ?_)
    have hsum2 : ∑ d2 : Cube (Finset.univ \ I).card,
        (noiseWeight r d1 * noiseWeight r d2) *
          (if restrictSubcube f I z u =
              restrictSubcube f I z (KOS04PeresHalfspaceNoiseCore.flip u d1)
            then (0 : ℝ) else 1) =
        (noiseWeight r d1 *
          (if restrictSubcube f I z u =
              restrictSubcube f I z (KOS04PeresHalfspaceNoiseCore.flip u d1)
            then (0 : ℝ) else 1)) *
          ∑ d2 : Cube (Finset.univ \ I).card, noiseWeight r d2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun d2 _ => by ring)
    rw [hsum2, sum_noiseWeight, mul_one]
  simp only [hinner]
  have havg := avg_subcube_eq_avg_patch I z (fun w =>
    ∑ e' : Cube n, noiseWeight r e' *
      (if f w = f (KOS04PeresHalfspaceNoiseCore.flip w (maskFlip I e'))
        then (0 : ℝ) else 1))
  exact havg

/-- Exact distribution identity for masked noise under `R_q^n`: marking coordinates with
probability `q` and flipping marked coordinates with probability `r` produces `noiseWeight (q * r)`.
-/
theorem sum_setWeight_maskFlip_eq_noiseWeight {n : ℕ} (q r : ℝ) (e : Cube n) :
    ∑ I : Finset (Fin n), ∑ e' : Cube n,
      setWeight q I * noiseWeight r e' * (if maskFlip I e' = e then (1 : ℝ) else 0) =
      noiseWeight (q * r) e := by
  have hpt : ∀ (I : Finset (Fin n)) (e' : Cube n),
      setWeight q I * noiseWeight r e' * (if maskFlip I e' = e then (1 : ℝ) else 0) =
        ∏ i : Fin n, ((if i ∈ I then q else 1 - q) * (if e' i then r else 1 - r) *
          (if (decide (i ∈ I) && e' i) = e i then (1 : ℝ) else 0)) := by
    intro I e'
    have hind : (if maskFlip I e' = e then (1 : ℝ) else 0) =
        ∏ i : Fin n, (if (decide (i ∈ I) && e' i) = e i then (1 : ℝ) else 0) := by
      rw [Finset.prod_ite_zero]
      simp only [Finset.prod_const_one, Finset.mem_univ, true_imp_iff]
      exact if_congr funext_iff rfl rfl
    rw [setWeight, noiseWeight, hind, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp only [hpt]
  have hinner : ∀ I : Finset (Fin n),
      ∑ e' : Cube n, ∏ i : Fin n, ((if i ∈ I then q else 1 - q) * (if e' i then r else 1 - r) *
        (if (decide (i ∈ I) && e' i) = e i then (1 : ℝ) else 0)) =
      ∏ i : Fin n, (if i ∈ I then (if e i then q * r else q * (1 - r))
        else (if e i then 0 else 1 - q)) := by
    intro I
    rw [sum_cube_prod (fun i b => (if i ∈ I then q else 1 - q) * (if b then r else 1 - r) *
      (if (decide (i ∈ I) && b) = e i then (1 : ℝ) else 0))]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ I <;> cases e i <;> (simp [hi]; try ring)
  simp only [hinner]
  have hfin := sum_finset_prod (n := n) (fun i b =>
    if b = true then (if e i then q * r else q * (1 - r))
    else (if e i then 0 else 1 - q))
  simpa only [ite_true, Bool.false_eq_true, ite_false] using hfin.trans (by
    unfold noiseWeight
    refine Finset.prod_congr rfl (fun i _ => ?_)
    cases e i <;> (simp; try ring))

/-- **Exact Compositional Noise-Sensitivity Identity (`noiseSens_mul_eq_expect_restrict`):**
`NS_{q · r}(f) = 𝔼_{(I, z) ∼ R_q^n}[NS_r(f|_{I, z})]` for all `q, r : ℝ`. -/
theorem noiseSens_mul_eq_expect_restrict {n : ℕ} (q r : ℝ) (f : Cube n → Bool) :
    noiseSens (q * r) f =
      expectRestrict q (fun I z => noiseSens r (restrictSubcube f I z)) := by
  unfold expectRestrict
  have hz_avg : ∀ I : Finset (Fin n),
      (∑ z : Cube n, noiseSens r (restrictSubcube f I z)) / 2 ^ n =
        (∑ w : Cube n, ∑ e' : Cube n, noiseWeight r e' *
          (if f w = f (KOS04PeresHalfspaceNoiseCore.flip w (maskFlip I e'))
            then (0 : ℝ) else 1)) / 2 ^ n := by
    intro I
    simp only [noiseSens_restrictSubcube_eq_patch]
    have hsub : ∀ z : Cube n,
        (∑ x : Cube n, ∑ e' : Cube n, noiseWeight r e' *
          (if f (patch I z x) =
              f (KOS04PeresHalfspaceNoiseCore.flip (patch I z x) (maskFlip I e'))
            then (0 : ℝ) else 1)) / 2 ^ n =
        (∑ u : Cube I.card, ∑ e' : Cube n, noiseWeight r e' *
          (if f (expandSubcube I z u) =
              f (KOS04PeresHalfspaceNoiseCore.flip (expandSubcube I z u) (maskFlip I e'))
            then (0 : ℝ) else 1)) / 2 ^ I.card :=
      fun z => (avg_subcube_eq_avg_patch I z (fun w =>
        ∑ e' : Cube n, noiseWeight r e' *
          (if f w = f (KOS04PeresHalfspaceNoiseCore.flip w (maskFlip I e'))
            then (0 : ℝ) else 1))).symm
    simp only [hsub]
    exact avg_z_avg_subcube_eq_avg I (fun w =>
      ∑ e' : Cube n, noiseWeight r e' *
        (if f w = f (KOS04PeresHalfspaceNoiseCore.flip w (maskFlip I e'))
          then (0 : ℝ) else 1))
  simp only [hz_avg]
  unfold noiseSens
  have hdiv_pull : ∑ I : Finset (Fin n),
      setWeight q I *
        ((∑ w : Cube n, ∑ e' : Cube n, noiseWeight r e' *
          (if f w = f (KOS04PeresHalfspaceNoiseCore.flip w (maskFlip I e'))
            then (0 : ℝ) else 1)) / 2 ^ n) =
      (∑ I : Finset (Fin n), setWeight q I *
        ∑ w : Cube n, ∑ e' : Cube n, noiseWeight r e' *
          (if f w = f (KOS04PeresHalfspaceNoiseCore.flip w (maskFlip I e'))
            then (0 : ℝ) else 1)) / 2 ^ n := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun _ _ => (mul_div_assoc _ _ _).symm)
  rw [hdiv_pull]
  congr 1
  have hrhs : ∑ I : Finset (Fin n),
      setWeight q I * ∑ w : Cube n, ∑ e' : Cube n, noiseWeight r e' *
        (if f w = f (KOS04PeresHalfspaceNoiseCore.flip w (maskFlip I e'))
          then (0 : ℝ) else 1) =
      ∑ w : Cube n, ∑ I : Finset (Fin n), ∑ e' : Cube n,
        setWeight q I * (noiseWeight r e' *
          (if f w = f (KOS04PeresHalfspaceNoiseCore.flip w (maskFlip I e'))
            then (0 : ℝ) else 1)) := by
    have hmul : ∀ I : Finset (Fin n),
        setWeight q I * ∑ w : Cube n, ∑ e' : Cube n, noiseWeight r e' *
          (if f w = f (KOS04PeresHalfspaceNoiseCore.flip w (maskFlip I e'))
            then (0 : ℝ) else 1) =
        ∑ w : Cube n, ∑ e' : Cube n,
          setWeight q I * (noiseWeight r e' *
            (if f w = f (KOS04PeresHalfspaceNoiseCore.flip w (maskFlip I e'))
              then (0 : ℝ) else 1)) := by
      intro I
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
    simp only [hmul]
    exact Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have hpart : ∀ (I : Finset (Fin n)) (e' : Cube n),
      setWeight q I * (noiseWeight r e' *
        (if f w = f (KOS04PeresHalfspaceNoiseCore.flip w (maskFlip I e'))
          then (0 : ℝ) else 1)) =
      ∑ e : Cube n, (setWeight q I * noiseWeight r e' *
        (if maskFlip I e' = e then (1 : ℝ) else 0)) *
        (if f w = f (KOS04PeresHalfspaceNoiseCore.flip w e) then (0 : ℝ) else 1) := by
    intro I e'
    have hite : ∀ e : Cube n,
        (setWeight q I * noiseWeight r e' * (if maskFlip I e' = e then (1 : ℝ) else 0)) *
          (if f w = f (KOS04PeresHalfspaceNoiseCore.flip w e) then (0 : ℝ) else 1) =
        if maskFlip I e' = e then
          setWeight q I * (noiseWeight r e' *
            (if f w = f (KOS04PeresHalfspaceNoiseCore.flip w e) then (0 : ℝ) else 1))
        else 0 := fun e => by split_ifs <;> ring
    simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [hpart]
  symm
  calc ∑ I : Finset (Fin n), ∑ e' : Cube n, ∑ e : Cube n,
          (setWeight q I * noiseWeight r e' * (if maskFlip I e' = e then (1 : ℝ) else 0)) *
            (if f w = f (KOS04PeresHalfspaceNoiseCore.flip w e) then (0 : ℝ) else 1)
      = ∑ I : Finset (Fin n), ∑ e : Cube n, ∑ e' : Cube n,
          (setWeight q I * noiseWeight r e' * (if maskFlip I e' = e then (1 : ℝ) else 0)) *
            (if f w = f (KOS04PeresHalfspaceNoiseCore.flip w e) then (0 : ℝ) else 1) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ e : Cube n, ∑ I : Finset (Fin n), ∑ e' : Cube n,
          (setWeight q I * noiseWeight r e' * (if maskFlip I e' = e then (1 : ℝ) else 0)) *
            (if f w = f (KOS04PeresHalfspaceNoiseCore.flip w e) then (0 : ℝ) else 1) :=
        Finset.sum_comm
    _ = ∑ e : Cube n, noiseWeight (q * r) e *
          (if f w = f (KOS04PeresHalfspaceNoiseCore.flip w e) then (0 : ℝ) else 1) := by
        refine Finset.sum_congr rfl (fun e _ => ?_)
        have hpull : ∀ I : Finset (Fin n),
            ∑ e' : Cube n,
              (setWeight q I * noiseWeight r e' * (if maskFlip I e' = e then (1 : ℝ) else 0)) *
                (if f w = f (KOS04PeresHalfspaceNoiseCore.flip w e) then (0 : ℝ) else 1) =
            (∑ e' : Cube n,
              setWeight q I * noiseWeight r e' * (if maskFlip I e' = e then (1 : ℝ) else 0)) *
                (if f w = f (KOS04PeresHalfspaceNoiseCore.flip w e) then (0 : ℝ) else 1) :=
          fun _ => (Finset.sum_mul _ _ _).symm
        simp only [hpull, ← Finset.sum_mul]
        rw [sum_setWeight_maskFlip_eq_noiseWeight]

/-- **CSS '16 `Proposition 2.5(1)` (`css16_prop_2_5_part1`):** for every Boolean function
`f : Cube n → Bool` and parameter `p`, `NS_p(f) = (1 / 2) · 𝔼_{ρ ∼ R_{2p}^n}[Var(f|_ρ)]`. -/
theorem css16_prop_2_5_part1 {n : ℕ} (p : ℝ) (f : Cube n → Bool) :
    noiseSens p f =
      (1 / 2) * expectRestrict (2 * p) (fun I z => boolVar (restrictSubcube f I z)) := by
  have hp : p = (2 * p) * (1 / 2) := by ring
  conv_lhs => rw [hp]
  rw [noiseSens_mul_eq_expect_restrict]
  unfold expectRestrict boolVar
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [← Finset.mul_sum]
  ring

/-- **CSS '16 `Proposition 2.5(2)` (`css16_prop_2_5_part2`, Repaired Constant `4`):** for every
`n ≥ 2`, `1 / n ≤ p ≤ 1 / 2`, and `f : Cube n → Bool`,
`Corr(f, Par_n) ≤ 4 · NS_{1/n}(f) ≤ 4 · NS_p(f)`. -/
theorem css16_prop_2_5_part2 {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp_low : 1 / (n : ℝ) ≤ p) (hp_high : p ≤ 1 / 2) (f : Cube n → Bool) :
    boolCorr f parityBool ≤ 4 * noiseSens (1 / (n : ℝ)) f ∧
      boolCorr f parityBool ≤ 4 * noiseSens p f := by
  have hn_pos : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set q : ℝ := 2 / (n : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    rw [div_le_one hn_pos]
    exact_mod_cast hn
  have hnonempty_prob : (1 / 2 : ℝ) ≤ ∑ I ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      setWeight q I := by
    have hsum := sum_setWeight (n := n) q
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hsum
    rw [setWeight_empty] at hsum
    have hle := one_sub_two_div_pow_le_half hn
    linarith
  have hcorr_nonempty :
      (∑ I ∈ Finset.univ.erase (∅ : Finset (Fin n)), setWeight q I) * boolCorr f parityBool ≤
        expectRestrict q (fun I z => boolVar (restrictSubcube f I z)) := by
    rw [Finset.sum_mul]
    calc ∑ I ∈ Finset.univ.erase (∅ : Finset (Fin n)), setWeight q I * boolCorr f parityBool
        ≤ ∑ I ∈ Finset.univ.erase (∅ : Finset (Fin n)),
            setWeight q I * ((∑ z : Cube n, boolCorr (restrictSubcube f I z) parityBool) / 2 ^ n) :=
          Finset.sum_le_sum (fun I _ =>
            mul_le_mul_of_nonneg_left (boolCorr_parity_le_avg_restrictSubcube f I)
              (setWeight_nonneg hq0 hq1 I))
      _ ≤ ∑ I ∈ Finset.univ.erase (∅ : Finset (Fin n)),
            setWeight q I * ((∑ z : Cube n, boolVar (restrictSubcube f I z)) / 2 ^ n) := by
          refine Finset.sum_le_sum (fun I hI => ?_)
          have hcard : 1 ≤ I.card := Finset.card_pos.mpr
            (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hI))
          refine mul_le_mul_of_nonneg_left ?_ (setWeight_nonneg hq0 hq1 I)
          exact div_le_div_of_nonneg_right
            (Finset.sum_le_sum (fun z _ => boolCorr_parity_le_boolVar hcard _)) (by positivity)
      _ ≤ expectRestrict q (fun I z => boolVar (restrictSubcube f I z)) := by
          unfold expectRestrict
          refine Finset.sum_le_univ_sum_of_nonneg (fun I => ?_)
          refine mul_nonneg (setWeight_nonneg hq0 hq1 I) ?_
          exact div_nonneg (Finset.sum_nonneg (fun z _ => (boolVar_mem_Icc _).1)) (by positivity)
  have hns : expectRestrict q (fun I z => boolVar (restrictSubcube f I z)) =
      2 * noiseSens (1 / (n : ℝ)) f := by
    have h1 := css16_prop_2_5_part1 (1 / (n : ℝ)) f
    have hq_eq : 2 * (1 / (n : ℝ)) = q := by ring
    rw [hq_eq] at h1
    linarith
  have hfirst : boolCorr f parityBool ≤ 4 * noiseSens (1 / (n : ℝ)) f := by
    have hc0 : 0 ≤ boolCorr f parityBool := (boolCorr_mem_Icc f parityBool).1
    have hmul : (1 / 2 : ℝ) * boolCorr f parityBool ≤ 2 * noiseSens (1 / (n : ℝ)) f :=
      (mul_le_mul_of_nonneg_right hnonempty_prob hc0).trans (hcorr_nonempty.trans hns.le)
    linarith
  refine ⟨hfirst, hfirst.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (noiseSens_mono hp_low hp_high f) (by norm_num)

/-- **Domain Guard Witness (`css16_prop_2_5_p_gt_half_counterexample`):** at `n = 2` and `p = 1 ≥ 1/2`,
`NS_1(Par_2) = 0` whereas `Corr(Par_2, Par_2) = 1`, showing that `p ≤ 1 / 2` is essential in
`Proposition 2.5(2)`. -/
theorem css16_prop_2_5_p_gt_half_counterexample :
    noiseSens 1 (parityBool (n := 2)) = 0 ∧
      boolCorr (parityBool (n := 2)) parityBool = 1 := by
  refine ⟨?_, boolCorr_eq_one_of_eq_xor_parity parityBool false (fun x => by simp)⟩
  rw [noiseSens_eq_fourier_sum]
  simp only [signFn_parityBool, fourierCoeff_chi]
  have hterm : ∀ S : Finset (Fin 2),
      (1 - (1 - 2 * (1 : ℝ)) ^ S.card) *
        (if S = (Finset.univ : Finset (Fin 2)) then (1 : ℝ) else 0) ^ 2 = 0 := by
    intro S
    by_cases hS : S = Finset.univ
    · subst hS
      norm_num
    · simp [hS]
  simp only [hterm, Finset.sum_const_zero, mul_zero]

/-- **CSS '16 `Corollary 2.12` (`css16_cor_2_12_halfspace_parity_corr`):** every halfspace `h` on
`n ≥ 2` variables satisfies `Corr(h, Par_n) ≤ 4 · √(2 / n)`. -/
theorem css16_cor_2_12_halfspace_parity_corr {n : ℕ} (hn : 2 ≤ n) {h : Cube n → Bool}
    (hh : IsHalfspace h) :
    boolCorr h parityBool ≤ 4 * Real.sqrt (2 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hhalf : 1 / (n : ℝ) ≤ 1 / 2 := by
    rw [one_div_le_one_div hn_pos (by norm_num)]
    exact_mod_cast hn
  have h1 := (css16_prop_2_5_part2 hn (le_refl _) hhalf h).1
  have h2 := peres_halfspace_noise_sensitivity hh (by positivity) hhalf
  have heq : 2 * (1 / (n : ℝ)) = 2 / (n : ℝ) := by ring
  rw [heq] at h2
  linarith

/-- Noise-sensitivity Lipschitz stability under fractional distance: for every `ε ∈ [0, 1]`,
`NS_ε(f) ≤ NS_ε(g) + 2 · δ(f, g)`. -/
theorem noiseSens_le_add_two_fracDist {n : ℕ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (f g : Cube n → Bool) :
    noiseSens ε f ≤ noiseSens ε g + 2 * fracDist f g := by
  have hpt : ∀ x e : Cube n,
      (if f x = f (KOS04PeresHalfspaceNoiseCore.flip x e) then (0 : ℝ) else 1) ≤
        (if f x = g x then (0 : ℝ) else 1) +
        (if g x = g (KOS04PeresHalfspaceNoiseCore.flip x e) then (0 : ℝ) else 1) +
        (if g (KOS04PeresHalfspaceNoiseCore.flip x e) =
            f (KOS04PeresHalfspaceNoiseCore.flip x e) then (0 : ℝ) else 1) := by
    intro x e
    cases f x <;> cases g x <;>
      cases g (KOS04PeresHalfspaceNoiseCore.flip x e) <;>
      cases f (KOS04PeresHalfspaceNoiseCore.flip x e) <;> norm_num
  have hsum_le : ∑ x : Cube n, ∑ e : Cube n,
      noiseWeight ε e *
        (if f x = f (KOS04PeresHalfspaceNoiseCore.flip x e) then (0 : ℝ) else 1) ≤
      (∑ x : Cube n, (if f x = g x then (0 : ℝ) else 1)) +
      (∑ x : Cube n, ∑ e : Cube n,
        noiseWeight ε e *
          (if g x = g (KOS04PeresHalfspaceNoiseCore.flip x e) then (0 : ℝ) else 1)) +
      (∑ x : Cube n, (if g x = f x then (0 : ℝ) else 1)) := by
    calc ∑ x : Cube n, ∑ e : Cube n,
          noiseWeight ε e *
            (if f x = f (KOS04PeresHalfspaceNoiseCore.flip x e) then (0 : ℝ) else 1)
        ≤ ∑ x : Cube n, ∑ e : Cube n,
            noiseWeight ε e *
              ((if f x = g x then (0 : ℝ) else 1) +
               (if g x = g (KOS04PeresHalfspaceNoiseCore.flip x e) then (0 : ℝ) else 1) +
               (if g (KOS04PeresHalfspaceNoiseCore.flip x e) =
                   f (KOS04PeresHalfspaceNoiseCore.flip x e) then (0 : ℝ) else 1)) :=
          Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun e _ =>
            mul_le_mul_of_nonneg_left (hpt x e) (noiseWeight_nonneg h0 h1 e)))
      _ = (∑ x : Cube n, ∑ e : Cube n,
            noiseWeight ε e * (if f x = g x then (0 : ℝ) else 1)) +
          (∑ x : Cube n, ∑ e : Cube n,
            noiseWeight ε e *
              (if g x = g (KOS04PeresHalfspaceNoiseCore.flip x e) then (0 : ℝ) else 1)) +
          (∑ x : Cube n, ∑ e : Cube n,
            noiseWeight ε e *
              (if g (KOS04PeresHalfspaceNoiseCore.flip x e) =
                  f (KOS04PeresHalfspaceNoiseCore.flip x e) then (0 : ℝ) else 1)) := by
          simp only [mul_add, Finset.sum_add_distrib]
      _ = (∑ x : Cube n, (if f x = g x then (0 : ℝ) else 1)) +
          (∑ x : Cube n, ∑ e : Cube n,
            noiseWeight ε e *
              (if g x = g (KOS04PeresHalfspaceNoiseCore.flip x e) then (0 : ℝ) else 1)) +
          (∑ x : Cube n, (if g x = f x then (0 : ℝ) else 1)) := by
          congr 1
          · congr 1
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [← Finset.sum_mul, sum_noiseWeight, one_mul]
          · rw [Finset.sum_comm]
            have hflip_sum : ∀ e : Cube n,
                ∑ x : Cube n, noiseWeight ε e *
                  (if g (KOS04PeresHalfspaceNoiseCore.flip x e) =
                      f (KOS04PeresHalfspaceNoiseCore.flip x e) then (0 : ℝ) else 1) =
                noiseWeight ε e * ∑ x : Cube n, (if g x = f x then (0 : ℝ) else 1) := by
              intro e
              rw [← Finset.mul_sum, sum_flip e (fun x => if g x = f x then (0 : ℝ) else 1)]
            simp only [hflip_sum, ← Finset.sum_mul, sum_noiseWeight, one_mul]
  unfold noiseSens fracDist
  have hsym : ∑ x : Cube n, (if g x = f x then (0 : ℝ) else 1) =
      ∑ x : Cube n, (if f x = g x then (0 : ℝ) else 1) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : f x = g x
    · simp [h]
    · have h' : g x ≠ f x := Ne.symm h
      simp [h, h']
  rw [hsym] at hsum_le
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hdiv := div_le_div_of_nonneg_right hsum_le h2.le
  rw [add_div, add_div] at hdiv
  linarith

/-- **CSS '16 `Proposition 3.2` (`css16_prop_3_2`):** for every `r ∈ [0, 2]` (in particular every
`r ∈ [0, 1]`), `𝔼_{ρ ∼ R_r^n}[Var(f|_ρ)] ≤ 𝔼_{ρ ∼ R_r^n}[Var(g|_ρ)] + 4 · δ(f, g)`. -/
theorem css16_prop_3_2 {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 2) (f g : Cube n → Bool) :
    expectRestrict r (fun I z => boolVar (restrictSubcube f I z)) ≤
      expectRestrict r (fun I z => boolVar (restrictSubcube g I z)) + 4 * fracDist f g := by
  have h1 := css16_prop_2_5_part1 (r / 2) f
  have h2 := css16_prop_2_5_part1 (r / 2) g
  have hr_eq : 2 * (r / 2) = r := by ring
  rw [hr_eq] at h1 h2
  have hns := noiseSens_le_add_two_fracDist (ε := r / 2) (by linarith) (by linarith) f g
  linarith

/-! ## Section 3: Arbitrary-Real-Weight DAG Threshold Circuits and Bottom-Layer Collapse -/

/-- An input literal or constant bit over `n` variables. -/
inductive InputLit (n : ℕ) : Type where
  -- Constant Boolean literal.
  | const (b : Bool) : InputLit n
  -- Positive variable literal `x_i`.
  | pos (i : Fin n) : InputLit n
  -- Negated variable literal `!x_i`.
  | neg (i : Fin n) : InputLit n
  deriving DecidableEq

/-- Evaluate an `InputLit n` on `x : Cube n`. -/
def InputLit.eval {n : ℕ} (lit : InputLit n) (x : Cube n) : Bool :=
  match lit with
  | .const b => b
  | .pos i => x i
  | .neg i => !x i

/-- Substitute literals `σ : Fin N → InputLit n` into `lit : InputLit N`. -/
def InputLit.subst {N n : ℕ} (lit : InputLit N) (σ : Fin N → InputLit n) : InputLit n :=
  match lit with
  | .const b => .const b
  | .pos u => σ u
  | .neg u =>
      match σ u with
      | .const b => .const (!b)
      | .pos i => .neg i
      | .neg i => .pos i

/-- Literal substitution commutes with `InputLit.eval`. -/
@[simp] theorem InputLit.subst_eval {N n : ℕ} (lit : InputLit N) (σ : Fin N → InputLit n)
    (x : Cube n) :
    (lit.subst σ).eval x = lit.eval (fun u => (σ u).eval x) := by
  cases lit with
  | const b => rfl
  | pos u => rfl
  | neg u =>
      dsimp [InputLit.subst, InputLit.eval]
      cases σ u <;> simp

/-- Optional underlying variable of `lit : InputLit n`. -/
def InputLit.var? {n : ℕ} (lit : InputLit n) : Option (Fin n) :=
  match lit with
  | .const _ => none
  | .pos i => some i
  | .neg i => some i

/-- Cast `InputLit n` into `InputLit (n + m)` along `Fin.castAdd m`. -/
def InputLit.castAdd {n : ℕ} (m : ℕ) (lit : InputLit n) : InputLit (n + m) :=
  match lit with
  | .const b => .const b
  | .pos i => .pos (Fin.castAdd m i)
  | .neg i => .neg (Fin.castAdd m i)

/-- Evaluation of `InputLit.castAdd m`. -/
@[simp] theorem InputLit.castAdd_eval {n m : ℕ} (lit : InputLit n) (x : Cube (n + m)) :
    (lit.castAdd m).eval x = lit.eval (fun i => x (Fin.castAdd m i)) := by
  cases lit <;> rfl

/-- Noise sensitivity of any `InputLit n` at rate `q ∈ [0, 1]` is at most `q`, hence at most
`√(2 q)`. -/
theorem InputLit.noiseSens_le_sqrt_two_mul {n : ℕ} (lit : InputLit n) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    noiseSens q lit.eval ≤ Real.sqrt (2 * q) := by
  have hq_le : q ≤ Real.sqrt (2 * q) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  cases lit with
  | const b =>
      have hz : noiseSens q (fun _ : Cube n => b) = 0 := by
        simp [noiseSens]
      change noiseSens q (fun _ : Cube n => b) ≤ Real.sqrt (2 * q)
      rw [hz]
      exact Real.sqrt_nonneg _
  | pos i =>
      have h1 : noiseSens q (fun x : Cube n => x i) = q := by
        rw [noiseSens_eq_fourier_sum]
        have hfn : signFn (fun x : Cube n => x i) = chi ({i} : Finset (Fin n)) := by
          funext x
          simp [signFn]
        rw [hfn]
        simp only [fourierCoeff_chi]
        rw [Finset.sum_eq_single ({i} : Finset (Fin n))]
        · norm_num
          ring
        · intro S _ hS
          simp [hS]
        · intro hi
          exact absurd (Finset.mem_univ _) hi
      change noiseSens q (fun x : Cube n => x i) ≤ Real.sqrt (2 * q)
      rw [h1]
      exact hq_le
  | neg i =>
      have h1 : noiseSens q (fun x : Cube n => !x i) = q := by
        rw [noiseSens_eq_fourier_sum]
        have hfn : ∀ S : Finset (Fin n),
            fourierCoeff (signFn (fun x : Cube n => !x i)) S ^ 2 =
              if S = ({i} : Finset (Fin n)) then 1 else 0 := by
          intro S
          have hneg : signFn (fun x : Cube n => !x i) =
              fun x => (-1 : ℝ) * chi ({i} : Finset (Fin n)) x := by
            funext x
            simp [signFn, sgn_not]
          rw [hneg, fourierCoeff_smul, fourierCoeff_chi]
          split_ifs <;> norm_num
        simp only [hfn]
        rw [Finset.sum_eq_single ({i} : Finset (Fin n))]
        · norm_num
          ring
        · intro S _ hS
          simp [hS]
        · intro hi
          exact absurd (Finset.mem_univ _) hi
      change noiseSens q (fun x : Cube n => !x i) ≤ Real.sqrt (2 * q)
      rw [h1]
      exact hq_le

/-- An arbitrary-real-weight linear threshold gate `(w, θ)` on `n` variables, computing
`ltf w θ = decide (θ ≤ ∑_i w_i · sgn (x_i))`. -/
structure LTFGate (n : ℕ) where
  -- Real weight assigned to each coordinate `i : Fin n`.
  w : Fin n → ℝ
  -- Real threshold value `θ`.
  θ : ℝ

/-- Evaluate an `LTFGate n` on `x : Cube n`. -/
noncomputable def LTFGate.eval {n : ℕ} (φ : LTFGate n) : Cube n → Bool :=
  ltf φ.w φ.θ

/-- Every `LTFGate` computes a halfspace (`IsHalfspace`). -/
theorem LTFGate.isHalfspace {n : ℕ} (φ : LTFGate n) : IsHalfspace φ.eval :=
  isHalfspace_ltf φ.w φ.θ

/-- Noise sensitivity of an `LTFGate` (or its Boolean negation) is at most `√(2 q)` for all
`q ∈ [0, 1]`. -/
theorem LTFGate.noiseSens_le_sqrt_two_mul {n : ℕ} (φ : LTFGate n) (neg : Bool) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    noiseSens q (fun x => xor (φ.eval x) neg) ≤ Real.sqrt (2 * q) := by
  have hh : IsHalfspace (fun x => xor (φ.eval x) neg) := by
    cases neg
    · simpa using φ.isHalfspace
    · simpa using φ.isHalfspace.not
  by_cases hhalf : q ≤ 1 / 2
  · exact peres_halfspace_noise_sensitivity hh hq0 hhalf
  · have hns_le_one : noiseSens q (fun x => xor (φ.eval x) neg) ≤ 1 := by
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      unfold noiseSens
      rw [div_le_one h2]
      calc ∑ x : Cube n, ∑ e : Cube n,
            noiseWeight q e *
              (if xor (φ.eval x) neg =
                  xor (φ.eval (KOS04PeresHalfspaceNoiseCore.flip x e)) neg
                then (0 : ℝ) else 1)
          ≤ ∑ _x : Cube n, ∑ e : Cube n, noiseWeight q e * 1 :=
            Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun e _ =>
              mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
                (noiseWeight_nonneg hq0 hq1 e)))
        _ = 2 ^ n := by
            simp only [mul_one, sum_noiseWeight, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul]
            exact card_cube n
    have hsqrt_gt_one : (1 : ℝ) ≤ Real.sqrt (2 * q) := by
      refine Real.le_sqrt_of_sq_le ?_
      linarith
    exact hns_le_one.trans hsqrt_gt_one

/-- Active coordinate support `{ i : Fin n | φ.w i ≠ 0 }` of an `LTFGate n`. -/
noncomputable def LTFGate.supp {n : ℕ} (φ : LTFGate n) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => φ.w i ≠ 0)

/-- Fan-in (number of nonzero incoming wires) of an `LTFGate n`. -/
noncomputable def LTFGate.fanIn {n : ℕ} (φ : LTFGate n) : ℕ :=
  φ.supp.card

/-- Squared Euclidean weight norm `‖w‖_2^2 = ∑_i w_i^2`. -/
def LTFGate.normSq {n : ℕ} (φ : LTFGate n) : ℝ :=
  ∑ i : Fin n, φ.w i ^ 2

/-- Euclidean weight norm `‖w‖_2 = √(∑_i w_i^2)`. -/
noncomputable def LTFGate.norm2 {n : ℕ} (φ : LTFGate n) : ℝ :=
  Real.sqrt φ.normSq

/-- `φ.normSq` is nonnegative. -/
theorem LTFGate.normSq_nonneg {n : ℕ} (φ : LTFGate n) : 0 ≤ φ.normSq :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (φ.w i))

/-- `φ.norm2` is nonnegative. -/
theorem LTFGate.norm2_nonneg {n : ℕ} (φ : LTFGate n) : 0 ≤ φ.norm2 :=
  Real.sqrt_nonneg _

/-- `φ.norm2 ^ 2 = φ.normSq`. -/
@[simp] theorem LTFGate.sq_norm2 {n : ℕ} (φ : LTFGate n) : φ.norm2 ^ 2 = φ.normSq :=
  Real.sq_sqrt φ.normSq_nonneg

/-- Signed weight contribution of source `u : Fin N` to target variable `i : Fin n` under literal
substitution `σ`. -/
def litWeightContrib {N n : ℕ} (w : Fin N → ℝ) (σ : Fin N → InputLit n)
    (u : Fin N) (i : Fin n) : ℝ :=
  match σ u with
  | .const _ => 0
  | .pos j => if j = i then w u else 0
  | .neg j => if j = i then -w u else 0

/-- Constant offset contribution of source `u : Fin N` under literal substitution `σ`. -/
def litConstContrib {N n : ℕ} (w : Fin N → ℝ) (σ : Fin N → InputLit n) (u : Fin N) : ℝ :=
  match σ u with
  | .const b => w u * sgn b
  | .pos _ => 0
  | .neg _ => 0

/-- Substitute literals `σ : Fin N → InputLit n` into an `LTFGate N`, merging parallel wires and
absorbing constant literals into the threshold. -/
def LTFGate.subst {N n : ℕ} (φ : LTFGate N) (σ : Fin N → InputLit n) : LTFGate n where
  w := fun i => ∑ u : Fin N, litWeightContrib φ.w σ u i
  θ := φ.θ - ∑ u : Fin N, litConstContrib φ.w σ u

/-- Pointwise decomposition of `φ.w u * sgn ((σ u).eval x)` into linear and constant parts. -/
theorem litContrib_decomp {N n : ℕ} (w : Fin N → ℝ) (σ : Fin N → InputLit n)
    (u : Fin N) (x : Cube n) :
    w u * sgn ((σ u).eval x) =
      litConstContrib w σ u + ∑ i : Fin n, litWeightContrib w σ u i * sgn (x i) := by
  cases h : σ u with
  | const b =>
      simp [litConstContrib, litWeightContrib, InputLit.eval, h]
  | pos j =>
      simp [litConstContrib, litWeightContrib, InputLit.eval, h, ite_mul]
  | neg j =>
      simp [litConstContrib, litWeightContrib, InputLit.eval, h, sgn_not, ite_mul]

/-- Linear form of `φ.subst σ` equals `linForm φ.w` minus the absorbed constants. -/
theorem LTFGate.linForm_subst {N n : ℕ} (φ : LTFGate N) (σ : Fin N → InputLit n) (x : Cube n) :
    linForm (φ.subst σ).w x =
      linForm φ.w (fun u => (σ u).eval x) - ∑ u : Fin N, litConstContrib φ.w σ u := by
  unfold linForm LTFGate.subst
  dsimp
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hsum : ∑ u : Fin N, φ.w u * sgn ((σ u).eval x) =
      ∑ u : Fin N, litConstContrib φ.w σ u +
        ∑ u : Fin N, ∑ i : Fin n, litWeightContrib φ.w σ u i * sgn (x i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun u _ => litContrib_decomp φ.w σ u x)
  linarith

/-- Literal substitution into an `LTFGate` preserves evaluation identically. -/
@[simp] theorem LTFGate.subst_eval {N n : ℕ} (φ : LTFGate N) (σ : Fin N → InputLit n)
    (x : Cube n) :
    (φ.subst σ).eval x = φ.eval (fun u => (σ u).eval x) := by
  unfold LTFGate.eval ltf
  rw [φ.linForm_subst]
  dsimp [LTFGate.subst]
  by_cases h : φ.θ ≤ linForm φ.w (fun u => (σ u).eval x)
  · have h' : φ.θ - ∑ u : Fin N, litConstContrib φ.w σ u ≤
        linForm φ.w (fun u => (σ u).eval x) - ∑ u : Fin N, litConstContrib φ.w σ u := by
      linarith
    simp [h, h']
  · have h' : ¬ (φ.θ - ∑ u : Fin N, litConstContrib φ.w σ u ≤
        linForm φ.w (fun u => (σ u).eval x) - ∑ u : Fin N, litConstContrib φ.w σ u) := by
      linarith
    simp [h, h']

/-- Finset of at most one variable referenced by `lit : InputLit n`. -/
def InputLit.varFinset {n : ℕ} (lit : InputLit n) : Finset (Fin n) :=
  match lit with
  | .const _ => ∅
  | .pos i => {i}
  | .neg i => {i}

/-- `InputLit.varFinset` has cardinality at most `1`. -/
theorem InputLit.card_varFinset_le_one {n : ℕ} (lit : InputLit n) :
    lit.varFinset.card ≤ 1 := by
  cases lit <;> simp [InputLit.varFinset]

/-- Literal substitution never increases the fan-in of an `LTFGate`. -/
theorem LTFGate.subst_fanIn_le {N n : ℕ} (φ : LTFGate N) (σ : Fin N → InputLit n) :
    (φ.subst σ).fanIn ≤ φ.fanIn := by
  have hsub : (φ.subst σ).supp ⊆ φ.supp.biUnion (fun u => (σ u).varFinset) := by
    intro i hi
    rw [LTFGate.supp, Finset.mem_filter] at hi
    obtain ⟨_, hne⟩ := hi
    dsimp [LTFGate.subst] at hne
    obtain ⟨u, _, hu_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finset.mem_biUnion]
    cases hσ : σ u with
    | const b =>
        simp [litWeightContrib, hσ] at hu_ne
    | pos j =>
        simp only [litWeightContrib, hσ] at hu_ne
        by_cases hj : j = i
        · subst hj
          rw [ite_eq_left rfl] at hu_ne
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_ne⟩,
            by simp [InputLit.varFinset, hσ]⟩
        · rw [ite_eq_right hj] at hu_ne
          exact absurd rfl hu_ne
    | neg j =>
        simp only [litWeightContrib, hσ] at hu_ne
        by_cases hj : j = i
        · subst hj
          rw [ite_eq_left rfl, neg_ne_zero] at hu_ne
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_ne⟩,
            by simp [InputLit.varFinset, hσ]⟩
        · rw [ite_eq_right hj] at hu_ne
          exact absurd rfl hu_ne
  unfold LTFGate.fanIn
  calc (φ.subst σ).supp.card
      ≤ (φ.supp.biUnion (fun u => (σ u).varFinset)).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ φ.supp, ((σ u).varFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ φ.supp, 1 := Finset.sum_le_sum (fun u _ => (σ u).card_varFinset_le_one)
    _ = φ.supp.card := by simp

/-- The literal substitution induced by restricting `Fin n` to `Cube I.card` with off-`I`
coordinates fixed to `z : Cube n`. -/
noncomputable def subcubeSubst {n : ℕ} (I : Finset (Fin n)) (z : Cube n) :
    Fin n → InputLit I.card :=
  fun i => if hi : i ∈ I then .pos ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩) else .const (z i)

/-- Evaluating `subcubeSubst I z` on `u : Cube I.card` produces `expandSubcube I z u`. -/
theorem subcubeSubst_eval {n : ℕ} (I : Finset (Fin n)) (z : Cube n) (u : Cube I.card) :
    (fun i => (subcubeSubst I z i).eval u) = expandSubcube I z u := by
  funext i
  by_cases hi : i ∈ I <;> simp [subcubeSubst, expandSubcube, InputLit.eval, hi]

/-- Restrict an `LTFGate n` to `Cube I.card` under `(I, z)`. -/
noncomputable def LTFGate.restrict {n : ℕ} (φ : LTFGate n) (I : Finset (Fin n))
    (z : Cube n) : LTFGate I.card :=
  φ.subst (subcubeSubst I z)

/-- `(φ.restrict I z).eval` equals `restrictSubcube φ.eval I z`. -/
@[simp] theorem LTFGate.restrict_eval {n : ℕ} (φ : LTFGate n) (I : Finset (Fin n))
    (z : Cube n) :
    (φ.restrict I z).eval = restrictSubcube φ.eval I z := by
  funext u
  rw [LTFGate.restrict, LTFGate.subst_eval, subcubeSubst_eval]
  rfl

/-- Lift a substitution `σ : Fin N → InputLit n` by keeping `m` appended gate wires untouched. -/
def liftSubst {N n : ℕ} (σ : Fin N → InputLit n) (m : ℕ) :
    Fin (N + m) → InputLit (n + m) :=
  Fin.addCases (fun u => (σ u).castAdd m) (fun j => .pos (Fin.natAdd n j))

/-- Evaluating `liftSubst σ m` on `Fin.addCases x y` evaluates `σ` on `x` and passes `y` through. -/
theorem liftSubst_eval {N n m : ℕ} (σ : Fin N → InputLit n) (x : Cube n) (y : Cube m) :
    (fun w => (liftSubst σ m w).eval (Fin.addCases x y)) =
      Fin.addCases (fun u => (σ u).eval x) y := by
  funext w
  refine Fin.addCases (fun u => ?_) (fun j => ?_) w
  · simp [liftSubst]
  · simp [liftSubst, InputLit.eval]

/-- An arbitrary-real-weight DAG threshold circuit of depth at most `d` over `n` Boolean inputs.
At depth `0`, the circuit outputs an `InputLit n` (`0` threshold gates, `0` wires). At depth
`d + 1`, `m` height-`1` threshold gates `bot : Fin m → LTFGate n` feed alongside the `n` original
inputs into an arbitrary depth-`d` circuit `top : ThresholdCircuit (n + m) d` (allowing direct
non-layered wires from input variables to gates at any depth). -/
inductive ThresholdCircuit : ℕ → ℕ → Type where
  -- Depth-0 base case: a single input literal or constant bit.
  | base {n : ℕ} (lit : InputLit n) : ThresholdCircuit n 0
  -- Depth-(d+1) inductive layer: `m` bottom LTF gates plus a depth-`d` top circuit on `n + m` wires.
  | layer {n d m : ℕ} (bot : Fin m → LTFGate n)
      (top : ThresholdCircuit (n + m) d) : ThresholdCircuit n (d + 1)

/-- Evaluate a `ThresholdCircuit n d` on `x : Cube n`. -/
noncomputable def ThresholdCircuit.eval :
    ∀ {n d : ℕ}, ThresholdCircuit n d → Cube n → Bool
  | _, 0, .base lit, x => lit.eval x
  | _, _ + 1, .layer bot top, x =>
      top.eval (Fin.addCases x (fun j => (bot j).eval x))

/-- Total number of threshold gates in a `ThresholdCircuit n d`. -/
def ThresholdCircuit.gateCount : ∀ {n d : ℕ}, ThresholdCircuit n d → ℕ
  | _, 0, .base _ => 0
  | _, _ + 1, .layer (m := m) _ top => m + top.gateCount

/-- Total wire complexity (sum of fan-ins across all threshold gates) of a `ThresholdCircuit n d`.
-/
noncomputable def ThresholdCircuit.wireCount : ∀ {n d : ℕ}, ThresholdCircuit n d → ℕ
  | _, 0, .base _ => 0
  | _, _ + 1, .layer bot top => (∑ j, (bot j).fanIn) + top.wireCount

/-- Number of threshold gates in `C` that have a nonzero wire directly from input variable `i`. -/
noncomputable def ThresholdCircuit.varReads :
    ∀ {n d : ℕ}, ThresholdCircuit n d → Fin n → ℕ
  | _, 0, .base _, _ => 0
  | _, _ + 1, .layer (m := m) bot top, i =>
      (Finset.univ.filter (fun j : Fin m => (bot j).w i ≠ 0)).card +
        top.varReads (Fin.castAdd m i)

/-- The sum of direct input reads `∑_i C.varReads i` is bounded by total wire complexity
`C.wireCount`. -/
theorem ThresholdCircuit.sum_varReads_le_wireCount :
    ∀ {n d : ℕ} (C : ThresholdCircuit n d),
      ∑ i : Fin n, C.varReads i ≤ C.wireCount
  | n, 0, .base _ => by simp [ThresholdCircuit.varReads, ThresholdCircuit.wireCount]
  | n, d + 1, .layer (m := m) bot top => by
      simp only [ThresholdCircuit.varReads, ThresholdCircuit.wireCount, Finset.sum_add_distrib]
      have hbot : ∑ i : Fin n, (Finset.univ.filter (fun j : Fin m => (bot j).w i ≠ 0)).card =
          ∑ j : Fin m, (bot j).fanIn := by
        simp only [LTFGate.fanIn, LTFGate.supp, Finset.card_filter]
        exact Finset.sum_comm
      have htop : ∑ i : Fin n, top.varReads (Fin.castAdd m i) ≤ top.wireCount := by
        calc ∑ i : Fin n, top.varReads (Fin.castAdd m i)
            ≤ (∑ i : Fin n, top.varReads (Fin.castAdd m i)) +
                (∑ j : Fin m, top.varReads (Fin.natAdd n j)) :=
              Nat.le_add_right _ _
          _ = ∑ w : Fin (n + m), top.varReads w := (Fin.sum_univ_add _).symm
          _ ≤ top.wireCount := top.sum_varReads_le_wireCount
      omega

/-- Substitute literals `σ : Fin N → InputLit n` for the inputs of a `ThresholdCircuit N d`. -/
def ThresholdCircuit.subst :
    ∀ {N d : ℕ}, ThresholdCircuit N d → ∀ {n : ℕ}, (Fin N → InputLit n) → ThresholdCircuit n d
  | _, 0, .base lit, _, σ => .base (lit.subst σ)
  | _, _ + 1, .layer (m := m) bot top, _, σ =>
      .layer (fun j => (bot j).subst σ) (top.subst (liftSubst σ m))

/-- Literal substitution commutes with `ThresholdCircuit.eval`. -/
@[simp] theorem ThresholdCircuit.subst_eval :
    ∀ {N d : ℕ} (C : ThresholdCircuit N d) {n : ℕ} (σ : Fin N → InputLit n) (x : Cube n),
      (C.subst σ).eval x = C.eval (fun u => (σ u).eval x)
  | _, 0, .base lit, _, σ, x => lit.subst_eval σ x
  | _, _ + 1, .layer (m := m) bot top, _, σ, x => by
      simp only [ThresholdCircuit.subst, ThresholdCircuit.eval]
      rw [top.subst_eval (liftSubst σ m), liftSubst_eval]
      congr 1
      funext w
      refine Fin.addCases (fun _ => by simp) (fun _ => by simp) w

/-- Literal substitution preserves `gateCount` identically. -/
@[simp] theorem ThresholdCircuit.subst_gateCount :
    ∀ {N d : ℕ} (C : ThresholdCircuit N d) {n : ℕ} (σ : Fin N → InputLit n),
      (C.subst σ).gateCount = C.gateCount
  | _, 0, .base _, _, _ => rfl
  | _, _ + 1, .layer _ top, _, σ => by
      simp [ThresholdCircuit.subst, ThresholdCircuit.gateCount, top.subst_gateCount]

/-- Literal substitution never increases `wireCount`. -/
theorem ThresholdCircuit.subst_wireCount_le :
    ∀ {N d : ℕ} (C : ThresholdCircuit N d) {n : ℕ} (σ : Fin N → InputLit n),
      (C.subst σ).wireCount ≤ C.wireCount
  | _, 0, .base _, _, _ => le_refl 0
  | _, _ + 1, .layer bot top, _, σ => by
      simp only [ThresholdCircuit.subst, ThresholdCircuit.wireCount]
      have hbot : ∑ j, ((bot j).subst σ).fanIn ≤ ∑ j, (bot j).fanIn :=
        Finset.sum_le_sum (fun j _ => (bot j).subst_fanIn_le σ)
      have htop := top.subst_wireCount_le (liftSubst σ _)
      omega

/-- Restrict a `ThresholdCircuit n d` to the compressed subcube `Cube I.card` with off-`I`
coordinates fixed to `z`. -/
noncomputable def ThresholdCircuit.restrict {n d : ℕ} (C : ThresholdCircuit n d)
    (I : Finset (Fin n)) (z : Cube n) : ThresholdCircuit I.card d :=
  C.subst (subcubeSubst I z)

/-- `(C.restrict I z).eval` agrees with `restrictSubcube C.eval I z`. -/
@[simp] theorem ThresholdCircuit.restrict_eval {n d : ℕ} (C : ThresholdCircuit n d)
    (I : Finset (Fin n)) (z : Cube n) :
    (C.restrict I z).eval = restrictSubcube C.eval I z := by
  funext u
  rw [ThresholdCircuit.restrict, C.subst_eval, subcubeSubst_eval]
  rfl

/-- Restricting a `ThresholdCircuit` preserves `gateCount`. -/
@[simp] theorem ThresholdCircuit.restrict_gateCount {n d : ℕ} (C : ThresholdCircuit n d)
    (I : Finset (Fin n)) (z : Cube n) :
    (C.restrict I z).gateCount = C.gateCount :=
  C.subst_gateCount _

/-- Restricting a `ThresholdCircuit` never increases `wireCount`. -/
theorem ThresholdCircuit.restrict_wireCount_le {n d : ℕ} (C : ThresholdCircuit n d)
    (I : Finset (Fin n)) (z : Cube n) :
    (C.restrict I z).wireCount ≤ C.wireCount :=
  C.subst_wireCount_le _

/-- Collapse the bottom height-`1` layer `bot : Fin m → LTFGate n` into depth `d` by replacing each
bottom gate `j : Fin m` with an `InputLit n` (`rep j`, e.g. a constant bit or single literal). -/
def collapseBottom {n d m : ℕ} (top : ThresholdCircuit (n + m) d)
    (rep : Fin m → InputLit n) : ThresholdCircuit n d :=
  top.subst (Fin.addCases (fun i => .pos i) rep)

/-- `collapseBottom` has exact gate count `top.gateCount`. -/
@[simp] theorem collapseBottom_gateCount {n d m : ℕ} (top : ThresholdCircuit (n + m) d)
    (rep : Fin m → InputLit n) :
    (collapseBottom top rep).gateCount = top.gateCount :=
  top.subst_gateCount _

/-- `collapseBottom` never increases wire count (`≤ top.wireCount`). -/
theorem collapseBottom_wireCount_le {n d m : ℕ} (top : ThresholdCircuit (n + m) d)
    (rep : Fin m → InputLit n) :
    (collapseBottom top rep).wireCount ≤ top.wireCount :=
  top.subst_wireCount_le _

/-- Evaluation formula for `collapseBottom top rep`. -/
theorem collapseBottom_eval {n d m : ℕ} (top : ThresholdCircuit (n + m) d)
    (rep : Fin m → InputLit n) (x : Cube n) :
    (collapseBottom top rep).eval x =
      top.eval (Fin.addCases x (fun j => (rep j).eval x)) := by
  rw [collapseBottom, top.subst_eval]
  congr 1
  funext w
  refine Fin.addCases (fun _ => by simp [InputLit.eval]) (fun _ => by simp) w

/-- Fractional distance between `(ThresholdCircuit.layer bot top).eval` and
`(collapseBottom top rep).eval` is bounded by the sum of gate replacement errors
`∑_j δ((bot j).eval, (rep j).eval)`. -/
theorem collapseBottom_fracDist_le {n d m : ℕ} (bot : Fin m → LTFGate n)
    (top : ThresholdCircuit (n + m) d) (rep : Fin m → InputLit n) :
    fracDist (ThresholdCircuit.layer bot top).eval (collapseBottom top rep).eval ≤
      ∑ j : Fin m, fracDist (bot j).eval (rep j).eval := by
  unfold fracDist
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun x _ => ?_)
  rw [collapseBottom_eval]
  change (if top.eval (Fin.addCases x (fun j => (bot j).eval x)) =
      top.eval (Fin.addCases x (fun j => (rep j).eval x)) then (0 : ℝ) else 1) ≤ _
  by_cases hEq : (fun j => (bot j).eval x) = (fun j => (rep j).eval x)
  · have hg : top.eval (Fin.addCases x (fun j => (bot j).eval x)) =
        top.eval (Fin.addCases x (fun j => (rep j).eval x)) := by rw [hEq]
    rw [ite_eq_left hg]
    exact Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)
  · obtain ⟨j, hj⟩ : ∃ j, (bot j).eval x ≠ (rep j).eval x := by
      by_contra hcon
      push Not at hcon
      exact hEq (funext hcon)
    calc (if top.eval (Fin.addCases x (fun j => (bot j).eval x)) =
            top.eval (Fin.addCases x (fun j => (rep j).eval x)) then (0 : ℝ) else 1)
        ≤ 1 := by split_ifs <;> norm_num
      _ = (if (bot j).eval x = (rep j).eval x then (0 : ℝ) else 1) := by rw [ite_eq_right hj]
      _ ≤ ∑ l : Fin m, (if (bot l).eval x = (rep l).eval x then (0 : ℝ) else 1) :=
          Finset.single_le_sum
            (f := fun l => if (bot l).eval x = (rep l).eval x then (0 : ℝ) else 1)
            (fun l _ => by split_ifs <;> norm_num) (Finset.mem_univ j)

/-- Every `ThresholdCircuit n d` with `gateCount = 0` computes a single `InputLit n`. -/
theorem ThresholdCircuit.exists_inputLit_of_gateCount_zero :
    ∀ {n d : ℕ} (C : ThresholdCircuit n d), C.gateCount = 0 →
      ∃ lit : InputLit n, ∀ x : Cube n, C.eval x = lit.eval x
  | n, 0, .base lit, _ => ⟨lit, fun _ => rfl⟩
  | n, d + 1, .layer (m := m) bot top, h0 => by
      change m + top.gateCount = 0 at h0
      have hm : m = 0 := by omega
      subst hm
      have htop0 : top.gateCount = 0 := by omega
      obtain ⟨lit', hlit'⟩ := top.exists_inputLit_of_gateCount_zero htop0
      let σ0 : Fin (n + 0) → InputLit n := fun w => .pos ⟨w.1, w.2⟩
      refine ⟨lit'.subst σ0, fun x => ?_⟩
      simp only [ThresholdCircuit.eval, hlit', InputLit.subst_eval]
      congr 1
      funext w
      let i : Fin n := ⟨w.1, w.2⟩
      have hw : Fin.castAdd 0 i = w := Fin.ext rfl
      have h1 : Fin.addCases x (fun j => (bot j).eval x) w = x i := by
        rw [← hw]
        exact Fin.addCases_left i
      have h2 : (σ0 w).eval x = x i := rfl
      rw [h1, h2]

/-! ## Section 4: Gate-Complexity Noise Sensitivity (`Theorem 3.1`) and Parity (`Corollary 3.3`) -/

/-- Base case `d = 1` of `Theorem 3.1`: every depth-`1` `ThresholdCircuit n 1` has noise
sensitivity at most `√(2 q)` for all `q ∈ [0, 1]`. -/
theorem thresholdCircuit_depth1_noiseSens_le {n : ℕ} (C : ThresholdCircuit n 1) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    noiseSens q C.eval ≤ Real.sqrt (2 * q) := by
  cases C with
  | layer bot top =>
      rename_i m
      cases top with
      | base lit =>
          cases lit with
          | const b =>
              have hfn : (ThresholdCircuit.layer bot (.base (.const b))).eval =
                  fun _ : Cube n => b := rfl
              rw [hfn]
              have hz : noiseSens q (fun _ : Cube n => b) = 0 := by simp [noiseSens]
              rw [hz]
              exact Real.sqrt_nonneg _
          | pos w =>
              refine Fin.addCases (fun i => ?_) (fun j => ?_) w
              · have hfn : (ThresholdCircuit.layer bot (.base (.pos (Fin.castAdd m i)))).eval =
                    (InputLit.pos i).eval := by
                  funext x
                  simp [ThresholdCircuit.eval, InputLit.eval]
                rw [hfn]
                exact (InputLit.pos i).noiseSens_le_sqrt_two_mul hq0 hq1
              · have hfn : (ThresholdCircuit.layer bot (.base (.pos (Fin.natAdd n j)))).eval =
                    fun x => xor ((bot j).eval x) false := by
                  funext x
                  simp [ThresholdCircuit.eval, InputLit.eval]
                rw [hfn]
                exact (bot j).noiseSens_le_sqrt_two_mul false hq0 hq1
          | neg w =>
              refine Fin.addCases (fun i => ?_) (fun j => ?_) w
              · have hfn : (ThresholdCircuit.layer bot (.base (.neg (Fin.castAdd m i)))).eval =
                    (InputLit.neg i).eval := by
                  funext x
                  simp [ThresholdCircuit.eval, InputLit.eval]
                rw [hfn]
                exact (InputLit.neg i).noiseSens_le_sqrt_two_mul hq0 hq1
              · have hfn : (ThresholdCircuit.layer bot (.base (.neg (Fin.natAdd n j)))).eval =
                    fun x => xor ((bot j).eval x) true := by
                  funext x
                  simp [ThresholdCircuit.eval, InputLit.eval]
                rw [hfn]
                exact (bot j).noiseSens_le_sqrt_two_mul true hq0 hq1

/-- **CSS '16 `Theorem 3.1` (`css16_theorem_3_1`):** for every depth `d ≥ 1`, every
`C : ThresholdCircuit n d` with at most `k` threshold gates (`C.gateCount ≤ k`), and all noise
parameters `p, q ∈ [0, 1]`,
`NS_{p^{d-1} q}(C) ≤ 2 k √p + √(2 q)`. -/
theorem css16_theorem_3_1 {n d k : ℕ} (hd : 1 ≤ d) (C : ThresholdCircuit n d)
    (hk : C.gateCount ≤ k) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    noiseSens (p ^ (d - 1) * q) C.eval ≤
      2 * (k : ℝ) * Real.sqrt p + Real.sqrt (2 * q) := by
  have hmain : ∀ {t : ℕ} {n' : ℕ} (C' : ThresholdCircuit n' (t + 1)),
      noiseSens (p ^ t * q) C'.eval ≤
        2 * (C'.gateCount : ℝ) * Real.sqrt p + Real.sqrt (2 * q) := by
    intro t
    induction t with
    | zero =>
        intro n' C'
        simp only [pow_zero, one_mul]
        have hbase := thresholdCircuit_depth1_noiseSens_le C' hq0 hq1
        have hnn : 0 ≤ 2 * (C'.gateCount : ℝ) * Real.sqrt p := by positivity
        linarith
    | succ t ih =>
        intro n' C'
        cases C' with
        | layer bot top =>
            rename_i m
            set r : ℝ := p ^ t * q
            have hr0 : 0 ≤ r := by positivity
            have hr1 : r ≤ 1 := by
              have hpt : p ^ t ≤ 1 := pow_le_one₀ hp0 hp1
              nlinarith
            have hpow : p ^ (t + 1) * q = p * r := by
              dsimp [r]
              ring
            rw [hpow, noiseSens_mul_eq_expect_restrict]
            have hpt_bound : ∀ (I : Finset (Fin n')) (z : Cube n'),
                noiseSens r (restrictSubcube (ThresholdCircuit.layer bot top).eval I z) ≤
                  (2 * (top.gateCount : ℝ) * Real.sqrt p + Real.sqrt (2 * q)) +
                    ∑ j : Fin m, 2 * fracDist (restrictSubcube (bot j).eval I z)
                      (fun _ => majBit (restrictSubcube (bot j).eval I z)) := by
              intro I z
              let bot' : Fin m → LTFGate I.card := fun j => (bot j).subst (subcubeSubst I z)
              let top' : ThresholdCircuit (I.card + m) (t + 1) :=
                top.subst (liftSubst (subcubeSubst I z) m)
              let rep : Fin m → InputLit I.card :=
                fun j => .const (majBit (bot' j).eval)
              let C_col : ThresholdCircuit I.card (t + 1) := collapseBottom top' rep
              have heval : restrictSubcube (ThresholdCircuit.layer bot top).eval I z =
                  (ThresholdCircuit.layer bot' top').eval := by
                rw [← (ThresholdCircuit.layer bot top).restrict_eval I z]
                rfl
              rw [heval]
              have hlip := noiseSens_le_add_two_fracDist hr0 hr1
                (ThresholdCircuit.layer bot' top').eval C_col.eval
              have hdist := collapseBottom_fracDist_le bot' top' rep
              have hih := ih C_col
              have hgc : C_col.gateCount = top.gateCount := by
                dsimp [C_col, top']
                rw [collapseBottom_gateCount, top.subst_gateCount]
              rw [hgc] at hih
              have hbot_eq : ∀ j : Fin m,
                  fracDist (bot' j).eval (rep j).eval =
                    fracDist (restrictSubcube (bot j).eval I z)
                      (fun _ => majBit (restrictSubcube (bot j).eval I z)) := by
                intro j
                have hb : (bot' j).eval = restrictSubcube (bot j).eval I z :=
                  (bot j).restrict_eval I z
                have hrep : (rep j).eval =
                    fun _ => majBit (restrictSubcube (bot j).eval I z) := by
                  funext _
                  dsimp [rep, InputLit.eval]
                  rw [hb]
                rw [hb, hrep]
              simp only [hbot_eq] at hdist
              have h2dist : 2 * ∑ j : Fin m,
                  fracDist (restrictSubcube (bot j).eval I z)
                    (fun _ => majBit (restrictSubcube (bot j).eval I z)) =
                  ∑ j : Fin m, 2 * fracDist (restrictSubcube (bot j).eval I z)
                    (fun _ => majBit (restrictSubcube (bot j).eval I z)) :=
                Finset.mul_sum _ _ _
              linarith
            calc expectRestrict p
                  (fun I z => noiseSens r
                    (restrictSubcube (ThresholdCircuit.layer bot top).eval I z))
                ≤ expectRestrict p (fun I z =>
                    (2 * (top.gateCount : ℝ) * Real.sqrt p + Real.sqrt (2 * q)) +
                      ∑ j : Fin m, 2 * fracDist (restrictSubcube (bot j).eval I z)
                        (fun _ => majBit (restrictSubcube (bot j).eval I z))) :=
                  expectRestrict_mono hp0 hp1 hpt_bound
              _ = (2 * (top.gateCount : ℝ) * Real.sqrt p + Real.sqrt (2 * q)) +
                    ∑ j : Fin m, expectRestrict p (fun I z =>
                      2 * fracDist (restrictSubcube (bot j).eval I z)
                        (fun _ => majBit (restrictSubcube (bot j).eval I z))) := by
                  rw [expectRestrict_add, expectRestrict_const, expectRestrict_finset_sum]
              _ ≤ (2 * (top.gateCount : ℝ) * Real.sqrt p + Real.sqrt (2 * q)) +
                    ∑ _j : Fin m, 2 * Real.sqrt p := by
                  refine add_le_add_right (Finset.sum_le_sum (fun j _ => ?_)) _
                  have hvar : expectRestrict p (fun I z =>
                      2 * fracDist (restrictSubcube (bot j).eval I z)
                        (fun _ => majBit (restrictSubcube (bot j).eval I z))) ≤
                      expectRestrict p (fun I z =>
                        boolVar (restrictSubcube (bot j).eval I z)) := by
                    refine expectRestrict_mono hp0 hp1 (fun I z => ?_)
                    have hm1 := (fracDist_majBit_le_half_boolVar
                      (restrictSubcube (bot j).eval I z)).1
                    linarith
                  have hp2 : expectRestrict p (fun I z =>
                      boolVar (restrictSubcube (bot j).eval I z)) =
                      2 * noiseSens (p / 2) (bot j).eval := by
                    have h := css16_prop_2_5_part1 (p / 2) (bot j).eval
                    have heq : 2 * (p / 2) = p := by ring
                    rw [heq] at h
                    linarith
                  have hperes := peres_halfspace_noise_sensitivity (bot j).isHalfspace
                    (ε := p / 2) (by linarith) (by linarith)
                  have h2p : 2 * (p / 2) = p := by ring
                  rw [h2p] at hperes
                  linarith
              _ = 2 * ((ThresholdCircuit.layer bot top).gateCount : ℝ) * Real.sqrt p +
                    Real.sqrt (2 * q) := by
                  simp only [ThresholdCircuit.gateCount, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add]
                  ring
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, d = t + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  simp only [Nat.add_sub_cancel]
  have h1 := hmain C
  have hle : (C.gateCount : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  nlinarith

/-- **CSS '16 `Corollary 3.3` (`css16_corollary_3_3`):** for every depth `d ≥ 2`, `n ≥ 2`,
`δ ≥ 0`, and `C : ThresholdCircuit n d` whose gate complexity satisfies
`(C.gateCount : ℝ) ≤ δ · n^{1 / (2(d - 1))}`,
`Corr(C, Par_n) ≤ 14 · δ^{1 - 1 / d}`. -/
theorem css16_corollary_3_3 {n d : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (C : ThresholdCircuit n d)
    (hk : (C.gateCount : ℝ) ≤ δ * (n : ℝ) ^ ((1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ)))) :
    boolCorr C.eval parityBool ≤ 14 * δ ^ (1 - (1 : ℝ) / (d : ℝ)) := by
  set α : ℝ := 1 - (1 : ℝ) / (d : ℝ)
  have hd_pos : (0 : ℝ) < d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    have : 1 ≤ d - 1 := by omega
    have : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hd1_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    have h1 : 1 ≤ d := by omega
    simpa using Nat.cast_sub (R := ℝ) h1
  have hα_eq : α = ((d - 1 : ℕ) : ℝ) / (d : ℝ) := by
    dsimp [α]
    rw [hd1_eq]
    field_simp
  have hα_pos : 0 < α := by
    rw [hα_eq]
    positivity
  by_cases hk0 : C.gateCount = 0
  · obtain ⟨lit, hlit⟩ := C.exists_inputLit_of_gateCount_zero hk0
    have heq : C.eval = lit.eval := funext hlit
    rw [heq]
    have hzero : boolCorr lit.eval parityBool = 0 := by
      cases lit with
      | const b => exact boolCorr_const_parity_eq_zero (by omega) b
      | pos i =>
          have hfn : (InputLit.pos i).eval = fun x : Cube n => xor (x i) false := by
            funext x; simp [InputLit.eval]
          rw [hfn]
          exact boolCorr_single_var_parity_eq_zero hn i false
      | neg i =>
          have hfn : (InputLit.neg i).eval = fun x : Cube n => xor (x i) true := by
            funext x; simp [InputLit.eval]
          rw [hfn]
          exact boolCorr_single_var_parity_eq_zero hn i true
    rw [hzero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg hδ0 α)
  · have hk1 : 1 ≤ C.gateCount := Nat.one_le_iff_ne_zero.mpr hk0
    have hk_pos : (1 : ℝ) ≤ (C.gateCount : ℝ) := by exact_mod_cast hk1
    have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hδ_pos : 0 < δ := by
      have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ))) :=
        Real.rpow_pos_of_pos hn_pos _
      by_contra hle
      have hδz : δ = 0 := le_antisymm (not_lt.mp hle) hδ0
      rw [hδz, zero_mul] at hk
      linarith
    by_cases hδ_gt1 : 1 < δ
    · have h1_le : (1 : ℝ) ≤ δ ^ α := Real.one_le_rpow hδ_gt1.le hα_pos.le
      have hc1 : boolCorr C.eval parityBool ≤ 1 := (boolCorr_mem_Icc _ _).2
      linarith
    · have hδ_le1 : δ ≤ 1 := not_lt.mp hδ_gt1
      set q : ℝ := δ ^ (2 * α)
      have hq_pos : 0 < q := Real.rpow_pos_of_pos hδ_pos _
      have hq_le1 : q ≤ 1 := Real.rpow_le_one hδ0 hδ_le1 (by positivity)
      have hnq_ge1 : 1 ≤ (n : ℝ) * q := by
        have hpow1 : (1 : ℝ) ≤
            (δ * (n : ℝ) ^ ((1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ)))) ^ (2 * α) :=
          Real.one_le_rpow (hk_pos.trans hk) (by positivity)
        rw [Real.mul_rpow hδ0 (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le] at hpow1
        have hexp_simp : ((1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ))) * (2 * α) = 1 / (d : ℝ) := by
          rw [hα_eq]
          field_simp
        rw [hexp_simp] at hpow1
        have hn_rpow_le : (n : ℝ) ^ (1 / (d : ℝ)) ≤ (n : ℝ) := by
          conv_rhs => rw [← Real.rpow_one (n : ℝ)]
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          rw [div_le_one hd_pos]
          linarith
        calc (1 : ℝ) ≤ q * (n : ℝ) ^ (1 / (d : ℝ)) := hpow1
          _ ≤ q * (n : ℝ) := mul_le_mul_of_nonneg_left hn_rpow_le hq_pos.le
          _ = (n : ℝ) * q := mul_comm _ _
      set p : ℝ := ((n : ℝ) * q) ^ (- (1 : ℝ) / ((d - 1 : ℕ) : ℝ))
      have hp_pos : 0 < p := Real.rpow_pos_of_pos (by positivity) _
      have hp_le1 : p ≤ 1 := by
        have hneg : - (1 : ℝ) / ((d - 1 : ℕ) : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by norm_num) hd1_pos.le
        exact Real.rpow_le_one_of_one_le_of_nonpos hnq_ge1 hneg
      have hpdq : p ^ (d - 1) * q = 1 / (n : ℝ) := by
        dsimp [p]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have hexp : (- (1 : ℝ) / ((d - 1 : ℕ) : ℝ)) * ((d - 1 : ℕ) : ℝ) = -1 := by
          field_simp
        rw [hexp, Real.rpow_neg_one]
        field_simp
      have hthm31 := css16_theorem_3_1 (by omega) C (le_refl _) hp_pos.le hp_le1 hq_pos.le hq_le1
      rw [hpdq] at hthm31
      have hsqrt_q : Real.sqrt (2 * q) = Real.sqrt 2 * δ ^ α := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow q]
        dsimp [q]
        rw [← Real.rpow_mul hδ0]
        have hexp : (2 * α) * (1 / 2 : ℝ) = α := by ring
        rw [hexp]
      have hkp : (C.gateCount : ℝ) * Real.sqrt p ≤ δ ^ α := by
        have hsp : Real.sqrt p =
            (n : ℝ) ^ (- (1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ))) *
              q ^ (- (1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ))) := by
          rw [Real.sqrt_eq_rpow]
          dsimp [p]
          rw [← Real.rpow_mul (by positivity)]
          have hexp : (- (1 : ℝ) / ((d - 1 : ℕ) : ℝ)) * (1 / 2 : ℝ) =
              - (1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ)) := by ring
          rw [hexp, Real.mul_rpow hn_pos.le hq_pos.le]
        calc (C.gateCount : ℝ) * Real.sqrt p
            ≤ (δ * (n : ℝ) ^ ((1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ)))) * Real.sqrt p :=
              mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _)
          _ = δ * ((n : ℝ) ^ ((1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ))) *
                (n : ℝ) ^ (- (1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ)))) *
                q ^ (- (1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ))) := by
              rw [hsp]
              ring
          _ = δ * q ^ (- (1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ))) := by
              rw [← Real.rpow_add hn_pos]
              have hz : (1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ)) +
                  (- (1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ))) = 0 := by ring
              rw [hz, Real.rpow_zero, mul_one]
          _ = δ ^ α := by
              dsimp [q]
              rw [← Real.rpow_mul hδ0]
              have hexp : (2 * α) * (- (1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ))) =
                  - (1 : ℝ) / (d : ℝ) := by
                rw [hα_eq]
                field_simp
              rw [hexp]
              calc δ * δ ^ (- (1 : ℝ) / (d : ℝ))
                  = δ ^ (1 : ℝ) * δ ^ (- (1 : ℝ) / (d : ℝ)) := by rw [Real.rpow_one]
                _ = δ ^ (1 + (- (1 : ℝ) / (d : ℝ))) := (Real.rpow_add hδ_pos _ _).symm
                _ = δ ^ α := by
                    dsimp [α]
                    ring_nf
      have hhalf : 1 / (n : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hn_ge2
      have hcorr := (css16_prop_2_5_part2 hn (le_refl _) hhalf C.eval).1
      have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_iff]
        constructor <;> norm_num
      have hda_nn : 0 ≤ δ ^ α := Real.rpow_nonneg hδ0 α
      rw [hsqrt_q] at hthm31
      nlinarith

end PNP.CSS16ThresholdNoiseCore

