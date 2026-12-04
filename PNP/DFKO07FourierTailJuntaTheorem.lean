/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.DFKO07LowDegreeJuntaApproxCore

/-!
# Flagship DFKO07 Fourier-Tail Junta Theorems & Sharpness Counterexamples

This module assembles the main theorems of Dinur, Friedgut, Kindler, and O'Donnell,
*On the Fourier tails of bounded functions over the discrete cube*, Israel J. Math.
160(1):389–412 (2007), `doi:10.1007/s11856-007-0068-9`, together with unconditional necessity
and tightness witnesses.

## Contents

1. **Bounded-function tail-to-junta approximation:**
   - `dfko07_bounded_tail_implies_junta_approx_add`: whenever `|f| ≤ 1` and
     `W^{>k}[f] < dfkoTailThreshold k δ`, the bounded `J`-junta `g_J = condExpect J f` with
     `|J| ≤ dfkoJuntaSize k δ` satisfies `‖f - g_J‖₂² < W^{>k}[f] + δ`.
   - `dfko07_bounded_tail_implies_junta_approx`: with `dfkoMainThreshold k δ` and
     `dfkoMainJuntaSize k δ` (independent of `n`), `W^{>k}[f] < dfkoMainThreshold k δ` yields
     `‖f - g_J‖₂² < δ`.
   - `dfko07_bounded_all_tail_junta_approx`: unconditional all-`ε` scaled approximation
     `‖f - g_J‖₂² ≤ max 1 (1 / dfkoTailThreshold k δ) · W^{>k}[f] + δ`.
2. **Contrapositive Fourier tail lower bound:**
   - `dfko07_far_from_juntas_tail_lower_bound`: every bounded `f` that is `δ`-far in `L²` from
     all `dfkoMainJuntaSize k δ`-juntas satisfies `W^{>k}[f] ≥ dfkoMainThreshold k δ > 0`.
   - `dfko07_deg1_far_from_juntas_exp_tail`: explicit degree-`1` exponential tail lower bound
     `72^{-(⌈256 / δ⌉ + 2)} ≤ W^{>1}[f]`.
3. **Boolean rounding & exact degree-`k` Boolean juntas:**
   - `dfko07_boolean_tail_to_boolean_junta`: rounding `condExpect J f` via `signRound` produces a
     `{±1}`-valued `J`-junta approximating Boolean `f` in Hamming distance (`≤ ‖f - g_J‖₂²`) and
     squared `L²` distance (`≤ 4 ‖f - g_J‖₂²`).
   - `dfko07_exact_degree_k_boolean_is_junta`: every `{±1}`-valued function with `W^{>k}[f] = 0`
     is an exact `k · 2^{k - 1}`-junta.
4. **Sharpness, necessity, and low-influence non-junta witnesses:**
   - **Unboundedness necessity (`normLinearSum`):** `L_n(x) = n^{-1/2} ∑_i sgn(x_i)` satisfies
     `‖L_n‖₂² = 1`, `W^{>1}[L_n] = 0`, `Inf_i(L_n) = 1 / n`, and `‖L_n - g‖₂² ≥ 1 - |J| / n` for
     every `J`-junta `g`, proving `|f| ≤ 1` is strictly indispensable (`dfko07_boundedness_necessary`).
   - **Degree-`k` tightness (`parityFn`, `parityPrefixFn`, `andBoolFn`):** exact Fourier tails,
     influences, and junta distance bounds for parity and Boolean `AND`.
   - **Low-influence non-junta tail witness (`tribesFn`):** disjoint `OR`-of-`AND` tribes of width
     `w` and `2^w` blocks have `Inf_i ≤ 2^{-(w - 1)}`, are `(1 / 12)`-far from all
     `2^{w - 1}`-juntas, and unconditionally exhibit positive degree-`> k` Fourier tail via
     `dfko07_far_from_juntas_tail_lower_bound`.
-/

set_option autoImplicit false

namespace PNP.DFKO07FourierTailJuntaTheorem

open Finset
open PNP.GKKRWHypercontractivityKKLCore
open PNP.DFKO07BoundedFourierTailCore
open PNP.DFKO07LowDegreeJuntaApproxCore

/-! ## Section 1: Flagship bounded-function & Boolean DFKO07 theorems -/

/-- Main dimension-free Fourier tail threshold `min (dfkoTailThreshold k (δ / 2)) (δ / 2)`. -/
noncomputable def dfkoMainThreshold (k : ℕ) (δ : ℝ) : ℝ :=
  min (dfkoTailThreshold k (δ / 2)) (δ / 2)

/-- Main dimension-free junta-size bound `dfkoJuntaSize k (δ / 2)`. -/
noncomputable def dfkoMainJuntaSize (k : ℕ) (δ : ℝ) : ℕ :=
  dfkoJuntaSize k (δ / 2)

/-- `dfkoMainThreshold k δ` is strictly positive for all `k ≥ 1` and `δ > 0`. -/
theorem dfkoMainThreshold_pos {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    0 < dfkoMainThreshold k δ :=
  lt_min (dfkoTailThreshold_pos hk (by linarith)) (by linarith)

/-- **Additive-tail DFKO07 junta approximation:**
for every `f : {0,1}^n → [-1, 1]`, `k ≥ 1`, and `δ > 0`, if `W^{>k}[f] < dfkoTailThreshold k δ`,
then there exists `J ⊆ Fin n` with `|J| ≤ dfkoJuntaSize k δ` such that `g_J = condExpect J f`
is a bounded `J`-junta with `W^{>k}[g_J] ≤ W^{>k}[f]` and `‖f - g_J‖₂² < W^{>k}[f] + δ`. -/
theorem dfko07_bounded_tail_implies_junta_approx_add {n k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (htail : fourierTail k f < dfkoTailThreshold k δ) :
    ∃ J : Finset (Fin n),
      J.card ≤ dfkoJuntaSize k δ ∧
      IsJunta J (condExpect J f) ∧
      (∀ x, |condExpect J f x| ≤ 1) ∧
      fourierTail k (condExpect J f) ≤ fourierTail k f ∧
      l2DistSq f (condExpect J f) < fourierTail k f + δ := by
  obtain ⟨hcard, hdic⟩ := dfko07_bounded_dichotomy hk hδ hf
  have hlow : l2DistSq (lowDeg k f) (condExpect (heavyCoords (lowDeg k f) (dfkoJuntaTau k δ))
      (lowDeg k f)) < δ := by
    rcases hdic with hlt | hge
    · exact hlt
    · exfalso; linarith
  refine ⟨heavyCoords (lowDeg k f) (dfkoJuntaTau k δ), hcard, isJunta_condExpect _ f,
    abs_condExpect_le_one _ hf, fourierTail_condExpect_le _ k f, ?_⟩
  have hdec := l2DistSq_condExpect_le_lowDeg_add_tail
    (heavyCoords (lowDeg k f) (dfkoJuntaTau k δ)) k f
  linarith

/-- **Flagship DFKO07 Theorem 1 (`dfko07_bounded_tail_implies_junta_approx`):**
for every `k ≥ 1` and `δ > 0`, there exist explicit dimension-free constants
`ε₀ = dfkoMainThreshold k δ > 0` and `J_max = dfkoMainJuntaSize k δ` (independent of `n`) such
that every bounded `f : {0,1}^n → [-1, 1]` with `W^{>k}[f] < ε₀` is strictly `δ`-close in `L²`
to a bounded `J`-junta `condExpect J f` with `|J| ≤ J_max`. -/
theorem dfko07_bounded_tail_implies_junta_approx {n k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (htail : fourierTail k f < dfkoMainThreshold k δ) :
    ∃ J : Finset (Fin n),
      J.card ≤ dfkoMainJuntaSize k δ ∧
      IsJunta J (condExpect J f) ∧
      (∀ x, |condExpect J f x| ≤ 1) ∧
      fourierTail k (condExpect J f) ≤ fourierTail k f ∧
      l2DistSq f (condExpect J f) < δ := by
  have ht1 : fourierTail k f < dfkoTailThreshold k (δ / 2) :=
    lt_of_lt_of_le htail (min_le_left _ _)
  have ht2 : fourierTail k f < δ / 2 :=
    lt_of_lt_of_le htail (min_le_right _ _)
  obtain ⟨J, hcard, hjunta, hbdd, hft, hdist⟩ :=
    dfko07_bounded_tail_implies_junta_approx_add hk (by linarith : 0 < δ / 2) hf ht1
  exact ⟨J, hcard, hjunta, hbdd, hft, by linarith⟩

/-- **Unconditional All-`ε` Scaled Junta Approximation:**
for EVERY bounded `f : {0,1}^n → [-1, 1]`, `k ≥ 1`, and `δ > 0` (without any smallness assumption
on `W^{>k}[f]`), there exists `J ⊆ Fin n` with `|J| ≤ dfkoJuntaSize k δ` such that
`‖f - condExpect J f‖₂² ≤ max 1 (1 / dfkoTailThreshold k δ) · W^{>k}[f] + δ`. -/
theorem dfko07_bounded_all_tail_junta_approx {n k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    ∃ J : Finset (Fin n),
      J.card ≤ dfkoJuntaSize k δ ∧
      l2DistSq f (condExpect J f) ≤
        max 1 (1 / dfkoTailThreshold k δ) * fourierTail k f + δ := by
  have hε_pos : 0 < dfkoTailThreshold k δ := dfkoTailThreshold_pos hk hδ
  by_cases hlt : fourierTail k f < dfkoTailThreshold k δ
  · obtain ⟨J, hcard, _, _, _, hdist⟩ := dfko07_bounded_tail_implies_junta_approx_add hk hδ hf hlt
    refine ⟨J, hcard, ?_⟩
    have h1 : 1 * fourierTail k f ≤ max 1 (1 / dfkoTailThreshold k δ) * fourierTail k f :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (fourierTail_nonneg k f)
    linarith
  · push Not at hlt
    refine ⟨∅, Nat.zero_le _, ?_⟩
    have hle1 : l2DistSq f (condExpect ∅ f) ≤ 1 := by
      have h1 : l2DistSq f (condExpect ∅ f) ≤ l2NormSq f := by
        rw [l2DistSq_condExpect, parseval]
        refine Finset.sum_le_sum (fun s _ => ?_)
        split_ifs
        · exact sq_nonneg _
        · exact le_refl _
      exact h1.trans (l2NormSq_le_one_of_abs_le_one hf)
    have hscaled : 1 ≤ (1 / dfkoTailThreshold k δ) * fourierTail k f := by
      rw [one_div_mul_eq_div, one_le_div hε_pos]
      exact hlt
    have hmax : (1 / dfkoTailThreshold k δ) * fourierTail k f ≤
        max 1 (1 / dfkoTailThreshold k δ) * fourierTail k f :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (fourierTail_nonneg k f)
    linarith

/-- **Flagship DFKO07 Theorem 2 (`dfko07_far_from_juntas_tail_lower_bound`):**
every bounded function `f : {0,1}^n → [-1, 1]` that is `δ`-far in `L²` from every
`dfkoMainJuntaSize k δ`-junta must place Fourier weight at least `dfkoMainThreshold k δ > 0`
strictly above degree `k`. -/
theorem dfko07_far_from_juntas_tail_lower_bound {n k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hfar : ∀ J : Finset (Fin n), J.card ≤ dfkoMainJuntaSize k δ →
      ∀ g : (Fin n → Bool) → ℝ, IsJunta J g → δ ≤ l2DistSq f g) :
    dfkoMainThreshold k δ ≤ fourierTail k f := by
  by_contra hlt
  push Not at hlt
  obtain ⟨J, hcard, hjunta, _, _, hdist⟩ := dfko07_bounded_tail_implies_junta_approx hk hδ hf hlt
  linarith [hfar J hcard (condExpect J f) hjunta]

/-- **Explicit Degree-`1` Exponential Tail Lower Bound:**
for every `0 < δ ≤ 1`, every bounded `f : {0,1}^n → [-1, 1]` that is `δ`-far from all
`dfkoMainJuntaSize 1 δ`-juntas satisfies `W^{>1}[f] ≥ 72^{-(⌈256 / δ⌉ + 2)}`. -/
theorem dfko07_deg1_far_from_juntas_exp_tail {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hfar : ∀ J : Finset (Fin n), J.card ≤ dfkoMainJuntaSize 1 δ →
      ∀ g : (Fin n → Bool) → ℝ, IsJunta J g → δ ≤ l2DistSq f g) :
    (1 / 72 : ℝ) ^ (Nat.ceil (256 / δ) + 2) ≤ fourierTail 1 f := by
  have hmain := dfko07_far_from_juntas_tail_lower_bound (k := 1) (le_refl 1) hδ hf hfar
  have hdeg1 := dfkoTailThreshold_deg_one_ge (δ := δ / 2) (by linarith)
  have h256 : 128 / (δ / 2) = 256 / δ := by ring
  rw [h256] at hdeg1
  have hle_half : (1 / 72 : ℝ) ^ (Nat.ceil (256 / δ) + 2) ≤ δ / 2 := by
    have hm_ge : (256 : ℝ) / δ ≤ (Nat.ceil (256 / δ) : ℝ) := Nat.le_ceil _
    have hm_pos : 1 ≤ Nat.ceil (256 / δ) := by
      have : (1 : ℝ) ≤ 256 / δ := by rw [one_le_div hδ]; linarith
      exact Nat.one_le_iff_ne_zero.mpr (fun h0 => by rw [h0] at hm_ge; simp at hm_ge; linarith)
    -- `72^(m + 2) ≥ 72 * m ≥ 72 * (256 / δ) ≥ 2 / δ`.
    have hpow_ge : (72 : ℝ) * (Nat.ceil (256 / δ) : ℝ) ≤ (72 : ℝ) ^ (Nat.ceil (256 / δ) + 2) := by
      have hlin : ∀ m : ℕ, (m : ℝ) ≤ (72 : ℝ) ^ m := by
        intro m
        induction m with
        | zero => norm_num
        | succ m ih =>
          push_cast
          rw [pow_succ]
          have h1 : (1 : ℝ) ≤ (72 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          linarith
      have h1 := hlin (Nat.ceil (256 / δ))
      rw [pow_add]
      have h72sq : (72 : ℝ) ^ 2 = 72 * 72 := by norm_num
      rw [h72sq]
      nlinarith
    have hinv : (1 / 72 : ℝ) ^ (Nat.ceil (256 / δ) + 2) =
        1 / (72 : ℝ) ^ (Nat.ceil (256 / δ) + 2) := by rw [one_div, inv_pow, one_div]
    rw [hinv, div_le_iff₀ (by positivity)]
    have hprod : 2 ≤ δ * (72 : ℝ) ^ (Nat.ceil (256 / δ) + 2) := by
      have hmul : 256 ≤ (Nat.ceil (256 / δ) : ℝ) * δ := (div_le_iff₀ hδ).mp hm_ge
      nlinarith
    linarith
  have hmin : (1 / 72 : ℝ) ^ (Nat.ceil (256 / δ) + 2) ≤ dfkoMainThreshold 1 δ :=
    le_min hdeg1 hle_half
  exact hmin.trans hmain

/-- Sign-rounding map `signRound y = +1` if `y ≥ 0` else `-1`. -/
noncomputable def signRound (y : ℝ) : ℝ :=
  if 0 ≤ y then 1 else -1

/-- `signRound` always outputs `±1`. -/
theorem signRound_bool (y : ℝ) : signRound y = 1 ∨ signRound y = -1 := by
  unfold signRound
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Pointwise rounding error bound for `{±1}`-valued targets:
`1_{signRound y ≠ b} ≤ (b - y)²` and `(b - signRound y)² = 4 · 1_{signRound y ≠ b} ≤ 4 (b - y)²`. -/
theorem signRound_pointwise_error {b y : ℝ} (hb : b = 1 ∨ b = -1) :
    (if signRound y ≠ b then (1 : ℝ) else 0) ≤ (b - y) ^ 2 ∧
      (b - signRound y) ^ 2 = 4 * (if signRound y ≠ b then (1 : ℝ) else 0) := by
  unfold signRound
  rcases hb with rfl | rfl <;> by_cases hy : 0 ≤ y
  · simp [hy]
    exact sq_nonneg _
  · simp only [hy, ↓reduceIte]
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    constructor
    · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hne))]
      nlinarith
    · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hne))]
      norm_num
  · simp only [hy, ↓reduceIte]
    have hne : (1 : ℝ) ≠ -1 := by norm_num
    constructor
    · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hne))]
      nlinarith
    · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hne))]
      norm_num
  · simp [hy]
    exact sq_nonneg _

/-- **Flagship DFKO07 Theorem 3 (`dfko07_boolean_tail_to_boolean_junta`):**
for every `{±1}`-valued function `f` with `W^{>k}[f] < dfkoMainThreshold k δ`, sign-rounding
`condExpect J f` yields a genuine `{±1}`-valued `J`-junta `h_J` with `|J| ≤ dfkoMainJuntaSize k δ`
approximating `f` within Hamming distance `< δ` and squared `L²` distance `< 4 δ`. -/
theorem dfko07_boolean_tail_to_boolean_junta {n k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    {f : (Fin n → Bool) → ℝ} (hbool : ∀ x, f x = 1 ∨ f x = -1)
    (htail : fourierTail k f < dfkoMainThreshold k δ) :
    ∃ (J : Finset (Fin n)) (h : (Fin n → Bool) → ℝ),
      J.card ≤ dfkoMainJuntaSize k δ ∧
      IsJunta J h ∧
      (∀ x, h x = 1 ∨ h x = -1) ∧
      prob (fun x => h x ≠ f x) ≤ l2DistSq f (condExpect J f) ∧
      l2DistSq f h = 4 * prob (fun x => h x ≠ f x) ∧
      prob (fun x => h x ≠ f x) < δ ∧
      l2DistSq f h < 4 * δ := by
  classical
  have hf : ∀ x, |f x| ≤ 1 := fun x => by
    rcases hbool x with hx | hx <;> norm_num [hx]
  obtain ⟨J, hcard, hjunta, _, _, hdist⟩ := dfko07_bounded_tail_implies_junta_approx hk hδ hf htail
  let h : (Fin n → Bool) → ℝ := fun x => signRound (condExpect J f x)
  have hh_junta : IsJunta J h := fun x y hxy => by
    simp only [h]
    rw [hjunta x y hxy]
  have hham : prob (fun x => h x ≠ f x) ≤ l2DistSq f (condExpect J f) := by
    rw [prob_eq_unifExpect_ite (fun x => h x ≠ f x)]
    unfold l2DistSq l2NormSq
    refine unifExpect_mono (fun x => ?_)
    exact (signRound_pointwise_error (y := condExpect J f x) (hbool x)).1
  have hl2_eq : l2DistSq f h = 4 * prob (fun x => h x ≠ f x) := by
    rw [prob_eq_unifExpect_ite (fun x => h x ≠ f x), ← unifExpect_mul_const]
    unfold l2DistSq l2NormSq
    congr 1
    funext x
    exact (signRound_pointwise_error (y := condExpect J f x) (hbool x)).2
  exact ⟨J, h, hcard, hh_junta, fun x => signRound_bool _, hham, hl2_eq,
    lt_of_le_of_lt hham hdist, by linarith⟩

/-- **Flagship DFKO07 Theorem 4 (`dfko07_exact_degree_k_boolean_is_junta`):**
every `{±1}`-valued function with vanishing degree-`> k` Fourier tail (`W^{>k}[f] = 0`) is an
exact `k · 2^{k - 1}`-junta. -/
theorem dfko07_exact_degree_k_boolean_is_junta {n k : ℕ} {f : (Fin n → Bool) → ℝ}
    (hbool : ∀ x, f x = 1 ∨ f x = -1) (htail : fourierTail k f = 0) :
    ∃ J : Finset (Fin n), J.card ≤ k * 2 ^ (k - 1) ∧ IsJunta J f := by
  have hdeg : HasDegreeLe k f := (fourierTail_eq_zero_iff_hasDegreeLe k f).mp htail
  exact ⟨relevantCoords f, nisan_szegedy_relevant_vars_le hbool hdeg, isJunta_relevantCoords f⟩

/-! ## Section 2: Unboundedness necessity witness (`normLinearSum`) -/

/-- Normalized linear sum `L_n(x) = n^{-1/2} ∑_{i=1}^n sgn(x_i)` witnessing that boundedness
`|f(x)| ≤ 1` in DFKO07 is strictly indispensable. -/
noncomputable def normLinearSum (n : ℕ) (x : Fin n → Bool) : ℝ :=
  (1 / Real.sqrt (n : ℝ)) * ∑ i : Fin n, sgn (x i)

/-- Exact Fourier coefficients of `normLinearSum n`. -/
theorem fourierHat_normLinearSum (n : ℕ) (s : Fin n → Bool) :
    fourierHat (normLinearSum n) s =
      if wt s = 1 then 1 / Real.sqrt (n : ℝ) else 0 := by
  have hlin : normLinearSum n = fun x =>
      ∑ t : Fin n → Bool, (if wt t = 1 then 1 / Real.sqrt (n : ℝ) else 0) * chi t x := by
    funext x
    unfold normLinearSum
    rw [Finset.mul_sum]
    have h1 : (∑ i : Fin n, 1 / Real.sqrt (n : ℝ) * sgn (x i)) =
        ∑ t ∈ Finset.univ.image (unitVec (n := n)), 1 / Real.sqrt (n : ℝ) * chi t x := by
      rw [Finset.sum_image (fun i _ j _ hij => unitVec_injective hij)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [chi_unitVec]
    rw [h1]
    have hrew : ∑ t : Fin n → Bool,
        (if wt t = 1 then 1 / Real.sqrt (n : ℝ) else 0) * chi t x =
        ∑ t : Fin n → Bool,
          if wt t = 1 then 1 / Real.sqrt (n : ℝ) * chi t x else 0 :=
      Finset.sum_congr rfl (fun t _ => by split_ifs <;> ring)
    rw [hrew, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩; exact wt_unitVec i
    · intro hwt; obtain ⟨i, rfl⟩ := eq_unitVec_of_wt_one hwt; exact ⟨i, rfl⟩
  rw [hlin, fourierHat_sum_chi]

/-- `normLinearSum n` has exact degree `1` (`W^{>1}[L_n] = 0`). -/
theorem fourierTail_one_normLinearSum (n : ℕ) : fourierTail 1 (normLinearSum n) = 0 := by
  unfold fourierTail
  refine Finset.sum_eq_zero (fun s _ => ?_)
  rw [fourierHat_normLinearSum]
  split_ifs <;> first | rfl | (exfalso; omega) | norm_num

/-- `normLinearSum n` has unit `L²` norm for all `n ≥ 1`. -/
theorem l2NormSq_normLinearSum {n : ℕ} (hn : 1 ≤ n) : l2NormSq (normLinearSum n) = 1 := by
  rw [parseval]
  simp_rw [fourierHat_normLinearSum]
  have hsq : ∑ s : Fin n → Bool, (if wt s = 1 then 1 / Real.sqrt (n : ℝ) else 0) ^ 2 =
      ∑ i : Fin n, (1 / Real.sqrt (n : ℝ)) ^ 2 := by
    have hrew : ∑ s : Fin n → Bool, (if wt s = 1 then 1 / Real.sqrt (n : ℝ) else 0) ^ 2 =
        ∑ s : Fin n → Bool, if wt s = 1 then (1 / Real.sqrt (n : ℝ)) ^ 2 else 0 :=
      Finset.sum_congr rfl (fun s _ => by split_ifs <;> simp)
    rw [hrew, ← Finset.sum_filter]
    have himg : Finset.univ.filter (fun s : Fin n → Bool => wt s = 1) =
        Finset.univ.image (unitVec (n := n)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hwt; obtain ⟨i, rfl⟩ := eq_unitVec_of_wt_one hwt; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩; exact wt_unitVec i
    rw [himg, Finset.sum_image (fun i _ j _ hij => unitVec_injective hij)]
  rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, one_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  field_simp

/-- Every coordinate of `normLinearSum n` has uniform influence `1 / n` for `n ≥ 1`. -/
theorem coordInf_normLinearSum {n : ℕ} (_hn : 1 ≤ n) (i : Fin n) :
    coordInf i (normLinearSum n) = 1 / (n : ℝ) := by
  have hdeg : HasDegreeLe 1 (normLinearSum n) :=
    (fourierTail_eq_zero_iff_hasDegreeLe 1 _).mp (fourierTail_one_normLinearSum n)
  rw [deg_one_coordInf_eq_sq hdeg i, fourierHat_normLinearSum, wt_unitVec]
  simp only [↓reduceIte, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Exact `L²` distance of `normLinearSum n` from `condExpect J` is `1 - |J| / n`. -/
theorem l2DistSq_normLinearSum_condExpect {n : ℕ} (hn : 1 ≤ n) (J : Finset (Fin n)) :
    l2DistSq (normLinearSum n) (condExpect J (normLinearSum n)) = 1 - (J.card : ℝ) / (n : ℝ) := by
  rw [l2DistSq_condExpect]
  simp_rw [fourierHat_normLinearSum]
  have hrew : ∑ s : Fin n → Bool,
      (if ∀ i, s i = true → i ∈ J then (0 : ℝ) else (if wt s = 1 then 1 / Real.sqrt (n : ℝ) else 0) ^ 2) =
      ∑ s ∈ (Finset.univ.filter (fun i : Fin n => i ∉ J)).image (unitVec (n := n)),
        (1 / Real.sqrt (n : ℝ)) ^ 2 := by
    have h1 : ∀ s : Fin n → Bool,
        (if ∀ i, s i = true → i ∈ J then (0 : ℝ)
          else (if wt s = 1 then 1 / Real.sqrt (n : ℝ) else 0) ^ 2) =
        if s ∈ (Finset.univ.filter (fun i : Fin n => i ∉ J)).image (unitVec (n := n)) then
          (1 / Real.sqrt (n : ℝ)) ^ 2
        else 0 := by
      intro s
      by_cases hmem : s ∈ (Finset.univ.filter (fun i : Fin n => i ∉ J)).image (unitVec (n := n))
      · rw [Finset.mem_image] at hmem
        obtain ⟨i, hi, rfl⟩ := hmem
        have hi' : i ∉ J := (Finset.mem_filter.mp hi).2
        have hnot_sub : ¬ ∀ j, unitVec i j = true → j ∈ J :=
          fun hall => hi' (hall i (by simp [unitVec]))
        have hmem' : unitVec i ∈ (Finset.univ.filter (fun j : Fin n => j ∉ J)).image
            (unitVec (n := n)) := Finset.mem_image.mpr ⟨i, hi, rfl⟩
        simp [hnot_sub, wt_unitVec, hmem']
      · simp only [hmem, ↓reduceIte]
        by_cases hsub : ∀ i, s i = true → i ∈ J
        · split_ifs
          rfl
        · by_cases hwt : wt s = 1
          · exfalso
            obtain ⟨i, rfl⟩ := eq_unitVec_of_wt_one hwt
            apply hmem
            rw [Finset.mem_image]
            refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, rfl⟩
            intro hiJ
            apply hsub
            intro j hj
            have hji : j = i := by simpa [unitVec] using hj
            rwa [hji]
          · simp [hsub, hwt]
    simp_rw [h1]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext s
    simp
  rw [hrew, Finset.sum_image (fun i _ j _ hij => unitVec_injective hij), Finset.sum_const,
    nsmul_eq_mul, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hcard : (Finset.univ.filter (fun i : Fin n => i ∉ J)).card = n - J.card := by
    have heq : Finset.univ.filter (fun i : Fin n => i ∉ J) = Jᶜ := by ext i; simp
    rw [heq, Finset.card_compl, Fintype.card_fin]
  rw [hcard]
  have hle : J.card ≤ n := by simpa using Finset.card_le_univ J
  rw [Nat.cast_sub hle]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  field_simp

/-- Every `J`-junta `g` has `L²` distance at least `1 - |J| / n` from `normLinearSum n`. -/
theorem l2DistSq_normLinearSum_junta_ge {n : ℕ} (hn : 1 ≤ n) {J : Finset (Fin n)}
    {g : (Fin n → Bool) → ℝ} (hg : IsJunta J g) :
    1 - (J.card : ℝ) / (n : ℝ) ≤ l2DistSq (normLinearSum n) g := by
  rw [← l2DistSq_normLinearSum_condExpect hn J]
  exact condExpect_best_junta hg (normLinearSum n)

/-- **Unboundedness Necessity Theorem (`dfko07_boundedness_necessary`):**
without the pointwise boundedness hypothesis `|f(x)| ≤ 1`, DFKO07 fails completely even at
degree `k = 1` and tail `W^{>1}[f] = 0`: for every junta bound `J_max` and every `δ < 1`, there
exists `n` and `f : {0,1}^n → ℝ` with `‖f‖₂² = 1` and `W^{>1}[f] = 0` that is `δ`-far from every
`J_max`-junta. -/
theorem dfko07_boundedness_necessary (J_max : ℕ) {δ : ℝ} (hδ : δ < 1) :
    ∃ (n : ℕ) (f : (Fin n → Bool) → ℝ),
      l2NormSq f = 1 ∧
      fourierTail 1 f = 0 ∧
      ∀ J : Finset (Fin n), J.card ≤ J_max →
        ∀ g : (Fin n → Bool) → ℝ, IsJunta J g → δ ≤ l2DistSq f g := by
  set n : ℕ := Nat.ceil ((J_max : ℝ) / (1 - δ)) + 1
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨n, normLinearSum n, l2NormSq_normLinearSum hn1, fourierTail_one_normLinearSum n,
    fun J hJ g hg => ?_⟩
  have h1 := l2DistSq_normLinearSum_junta_ge hn1 hg
  have hJ_le : (J.card : ℝ) ≤ (J_max : ℝ) := by exact_mod_cast hJ
  have hn_ge : (J_max : ℝ) / (1 - δ) ≤ (n : ℝ) := by
    have : (J_max : ℝ) / (1 - δ) ≤ (Nat.ceil ((J_max : ℝ) / (1 - δ)) : ℝ) := Nat.le_ceil _
    have : (Nat.ceil ((J_max : ℝ) / (1 - δ)) : ℝ) ≤ (n : ℝ) := by
      simp only [n]; push_cast; linarith
    linarith
  have hratio : (J.card : ℝ) / (n : ℝ) ≤ 1 - δ := by
    rw [div_le_iff₀ hn_pos]
    have hmul : (J_max : ℝ) ≤ (1 - δ) * (n : ℝ) := by
      have := (div_le_iff₀ (by linarith : 0 < 1 - δ)).mp hn_ge
      linarith
    linarith
  linarith

/-! ## Section 3: Degree-`k` exact tightness witnesses (`parityFn`, `parityPrefixFn`, `andBoolFn`) -/

/-- Full parity function `PARITY_n(x) = χ_{1^n}(x) = ∏_i sgn(x_i)`. -/
def parityFn (n : ℕ) (x : Fin n → Bool) : ℝ :=
  chi (fun _ => true) x

/-- `parityFn n` is `{±1}`-valued. -/
theorem parityFn_bool (n : ℕ) (x : Fin n → Bool) :
    parityFn n x = 1 ∨ parityFn n x = -1 := by
  have hsq : parityFn n x * parityFn n x = 1 := chi_mul_self (fun _ => true) x
  have hfac : (parityFn n x - 1) * (parityFn n x + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Exact Fourier coefficients of `parityFn n`. -/
theorem fourierHat_parityFn (n : ℕ) (s : Fin n → Bool) :
    fourierHat (parityFn n) s = if s = (fun _ => true) then 1 else 0 := by
  unfold parityFn
  rw [fourierHat_chi]
  by_cases hs : s = (fun _ => true)
  · simp [hs]
  · have hne : (fun _ : Fin n => true) ≠ s := Ne.symm hs
    simp [hs, hne]

/-- `parityFn n` has exact degree `n` (`W^{>n}[PARITY_n] = 0`). -/
theorem fourierTail_parityFn_ge {n k : ℕ} (hk : n ≤ k) :
    fourierTail k (parityFn n) = 0 := by
  unfold fourierTail
  refine Finset.sum_eq_zero (fun s _ => ?_)
  rw [fourierHat_parityFn]
  split_ifs with hlt heq
  · exfalso
    rw [heq] at hlt
    have hwt : wt (fun _ : Fin n => true) = n := by simp [wt]
    omega
  · norm_num
  · rfl

/-- For every `k < n`, `parityFn n` places 100% of its Fourier weight above degree `k`. -/
theorem fourierTail_parityFn_lt {n k : ℕ} (hk : k < n) :
    fourierTail k (parityFn n) = 1 := by
  unfold fourierTail
  simp_rw [fourierHat_parityFn]
  have hrew : ∀ s : Fin n → Bool,
      (if k < wt s then (if s = (fun _ => true) then (1 : ℝ) else 0) ^ 2 else 0) =
        if s = (fun _ => true) then 1 else 0 := by
    intro s
    split_ifs with hlt heq heq2
    · norm_num
    · norm_num
    · exfalso
      rw [heq2] at hlt
      have hwt : wt (fun _ : Fin n => true) = n := by simp [wt]
      omega
    · rfl
  simp_rw [hrew]
  simp

/-- Every coordinate of `parityFn n` has maximal influence `1`. -/
theorem coordInf_parityFn (n : ℕ) (i : Fin n) : coordInf i (parityFn n) = 1 := by
  rw [coordInf_eq_sum_fourierHat_sq]
  simp_rw [fourierHat_parityFn]
  have hrew : ∀ s : Fin n → Bool,
      (if s i = true then (if s = (fun _ => true) then (1 : ℝ) else 0) ^ 2 else 0) =
        if s = (fun _ => true) then 1 else 0 := by
    intro s
    split_ifs with hi heq heq2
    · norm_num
    · norm_num
    · exfalso; rw [heq2] at hi; exact hi rfl
    · rfl
  simp_rw [hrew]
  simp

/-- Any junta missing at least one coordinate has `L²` distance `≥ 1` from `parityFn n`. -/
theorem l2DistSq_parityFn_junta_ge {n : ℕ} {J : Finset (Fin n)} (hJ : J.card < n)
    {g : (Fin n → Bool) → ℝ} (hg : IsJunta J g) :
    1 ≤ l2DistSq (parityFn n) g := by
  have hbest := condExpect_best_junta hg (parityFn n)
  have hmiss : ∃ i : Fin n, i ∉ J := by
    by_contra hall
    push Not at hall
    have hcard : n ≤ J.card := by
      have : J = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [this, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i₀, hi₀⟩ := hmiss
  have hnot : ¬ (∀ i : Fin n, (fun _ : Fin n => true) i = true → i ∈ J) :=
    fun hall => hi₀ (hall i₀ rfl)
  have hdist : l2DistSq (parityFn n) (condExpect J (parityFn n)) = 1 := by
    rw [l2DistSq_condExpect]
    simp_rw [fourierHat_parityFn]
    have hrew : ∀ s : Fin n → Bool,
        (if ∀ i, s i = true → i ∈ J then (0 : ℝ)
          else (if s = (fun _ => true) then (1 : ℝ) else 0) ^ 2) =
          if s = (fun _ => true) then 1 else 0 := by
      intro s
      split_ifs with hsub heq heq2
      · exfalso; rw [heq] at hsub; exact hnot hsub
      · rfl
      · norm_num
      · norm_num
    simp_rw [hrew]
    simp
  linarith

/-- Parity on the first `k` coordinates (`k ≤ n`): exact degree-`k` witness requiring `k` variables. -/
def parityPrefixFn (n k : ℕ) (x : Fin n → Bool) : ℝ :=
  chi (fun i : Fin n => decide ((i : ℕ) < k)) x

/-- `parityPrefixFn n k` is `{±1}`-valued. -/
theorem parityPrefixFn_bool (n k : ℕ) (x : Fin n → Bool) :
    parityPrefixFn n k x = 1 ∨ parityPrefixFn n k x = -1 := by
  have hsq : parityPrefixFn n k x * parityPrefixFn n k x = 1 := chi_mul_self _ x
  have hfac : (parityPrefixFn n k x - 1) * (parityPrefixFn n k x + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- `parityPrefixFn n k` has exact degree `k` (`W^{>k} = 0`) and requires all `k` variables
when `k ≤ n`. -/
theorem parityPrefixFn_tightness {n k : ℕ} (hk : k ≤ n) :
    fourierTail k (parityPrefixFn n k) = 0 ∧
      ∀ J : Finset (Fin n), J.card < k →
        ∀ g : (Fin n → Bool) → ℝ, IsJunta J g → 1 ≤ l2DistSq (parityPrefixFn n k) g := by
  set s₀ : Fin n → Bool := fun i => decide ((i : ℕ) < k)
  have hwt : wt s₀ = k := by
    unfold wt
    have hfilt : ∑ i : Fin n, (if s₀ i then 1 else 0) =
        (Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)).card := by
      simp [s₀, Finset.sum_boole]
    rw [hfilt]
    have hbij : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)).card =
        (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun (i : Fin n) hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
        (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
    simpa using hbij
  have hhat : ∀ s, fourierHat (parityPrefixFn n k) s = if s = s₀ then 1 else 0 := by
    intro s
    change fourierHat (chi s₀) s = if s = s₀ then 1 else 0
    rw [fourierHat_chi]
    by_cases hs : s = s₀
    · simp [hs]
    · have hne : s₀ ≠ s := Ne.symm hs
      simp [hs, hne]
  constructor
  · unfold fourierTail
    refine Finset.sum_eq_zero (fun s _ => ?_)
    rw [hhat s]
    split_ifs with hlt heq
    · exfalso; rw [heq, hwt] at hlt; omega
    · norm_num
    · rfl
  · intro J hJ g hg
    have hbest := condExpect_best_junta hg (parityPrefixFn n k)
    have hmiss : ∃ i : Fin n, s₀ i = true ∧ i ∉ J := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ.filter (fun i : Fin n => (i : ℕ) < k) ⊆ J := by
        intro i hi
        exact hall i (by simp [s₀, (Finset.mem_filter.mp hi).2])
      have hcard_le := Finset.card_le_card hsub
      have hfilt_card : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)).card = k := by
        have : ∑ i : Fin n, (if s₀ i then 1 else 0) =
            (Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)).card := by
          simp [s₀, Finset.sum_boole]
        exact this.symm.trans hwt
      omega
    obtain ⟨i₀, hi₀s, hi₀J⟩ := hmiss
    have hnot : ¬ (∀ i, s₀ i = true → i ∈ J) := fun hall => hi₀J (hall i₀ hi₀s)
    have hdist : l2DistSq (parityPrefixFn n k) (condExpect J (parityPrefixFn n k)) = 1 := by
      rw [l2DistSq_condExpect]
      simp_rw [hhat]
      have hrew : ∀ s : Fin n → Bool,
          (if ∀ i, s i = true → i ∈ J then (0 : ℝ) else (if s = s₀ then (1 : ℝ) else 0) ^ 2) =
            if s = s₀ then 1 else 0 := by
        intro s
        split_ifs with hsub heq heq2
        · exfalso; rw [heq] at hsub; exact hnot hsub
        · rfl
        · norm_num
        · norm_num
      simp_rw [hrew]
      simp
    linarith

/-- Boolean `AND_n` in `{±1}` encoding: `-1` on the all-`true` input, `+1` elsewhere. -/
def andBoolFn (n : ℕ) (x : Fin n → Bool) : ℝ :=
  if ∀ i : Fin n, x i = true then -1 else 1

/-- `andBoolFn n` is `{±1}`-valued. -/
theorem andBoolFn_bool (n : ℕ) (x : Fin n → Bool) :
    andBoolFn n x = 1 ∨ andBoolFn n x = -1 := by
  unfold andBoolFn
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Exact top Fourier coefficient and degree-`> (n - 1)` tail of `andBoolFn n` for `n ≥ 1`. -/
theorem andBoolFn_top_tail {n : ℕ} (hn : 1 ≤ n) :
    fourierHat (andBoolFn n) (fun _ => true) = -2 * (-1 : ℝ) ^ n / (2 : ℝ) ^ n ∧
      4 / (4 : ℝ) ^ n ≤ fourierTail (n - 1) (andBoolFn n) := by
  have hhat : fourierHat (andBoolFn n) (fun _ => true) = -2 * (-1 : ℝ) ^ n / (2 : ℝ) ^ n := by
    have hdiff : andBoolFn n =
        fun x => 1 - (if x = (fun _ => true) then (2 : ℝ) else 0) := by
      funext x
      unfold andBoolFn
      by_cases hx : x = (fun _ => true)
      · subst hx; simp; norm_num
      · have hnot : ¬ ∀ i : Fin n, x i = true := fun hall => hx (funext hall)
        simp [hx, hnot]
    rw [hdiff, fourierHat_sub, fourierHat_const]
    have hne : (fun _ : Fin n => true) ≠ (fun _ : Fin n => false) := by
      intro heq
      have := congrFun heq ⟨0, by omega⟩
      exact Bool.noConfusion this
    simp only [hne, ↓reduceIte, zero_sub]
    unfold fourierHat unifExpect
    have hterm : ∀ x : Fin n → Bool,
        (if x = (fun _ => true) then (2 : ℝ) else 0) * chi (fun _ => true) x =
          if x = (fun _ => true) then 2 * (-1 : ℝ) ^ n else 0 := by
      intro x
      split_ifs with hx
      · rw [hx]
        unfold chi
        simp [Finset.prod_const]
      · ring
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  refine ⟨hhat, ?_⟩
  unfold fourierTail
  have hsingle : (if n - 1 < wt (fun _ : Fin n => true) then
      fourierHat (andBoolFn n) (fun _ => true) ^ 2 else 0) ≤
      ∑ s : Fin n → Bool, if n - 1 < wt s then fourierHat (andBoolFn n) s ^ 2 else 0 :=
    Finset.single_le_sum (f := fun s => if n - 1 < wt s then fourierHat (andBoolFn n) s ^ 2 else 0)
      (fun s _ => by split_ifs; exact sq_nonneg _; exact le_refl _)
      (Finset.mem_univ (fun _ => true))
  have hwt : wt (fun _ : Fin n => true) = n := by simp [wt]
  have hlt : n - 1 < wt (fun _ : Fin n => true) := by omega
  simp only [hlt, ↓reduceIte, hhat] at hsingle
  have hsq : (-2 * (-1 : ℝ) ^ n / (2 : ℝ) ^ n) ^ 2 = 4 / (4 : ℝ) ^ n := by
    rw [div_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
    have hneg1 : ((-1 : ℝ) ^ 2) ^ n = 1 := by norm_num
    have h2sq : ((2 : ℝ) ^ 2) ^ n = (4 : ℝ) ^ n := by norm_num
    rw [hneg1]
    have hden : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
    rw [hden]
    ring
  rwa [hsq] at hsingle

/-! ## Section 4: Low-influence non-junta witness (`tribesFn`) -/

/-- Disjoint `OR`-of-`AND` tribes function on `r` blocks of width `w`: outputs `-1` iff some
block is all-`true`, and `+1` otherwise. -/
def tribesFn (r w : ℕ) (x : Fin (r * w) → Bool) : ℝ :=
  if ∃ b : Fin r, ∀ j : Fin w, x (finProdFinEquiv (b, j)) = true then -1 else 1

/-- `tribesFn r w` is `{±1}`-valued. -/
theorem tribesFn_bool (r w : ℕ) (x : Fin (r * w) → Bool) :
    tribesFn r w x = 1 ∨ tribesFn r w x = -1 := by
  unfold tribesFn
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Bernoulli's inequality: `1 + m a ≤ (1 + a)^m` for `a ≥ -1`. -/
theorem bernoulli_real {a : ℝ} (ha : -1 ≤ a) : ∀ m : ℕ, 1 + (m : ℝ) * a ≤ (1 + a) ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [pow_succ]
    have h1a : 0 ≤ 1 + a := by linarith
    have hstep := mul_le_mul_of_nonneg_right ih h1a
    nlinarith [sq_nonneg a]

/-- Every coordinate of `tribesFn r w` (`w ≥ 1`) has exponentially small influence `≤ 2^{-(w - 1)}`. -/
theorem coordInf_tribesFn_le {r w : ℕ} (_hw : 1 ≤ w) (i : Fin (r * w)) :
    coordInf i (tribesFn r w) ≤ 1 / (2 : ℝ) ^ (w - 1) := by
  classical
  set bj := finProdFinEquiv.symm i
  set b₀ : Fin r := bj.1
  set j₀ : Fin w := bj.2
  have hi_eq : i = finProdFinEquiv (b₀, j₀) := (Equiv.apply_symm_apply _ i).symm
  -- If `coordDeriv i (tribesFn r w) x ≠ 0`, then every `j ≠ j₀` in block `b₀` must have `x = true`.
  let P : (Fin (r * w) → Bool) → Prop :=
    fun x => ∀ j : Fin w, j ≠ j₀ → x (finProdFinEquiv (b₀, j)) = true
  have hsq_le : ∀ x, coordDeriv i (tribesFn r w) x ^ 2 ≤ if P x then (1 : ℝ) else 0 := by
    intro x
    by_cases hPx : P x
    · simp only [hPx, ↓reduceIte]
      unfold coordDeriv
      rcases tribesFn_bool r w (Function.update x i false) with h1 | h1 <;>
        rcases tribesFn_bool r w (Function.update x i true) with h2 | h2 <;>
        norm_num [h1, h2]
    · simp only [hPx, ↓reduceIte]
      simp only [P] at hPx
      push Not at hPx
      obtain ⟨j₁, hj₁ne, hj₁f⟩ := hPx
      have hcoord_ne : finProdFinEquiv (b₀, j₁) ≠ i := by
        intro heq
        apply hj₁ne
        have := congrArg finProdFinEquiv.symm (heq.trans hi_eq)
        simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at this
        exact this.2
      have hEq : tribesFn r w (Function.update x i false) =
          tribesFn r w (Function.update x i true) := by
        unfold tribesFn
        have hiff : (∃ b : Fin r, ∀ j : Fin w,
            Function.update x i false (finProdFinEquiv (b, j)) = true) ↔
            (∃ b : Fin r, ∀ j : Fin w,
            Function.update x i true (finProdFinEquiv (b, j)) = true) := by
          constructor <;> rintro ⟨b, hb⟩ <;> refine ⟨b, fun j => ?_⟩
          · by_cases hbb : b = b₀
            · subst hbb
              exfalso
              have h1 := hb j₁
              rw [Function.update_of_ne hcoord_ne] at h1
              exact hj₁f h1
            · have hne : finProdFinEquiv (b, j) ≠ i := by
                intro heq
                apply hbb
                have := congrArg finProdFinEquiv.symm (heq.trans hi_eq)
                simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at this
                exact this.1
              have h1 := hb j
              rwa [Function.update_of_ne hne] at h1 ⊢
          · by_cases hbb : b = b₀
            · subst hbb
              exfalso
              have h1 := hb j₁
              rw [Function.update_of_ne hcoord_ne] at h1
              exact hj₁f h1
            · have hne : finProdFinEquiv (b, j) ≠ i := by
                intro heq
                apply hbb
                have := congrArg finProdFinEquiv.symm (heq.trans hi_eq)
                simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at this
                exact this.1
              have h1 := hb j
              rwa [Function.update_of_ne hne] at h1 ⊢
        simp [hiff]
      unfold coordDeriv
      rw [hEq]
      norm_num
  -- Compute `prob P = 1 / 2^(w - 1)` by splitting off the `w - 1` coordinates `{(b₀, j) | j ≠ j₀}`.
  let S : Finset (Fin (r * w)) :=
    (Finset.univ.erase j₀).image (fun j => finProdFinEquiv (b₀, j))
  have hScard : S.card = w - 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have := congrArg finProdFinEquiv.symm hab
      simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at this
      exact this.2
  have hprobP : prob P = 1 / (2 : ℝ) ^ (w - 1) := by
    let e := subsetSplitEquiv S
    rw [prob_eq_unifExpect_ite P, unifExpect_split e]
    have hP_iff : ∀ y : Fin S.card → Bool, ∀ z : Fin Sᶜ.card → Bool,
        P (mergeVec e y z) ↔ y = (fun _ => true) := by
      intro y z
      constructor
      · intro hPy
        funext a
        have hmem := subsetSplitEquiv_inl_mem S a
        rw [Finset.mem_image] at hmem
        obtain ⟨j, hj, hjeq⟩ := hmem
        have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        have := hPy j hjne
        rwa [hjeq, mergeVec_inl] at this
      · intro hy j hjne
        have hmem : finProdFinEquiv (b₀, j) ∈ S :=
          Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j⟩, rfl⟩
        cases hs : e.symm (finProdFinEquiv (b₀, j)) with
        | inl a =>
          simp only [mergeVec, hs, Sum.elim_inl, hy]
        | inr b =>
          exfalso
          have heq : e (Sum.inr b) = finProdFinEquiv (b₀, j) := by
            simpa [hs] using e.apply_symm_apply (finProdFinEquiv (b₀, j))
          exact subsetSplitEquiv_inr_not_mem S b (heq.symm ▸ hmem)
    have hinner : ∀ y : Fin S.card → Bool,
        unifExpect (fun z : Fin Sᶜ.card → Bool => if P (mergeVec e y z) then (1 : ℝ) else 0) =
          if y = (fun _ => true) then 1 else 0 := by
      intro y
      have hconst : (fun z : Fin Sᶜ.card → Bool => if P (mergeVec e y z) then (1 : ℝ) else 0) =
          fun _ => if y = (fun _ => true) then (1 : ℝ) else 0 := by
        funext z
        simp [hP_iff y z]
      rw [hconst, unifExpect_const]
    simp_rw [hinner]
    unfold unifExpect
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hScard]
  calc coordInf i (tribesFn r w)
      = unifExpect (fun x => coordDeriv i (tribesFn r w) x ^ 2) := rfl
    _ ≤ unifExpect (fun x => if P x then (1 : ℝ) else 0) := unifExpect_mono hsq_le
    _ = prob P := (prob_eq_unifExpect_ite P).symm
    _ = 1 / (2 : ℝ) ^ (w - 1) := hprobP

/-- Probability that no block in a subset `B ⊆ Fin r` of disjoint width-`w` blocks is all-`true`
equals `(1 - 2^{-w})^{|B|}`. -/
theorem prob_no_tribes_block_true {r w : ℕ} (B : Finset (Fin r)) :
    prob (fun x : Fin (r * w) → Bool =>
      ∀ b ∈ B, ¬ ∀ j : Fin w, x (finProdFinEquiv (b, j)) = true) =
      (1 - 1 / (2 : ℝ) ^ w) ^ B.card := by
  classical
  let col : Fin (r * w) → Fin r := fun i => (finProdFinEquiv.symm i).1
  let F : Fin r → (Fin (r * w) → Bool) → ℝ := fun b x =>
    if ¬ ∀ j : Fin w, x (finProdFinEquiv (b, j)) = true then 1 else 0
  have hF_junta : ∀ b : Fin r,
      IsJunta (Finset.univ.filter (fun i => col i = b)) (F b) := by
    intro b x y hxy
    simp only [F]
    have hiff : (∀ j : Fin w, x (finProdFinEquiv (b, j)) = true) ↔
        (∀ j : Fin w, y (finProdFinEquiv (b, j)) = true) := by
      refine forall_congr' (fun j => ?_)
      have hmem : finProdFinEquiv (b, j) ∈ Finset.univ.filter (fun i => col i = b) := by
        simp only [col, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      rw [hxy _ hmem]
    simp [hiff]
  have hprod_eq : prob (fun x : Fin (r * w) → Bool =>
      ∀ b ∈ B, ¬ ∀ j : Fin w, x (finProdFinEquiv (b, j)) = true) =
      unifExpect (fun x => ∏ b ∈ B, F b x) := by
    rw [prob_eq_unifExpect_ite]
    congr 1
    funext x
    split_ifs with hall
    · symm
      exact Finset.prod_eq_one (fun b hb => by simp [F, hall b hb])
    · push Not at hall
      obtain ⟨b₀, hb₀, htrue⟩ := hall
      symm
      exact Finset.prod_eq_zero hb₀ (by simp [F, htrue])
  rw [hprod_eq, unifExpect_prod_of_coloring col F hF_junta B]
  have hsingle : ∀ b : Fin r, unifExpect (F b) = 1 - 1 / (2 : ℝ) ^ w := by
    intro b
    let Sb : Finset (Fin (r * w)) := Finset.univ.image (fun j : Fin w => finProdFinEquiv (b, j))
    have hSb_card : Sb.card = w := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a c hac
        have := congrArg finProdFinEquiv.symm hac
        simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at this
        exact this.2
    let e := subsetSplitEquiv Sb
    rw [unifExpect_split e]
    have hiff : ∀ y : Fin Sb.card → Bool, ∀ z : Fin Sbᶜ.card → Bool,
        (∀ j : Fin w, mergeVec e y z (finProdFinEquiv (b, j)) = true) ↔ y = (fun _ => true) := by
      intro y z
      constructor
      · intro hall
        funext a
        have hmem := subsetSplitEquiv_inl_mem Sb a
        rw [Finset.mem_image] at hmem
        obtain ⟨j, _, hjeq⟩ := hmem
        have := hall j
        rwa [hjeq, mergeVec_inl] at this
      · intro hy j
        have hmem : finProdFinEquiv (b, j) ∈ Sb := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        cases hs : e.symm (finProdFinEquiv (b, j)) with
        | inl a => simp only [mergeVec, hs, Sum.elim_inl, hy]
        | inr c =>
          exfalso
          have heq : e (Sum.inr c) = finProdFinEquiv (b, j) := by
            simpa [hs] using e.apply_symm_apply (finProdFinEquiv (b, j))
          exact subsetSplitEquiv_inr_not_mem Sb c (heq.symm ▸ hmem)
    have hinner : ∀ y : Fin Sb.card → Bool,
        unifExpect (fun z : Fin Sbᶜ.card → Bool => F b (mergeVec e y z)) =
          1 - if y = (fun _ => true) then (1 : ℝ) else 0 := by
      intro y
      have hconst : (fun z : Fin Sbᶜ.card → Bool => F b (mergeVec e y z)) =
          fun _ => 1 - if y = (fun _ => true) then (1 : ℝ) else 0 := by
        funext z
        simp only [F, hiff y z]
        split_ifs <;> norm_num
      rw [hconst, unifExpect_const]
    simp_rw [hinner]
    rw [unifExpect_sub, unifExpect_const]
    unfold unifExpect
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hSb_card]
  simp_rw [hsingle]
  rw [Finset.prod_const]

/-- **Balanced Tribes Non-Junta Distance Lower Bound:**
for width `w ≥ 1` and `r = 2^w` blocks, `tribesFn (2^w) w` has squared `L²` distance at least
`1 / 12` from EVERY `J`-junta with `|J| ≤ 2^{w - 1}`. -/
theorem tribesFn_far_from_juntas {w : ℕ} (hw : 1 ≤ w) {J : Finset (Fin (2 ^ w * w))}
    (hJ : J.card ≤ 2 ^ (w - 1)) {g : (Fin (2 ^ w * w) → Bool) → ℝ} (hg : IsJunta J g) :
    (1 / 12 : ℝ) ≤ l2DistSq (tribesFn (2 ^ w) w) g := by
  classical
  let r := 2 ^ w
  let touched : Finset (Fin r) := J.image (fun i => (finProdFinEquiv.symm i).1)
  let U : Finset (Fin r) := touchedᶜ
  have htouched_le : touched.card ≤ 2 ^ (w - 1) :=
    (Finset.card_image_le).trans hJ
  have hU_ge : 2 ^ (w - 1) ≤ U.card := by
    have hc : U.card = r - touched.card := by
      simp only [U, Finset.card_compl, Fintype.card_fin]
    have hr : r = 2 ^ (w - 1) + 2 ^ (w - 1) := by
      have hw1 : w = (w - 1) + 1 := by omega
      change 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1)
      conv_lhs => rw [hw1, pow_succ]
      ring
    omega
  -- Split coordinates into `A = coords of blocks in U` and `Aᶜ = coords of blocks in touched`.
  let A : Finset (Fin (r * w)) :=
    Finset.univ.filter (fun i => (finProdFinEquiv.symm i).1 ∈ U)
  have hJ_sub_compl : ∀ i ∈ J, i ∉ A := by
    intro i hi hmem
    have hU : (finProdFinEquiv.symm i).1 ∈ U := (Finset.mem_filter.mp hmem).2
    have hT : (finProdFinEquiv.symm i).1 ∈ touched :=
      Finset.mem_image.mpr ⟨i, hi, rfl⟩
    exact (Finset.mem_compl.mp hU) hT
  -- Event `E_T`: no block in `touched` is all-`true`. Event `E_U`: no block in `U` is all-`true`.
  let ET : (Fin (r * w) → Bool) → Prop :=
    fun x => ∀ b ∈ touched, ¬ ∀ j : Fin w, x (finProdFinEquiv (b, j)) = true
  let EU : (Fin (r * w) → Bool) → Prop :=
    fun x => ∀ b ∈ U, ¬ ∀ j : Fin w, x (finProdFinEquiv (b, j)) = true
  have h2w_pos : (0 : ℝ) < (2 : ℝ) ^ w := two_pow_pos w
  have h2w_double : (2 : ℝ) ^ w = 2 * (2 : ℝ) ^ (w - 1) := by
    have hw1 : w = (w - 1) + 1 := by omega
    conv_lhs => rw [hw1, pow_succ]
    ring
  have h1sub_nonneg : 0 ≤ 1 - 1 / (2 : ℝ) ^ w := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ w := one_le_pow₀ (by norm_num)
    have : 1 / (2 : ℝ) ^ w ≤ 1 := div_le_one_of_le₀ this (le_of_lt h2w_pos)
    linarith
  have h1sub_le1 : 1 - 1 / (2 : ℝ) ^ w ≤ 1 := by
    linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ w by positivity]
  have hmul_half : ((2 ^ (w - 1) : ℕ) : ℝ) * (1 / (2 : ℝ) ^ w) = 1 / 2 := by
    push_cast
    rw [h2w_double]
    have hne : (2 : ℝ) ^ (w - 1) ≠ 0 := ne_of_gt (two_pow_pos (w - 1))
    field_simp
  have hhalf_pow : (1 / 2 : ℝ) ≤ (1 - 1 / (2 : ℝ) ^ w) ^ (2 ^ (w - 1)) := by
    have hb := bernoulli_real (a := -(1 / (2 : ℝ) ^ w)) (by linarith) (2 ^ (w - 1))
    have hrew : 1 + -(1 / (2 : ℝ) ^ w) = 1 - 1 / (2 : ℝ) ^ w := by ring
    rw [hrew] at hb
    linarith
  have hpow_r_ge : (1 / 4 : ℝ) ≤ (1 - 1 / (2 : ℝ) ^ w) ^ r := by
    have hr : r = 2 ^ (w - 1) + 2 ^ (w - 1) := by
      have hw1 : w = (w - 1) + 1 := by omega
      change 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1)
      conv_lhs => rw [hw1, pow_succ]
      ring
    rw [hr, pow_add]
    nlinarith
  have hpow_T_ge : (1 / 4 : ℝ) ≤ (1 - 1 / (2 : ℝ) ^ w) ^ touched.card := by
    have htle : touched.card ≤ r := by simpa [r] using Finset.card_le_univ touched
    exact hpow_r_ge.trans (pow_le_pow_of_le_one h1sub_nonneg h1sub_le1 htle)
  have hpow_U_ge : (1 / 4 : ℝ) ≤ (1 - 1 / (2 : ℝ) ^ w) ^ U.card := by
    have hule : U.card ≤ r := by simpa [r] using Finset.card_le_univ U
    exact hpow_r_ge.trans (pow_le_pow_of_le_one h1sub_nonneg h1sub_le1 hule)
  have hpow_U_le : (1 - 1 / (2 : ℝ) ^ w) ^ U.card ≤ 2 / 3 := by
    have hstep1 : (1 - 1 / (2 : ℝ) ^ w) ^ U.card ≤ (1 - 1 / (2 : ℝ) ^ w) ^ (2 ^ (w - 1)) :=
      pow_le_pow_of_le_one h1sub_nonneg h1sub_le1 hU_ge
    have hstep2 : (1 - 1 / (2 : ℝ) ^ w) * (1 + 1 / (2 : ℝ) ^ w) ≤ 1 := by
      have : (1 - 1 / (2 : ℝ) ^ w) * (1 + 1 / (2 : ℝ) ^ w) = 1 - (1 / (2 : ℝ) ^ w) ^ 2 := by ring
      nlinarith [sq_nonneg (1 / (2 : ℝ) ^ w)]
    have hstep3 : ((1 - 1 / (2 : ℝ) ^ w) * (1 + 1 / (2 : ℝ) ^ w)) ^ (2 ^ (w - 1)) ≤ 1 :=
      pow_le_one₀ (by positivity) hstep2
    rw [mul_pow] at hstep3
    have hb := bernoulli_real (a := 1 / (2 : ℝ) ^ w)
      (by linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ w by positivity]) (2 ^ (w - 1))
    have h32 : (3 / 2 : ℝ) ≤ (1 + 1 / (2 : ℝ) ^ w) ^ (2 ^ (w - 1)) := by linarith
    have hle23 : (1 - 1 / (2 : ℝ) ^ w) ^ (2 ^ (w - 1)) ≤ 2 / 3 := by
      nlinarith [pow_nonneg h1sub_nonneg (2 ^ (w - 1))]
    exact hstep1.trans hle23
  -- Now split `l2DistSq (tribesFn r w) g` along `e := subsetSplitEquiv Aᶜ`.
  let e := subsetSplitEquiv Aᶜ
  unfold l2DistSq l2NormSq
  rw [unifExpect_split e]
  have hET_junta : IsJunta Aᶜ (fun x => if ET x then (1 : ℝ) else 0) := by
    intro x₁ x₂ hxy
    have hiff : ET x₁ ↔ ET x₂ := by
      refine forall₂_congr (fun b hb => not_congr (forall_congr' (fun j => ?_)))
      have hmem : finProdFinEquiv (b, j) ∈ Aᶜ := by
        simp only [Finset.mem_compl, A, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.symm_apply_apply, U]
        simp [hb]
      rw [hxy _ hmem]
    simp [hiff]
  have hEU_junta : IsJunta A (fun x => if EU x then (1 : ℝ) else 0) := by
    intro x₁ x₂ hxy
    have hiff : EU x₁ ↔ EU x₂ := by
      refine forall₂_congr (fun b hb => not_congr (forall_congr' (fun j => ?_)))
      have hmem : finProdFinEquiv (b, j) ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        exact hb
      rw [hxy _ hmem]
    simp [hiff]
  have hg_compl : IsJunta Aᶜ g := fun x₁ x₂ hxy =>
    hg x₁ x₂ (fun i hi => hxy i (Finset.mem_compl.mpr (hJ_sub_compl i hi)))
  -- Fiberwise: `EU (mergeVec e y z)` is independent of `y`, so `𝔼_z[1_{EU}] = prob EU`.
  have hEU_indep : ∀ y z, EU (mergeVec e y z) ↔ EU (mergeVec e (fun _ => false) z) := by
    intro y z
    have h := hEU_junta (mergeVec e y z) (mergeVec e (fun _ => false) z) (fun i hi => by
      cases hs : e.symm i with
      | inr b => simp [mergeVec, hs]
      | inl a =>
        exfalso
        have hi' : e (Sum.inl a) = i := by simpa [hs] using e.apply_symm_apply i
        have hmem : i ∈ Aᶜ := hi' ▸ subsetSplitEquiv_inl_mem Aᶜ a
        exact (Finset.mem_compl.mp hmem) hi)
    by_cases h1 : EU (mergeVec e y z) <;> by_cases h2 : EU (mergeVec e (fun _ => false) z) <;>
      simp [h1, h2] at h ⊢
  have hET_indep : ∀ y z, ET (mergeVec e y z) ↔ ET (mergeVec e y (fun _ => false)) := by
    intro y z
    have h := hET_junta (mergeVec e y z) (mergeVec e y (fun _ => false)) (fun i hi => by
      cases hs : e.symm i with
      | inl a => simp [mergeVec, hs]
      | inr b =>
        exfalso
        have hi' : e (Sum.inr b) = i := by simpa [hs] using e.apply_symm_apply i
        exact subsetSplitEquiv_inr_not_mem Aᶜ b (hi'.symm ▸ hi))
    by_cases h1 : ET (mergeVec e y z) <;> by_cases h2 : ET (mergeVec e y (fun _ => false)) <;>
      simp [h1, h2] at h ⊢
  have hg_indep : ∀ y z, g (mergeVec e y z) = g (mergeVec e y (fun _ => false)) := by
    intro y z
    refine hg_compl _ _ (fun i hi => ?_)
    cases hs : e.symm i with
    | inl a => simp [mergeVec, hs]
    | inr b =>
      exfalso
      have hi' : e (Sum.inr b) = i := by simpa [hs] using e.apply_symm_apply i
      exact subsetSplitEquiv_inr_not_mem Aᶜ b (hi'.symm ▸ hi)
  have hprob_EU : unifExpect (fun z : Fin (Aᶜ)ᶜ.card → Bool =>
      if EU (mergeVec e (fun _ => false) z) then (1 : ℝ) else 0) =
      (1 - 1 / (2 : ℝ) ^ w) ^ U.card := by
    have h := prob_no_tribes_block_true (r := r) (w := w) U
    rw [prob_eq_unifExpect_ite, unifExpect_split e] at h
    have heq : (fun y : Fin Aᶜ.card → Bool => unifExpect (fun z =>
        if EU (mergeVec e y z) then (1 : ℝ) else 0)) =
        fun _ => unifExpect (fun z => if EU (mergeVec e (fun _ => false) z) then (1 : ℝ) else 0) := by
      funext y; congr 1; funext z; simp [hEU_indep y z]
    rw [heq, unifExpect_const] at h
    exact h
  have hprob_ET : unifExpect (fun y : Fin Aᶜ.card → Bool =>
      if ET (mergeVec e y (fun _ => false)) then (1 : ℝ) else 0) =
      (1 - 1 / (2 : ℝ) ^ w) ^ touched.card := by
    have h := prob_no_tribes_block_true (r := r) (w := w) touched
    rw [prob_eq_unifExpect_ite, unifExpect_split e] at h
    have heq : (fun y : Fin Aᶜ.card → Bool => unifExpect (fun z =>
        if ET (mergeVec e y z) then (1 : ℝ) else 0)) =
        fun y => if ET (mergeVec e y (fun _ => false)) then (1 : ℝ) else 0 := by
      funext y
      have hconst : (fun z => if ET (mergeVec e y z) then (1 : ℝ) else 0) =
          fun _ => if ET (mergeVec e y (fun _ => false)) then (1 : ℝ) else 0 := by
        funext z; simp [hET_indep y z]
      rw [hconst, unifExpect_const]
    rw [heq] at h
    exact h
  -- For any `y` where `ET` holds, the `z`-expectation is at least `1 / 3`.
  have hfiber_lb : ∀ y : Fin Aᶜ.card → Bool,
      (if ET (mergeVec e y (fun _ => false)) then (1 / 3 : ℝ) else 0) ≤
        unifExpect (fun z => (tribesFn r w (mergeVec e y z) - g (mergeVec e y z)) ^ 2) := by
    intro y
    split_ifs with hETy
    · set c : ℝ := g (mergeVec e y (fun _ => false))
      set pU : ℝ := (1 - 1 / (2 : ℝ) ^ w) ^ U.card
      have hpt : ∀ z : Fin (Aᶜ)ᶜ.card → Bool,
          (tribesFn r w (mergeVec e y z) - g (mergeVec e y z)) ^ 2 =
            (1 - c) ^ 2 * (if EU (mergeVec e (fun _ => false) z) then (1 : ℝ) else 0) +
            (-1 - c) ^ 2 * (1 - if EU (mergeVec e (fun _ => false) z) then (1 : ℝ) else 0) := by
        intro z
        rw [hg_indep y z]
        have hETz : ET (mergeVec e y z) := (hET_indep y z).mpr hETy
        have htri : tribesFn r w (mergeVec e y z) =
            if EU (mergeVec e (fun _ => false) z) then 1 else -1 := by
          unfold tribesFn
          by_cases hEU0 : EU (mergeVec e (fun _ => false) z)
          · have hEUz : EU (mergeVec e y z) := (hEU_indep y z).mpr hEU0
            have hno : ¬ ∃ b : Fin r, ∀ j : Fin w, mergeVec e y z (finProdFinEquiv (b, j)) = true := by
              rintro ⟨b, hb⟩
              by_cases hbT : b ∈ touched
              · exact hETz b hbT hb
              · exact hEUz b (Finset.mem_compl.mpr hbT) hb
            simp [hEU0, hno]
          · have hEUz : ¬ EU (mergeVec e y z) := fun h => hEU0 ((hEU_indep y z).mp h)
            have hex : ∃ b : Fin r, ∀ j : Fin w, mergeVec e y z (finProdFinEquiv (b, j)) = true := by
              simp only [EU] at hEUz
              push Not at hEUz
              obtain ⟨b, _, hb⟩ := hEUz
              exact ⟨b, hb⟩
            simp [hEU0, hex]
        rw [htri]
        split_ifs <;> ring
      simp_rw [hpt]
      rw [unifExpect_add, unifExpect_mul_const, unifExpect_mul_const, unifExpect_sub,
        unifExpect_const, hprob_EU]
      -- `pU * (1 - c)^2 + (1 - pU) * (-1 - c)^2 = (c - (2 pU - 1))^2 + 4 pU (1 - pU) ≥ 4 pU (1 - pU) ≥ 1/3`!
      have hid : (1 - c) ^ 2 * pU + (-1 - c) ^ 2 * (1 - pU) =
          (c - (2 * pU - 1)) ^ 2 + 4 * pU * (1 - pU) := by ring
      rw [hid]
      have h4 : (1 / 3 : ℝ) ≤ 4 * pU * (1 - pU) := by
        -- `pU ∈ [1/4, 2/3]`, so `4 pU (1 - pU) ≥ min(4*(1/4)*(3/4), 4*(2/3)*(1/3)) = 3/4 ≥ 1/3`!
        nlinarith [hpow_U_ge, hpow_U_le]
      nlinarith [sq_nonneg (c - (2 * pU - 1))]
    · exact unifExpect_nonneg (fun _ => sq_nonneg _)
  calc (1 / 12 : ℝ) = (1 / 3 : ℝ) * (1 / 4 : ℝ) := by norm_num
    _ ≤ (1 / 3 : ℝ) * (1 - 1 / (2 : ℝ) ^ w) ^ touched.card :=
        mul_le_mul_of_nonneg_left hpow_T_ge (by norm_num)
    _ = unifExpect (fun y => if ET (mergeVec e y (fun _ => false)) then (1 / 3 : ℝ) else 0) := by
        rw [← hprob_ET, ← unifExpect_mul_const]
        congr 1; funext y; split_ifs <;> ring
    _ ≤ unifExpect (fun y => unifExpect (fun z =>
          (tribesFn r w (mergeVec e y z) - g (mergeVec e y z)) ^ 2)) :=
        unifExpect_mono hfiber_lb

/-- **Low-Influence Non-Junta Tail Witness via DFKO07:**
for every degree `k ≥ 1` and every influence cap `η > 0`, there exists a balanced Boolean
`tribesFn` witness whose every coordinate has influence `< η`, yet whose degree-`> k` Fourier
tail satisfies `W^{>k}[f] ≥ dfkoMainThreshold k (1 / 12) > 0`. -/
theorem dfko07_low_inf_tribes_tail_witness {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ (w : ℕ), 1 ≤ w ∧
      (∀ i : Fin (2 ^ w * w), coordInf i (tribesFn (2 ^ w) w) < η) ∧
      dfkoMainThreshold k (1 / 12) ≤ fourierTail k (tribesFn (2 ^ w) w) := by
  -- Pick `w` large enough that `1 / 2^(w - 1) < η` AND `dfkoMainJuntaSize k (1 / 12) ≤ 2^(w - 1)`.
  set Jm := dfkoMainJuntaSize k (1 / 12)
  set m := max Jm (Nat.ceil (1 / η) + 1)
  set w := m + 1
  have hw : 1 ≤ w := by omega
  have h2pow : ∀ t : ℕ, t < 2 ^ t := fun t => Nat.lt_two_pow_self
  have hJm_le : Jm ≤ 2 ^ (w - 1) := by
    have h1 : Jm ≤ m := le_max_left _ _
    have h2 : m ≤ 2 ^ m := le_of_lt (h2pow m)
    have hw1 : w - 1 = m := by omega
    rw [hw1]
    exact h1.trans h2
  refine ⟨w, hw, fun i => ?_, ?_⟩
  · have hinf := coordInf_tribesFn_le (r := 2 ^ w) hw i
    have hw1 : w - 1 = m := by omega
    rw [hw1] at hinf
    have hm_gt : 1 / η < (2 : ℝ) ^ m := by
      have h1 : 1 / η ≤ (Nat.ceil (1 / η) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / η) + 1 : ℕ) ≤ m := le_max_right _ _
      have h3 : m < 2 ^ m := h2pow m
      have h2r : ((Nat.ceil (1 / η) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2
      have h3r : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast h3
      push_cast at h2r
      linarith
    have hlt : 1 / (2 : ℝ) ^ m < η := by
      rw [div_lt_iff₀ (two_pow_pos m)]
      have := (div_lt_iff₀ hη).mp hm_gt
      linarith
    exact lt_of_le_of_lt hinf hlt
  · refine dfko07_far_from_juntas_tail_lower_bound hk (by norm_num : (0 : ℝ) < 1 / 12)
      (fun x => by rcases tribesFn_bool (2 ^ w) w x with hx | hx <;> norm_num [hx]) ?_
    intro J hJ g hg
    exact tribesFn_far_from_juntas hw (hJ.trans hJm_le) hg

end PNP.DFKO07FourierTailJuntaTheorem
