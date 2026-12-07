/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average Sensitivity (Total Influence) and Exact Boolean Identities

This module develops the foundational average-sensitivity (total influence) calculus for Boolean
functions `f : (Fin n → Bool) → Bool`, following Ravi B. Boppana, *The average sensitivity of
bounded-depth circuits*, Information Processing Letters 63(5):257–261 (1997),
`doi:10.1016/s0020-0190(97)00131-2`.

## Main Results

1. **Point sensitivity, coordinate influence, and average sensitivity (`Section 1`):**
   - `pointSens f x`: number of coordinates `i : Fin n` with `f (flipBit x i) ≠ f x`.
   - `coordInf f i`: `Pr_x[f (flipBit x i) ≠ f x]`.
   - `avgSens f`: `𝔼_x[pointSens f x]`, together with `avgSens_eq_sum_inf`,
     `avgSens_eq_two_mul_true_sens`, and `avgSens_eq_two_mul_false_sens`.
2. **Exact Fourier-weight identity (`Section 2`):**
   - `parseval_identity`, `coordInf_eq_fourier_sum`, `avgSens_eq_fourier_weight`:
     `avgSens f = ∑ S, |S| · f̂(S)²` for the `±1`-valued encoding `pm1 f`.
   - `fourierTailWeight_le_avgSens_div`: Markov's inequality on Fourier degree yields
     `W^{> k}[f] ≤ avgSens f / k` for `1 ≤ k`.
3. **Boolean-operation and Lipschitz inequalities (`Section 3`):**
   - `avgSens_neg`: `avgSens (fun x => !f x) = avgSens f`.
   - `avgSens_subadditive_or`, `avgSens_subadditive_and`, and list-fold versions.
   - `abs_avgSens_sub_le`: `|avgSens f - avgSens g| ≤ 2 * n * disagreeProb f g`.
4. **Independent `p`-random restriction identity (`Section 4`):**
   - Under `ρ ~ R_p` (each coordinate independently stays `none` with probability `p`, else
     `some false` or `some true` with probability `(1 - p) / 2` each), proves the exact identities
     `coordInf_random_restriction` and `avgSens_random_restriction`:
     `∑ ρ, restrictPMF p ρ * avgSens (restrictBool f ρ) = p * avgSens f`.
5. **Coordinate splitting and decision-tree sensitivity bound (`Section 5`):**
   - `avgSens_split_coord`: `avgSens f = coordInf f v + (avgSens f₀ + avgSens f₁) / 2`.
   - `DTree.avgSens_le_avgDepth` and `DTree.avgSens_le_depth`: for every binary decision tree `t`,
     `avgSens t.eval ≤ t.avgDepth ≤ t.depth`.
-/

set_option autoImplicit false

namespace PNP.Boppana97AverageSensitivityCore

/-! ## Section 1: Bit Flips, Sensitivity, Coordinate Influence, and Average Sensitivity -/

/-- Flip coordinate `i` of a Boolean assignment `x : Fin n → Bool`. -/
def flipBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!x i)

/-- Flipping coordinate `i` twice recovers `x`. -/
@[simp]
theorem flipBit_invol {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipBit (flipBit x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipBit]
  · simp [flipBit, h]

/-- Evaluating `flipBit x i` at coordinate `i` negates `x i`. -/
@[simp]
theorem flipBit_self {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipBit x i i = !x i := by
  simp [flipBit]

/-- Evaluating `flipBit x i` at coordinate `j ≠ i` leaves `x j` unchanged. -/
theorem flipBit_ne {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (h : j ≠ i) :
    flipBit x i j = x j := by
  simp [flipBit, h]

/-- Flipping coordinate `i` is an involutive permutation of `Fin n → Bool`. -/
def flipBitEquiv {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n → Bool) where
  toFun := fun x => flipBit x i
  invFun := fun x => flipBit x i
  left_inv := fun x => flipBit_invol x i
  right_inv := fun x => flipBit_invol x i

/-- Point sensitivity `s(f, x)`: number of coordinates whose flip changes `f x`. -/
def pointSens {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => f (flipBit x i) ≠ f x)).card

/-- Coordinate influence `Inf_i(f) = Pr_x[f(x ⊕ e_i) ≠ f(x)]`. -/
noncomputable def coordInf {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) : ℝ :=
  (2 : ℝ)⁻¹ ^ n *
    ((Finset.univ.filter (fun x : Fin n → Bool => f (flipBit x i) ≠ f x)).card : ℝ)

/-- Average sensitivity (total influence) `I[f] = 𝔼_x[s(f, x)]`. -/
noncomputable def avgSens {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, (pointSens f x : ℝ)

/-- Cardinality of `Fin n → Bool` is `2^n`. -/
theorem card_boolFun (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp [Fintype.card_bool, Fintype.card_fin]

/-- Point sensitivity is at most `n`. -/
theorem pointSens_le_n {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    pointSens f x ≤ n := by
  unfold pointSens
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Coordinate influence is nonnegative. -/
theorem coordInf_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    0 ≤ coordInf f i := by
  unfold coordInf; positivity

/-- Coordinate influence is at most `1`. -/
theorem coordInf_le_one {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    coordInf f i ≤ 1 := by
  unfold coordInf
  have hcard :
      ((Finset.univ.filter (fun x : Fin n → Bool => f (flipBit x i) ≠ f x)).card : ℝ) ≤
        (2 : ℝ) ^ n := by
    have h1 : (Finset.univ.filter (fun x : Fin n → Bool => f (flipBit x i) ≠ f x)).card ≤
        Fintype.card (Fin n → Bool) := Finset.card_filter_le _ _
    rw [card_boolFun] at h1
    exact_mod_cast h1
  calc
    (2 : ℝ)⁻¹ ^ n *
        ((Finset.univ.filter (fun x : Fin n → Bool => f (flipBit x i) ≠ f x)).card : ℝ)
        ≤ (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n := by gcongr
    _ = 1 := by rw [← mul_pow]; norm_num

/-- Average sensitivity is nonnegative. -/
theorem avgSens_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) : 0 ≤ avgSens f := by
  unfold avgSens
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

/-- Average sensitivity is preserved by pointwise equality. -/
theorem avgSens_congr {n : ℕ} {f g : (Fin n → Bool) → Bool} (h : ∀ x, f x = g x) :
    avgSens f = avgSens g := by
  have hfg : f = g := funext h
  rw [hfg]

/-- Coordinate influence is preserved by pointwise equality. -/
theorem coordInf_congr {n : ℕ} {f g : (Fin n → Bool) → Bool} (h : ∀ x, f x = g x) (i : Fin n) :
    coordInf f i = coordInf g i := by
  have hfg : f = g := funext h
  rw [hfg]

/-- Average sensitivity of a constant function is `0`. -/
theorem avgSens_const {n : ℕ} (b : Bool) : avgSens (fun _ : Fin n → Bool => b) = 0 := by
  simp [avgSens, pointSens]

/-- **Fundamental identity:** `avgSens f = ∑ i, coordInf f i`. -/
theorem avgSens_eq_sum_inf {n : ℕ} (f : (Fin n → Bool) → Bool) :
    avgSens f = ∑ i : Fin n, coordInf f i := by
  unfold avgSens coordInf
  rw [← Finset.mul_sum]
  congr 1
  have hcast : ∀ x : Fin n → Bool,
      (pointSens f x : ℝ) = ∑ i : Fin n, if f (flipBit x i) ≠ f x then (1 : ℝ) else 0 := by
    intro x
    unfold pointSens
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _; split_ifs <;> simp
  simp_rw [hcast]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _; split_ifs <;> simp

/-- Average sensitivity is at most `n`. -/
theorem avgSens_le_n {n : ℕ} (f : (Fin n → Bool) → Bool) : avgSens f ≤ (n : ℝ) := by
  rw [avgSens_eq_sum_inf]
  calc
    ∑ i : Fin n, coordInf f i ≤ ∑ _i : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum (fun i _ => coordInf_le_one f i)
    _ = (n : ℝ) := by simp

/-- Every sensitive edge has exactly one `true` endpoint and one `false` endpoint, so the total
sensitivity over `true` inputs equals the total sensitivity over `false` inputs. -/
theorem sum_true_pointSens_eq_false {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ x ∈ Finset.univ.filter (fun x => f x = true), pointSens f x =
      ∑ x ∈ Finset.univ.filter (fun x => f x = false), pointSens f x := by
  have h_each : ∀ i : Fin n,
      (Finset.univ.filter (fun x : Fin n → Bool => f x = true ∧ f (flipBit x i) ≠ f x)).card =
        (Finset.univ.filter
          (fun x : Fin n → Bool => f x = false ∧ f (flipBit x i) ≠ f x)).card := by
    intro i
    refine Finset.card_bij (fun x _ => flipBit x i) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [flipBit_invol]
      cases hfx : f (flipBit x i)
      · exact ⟨rfl, by simp [hx.1]⟩
      · exact absurd (hfx.trans hx.1.symm) hx.2
    · intro x₁ _ x₂ _ heq
      have := congrArg (fun y => flipBit y i) heq
      simpa using this
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨flipBit y i, ?_, flipBit_invol y i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [flipBit_invol]
      cases hfy : f (flipBit y i)
      · exact absurd (hfy.trans hy.1.symm) hy.2
      · exact ⟨rfl, by simp [hy.1]⟩
  have hrewrite : ∀ b : Bool,
      ∑ x ∈ Finset.univ.filter (fun x => f x = b), pointSens f x =
        ∑ i : Fin n, (Finset.univ.filter
          (fun x : Fin n → Bool => f x = b ∧ f (flipBit x i) ≠ f x)).card := by
    intro b
    simp_rw [pointSens, Finset.card_filter]
    rw [Finset.sum_filter]
    trans (∑ x : Fin n → Bool, ∑ i : Fin n, if f x = b ∧ f (flipBit x i) ≠ f x then 1 else 0)
    · apply Finset.sum_congr rfl
      intro x _
      by_cases h1 : f x = b
      · simp [h1]
      · simp [h1]
    · rw [Finset.sum_comm]
  rw [hrewrite true, hrewrite false]
  exact Finset.sum_congr rfl (fun i _ => h_each i)

/-- Average sensitivity equals twice the normalized sensitivity summed over accepting inputs. -/
theorem avgSens_eq_two_mul_true_sens {n : ℕ} (f : (Fin n → Bool) → Bool) :
    avgSens f =
      2 * (2 : ℝ)⁻¹ ^ n *
        ∑ x ∈ Finset.univ.filter (fun x => f x = true), (pointSens f x : ℝ) := by
  unfold avgSens
  have hsplit :
      ∑ x : Fin n → Bool, pointSens f x =
        (∑ x ∈ Finset.univ.filter (fun x => f x = true), pointSens f x) +
          (∑ x ∈ Finset.univ.filter (fun x => f x = false), pointSens f x) := by
    have h := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin n → Bool => f x = true) (fun x => pointSens f x)).symm
    have hfalse : Finset.univ.filter (fun x : Fin n → Bool => ¬f x = true) =
        Finset.univ.filter (fun x : Fin n → Bool => f x = false) := by
      ext x; simp
    rw [hfalse] at h
    exact h
  have hdouble :
      ∑ x : Fin n → Bool, pointSens f x =
        2 * ∑ x ∈ Finset.univ.filter (fun x => f x = true), pointSens f x := by
    rw [hsplit, ← sum_true_pointSens_eq_false f, two_mul]
  have hreal :
      (∑ x : Fin n → Bool, (pointSens f x : ℝ)) =
        2 * ∑ x ∈ Finset.univ.filter (fun x => f x = true), (pointSens f x : ℝ) := by
    exact_mod_cast hdouble
  rw [hreal]
  ring

/-- Average sensitivity equals twice the normalized sensitivity summed over rejecting inputs. -/
theorem avgSens_eq_two_mul_false_sens {n : ℕ} (f : (Fin n → Bool) → Bool) :
    avgSens f =
      2 * (2 : ℝ)⁻¹ ^ n *
        ∑ x ∈ Finset.univ.filter (fun x => f x = false), (pointSens f x : ℝ) := by
  rw [avgSens_eq_two_mul_true_sens]
  have h :
      (∑ x ∈ Finset.univ.filter (fun x => f x = true), (pointSens f x : ℝ)) =
        ∑ x ∈ Finset.univ.filter (fun x => f x = false), (pointSens f x : ℝ) := by
    exact_mod_cast sum_true_pointSens_eq_false f
  rw [h]

/-! ## Section 2: Exact Fourier-Weight Identity (`avgSens f = ∑ S, |S| · f̂(S)²`) -/

/-- Sign encoding of a Boolean bit: `false ↦ 1`, `true ↦ -1`. -/
def boolSign (b : Bool) : ℝ :=
  if b then -1 else 1

/-- `boolSign (!b) = -boolSign b`. -/
@[simp]
theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> norm_num [boolSign]

/-- `boolSign b * boolSign b = 1`. -/
@[simp]
theorem boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> norm_num [boolSign]

/-- `±1`-valued real encoding of a Boolean function `f`. -/
def pm1 {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℝ :=
  boolSign (f x)

/-- Parity character `χ_S(x) = ∏_{i ∈ S} (-1)^{x_i}` on `Fin n → Bool`. -/
def fourierChar {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, boolSign (x i)

/-- Parity characters satisfy `χ_S(x) * χ_T(x) = χ_{S ∆ T}(x)`. -/
theorem fourierChar_mul {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    fourierChar S x * fourierChar T x = fourierChar (symmDiff S T) x := by
  unfold fourierChar
  have h1 : ∏ i ∈ S, boolSign (x i) =
      (∏ i ∈ S \ T, boolSign (x i)) * (∏ i ∈ S ∩ T, boolSign (x i)) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have h2 : ∏ i ∈ T, boolSign (x i) =
      (∏ i ∈ T \ S, boolSign (x i)) * (∏ i ∈ S ∩ T, boolSign (x i)) := by
    rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter T S),
      Finset.sdiff_union_inter]
  rw [h1, h2]
  have hsq : (∏ i ∈ S ∩ T, boolSign (x i)) * (∏ i ∈ S ∩ T, boolSign (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun i _ => boolSign_mul_self (x i))
  have hdisj : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 => (Finset.mem_sdiff.mp hi1).2 (Finset.mem_sdiff.mp hi2).1
  rw [symmDiff_def, Finset.sup_eq_union, Finset.prod_union hdisj]
  calc
    ((∏ i ∈ S \ T, boolSign (x i)) * ∏ i ∈ S ∩ T, boolSign (x i)) *
        ((∏ i ∈ T \ S, boolSign (x i)) * ∏ i ∈ S ∩ T, boolSign (x i))
        = (∏ i ∈ S \ T, boolSign (x i)) * (∏ i ∈ T \ S, boolSign (x i)) *
            ((∏ i ∈ S ∩ T, boolSign (x i)) * (∏ i ∈ S ∩ T, boolSign (x i))) := by ring
    _ = (∏ i ∈ S \ T, boolSign (x i)) * (∏ i ∈ T \ S, boolSign (x i)) := by rw [hsq, mul_one]

/-- Flipping bit `i` negates `χ_S(x)` when `i ∈ S` and preserves it when `i ∉ S`. -/
theorem fourierChar_flipBit {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) (i : Fin n) :
    fourierChar S (flipBit x i) = if i ∈ S then -fourierChar S x else fourierChar S x := by
  unfold fourierChar
  split_ifs with hi
  · rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
    have hrest : ∏ j ∈ S.erase i, boolSign (flipBit x i j) = ∏ j ∈ S.erase i, boolSign (x j) :=
      Finset.prod_congr rfl (fun j hj => by rw [flipBit_ne x (Finset.ne_of_mem_erase hj)])
    rw [hrest, flipBit_self, boolSign_not]
    ring
  · exact Finset.prod_congr rfl (fun j hj => by rw [flipBit_ne x (fun h => hi (by rwa [← h]))])

/-- Sum of `χ_S(x)` over `x : Fin n → Bool` is `2^n` for `S = ∅` and `0` otherwise. -/
theorem sum_fourierChar {n : ℕ} (S : Finset (Fin n)) :
    ∑ x : Fin n → Bool, fourierChar S x = if S = ∅ then (2 : ℝ) ^ n else 0 := by
  split_ifs with hS
  · subst hS
    simp [fourierChar]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hneg : ∑ x : Fin n → Bool, fourierChar S x = -(∑ x : Fin n → Bool, fourierChar S x) := by
      calc
        ∑ x : Fin n → Bool, fourierChar S x
            = ∑ x : Fin n → Bool, fourierChar S (flipBitEquiv i x) :=
              (Equiv.sum_comp (flipBitEquiv i) _).symm
        _ = ∑ x : Fin n → Bool, -fourierChar S x := by
              apply Finset.sum_congr rfl
              intro x _
              simp [flipBitEquiv, fourierChar_flipBit, hi]
        _ = -(∑ x : Fin n → Bool, fourierChar S x) :=
              Finset.sum_neg_distrib (f := fun x => fourierChar S x)
    linarith

/-- Orthogonality of parity characters under uniform expectation on `Fin n → Bool`. -/
theorem fourierChar_orthog {n : ℕ} (S T : Finset (Fin n)) :
    (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, fourierChar S x * fourierChar T x =
      if S = T then 1 else 0 := by
  simp_rw [fourierChar_mul]
  rw [sum_fourierChar]
  have hiff : symmDiff S T = ∅ ↔ S = T := by
    rw [← Finset.bot_eq_empty, symmDiff_eq_bot]
  by_cases h : S = T
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, ← mul_pow]
    norm_num
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, mul_zero]

/-- Fourier coefficient `ĝ(S) = 𝔼_x[g(x) χ_S(x)]` of a real-valued function `g` on `{0, 1}^n`. -/
noncomputable def fourierCoeff {n : ℕ} (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, g x * fourierChar S x

/-- Sum of `χ_S(x) χ_S(y)` over all `S : Finset (Fin n)` equals `2^n [x = y]`. -/
theorem sum_fourierChar_mul_subset {n : ℕ} (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), fourierChar S x * fourierChar S y =
      if x = y then (2 : ℝ) ^ n else 0 := by
  have hprod : ∀ S : Finset (Fin n),
      fourierChar S x * fourierChar S y = ∏ i ∈ S, (boolSign (x i) * boolSign (y i)) := by
    intro S
    unfold fourierChar
    rw [Finset.prod_mul_distrib]
  simp_rw [hprod]
  have hexpand :
      ∑ S : Finset (Fin n), ∏ i ∈ S, (boolSign (x i) * boolSign (y i)) =
        ∏ i : Fin n, (1 + boolSign (x i) * boolSign (y i)) := by
    have h := Finset.prod_one_add (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => boolSign (x i) * boolSign (y i))
    rw [h]
    apply Finset.sum_congr (by ext S; simp)
    intro S _
    rfl
  rw [hexpand]
  split_ifs with hxy
  · subst hxy
    have h1 : ∀ i : Fin n, 1 + boolSign (x i) * boolSign (x i) = 2 := by
      intro i; rw [boolSign_mul_self]; norm_num
    rw [Finset.prod_congr rfl (fun i _ => h1 i)]
    simp
  · have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp_all [boolSign]

/-- Exact Fourier inversion: `g x = ∑ S, ĝ(S) χ_S(x)`. -/
theorem fourier_inversion {n : ℕ} (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    g x = ∑ S : Finset (Fin n), fourierCoeff g S * fourierChar S x := by
  unfold fourierCoeff
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin n → Bool,
      ∑ S : Finset (Fin n), g y * fourierChar S y * fourierChar S x =
        g y * (if y = x then (2 : ℝ) ^ n else 0) := by
    intro y
    have h1 : ∀ S : Finset (Fin n),
        g y * fourierChar S y * fourierChar S x = g y * (fourierChar S y * fourierChar S x) := by
      intro S; ring
    simp_rw [h1, ← Finset.mul_sum, sum_fourierChar_mul_subset]
  simp_rw [hinner]
  have hsum : ∑ y : Fin n → Bool, g y * (if y = x then (2 : ℝ) ^ n else 0) = g x * (2 : ℝ) ^ n := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [hy]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [hsum]
  calc
    g x = g x * ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n) := by rw [← mul_pow]; norm_num
    _ = (2 : ℝ)⁻¹ ^ n * (g x * (2 : ℝ) ^ n) := by ring

/-- Parseval's identity: `𝔼_x[g(x)²] = ∑ S, ĝ(S)²`. -/
theorem parseval_identity {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, (g x) ^ 2 =
      ∑ S : Finset (Fin n), (fourierCoeff g S) ^ 2 := by
  have hexp : ∀ x : Fin n → Bool,
      (g x) ^ 2 = ∑ S : Finset (Fin n), fourierCoeff g S * (g x * fourierChar S x) := by
    intro x
    calc
      (g x) ^ 2 = g x * g x := sq (g x)
      _ = g x * ∑ S : Finset (Fin n), fourierCoeff g S * fourierChar S x := by
            rw [← fourier_inversion g x]
      _ = ∑ S : Finset (Fin n), fourierCoeff g S * (g x * fourierChar S x) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro S _; ring
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Finset.mul_sum]
  unfold fourierCoeff
  ring

/-- Discrete derivative of `pm1 f` along coordinate `i`: `Δ_i f(x) = (pm1 f x - pm1 f (x ⊕ e_i))/2`. -/
noncomputable def derivCoord {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n)
    (x : Fin n → Bool) : ℝ :=
  (pm1 f x - pm1 f (flipBit x i)) / 2

/-- Fourier coefficient of `derivCoord f i` is `f̂(S)` when `i ∈ S` and `0` when `i ∉ S`. -/
theorem fourierCoeff_derivCoord {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n)
    (S : Finset (Fin n)) :
    fourierCoeff (derivCoord f i) S = if i ∈ S then fourierCoeff (pm1 f) S else 0 := by
  unfold fourierCoeff derivCoord
  have hsplit :
      ∑ x : Fin n → Bool, (pm1 f x - pm1 f (flipBit x i)) / 2 * fourierChar S x =
        (∑ x : Fin n → Bool, pm1 f x * fourierChar S x -
          ∑ x : Fin n → Bool, pm1 f (flipBit x i) * fourierChar S x) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _; ring
  rw [hsplit]
  have hflip :
      ∑ x : Fin n → Bool, pm1 f (flipBit x i) * fourierChar S x =
        if i ∈ S then -(∑ x : Fin n → Bool, pm1 f x * fourierChar S x)
        else ∑ x : Fin n → Bool, pm1 f x * fourierChar S x := by
    calc
      ∑ x : Fin n → Bool, pm1 f (flipBit x i) * fourierChar S x
          = ∑ x : Fin n → Bool, pm1 f (flipBit (flipBitEquiv i x) i) *
              fourierChar S (flipBitEquiv i x) := (Equiv.sum_comp (flipBitEquiv i) _).symm
      _ = ∑ x : Fin n → Bool, pm1 f x *
            (if i ∈ S then -fourierChar S x else fourierChar S x) := by
            apply Finset.sum_congr rfl
            intro x _
            simp [flipBitEquiv, fourierChar_flipBit]
      _ = if i ∈ S then -(∑ x : Fin n → Bool, pm1 f x * fourierChar S x)
          else ∑ x : Fin n → Bool, pm1 f x * fourierChar S x := by
            split_ifs with hi
            · simp_rw [mul_neg, Finset.sum_neg_distrib]
            · rfl
  rw [hflip]
  split_ifs with hi <;> ring

/-- Exact Fourier formula for coordinate influence: `Inf_i(f) = ∑_{S ∋ i} f̂(S)²`. -/
theorem coordInf_eq_fourier_sum {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    coordInf f i =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
        (fourierCoeff (pm1 f) S) ^ 2 := by
  have hsq : ∀ x : Fin n → Bool,
      (derivCoord f i x) ^ 2 = if f (flipBit x i) ≠ f x then (1 : ℝ) else 0 := by
    intro x
    unfold derivCoord pm1 boolSign
    cases h1 : f x <;> cases h2 : f (flipBit x i) <;> norm_num
  have hinf : coordInf f i = (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, (derivCoord f i x) ^ 2 := by
    simp_rw [hsq]
    unfold coordInf
    congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _; split_ifs <;> simp
  rw [hinf, parseval_identity]
  simp_rw [fourierCoeff_derivCoord]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  split_ifs <;> simp

/-- **Exact Parseval–Influence Identity:** `avgSens f = ∑ S, |S| · f̂(S)²`. -/
theorem avgSens_eq_fourier_weight {n : ℕ} (f : (Fin n → Bool) → Bool) :
    avgSens f = ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff (pm1 f) S) ^ 2 := by
  rw [avgSens_eq_sum_inf]
  simp_rw [coordInf_eq_fourier_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  have hcard :
      ∑ i : Fin n, (if i ∈ S then (fourierCoeff (pm1 f) S) ^ 2 else 0) =
        (S.card : ℝ) * (fourierCoeff (pm1 f) S) ^ 2 := by
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by
      ext i; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  exact hcard

/-- Fourier `L₂` tail weight above degree `k`: `W^{> k}[f] = ∑_{|S| > k} f̂(S)²`. -/
noncomputable def fourierTailWeight {n : ℕ} (f : (Fin n → Bool) → Bool) (k : ℕ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => k < S.card),
    (fourierCoeff (pm1 f) S) ^ 2

/-- Fourier `L₂` tail weight at or above degree `k`: `W^{≥ k}[f] = ∑_{|S| ≥ k} f̂(S)²`. -/
noncomputable def fourierTailWeightGe {n : ℕ} (f : (Fin n → Bool) → Bool) (k : ℕ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => k ≤ S.card),
    (fourierCoeff (pm1 f) S) ^ 2

/-- `fourierTailWeight f k` is nonnegative. -/
theorem fourierTailWeight_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) (k : ℕ) :
    0 ≤ fourierTailWeight f k :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Markov's inequality on degree: `k · W^{≥ k}[f] ≤ avgSens f`. -/
theorem mul_fourierTailWeightGe_le_avgSens {n : ℕ} (f : (Fin n → Bool) → Bool) (k : ℕ) :
    (k : ℝ) * fourierTailWeightGe f k ≤ avgSens f := by
  rw [avgSens_eq_fourier_weight, fourierTailWeightGe, Finset.mul_sum]
  calc
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => k ≤ S.card),
        (k : ℝ) * (fourierCoeff (pm1 f) S) ^ 2
        ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => k ≤ S.card),
            (S.card : ℝ) * (fourierCoeff (pm1 f) S) ^ 2 := by
          apply Finset.sum_le_sum
          intro S hS
          have hk : (k : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hS).2
          exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
    _ ≤ ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff (pm1 f) S) ^ 2 := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro S; positivity

/-- Strict-tail Markov inequality: `W^{> k}[f] ≤ avgSens f / (k + 1)` and hence `≤ avgSens f / k`
for `1 ≤ k`. -/
theorem fourierTailWeight_le_avgSens_div_succ {n : ℕ} (f : (Fin n → Bool) → Bool) (k : ℕ) :
    fourierTailWeight f k ≤ avgSens f / ((k + 1 : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hpos, mul_comm]
  have heq : fourierTailWeight f k = fourierTailWeightGe f (k + 1) := by
    unfold fourierTailWeight fourierTailWeightGe
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext S; simp [Nat.succ_le_iff]
  rw [heq]
  exact mul_fourierTailWeightGe_le_avgSens f (k + 1)

/-- Strict-tail Markov bound `W^{> k}[f] ≤ avgSens f / k` for `1 ≤ k`. -/
theorem fourierTailWeight_le_avgSens_div {n : ℕ} (f : (Fin n → Bool) → Bool) {k : ℕ}
    (hk : 1 ≤ k) :
    fourierTailWeight f k ≤ avgSens f / (k : ℝ) := by
  have h1 := fourierTailWeight_le_avgSens_div_succ f k
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  exact h1.trans (div_le_div_of_nonneg_left (avgSens_nonneg f) hkpos hle)

/-! ## Section 3: Negation, Subadditivity, and Hamming-Distance Lipschitz Bound -/

/-- Point sensitivity is invariant under Boolean negation. -/
theorem pointSens_neg {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    pointSens (fun y => !f y) x = pointSens f x := by
  unfold pointSens
  congr 1; ext i; simp

/-- Average sensitivity is invariant under Boolean negation: `avgSens (¬ f) = avgSens f`. -/
theorem avgSens_neg {n : ℕ} (f : (Fin n → Bool) → Bool) :
    avgSens (fun x => !f x) = avgSens f := by
  simp [avgSens, pointSens_neg]

/-- Point sensitivity is subadditive under disjunction `||`. -/
theorem pointSens_subadditive_or {n : ℕ} (f g : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    pointSens (fun y => f y || g y) x ≤ pointSens f x + pointSens g x := by
  unfold pointSens
  have hsub :
      Finset.univ.filter (fun i : Fin n => (f (flipBit x i) || g (flipBit x i)) ≠ (f x || g x)) ⊆
        Finset.univ.filter (fun i : Fin n => f (flipBit x i) ≠ f x) ∪
          Finset.univ.filter (fun i : Fin n => g (flipBit x i) ≠ g x) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_contra hboth
    push Not at hboth
    exact hi (by rw [hboth.1, hboth.2])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Average sensitivity is subadditive under disjunction: `avgSens (f ∨ g) ≤ avgSens f + avgSens g`. -/
theorem avgSens_subadditive_or {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    avgSens (fun x => f x || g x) ≤ avgSens f + avgSens g := by
  unfold avgSens
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro x _
  exact_mod_cast pointSens_subadditive_or f g x

/-- Average sensitivity is subadditive under conjunction: `avgSens (f ∧ g) ≤ avgSens f + avgSens g`. -/
theorem avgSens_subadditive_and {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    avgSens (fun x => f x && g x) ≤ avgSens f + avgSens g := by
  have hde : (fun x => f x && g x) = fun x => !((!f x) || (!g x)) := by
    funext x; cases f x <;> cases g x <;> rfl
  rw [hde, avgSens_neg]
  calc
    avgSens (fun x => (!f x) || (!g x))
        ≤ avgSens (fun x => !f x) + avgSens (fun x => !g x) :=
          avgSens_subadditive_or (fun x => !f x) (fun x => !g x)
    _ = avgSens f + avgSens g := by rw [avgSens_neg, avgSens_neg]

/-- Average sensitivity is subadditive over a list disjunction (`List.any`). -/
theorem avgSens_subadditive_orList {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) :
    avgSens (fun x => fs.any (fun f => f x)) ≤ (fs.map avgSens).sum := by
  induction fs with
  | nil => simp [avgSens_const]
  | cons f fs ih =>
      simp only [List.any_cons, List.map_cons, List.sum_cons]
      linarith [avgSens_subadditive_or f (fun x => fs.any (fun g => g x))]

/-- Average sensitivity is subadditive over a list conjunction (`List.all`). -/
theorem avgSens_subadditive_andList {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) :
    avgSens (fun x => fs.all (fun f => f x)) ≤ (fs.map avgSens).sum := by
  induction fs with
  | nil => simp [avgSens_const]
  | cons f fs ih =>
      simp only [List.all_cons, List.map_cons, List.sum_cons]
      linarith [avgSens_subadditive_and f (fun x => fs.all (fun g => g x))]

/-- Normalized Hamming distance `Pr_x[f x ≠ g x]` between two Boolean functions. -/
noncomputable def disagreeProb {n : ℕ} (f g : (Fin n → Bool) → Bool) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ((Finset.univ.filter (fun x : Fin n → Bool => f x ≠ g x)).card : ℝ)

/-- `disagreeProb` is symmetric. -/
theorem disagreeProb_comm {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    disagreeProb f g = disagreeProb g f := by
  unfold disagreeProb
  congr 3; ext x; simp [ne_comm]

/-- Per-coordinate Lipschitz bound: `|Inf_i(f) - Inf_i(g)| ≤ 2 · Pr[f ≠ g]`. -/
theorem abs_coordInf_sub_le {n : ℕ} (f g : (Fin n → Bool) → Bool) (i : Fin n) :
    |coordInf f i - coordInf g i| ≤ 2 * disagreeProb f g := by
  have h1 : ∀ a b : (Fin n → Bool) → Bool,
      coordInf a i - coordInf b i ≤ 2 * disagreeProb a b := by
    intro a b
    unfold coordInf disagreeProb
    have hcard :
        (Finset.univ.filter (fun x : Fin n → Bool => a (flipBit x i) ≠ a x)).card ≤
          (Finset.univ.filter (fun x : Fin n → Bool => b (flipBit x i) ≠ b x)).card +
            2 * (Finset.univ.filter (fun x : Fin n → Bool => a x ≠ b x)).card := by
      let S_a := Finset.univ.filter (fun x : Fin n → Bool => a (flipBit x i) ≠ a x)
      let S_b := Finset.univ.filter (fun x : Fin n → Bool => b (flipBit x i) ≠ b x)
      let D := Finset.univ.filter (fun x : Fin n → Bool => a x ≠ b x)
      let D' := Finset.univ.filter (fun x : Fin n → Bool => a (flipBit x i) ≠ b (flipBit x i))
      have hsub : S_a ⊆ S_b ∪ (D ∪ D') := by
        intro x hx
        simp only [S_a, S_b, D, D', Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union] at hx ⊢
        by_contra hno
        push Not at hno
        exact hx (by rw [hno.2.2, hno.1, hno.2.1])
      have hD' : D'.card = D.card := by
        refine Finset.card_bij (fun x _ => flipBit x i) ?_ ?_ ?_
        · intro x hx; simpa [D, D'] using hx
        · intro x₁ _ x₂ _ heq
          have := congrArg (fun y => flipBit y i) heq
          simpa using this
        · intro y hy
          exact ⟨flipBit y i, by simpa [D, D'] using hy, flipBit_invol y i⟩
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le S_b (D ∪ D'))
      have hle2 := Finset.card_union_le D D'
      show S_a.card ≤ S_b.card + 2 * D.card
      omega
    have hreal :
        ((Finset.univ.filter (fun x : Fin n → Bool => a (flipBit x i) ≠ a x)).card : ℝ) ≤
          ((Finset.univ.filter (fun x : Fin n → Bool => b (flipBit x i) ≠ b x)).card : ℝ) +
            2 * ((Finset.univ.filter (fun x : Fin n → Bool => a x ≠ b x)).card : ℝ) := by
      exact_mod_cast hcard
    have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n := by positivity
    nlinarith
  rw [abs_le]
  constructor
  · have := h1 g f
    rw [disagreeProb_comm] at this
    linarith
  · exact h1 f g

/-- **Hamming-distance Lipschitz bound:** `|avgSens f - avgSens g| ≤ 2 n · Pr[f ≠ g]`. -/
theorem abs_avgSens_sub_le {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    |avgSens f - avgSens g| ≤ 2 * (n : ℝ) * disagreeProb f g := by
  rw [avgSens_eq_sum_inf, avgSens_eq_sum_inf, ← Finset.sum_sub_distrib]
  calc
    |∑ i : Fin n, (coordInf f i - coordInf g i)|
        ≤ ∑ i : Fin n, |coordInf f i - coordInf g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (2 * disagreeProb f g) :=
          Finset.sum_le_sum (fun i _ => abs_coordInf_sub_le f g i)
    _ = 2 * (n : ℝ) * disagreeProb f g := by simp; ring

/-! ## Section 4: Independent `p`-Random Restrictions and Exact Expectation Identity -/

/-- A partial restriction `ρ : Fin n → Option Bool` (`none` = live `*`, `some b` = fixed to `b`). -/
abbrev Restriction (n : ℕ) := Fin n → Option Bool

/-- Complete a partial restriction `ρ` with an assignment `y` on live coordinates. -/
def completeAssign {n : ℕ} (ρ : Restriction n) (y : Fin n → Bool) : Fin n → Bool :=
  fun i => (ρ i).getD (y i)

/-- Restricted Boolean function `f|_ρ(y) = f(completeAssign ρ y)`. -/
def restrictBool {n : ℕ} (f : (Fin n → Bool) → Bool) (ρ : Restriction n) :
    (Fin n → Bool) → Bool :=
  fun y => f (completeAssign ρ y)

/-- Single-coordinate `p`-random restriction probability mass function. -/
noncomputable def coordPMF (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1 - p) / 2

/-- Sum of `coordPMF p` over `Option Bool` equals `1`. -/
theorem sum_coordPMF (p : ℝ) : ∑ o : Option Bool, coordPMF p o = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  unfold coordPMF
  ring

/-- `coordPMF p o` is nonnegative when `0 ≤ p ≤ 1`. -/
theorem coordPMF_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (o : Option Bool) :
    0 ≤ coordPMF p o := by
  cases o with
  | none => exact hp0
  | some _ => unfold coordPMF; linarith

/-- Product PMF of an independent `p`-random restriction `ρ ~ R_p`. -/
noncomputable def restrictPMF {n : ℕ} (p : ℝ) (ρ : Restriction n) : ℝ :=
  ∏ i : Fin n, coordPMF p (ρ i)

/-- `restrictPMF p ρ` is nonnegative when `0 ≤ p ≤ 1`. -/
theorem restrictPMF_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : Restriction n) :
    0 ≤ restrictPMF p ρ :=
  Finset.prod_nonneg (fun i _ => coordPMF_nonneg hp0 hp1 (ρ i))

/-- Total mass of `restrictPMF p` over all restrictions equals `1`. -/
theorem restrictPMF_sum_eq_one {n : ℕ} (p : ℝ) :
    ∑ ρ : Restriction n, restrictPMF p ρ = 1 := by
  unfold restrictPMF
  rw [← Fintype.prod_sum (fun (_ : Fin n) (o : Option Bool) => coordPMF p o)]
  exact Finset.prod_eq_one (fun _ _ => sum_coordPMF p)

/-- Single-coordinate marginal identity for `completeAssign`: summing `coordPMF p o * (1/2)` over
all pairs `(o, b)` whose completion equals `c` gives `1/2`. -/
private theorem single_coord_marginal (p : ℝ) (c : Bool) :
    ∑ ob : Option Bool × Bool,
        (if ob.1.getD ob.2 = c then coordPMF p ob.1 * (2 : ℝ)⁻¹ else 0) = (2 : ℝ)⁻¹ := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  cases c <;> simp [coordPMF] <;> ring

/-- Single-coordinate marginal when the coordinate is forced to stay `none`: summing
`coordPMF p o * (1/2)` over `(o, b)` with `o = none` and `b = c` gives `p * (1/2)`. -/
private theorem single_coord_marginal_free (p : ℝ) (c : Bool) :
    ∑ ob : Option Bool × Bool,
        (if ob.1 = none ∧ ob.1.getD ob.2 = c then coordPMF p ob.1 * (2 : ℝ)⁻¹ else 0) =
      p * (2 : ℝ)⁻¹ := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  cases c <;> simp [coordPMF]

/-- **Exact Random-Restriction Coordinate-Influence Identity:**
`𝔼_{ρ ~ R_p}[Inf_i(f|_ρ)] = p · Inf_i(f)`. -/
theorem coordInf_random_restriction {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → Bool) (i : Fin n) :
    ∑ ρ : Restriction n, restrictPMF p ρ * coordInf (restrictBool f ρ) i =
      p * coordInf f i := by
  -- Express `coordInf (restrictBool f ρ) i` as a sum over `y`, noting it vanishes when `ρ i ≠ none`.
  have hterm : ∀ ρ : Restriction n,
      restrictPMF p ρ * coordInf (restrictBool f ρ) i =
        ∑ y : Fin n → Bool,
          if ρ i = none ∧ f (flipBit (completeAssign ρ y) i) ≠ f (completeAssign ρ y) then
            restrictPMF p ρ * (2 : ℝ)⁻¹ ^ n
          else 0 := by
    intro ρ
    unfold coordInf
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    cases hρi : ρ i with
    | none =>
        have hcomp : completeAssign ρ (flipBit y i) = flipBit (completeAssign ρ y) i := by
          funext j
          by_cases h : j = i
          · subst h; simp [completeAssign, hρi, flipBit]
          · simp [completeAssign, flipBit, h]
        simp only [restrictBool, hcomp, true_and]
        split_ifs <;> simp [mul_comm]
    | some b =>
        have hcomp : completeAssign ρ (flipBit y i) = completeAssign ρ y := by
          funext j
          by_cases h : j = i
          · subst h; simp [completeAssign, hρi]
          · simp [completeAssign, flipBit, h]
        simp [restrictBool, hcomp]
  simp_rw [hterm]
  -- Group pairs `(ρ, y)` by `x = completeAssign ρ y`.
  have hgroup :
      ∑ ρ : Restriction n, ∑ y : Fin n → Bool,
          (if ρ i = none ∧ f (flipBit (completeAssign ρ y) i) ≠ f (completeAssign ρ y) then
            restrictPMF p ρ * (2 : ℝ)⁻¹ ^ n else 0) =
        ∑ x : Fin n → Bool,
          (if f (flipBit x i) ≠ f x then
            ∑ ρ : Restriction n, ∑ y : Fin n → Bool,
              (if ρ i = none ∧ completeAssign ρ y = x then
                restrictPMF p ρ * (2 : ℝ)⁻¹ ^ n else 0)
          else 0) := by
    trans (∑ ρ : Restriction n, ∑ y : Fin n → Bool, ∑ x : Fin n → Bool,
      if x = completeAssign ρ y ∧ ρ i = none ∧ f (flipBit x i) ≠ f x then
        restrictPMF p ρ * (2 : ℝ)⁻¹ ^ n else 0)
    · apply Finset.sum_congr rfl; intro ρ _
      apply Finset.sum_congr rfl; intro y _
      rw [Finset.sum_eq_single (completeAssign ρ y)]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    · trans (∑ x : Fin n → Bool, ∑ ρ : Restriction n, ∑ y : Fin n → Bool,
        if x = completeAssign ρ y ∧ ρ i = none ∧ f (flipBit x i) ≠ f x then
          restrictPMF p ρ * (2 : ℝ)⁻¹ ^ n else 0)
      · trans (∑ ρ : Restriction n, ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          if x = completeAssign ρ y ∧ ρ i = none ∧ f (flipBit x i) ≠ f x then
            restrictPMF p ρ * (2 : ℝ)⁻¹ ^ n else 0)
        · apply Finset.sum_congr rfl; intro ρ _; exact Finset.sum_comm
        · exact Finset.sum_comm
      · apply Finset.sum_congr rfl; intro x _
        split_ifs with hfx
        · apply Finset.sum_congr rfl; intro ρ _
          apply Finset.sum_congr rfl; intro y _
          by_cases h1 : ρ i = none <;> by_cases h2 : completeAssign ρ y = x
          · simp [h1, h2, hfx]
          · simp [h1, h2, Ne.symm h2]
          · simp [h1]
          · simp [h1]
        · apply Finset.sum_eq_zero; intro ρ _
          apply Finset.sum_eq_zero; intro y _
          simp [hfx]
  rw [hgroup]
  -- Evaluate the inner fiber sum for every `x : Fin n → Bool`: it equals `p * (2⁻¹)^n`.
  have hfiber : ∀ x : Fin n → Bool,
      ∑ ρ : Restriction n, ∑ y : Fin n → Bool,
          (if ρ i = none ∧ completeAssign ρ y = x then
            restrictPMF p ρ * (2 : ℝ)⁻¹ ^ n else 0) =
        p * (2 : ℝ)⁻¹ ^ n := by
    intro x
    let e : (Restriction n × (Fin n → Bool)) ≃ (Fin n → Option Bool × Bool) :=
      { toFun := fun q j => (q.1 j, q.2 j)
        invFun := fun z => (fun j => (z j).1, fun j => (z j).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    have hsum1 :
        ∑ ρ : Restriction n, ∑ y : Fin n → Bool,
            (if ρ i = none ∧ completeAssign ρ y = x then
              restrictPMF p ρ * (2 : ℝ)⁻¹ ^ n else 0) =
          ∑ z : Fin n → Option Bool × Bool,
            ∏ j : Fin n,
              if (j = i → (z j).1 = none) ∧ (z j).1.getD (z j).2 = x j then
                coordPMF p (z j).1 * (2 : ℝ)⁻¹ else 0 := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ (fun ⟨ρ, y⟩ => ?_)
      have hcond :
          (ρ i = none ∧ completeAssign ρ y = x) ↔
            ∀ j : Fin n, (j = i → ρ j = none) ∧ (ρ j).getD (y j) = x j := by
        constructor
        · rintro ⟨h1, h2⟩ j
          refine ⟨fun hj => hj ▸ h1, congrFun h2 j⟩
        · intro h
          exact ⟨(h i).1 rfl, funext (fun j => (h j).2)⟩
      by_cases hc : ρ i = none ∧ completeAssign ρ y = x
      · rw [ite_eq_left hc]
        have hall := hcond.mp hc
        have hprod :
            ∏ j : Fin n,
                (if (j = i → (e (ρ, y) j).1 = none) ∧ (e (ρ, y) j).1.getD (e (ρ, y) j).2 = x j
                  then coordPMF p (e (ρ, y) j).1 * (2 : ℝ)⁻¹ else 0) =
              ∏ j : Fin n, (coordPMF p (ρ j) * (2 : ℝ)⁻¹) := by
          apply Finset.prod_congr rfl
          intro j _
          simp only [e, Equiv.coe_fn_mk]
          rw [ite_eq_left (hall j)]
        rw [hprod, Finset.prod_mul_distrib]
        simp [restrictPMF]
      · rw [ite_eq_right hc]
        have hnot : ¬∀ j : Fin n, (j = i → ρ j = none) ∧ (ρ j).getD (y j) = x j :=
          fun hall => hc (hcond.mpr hall)
        push Not at hnot
        obtain ⟨j, hj⟩ := hnot
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        simp only [e, Equiv.coe_fn_mk]
        rw [ite_eq_right]
        rintro ⟨h1, h2⟩
        exact hj h1 h2
    rw [hsum1]
    rw [← Fintype.prod_sum (fun (j : Fin n) (ob : Option Bool × Bool) =>
      if (j = i → ob.1 = none) ∧ ob.1.getD ob.2 = x j then
        coordPMF p ob.1 * (2 : ℝ)⁻¹ else 0)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi_term :
        ∑ ob : Option Bool × Bool,
            (if (i = i → ob.1 = none) ∧ ob.1.getD ob.2 = x i then
              coordPMF p ob.1 * (2 : ℝ)⁻¹ else 0) = p * (2 : ℝ)⁻¹ := by
      simpa using single_coord_marginal_free p (x i)
    have hrest :
        ∏ j ∈ Finset.univ.erase i,
            ∑ ob : Option Bool × Bool,
              (if (j = i → ob.1 = none) ∧ ob.1.getD ob.2 = x j then
                coordPMF p ob.1 * (2 : ℝ)⁻¹ else 0) =
          ∏ _j ∈ Finset.univ.erase i, (2 : ℝ)⁻¹ := by
      apply Finset.prod_congr rfl
      intro j hj
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      simpa [hne] using single_coord_marginal p (x j)
    rw [hi_term, hrest, Finset.prod_const]
    have hcard_erase : (Finset.univ.erase i : Finset (Fin n)).card = n - 1 := by
      simp [Finset.card_erase_of_mem]
    rw [hcard_erase]
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ i))
    have hpow : (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (n - 1) = (2 : ℝ)⁻¹ ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    calc
      p * (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (n - 1) = p * ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (n - 1)) := by ring
      _ = p * (2 : ℝ)⁻¹ ^ n := by rw [hpow]
  simp_rw [hfiber]
  unfold coordInf
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> ring

/-- **Exact Random-Restriction Average-Sensitivity Identity (Boppana 1997):**
`𝔼_{ρ ~ R_p}[avgSens(f|_ρ)] = p · avgSens(f)`. -/
theorem avgSens_random_restriction {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → Bool) :
    ∑ ρ : Restriction n, restrictPMF p ρ * avgSens (restrictBool f ρ) = p * avgSens f := by
  simp_rw [avgSens_eq_sum_inf, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact coordInf_random_restriction p f i

/-! ## Section 5: Coordinate Splitting and Decision-Tree Average Sensitivity Bound -/

/-- Fix coordinate `v` of a Boolean function `f` to Boolean constant `b`. -/
def fixCoord {n : ℕ} (f : (Fin n → Bool) → Bool) (v : Fin n) (b : Bool) :
    (Fin n → Bool) → Bool :=
  fun x => f (Function.update x v b)

/-- A function with coordinate `v` fixed has zero influence on `v`. -/
theorem coordInf_fixCoord_self {n : ℕ} (f : (Fin n → Bool) → Bool) (v : Fin n) (b : Bool) :
    coordInf (fixCoord f v b) v = 0 := by
  unfold coordInf fixCoord
  have h : ∀ x : Fin n → Bool,
      Function.update (flipBit x v) v b = Function.update x v b := by
    intro x; funext j; by_cases hj : j = v <;> simp [flipBit, hj]
  simp [h]

/-- For `j ≠ v`, `Inf_j(f) = (Inf_j(f|_{x_v=false}) + Inf_j(f|_{x_v=true})) / 2`. -/
theorem coordInf_eq_avg_fixCoord {n : ℕ} (f : (Fin n → Bool) → Bool) {v j : Fin n} (hj : j ≠ v) :
    coordInf f j = (coordInf (fixCoord f v false) j + coordInf (fixCoord f v true) j) / 2 := by
  -- For each `b`, inputs with `x v = b` contribute half of `coordInf (fixCoord f v b) j`.
  have hhalf : ∀ b : Bool,
      2 * (Finset.univ.filter (fun x : Fin n → Bool =>
            x v = b ∧ f (flipBit x j) ≠ f x)).card =
        (Finset.univ.filter (fun x : Fin n → Bool =>
            fixCoord f v b (flipBit x j) ≠ fixCoord f v b x)).card := by
    intro b
    have hsplit :
        (Finset.univ.filter (fun x : Fin n → Bool =>
            fixCoord f v b (flipBit x j) ≠ fixCoord f v b x)).card =
          (Finset.univ.filter (fun x : Fin n → Bool =>
            x v = b ∧ fixCoord f v b (flipBit x j) ≠ fixCoord f v b x)).card +
          (Finset.univ.filter (fun x : Fin n → Bool =>
            x v = !b ∧ fixCoord f v b (flipBit x j) ≠ fixCoord f v b x)).card := by
      have h := (Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter (fun x : Fin n → Bool =>
            fixCoord f v b (flipBit x j) ≠ fixCoord f v b x))
        (p := fun x => x v = b)).symm
      rw [h]
      congr 1
      · congr 1; ext x; simp [and_comm]
      · congr 1; ext x; cases b <;> cases hx : x v <;> simp [hx, and_comm]
    have h1 :
        Finset.univ.filter (fun x : Fin n → Bool =>
            x v = b ∧ fixCoord f v b (flipBit x j) ≠ fixCoord f v b x) =
          Finset.univ.filter (fun x : Fin n → Bool =>
            x v = b ∧ f (flipBit x j) ≠ f x) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [fixCoord]
      refine and_congr_right (fun hxv => ?_)
      have hu1 : Function.update x v b = x := by
        funext k; by_cases hk : k = v; subst hk; simp [hxv]; simp [hk]
      have hu2 : Function.update (flipBit x j) v b = flipBit x j := by
        funext k; by_cases hk : k = v
        · subst hk; simp [flipBit, hj.symm, hxv]
        · simp [hk]
      rw [hu1, hu2]
    have h2 :
        (Finset.univ.filter (fun x : Fin n → Bool =>
            x v = !b ∧ fixCoord f v b (flipBit x j) ≠ fixCoord f v b x)).card =
          (Finset.univ.filter (fun x : Fin n → Bool =>
            x v = b ∧ fixCoord f v b (flipBit x j) ≠ fixCoord f v b x)).card := by
      have hupd1 : ∀ x : Fin n → Bool,
          fixCoord f v b (flipBit x v) = fixCoord f v b x := by
        intro x; unfold fixCoord; congr 1; funext k
        by_cases hk : k = v <;> simp [flipBit, hk]
      have hupd2 : ∀ x : Fin n → Bool,
          fixCoord f v b (flipBit (flipBit x v) j) = fixCoord f v b (flipBit x j) := by
        intro x; unfold fixCoord; congr 1; funext k
        by_cases hk : k = v
        · simp [hk]
        · by_cases hkj : k = j
          · subst hkj; simp [flipBit, hk]
          · simp [flipBit, hk, hkj]
      refine Finset.card_bij (fun x _ => flipBit x v) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [hupd1, hupd2, flipBit_self, hx.1, Bool.not_not]
        exact ⟨rfl, hx.2⟩
      · intro x₁ _ x₂ _ heq
        have := congrArg (fun y => flipBit y v) heq
        simpa using this
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨flipBit y v, ?_, flipBit_invol y v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hupd1, hupd2, flipBit_self, hy.1]
        exact ⟨rfl, hy.2⟩
    rw [hsplit, h2, h1, two_mul]
  have hsum :
      (Finset.univ.filter (fun x : Fin n → Bool => f (flipBit x j) ≠ f x)).card =
        (Finset.univ.filter (fun x : Fin n → Bool =>
            x v = false ∧ f (flipBit x j) ≠ f x)).card +
        (Finset.univ.filter (fun x : Fin n → Bool =>
            x v = true ∧ f (flipBit x j) ≠ f x)).card := by
    have h := (Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun x : Fin n → Bool => f (flipBit x j) ≠ f x))
      (p := fun x => x v = false)).symm
    rw [h]
    congr 1
    · congr 1; ext x; simp [and_comm]
    · congr 1; ext x; cases hx : x v <;> simp [hx, and_comm]
  have hnat :
      2 * (Finset.univ.filter (fun x : Fin n → Bool => f (flipBit x j) ≠ f x)).card =
        (Finset.univ.filter (fun x : Fin n → Bool =>
            fixCoord f v false (flipBit x j) ≠ fixCoord f v false x)).card +
        (Finset.univ.filter (fun x : Fin n → Bool =>
            fixCoord f v true (flipBit x j) ≠ fixCoord f v true x)).card := by
    rw [hsum, mul_add, hhalf false, hhalf true]
  have hreal :
      2 * ((Finset.univ.filter (fun x : Fin n → Bool => f (flipBit x j) ≠ f x)).card : ℝ) =
        ((Finset.univ.filter (fun x : Fin n → Bool =>
            fixCoord f v false (flipBit x j) ≠ fixCoord f v false x)).card : ℝ) +
        ((Finset.univ.filter (fun x : Fin n → Bool =>
            fixCoord f v true (flipBit x j) ≠ fixCoord f v true x)).card : ℝ) := by
    exact_mod_cast hnat
  unfold coordInf
  linarith [congrArg (fun z : ℝ => (2 : ℝ)⁻¹ ^ n * z) hreal]

/-- **Coordinate-splitting identity:**
`avgSens f = coordInf f v + (avgSens (fixCoord f v false) + avgSens (fixCoord f v true)) / 2`. -/
theorem avgSens_split_coord {n : ℕ} (f : (Fin n → Bool) → Bool) (v : Fin n) :
    avgSens f =
      coordInf f v + (avgSens (fixCoord f v false) + avgSens (fixCoord f v true)) / 2 := by
  rw [avgSens_eq_sum_inf f, avgSens_eq_sum_inf (fixCoord f v false),
    avgSens_eq_sum_inf (fixCoord f v true)]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
  rw [← Finset.add_sum_erase Finset.univ (fun j => coordInf (fixCoord f v false) j)
    (Finset.mem_univ v)]
  rw [← Finset.add_sum_erase Finset.univ (fun j => coordInf (fixCoord f v true) j)
    (Finset.mem_univ v)]
  rw [coordInf_fixCoord_self, coordInf_fixCoord_self, zero_add, zero_add]
  congr 1
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  exact coordInf_eq_avg_fixCoord f (Finset.ne_of_mem_erase hj)

/-- Binary decision tree over `n` Boolean variables (`lo` = `false` branch, `hi` = `true` branch). -/
inductive DTree (n : ℕ) : Type
  | leaf (b : Bool) : DTree n
  | branch (v : Fin n) (lo hi : DTree n) : DTree n
  deriving DecidableEq

/-- Evaluate a `DTree n` on assignment `x`. -/
def DTree.eval {n : ℕ} : DTree n → (Fin n → Bool) → Bool
  | .leaf b, _ => b
  | .branch v lo hi, x => if x v then hi.eval x else lo.eval x

/-- Worst-case depth of a `DTree n`. -/
def DTree.depth {n : ℕ} : DTree n → ℕ
  | .leaf _ => 0
  | .branch _ lo hi => 1 + max lo.depth hi.depth

/-- Number of nodes in a `DTree n` (used for well-founded recursion under restriction). -/
def DTree.size {n : ℕ} : DTree n → ℕ
  | .leaf _ => 1
  | .branch _ lo hi => 1 + lo.size + hi.size

/-- Negate all leaf outputs of a `DTree n`. -/
def DTree.neg {n : ℕ} : DTree n → DTree n
  | .leaf b => .leaf (!b)
  | .branch v lo hi => .branch v lo.neg hi.neg

/-- `DTree.neg` negates the evaluated Boolean output. -/
theorem DTree.eval_neg {n : ℕ} : ∀ (t : DTree n) (x : Fin n → Bool),
    t.neg.eval x = !(t.eval x)
  | .leaf _, _ => rfl
  | .branch v lo hi, x => by
      simp only [DTree.neg, DTree.eval]
      cases x v <;> simp [DTree.eval_neg]

/-- `DTree.neg` preserves depth. -/
theorem DTree.depth_neg {n : ℕ} : ∀ t : DTree n, t.neg.depth = t.depth
  | .leaf _ => rfl
  | .branch _ lo hi => by simp [DTree.neg, DTree.depth, depth_neg lo, depth_neg hi]

/-- Restrict a `DTree n` by a partial restriction `ρ`, collapsing fixed queries. -/
def DTree.restrict {n : ℕ} (ρ : Restriction n) : DTree n → DTree n
  | .leaf b => .leaf b
  | .branch v lo hi =>
      match ρ v with
      | none => .branch v (lo.restrict ρ) (hi.restrict ρ)
      | some false => lo.restrict ρ
      | some true => hi.restrict ρ

/-- Semantics of `DTree.restrict`. -/
theorem DTree.eval_restrict {n : ℕ} (ρ : Restriction n) (y : Fin n → Bool) :
    ∀ t : DTree n, (t.restrict ρ).eval y = t.eval (completeAssign ρ y)
  | .leaf _ => rfl
  | .branch v lo hi => by
      cases hρ : ρ v with
      | none =>
          simp only [DTree.restrict, hρ, DTree.eval, completeAssign, Option.getD_none]
          cases y v <;> simp [eval_restrict ρ y]
      | some b =>
          cases b <;> simp [DTree.restrict, hρ, DTree.eval, completeAssign, eval_restrict ρ y]

/-- `DTree.restrict` never increases depth. -/
theorem DTree.depth_restrict_le {n : ℕ} (ρ : Restriction n) :
    ∀ t : DTree n, (t.restrict ρ).depth ≤ t.depth
  | .leaf _ => Nat.le_refl 0
  | .branch v lo hi => by
      simp only [DTree.restrict, DTree.depth]
      cases ρ v with
      | none =>
          simp only [DTree.depth]
          have h1 := depth_restrict_le ρ lo
          have h2 := depth_restrict_le ρ hi
          omega
      | some b =>
          cases b
          · exact (depth_restrict_le ρ lo).trans (by omega)
          · exact (depth_restrict_le ρ hi).trans (by omega)

/-- `DTree.restrict` never increases node count `size`. -/
theorem DTree.size_restrict_le {n : ℕ} (ρ : Restriction n) :
    ∀ t : DTree n, (t.restrict ρ).size ≤ t.size
  | .leaf _ => Nat.le_refl 1
  | .branch v lo hi => by
      simp only [DTree.restrict, DTree.size]
      cases ρ v with
      | none =>
          simp only [DTree.size]
          have h1 := size_restrict_le ρ lo
          have h2 := size_restrict_le ρ hi
          omega
      | some b =>
          cases b
          · exact (size_restrict_le ρ lo).trans (by omega)
          · exact (size_restrict_le ρ hi).trans (by omega)

/-- Number of queries made by `t` on input `x` (root-to-leaf path length on `x`). -/
def DTree.evalDepth {n : ℕ} : DTree n → (Fin n → Bool) → ℕ
  | .leaf _, _ => 0
  | .branch v lo hi, x => 1 + if x v then hi.evalDepth x else lo.evalDepth x

/-- Average leaf depth `d_avg(t) = 𝔼_x[evalDepth t x]` of a decision tree `t`. -/
noncomputable def DTree.avgDepth {n : ℕ} (t : DTree n) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, (t.evalDepth x : ℝ)

/-- On every input `x`, `t.evalDepth x ≤ t.depth`. -/
theorem DTree.evalDepth_le_depth {n : ℕ} : ∀ (t : DTree n) (x : Fin n → Bool),
    t.evalDepth x ≤ t.depth
  | .leaf _, _ => Nat.le_refl 0
  | .branch v lo hi, x => by
      simp only [DTree.evalDepth, DTree.depth]
      split_ifs
      · exact Nat.add_le_add_left ((evalDepth_le_depth hi x).trans (Nat.le_max_right _ _)) 1
      · exact Nat.add_le_add_left ((evalDepth_le_depth lo x).trans (Nat.le_max_left _ _)) 1

/-- Average leaf depth is at most worst-case depth: `t.avgDepth ≤ t.depth`. -/
theorem DTree.avgDepth_le_depth {n : ℕ} (t : DTree n) :
    t.avgDepth ≤ (t.depth : ℝ) := by
  unfold DTree.avgDepth
  calc
    (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, (t.evalDepth x : ℝ)
        ≤ (2 : ℝ)⁻¹ ^ n * ∑ _x : Fin n → Bool, (t.depth : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum (fun x _ => by exact_mod_cast t.evalDepth_le_depth x)
    _ = (2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ n * (t.depth : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, card_boolFun, nsmul_eq_mul]; push_cast; rfl
    _ = (t.depth : ℝ) := by
          rw [← mul_assoc, ← mul_pow]; norm_num

/-- Restriction never increases `evalDepth` on assignments consistent with `ρ`. -/
theorem DTree.evalDepth_restrict_le {n : ℕ} (ρ : Restriction n) :
    ∀ (t : DTree n) (x : Fin n → Bool),
      (t.restrict ρ).evalDepth x ≤ t.evalDepth (completeAssign ρ x)
  | .leaf _, _ => Nat.le_refl 0
  | .branch v lo hi, x => by
      cases hρ : ρ v with
      | none =>
          simp only [DTree.restrict, hρ, DTree.evalDepth, completeAssign, Option.getD_none]
          split_ifs
          · exact Nat.add_le_add_left (evalDepth_restrict_le ρ hi x) 1
          · exact Nat.add_le_add_left (evalDepth_restrict_le ρ lo x) 1
      | some b =>
          cases b <;>
            simp only [DTree.restrict, hρ, DTree.evalDepth, completeAssign, Option.getD_some,
              Bool.false_eq_true, ↓reduceIte]
          · exact (evalDepth_restrict_le ρ lo x).trans (Nat.le_add_left _ 1)
          · exact (evalDepth_restrict_le ρ hi x).trans (Nat.le_add_left _ 1)

/-- Fixing coordinate `v` to `b` via restriction makes `evalDepth` independent of `x v`. -/
private theorem evalDepth_restrict_single_indep {n : ℕ} (t : DTree n) (v : Fin n) (b : Bool)
    (x : Fin n → Bool) :
    let ρ : Restriction n := fun i => if i = v then some b else none
    (t.restrict ρ).evalDepth (flipBit x v) = (t.restrict ρ).evalDepth x := by
  intro ρ
  induction t with
  | leaf _ => rfl
  | branch w lo hi ihlo ihhi =>
      by_cases hw : w = v
      · subst hw
        cases b <;> simpa [DTree.restrict, ρ] using (by first | exact ihlo | exact ihhi)
      · have hρw : ρ w = none := by simp [ρ, hw]
        simp only [DTree.restrict, hρw, DTree.evalDepth, flipBit_ne x hw]
        split_ifs
        · exact congrArg (1 + ·) ihhi
        · exact congrArg (1 + ·) ihlo

/-- **Decision-Tree Average Sensitivity Bound:**
For every binary decision tree `t`, `avgSens t.eval ≤ t.avgDepth`. -/
theorem DTree.avgSens_le_avgDepth {n : ℕ} :
    ∀ (s : ℕ) (t : DTree n), t.size ≤ s → avgSens t.eval ≤ t.avgDepth
  | 0, .leaf _, hs => by simp [DTree.size] at hs
  | 0, .branch _ _ _, hs => by simp [DTree.size] at hs
  | _ + 1, .leaf b, _ => by simp [DTree.eval, avgSens_const, DTree.avgDepth, DTree.evalDepth]
  | s + 1, .branch v lo hi, hs => by
      simp only [DTree.size] at hs
      let ρ0 : Restriction n := fun i => if i = v then some false else none
      let ρ1 : Restriction n := fun i => if i = v then some true else none
      let t0 : DTree n := lo.restrict ρ0
      let t1 : DTree n := hi.restrict ρ1
      have hs0 : t0.size ≤ s := (DTree.size_restrict_le ρ0 lo).trans (by omega)
      have hs1 : t1.size ≤ s := (DTree.size_restrict_le ρ1 hi).trans (by omega)
      have ih0 : avgSens t0.eval ≤ t0.avgDepth := DTree.avgSens_le_avgDepth s t0 hs0
      have ih1 : avgSens t1.eval ≤ t1.avgDepth := DTree.avgSens_le_avgDepth s t1 hs1
      have hfix0 : fixCoord (DTree.branch v lo hi).eval v false = t0.eval := by
        funext x
        simp only [fixCoord, DTree.eval, Function.update_self, Bool.false_eq_true, ↓reduceIte,
          t0, DTree.eval_restrict]
        congr 1; funext i; by_cases hi : i = v
        · subst hi; simp [completeAssign, ρ0]
        · simp [completeAssign, ρ0, hi]
      have hfix1 : fixCoord (DTree.branch v lo hi).eval v true = t1.eval := by
        funext x
        simp only [fixCoord, DTree.eval, Function.update_self, ↓reduceIte, t1, DTree.eval_restrict]
        congr 1; funext i; by_cases hi : i = v
        · subst hi; simp [completeAssign, ρ1]
        · simp [completeAssign, ρ1, hi]
      have hsplit := avgSens_split_coord (DTree.branch v lo hi).eval v
      rw [hfix0, hfix1] at hsplit
      have hinf : coordInf (DTree.branch v lo hi).eval v ≤ 1 := coordInf_le_one _ v
      -- Relate `(t0.avgDepth + t1.avgDepth) / 2` to `(branch v lo hi).avgDepth`.
      have hsum_half : ∀ (u : DTree n) (b : Bool),
          let ρ : Restriction n := fun i => if i = v then some b else none
          ∑ x : Fin n → Bool, ((u.restrict ρ).evalDepth x : ℝ) ≤
            2 * ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = b),
              (u.evalDepth x : ℝ) := by
        intro u b ρ
        have hpart :
            ∑ x : Fin n → Bool, ((u.restrict ρ).evalDepth x : ℝ) =
              (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = b),
                ((u.restrict ρ).evalDepth x : ℝ)) +
              (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = !b),
                ((u.restrict ρ).evalDepth x : ℝ)) := by
          have h := (Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun x : Fin n → Bool => x v = b)
            (fun x => ((u.restrict ρ).evalDepth x : ℝ))).symm
          rw [h]
          congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
          ext x; cases b <;> cases hx : x v <;> simp [hx]
        have hsym :
            ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = !b),
                ((u.restrict ρ).evalDepth x : ℝ) =
              ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = b),
                ((u.restrict ρ).evalDepth x : ℝ) := by
          refine Finset.sum_bij (fun x _ => flipBit x v) ?_ ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rw [flipBit_self, hx, Bool.not_not]
          · intro x₁ _ x₂ _ heq
            have := congrArg (fun y => flipBit y v) heq
            simpa using this
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            exact ⟨flipBit y v, by simp [hy], flipBit_invol y v⟩
          · intro x _
            exact_mod_cast (evalDepth_restrict_single_indep u v b x).symm
        rw [hpart, hsym, ← two_mul]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum
        intro x hx
        have hxv : x v = b := (Finset.mem_filter.mp hx).2
        have hcomp : completeAssign ρ x = x := by
          funext i; by_cases hi : i = v
          · subst hi; simp [completeAssign, ρ, hxv]
          · simp [completeAssign, ρ, hi]
        have hle := DTree.evalDepth_restrict_le ρ u x
        rw [hcomp] at hle
        exact_mod_cast hle
      have h0 := hsum_half lo false
      have h1 := hsum_half hi true
      have havg_eq :
          (DTree.branch v lo hi).avgDepth =
            1 + (2 : ℝ)⁻¹ ^ n *
              ((∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = false),
                  (lo.evalDepth x : ℝ)) +
                (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = true),
                  (hi.evalDepth x : ℝ))) := by
        unfold DTree.avgDepth
        have hsum_br :
            ∑ x : Fin n → Bool, ((DTree.branch v lo hi).evalDepth x : ℝ) =
              (2 : ℝ) ^ n +
                ((∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = false),
                    (lo.evalDepth x : ℝ)) +
                  (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = true),
                    (hi.evalDepth x : ℝ))) := by
          simp_rw [DTree.evalDepth, Nat.cast_add, Nat.cast_one]
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_const, Finset.card_univ, card_boolFun, nsmul_eq_mul, mul_one]
            norm_cast
          · have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun x : Fin n → Bool => x v = false)
              (fun x => ((if x v then hi.evalDepth x else lo.evalDepth x : ℕ) : ℝ))).symm
            rw [hpart]
            congr 1
            · apply Finset.sum_congr rfl
              intro x hx
              have hxv : x v = false := (Finset.mem_filter.mp hx).2
              simp [hxv]
            · have hf : Finset.univ.filter (fun x : Fin n → Bool => ¬x v = false) =
                  Finset.univ.filter (fun x : Fin n → Bool => x v = true) := by
                ext x; simp
              rw [hf]
              apply Finset.sum_congr rfl
              intro x hx
              have hxv : x v = true := (Finset.mem_filter.mp hx).2
              simp [hxv]
        rw [hsum_br, mul_add]
        have hinv : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
        rw [hinv]
      have havg_bound : (t0.avgDepth + t1.avgDepth) / 2 ≤
          (2 : ℝ)⁻¹ ^ n *
            ((∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = false),
                (lo.evalDepth x : ℝ)) +
              (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = true),
                (hi.evalDepth x : ℝ))) := by
        unfold DTree.avgDepth
        have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n := by positivity
        nlinarith
      linarith

/-- Every decision tree `t` satisfies `avgSens t.eval ≤ t.avgDepth`. -/
theorem avgSens_le_avgDepth {n : ℕ} (t : DTree n) : avgSens t.eval ≤ t.avgDepth :=
  DTree.avgSens_le_avgDepth t.size t (Nat.le_refl _)

/-- Every decision tree `t` satisfies `avgSens t.eval ≤ t.depth`. -/
theorem avgSens_le_depth {n : ℕ} (t : DTree n) : avgSens t.eval ≤ (t.depth : ℝ) :=
  (avgSens_le_avgDepth t).trans t.avgDepth_le_depth

end PNP.Boppana97AverageSensitivityCore
