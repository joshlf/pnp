/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Hastad98RestrictionShrink2Core

/-!
# Generalized `p`-Noise Khrapchenko Bound and De Morgan Formula Noise Stability

This module formalizes Sections 3 and 4 of Anat Ganor, Ilan Komargodski, Troy Lee, and Ran Raz,
*On the Noise Stability of Small De Morgan Formulas*, Electronic Colloquium on Computational
Complexity (ECCC), Report No. 174, Revision #1 (2013),
`https://eccc.weizmann.ac.il/report/2012/174/` (subsuming the December 2012 original report by
Ganor, Komargodski, and Raz), building on the `DMFormula` and weighted Khrapchenko
infrastructure in `PNP.Hastad98RestrictionShrink2Core`.

## Main Components

1. **Hamming Distance and `p`-Noise Kernel (`Section 1`):**
   - Defines `hammingWeight`, `hammingDist`, `khrapchenkoPairs`, and the `p`-noise transition
     kernels `noiseKernel` (over `ℝ`) and `noiseKernelRat` (over `ℚ`), adhering to standard `0^0 = 1`
     so `p = 0` and `p = 1` behave consistently across `Lemma 3.4` and `Theorem 3.2`.
   - Establishes the coordinatewise product factorization `noiseKernel_eq_prod` and exact row
     normalization `sum_noiseKernel_eq_one` for all `p`.
2. **Generalized `p`-Noise Khrapchenko Measure (`Section 2`):**
   - Defines `Hp` (`H_p(A, B)`) and `HpRat`, proves `Lemma 3.4` (`Hp_self_eq`, `Hp_self_ge`, plus
     the `p = 1` boundary witness `lemma34_p_eq_one_witness` verifying `0^0 = 1`), and proves
     `Theorem 3.2` in division-free form (`generalized_khrapchenko_dmFormula`:
     `H_p(A, B)² ≤ p² · L(φ) · |A| · |B|` for all `p ∈ [0, 1]` and arbitrary `A, B`) as well as
     quotient form `Kp ≤ L*(f)` (`Kp_le_minLeafSize`).
   - Proves the `p → 0⁺` limit specialization (`Remark 3.3`: `Hp_div_p_tendsto_khrapchenko` and
     `Kp_tendsto_classicalKhrapchenko`) recovering the classical Khrapchenko bound
     (`classicalKhrapchenko_le_minLeafSize`) alongside `weighted_khrapchenko_dmFormula`.
3. **Unconditional De Morgan Noise-Stability Lower Bounds (`Section 3`):**
   - Defines `ns_p` (`NS_p(f)`) and `ns_p_rat`, proves `Lemma 4.1` (`ns_p_ge_of_partition` and
     exact `ns_p_eq_of_full_partition`), `Theorem 1.2` (`ns_p_ge_of_dmFormula`,
     `ns_p_ge_of_minLeafSize`, and rational squared bound `ns_p_rat_sq_sub_le`), the partial-subset
     extension `ns_p_subset_ge` (original Section 3 `Theorem 3.1`), and literal tightness
     `ns_p_lit_eq_one_sub_p`.
-/

namespace PNP.DeMorganGeneralizedKhrapchenkoCore

open scoped BigOperators
open Filter Topology
open PNP.Hastad98FormulaShrinkCore
open PNP.Hastad98RestrictionShrink2Core

/-! ## Section 1: Hamming Distance and `p`-Noise Kernel (`ℝ` and `ℚ`) -/

section NoiseKernel

/-- Hamming weight `wt(x)` of a Boolean vector `x : Fin n → Bool`. -/
def hammingWeight {n : Nat} (x : Fin n → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

/-- Hamming distance `Δ(x, y)` between Boolean vectors `x, y : Fin n → Bool`. -/
def hammingDist {n : Nat} (x y : Fin n → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin n => x i ≠ y i).card

/-- Hamming distance is symmetric. -/
theorem hammingDist_symm {n : Nat} (x y : Fin n → Bool) :
    hammingDist x y = hammingDist y x := by
  unfold hammingDist
  congr 1; ext i; simp [ne_comm]

/-- Hamming distance is zero iff `x = y`. -/
@[simp] theorem hammingDist_eq_zero_iff {n : Nat} (x y : Fin n → Bool) :
    hammingDist x y = 0 ↔ x = y := by
  unfold hammingDist
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i; by_contra hne; exact h (Finset.mem_univ i) hne
  · intro h i _ hne; exact hne (congrFun h i)

/-- Hamming distance between identical vectors is zero. -/
@[simp] theorem hammingDist_self {n : Nat} (x : Fin n → Bool) : hammingDist x x = 0 :=
  (hammingDist_eq_zero_iff x x).mpr rfl

/-- Hamming distance is bounded above by `n`. -/
theorem hammingDist_le {n : Nat} (x y : Fin n → Bool) : hammingDist x y ≤ n := by
  unfold hammingDist
  exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- Hamming distance equals the Hamming weight of the bitwise XOR `x ⊕ y`. -/
theorem hammingDist_eq_weight_xor {n : Nat} (x y : Fin n → Bool) :
    hammingDist x y = hammingWeight (fun i => xor (x i) (y i)) := by
  unfold hammingDist hammingWeight
  congr 1; ext i
  cases x i <;> cases y i <;> simp

/-- Hamming distance equals `1` iff `HammingOne x y`. -/
theorem hammingDist_eq_one_iff {n : Nat} (x y : Fin n → Bool) :
    hammingDist x y = 1 ↔ HammingOne x y := by
  constructor
  · intro h
    unfold hammingDist at h
    rw [Finset.card_eq_one] at h
    rcases h with ⟨i, hi⟩
    refine ⟨i, funext fun j => ?_⟩
    by_cases hij : j = i
    · subst hij
      have hmem : j ∈ Finset.univ.filter (fun k => x k ≠ y k) := by rw [hi]; simp
      have hne : x j ≠ y j := (Finset.mem_filter.mp hmem).2
      simp only [flipBit_self]
      cases hx : x j <;> cases hy : y j <;> simp_all
    · have hnot : j ∉ Finset.univ.filter (fun k => x k ≠ y k) := by rw [hi]; simp [hij]
      have heq : x j = y j := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      rw [flipBit_of_ne x hij, heq]
  · rintro ⟨i, rfl⟩
    unfold hammingDist
    rw [Finset.card_eq_one]
    refine ⟨i, Finset.ext fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hij : j = i
    · subst hij; rw [flipBit_self]; cases x j <;> simp
    · simp [flipBit_of_ne x hij, hij]

/-- Set of Hamming-1 boundary pairs `(a, b) ∈ A ×ˢ B` used in classical Khrapchenko. -/
def khrapchenkoPairs {n : Nat} (A B : Finset (Fin n → Bool)) :
    Finset ((Fin n → Bool) × (Fin n → Bool)) :=
  (A ×ˢ B).filter fun ab => hammingDist ab.1 ab.2 = 1

/-- Real `p`-noise transition probability `p^{Δ(x,y)} (1 - p)^{n - Δ(x,y)}` (`0^0 = 1`). -/
def noiseKernel {n : Nat} (p : ℝ) (x y : Fin n → Bool) : ℝ :=
  p ^ hammingDist x y * (1 - p) ^ (n - hammingDist x y)

/-- Rational `p`-noise transition probability `p^{Δ(x,y)} (1 - p)^{n - Δ(x,y)}` (`0^0 = 1`). -/
def noiseKernelRat {n : Nat} (p : ℚ) (x y : Fin n → Bool) : ℚ :=
  p ^ hammingDist x y * (1 - p) ^ (n - hammingDist x y)

/-- Casting `noiseKernelRat` to `ℝ` equals `noiseKernel`. -/
@[simp] theorem noiseKernelRat_cast {n : Nat} (p : ℚ) (x y : Fin n → Bool) :
    (noiseKernelRat p x y : ℝ) = noiseKernel (p : ℝ) x y := by
  simp [noiseKernelRat, noiseKernel]

/-- Symmetry of `noiseKernel`. -/
theorem noiseKernel_symm {n : Nat} (p : ℝ) (x y : Fin n → Bool) :
    noiseKernel p x y = noiseKernel p y x := by
  simp only [noiseKernel, hammingDist_symm]

/-- Symmetry of `noiseKernelRat`. -/
theorem noiseKernelRat_symm {n : Nat} (p : ℚ) (x y : Fin n → Bool) :
    noiseKernelRat p x y = noiseKernelRat p y x := by
  simp only [noiseKernelRat, hammingDist_symm]

/-- Nonnegativity of `noiseKernel` for `p ∈ [0, 1]`. -/
theorem noiseKernel_nonneg {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : Fin n → Bool) : 0 ≤ noiseKernel p x y := by
  unfold noiseKernel; positivity

/-- Nonnegativity of `noiseKernelRat` for `p ∈ [0, 1]`. -/
theorem noiseKernelRat_nonneg {n : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : Fin n → Bool) : 0 ≤ noiseKernelRat p x y := by
  unfold noiseKernelRat; positivity

/-- Product factorization of `noiseKernel` over coordinates `i : Fin n` (valid for all `p : ℝ`). -/
theorem noiseKernel_eq_prod {n : Nat} (p : ℝ) (x y : Fin n → Bool) :
    noiseKernel p x y = ∏ i : Fin n, (if x i ≠ y i then p else 1 - p) := by
  let S : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ y i
  have hdisj : Disjoint S Sᶜ := disjoint_compl_right
  have huniv : S ∪ Sᶜ = Finset.univ := Finset.union_compl S
  have hprod : (∏ i : Fin n, (if x i ≠ y i then p else 1 - p)) =
      (∏ i ∈ S, (if x i ≠ y i then p else 1 - p)) *
      (∏ i ∈ Sᶜ, (if x i ≠ y i then p else 1 - p)) := by
    rw [← Finset.prod_union hdisj, huniv]
  have h1 : (∏ i ∈ S, (if x i ≠ y i then p else 1 - p)) = p ^ S.card := by
    trans (∏ _i ∈ S, p)
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [(Finset.mem_filter.mp hi).2]
    · simp
  have h2 : (∏ i ∈ Sᶜ, (if x i ≠ y i then p else 1 - p)) = (1 - p) ^ Sᶜ.card := by
    trans (∏ _i ∈ Sᶜ, (1 - p))
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hnot : ¬(x i ≠ y i) := by
        intro hne
        exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [hnot]
    · simp
  have hcard : Sᶜ.card = n - hammingDist x y := by
    rw [Finset.card_compl, Fintype.card_fin]; rfl
  rw [hprod, h1, h2, hcard]
  rfl

/-- Product factorization of `noiseKernelRat` over coordinates `i : Fin n`. -/
theorem noiseKernelRat_eq_prod {n : Nat} (p : ℚ) (x y : Fin n → Bool) :
    noiseKernelRat p x y = ∏ i : Fin n, (if x i ≠ y i then p else 1 - p) := by
  let S : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ y i
  have hdisj : Disjoint S Sᶜ := disjoint_compl_right
  have huniv : S ∪ Sᶜ = Finset.univ := Finset.union_compl S
  have hprod : (∏ i : Fin n, (if x i ≠ y i then p else 1 - p)) =
      (∏ i ∈ S, (if x i ≠ y i then p else 1 - p)) *
      (∏ i ∈ Sᶜ, (if x i ≠ y i then p else 1 - p)) := by
    rw [← Finset.prod_union hdisj, huniv]
  have h1 : (∏ i ∈ S, (if x i ≠ y i then p else 1 - p)) = p ^ S.card := by
    trans (∏ _i ∈ S, p)
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [(Finset.mem_filter.mp hi).2]
    · simp
  have h2 : (∏ i ∈ Sᶜ, (if x i ≠ y i then p else 1 - p)) = (1 - p) ^ Sᶜ.card := by
    trans (∏ _i ∈ Sᶜ, (1 - p))
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hnot : ¬(x i ≠ y i) := by
        intro hne
        exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [hnot]
    · simp
  have hcard : Sᶜ.card = n - hammingDist x y := by
    rw [Finset.card_compl, Fintype.card_fin]; rfl
  rw [hprod, h1, h2, hcard]
  rfl

/-- At `p = 0`, `noiseKernel 0 x y` is `1` if `x = y` and `0` otherwise (`0^0 = 1`). -/
@[simp] theorem noiseKernel_zero {n : Nat} (x y : Fin n → Bool) :
    noiseKernel 0 x y = if x = y then 1 else 0 := by
  rw [noiseKernel_eq_prod]
  by_cases h : x = y
  · subst h; simp
  · have hne : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hne with ⟨i, hi⟩
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- At `p = 1`, `noiseKernel 1 x y` is `1` if `x` and `y` disagree on all bits (`0^0 = 1`). -/
@[simp] theorem noiseKernel_one {n : Nat} (x y : Fin n → Bool) :
    noiseKernel 1 x y = if ∀ i : Fin n, x i ≠ y i then 1 else 0 := by
  rw [noiseKernel_eq_prod]
  by_cases h : ∀ i : Fin n, x i ≠ y i
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    rcases h with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Sum of `∏ i, g i (y i)` over all `y : Fin n → Bool` factors into `∏ i, (g i false + g i true)`. -/
theorem sum_pi_bool_prod {R : Type*} [CommSemiring R] {n : Nat} (g : Fin n → Bool → R) :
    (∑ y : Fin n → Bool, ∏ i : Fin n, g i (y i)) =
      ∏ i : Fin n, (g i false + g i true) := by
  rw [← Fintype.prod_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [add_comm]

/-- For every `p : ℝ` and `x : Fin n → Bool`, `∑ y, noiseKernel p x y = 1`. -/
@[simp] theorem sum_noiseKernel_eq_one {n : Nat} (p : ℝ) (x : Fin n → Bool) :
    (∑ y : Fin n → Bool, noiseKernel p x y) = 1 := by
  simp_rw [noiseKernel_eq_prod]
  rw [sum_pi_bool_prod (fun i b => if x i ≠ b then p else 1 - p)]
  trans (∏ _i : Fin n, (1 : ℝ))
  · refine Finset.prod_congr rfl fun i _ => ?_
    cases x i <;> simp
  · simp

/-- For every `p : ℚ` and `x : Fin n → Bool`, `∑ y, noiseKernelRat p x y = 1`. -/
@[simp] theorem sum_noiseKernelRat_eq_one {n : Nat} (p : ℚ) (x : Fin n → Bool) :
    (∑ y : Fin n → Bool, noiseKernelRat p x y) = 1 := by
  simp_rw [noiseKernelRat_eq_prod]
  rw [sum_pi_bool_prod (fun i b => if x i ≠ b then p else 1 - p)]
  trans (∏ _i : Fin n, (1 : ℚ))
  · refine Finset.prod_congr rfl fun i _ => ?_
    cases x i <;> simp
  · simp

/-- Single-coordinate fixed marginal sum: fixing `y i = !(x i)` sums `noiseKernel p x y` to `p`. -/
theorem sum_noiseKernel_ne_at {n : Nat} (p : ℝ) (x : Fin n → Bool) (i : Fin n) :
    (∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y i = !x i), noiseKernel p x y) = p := by
  let g : Fin n → Bool → ℝ := fun j b =>
    if j = i then (if b = !x i then p else 0) else (if x j ≠ b then p else 1 - p)
  have heq : ∀ y : Fin n → Bool,
      (if y i = !x i then noiseKernel p x y else 0) = ∏ j : Fin n, g j (y j) := by
    intro y
    rw [noiseKernel_eq_prod]
    by_cases hy : y i = !x i
    · simp only [hy, ↓reduceIte]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hne : x i ≠ y i := by rw [hy]; cases x i <;> simp
      have hgi : g i (y i) = p := by simp [g, hy]
      have hite : (if x i ≠ y i then p else 1 - p) = p :=
        ite_eq_left_iff.mpr fun h => absurd hne h
      rw [hgi, hite]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [g, hji]
    · simp only [hy, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hy])
  rw [Finset.sum_filter]
  simp_rw [heq, sum_pi_bool_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hhead : g i false + g i true = p := by
    dsimp only [g]; cases x i <;> simp
  have htail : (∏ j ∈ Finset.univ.erase i, (g j false + g j true)) = 1 := by
    trans (∏ _j ∈ Finset.univ.erase i, (1 : ℝ))
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      dsimp only [g]; simp only [hji, ↓reduceIte]
      cases x j <;> simp
    · simp
  rw [hhead, htail, mul_one]

/-- Rational single-coordinate fixed marginal sum: fixing `y i = !(x i)` sums to `p`. -/
theorem sum_noiseKernelRat_ne_at {n : Nat} (p : ℚ) (x : Fin n → Bool) (i : Fin n) :
    (∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y i = !x i), noiseKernelRat p x y) = p := by
  have h := sum_noiseKernel_ne_at (p : ℝ) x i
  have hcast :
      ((∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y i = !x i),
          noiseKernelRat p x y : ℚ) : ℝ) = (p : ℝ) := by
    calc ((∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y i = !x i),
              noiseKernelRat p x y : ℚ) : ℝ)
        = ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y i = !x i),
            noiseKernel (p : ℝ) x y := by simp only [Rat.cast_sum, noiseKernelRat_cast]
      _ = (p : ℝ) := h
  exact_mod_cast hcast

end NoiseKernel

/-! ## Section 2: Generalized `p`-Noise Khrapchenko Measure (`Theorem 3.2`, `Lemma 3.4`, `Remark 3.3`) -/

section GeneralizedKhrapchenko

/-- Generalized `p`-noise bipartite kernel sum `H_p(A, B) = ∑_{a ∈ A, b ∈ B} p^{Δ(a,b)} (1-p)^{n - Δ(a,b)}`. -/
def Hp {n : Nat} (p : ℝ) (A B : Finset (Fin n → Bool)) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, noiseKernel p a b

/-- Rational generalized `p`-noise bipartite kernel sum `H_p(A, B)` over `ℚ`. -/
def HpRat {n : Nat} (p : ℚ) (A B : Finset (Fin n → Bool)) : ℚ :=
  ∑ a ∈ A, ∑ b ∈ B, noiseKernelRat p a b

/-- Casting `HpRat` to `ℝ` equals `Hp`. -/
@[simp] theorem HpRat_cast {n : Nat} (p : ℚ) (A B : Finset (Fin n → Bool)) :
    (HpRat p A B : ℝ) = Hp (p : ℝ) A B := by
  simp [HpRat, Hp]

/-- `Hp p A B` is symmetric in `A` and `B`. -/
theorem Hp_symm {n : Nat} (p : ℝ) (A B : Finset (Fin n → Bool)) :
    Hp p A B = Hp p B A := by
  unfold Hp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => noiseKernel_symm p a b

/-- `HpRat p A B` is symmetric in `A` and `B`. -/
theorem HpRat_symm {n : Nat} (p : ℚ) (A B : Finset (Fin n → Bool)) :
    HpRat p A B = HpRat p B A := by
  unfold HpRat
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => noiseKernelRat_symm p a b

/-- Nonnegativity of `Hp` for `p ∈ [0, 1]`. -/
theorem Hp_nonneg {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A B : Finset (Fin n → Bool)) : 0 ≤ Hp p A B :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => noiseKernel_nonneg hp0 hp1 a b

/-- Nonnegativity of `HpRat` for `p ∈ [0, 1]`. -/
theorem HpRat_nonneg {n : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A B : Finset (Fin n → Bool)) : 0 ≤ HpRat p A B :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => noiseKernelRat_nonneg hp0 hp1 a b

/-- `Hp` with empty left set vanishes. -/
@[simp] theorem Hp_empty_left {n : Nat} (p : ℝ) (B : Finset (Fin n → Bool)) :
    Hp p ∅ B = 0 := by simp [Hp]

/-- `Hp` with empty right set vanishes. -/
@[simp] theorem Hp_empty_right {n : Nat} (p : ℝ) (A : Finset (Fin n → Bool)) :
    Hp p A ∅ = 0 := by simp [Hp]

/-- `Hp` with full right universe equals `|A|`. -/
@[simp] theorem Hp_univ_right {n : Nat} (p : ℝ) (A : Finset (Fin n → Bool)) :
    Hp p A Finset.univ = (A.card : ℝ) := by
  simp [Hp]

/-- `HpRat` with full right universe equals `|A|`. -/
@[simp] theorem HpRat_univ_right {n : Nat} (p : ℚ) (A : Finset (Fin n → Bool)) :
    HpRat p A Finset.univ = (A.card : ℚ) := by
  simp [HpRat]

/-- `Hp` is additive over disjoint unions in the left argument. -/
theorem Hp_union_left {n : Nat} (p : ℝ) {A₁ A₂ : Finset (Fin n → Bool)}
    (hdisj : Disjoint A₁ A₂) (B : Finset (Fin n → Bool)) :
    Hp p (A₁ ∪ A₂) B = Hp p A₁ B + Hp p A₂ B := by
  unfold Hp; rw [Finset.sum_union hdisj]

/-- `Hp` is additive over disjoint unions in the right argument. -/
theorem Hp_union_right {n : Nat} (p : ℝ) (A : Finset (Fin n → Bool))
    {B₁ B₂ : Finset (Fin n → Bool)} (hdisj : Disjoint B₁ B₂) :
    Hp p A (B₁ ∪ B₂) = Hp p A B₁ + Hp p A B₂ := by
  unfold Hp
  simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]

/-- Monotonicity of `Hp` in the right argument when `p ∈ [0, 1]`. -/
theorem Hp_mono_right {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Finset (Fin n → Bool)) {B₁ B₂ : Finset (Fin n → Bool)} (hsub : B₁ ⊆ B₂) :
    Hp p A B₁ ≤ Hp p A B₂ := by
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
  intro b _ _; exact noiseKernel_nonneg hp0 hp1 a b

/-- `Hp p A B ≤ |A|` whenever `p ∈ [0, 1]`. -/
theorem Hp_le_card_left {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A B : Finset (Fin n → Bool)) : Hp p A B ≤ (A.card : ℝ) := by
  calc Hp p A B ≤ Hp p A Finset.univ := Hp_mono_right hp0 hp1 A (Finset.subset_univ B)
    _ = (A.card : ℝ) := Hp_univ_right p A

/-- `Hp p A B ≤ |B|` whenever `p ∈ [0, 1]`. -/
theorem Hp_le_card_right {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A B : Finset (Fin n → Bool)) : Hp p A B ≤ (B.card : ℝ) := by
  rw [Hp_symm]; exact Hp_le_card_left hp0 hp1 B A

/-- Rational 2-term Cauchy-Schwarz step used in generalized Khrapchenko over `ℚ`. -/
private theorem khrapchenko_cs_step_rat {e₁ e₂ L₁ L₂ A B₁ B₂ : ℚ}
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hA : 0 ≤ A) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (h1 : e₁ ^ 2 ≤ L₁ * A * B₁) (h2 : e₂ ^ 2 ≤ L₂ * A * B₂) :
    (e₁ + e₂) ^ 2 ≤ (L₁ + L₂) * A * (B₁ + B₂) := by
  have hprod : (2 * e₁ * e₂) ^ 2 ≤ (L₁ * A * B₂ + L₂ * A * B₁) ^ 2 := by
    have h4 : 4 * (e₁ ^ 2 * e₂ ^ 2) ≤ 4 * ((L₁ * A * B₁) * (L₂ * A * B₂)) := by
      have hm := mul_le_mul h1 h2 (sq_nonneg e₂) (by positivity)
      linarith
    have hamgm : 4 * ((L₁ * A * B₁) * (L₂ * A * B₂)) ≤ (L₁ * A * B₂ + L₂ * A * B₁) ^ 2 := by
      nlinarith [sq_nonneg (L₁ * A * B₂ - L₂ * A * B₁)]
    have hsq : (2 * e₁ * e₂) ^ 2 = 4 * (e₁ ^ 2 * e₂ ^ 2) := by ring
    linarith
  have hcross : 2 * e₁ * e₂ ≤ L₁ * A * B₂ + L₂ * A * B₁ := by
    have hnn1 : 0 ≤ 2 * e₁ * e₂ := by positivity
    have hnn2 : 0 ≤ L₁ * A * B₂ + L₂ * A * B₁ := by positivity
    nlinarith
  nlinarith

/-- **Generalized `p`-Noise Khrapchenko Theorem on De Morgan Formulas (Division-Free `Theorem 3.2`):**
For every De Morgan formula `φ : DMFormula n`, every `p ∈ [0, 1]`, and every pair of subsets
`A ⊆ φ⁻¹(true)` and `B ⊆ φ⁻¹(false)`,
`Hp p A B ^ 2 ≤ p ^ 2 * φ.leafSize * |A| * |B|`.
Valid unconditionally at `p = 0`, `p = 1`, and for empty `A` or `B`. -/
theorem generalized_khrapchenko_dmFormula {n : Nat} (φ : DMFormula n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A B : Finset (Fin n → Bool))
    (hA : ∀ a ∈ A, φ.eval a = true) (hB : ∀ b ∈ B, φ.eval b = false) :
    Hp p A B ^ 2 ≤ p ^ 2 * (φ.leafSize : ℝ) * (A.card : ℝ) * (B.card : ℝ) := by
  induction φ generalizing A B with
  | const c =>
      have hzero : Hp p A B = 0 := by
        cases c
        · have hAe : A = ∅ := by
            ext a; simp only [Finset.notMem_empty, iff_false]
            intro ha; have := hA a ha; simp [DMFormula.eval] at this
          simp [hAe]
        · have hBe : B = ∅ := by
            ext b; simp only [Finset.notMem_empty, iff_false]
            intro hb; have := hB b hb; simp [DMFormula.eval] at this
          simp [hBe]
      rw [hzero]; simp [DMFormula.leafSize]
  | lit i pos =>
      have hsub_b : ∀ a ∈ A, B ⊆ Finset.univ.filter (fun b : Fin n → Bool => b i = !a i) := by
        intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have ha' := hA a ha
        have hb' := hB b hb
        simp only [DMFormula.eval] at ha' hb'
        cases pos <;> simp at ha' hb' <;> simp [ha', hb']
      have hsub_a : ∀ b ∈ B, A ⊆ Finset.univ.filter (fun a : Fin n → Bool => a i = !b i) := by
        intro b hb a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have ha' := hA a ha
        have hb' := hB b hb
        simp only [DMFormula.eval] at ha' hb'
        cases pos <;> simp at ha' hb' <;> simp [ha', hb']
      have hA_le : Hp p A B ≤ p * (A.card : ℝ) := by
        unfold Hp
        trans (∑ _a ∈ A, p)
        · refine Finset.sum_le_sum fun a ha => ?_
          calc (∑ b ∈ B, noiseKernel p a b)
              ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => b i = !a i),
                  noiseKernel p a b :=
                Finset.sum_le_sum_of_subset_of_nonneg (hsub_b a ha)
                  (fun b _ _ => noiseKernel_nonneg hp0 hp1 a b)
            _ = p := sum_noiseKernel_ne_at p a i
        · simp [mul_comm]
      have hB_le : Hp p A B ≤ p * (B.card : ℝ) := by
        rw [Hp_symm]; unfold Hp
        trans (∑ _b ∈ B, p)
        · refine Finset.sum_le_sum fun b hb => ?_
          calc (∑ a ∈ A, noiseKernel p b a)
              ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => a i = !b i),
                  noiseKernel p b a :=
                Finset.sum_le_sum_of_subset_of_nonneg (hsub_a b hb)
                  (fun a _ _ => noiseKernel_nonneg hp0 hp1 b a)
            _ = p := sum_noiseKernel_ne_at p b i
        · simp [mul_comm]
      have hHp_nn : 0 ≤ Hp p A B := Hp_nonneg hp0 hp1 A B
      have hmul := mul_le_mul hA_le hB_le hHp_nn (by positivity)
      simp only [DMFormula.leafSize, Nat.cast_one]
      nlinarith
  | and a b iha ihb =>
      let B₁ : Finset (Fin n → Bool) := B.filter fun v => a.eval v = false
      let B₂ : Finset (Fin n → Bool) := B.filter fun v => a.eval v = true
      have hB_part : B = B₁ ∪ B₂ := by
        ext v; simp only [B₁, B₂, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hv; cases ha : a.eval v <;> simp [hv]
        · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      have hdisj : Disjoint B₁ B₂ := by
        rw [Finset.disjoint_left]; intro v hv₁ hv₂
        have h1 := (Finset.mem_filter.mp hv₁).2
        have h2 := (Finset.mem_filter.mp hv₂).2
        rw [h1] at h2; cases h2
      have h1 := iha A B₁
        (fun u hu => (Bool.and_eq_true _ _ |>.mp (hA u hu)).1)
        (fun v hv => (Finset.mem_filter.mp hv).2)
      have h2 := ihb A B₂
        (fun u hu => (Bool.and_eq_true _ _ |>.mp (hA u hu)).2)
        (fun v hv => by
          have hv' := Finset.mem_filter.mp hv
          have hbv := hB v hv'.1
          simp only [DMFormula.eval, Bool.and_eq_false_iff] at hbv
          exact hbv.resolve_left (by rw [hv'.2]; decide))
      have hcard : (B.card : ℝ) = (B₁.card : ℝ) + (B₂.card : ℝ) := by
        rw [hB_part, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
      have hHp_sum : Hp p A B = Hp p A B₁ + Hp p A B₂ := by
        rw [hB_part, Hp_union_right p A hdisj]
      rw [hHp_sum, hcard]
      simp only [DMFormula.leafSize, Nat.cast_add]
      have h1' : Hp p A B₁ ^ 2 ≤ (p ^ 2 * (a.leafSize : ℝ)) * (A.card : ℝ) * (B₁.card : ℝ) := by
        linarith
      have h2' : Hp p A B₂ ^ 2 ≤ (p ^ 2 * (b.leafSize : ℝ)) * (A.card : ℝ) * (B₂.card : ℝ) := by
        linarith
      have hcs := khrapchenko_cs_step
        (Hp_nonneg hp0 hp1 A B₁) (Hp_nonneg hp0 hp1 A B₂)
        (by positivity) (by positivity) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) h1' h2'
      linarith
  | or a b iha ihb =>
      let A₁ : Finset (Fin n → Bool) := A.filter fun u => a.eval u = true
      let A₂ : Finset (Fin n → Bool) := A.filter fun u => a.eval u = false
      have hA_part : A = A₁ ∪ A₂ := by
        ext u; simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hu; cases ha : a.eval u <;> simp [hu]
        · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      have hdisj : Disjoint A₁ A₂ := by
        rw [Finset.disjoint_left]; intro u hu₁ hu₂
        have h1 := (Finset.mem_filter.mp hu₁).2
        have h2 := (Finset.mem_filter.mp hu₂).2
        rw [h1] at h2; cases h2
      have h1 := iha A₁ B
        (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun v hv => (Bool.or_eq_false_iff.mp (hB v hv)).1)
      have h2 := ihb A₂ B
        (fun u hu => by
          have hu' := Finset.mem_filter.mp hu
          have hau := hA u hu'.1
          simp only [DMFormula.eval, Bool.or_eq_true] at hau
          exact hau.resolve_left (by rw [hu'.2]; decide))
        (fun v hv => (Bool.or_eq_false_iff.mp (hB v hv)).2)
      have hcard : (A.card : ℝ) = (A₁.card : ℝ) + (A₂.card : ℝ) := by
        rw [hA_part, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
      have hHp_sum : Hp p A B = Hp p A₁ B + Hp p A₂ B := by
        rw [hA_part, Hp_union_left p hdisj B]
      rw [hHp_sum, hcard]
      simp only [DMFormula.leafSize, Nat.cast_add]
      have h1' : Hp p A₁ B ^ 2 ≤ (p ^ 2 * (a.leafSize : ℝ)) * (B.card : ℝ) * (A₁.card : ℝ) := by
        linarith
      have h2' : Hp p A₂ B ^ 2 ≤ (p ^ 2 * (b.leafSize : ℝ)) * (B.card : ℝ) * (A₂.card : ℝ) := by
        linarith
      have hcs := khrapchenko_cs_step
        (Hp_nonneg hp0 hp1 A₁ B) (Hp_nonneg hp0 hp1 A₂ B)
        (by positivity) (by positivity) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) h1' h2'
      linarith

/-- Rational division-free generalized Khrapchenko bound over `ℚ` (`Theorem 3.2`). -/
theorem generalized_khrapchenko_dmFormula_rat {n : Nat} (φ : DMFormula n) {p : ℚ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A B : Finset (Fin n → Bool))
    (hA : ∀ a ∈ A, φ.eval a = true) (hB : ∀ b ∈ B, φ.eval b = false) :
    HpRat p A B ^ 2 ≤ p ^ 2 * (φ.leafSize : ℚ) * (A.card : ℚ) * (B.card : ℚ) := by
  have hr := generalized_khrapchenko_dmFormula φ (p := (p : ℝ))
    (by exact_mod_cast hp0) (by exact_mod_cast hp1) A B hA hB
  rw [← HpRat_cast] at hr
  have hr' : ((HpRat p A B ^ 2 : ℚ) : ℝ) ≤
      ((p ^ 2 * (φ.leafSize : ℚ) * (A.card : ℚ) * (B.card : ℚ) : ℚ) : ℝ) := by
    push_cast; exact hr
  exact_mod_cast hr'

/-- Semantic minimal-leaf-size version of `Theorem 3.2` (division-free). -/
theorem generalized_khrapchenko_minLeafSize {n : Nat} (f : (Fin n → Bool) → Bool) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A B : Finset (Fin n → Bool))
    (hA : ∀ a ∈ A, f a = true) (hB : ∀ b ∈ B, f b = false) :
    Hp p A B ^ 2 ≤ p ^ 2 * (minLeafSize f : ℝ) * (A.card : ℝ) * (B.card : ℝ) := by
  obtain ⟨φ, hφ, hsz, _⟩ := exists_minimal_dmFormula f
  rw [← hsz]
  exact generalized_khrapchenko_dmFormula φ hp0 hp1 A B
    (fun a ha => by rw [hφ]; exact hA a ha)
    (fun b hb => by rw [hφ]; exact hB b hb)

/-- Generalized `p`-noise Khrapchenko complexity measure `K_p(A, B) = H_p(A, B)² / (|A| |B| p²)`. -/
noncomputable def Kp {n : Nat} (p : ℝ) (A B : Finset (Fin n → Bool)) : ℝ :=
  Hp p A B ^ 2 / ((A.card : ℝ) * (B.card : ℝ) * p ^ 2)

/-- Classical Khrapchenko complexity measure `K(A, B) = |H(A, B)|² / (|A| |B|)`. -/
noncomputable def classicalKhrapchenko {n : Nat} (A B : Finset (Fin n → Bool)) : ℝ :=
  ((khrapchenkoPairs A B).card : ℝ) ^ 2 / ((A.card : ℝ) * (B.card : ℝ))

/-- Quotient form of `Theorem 3.2`: for `0 < p ≤ 1` and nonempty `A, B`, `K_p(A, B) ≤ L(φ)`. -/
theorem Kp_le_dmFormula_leafSize {n : Nat} (φ : DMFormula n) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) {A B : Finset (Fin n → Bool)}
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hA : ∀ a ∈ A, φ.eval a = true) (hB : ∀ b ∈ B, φ.eval b = false) :
    Kp p A B ≤ (φ.leafSize : ℝ) := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  have hden : 0 < (A.card : ℝ) * (B.card : ℝ) * p ^ 2 := by positivity
  unfold Kp
  rw [div_le_iff₀ hden]
  have hgb := generalized_khrapchenko_dmFormula φ (le_of_lt hp0) hp1 A B hA hB
  linarith

/-- Quotient form of `Theorem 3.2` for semantic `minLeafSize f`: `K_p(A, B) ≤ L*(f)`. -/
theorem Kp_le_minLeafSize {n : Nat} (f : (Fin n → Bool) → Bool) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) {A B : Finset (Fin n → Bool)}
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hA : ∀ a ∈ A, f a = true) (hB : ∀ b ∈ B, f b = false) :
    Kp p A B ≤ (minLeafSize f : ℝ) := by
  obtain ⟨φ, hφ, hsz, _⟩ := exists_minimal_dmFormula f
  rw [← hsz]
  exact Kp_le_dmFormula_leafSize φ hp0 hp1 hAne hBne
    (fun a ha => by rw [hφ]; exact hA a ha)
    (fun b hb => by rw [hφ]; exact hB b hb)

/-- **Lemma 3.4 (Exact Partition Identity):**
For any disjoint `A, B, C` covering `Fin n → Bool` (given by `B ∩ C = ∅` and `A ∪ B ∪ C = univ`
with `A` disjoint from `B ∪ C`), `H_p(A, A) = |A| - H_p(A, B) - H_p(A, C)`. -/
theorem Hp_self_eq {n : Nat} (p : ℝ) {A B C : Finset (Fin n → Bool)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (huniv : A ∪ B ∪ C = Finset.univ) :
    Hp p A A = (A.card : ℝ) - Hp p A B - Hp p A C := by
  have hA_BC : Disjoint A (B ∪ C) := Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩
  have htot : Hp p A Finset.univ = Hp p A A + Hp p A B + Hp p A C := by
    rw [← huniv, Finset.union_assoc, Hp_union_right p A hA_BC, Hp_union_right p A hBC]
    ring
  rw [Hp_univ_right] at htot
  linarith

/-- Rational `Lemma 3.4` partition identity over `ℚ`. -/
theorem HpRat_self_eq {n : Nat} (p : ℚ) {A B C : Finset (Fin n → Bool)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (huniv : A ∪ B ∪ C = Finset.univ) :
    HpRat p A A = (A.card : ℚ) - HpRat p A B - HpRat p A C := by
  have hr := Hp_self_eq (p : ℝ) hAB hAC hBC huniv
  simp_rw [← HpRat_cast] at hr
  exact_mod_cast hr

/-- **Lemma 3.4 (Formula-Size Lower Bound on `H_p(A, A)`):**
If `φ.eval` evaluates to `true` on `A` and `false` on `B`, and `A, B, C` partition `{0,1}^n`, then
`H_p(A, A) ≥ |A| - √(L(φ) · |A| · |B|) · p - H_p(A, C)`. -/
theorem Hp_self_ge {n : Nat} (φ : DMFormula n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {A B C : Finset (Fin n → Bool)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (huniv : A ∪ B ∪ C = Finset.univ)
    (hA : ∀ a ∈ A, φ.eval a = true) (hB : ∀ b ∈ B, φ.eval b = false) :
    (A.card : ℝ) - p * Real.sqrt ((φ.leafSize : ℝ) * (A.card : ℝ) * (B.card : ℝ)) - Hp p A C ≤
      Hp p A A := by
  rw [Hp_self_eq p hAB hAC hBC huniv]
  have hsq : Hp p A B ^ 2 ≤ (p * Real.sqrt ((φ.leafSize : ℝ) * (A.card : ℝ) * (B.card : ℝ))) ^ 2 := by
    have hprod_nn : 0 ≤ (φ.leafSize : ℝ) * (A.card : ℝ) * (B.card : ℝ) := by positivity
    rw [mul_pow, Real.sq_sqrt hprod_nn]
    have hgb := generalized_khrapchenko_dmFormula φ hp0 hp1 A B hA hB
    linarith
  have hle : Hp p A B ≤ p * Real.sqrt ((φ.leafSize : ℝ) * (A.card : ℝ) * (B.card : ℝ)) := by
    have hnn : 0 ≤ p * Real.sqrt ((φ.leafSize : ℝ) * (A.card : ℝ) * (B.card : ℝ)) := by positivity
    nlinarith [Hp_nonneg hp0 hp1 A B]
  linarith

/-- Witness checking `Lemma 3.4` at `p = 1` under standard `0^0 = 1`:
for the 1-bit identity `x_0`, `A = {true}`, `B = {false}`, `C = ∅`, we have
`H_1(A, B) = 1` (requiring `0^0 = 1`) and `H_1(A, A) = 0 = |A| - H_1(A, B) - 0`. -/
theorem lemma34_p_eq_one_witness :
    let A : Finset (Fin 1 → Bool) := {fun _ => true}
    let B : Finset (Fin 1 → Bool) := {fun _ => false}
    Hp 1 A B = 1 ∧ Hp 1 A A = 0 ∧ Hp 1 A A = (A.card : ℝ) - Hp 1 A B - Hp 1 A ∅ := by
  intro A B
  have hAB : Hp 1 A B = 1 := by
    simp [A, B, Hp, noiseKernel_one]
  have hAA : Hp 1 A A = 0 := by
    simp [A, Hp, noiseKernel_one]
  have hcard : (A.card : ℝ) = 1 := by simp [A]
  refine ⟨hAB, hAA, ?_⟩
  rw [hAA, hAB, Hp_empty_right, hcard]
  norm_num

/-- **Remark 3.3 (`Hp p A B / p → |H(A, B)|` as `p → 0⁺`):**
For disjoint `A, B ⊆ Fin n → Bool`, `lim_{p → 0⁺} H_p(A, B) / p = |H(A, B)|`. -/
theorem Hp_div_p_tendsto_khrapchenko {n : Nat} {A B : Finset (Fin n → Bool)}
    (hdisj : Disjoint A B) :
    Tendsto (fun p : ℝ => Hp p A B / p) (𝓝[>] (0 : ℝ))
      (𝓝 ((khrapchenkoPairs A B).card : ℝ)) := by
  let g : (Fin n → Bool) × (Fin n → Bool) → ℝ → ℝ := fun ab p =>
    if hammingDist ab.1 ab.2 = 0 then 0
    else if hammingDist ab.1 ab.2 = 1 then (1 - p) ^ (n - 1)
    else p * p ^ (hammingDist ab.1 ab.2 - 2) * (1 - p) ^ (n - hammingDist ab.1 ab.2)
  let G : ℝ → ℝ := fun p => ∑ ab ∈ A ×ˢ B, g ab p
  have hcont : Continuous G := by
    apply continuous_finsetSum
    intro ab _
    dsimp only [g]
    split_ifs <;> continuity
  have hG0 : G 0 = ((khrapchenkoPairs A B).card : ℝ) := by
    dsimp only [G, khrapchenkoPairs]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ab _ => ?_
    dsimp only [g]
    by_cases h0 : hammingDist ab.1 ab.2 = 0
    · simp only [h0, ↓reduceIte]; norm_num
    · by_cases h1 : hammingDist ab.1 ab.2 = 1
      · simp only [h1, ↓reduceIte]; norm_num
      · simp only [h1, ↓reduceIte]; norm_num
  have heq_pos : ∀ᶠ p : ℝ in 𝓝[>] 0, G p = Hp p A B / p := by
    filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
    have hpne : p ≠ 0 := ne_of_gt hp
    dsimp only [G, Hp]
    rw [← Finset.sum_product', Finset.sum_div]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hab' := Finset.mem_product.mp hab
    have hne : ab.1 ≠ ab.2 := fun h =>
      Finset.disjoint_left.mp hdisj hab'.1 (h ▸ hab'.2)
    have h0 : hammingDist ab.1 ab.2 ≠ 0 := by
      simpa [hammingDist_eq_zero_iff] using hne
    dsimp only [g, noiseKernel]
    simp only [h0, ↓reduceIte]
    by_cases h1 : hammingDist ab.1 ab.2 = 1
    · simp only [h1, ↓reduceIte, pow_one]
      field_simp [hpne]
    · have hge2 : 2 ≤ hammingDist ab.1 ab.2 := by
        have : hammingDist ab.1 ab.2 ≠ 0 := h0
        omega
      simp only [h1, ↓reduceIte]
      have hpow : p ^ hammingDist ab.1 ab.2 = p * (p * p ^ (hammingDist ab.1 ab.2 - 2)) := by
        have : hammingDist ab.1 ab.2 = hammingDist ab.1 ab.2 - 2 + 2 := by omega
        conv_lhs => rw [this, pow_add, pow_two]
        ring
      rw [hpow]
      field_simp [hpne]
  have ht0 : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 ((khrapchenkoPairs A B).card : ℝ)) := by
    rw [← hG0]
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ht0.congr' heq_pos

/-- **Remark 3.3 (`lim_{p → 0⁺} K_p(A, B) = K(A, B)`):**
For disjoint nonempty subsets `A, B ⊆ Fin n → Bool`, `K_p(A, B)` converges to the classical
Khrapchenko ratio `|H(A, B)|² / (|A| |B|)` as `p → 0⁺`. -/
theorem Kp_tendsto_classicalKhrapchenko {n : Nat} {A B : Finset (Fin n → Bool)}
    (hdisj : Disjoint A B) :
    Tendsto (fun p : ℝ => Kp p A B) (𝓝[>] (0 : ℝ)) (𝓝 (classicalKhrapchenko A B)) := by
  have hsq : Tendsto (fun p : ℝ => (Hp p A B / p) ^ 2 / ((A.card : ℝ) * (B.card : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (((khrapchenkoPairs A B).card : ℝ) ^ 2 / ((A.card : ℝ) * (B.card : ℝ)))) :=
    ((Hp_div_p_tendsto_khrapchenko hdisj).pow 2).div_const _
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p _
  unfold Kp
  rw [div_pow, div_div, mul_comm (p ^ 2)]

/-- Classical Khrapchenko specialization matching `weighted_khrapchenko_dmFormula`:
both via the `p → 0⁺` limit of `Theorem 3.2` and directly from
`PNP.Hastad98RestrictionShrink2Core.weighted_khrapchenko_dmFormula`,
`|H(A, B)|² ≤ L*(f) · |A| · |B|` for any `A ⊆ f⁻¹(1)`, `B ⊆ f⁻¹(0)`. -/
theorem classicalKhrapchenko_le_minLeafSize {n : Nat} (f : (Fin n → Bool) → Bool)
    (A B : Finset (Fin n → Bool))
    (hA : ∀ a ∈ A, f a = true) (hB : ∀ b ∈ B, f b = false) :
    ((khrapchenkoPairs A B).card : ℝ) ^ 2 ≤
      (minLeafSize f : ℝ) * (A.card : ℝ) * (B.card : ℝ) := by
  obtain ⟨φ, hφ, hsz, _⟩ := exists_minimal_dmFormula f
  let WA : (Fin n → Bool) → ℝ := fun u => if u ∈ A then 1 else 0
  let WB : (Fin n → Bool) → ℝ := fun v => if v ∈ B then 1 else 0
  let WE : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun u v =>
    if u ∈ A ∧ v ∈ B ∧ hammingDist u v = 1 then 1 else 0
  have hwk := weighted_khrapchenko_dmFormula φ WA WB WE
    (fun u => by dsimp only [WA]; split_ifs <;> norm_num)
    (fun v => by dsimp only [WB]; split_ifs <;> norm_num)
    (fun u v => by dsimp only [WE]; split_ifs <;> norm_num)
    (fun u v hne => by
      dsimp only [WE] at hne; split_ifs at hne with h
      · exact ⟨by rw [hφ]; exact hA u h.1, by rw [hφ]; exact hB v h.2.1,
          (hammingDist_eq_one_iff u v).mp h.2.2⟩
      · exact absurd rfl hne)
    (fun u v => by
      dsimp only [WE, WA]; split_ifs with h1 h2
      · norm_num
      · exact absurd h1.1 h2
      · norm_num
      · norm_num)
    (fun u v => by
      dsimp only [WE, WB]; split_ifs with h1 h2
      · norm_num
      · exact absurd h1.2.1 h2
      · norm_num
      · norm_num)
  have hsumA : (∑ u : Fin n → Bool, WA u) = (A.card : ℝ) := by
    simp [WA]
  have hsumB : (∑ v : Fin n → Bool, WB v) = (B.card : ℝ) := by
    simp [WB]
  have hsumE : (∑ u : Fin n → Bool, ∑ v : Fin n → Bool, WE u v) =
      ((khrapchenkoPairs A B).card : ℝ) := by
    rw [← Finset.sum_product' Finset.univ Finset.univ, Finset.univ_product_univ]
    dsimp only [WE, khrapchenkoPairs]
    rw [Finset.card_filter, Nat.cast_sum]
    have hfilt : A ×ˢ B = Finset.univ.filter (fun ab => ab ∈ A ×ˢ B) := by
      ext ab; simp
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ab _ => ?_
    simp only [Finset.mem_product]
    by_cases h1 : ab.1 ∈ A <;> by_cases h2 : ab.2 ∈ B <;>
      by_cases h3 : hammingDist ab.1 ab.2 = 1 <;> simp [h1, h2, h3]
  rw [hsumE, hsumA, hsumB, hsz] at hwk
  exact hwk

end GeneralizedKhrapchenko

/-! ## Section 3: Noise Stability `NS_p(f)`, `Lemma 4.1`, `Theorem 1.2`, and Original `Theorem 3.1` -/

section NoiseStability

/-- `p`-noise stability `NS_p(f) = Pr_{x, y ~ N_p(x)}[f(x) = f(y)]` over `ℝ`. -/
noncomputable def ns_p {n : Nat} (p : ℝ) (f : (Fin n → Bool) → Bool) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ *
    ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, if f x = f y then noiseKernel p x y else 0

/-- Rational `p`-noise stability `NS_p(f)` over `ℚ`. -/
def ns_p_rat {n : Nat} (p : ℚ) (f : (Fin n → Bool) → Bool) : ℚ :=
  ((2 : ℚ) ^ n)⁻¹ *
    ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, if f x = f y then noiseKernelRat p x y else 0

/-- Casting `ns_p_rat` to `ℝ` equals `ns_p`. -/
@[simp] theorem ns_p_rat_cast {n : Nat} (p : ℚ) (f : (Fin n → Bool) → Bool) :
    (ns_p_rat p f : ℝ) = ns_p (p : ℝ) f := by
  simp only [ns_p_rat, ns_p, Rat.cast_mul, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat,
    Rat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- Boolean support `f⁻¹(1)` as a `Finset (Fin n → Bool)`. -/
def trueSet {n : Nat} (f : (Fin n → Bool) → Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => f x = true

/-- Boolean zero-set `f⁻¹(0)` as a `Finset (Fin n → Bool)`. -/
def falseSet {n : Nat} (f : (Fin n → Bool) → Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => f x = false

/-- `trueSet f` and `falseSet f` are disjoint. -/
theorem trueSet_disjoint_falseSet {n : Nat} (f : (Fin n → Bool) → Bool) :
    Disjoint (trueSet f) (falseSet f) := by
  rw [Finset.disjoint_left]; intro x hx1 hx0
  have h1 := (Finset.mem_filter.mp hx1).2
  have h0 := (Finset.mem_filter.mp hx0).2
  rw [h1] at h0; cases h0

/-- `trueSet f ∪ falseSet f = Finset.univ`. -/
theorem trueSet_union_falseSet {n : Nat} (f : (Fin n → Bool) → Bool) :
    trueSet f ∪ falseSet f = Finset.univ := by
  ext x; simp only [trueSet, falseSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, iff_true]
  cases f x <;> simp

/-- `|trueSet f| + |falseSet f| = 2^n`. -/
theorem card_trueSet_add_falseSet {n : Nat} (f : (Fin n → Bool) → Bool) :
    (trueSet f).card + (falseSet f).card = 2 ^ n := by
  rw [← Finset.card_union_of_disjoint (trueSet_disjoint_falseSet f), trueSet_union_falseSet,
    Finset.card_univ, Fintype.card_pi, Fintype.card_bool]
  simp

/-- Normalized acceptance probability `α(f) = |f⁻¹(1)| / 2^n = ‖f‖₂²` over `ℝ`. -/
noncomputable def acceptProb {n : Nat} (f : (Fin n → Bool) → Bool) : ℝ :=
  ((trueSet f).card : ℝ) / (2 : ℝ) ^ n

/-- Rational acceptance probability `α(f) = |f⁻¹(1)| / 2^n` over `ℚ`. -/
def acceptProbRat {n : Nat} (f : (Fin n → Bool) → Bool) : ℚ :=
  ((trueSet f).card : ℚ) / (2 : ℚ) ^ n

/-- Casting `acceptProbRat` to `ℝ` equals `acceptProb`. -/
@[simp] theorem acceptProbRat_cast {n : Nat} (f : (Fin n → Bool) → Bool) :
    (acceptProbRat f : ℝ) = acceptProb f := by
  simp [acceptProbRat, acceptProb]

/-- `0 ≤ acceptProb f` and `acceptProb f ≤ 1`. -/
theorem acceptProb_bounds {n : Nat} (f : (Fin n → Bool) → Bool) :
    0 ≤ acceptProb f ∧ acceptProb f ≤ 1 := by
  unfold acceptProb
  have hle : (trueSet f).card ≤ 2 ^ n := by
    have := card_trueSet_add_falseSet f; omega
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  refine ⟨by positivity, (div_le_one h2pos).mpr (by exact_mod_cast hle)⟩

/-- `1 - acceptProb f = |f⁻¹(0)| / 2^n`. -/
theorem one_sub_acceptProb_eq {n : Nat} (f : (Fin n → Bool) → Bool) :
    1 - acceptProb f = ((falseSet f).card : ℝ) / (2 : ℝ) ^ n := by
  unfold acceptProb
  have hsum : ((trueSet f).card : ℝ) + ((falseSet f).card : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast card_trueSet_add_falseSet f
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2ne]
  linarith

/-- Express `NS_p(f)` directly in terms of `H_p(A, A) + H_p(B, B)`. -/
theorem ns_p_eq_Hp_same {n : Nat} (p : ℝ) (f : (Fin n → Bool) → Bool) :
    ns_p p f = ((2 : ℝ) ^ n)⁻¹ * (Hp p (trueSet f) (trueSet f) + Hp p (falseSet f) (falseSet f)) := by
  unfold ns_p Hp
  congr 1
  have hsplit : ∀ x : Fin n → Bool,
      (∑ y : Fin n → Bool, if f x = f y then noiseKernel p x y else 0) =
      (if x ∈ trueSet f then ∑ y ∈ trueSet f, noiseKernel p x y else 0) +
      (if x ∈ falseSet f then ∑ y ∈ falseSet f, noiseKernel p x y else 0) := by
    intro x
    cases hfx : f x
    · have hnt : x ∉ trueSet f := by simp [trueSet, hfx]
      have hf : x ∈ falseSet f := by simp [falseSet, hfx]
      simp only [hnt, hf, ↓reduceIte, zero_add]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by
        ext y; simp only [falseSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact eq_comm) fun y _ => rfl
    · have ht : x ∈ trueSet f := by simp [trueSet, hfx]
      have hnf : x ∉ falseSet f := by simp [falseSet, hfx]
      simp only [ht, hnf, ↓reduceIte, add_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by
        ext y; simp only [trueSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact eq_comm) fun y _ => rfl
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter]
  congr 1 <;> refine Finset.sum_congr (by ext x; simp) fun x _ => rfl

/-- **Lemma 4.1 (Noise Stability via Partition `(A, B, C)`):**
For any `A ⊆ f⁻¹(1)`, `B ⊆ f⁻¹(0)`, `C = {0,1}ⁿ \ (A ∪ B)` (pairwise disjoint covering `univ`),
and `p ∈ [0, 1]`,
`NS_p(f) ≥ 1 - |C| / 2ⁿ - (2 · H_p(A, B) + H_p(A ∪ B, C)) / 2ⁿ`. -/
theorem ns_p_ge_of_partition {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (Fin n → Bool) → Bool) {A B C : Finset (Fin n → Bool)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (huniv : A ∪ B ∪ C = Finset.univ)
    (hA : ∀ a ∈ A, f a = true) (hB : ∀ b ∈ B, f b = false) :
    1 - (C.card : ℝ) / (2 : ℝ) ^ n -
        (2 * Hp p A B + Hp p (A ∪ B) C) / (2 : ℝ) ^ n ≤ ns_p p f := by
  have hsubA : A ⊆ trueSet f := fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a, hA a ha⟩
  have hsubB : B ⊆ falseSet f := fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ b, hB b hb⟩
  have hHpA : Hp p A A ≤ Hp p (trueSet f) (trueSet f) := by
    calc Hp p A A ≤ Hp p A (trueSet f) := Hp_mono_right hp0 hp1 A hsubA
      _ = Hp p (trueSet f) A := Hp_symm p A (trueSet f)
      _ ≤ Hp p (trueSet f) (trueSet f) := Hp_mono_right hp0 hp1 (trueSet f) hsubA
  have hHpB : Hp p B B ≤ Hp p (falseSet f) (falseSet f) := by
    calc Hp p B B ≤ Hp p B (falseSet f) := Hp_mono_right hp0 hp1 B hsubB
      _ = Hp p (falseSet f) B := Hp_symm p B (falseSet f)
      _ ≤ Hp p (falseSet f) (falseSet f) := Hp_mono_right hp0 hp1 (falseSet f) hsubB
  have hAeq := Hp_self_eq p hAB hAC hBC huniv
  have hBeq := Hp_self_eq p hAB.symm hBC hAC
    (by rw [Finset.union_comm B A]; exact huniv)
  have hcard : (A.card : ℝ) + (B.card : ℝ) + (C.card : ℝ) = (2 : ℝ) ^ n := by
    have hdisjABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
    have hc : (A ∪ B ∪ C).card = A.card + B.card + C.card := by
      rw [Finset.card_union_of_disjoint hdisjABC, Finset.card_union_of_disjoint hAB]
    rw [huniv, Finset.card_univ, Fintype.card_pi, Fintype.card_bool] at hc
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hc
    exact_mod_cast hc.symm
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2ne : (2 : ℝ) ^ n ≠ 0 := ne_of_gt h2pos
  rw [ns_p_eq_Hp_same]
  have hsum_le : Hp p A A + Hp p B B ≤ Hp p (trueSet f) (trueSet f) + Hp p (falseSet f) (falseSet f) :=
    add_le_add hHpA hHpB
  have hAB_eq : Hp p A C + Hp p B C = Hp p (A ∪ B) C := (Hp_union_left p hAB C).symm
  have hBA_eq : Hp p B A = Hp p A B := Hp_symm p B A
  have hid : Hp p A A + Hp p B B =
      (2 : ℝ) ^ n - (C.card : ℝ) - (2 * Hp p A B + Hp p (A ∪ B) C) := by
    linarith
  have hdiv : ((2 : ℝ) ^ n)⁻¹ * (Hp p A A + Hp p B B) =
      1 - (C.card : ℝ) / (2 : ℝ) ^ n - (2 * Hp p A B + Hp p (A ∪ B) C) / (2 : ℝ) ^ n := by
    rw [hid]
    field_simp [h2ne]
  rw [← hdiv]
  exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-- **Lemma 4.1 (Full-Partition Equality `C = ∅`):**
For every `p : ℝ` and Boolean function `f : (Fin n → Bool) → Bool`,
`NS_p(f) = 1 - 2 · H_p(f⁻¹(1), f⁻¹(0)) / 2ⁿ`. -/
theorem ns_p_eq_of_full_partition {n : Nat} (p : ℝ) (f : (Fin n → Bool) → Bool) :
    ns_p p f = 1 - 2 * Hp p (trueSet f) (falseSet f) / (2 : ℝ) ^ n := by
  rw [ns_p_eq_Hp_same]
  have hdisj := trueSet_disjoint_falseSet f
  have huniv := trueSet_union_falseSet f
  have hA := Hp_self_eq p hdisj (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
    (by simp only [Finset.union_empty]; exact huniv)
  have huniv2 : falseSet f ∪ trueSet f = Finset.univ := by
    rw [Finset.union_comm]; exact huniv
  have hB := Hp_self_eq p hdisj.symm (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
    (by simp only [Finset.union_empty]; exact huniv2)
  simp only [Hp_empty_right, sub_zero] at hA hB
  have hcard : ((trueSet f).card : ℝ) + ((falseSet f).card : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast card_trueSet_add_falseSet f
  have hsym := Hp_symm p (falseSet f) (trueSet f)
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [hA, hB, hsym]
  field_simp [h2ne]
  linarith

/-- Rational full-partition identity for `ns_p_rat` over `ℚ`. -/
theorem ns_p_rat_eq_of_full_partition {n : Nat} (p : ℚ) (f : (Fin n → Bool) → Bool) :
    ns_p_rat p f = 1 - 2 * HpRat p (trueSet f) (falseSet f) / (2 : ℚ) ^ n := by
  have hr := ns_p_eq_of_full_partition (p : ℝ) f
  simp_rw [← ns_p_rat_cast, ← HpRat_cast] at hr
  exact_mod_cast hr

/-- **Theorem 1.2 (Squared Division-Free Form):**
For any De Morgan formula `φ` computing `f` and any `p ∈ [0, 1]`,
`(1 - NS_p(f))² ≤ 4 · p² · L(φ) · α(f) · (1 - α(f))`. -/
theorem ns_p_sq_sub_le {n : Nat} (φ : DMFormula n) (f : (Fin n → Bool) → Bool)
    (hf : ∀ x, φ.eval x = f x) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - ns_p p f) ^ 2 ≤
      4 * p ^ 2 * (φ.leafSize : ℝ) * acceptProb f * (1 - acceptProb f) := by
  rw [ns_p_eq_of_full_partition, one_sub_acceptProb_eq]
  unfold acceptProb
  have hgb := generalized_khrapchenko_dmFormula φ hp0 hp1 (trueSet f) (falseSet f)
    (fun a ha => by rw [hf]; exact (Finset.mem_filter.mp ha).2)
    (fun b hb => by rw [hf]; exact (Finset.mem_filter.mp hb).2)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2ne : (2 : ℝ) ^ n ≠ 0 := ne_of_gt h2pos
  have h2sq : (0 : ℝ) < ((2 : ℝ) ^ n) ^ 2 := by positivity
  have hdiv : 4 * Hp p (trueSet f) (falseSet f) ^ 2 / ((2 : ℝ) ^ n) ^ 2 ≤
      4 * (p ^ 2 * (φ.leafSize : ℝ) * ((trueSet f).card : ℝ) * ((falseSet f).card : ℝ)) /
        ((2 : ℝ) ^ n) ^ 2 := by
    apply div_le_div_of_nonneg_right _ (le_of_lt h2sq)
    linarith
  have hlhs : (1 - (1 - 2 * Hp p (trueSet f) (falseSet f) / (2 : ℝ) ^ n)) ^ 2 =
      4 * Hp p (trueSet f) (falseSet f) ^ 2 / ((2 : ℝ) ^ n) ^ 2 := by
    field_simp [h2ne]
    ring
  have hrhs : 4 * p ^ 2 * (φ.leafSize : ℝ) * (((trueSet f).card : ℝ) / (2 : ℝ) ^ n) *
      (((falseSet f).card : ℝ) / (2 : ℝ) ^ n) =
      4 * (p ^ 2 * (φ.leafSize : ℝ) * ((trueSet f).card : ℝ) * ((falseSet f).card : ℝ)) /
        ((2 : ℝ) ^ n) ^ 2 := by
    field_simp [h2ne]
  rw [hlhs, hrhs]
  exact hdiv

/-- Rational squared division-free `Theorem 1.2` over `ℚ`. -/
theorem ns_p_rat_sq_sub_le {n : Nat} (φ : DMFormula n) (f : (Fin n → Bool) → Bool)
    (hf : ∀ x, φ.eval x = f x) {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - ns_p_rat p f) ^ 2 ≤
      4 * p ^ 2 * (φ.leafSize : ℚ) * acceptProbRat f * (1 - acceptProbRat f) := by
  have hr := ns_p_sq_sub_le φ f hf (p := (p : ℝ)) (by exact_mod_cast hp0) (by exact_mod_cast hp1)
  have hr' : ((1 - ns_p_rat p f) ^ 2 : ℚ) ≤
      (4 * p ^ 2 * (φ.leafSize : ℚ) * acceptProbRat f * (1 - acceptProbRat f) : ℚ) := by
    have hcast :
        (((1 - ns_p_rat p f) ^ 2 : ℚ) : ℝ) ≤
          ((4 * p ^ 2 * (φ.leafSize : ℚ) * acceptProbRat f * (1 - acceptProbRat f) : ℚ) : ℝ) := by
      push_cast; simpa [ns_p_rat_cast, acceptProbRat_cast] using hr
    exact_mod_cast hcast
  exact hr'

/-- **Theorem 1.2 (Formula Size `L(φ)` Form):**
For every De Morgan formula `φ` computing `f` and every `p ∈ [0, 1]`,
`NS_p(f) ≥ 1 - 2 · p · √(L(φ) · α(f) · (1 - α(f)))`. -/
theorem ns_p_ge_of_dmFormula {n : Nat} (φ : DMFormula n) (f : (Fin n → Bool) → Bool)
    (hf : ∀ x, φ.eval x = f x) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - 2 * p * Real.sqrt ((φ.leafSize : ℝ) * acceptProb f * (1 - acceptProb f)) ≤
      ns_p p f := by
  have hsq := ns_p_sq_sub_le φ f hf hp0 hp1
  have hα := acceptProb_bounds f
  have hrad_nn : 0 ≤ (φ.leafSize : ℝ) * acceptProb f * (1 - acceptProb f) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hα.1) (sub_nonneg.mpr hα.2)
  have hbound_nn :
      0 ≤ 2 * p * Real.sqrt ((φ.leafSize : ℝ) * acceptProb f * (1 - acceptProb f)) := by
    positivity
  have hsub_nn : 0 ≤ 1 - ns_p p f := by
    rw [ns_p_eq_of_full_partition]
    have hhp : 0 ≤ Hp p (trueSet f) (falseSet f) := Hp_nonneg hp0 hp1 _ _
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hhp) (le_of_lt h2)]
  have hsq2 : (1 - ns_p p f) ^ 2 ≤
      (2 * p * Real.sqrt ((φ.leafSize : ℝ) * acceptProb f * (1 - acceptProb f))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hrad_nn]
    linarith
  have hle : 1 - ns_p p f ≤
      2 * p * Real.sqrt ((φ.leafSize : ℝ) * acceptProb f * (1 - acceptProb f)) := by
    nlinarith
  linarith

/-- **Theorem 1.2 (Minimal De Morgan Formula Complexity `L*(f)` Form):**
For every `f : (Fin n → Bool) → Bool` and every `p ∈ [0, 1]`,
`NS_p(f) ≥ 1 - 2 · p · √(L*(f) · α(f) · (1 - α(f)))`. -/
theorem ns_p_ge_of_minLeafSize {n : Nat} (f : (Fin n → Bool) → Bool) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - 2 * p * Real.sqrt ((minLeafSize f : ℝ) * acceptProb f * (1 - acceptProb f)) ≤
      ns_p p f := by
  obtain ⟨φ, hφ, hsz, _⟩ := exists_minimal_dmFormula f
  rw [← hsz]
  exact ns_p_ge_of_dmFormula φ f hφ hp0 hp1

/-- **Original Report `Theorem 3.1` (Partial-Subset Noise-Stability Lower Bound):**
Let `f` be computed by a De Morgan formula `φ` of leaf size `s`, and let `g` satisfy `g⁻¹(1) ⊆ f⁻¹(1)`.
With `α = |g⁻¹(1)| / 2ⁿ` and `γ = |f⁻¹(1) \ g⁻¹(1)| / 2ⁿ`, for all `p ∈ [0, 1]`,
`NS_p(g) ≥ 1 - 2γ - 2 · p · √(s · α · (1 - α - γ))`. -/
theorem ns_p_subset_ge {n : Nat} (φ : DMFormula n) (f g : (Fin n → Bool) → Bool)
    (hf : ∀ x, φ.eval x = f x) (hsub : ∀ x, g x = true → f x = true)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let α : ℝ := ((trueSet g).card : ℝ) / (2 : ℝ) ^ n
    let γ : ℝ := (((trueSet f \ trueSet g).card : ℝ)) / (2 : ℝ) ^ n
    1 - 2 * γ - 2 * p * Real.sqrt ((φ.leafSize : ℝ) * α * (1 - α - γ)) ≤ ns_p p g := by
  intro α γ
  let A : Finset (Fin n → Bool) := trueSet g
  let B : Finset (Fin n → Bool) := falseSet f
  let C : Finset (Fin n → Bool) := trueSet f \ trueSet g
  have hsubA : A ⊆ trueSet f := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hsub x (Finset.mem_filter.mp hx).2⟩
  have hAB : Disjoint A B := Disjoint.mono_left hsubA (trueSet_disjoint_falseSet f)
  have hAC : Disjoint A C := disjoint_sdiff_self_right
  have hBC : Disjoint B C := Disjoint.mono_right Finset.sdiff_subset (trueSet_disjoint_falseSet f).symm
  have huniv : A ∪ B ∪ C = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true, A, B, C]
    by_cases hgx : x ∈ trueSet g
    · exact Or.inl (Or.inl hgx)
    · by_cases hfx : x ∈ trueSet f
      · exact Or.inr ⟨hfx, hgx⟩
      · have hbx : x ∈ falseSet f := by
          simp only [trueSet, falseSet, Finset.mem_filter, Finset.mem_univ, true_and] at hfx ⊢
          cases h : f x <;> simp_all
        exact Or.inl (Or.inr hbx)
  have hpart := ns_p_ge_of_partition hp0 hp1 g hAB hAC hBC huniv
    (fun a ha => (Finset.mem_filter.mp ha).2)
    (fun b hb => by
      by_contra hgt
      have hgb : g b = true := by cases h : g b <;> simp_all
      have hfb := hsub b hgb
      have hfb0 := (Finset.mem_filter.mp hb).2
      rw [hfb] at hfb0; cases hfb0)
  have hC_bound : Hp p (A ∪ B) C ≤ (C.card : ℝ) := Hp_le_card_right hp0 hp1 (A ∪ B) C
  have hB_card : ((B.card : ℝ)) / (2 : ℝ) ^ n = 1 - α - γ := by
    have hun : (A ∪ C) = trueSet f := Finset.union_sdiff_of_subset hsubA
    have hcard_AC : A.card + C.card = (trueSet f).card := by
      rw [← Finset.card_union_of_disjoint hAC, hun]
    have hcard_tot : (trueSet f).card + B.card = 2 ^ n := card_trueSet_add_falseSet f
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hreal : (A.card : ℝ) + (C.card : ℝ) + (B.card : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast (by omega : A.card + C.card + B.card = 2 ^ n)
    dsimp only [α, γ]
    field_simp [h2ne]
    linarith
  have hgb := generalized_khrapchenko_dmFormula φ hp0 hp1 A B
    (fun a ha => by rw [hf]; exact hsub a (Finset.mem_filter.mp ha).2)
    (fun b hb => by rw [hf]; exact (Finset.mem_filter.mp hb).2)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2ne : (2 : ℝ) ^ n ≠ 0 := ne_of_gt h2pos
  have h1aγ : 0 ≤ 1 - α - γ := by
    rw [← hB_card]; positivity
  have hrad_nn : 0 ≤ (φ.leafSize : ℝ) * α * (1 - α - γ) := by
    have hαnn : 0 ≤ α := by dsimp only [α]; positivity
    positivity
  have hHpAB_le : Hp p A B / (2 : ℝ) ^ n ≤
      p * Real.sqrt ((φ.leafSize : ℝ) * α * (1 - α - γ)) := by
    have hsq : (Hp p A B / (2 : ℝ) ^ n) ^ 2 ≤
        (p * Real.sqrt ((φ.leafSize : ℝ) * α * (1 - α - γ))) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hrad_nn, ← hB_card]
      dsimp only [α, A, B]
      have hdiv : Hp p A B ^ 2 / ((2 : ℝ) ^ n) ^ 2 ≤
          (p ^ 2 * (φ.leafSize : ℝ) * (A.card : ℝ) * (B.card : ℝ)) / ((2 : ℝ) ^ n) ^ 2 :=
        div_le_div_of_nonneg_right hgb (by positivity)
      have hrhs : p ^ 2 * ((φ.leafSize : ℝ) * ((A.card : ℝ) / (2 : ℝ) ^ n) *
          ((B.card : ℝ) / (2 : ℝ) ^ n)) =
          (p ^ 2 * (φ.leafSize : ℝ) * (A.card : ℝ) * (B.card : ℝ)) / ((2 : ℝ) ^ n) ^ 2 := by
        field_simp [h2ne]
      rw [hrhs]
      exact hdiv
    have hlhs_nn : 0 ≤ Hp p A B / (2 : ℝ) ^ n :=
      div_nonneg (Hp_nonneg hp0 hp1 A B) (le_of_lt h2pos)
    have hrhs_nn : 0 ≤ p * Real.sqrt ((φ.leafSize : ℝ) * α * (1 - α - γ)) := by positivity
    nlinarith
  have hCdiv : Hp p (A ∪ B) C / (2 : ℝ) ^ n ≤ γ := by
    dsimp only [γ, C]
    exact div_le_div_of_nonneg_right hC_bound (le_of_lt h2pos)
  have hpart' : 1 - γ - (2 * (Hp p A B / (2 : ℝ) ^ n) + Hp p (A ∪ B) C / (2 : ℝ) ^ n) ≤
      ns_p p g := by
    have heq : (2 * Hp p A B + Hp p (A ∪ B) C) / (2 : ℝ) ^ n =
        2 * (Hp p A B / (2 : ℝ) ^ n) + Hp p (A ∪ B) C / (2 : ℝ) ^ n := by ring
    dsimp only [γ, C] at hpart ⊢
    linarith [hpart]
  linarith

/-- Exact tightness witness for `Theorem 1.2`: a single-coordinate dictator has `NS_p(x_i) = 1 - p`. -/
theorem ns_p_lit_eq_one_sub_p {n : Nat} (p : ℝ) (i : Fin n) (pos : Bool) :
    ns_p p (fun x => if pos then x i else !x i) = 1 - p := by
  let f : (Fin n → Bool) → Bool := fun x => if pos then x i else !x i
  rw [ns_p_eq_of_full_partition]
  have hHp : Hp p (trueSet f) (falseSet f) = p * ((2 : ℝ) ^ n / 2) := by
    unfold Hp
    have hterm : ∀ a ∈ trueSet f,
        (∑ b ∈ falseSet f, noiseKernel p a b) = p := by
      intro a ha
      have ha' := (Finset.mem_filter.mp ha).2
      have heq : falseSet f = Finset.univ.filter (fun b : Fin n → Bool => b i = !a i) := by
        ext b
        simp only [falseSet, Finset.mem_filter, Finset.mem_univ, true_and]
        cases pos
        · simp only [f, Bool.false_eq_true, ↓reduceIte] at ha' ⊢
          cases ha_i : a i <;> cases hb_i : b i <;> simp_all
        · simp only [f, ↓reduceIte] at ha' ⊢
          cases ha_i : a i <;> cases hb_i : b i <;> simp_all
      rw [heq, sum_noiseKernel_ne_at p a i]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((trueSet f).card : ℝ) = (2 : ℝ) ^ n / 2 := by
      have hbij : (trueSet f).card = (falseSet f).card := by
        refine Finset.card_bij (fun a _ => flipBit a i) ?_ ?_ ?_
        · intro a ha
          have ha' := (Finset.mem_filter.mp ha).2
          simp only [falseSet, Finset.mem_filter, Finset.mem_univ, true_and]
          cases pos
          · simp only [f, Bool.false_eq_true, ↓reduceIte] at ha' ⊢
            simp [flipBit_self, ha']
          · simp only [f, ↓reduceIte] at ha' ⊢
            simp [flipBit_self, ha']
        · intro a₁ _ a₂ _ heq
          have := congrArg (fun x => flipBit x i) heq
          simpa using this
        · intro b hb
          refine ⟨flipBit b i, ?_, flipBit_flipBit b i⟩
          have hb' := (Finset.mem_filter.mp hb).2
          simp only [trueSet, Finset.mem_filter, Finset.mem_univ, true_and]
          cases pos
          · simp only [f, Bool.false_eq_true, ↓reduceIte] at hb' ⊢
            simp [flipBit_self, hb']
          · simp only [f, ↓reduceIte] at hb' ⊢
            simp [flipBit_self, hb']
      have htot := card_trueSet_add_falseSet f
      have h2t : 2 * (trueSet f).card = 2 ^ n := by omega
      have h2tR : 2 * ((trueSet f).card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast h2t
      linarith
    rw [hcard, mul_comm]
  rw [hHp]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2ne]

end NoiseStability

end PNP.DeMorganGeneralizedKhrapchenkoCore
