/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BunThalerDualCompositionCore
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coefficient Bounds & Homogeneous Norm Bounds for Bounded Polynomials

This module formalizes Section 2 (multilinear extension convexity) and Section 4 (`Lemma 4.1` and
`Theorem 4.2`) of Alexander A. Sherstov, *"Making Polynomials Robust to Noise"*, *Theory of
Computing* **9**(18):593–615 (2013), `doi:10.4086/toc.2013.v009a018` (*STOC 2012*, pp. 747–758,
`doi:10.1145/2213977.2214044`):

1. **First-Principles `4^d` Univariate Coefficient Bound (`Lemma 4.1`, `Eq. 4.2`–`Eq. 4.4`):**
   - Defines polynomial `ℓ₁` coefficient norm `polyL1Norm` and proves subadditivity and
     submultiplicativity (`polyL1Norm_mul`, `polyL1Norm_prod`).
   - Constructs the exact Lagrange-delta basis `lagrangeDeltaPoly d j` on the uniform Chebyshev
     grid `(d - 2j) / d` (`Eq. 4.3`), verifies exact interpolation (`lagrange_interp_grid`,
     `Eq. 4.4`), bounds `polyL1Norm (lagrangeDeltaPoly d j) ≤ 2^d * C(d, j)`, and deduces
     `∑_{i ≤ d} |a_i| ≤ 4^d * max_{j ≤ d} |p((d - 2j)/d)|` (`lemma_4_1_poly_l1_bound`).
2. **Multilinear Extension Convexity (`§2`), Fourier Bridge, & Homogeneous Bounds (`Theorem 4.2`):**
   - Lifts every `φ : Assignment n → ℝ` to its unique multilinear polynomial `mlExt φ` via
     `BunThalerDualCompositionCore.fourierCoeff`, establishes the `HasDegreeLe` ↔ `totalDegree`
     bridges, and proves `max_{[-1,1]^n} |φ| = max_{{-1,+1}^n} |φ|` (`mlExt_cube_max_bound`)
     using the independent product-Bernoulli measure `prodBernoulliWeight`.
   - Extracts the degree-`i` homogeneous component `homogPart φ i` and proves both
     `∑_{i ≤ d} |φ_i(x)| ≤ 4^d M` and `‖φ_i‖_∞ ≤ 4^d ‖φ‖_∞` (`theorem_4_2_homogPart_bound`).
-/

set_option autoImplicit false

namespace PNP.MarkovBoundedPolyHomogeneousCore

open scoped BigOperators
open Polynomial
open PNP.FiniteSearch (Assignment)
open PNP.BunThalerDualCompositionCore (boolPM boolPM_true boolPM_false boolPM_sq abs_boolPM
  fourierChar fourierChar_empty fourierCoeff fourier_expansion HasDegreeLe)

/-! ## Section 1: Univariate Polynomial `ℓ₁` Norm & `Lemma 4.1` (`4^d` Bound) -/

/-- Sum of absolute values of coefficients of a univariate real polynomial `p : ℝ[X]`. -/
noncomputable def polyL1Norm (p : ℝ[X]) : ℝ :=
  p.sum fun _ c => |c|

/-- Expresses `polyL1Norm p` as a `Finset.range (d + 1)` sum whenever `p.natDegree ≤ d`. -/
theorem polyL1Norm_eq_sum_range {p : ℝ[X]} {d : ℕ} (hd : p.natDegree ≤ d) :
    polyL1Norm p = ∑ i ∈ Finset.range (d + 1), |p.coeff i| := by
  dsimp only [polyL1Norm, Polynomial.sum]
  refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp _ hi).trans hd))) ?_
  intro i _ hnot
  have hc : p.coeff i = 0 := Polynomial.notMem_support_iff.mp hnot
  simp [hc]

/-- `polyL1Norm` is always nonnegative. -/
theorem polyL1Norm_nonneg (p : ℝ[X]) : 0 ≤ polyL1Norm p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- `polyL1Norm 0 = 0`. -/
@[simp] theorem polyL1Norm_zero : polyL1Norm 0 = 0 := by
  simp [polyL1Norm]

/-- `polyL1Norm (C a) = |a|`. -/
@[simp] theorem polyL1Norm_C (a : ℝ) : polyL1Norm (C a) = |a| := by
  rw [polyL1Norm_eq_sum_range (d := 0) (by simp)]
  simp

/-- Subadditivity of `polyL1Norm`. -/
theorem polyL1Norm_add (p q : ℝ[X]) : polyL1Norm (p + q) ≤ polyL1Norm p + polyL1Norm q := by
  let D := max p.natDegree q.natDegree
  have hp : p.natDegree ≤ D := le_max_left _ _
  have hq : q.natDegree ≤ D := le_max_right _ _
  have hpq : (p + q).natDegree ≤ D := (natDegree_add_le p q).trans le_rfl
  rw [polyL1Norm_eq_sum_range hpq, polyL1Norm_eq_sum_range hp, polyL1Norm_eq_sum_range hq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.coeff_add]
  exact abs_add_le _ _

/-- Subadditivity of `polyL1Norm` over finite sums. -/
theorem polyL1Norm_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    polyL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (polyL1Norm_add _ _).trans (by gcongr)

/-- Scaling law `polyL1Norm (C a * p) = |a| * polyL1Norm p`. -/
theorem polyL1Norm_C_mul (a : ℝ) (p : ℝ[X]) : polyL1Norm (C a * p) = |a| * polyL1Norm p := by
  rw [polyL1Norm_eq_sum_range (natDegree_C_mul_le a p), polyL1Norm_eq_sum_range le_rfl,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul, abs_mul]

/-- Bound `polyL1Norm (X - C a) ≤ 1 + |a|`. -/
theorem polyL1Norm_X_sub_C_le (a : ℝ) : polyL1Norm (X - C a) ≤ 1 + |a| := by
  have hdeg : (X - C a : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le X (C a)).trans (max_le natDegree_X_le (by simp))
  rw [polyL1Norm_eq_sum_range hdeg, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
    abs_neg, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, sub_zero, abs_one]
  linarith

/-- Submultiplicativity `polyL1Norm (p * q) ≤ polyL1Norm p * polyL1Norm q`. -/
theorem polyL1Norm_mul (p q : ℝ[X]) : polyL1Norm (p * q) ≤ polyL1Norm p * polyL1Norm q := by
  let N := p.natDegree + q.natDegree
  have hp : p.natDegree ≤ N := Nat.le_add_right _ _
  have hq : q.natDegree ≤ N := Nat.le_add_left _ _
  have hpq : (p * q).natDegree ≤ N := natDegree_mul_le
  rw [polyL1Norm_eq_sum_range hpq, polyL1Norm_eq_sum_range hp, polyL1Norm_eq_sum_range hq]
  calc ∑ k ∈ Finset.range (N + 1), |(p * q).coeff k|
      ≤ ∑ k ∈ Finset.range (N + 1),
          ∑ ij ∈ Finset.antidiagonal k, |p.coeff ij.1| * |q.coeff ij.2| := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Polynomial.coeff_mul]
        calc |∑ ij ∈ Finset.antidiagonal k, p.coeff ij.1 * q.coeff ij.2|
            ≤ ∑ ij ∈ Finset.antidiagonal k, |p.coeff ij.1 * q.coeff ij.2| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ ij ∈ Finset.antidiagonal k, |p.coeff ij.1| * |q.coeff ij.2| := by
              refine Finset.sum_congr rfl fun ij _ => abs_mul _ _
    _ ≤ (∑ i ∈ Finset.range (N + 1), |p.coeff i|) *
          (∑ j ∈ Finset.range (N + 1), |q.coeff j|) := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have hsigma : (∑ k ∈ Finset.range (N + 1),
            ∑ ij ∈ Finset.antidiagonal k, |p.coeff ij.1| * |q.coeff ij.2|) =
            ∑ x ∈ (Finset.range (N + 1)).sigma Finset.antidiagonal,
              |p.coeff x.2.1| * |q.coeff x.2.2| :=
          (Finset.sum_sigma (Finset.range (N + 1)) Finset.antidiagonal
            (fun x => |p.coeff x.2.1| * |q.coeff x.2.2|)).symm
        let emb : (Σ k : ℕ, ℕ × ℕ) → ℕ × ℕ := fun x => x.2
        have hinj : Set.InjOn emb ((Finset.range (N + 1)).sigma Finset.antidiagonal : Set _) := by
          rintro ⟨k₁, ⟨a₁, b₁⟩⟩ h1 ⟨k₂, ⟨a₂, b₂⟩⟩ h2 heq
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range,
            Finset.mem_antidiagonal] at h1 h2
          simp only [emb] at heq
          rcases heq with ⟨rfl, rfl⟩
          have hk : k₁ = k₂ := by omega
          subst hk; rfl
        have hsub : ((Finset.range (N + 1)).sigma Finset.antidiagonal).image emb ⊆
            Finset.range (N + 1) ×ˢ Finset.range (N + 1) := by
          intro ij hij
          rw [Finset.mem_image] at hij
          obtain ⟨⟨k, ⟨a, b⟩⟩, hk, rfl⟩ := hij
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hk
          dsimp only [emb]
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          omega
        rw [hsigma]
        have himg : (∑ x ∈ (Finset.range (N + 1)).sigma Finset.antidiagonal,
            |p.coeff x.2.1| * |q.coeff x.2.2|) =
            ∑ ij ∈ ((Finset.range (N + 1)).sigma Finset.antidiagonal).image emb,
              |p.coeff ij.1| * |q.coeff ij.2| := by
          rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
        rw [himg]
        calc ∑ ij ∈ ((Finset.range (N + 1)).sigma Finset.antidiagonal).image emb,
              |p.coeff ij.1| * |q.coeff ij.2|
            ≤ ∑ ij ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
                |p.coeff ij.1| * |q.coeff ij.2| :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ = ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
                |p.coeff i| * |q.coeff j| := Finset.sum_product ..

/-- Submultiplicativity of `polyL1Norm` over finite products. -/
theorem polyL1Norm_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    polyL1Norm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, polyL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty, ← C_1, polyL1Norm_C]
      norm_num
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact (polyL1Norm_mul _ _).trans
        (mul_le_mul_of_nonneg_left ih (polyL1Norm_nonneg _))

/-- Uniform grid node `(d - 2j) / d ∈ [-1, 1]` used in `Lemma 4.1`. -/
noncomputable def chebGridNode (d j : ℕ) : ℝ :=
  ((d : ℝ) - 2 * (j : ℝ)) / (d : ℝ)

/-- Every `chebGridNode d j` (`j ≤ d`, `1 ≤ d`) lies in `[-1, 1]`. -/
theorem chebGridNode_mem_Icc {d j : ℕ} (hd : 1 ≤ d) (hj : j ≤ d) :
    chebGridNode d j ∈ Set.Icc (-1 : ℝ) 1 := by
  dsimp only [chebGridNode]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hj_le : (j : ℝ) ≤ (d : ℝ) := by exact_mod_cast hj
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hd_pos]; linarith
  · rw [div_le_iff₀ hd_pos]; linarith

/-- Every `chebGridNode d j` (`j ≤ d`, even at `d = 0`) lies in `[-1, 1]`. -/
theorem chebGridNode_mem_Icc_all {d j : ℕ} (hj : j ≤ d) :
    chebGridNode d j ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hd : 1 ≤ d
  · exact chebGridNode_mem_Icc hd hj
  · have hd0 : d = 0 := by omega
    subst hd0
    have hj0 : j = 0 := by omega
    subst hj0
    simp [chebGridNode]

/-- Injectivity of `chebGridNode d` on `Finset.range (d + 1)` (`1 ≤ d`). -/
theorem chebGridNode_injOn {d : ℕ} (hd : 1 ≤ d) :
    Set.InjOn (chebGridNode d) (Finset.range (d + 1)) := by
  intro i _ j _ hij
  dsimp only [chebGridNode] at hij
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have h1 : (d : ℝ) - 2 * (i : ℝ) = (d : ℝ) - 2 * (j : ℝ) := (div_left_inj' hd_ne).mp hij
  have h2 : (i : ℝ) = (j : ℝ) := by linarith
  exact_mod_cast h2

/-- Explicit Lagrange-delta polynomial `q_j` (`Eq. 4.3`) of degree `d` on `chebGridNode d`. -/
noncomputable def lagrangeDeltaPoly (d j : ℕ) : ℝ[X] :=
  C ((-1 : ℝ) ^ j * ((d : ℝ) ^ d / ((d.factorial : ℝ) * (2 : ℝ) ^ d)) *
      ((Nat.choose d j : ℕ) : ℝ)) *
    ∏ i ∈ (Finset.range (d + 1)).erase j, (X - C (chebGridNode d i))

/-- Degree of `lagrangeDeltaPoly d j` is at most `d`. -/
theorem lagrangeDeltaPoly_natDegree_le (d j : ℕ) :
    (lagrangeDeltaPoly d j).natDegree ≤ d := by
  by_cases hj : j ≤ d
  · dsimp only [lagrangeDeltaPoly]
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_prod_le _ _).trans ?_
    have hle : ∑ i ∈ (Finset.range (d + 1)).erase j, (X - C (chebGridNode d i)).natDegree ≤
        ∑ _i ∈ (Finset.range (d + 1)).erase j, 1 :=
      Finset.sum_le_sum fun _ _ => (natDegree_sub_le X _).trans (max_le natDegree_X_le (by simp))
    refine hle.trans ?_
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    have hmem : j ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.card_erase_of_mem hmem, Finset.card_range]
    omega
  · have hch : Nat.choose d j = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)
    have hzero : lagrangeDeltaPoly d j = 0 := by
      simp [lagrangeDeltaPoly, hch]
    rw [hzero, natDegree_zero]
    exact Nat.zero_le d

private theorem prod_range_sub_eq_factorial (j : ℕ) :
    ∏ i ∈ Finset.range j, (j - i) = j.factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Finset.prod_range_succ']
      have hrew : ∀ i ∈ Finset.range j, j + 1 - (i + 1) = j - i := fun i _ => by omega
      rw [Finset.prod_congr rfl hrew, ih, Nat.sub_zero, Nat.factorial_succ]
      ring

private theorem prod_range_succ_eq_factorial (k : ℕ) :
    ∏ m ∈ Finset.range k, (m + 1) = k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      ring

private theorem prod_range_add_nat {α : Type*} [CommMonoid α] (f : ℕ → α) (a b : ℕ) :
    ∏ i ∈ Finset.range (a + b), f i =
      (∏ i ∈ Finset.range a, f i) * ∏ j ∈ Finset.range b, f (a + j) := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [← add_assoc, Finset.prod_range_succ, Finset.prod_range_succ, ih, mul_assoc]

private theorem prod_range_desc_eq_factorial {d k : ℕ} (hk : k ≤ d) :
    (∏ i ∈ Finset.range k, (d - i)) * (d - k).factorial = d.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hk' : k ≤ d := by omega
      rw [Finset.prod_range_succ, mul_assoc]
      have hfac : (d - k) * (d - (k + 1)).factorial = (d - k).factorial := by
        have hpos : d - k = (d - (k + 1)) + 1 := by omega
        rw [hpos, Nat.factorial_succ]
      rw [hfac]
      exact ih hk'

private theorem factorial_mul_prod_range_shift (k b : ℕ) :
    k.factorial * ∏ j ∈ Finset.range b, (k + 1 + j) = (k + b).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih, ← add_assoc, Nat.factorial_succ (k + b)]
      ring

/-- Exact grid-node product formula for `chebGridNode d j - chebGridNode d i` (`1 ≤ d`, `j ≤ d`). -/
theorem prod_sub_chebGridNode_eq {d j : ℕ} (hd : 1 ≤ d) (hj : j ≤ d) :
    (∏ i ∈ (Finset.range (d + 1)).erase j, (chebGridNode d j - chebGridNode d i)) =
      (-1 : ℝ) ^ j * ((2 : ℝ) ^ d / (d : ℝ) ^ d) *
        ((j.factorial : ℝ) * ((d - j).factorial : ℝ)) := by
  have hsplit : (Finset.range (d + 1)).erase j =
      Finset.range j ∪ Finset.Ico (j + 1) (d + 1) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range j) (Finset.Ico (j + 1) (d + 1)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have hdiff : ∀ i : ℕ, chebGridNode d j - chebGridNode d i =
      2 * ((i : ℝ) - (j : ℝ)) / (d : ℝ) := fun i => by
    dsimp only [chebGridNode]
    ring
  have hleft : (∏ i ∈ Finset.range j, (chebGridNode d j - chebGridNode d i)) =
      (-2 / (d : ℝ)) ^ j * (j.factorial : ℝ) := by
    have hcongr : ∀ i ∈ Finset.range j,
        chebGridNode d j - chebGridNode d i = (-2 / (d : ℝ)) * ((j - i : ℕ) : ℝ) := by
      intro i hi
      have hij : i ≤ j := (Finset.mem_range.mp hi).le
      rw [hdiff, Nat.cast_sub hij]
      ring
    rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range]
    congr 1
    exact_mod_cast prod_range_sub_eq_factorial j
  let embM : ℕ ↪ ℕ := ⟨fun m => j + 1 + m, fun _ _ h => by dsimp only at h; omega⟩
  have hico : Finset.Ico (j + 1) (d + 1) = (Finset.range (d - j)).map embM := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨i - (j + 1), by omega, ?_⟩
      change j + 1 + (i - (j + 1)) = i
      omega
    · rintro ⟨m, hm, him⟩
      have hm_lt : m < d - j := hm
      change j + 1 + m = i at him
      subst him
      exact ⟨by omega, by omega⟩
  have hright : (∏ i ∈ Finset.Ico (j + 1) (d + 1), (chebGridNode d j - chebGridNode d i)) =
      (2 / (d : ℝ)) ^ (d - j) * ((d - j).factorial : ℝ) := by
    rw [hico, Finset.prod_map]
    have hcongr : ∀ m ∈ Finset.range (d - j),
        chebGridNode d j - chebGridNode d (embM m) =
          (2 / (d : ℝ)) * ((m + 1 : ℕ) : ℝ) := fun m _ => by
      change chebGridNode d j - chebGridNode d (j + 1 + m) = (2 / (d : ℝ)) * ((m + 1 : ℕ) : ℝ)
      rw [hdiff]
      push_cast
      ring
    rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range]
    congr 1
    exact_mod_cast prod_range_succ_eq_factorial (d - j)
  rw [hleft, hright]
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have hpow2 : (-2 / (d : ℝ)) ^ j * (2 / (d : ℝ)) ^ (d - j) =
      (-1 : ℝ) ^ j * ((2 : ℝ) ^ d / (d : ℝ) ^ d) := by
    rw [show (-2 / (d : ℝ)) = (-1 : ℝ) * (2 / (d : ℝ)) by ring, mul_pow, mul_assoc,
      ← pow_add (2 / (d : ℝ)) j (d - j), Nat.add_sub_of_le hj, div_pow]
  calc ((-2 / (d : ℝ)) ^ j * (j.factorial : ℝ)) *
        ((2 / (d : ℝ)) ^ (d - j) * ((d - j).factorial : ℝ))
      = ((-2 / (d : ℝ)) ^ j * (2 / (d : ℝ)) ^ (d - j)) *
          ((j.factorial : ℝ) * ((d - j).factorial : ℝ)) := by ring
    _ = (-1 : ℝ) ^ j * ((2 : ℝ) ^ d / (d : ℝ) ^ d) *
          ((j.factorial : ℝ) * ((d - j).factorial : ℝ)) := by rw [hpow2]

/-- Exact delta evaluation of `lagrangeDeltaPoly d j` on `chebGridNode d k` (`j, k ≤ d`). -/
theorem lagrangeDeltaPoly_eval {d j k : ℕ} (hj : j ≤ d) (hk : k ≤ d) :
    (lagrangeDeltaPoly d j).eval (chebGridNode d k) = if k = j then 1 else 0 := by
  by_cases hd : d = 0
  · subst hd
    have hj0 : j = 0 := by omega
    have hk0 : k = 0 := by omega
    subst hj0 hk0
    simp [lagrangeDeltaPoly]
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
    dsimp only [lagrangeDeltaPoly]
    rw [eval_mul, eval_C, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte]
      rw [prod_sub_chebGridNode_eq hd1 hk]
      have hfac_ch := Nat.choose_mul_factorial_mul_factorial hk
      have hfac_ch' : Nat.choose d k * (k.factorial * (d - k).factorial) = d.factorial := by
        rw [← mul_assoc]; exact hfac_ch
      have hch_real : ((Nat.choose d k : ℕ) : ℝ) * ((k.factorial : ℝ) * ((d - k).factorial : ℝ)) =
          (d.factorial : ℝ) := by
        exact_mod_cast hfac_ch'
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd
      have hdfac_ne : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
      calc (-1 : ℝ) ^ k * ((d : ℝ) ^ d / ((d.factorial : ℝ) * (2 : ℝ) ^ d)) *
            ((Nat.choose d k : ℕ) : ℝ) *
            ((-1 : ℝ) ^ k * ((2 : ℝ) ^ d / (d : ℝ) ^ d) *
              ((k.factorial : ℝ) * ((d - k).factorial : ℝ)))
          = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
              (((d : ℝ) ^ d / ((d.factorial : ℝ) * (2 : ℝ) ^ d)) *
                ((2 : ℝ) ^ d / (d : ℝ) ^ d)) *
              (((Nat.choose d k : ℕ) : ℝ) * ((k.factorial : ℝ) * ((d - k).factorial : ℝ))) := by
            ring
        _ = 1 * (d.factorial : ℝ)⁻¹ * (d.factorial : ℝ) := by
            rw [← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, hch_real]
            congr 1
            field_simp [hd_ne, hdfac_ne]
        _ = 1 := by field_simp [hdfac_ne]
    · simp only [hkj, ↓reduceIte]
      have hkmem : k ∈ (Finset.range (d + 1)).erase j :=
        Finset.mem_erase.mpr ⟨hkj, Finset.mem_range.mpr (by omega)⟩
      have hzero : ∏ i ∈ (Finset.range (d + 1)).erase j,
          (chebGridNode d k - chebGridNode d i) = 0 :=
        Finset.prod_eq_zero hkmem (sub_self _)
      rw [hzero, mul_zero]

/-- **`Eq. 4.4` (`lagrange_interp_grid`):** exact representation of any degree-`≤ d` univariate
polynomial in the `lagrangeDeltaPoly` basis on `chebGridNode d`. -/
theorem lagrange_interp_grid {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    p = ∑ j ∈ Finset.range (d + 1), C (p.eval (chebGridNode d j)) * lagrangeDeltaPoly d j := by
  by_cases hd : d = 0
  · subst hd
    have hp0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hp
    rw [eq_C_of_natDegree_eq_zero hp0]
    simp [lagrangeDeltaPoly]
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
    let q : ℝ[X] :=
      ∑ j ∈ Finset.range (d + 1), C (p.eval (chebGridNode d j)) * lagrangeDeltaPoly d j
    change p = q
    have hq_deg : q.natDegree ≤ d := by
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
      refine (natDegree_C_mul_le _ _).trans (lagrangeDeltaPoly_natDegree_le d j)
    have hpq_deg : (p - q).natDegree ≤ d := (natDegree_sub_le p q).trans (max_le hp hq_deg)
    have hroots : ∀ k ∈ Finset.range (d + 1), (p - q).eval (chebGridNode d k) = 0 := by
      intro k hk
      have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [eval_sub, eval_finsetSum]
      have hq_eval : ∑ j ∈ Finset.range (d + 1),
          (C (p.eval (chebGridNode d j)) * lagrangeDeltaPoly d j).eval (chebGridNode d k) =
          p.eval (chebGridNode d k) := by
        have hcongr : ∀ j ∈ Finset.range (d + 1),
            (C (p.eval (chebGridNode d j)) * lagrangeDeltaPoly d j).eval (chebGridNode d k) =
              if j = k then p.eval (chebGridNode d k) else 0 := fun j hj => by
          have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [eval_mul, eval_C, lagrangeDeltaPoly_eval hj_le hk_le]
          by_cases hjk : j = k
          · subst hjk
            simp
          · have hkj : k ≠ j := fun h => hjk h.symm
            simp [hjk, hkj]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
        simp [hk]
      rw [hq_eval, sub_self]
    by_contra hne
    have hpq_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
    let S : Finset ℝ := (Finset.range (d + 1)).image (chebGridNode d)
    have hS_sub : S ⊆ (p - q).roots.toFinset := by
      intro r hr
      rw [Finset.mem_image] at hr
      obtain ⟨k, hk, rfl⟩ := hr
      exact Multiset.mem_toFinset.mpr ((mem_roots hpq_ne).mpr (hroots k hk))
    have hcard_S : S.card = d + 1 := by
      rw [Finset.card_image_of_injOn (chebGridNode_injOn hd1), Finset.card_range]
    have hcard_le : S.card ≤ (p - q).roots.card :=
      (Finset.card_le_card hS_sub).trans (Multiset.toFinset_card_le _)
    have hcontra := (hcard_le.trans (card_roots' (p - q))).trans hpq_deg
    omega

/-- Sherstov's exact `ℕ` product identity for `Lemma 4.1`:
`∏_{i=0}^d (d + |d - 2i|) = 2^{d+1} * d! * d * C(d - 1, ⌊d/2⌋)` (`1 ≤ d`). -/
theorem prod_d_add_abs_sub_two_mul {d : ℕ} (hd : 1 ≤ d) :
    (∏ i ∈ Finset.range (d + 1), (d + Int.natAbs ((d : ℤ) - 2 * (i : ℤ)))) =
      2 ^ (d + 1) * d.factorial * d * Nat.choose (d - 1) (d / 2) := by
  have hsplit : d + 1 = (d / 2 + 1) + (d - d / 2) := by omega
  conv_lhs => rw [hsplit, prod_range_add_nat]
  have hleft : (∏ i ∈ Finset.range (d / 2 + 1), (d + Int.natAbs ((d : ℤ) - 2 * (i : ℤ)))) =
      2 ^ (d / 2 + 1) * ∏ i ∈ Finset.range (d / 2 + 1), (d - i) := by
    have hcongr : ∀ i ∈ Finset.range (d / 2 + 1),
        d + Int.natAbs ((d : ℤ) - 2 * (i : ℤ)) = 2 * (d - i) := fun i hi => by
      have hi_le : 2 * i ≤ d := by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        omega
      have hz : ((d : ℤ) - 2 * (i : ℤ)) = (((d - 2 * i : ℕ) : ℤ)) := by
        zify [hi_le]
      rw [hz, Int.natAbs_natCast]
      omega
    rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range]
  have hright : (∏ m ∈ Finset.range (d - d / 2),
        (d + Int.natAbs ((d : ℤ) - 2 * (((d / 2 + 1 + m : ℕ) : ℤ))))) =
      2 ^ (d - d / 2) * ∏ m ∈ Finset.range (d - d / 2), (d / 2 + 1 + m) := by
    have hcongr : ∀ m ∈ Finset.range (d - d / 2),
        d + Int.natAbs ((d : ℤ) - 2 * (((d / 2 + 1 + m : ℕ) : ℤ))) =
          2 * (d / 2 + 1 + m) := fun m _ => by
      have hm_ge : d ≤ 2 * (d / 2 + 1 + m) := by omega
      have hz : (d : ℤ) - 2 * (((d / 2 + 1 + m : ℕ) : ℤ)) =
          -(((2 * (d / 2 + 1 + m) - d : ℕ) : ℤ)) := by
        zify [hm_ge]; ring
      rw [hz, Int.natAbs_neg, Int.natAbs_natCast]
      omega
    rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range]
  rw [hleft, hright]
  have hfac_pos : 0 < (d - (d / 2 + 1)).factorial * (d / 2).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hfac_pos
  have h1 : (∏ i ∈ Finset.range (d / 2 + 1), (d - i)) * (d - (d / 2 + 1)).factorial =
      d.factorial :=
    prod_range_desc_eq_factorial (by omega)
  have h2 : (d / 2).factorial * ∏ m ∈ Finset.range (d - d / 2), (d / 2 + 1 + m) = d.factorial := by
    have heq := factorial_mul_prod_range_shift (d / 2) (d - d / 2)
    rwa [Nat.add_sub_of_le (by omega)] at heq
  have hch : Nat.choose (d - 1) (d / 2) * (d / 2).factorial * (d - 1 - d / 2).factorial =
      (d - 1).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hsub_eq : d - 1 - d / 2 = d - (d / 2 + 1) := by omega
  have hdmul : d * (d - 1).factorial = d.factorial := Nat.mul_factorial_pred (by omega)
  calc (2 ^ (d / 2 + 1) * ∏ i ∈ Finset.range (d / 2 + 1), (d - i)) *
        (2 ^ (d - d / 2) * ∏ m ∈ Finset.range (d - d / 2), (d / 2 + 1 + m)) *
        ((d - (d / 2 + 1)).factorial * (d / 2).factorial)
      = (2 ^ (d / 2 + 1) * 2 ^ (d - d / 2)) *
          ((∏ i ∈ Finset.range (d / 2 + 1), (d - i)) * (d - (d / 2 + 1)).factorial) *
          ((d / 2).factorial * ∏ m ∈ Finset.range (d - d / 2), (d / 2 + 1 + m)) := by ring
    _ = 2 ^ (d + 1) * d.factorial * d.factorial := by
        have hexp : 2 ^ (d / 2 + 1) * 2 ^ (d - d / 2) = 2 ^ (d + 1) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hexp, h1, h2]
    _ = 2 ^ (d + 1) * d.factorial * (d * (d - 1).factorial) := by rw [hdmul]
    _ = 2 ^ (d + 1) * d.factorial * (d * (Nat.choose (d - 1) (d / 2) *
          (d / 2).factorial * (d - 1 - d / 2).factorial)) := by rw [hch]
    _ = 2 ^ (d + 1) * d.factorial * d * Nat.choose (d - 1) (d / 2) *
          ((d - (d / 2 + 1)).factorial * (d / 2).factorial) := by
        rw [hsub_eq]; ring

/-- Bound `polyL1Norm (lagrangeDeltaPoly d j) ≤ 2^d * C(d, j)` for every `j ≤ d`. -/
theorem lagrangeDeltaPoly_l1Norm_le {d j : ℕ} (hj : j ≤ d) :
    polyL1Norm (lagrangeDeltaPoly d j) ≤ (2 : ℝ) ^ d * ((Nat.choose d j : ℕ) : ℝ) := by
  by_cases hd : d = 0
  · subst hd
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [lagrangeDeltaPoly, pow_zero, Nat.cast_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, Nat.choose_self, Finset.range_one, Finset.erase_singleton,
      Finset.prod_empty, zero_add, div_one]
    rw [polyL1Norm_C]
    norm_num
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
    dsimp only [lagrangeDeltaPoly]
    rw [polyL1Norm_C_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hc_nn : (0 : ℝ) ≤ (d : ℝ) ^ d / ((d.factorial : ℝ) * (2 : ℝ) ^ d) := by positivity
    rw [abs_of_nonneg hc_nn, Nat.abs_cast]
    have hprod_le : polyL1Norm (∏ i ∈ (Finset.range (d + 1)).erase j, (X - C (chebGridNode d i))) ≤
        ∏ i ∈ (Finset.range (d + 1)).erase j, (1 + |chebGridNode d i|) := by
      refine (polyL1Norm_prod _ _).trans ?_
      gcongr with i
      · intro _ _
        exact polyL1Norm_nonneg _
      · exact polyL1Norm_X_sub_C_le _
    have hfactor : ∀ i : ℕ, 1 + |chebGridNode d i| =
        (((d + Int.natAbs ((d : ℤ) - 2 * (i : ℤ)) : ℕ) : ℝ)) / (d : ℝ) := fun i => by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      dsimp only [chebGridNode]
      rw [abs_div, abs_of_pos hd_pos, one_add_div hd_pos.ne']
      have habs : |(d : ℝ) - 2 * (i : ℝ)| = ((Int.natAbs ((d : ℤ) - 2 * (i : ℤ)) : ℕ) : ℝ) := by
        have hcast : (d : ℝ) - 2 * (i : ℝ) = (((d : ℤ) - 2 * (i : ℤ) : ℤ) : ℝ) := by
          push_cast; ring
        rw [hcast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [habs]
      push_cast
      ring
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hjmem : j ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    let Mj : ℕ := d + Int.natAbs ((d : ℤ) - 2 * (j : ℤ))
    have hMj_ge : (d : ℝ) ≤ (Mj : ℝ) := by exact_mod_cast (by omega : d ≤ Mj)
    have hMj_pos : (0 : ℝ) < (Mj : ℝ) := lt_of_lt_of_le hd_pos hMj_ge
    have hprod_eq : (∏ i ∈ (Finset.range (d + 1)).erase j, (1 + |chebGridNode d i|)) *
        (Mj : ℝ) = (∏ i ∈ Finset.range (d + 1),
          ((d + Int.natAbs ((d : ℤ) - 2 * (i : ℤ)) : ℕ) : ℝ)) / (d : ℝ) ^ d := by
      have hcongr : ∀ i ∈ (Finset.range (d + 1)).erase j,
          1 + |chebGridNode d i| =
            ((d + Int.natAbs ((d : ℤ) - 2 * (i : ℤ)) : ℕ) : ℝ) / (d : ℝ) :=
        fun i _ => hfactor i
      rw [Finset.prod_congr rfl hcongr, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_erase_of_mem hjmem, Finset.card_range, Nat.add_sub_cancel]
      have hmul_j : (∏ i ∈ (Finset.range (d + 1)).erase j,
          ((d + Int.natAbs ((d : ℤ) - 2 * (i : ℤ)) : ℕ) : ℝ)) * (Mj : ℝ) =
          ∏ i ∈ Finset.range (d + 1),
            ((d + Int.natAbs ((d : ℤ) - 2 * (i : ℤ)) : ℕ) : ℝ) := by
        rw [mul_comm]
        exact Finset.mul_prod_erase (Finset.range (d + 1))
          (fun i => ((d + Int.natAbs ((d : ℤ) - 2 * (i : ℤ)) : ℕ) : ℝ)) hjmem
      rw [div_mul_eq_mul_div, hmul_j]
    have hprod_real : (∏ i ∈ Finset.range (d + 1),
        ((d + Int.natAbs ((d : ℤ) - 2 * (i : ℤ)) : ℕ) : ℝ)) =
        (2 : ℝ) ^ (d + 1) * (d.factorial : ℝ) * (d : ℝ) *
          ((Nat.choose (d - 1) (d / 2) : ℕ) : ℝ) := by
      exact_mod_cast prod_d_add_abs_sub_two_mul hd1
    have hch_bound : ((Nat.choose (d - 1) (d / 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
      have hnat : Nat.choose (d - 1) (d / 2) ≤
          ∑ k ∈ Finset.range ((d - 1) + 1), Nat.choose (d - 1) k :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      rw [Nat.sum_range_choose] at hnat
      exact_mod_cast hnat
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hdfac_ne : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
    have h2_ne : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    calc ((d : ℝ) ^ d / ((d.factorial : ℝ) * (2 : ℝ) ^ d)) * ((Nat.choose d j : ℕ) : ℝ) *
          polyL1Norm (∏ i ∈ (Finset.range (d + 1)).erase j, (X - C (chebGridNode d i)))
        ≤ ((d : ℝ) ^ d / ((d.factorial : ℝ) * (2 : ℝ) ^ d)) * ((Nat.choose d j : ℕ) : ℝ) *
            (∏ i ∈ (Finset.range (d + 1)).erase j, (1 + |chebGridNode d i|)) := by gcongr
      _ = ((d : ℝ) ^ d / ((d.factorial : ℝ) * (2 : ℝ) ^ d)) * ((Nat.choose d j : ℕ) : ℝ) *
            (((∏ i ∈ Finset.range (d + 1),
              ((d + Int.natAbs ((d : ℤ) - 2 * (i : ℤ)) : ℕ) : ℝ)) / (d : ℝ) ^ d) / (Mj : ℝ)) := by
            congr 1
            exact eq_div_of_mul_eq hMj_pos.ne' hprod_eq
      _ = ((2 : ℝ) * (d : ℝ) / (Mj : ℝ)) *
            ((Nat.choose (d - 1) (d / 2) : ℕ) : ℝ) * ((Nat.choose d j : ℕ) : ℝ) := by
            rw [hprod_real, pow_succ]
            field_simp [hd_ne, hdfac_ne, h2_ne, hMj_pos.ne']
      _ ≤ 2 * (2 : ℝ) ^ (d - 1) * ((Nat.choose d j : ℕ) : ℝ) := by
            have hfrac : (2 : ℝ) * (d : ℝ) / (Mj : ℝ) ≤ 2 := by
              rw [div_le_iff₀ hMj_pos]
              nlinarith
            gcongr
      _ = (2 : ℝ) ^ d * ((Nat.choose d j : ℕ) : ℝ) := by
            have hpow : (2 : ℝ) * (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ d := by
              rw [← pow_succ', Nat.sub_add_cancel hd1]
            rw [hpow]

/-- **`Lemma 4.1` (`lemma_4_1_poly_l1_bound`, `Eq. 4.2`):**
if `p : ℝ[X]` has degree `≤ d` and `|p((d - 2j)/d)| ≤ M` for all `j ≤ d`,
then `∑_{i=0}^d |p.coeff i| ≤ 4^d * M`. -/
theorem lemma_4_1_poly_l1_bound {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) {M : ℝ}
    (hM : 0 ≤ M) (hgrid : ∀ j ≤ d, |p.eval (chebGridNode d j)| ≤ M) :
    polyL1Norm p ≤ (4 : ℝ) ^ d * M := by
  conv_lhs => rw [lagrange_interp_grid hp]
  calc polyL1Norm (∑ j ∈ Finset.range (d + 1),
        C (p.eval (chebGridNode d j)) * lagrangeDeltaPoly d j)
      ≤ ∑ j ∈ Finset.range (d + 1),
          polyL1Norm (C (p.eval (chebGridNode d j)) * lagrangeDeltaPoly d j) :=
        polyL1Norm_sum _ _
    _ = ∑ j ∈ Finset.range (d + 1),
          |p.eval (chebGridNode d j)| * polyL1Norm (lagrangeDeltaPoly d j) := by
        refine Finset.sum_congr rfl fun j _ => polyL1Norm_C_mul _ _
    _ ≤ ∑ j ∈ Finset.range (d + 1), M * ((2 : ℝ) ^ d * ((Nat.choose d j : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact mul_le_mul (hgrid j hj_le) (lagrangeDeltaPoly_l1Norm_le hj_le)
          (polyL1Norm_nonneg _) hM
    _ = M * (2 : ℝ) ^ d * ∑ j ∈ Finset.range (d + 1), ((Nat.choose d j : ℕ) : ℝ) := by
        have hcongr : ∀ j ∈ Finset.range (d + 1),
            M * ((2 : ℝ) ^ d * ((Nat.choose d j : ℕ) : ℝ)) =
              (M * (2 : ℝ) ^ d) * ((Nat.choose d j : ℕ) : ℝ) := fun j _ => by ring
        rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
    _ = (4 : ℝ) ^ d * M := by
        have hch : (∑ j ∈ Finset.range (d + 1), ((Nat.choose d j : ℕ) : ℝ)) = (2 : ℝ) ^ d := by
          exact_mod_cast Nat.sum_range_choose d
        rw [hch, mul_assoc M, ← pow_add, ← two_mul, pow_mul]
        norm_num
        ring

/-! ## Section 2: Multilinear Extension Convexity (`§2`), Fourier Bridge, & `Theorem 4.2` -/

/-- Sum over `Assignment n` of a coordinatewise product `∏ j, g j (x j)` factors as
`∏ j, (g j false + g j true)`. -/
theorem sum_assignment_prod_eq_prod_add :
    ∀ {n : ℕ} (g : Fin n → Bool → ℝ),
      (∑ x : Assignment n, ∏ j : Fin n, g j (x j)) =
        ∏ j : Fin n, (g j false + g j true)
  | 0, g => by simp
  | n + 1, g => by
      let e : (Bool × Assignment n) ≃ Assignment (n + 1) :=
        { toFun := fun p i => i.cases p.1 p.2
          invFun := fun x => (x 0, fun i => x i.succ)
          left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
          right_inv := fun _ => funext (Fin.cases rfl (fun _ => rfl)) }
      rw [← e.sum_comp]
      have hbody : ∀ p : Bool × Assignment n,
          (∏ j : Fin (n + 1), g j (e p j)) =
            g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j) := fun p => by
        rw [Fin.prod_univ_succ]
        rfl
      simp_rw [hbody, Fintype.sum_prod_type, Fintype.sum_bool]
      rw [← Finset.mul_sum, ← Finset.mul_sum, Fin.prod_univ_succ,
        sum_assignment_prod_eq_prod_add (fun j => g j.succ)]
      ring

/-- Exact inner-product orthogonality between two Walsh–Fourier characters over `Assignment n`. -/
theorem sum_assignment_fourierChar_mul {n : ℕ} (T S : Finset (Fin n)) :
    (∑ x : Assignment n, fourierChar ℝ T x * fourierChar ℝ S x) =
      if T = S then (2 : ℝ) ^ n else 0 := by
  have hprod : ∀ x : Assignment n, fourierChar ℝ T x * fourierChar ℝ S x =
      ∏ j : Fin n, (if j ∈ T then boolPM ℝ (x j) else 1) *
        (if j ∈ S then boolPM ℝ (x j) else 1) := fun x => by
    dsimp only [fourierChar]
    have h1 : ∀ s : Finset (Fin n), ∏ j ∈ s, boolPM ℝ (x j) =
        ∏ j : Fin n, if j ∈ s then boolPM ℝ (x j) else 1 := fun s => by
      symm
      simp [Finset.prod_ite_mem]
    rw [h1 T, h1 S, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [sum_assignment_prod_eq_prod_add
    (g := fun j b => (if j ∈ T then boolPM ℝ b else 1) * (if j ∈ S then boolPM ℝ b else 1))]
  by_cases hTS : T = S
  · subst hTS
    simp only [↓reduceIte]
    have hterm : ∀ j : Fin n,
        ((if j ∈ T then boolPM ℝ false else 1) * (if j ∈ T then boolPM ℝ false else 1) +
         (if j ∈ T then boolPM ℝ true else 1) * (if j ∈ T then boolPM ℝ true else 1)) =
          (2 : ℝ) := fun j => by
      by_cases hj : j ∈ T <;> simp [hj] <;> norm_num
    rw [Finset.prod_congr rfl fun j _ => hterm j, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · simp only [hTS, ↓reduceIte]
    have hex : ∃ j : Fin n, (j ∈ T ∧ j ∉ S) ∨ (j ∉ T ∧ j ∈ S) := by
      by_contra hne
      push Not at hne
      apply hTS
      ext j
      constructor
      · intro hjT
        by_contra hjS
        exact hjS ((hne j).1 hjT)
      · intro hjS
        by_contra hjT
        exact (hne j).2 hjT hjS
    obtain ⟨j₀, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hex
    · refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      simp [h1, h2]
    · refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      simp [h1, h2]

/-- Fourier coefficient of `fourierChar ℝ T` at `S` is `if T = S then 1 else 0`. -/
@[simp] theorem fourierCoeff_fourierChar {n : ℕ} (T S : Finset (Fin n)) :
    fourierCoeff ℝ (fourierChar ℝ T) S = if T = S then 1 else 0 := by
  dsimp only [fourierCoeff, BunThalerDualCompositionCore.dotFun]
  rw [sum_assignment_fourierChar_mul]
  split_ifs with h
  · have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp [h2]
  · simp

/-- Fourier coefficients vanish above `d` whenever `HasDegreeLe ℝ d φ`. -/
theorem fourierCoeff_eq_zero_of_hasDegreeLe {n d : ℕ} {φ : Assignment n → ℝ}
    (hφ : HasDegreeLe ℝ d φ) {S : Finset (Fin n)} (hS : d < S.card) :
    fourierCoeff ℝ φ S = 0 := by
  obtain ⟨c, hc⟩ := hφ
  dsimp only [fourierCoeff, BunThalerDualCompositionCore.dotFun]
  have hdot : (∑ x : Assignment n, φ x * fourierChar ℝ S x) = 0 := by
    have hcongr : ∀ x ∈ (Finset.univ : Finset (Assignment n)),
        φ x * fourierChar ℝ S x =
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d),
            c T * (fourierChar ℝ T x * fourierChar ℝ S x) := fun x _ => by
      rw [hc x, Finset.sum_mul]
      refine Finset.sum_congr rfl fun T _ => by ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_comm]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hTd : T.card ≤ d := (Finset.mem_filter.mp hT).2
    have hne : T ≠ S := fun h => by subst h; omega
    rw [← Finset.mul_sum, sum_assignment_fourierChar_mul]
    simp only [hne, ↓reduceIte, mul_zero]
  rw [hdot, mul_zero]

/-- Unique multilinear polynomial extension `mlExt φ : MvPolynomial (Fin n) ℝ` of
`φ : Assignment n → ℝ`. -/
noncomputable def mlExt {n : ℕ} (φ : Assignment n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ S : Finset (Fin n),
    MvPolynomial.C (fourierCoeff ℝ φ S) * ∏ j ∈ S, MvPolynomial.X j

/-- Evaluation formula for `mlExt φ`. -/
theorem mlExt_eval {n : ℕ} (φ : Assignment n → ℝ) (ξ : Fin n → ℝ) :
    (mlExt φ).eval ξ = ∑ S : Finset (Fin n), fourierCoeff ℝ φ S * ∏ j ∈ S, ξ j := by
  dsimp only [mlExt]
  simp only [map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]

/-- `mlExt φ` agrees with `φ` on the `{-1, +1}^n` Boolean hypercube. -/
theorem mlExt_eval_boolPM {n : ℕ} (φ : Assignment n → ℝ) (x : Assignment n) :
    (mlExt φ).eval (fun j => boolPM ℝ (x j)) = φ x := by
  rw [mlExt_eval, fourier_expansion φ x]
  rfl

/-- `mlExt φ` has total degree at most `d` whenever `HasDegreeLe ℝ d φ`. -/
theorem mlExt_totalDegree_le {n d : ℕ} {φ : Assignment n → ℝ} (hφ : HasDegreeLe ℝ d φ) :
    (mlExt φ).totalDegree ≤ d := by
  dsimp only [mlExt]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun S _ => ?_)
  by_cases hS : S.card ≤ d
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ).totalDegree
        ≤ ∑ _j ∈ S, (1 : ℕ) :=
          Finset.sum_le_sum fun j _ => by simp [MvPolynomial.totalDegree_X]
      _ = S.card := by simp
      _ ≤ d := hS
  · have hz : fourierCoeff ℝ φ S = 0 :=
      fourierCoeff_eq_zero_of_hasDegreeLe hφ (Nat.lt_of_not_ge hS)
    simp [hz]

/-- Helper turning `(∏ j, boolPM ℝ (x j) ^ (m j))` into a Walsh–Fourier character of
degree at most `∑ j, m j`. -/
private theorem prod_boolPM_pow_eq_fourierChar {n : ℕ} (m : Fin n →₀ ℕ) (x : Assignment n) :
    (∏ j : Fin n, boolPM ℝ (x j) ^ m j) =
      fourierChar ℝ (Finset.univ.filter fun j : Fin n => m j % 2 = 1) x := by
  dsimp only [fourierChar]
  have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin n => m j % 2 = 1), boolPM ℝ (x j)) =
      ∏ j : Fin n, if m j % 2 = 1 then boolPM ℝ (x j) else 1 := by
    symm
    simpa using Finset.prod_ite_mem Finset.univ
      (Finset.univ.filter fun j : Fin n => m j % 2 = 1) (fun j => boolPM ℝ (x j))
  rw [h1]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hsq : boolPM ℝ (x j) ^ 2 = 1 := by
    rw [sq, boolPM_sq]
  have hpow : boolPM ℝ (x j) ^ m j = boolPM ℝ (x j) ^ (m j % 2) := by
    conv_lhs => rw [← Nat.div_add_mod (m j) 2]
    rw [pow_add, pow_mul, hsq, one_pow, one_mul]
  rw [hpow]
  rcases Nat.mod_two_eq_zero_or_one (m j) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Every multivariate polynomial `p : MvPolynomial (Fin n) ℝ` restricted to `{-1, +1}^n`
satisfies `HasDegreeLe ℝ p.totalDegree`. -/
theorem hasDegreeLe_of_mvPolynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    HasDegreeLe ℝ p.totalDegree (fun x : Assignment n => p.eval (fun j => boolPM ℝ (x j))) := by
  classical
  have hsum : HasDegreeLe ℝ p.totalDegree (fun x : Assignment n =>
      ∑ m ∈ p.support, p.coeff m * ∏ j : Fin n, boolPM ℝ (x j) ^ m j) := by
    let Q := p.support
    suffices h : ∀ s : Finset (Fin n →₀ ℕ), s ⊆ p.support →
        HasDegreeLe ℝ p.totalDegree (fun x : Assignment n =>
          ∑ m ∈ s, p.coeff m * ∏ j : Fin n, boolPM ℝ (x j) ^ m j) from h Q Finset.Subset.rfl
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
        exact ⟨fun _ => 0, fun x => by simp⟩
    | insert m s hm ih =>
        have hms := hs (Finset.mem_insert_self m s)
        have hss : s ⊆ p.support := fun t ht => hs (Finset.mem_insert_of_mem ht)
        have h1 : HasDegreeLe ℝ p.totalDegree
            (fun x : Assignment n => p.coeff m * ∏ j : Fin n, boolPM ℝ (x j) ^ m j) := by
          let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n => m j % 2 = 1
          have hS_card : S.card ≤ p.totalDegree := by
            have ha1 : S.card ≤ ∑ j ∈ S, m j := by
              calc S.card = ∑ _j ∈ S, 1 := by simp
                _ ≤ ∑ j ∈ S, m j := by
                    refine Finset.sum_le_sum fun j hj => ?_
                    have hmod : m j % 2 = 1 := (Finset.mem_filter.mp hj).2
                    omega
            have ha2 : ∑ j ∈ S, m j ≤ m.sum (fun _ k => k) := by
              dsimp only [Finsupp.sum]
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
                (fun _ _ _ => Nat.zero_le _)
              have hmod : m j % 2 = 1 := (Finset.mem_filter.mp hj).2
              exact Finsupp.mem_support_iff.mpr (by omega)
            exact (ha1.trans ha2).trans (MvPolynomial.le_totalDegree hms)
          refine ⟨fun T => if T = S then p.coeff m else 0, fun x => ?_⟩
          have hSmem : S ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ p.totalDegree) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS_card⟩
          have hcongr : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ p.totalDegree),
              (if T = S then p.coeff m else 0) * fourierChar ℝ T x =
                if T = S then p.coeff m * fourierChar ℝ S x else 0 := fun T _ => by
            split_ifs with h
            · subst h; rfl
            · ring
          rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
          simp only [hSmem, ↓reduceIte]
          rw [← prod_boolPM_pow_eq_fourierChar]
        have hadd := BunThalerDualCompositionCore.hasDegreeLe_add h1 (ih hss)
        refine hadd.imp fun c hc x => ?_
        dsimp only
        rw [Finset.sum_insert hm]
        exact hc x
  refine hsum.imp fun c hc x => ?_
  dsimp only
  rw [MvPolynomial.eval_eq']
  exact hc x

/-- Independent product-Bernoulli measure `μ_ξ(z) = ∏ j, (1 + z_j ξ_j) / 2` on `Assignment n`
for `ξ ∈ [-1, 1]^n` (`§2`). -/
noncomputable def prodBernoulliWeight {n : ℕ} (ξ : Fin n → ℝ) (z : Assignment n) : ℝ :=
  ∏ j : Fin n, (1 + boolPM ℝ (z j) * ξ j) / 2

/-- `prodBernoulliWeight ξ z ≥ 0` whenever `ξ ∈ [-1, 1]^n`. -/
theorem prodBernoulliWeight_nonneg {n : ℕ} {ξ : Fin n → ℝ}
    (hξ : ∀ j : Fin n, ξ j ∈ Set.Icc (-1 : ℝ) 1) (z : Assignment n) :
    0 ≤ prodBernoulliWeight ξ z := by
  refine Finset.prod_nonneg fun j _ => ?_
  obtain ⟨hlo, hhi⟩ := hξ j
  cases hzj : z j <;> simp <;> linarith

/-- `prodBernoulliWeight ξ` is a probability distribution on `Assignment n` (`∑ z, μ_ξ(z) = 1`). -/
theorem sum_prodBernoulliWeight {n : ℕ} (ξ : Fin n → ℝ) :
    ∑ z : Assignment n, prodBernoulliWeight ξ z = 1 := by
  dsimp only [prodBernoulliWeight]
  rw [sum_assignment_prod_eq_prod_add (g := fun j b => (1 + boolPM ℝ b * ξ j) / 2)]
  have hterm : ∀ j : Fin n,
      ((1 + boolPM ℝ false * ξ j) / 2 + (1 + boolPM ℝ true * ξ j) / 2) = 1 := fun j => by
    simp; ring
  rw [Finset.prod_congr rfl fun j _ => hterm j, Finset.prod_const_one]

/-- Expectation of `fourierChar ℝ S z` under `prodBernoulliWeight ξ` is `∏ j ∈ S, ξ j`. -/
theorem expectation_fourierChar_prodBernoulli {n : ℕ} (ξ : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ z : Assignment n, prodBernoulliWeight ξ z * fourierChar ℝ S z) = ∏ j ∈ S, ξ j := by
  dsimp only [prodBernoulliWeight, fourierChar]
  have hcongr : ∀ z : Assignment n,
      (∏ j : Fin n, (1 + boolPM ℝ (z j) * ξ j) / 2) * (∏ j ∈ S, boolPM ℝ (z j)) =
        ∏ j : Fin n, ((1 + boolPM ℝ (z j) * ξ j) / 2) *
          (if j ∈ S then boolPM ℝ (z j) else 1) := fun z => by
    have h1 : (∏ j ∈ S, boolPM ℝ (z j)) =
        ∏ j : Fin n, if j ∈ S then boolPM ℝ (z j) else 1 := by
      symm
      simp [Finset.prod_ite_mem]
    rw [h1, ← Finset.prod_mul_distrib]
  simp_rw [hcongr]
  rw [sum_assignment_prod_eq_prod_add
    (g := fun j b => ((1 + boolPM ℝ b * ξ j) / 2) * (if j ∈ S then boolPM ℝ b else 1))]
  have hterm : ∀ j : Fin n,
      (((1 + boolPM ℝ false * ξ j) / 2) * (if j ∈ S then boolPM ℝ false else 1) +
       ((1 + boolPM ℝ true * ξ j) / 2) * (if j ∈ S then boolPM ℝ true else 1)) =
        if j ∈ S then ξ j else 1 := fun j => by
    by_cases hj : j ∈ S <;> simp [hj] <;> ring
  rw [Finset.prod_congr rfl fun j _ => hterm j]
  simp [Finset.prod_ite_mem]

/-- Integral representation `(mlExt φ).eval ξ = ∑ z, prodBernoulliWeight ξ z * φ z`. -/
theorem mlExt_eval_eq_expectation {n : ℕ} (φ : Assignment n → ℝ) (ξ : Fin n → ℝ) :
    (mlExt φ).eval ξ = ∑ z : Assignment n, prodBernoulliWeight ξ z * φ z := by
  rw [mlExt_eval]
  have hcongr : ∀ z : Assignment n,
      prodBernoulliWeight ξ z * φ z =
        ∑ S : Finset (Fin n), fourierCoeff ℝ φ S *
          (prodBernoulliWeight ξ z * fourierChar ℝ S z) := fun z => by
    rw [fourier_expansion φ z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring
  simp_rw [hcongr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum, expectation_fourierChar_prodBernoulli]

/-- **`§2` Multilinear Convexity (`mlExt_cube_max_bound`):**
`max_{[-1, 1]^n} |(mlExt φ).eval ξ| ≤ M` whenever `∀ z : Assignment n, |φ z| ≤ M`. -/
theorem mlExt_cube_max_bound {n : ℕ} {φ : Assignment n → ℝ} {M : ℝ}
    (hφ : ∀ z : Assignment n, |φ z| ≤ M) {ξ : Fin n → ℝ}
    (hξ : ∀ j : Fin n, ξ j ∈ Set.Icc (-1 : ℝ) 1) :
    |(mlExt φ).eval ξ| ≤ M := by
  rw [mlExt_eval_eq_expectation]
  calc |∑ z : Assignment n, prodBernoulliWeight ξ z * φ z|
      ≤ ∑ z : Assignment n, |prodBernoulliWeight ξ z * φ z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z : Assignment n, prodBernoulliWeight ξ z * |φ z| := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [abs_mul, abs_of_nonneg (prodBernoulliWeight_nonneg hξ z)]
    _ ≤ ∑ z : Assignment n, prodBernoulliWeight ξ z * M := by
        refine Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (hφ z) (prodBernoulliWeight_nonneg hξ z)
    _ = M := by
        rw [← Finset.sum_mul, sum_prodBernoulliWeight, one_mul]

/-- Degree-`i` homogeneous component `φ_i(x) = ∑_{|S| = i} φ̂(S) χ_S(x)`. -/
noncomputable def homogPart {n : ℕ} (φ : Assignment n → ℝ) (i : ℕ) : Assignment n → ℝ :=
  fun x => ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = i),
    fourierCoeff ℝ φ S * fourierChar ℝ S x

/-- Fourier coefficient of `homogPart φ i` equals `fourierCoeff ℝ φ S` when `S.card = i`
and `0` otherwise. -/
theorem fourierCoeff_homogPart {n : ℕ} (φ : Assignment n → ℝ) (i : ℕ) (S : Finset (Fin n)) :
    fourierCoeff ℝ (homogPart φ i) S = if S.card = i then fourierCoeff ℝ φ S else 0 := by
  dsimp only [fourierCoeff, BunThalerDualCompositionCore.dotFun]
  have hcongr : ∀ x ∈ (Finset.univ : Finset (Assignment n)),
      homogPart φ i x * fourierChar ℝ S x =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = i),
          fourierCoeff ℝ φ T * (fourierChar ℝ T x * fourierChar ℝ S x) := fun x _ => by
    dsimp only [homogPart]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_comm]
  have hterm : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = i),
      ∑ x : Assignment n, fourierCoeff ℝ φ T * (fourierChar ℝ T x * fourierChar ℝ S x) =
        if T = S then fourierCoeff ℝ φ S * (2 : ℝ) ^ n else 0 := fun T _ => by
    rw [← Finset.mul_sum, sum_assignment_fourierChar_mul]
    split_ifs with h
    · subst h; rfl
    · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    dsimp only [fourierCoeff, BunThalerDualCompositionCore.dotFun]
    field_simp [h2]
  · simp

/-- `mlExt (homogPart φ i)` evaluated at `ξ : Fin n → ℝ`. -/
theorem mlExt_homogPart_eval {n : ℕ} (φ : Assignment n → ℝ) (i : ℕ) (ξ : Fin n → ℝ) :
    (mlExt (homogPart φ i)).eval ξ =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = i),
        fourierCoeff ℝ φ S * ∏ j ∈ S, ξ j := by
  rw [mlExt_eval]
  have hcongr : ∀ S : Finset (Fin n),
      fourierCoeff ℝ (homogPart φ i) S * ∏ j ∈ S, ξ j =
        if S.card = i then fourierCoeff ℝ φ S * ∏ j ∈ S, ξ j else 0 := fun S => by
    rw [fourierCoeff_homogPart]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun S _ => hcongr S, ← Finset.sum_filter]

/-- `homogPart φ i` vanishes identically for `i > d` when `HasDegreeLe ℝ d φ`. -/
theorem homogPart_eq_zero_of_lt {n d i : ℕ} {φ : Assignment n → ℝ}
    (hφ : HasDegreeLe ℝ d φ) (hi : d < i) : homogPart φ i = 0 := by
  ext x
  dsimp only [homogPart, Pi.zero_apply]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hSi : S.card = i := (Finset.mem_filter.mp hS).2
  have hSd : d < S.card := by omega
  rw [fourierCoeff_eq_zero_of_hasDegreeLe hφ hSd, zero_mul]

/-- Decomposition `φ x = ∑ i ∈ range (d + 1), homogPart φ i x` whenever `HasDegreeLe ℝ d φ`. -/
theorem sum_homogPart_eq {n d : ℕ} {φ : Assignment n → ℝ}
    (hφ : HasDegreeLe ℝ d φ) (x : Assignment n) :
    φ x = ∑ i ∈ Finset.range (d + 1), homogPart φ i x := by
  rw [fourier_expansion φ x]
  dsimp only [homogPart]
  have hbij : (∑ S : Finset (Fin n), fourierCoeff ℝ φ S * fourierChar ℝ S x) =
      ∑ i ∈ Finset.range (d + 1),
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = i),
          fourierCoeff ℝ φ S * fourierChar ℝ S x := by
    symm
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
      have hnot : ¬ S.card ≤ d := by
        intro hle
        exact hS (Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr (by omega),
          Finset.mem_filter.mpr ⟨Finset.mem_univ S, rfl⟩⟩)
      rw [fourierCoeff_eq_zero_of_hasDegreeLe hφ (Nat.lt_of_not_ge hnot), zero_mul]
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  exact hbij

/-- **`Theorem 4.2` (`theorem_4_2_homogPart_bound`):**
for any `φ : Assignment n → ℝ` of degree `≤ d` bounded by `M` on `{-1, +1}^n`,
the homogeneous parts satisfy `∑_{i ≤ d} |φ_i(x)| ≤ 4^d M` and in particular
`∀ i, ∀ x, |φ_i(x)| ≤ 4^d M` (`n`-independent!). -/
theorem theorem_4_2_homogPart_bound {n d : ℕ} {φ : Assignment n → ℝ}
    (hφ : HasDegreeLe ℝ d φ) {M : ℝ} (hM : ∀ x : Assignment n, |φ x| ≤ M) :
    (∀ x : Assignment n, ∑ i ∈ Finset.range (d + 1), |homogPart φ i x| ≤ (4 : ℝ) ^ d * M) ∧
      (∀ i : ℕ, ∀ x : Assignment n, |homogPart φ i x| ≤ (4 : ℝ) ^ d * M) := by
  have hM_nn : 0 ≤ M := by
    let x0 : Assignment n := fun _ => false
    exact (abs_nonneg _).trans (hM x0)
  have hsum : ∀ x : Assignment n,
      ∑ i ∈ Finset.range (d + 1), |homogPart φ i x| ≤ (4 : ℝ) ^ d * M := by
    intro x
    let p : ℝ[X] := ∑ i ∈ Finset.range (d + 1), C (homogPart φ i x) * X ^ i
    have hp_deg : p.natDegree ≤ d := by
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun i hi => ?_)
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_X_pow]
      exact hi_le
    have hp_coeff : ∀ i ≤ d, p.coeff i = homogPart φ i x := fun i hi => by
      dsimp only [p]
      rw [finsetSum_coeff]
      have hcongr : ∀ k ∈ Finset.range (d + 1),
          (C (homogPart φ k x) * X ^ k).coeff i =
            if k = i then homogPart φ i x else 0 := fun k _ => by
        rw [coeff_C_mul_X_pow]
        by_cases hki : k = i
        · subst hki; simp
        · have hik : i ≠ k := Ne.symm hki
          simp [hki, hik]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
      simp [Finset.mem_range.mpr (by omega : i < d + 1)]
    have hp_eval : ∀ t : ℝ, p.eval t = (mlExt φ).eval (fun j => t * boolPM ℝ (x j)) := by
      intro t
      rw [mlExt_eval]
      have hlhs : p.eval t = ∑ i ∈ Finset.range (d + 1), homogPart φ i x * t ^ i := by
        dsimp only [p]
        simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      have hrhs : (∑ S : Finset (Fin n), fourierCoeff ℝ φ S * ∏ j ∈ S, (t * boolPM ℝ (x j))) =
          ∑ S : Finset (Fin n), fourierCoeff ℝ φ S * t ^ S.card * fourierChar ℝ S x := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const]
        dsimp only [fourierChar]
        ring
      have hgroup : (∑ S : Finset (Fin n), fourierCoeff ℝ φ S * t ^ S.card * fourierChar ℝ S x) =
          ∑ i ∈ Finset.range (d + 1),
            (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = i),
              fourierCoeff ℝ φ S * fourierChar ℝ S x) * t ^ i := by
        have hcongr_in : ∀ i ∈ Finset.range (d + 1),
            (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = i),
              fourierCoeff ℝ φ S * fourierChar ℝ S x) * t ^ i =
              ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = i),
                fourierCoeff ℝ φ S * t ^ S.card * fourierChar ℝ S x := fun i _ => by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hSi : S.card = i := (Finset.mem_filter.mp hS).2
          rw [hSi]; ring
        symm
        rw [Finset.sum_congr rfl hcongr_in, ← Finset.sum_biUnion]
        · refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
          have hnot : ¬ S.card ≤ d := by
            intro hle
            exact hS (Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr (by omega),
              Finset.mem_filter.mpr ⟨Finset.mem_univ S, rfl⟩⟩)
          rw [fourierCoeff_eq_zero_of_hasDegreeLe hφ (Nat.lt_of_not_ge hnot), zero_mul, zero_mul]
        · intro i₁ _ i₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro S h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
      rw [hlhs, hrhs, hgroup]
      rfl
    have hgrid : ∀ j ≤ d, |p.eval (chebGridNode d j)| ≤ M := fun j hj => by
      rw [hp_eval]
      refine mlExt_cube_max_bound hM fun k => ?_
      obtain ⟨hlo, hhi⟩ := chebGridNode_mem_Icc_all hj
      cases hxk : x k <;> simp <;> refine ⟨by linarith, by linarith⟩
    have hl1 := lemma_4_1_poly_l1_bound hp_deg hM_nn hgrid
    rw [polyL1Norm_eq_sum_range hp_deg] at hl1
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) hl1
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hp_coeff i hi_le]
  refine ⟨hsum, fun i x => ?_⟩
  by_cases hi : i ≤ d
  · have hmem : i ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    exact (Finset.single_le_sum (fun _ _ => abs_nonneg _) hmem).trans (hsum x)
  · rw [homogPart_eq_zero_of_lt hφ (Nat.lt_of_not_ge hi), Pi.zero_apply, abs_zero]
    positivity

end PNP.MarkovBoundedPolyHomogeneousCore
