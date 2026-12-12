/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS04ChebyshevAndDecisionListPTFCore
import PNP.AlonVuAndPodolskiiPTFWeightLB
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Lemmas

/-! # Pure-Rational Interval-Decay Polynomials (`PP22` Theorem 3 & Sherstov '18 Theorem 3.7)
First of four modules for Podolskii–Proskurin, *"Polynomial Threshold Functions for Decision Lists"*, *ISAAC*
LIPIcs 248:52 (`https://doi.org/10.4230/LIPIcs.ISAAC.2022.52`, `https://doi.org/10.48550/arXiv.2207.09371`),
inlining Sherstov, *"Algorithmic Polynomials"*, *SIAM J. Comput.* 49(6):1173–1231 (`https://doi.org/10.1137/19M1278831`,
`https://doi.org/10.48550/arXiv.1801.04607`, §3.2–3.4) with audited `[PP22-E1..E2]` (`6 A · p₁`, `B₀ = 50`). -/
set_option autoImplicit false

namespace PNP.PP22RationalIntervalApproxCore
open scoped BigOperators
open Polynomial
open Finset (range Icc)
open Nat (choose factorial)
open PNP.KS04ChebyshevAndDecisionListPTFCore (cheb cheb_natDegree abs_cheb_le_one chebyshev_T_growth cheb_eval_add_two)
noncomputable section
local notation "i2q" => Int.castRingHom ℚ

/-! ## Section 1: Univariate `L₁` Coefficient Weight & Homogeneous Clearing -/
/-- Total `L₁` coefficient weight `∑ |c_i|` of an integer polynomial `p : ℤ[X]`. -/
def polyWeightZ (p : ℤ[X]) : ℕ := ∑ i ∈ p.support, (p.coeff i).natAbs
/-- Total `L₁` coefficient weight `∑ |c_i|` of a rational polynomial `p : ℚ[X]`. -/
def polyWeightQ (p : ℚ[X]) : ℚ := ∑ i ∈ p.support, |p.coeff i|
/-- `polyWeightQ` is always nonnegative. -/
theorem polyWeightQ_nonneg (p : ℚ[X]) : 0 ≤ polyWeightQ p := Finset.sum_nonneg fun _ _ => abs_nonneg _
private theorem polyWeightQ_eq_sum_of_subset (p : ℚ[X]) {S : Finset ℕ} (hS : p.support ⊆ S) :
    polyWeightQ p = ∑ i ∈ S, |p.coeff i| :=
  Finset.sum_subset hS fun _ _ hi => by rw [notMem_support_iff.mp hi, abs_zero]
private theorem support_subset_range_of_natDegree_le {R : Type*} [Semiring R] {p : R[X]} {d : ℕ}
    (hd : p.natDegree ≤ d) : p.support ⊆ range (d + 1) := fun i hi =>
  Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp i hi).trans hd))
private theorem abs_intCast_rat (z : ℤ) : |(z : ℚ)| = (z.natAbs : ℚ) := by
  have hnn : (0 : ℚ) ≤ (z.natAbs : ℚ) := Nat.cast_nonneg z.natAbs; rcases Int.natAbs_eq z with h | h
  · rw [(congrArg (Int.cast : ℤ → ℚ) h).trans (Int.cast_natCast z.natAbs)]; exact abs_of_nonneg hnn
  · rw [(congrArg (Int.cast : ℤ → ℚ) h).trans (by rw [Int.cast_neg, Int.cast_natCast]), abs_neg]
    exact abs_of_nonneg hnn
/-- Casting `p : ℤ[X]` into `ℚ[X]` preserves the `L₁` weight identically. -/
theorem polyWeightQ_map_int (p : ℤ[X]) : polyWeightQ (p.map i2q) = (polyWeightZ p : ℚ) := by
  have hsub : (p.map i2q).support ⊆ p.support := fun i hi => by
    rw [mem_support_iff] at hi ⊢; intro h0; exact hi (by simp [h0])
  rw [polyWeightQ_eq_sum_of_subset _ hsub]; unfold polyWeightZ; push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [coeff_map, eq_intCast, abs_intCast_rat]
@[simp] private theorem polyWeightQ_zero : polyWeightQ 0 = 0 := by simp [polyWeightQ]
@[simp] private theorem polyWeightQ_C (c : ℚ) : polyWeightQ (C c) = |c| := by
  by_cases hc : c = 0; · subst hc; simp [polyWeightQ]
  rw [polyWeightQ_eq_sum_of_subset (C c) (S := {0})]; · simp
  intro i hi; rw [mem_support_iff] at hi; by_cases h : i = 0 <;> simp [coeff_C, h] at hi ⊢
@[simp] private theorem polyWeightQ_one : polyWeightQ 1 = 1 := by simpa using polyWeightQ_C 1
@[simp] private theorem polyWeightQ_X : polyWeightQ (X : ℚ[X]) = 1 := by
  rw [polyWeightQ_eq_sum_of_subset (X : ℚ[X]) (S := {1})]; · simp
  intro i hi; rw [mem_support_iff, coeff_X] at hi; exact if h : 1 = i then by simp [h.symm] else by simp [h] at hi
@[simp] private theorem polyWeightQ_neg (p : ℚ[X]) : polyWeightQ (-p) = polyWeightQ p := by
  unfold polyWeightQ; rw [support_neg]; exact Finset.sum_congr rfl fun _ _ => by simp
/-- Scalar multiplication scales `polyWeightQ` by `|c|`. -/
theorem polyWeightQ_C_mul (c : ℚ) (p : ℚ[X]) : polyWeightQ (C c * p) = |c| * polyWeightQ p := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hsub : (C c * p).support ⊆ p.support := fun i hi => by
      rw [mem_support_iff] at hi ⊢; rw [coeff_C_mul] at hi; exact right_ne_zero_of_mul hi
    rw [polyWeightQ_eq_sum_of_subset _ hsub]; unfold polyWeightQ; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, abs_mul]
/-- Triangle inequality for `polyWeightQ`. -/
theorem polyWeightQ_add_le (p q : ℚ[X]) : polyWeightQ (p + q) ≤ polyWeightQ p + polyWeightQ q := by
  classical
  rw [polyWeightQ_eq_sum_of_subset (p + q) support_add, polyWeightQ_eq_sum_of_subset p Finset.subset_union_left,
    polyWeightQ_eq_sum_of_subset q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => by simpa [coeff_add] using abs_add_le _ _
private theorem polyWeightQ_sub_le (p q : ℚ[X]) : polyWeightQ (p - q) ≤ polyWeightQ p + polyWeightQ q := by
  rw [sub_eq_add_neg, ← polyWeightQ_neg q]; exact polyWeightQ_add_le p (-q)
/-- Finite sum triangle inequality for `polyWeightQ`. -/
theorem polyWeightQ_finset_sum_le {α : Type*} (S : Finset α) (f : α → ℚ[X]) :
    polyWeightQ (∑ a ∈ S, f a) ≤ ∑ a ∈ S, polyWeightQ (f a) := by
  classical
  induction S using Finset.induction_on with | empty => simp | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; linarith [polyWeightQ_add_le (f a) (∑ x ∈ S, f x), ih]
private theorem polyWeightQ_C_mul_X_pow (c : ℚ) (k : ℕ) : polyWeightQ (C c * X ^ k) = |c| := by
  by_cases hc : c = 0; · subst hc; simp
  rw [polyWeightQ_eq_sum_of_subset (C c * X ^ k) (S := {k})]; · simp
  intro i hi; rw [mem_support_iff, coeff_C_mul_X_pow] at hi; exact if h : i = k then by simp [h] else by simp [h] at hi
/-- Submultiplicativity of `polyWeightQ`: `|||p · q||| ≤ |||p||| · |||q|||`. -/
theorem polyWeightQ_mul_le (p q : ℚ[X]) : polyWeightQ (p * q) ≤ polyWeightQ p * polyWeightQ q := by
  have hshift : ∀ i : ℕ, polyWeightQ (X ^ i * q) ≤ polyWeightQ q := fun i => by
    conv_lhs => rw [q.as_sum_support_C_mul_X_pow]
    rw [Finset.mul_sum]; refine le_trans (polyWeightQ_finset_sum_le q.support _) ?_
    change ∑ j ∈ q.support, polyWeightQ (X ^ i * (C (q.coeff j) * X ^ j)) ≤ ∑ j ∈ q.support, |q.coeff j|
    refine Finset.sum_le_sum fun j _ => ?_
    rw [show X ^ i * (C (q.coeff j) * X ^ j) = C (q.coeff j) * X ^ (i + j) by ring, polyWeightQ_C_mul_X_pow]
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [Finset.sum_mul]; refine le_trans (polyWeightQ_finset_sum_le p.support _) ?_
  change ∑ i ∈ p.support, polyWeightQ (C (p.coeff i) * X ^ i * q) ≤ (∑ i ∈ p.support, |p.coeff i|) * polyWeightQ q
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ => ?_; rw [mul_assoc, polyWeightQ_C_mul]
  exact mul_le_mul_of_nonneg_left (hshift i) (abs_nonneg _)
private theorem polyWeightQ_pow_le (p : ℚ[X]) (k : ℕ) : polyWeightQ (p ^ k) ≤ (polyWeightQ p) ^ k := by
  induction k with | zero => simp | succ k ih =>
    rw [pow_succ, pow_succ]; exact (polyWeightQ_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (polyWeightQ_nonneg p))
private theorem polyWeightZ_add_le (p q : ℤ[X]) : polyWeightZ (p + q) ≤ polyWeightZ p + polyWeightZ q := by
  have h := polyWeightQ_add_le (p.map i2q) (q.map i2q)
  rw [← Polynomial.map_add, polyWeightQ_map_int, polyWeightQ_map_int, polyWeightQ_map_int] at h; exact_mod_cast h
private theorem polyWeightZ_sub_le (p q : ℤ[X]) : polyWeightZ (p - q) ≤ polyWeightZ p + polyWeightZ q := by
  have h := polyWeightQ_sub_le (p.map i2q) (q.map i2q)
  rw [← Polynomial.map_sub, polyWeightQ_map_int, polyWeightQ_map_int, polyWeightQ_map_int] at h; exact_mod_cast h
private theorem polyWeightZ_finset_sum_le {α : Type*} (S : Finset α) (f : α → ℤ[X]) :
    polyWeightZ (∑ a ∈ S, f a) ≤ ∑ a ∈ S, polyWeightZ (f a) := by
  classical
  induction S using Finset.induction_on with | empty => simp [polyWeightZ] | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (polyWeightZ_add_le _ _).trans (Nat.add_le_add_left ih _)
private theorem polyWeightZ_mul_le (p q : ℤ[X]) : polyWeightZ (p * q) ≤ polyWeightZ p * polyWeightZ q := by
  have h := polyWeightQ_mul_le (p.map i2q) (q.map i2q)
  rw [← Polynomial.map_mul, polyWeightQ_map_int, polyWeightQ_map_int, polyWeightQ_map_int] at h; exact_mod_cast h
private theorem polyWeightZ_pow_le (p : ℤ[X]) (k : ℕ) : polyWeightZ (p ^ k) ≤ (polyWeightZ p) ^ k := by
  induction k with
    | zero => have h : (polyWeightZ (1 : ℤ[X]) : ℚ) = 1 := (by rw [← polyWeightQ_map_int]; simp); exact_mod_cast h.le
    | succ k ih => rw [pow_succ, pow_succ]; exact (polyWeightZ_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)
private theorem polyWeightZ_C_mul (c : ℤ) (p : ℤ[X]) : polyWeightZ (C c * p) = c.natAbs * polyWeightZ p := by
  have h : (polyWeightZ (C c * p) : ℚ) = ((c.natAbs * polyWeightZ p : ℕ) : ℚ) := by
    rw [← polyWeightQ_map_int, Polynomial.map_mul, map_C, eq_intCast,
      polyWeightQ_C_mul, polyWeightQ_map_int, abs_intCast_rat, Nat.cast_mul]
  exact_mod_cast h
private theorem polyWeightZ_C (c : ℤ) : polyWeightZ (C c) = c.natAbs := by
  have h1 : polyWeightZ 1 = 1 := by exact_mod_cast (show (polyWeightZ 1 : ℚ) = 1 by rw [← polyWeightQ_map_int]; simp)
  simpa [h1] using polyWeightZ_C_mul c 1
private theorem polyWeightZ_X : polyWeightZ (X : ℤ[X]) = 1 := by
  have h : (polyWeightZ (X : ℤ[X]) : ℚ) = 1 := (by rw [← polyWeightQ_map_int]; simp); exact_mod_cast h
/-- Composition distributes over finite sums of polynomials. -/
theorem finset_sum_comp {R : Type*} [CommSemiring R] {α : Type*} (S : Finset α)
    (f : α → R[X]) (q : R[X]) : (∑ a ∈ S, f a).comp q = ∑ a ∈ S, (f a).comp q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comp, ih]
/-- Evaluation distributes over finite sums of polynomials. -/
theorem finset_sum_eval {R : Type*} [CommSemiring R] {α : Type*} (S : Finset α)
    (f : α → R[X]) (x : R) : (∑ a ∈ S, f a).eval x = ∑ a ∈ S, (f a).eval x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]
private theorem C_finset_sum {R : Type*} [Semiring R] {α : Type*} (S : Finset α) (f : α → R) :
    (C (∑ a ∈ S, f a) : R[X]) = ∑ a ∈ S, C (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, C_add, ih]
private theorem map_rat_eq_sum_range {P : ℤ[X]} {s : ℕ} (hP : P.natDegree ≤ s) :
    P.map i2q = ∑ i ∈ range (s + 1), C (P.coeff i : ℚ) * X ^ i := by
  have hsup := support_subset_range_of_natDegree_le hP
  ext k; simp only [coeff_map, eq_intCast, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hk : k < s + 1
  · rw [Finset.sum_eq_single k (fun i _ hik => by split_ifs with h; exact absurd h.symm hik; rfl)
      (fun hnot => False.elim (hnot (Finset.mem_range.mpr hk)))]; simp
  · rw [Finset.sum_eq_zero fun i hi => by have := Finset.mem_range.mp hi; simp [show k ≠ i by omega]]
    by_contra hne; exact hk (Finset.mem_range.mp (hsup (mem_support_iff.mpr (by exact_mod_cast hne))))
/-- Repaired submultiplicative composition bound (`[PP22-E3]`): if `p.natDegree ≤ d` and `polyWeightQ q ≤ B` (`1 ≤ B`),
  `polyWeightQ (p.comp q) ≤ polyWeightQ p * B^d`. -/
theorem polyWeightQ_comp_le {p q : ℚ[X]} {d : ℕ} {B : ℚ} (hd : p.natDegree ≤ d)
    (hB1 : 1 ≤ B) (hq : polyWeightQ q ≤ B) : polyWeightQ (p.comp q) ≤ polyWeightQ p * B ^ d := by
  have hcomp : p.comp q = ∑ i ∈ p.support, C (p.coeff i) * q ^ i := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    rw [finset_sum_comp]; exact Finset.sum_congr rfl fun _ _ => by simp
  rw [hcomp]; refine le_trans (polyWeightQ_finset_sum_le p.support _) ?_
  change ∑ i ∈ p.support, polyWeightQ (C (p.coeff i) * q ^ i) ≤ (∑ i ∈ p.support, |p.coeff i|) * B ^ d
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi => ?_; rw [polyWeightQ_C_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact le_trans (polyWeightQ_pow_le q i) (le_trans (pow_le_pow_left₀ (polyWeightQ_nonneg q) hq i)
      (pow_le_pow_right₀ hB1 ((le_natDegree_of_mem_supp i hi).trans hd)))
/-- Homogeneous integer denominator clearing `M^s · P(L(X) / M)` in `ℤ[X]`. -/
def homogClear (P : ℤ[X]) (s : ℕ) (M : ℤ) (L : ℤ[X]) : ℤ[X] := ∑ i ∈ range (s + 1), C (P.coeff i * M ^ (s - i)) * L ^ i
/-- Exact identity in `ℚ[X]`: when `M ≠ 0` and `P.natDegree ≤ s`, `map ℚ (homogClear P s M L) = C (M^s) * (map ℚ P).comp
  (C (1 / M) * map ℚ L)`. -/
theorem homogClear_map_rat {P : ℤ[X]} {s : ℕ} (hP : P.natDegree ≤ s) {M : ℤ} (hM : M ≠ 0) (L : ℤ[X]) :
    (homogClear P s M L).map i2q =
      C ((M : ℚ) ^ s) * (P.map i2q).comp (C (1 / (M : ℚ)) * L.map i2q) := by
  have hMq : (M : ℚ) ≠ 0 := (by exact_mod_cast hM)
  conv_rhs => rw [map_rat_eq_sum_range hP]
  rw [homogClear, Polynomial.map_sum, finset_sum_comp, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hMi : (M : ℚ) ^ i * (1 / (M : ℚ)) ^ i = 1 := (by rw [← mul_pow, mul_one_div_cancel hMq, one_pow])
  have hscalar : ((P.coeff i * M ^ (s - i) : ℤ) : ℚ) = (M : ℚ) ^ s * (P.coeff i : ℚ) * (1 / (M : ℚ)) ^ i := by
    have hsplit : (M : ℚ) ^ s = (M : ℚ) ^ (s - i) * (M : ℚ) ^ i := (by rw [← pow_add, Nat.sub_add_cancel hi_le])
    push_cast; rw [hsplit]
    rw [show (P.coeff i : ℚ) * (M : ℚ) ^ (s - i) = (P.coeff i : ℚ) * (M : ℚ) ^ (s - i) *
      ((M : ℚ) ^ i * (1 / (M : ℚ)) ^ i) by rw [hMi, mul_one]]; ring
  rw [Polynomial.map_mul, map_C, eq_intCast, Polynomial.map_pow, hscalar]
  simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, C_mul]; ring

/-! ## Section 2: Pure-Rational Chebyshev Theory & `T_{⌈√N⌉}(1 + 2/N) ≤ 48` -/
/-- Integer Chebyshev polynomial of the first kind `T_r ∈ ℤ[X]`. -/
def chebZ : ℕ → ℤ[X] | 0 => 1 | 1 => X | r + 2 => C 2 * X * chebZ (r + 1) - chebZ r
/-- Rational Chebyshev polynomial of the first kind `T_r ∈ ℚ[X]`. -/
def chebQ (r : ℕ) : ℚ[X] := (chebZ r).map i2q
/-- Exact bridge from `chebZ r` to `KS04ChebyshevAndDecisionListPTFCore.cheb r` over `ℝ[X]`. -/
theorem chebZ_map_real (r : ℕ) : (chebZ r).map (Int.castRingHom ℝ) = cheb r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => simp [chebZ, cheb]
    | 1 => simp [chebZ, cheb]
    | k + 2 =>
      have hlhs : (chebZ (k + 2)).map (Int.castRingHom ℝ) =
          2 * X * (chebZ (k + 1)).map (Int.castRingHom ℝ) - (chebZ k).map (Int.castRingHom ℝ) := by simp [chebZ]
      rw [hlhs, ih (k + 1) (by omega), ih k (by omega)]; unfold cheb; push_cast
      rw [Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)]
private theorem chebQ_eval_add_two (k : ℕ) (y : ℚ) :
    (chebQ (k + 2)).eval y = 2 * y * (chebQ (k + 1)).eval y - (chebQ k).eval y := by
  have hdef : chebQ (k + 2) = 2 * X * chebQ (k + 1) - chebQ k := by
    unfold chebQ; rw [show chebZ (k + 2) = C 2 * X * chebZ (k + 1) - chebZ k from rfl]; simp
  rw [hdef]; simp
private theorem chebQ_eval_cast_real (r : ℕ) (y : ℚ) : (((chebQ r).eval y : ℚ) : ℝ) = (cheb r).eval (y : ℝ) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => simp [chebQ, chebZ, cheb]
    | 1 => simp [chebQ, chebZ, cheb]
    | k + 2 => rw [chebQ_eval_add_two, cheb_eval_add_two]; push_cast; rw [ih (k + 1) (by omega), ih k (by omega)]
private theorem chebZ_natDegree_le (r : ℕ) : (chebZ r).natDegree ≤ r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => simp [chebZ]
    | 1 => simp [chebZ]
    | k + 2 =>
      refine (natDegree_sub_le (C 2 * X * chebZ _) _).trans (max_le ?_ ((ih k (by omega)).trans (by omega)))
      have h2X : (C 2 * X : ℤ[X]).natDegree ≤ 1 := natDegree_mul_le.trans (by simp); have := ih (k + 1) (by omega)
      exact natDegree_mul_le.trans (by omega)
/-- `(chebZ r).natDegree = r` for all `r : ℕ`. -/
theorem chebZ_natDegree (r : ℕ) : (chebZ r).natDegree = r := by
  refine le_antisymm (chebZ_natDegree_le r) ?_; have hreal := cheb_natDegree r; rw [← chebZ_map_real r] at hreal
  exact hreal.symm.le.trans natDegree_map_le
private theorem chebQ_natDegree (r : ℕ) : (chebQ r).natDegree = r := by
  unfold chebQ; refine le_antisymm (natDegree_map_le.trans (chebZ_natDegree_le r)) ?_; have hreal := cheb_natDegree r
  have hmap : (chebZ r).map (Int.castRingHom ℝ) = ((chebZ r).map i2q).map (Rat.castHom ℝ) := (by rw [map_map]; congr 1)
  rw [← chebZ_map_real r, hmap] at hreal; exact hreal.symm.le.trans natDegree_map_le
private theorem polyWeightQ_chebQ_le (r : ℕ) : polyWeightQ (chebQ r) ≤ (2 : ℚ) ^ (2 * r) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => simp [chebQ, chebZ]
    | 1 => norm_num [chebQ, chebZ]
    | k + 2 =>
      have hdef : chebQ (k + 2) = C (2 : ℚ) * X * chebQ (k + 1) - chebQ k := by
        unfold chebQ; rw [show chebZ (k + 2) = C (2 : ℤ) * X * chebZ (k + 1) - chebZ k from rfl]
        rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, map_C, map_X, eq_intCast]; push_cast; rfl
      rw [hdef]; have h1 := ih (k + 1) (by omega); have h0 := ih k (by omega)
      have hsub := polyWeightQ_sub_le (C (2 : ℚ) * X * chebQ (k + 1)) (chebQ k)
      have hmul := polyWeightQ_mul_le (C (2 : ℚ) * X) (chebQ (k + 1)); rw [polyWeightQ_C_mul, polyWeightQ_X] at hmul
      norm_num at hmul; linarith [show (2 : ℚ) ^ (2 * (k + 1)) = 4 * (2 : ℚ) ^ (2 * k) by ring,
        show (2 : ℚ) ^ (2 * (k + 2)) = 16 * (2 : ℚ) ^ (2 * k) by ring, show (0 : ℚ) ≤ (2 : ℚ) ^ (2 * k) by positivity]
/-- Integer weight bound `polyWeightZ (chebZ r) ≤ 2^{2r}` (`PP22` §2 Claim). -/
theorem polyWeightZ_chebZ_le (r : ℕ) : polyWeightZ (chebZ r) ≤ 2 ^ (2 * r) := by
  have hq : (polyWeightZ (chebZ r) : ℚ) ≤ ((2 ^ (2 * r) : ℕ) : ℚ) := by
    rw [← polyWeightQ_map_int]; simpa [chebQ] using polyWeightQ_chebQ_le r
  exact_mod_cast hq
private theorem abs_chebQ_le_one (r : ℕ) {y : ℚ} (hy : |y| ≤ 1) : |(chebQ r).eval y| ≤ 1 := by
  have hR := abs_cheb_le_one r (by exact_mod_cast hy : |(y : ℝ)| ≤ 1); rw [← chebQ_eval_cast_real] at hR
  exact_mod_cast hR
private theorem chebQ_growth {δ : ℚ} (hδ : 0 ≤ δ) (r : ℕ) : 1 + (r : ℚ) ^ 2 * δ ≤ (chebQ r).eval (1 + δ) := by
  have hR := chebyshev_T_growth (by exact_mod_cast hδ : (0 : ℝ) ≤ δ) r; have hev := chebQ_eval_cast_real r (1 + δ)
  push_cast at hev; rw [← hev] at hR; exact_mod_cast hR
private theorem chebQ_mono_on_Ici_one (r : ℕ) {x y : ℚ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (chebQ r).eval x ≤ (chebQ r).eval y := by
  have hchain : ∀ k : ℕ, (chebQ k).eval x ≤ (chebQ k).eval y ∧
      (chebQ k).eval y - (chebQ k).eval x ≤ (chebQ (k + 1)).eval y - (chebQ (k + 1)).eval x := fun k => by
    induction k with | zero => simp [chebQ, chebZ, hxy] | succ k ih =>
      have hx1 : 1 ≤ (chebQ (k + 1)).eval x := by
        have hg := chebQ_growth (δ := x - 1) (by linarith) (k + 1)
        have hnn : (0 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) ^ 2 * (x - 1) := (by positivity); rw [show 1 + (x - 1) = x by ring] at hg
        linarith
      refine ⟨by linarith [ih.1, ih.2], ?_⟩
      rw [show k + 1 + 1 = k + 2 by omega, chebQ_eval_add_two, chebQ_eval_add_two]; nlinarith [hx.trans hxy, ih.1, ih.2]
  exact (hchain r).1
private theorem cheb_rec_upper {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (f : ℕ → R) {δ u : R} (_hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) (hu0 : 0 ≤ u) (hdu : δ ≤ u ^ 2)
    (hf0 : f 0 = 1) (hf1 : f 1 = 1 + δ) (hpos : ∀ k, 0 ≤ f (k + 1))
    (hrec : ∀ k, f (k + 2) = 2 * (1 + δ) * f (k + 1) - f k) (r : ℕ) : f r ≤ (1 + u) ^ (2 * r) := by
  let x : R := 1 + δ; let B : R := (1 + u) ^ 2; have hB_pos : 0 < B := (by positivity)
  have hquad : 2 * x * B - 1 ≤ B ^ 2 := by
    have h1 : 2 * u ≤ B - x := (by dsimp [x, B]; linarith)
    nlinarith [show 4 * u ^ 2 ≤ (B - x) ^ 2 by nlinarith, show x ^ 2 - 1 ≤ 4 * u ^ 2 by dsimp [x]; nlinarith]
  have hstep : ∀ k : ℕ, f (k + 1) ≤ B * f k := fun k => by
    induction k with | zero => rw [hf0, hf1, mul_one]; dsimp [x, B]; nlinarith | succ k ih =>
      rw [show k + 1 + 1 = k + 2 by omega, hrec k]
      exact le_of_mul_le_mul_left (a := B) (by dsimp [x] at hquad; nlinarith [ih, hpos k]) hB_pos
  have hpow : ∀ k : ℕ, f k ≤ B ^ k := fun k => by
    induction k with | zero => simp [hf0] | succ k ih =>
      exact (hstep k).trans ((mul_le_mul_of_nonneg_left ih hB_pos.le).trans_eq (by ring))
  simpa [B, ← pow_mul] using hpow r
/-- **Pure-Rational Chebyshev Upper Growth (`chebQ_upper_growth_rat`):** For `0 ≤ δ ≤ 2`, `0 ≤ u`, `δ ≤ u^2`, `T_r(1 +
  δ) ≤ (1 + u)^{2r}` over `ℚ` (purely algebraic). -/
theorem chebQ_upper_growth_rat {δ u : ℚ} (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) (hu0 : 0 ≤ u)
    (hdu : δ ≤ u ^ 2) (r : ℕ) : (chebQ r).eval (1 + δ) ≤ (1 + u) ^ (2 * r) :=
  cheb_rec_upper (fun k => (chebQ k).eval (1 + δ)) hδ0 hδ2 hu0 hdu (by simp [chebQ, chebZ])
    (by simp [chebQ, chebZ]) (fun k => by
      have hg := chebQ_growth hδ0 (k + 1); linarith [show (0 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) ^ 2 * δ by positivity])
    (fun k => chebQ_eval_add_two k (1 + δ)) r
/-- **`PP22` §2 Claim over `ℝ` (`cheb_real_upper_growth_sqrt`):** For `0 ≤ δ ≤ 2`, `(KS04.cheb r).eval (1 + δ) ≤ (1 +
  √δ)^{2r}` (purely algebraic). -/
theorem cheb_real_upper_growth_sqrt {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) (r : ℕ) :
    (cheb r).eval (1 + δ) ≤ (1 + Real.sqrt δ) ^ (2 * r) :=
  cheb_rec_upper (fun k => (cheb k).eval (1 + δ)) hδ0 hδ2 (Real.sqrt_nonneg δ) (Real.sq_sqrt hδ0).symm.le
    (by simp [cheb]) (by simp [cheb]) (fun k => by
      have hg := chebyshev_T_growth hδ0 (k + 1); linarith [show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * δ by positivity])
    (fun k => cheb_eval_add_two k (1 + δ)) r
/-- **`[PP22-E2]` Refutation of Unshifted p. 6 Chebyshev Exponent (`n = 2`):** At `n = 2`, `d₁ = ⌊√(2(n - 1))⌋ = 1` and
  `T_{d₁ + 1}((n + 1)/(n - 1)) = T_2(3) = 17 > (242/100)^3`. -/
theorem pp22_e2_p6_chebyshev_bound_refutation :
    Nat.sqrt (2 * (2 - 1)) = 1 ∧ (chebQ 2).eval 3 = 17 ∧ (1 + 142 / 100 : ℚ) ^ 3 < (chebQ 2).eval 3 :=
  ⟨le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by omega))) (Nat.le_sqrt.mpr (by omega)),
    by norm_num [chebQ, chebZ], by norm_num [chebQ, chebZ]⟩
/-- Integer ceiling square root `⌈√N⌉`. -/
def ceilSqrt (N : ℕ) : ℕ := if (Nat.sqrt N) ^ 2 = N then Nat.sqrt N else Nat.sqrt N + 1
private theorem le_sq_ceilSqrt (N : ℕ) : N ≤ (ceilSqrt N) ^ 2 := by
  unfold ceilSqrt; split_ifs with h; · omega
  exact le_of_lt (by simpa [sq] using Nat.lt_succ_sqrt N)
private theorem pred_ceilSqrt_sq_lt {N : ℕ} (hN : 1 ≤ N) : (ceilSqrt N - 1) ^ 2 < N := by
  unfold ceilSqrt; split_ifs with h
  · rcases Nat.exists_eq_add_of_le (Nat.sqrt_pos.mpr hN) with ⟨k, hk⟩
    rw [hk] at h ⊢; simp only [Nat.add_sub_cancel_left]; nlinarith
  · have hle : (Nat.sqrt N) ^ 2 ≤ N := (by simpa [sq] using Nat.sqrt_le N); simp only [Nat.add_sub_cancel]; omega
/-- `ceilSqrt N ≤ Nat.sqrt N + 1`. -/
theorem ceilSqrt_le_sqrt_succ (N : ℕ) : ceilSqrt N ≤ Nat.sqrt N + 1 := by unfold ceilSqrt; split_ifs <;> omega
/-- For `2 ≤ N`, `2 ≤ ceilSqrt N`. -/
theorem two_le_ceilSqrt {N : ℕ} (hN : 2 ≤ N) : 2 ≤ ceilSqrt N := by
  have hle := le_sq_ceilSqrt N; rcases h : ceilSqrt N with _ | _ | k
  · simp [h] at hle; omega
  · simp [h] at hle; omega
  · omega
private theorem choose_mul_pow_le_inv_factorial (k j : ℕ) (hk : 1 ≤ k) :
    (choose k j : ℚ) * (3 / (k : ℚ)) ^ j ≤ (3 : ℚ) ^ j / (factorial j : ℚ) := by
  have hnat : choose k j * factorial j ≤ k ^ j := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow k j
  have hq : (choose k j : ℚ) * (factorial j : ℚ) ≤ (k : ℚ) ^ j := (by exact_mod_cast hnat); by_cases hj : j = 0
  · subst hj; simp
  · have hkj_pos : (0 : ℚ) < (k : ℚ) ^ j := pow_pos (by exact_mod_cast hk) j
    rw [div_pow, mul_div_assoc', div_le_div_iff₀ hkj_pos (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℚ) ≤ (3 : ℚ) ^ j)]
private theorem one_add_three_div_pow_lt_21 {k : ℕ} (hk : 6 ≤ k) : (1 + 3 / (k : ℚ)) ^ k < 21 := by
  have hbinom : (1 + 3 / (k : ℚ)) ^ k = ∑ j ∈ range (k + 1), (choose k j : ℚ) * (3 / (k : ℚ)) ^ j := by
    rw [add_comm, add_pow]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hbinom]; let S : ℕ → ℚ := fun n => ∑ j ∈ range (n + 1), (3 : ℚ) ^ j / (factorial j : ℚ)
  let F : ℕ → ℚ := fun n => S n + (3 / 4 : ℚ) * ((3 : ℚ) ^ n / (factorial n : ℚ))
  have hle_S : ∑ j ∈ range (k + 1), (choose k j : ℚ) * (3 / (k : ℚ)) ^ j ≤ S k :=
    Finset.sum_le_sum fun j _ => choose_mul_pow_le_inv_factorial k j (by omega)
  have hS_le_F : S k ≤ F k := by
    dsimp [F]; linarith [show (0 : ℚ) ≤ (3 / 4 : ℚ) * ((3 : ℚ) ^ k / (factorial k : ℚ)) by positivity]
  have hF_step : ∀ n : ℕ, 6 ≤ n → F (n + 1) ≤ F n := fun n hn => by
    have hSn : S (n + 1) = S n + (3 : ℚ) ^ (n + 1) / (factorial (n + 1) : ℚ) := by dsimp [S]; rw [Finset.sum_range_succ]
    have hterm : (3 : ℚ) ^ (n + 1) / (factorial (n + 1) : ℚ) ≤ (3 / 7 : ℚ) * ((3 : ℚ) ^ n / (factorial n : ℚ)) := by
      rw [pow_succ, Nat.factorial_succ]; push_cast
      have h7 : (7 : ℚ) ≤ (n : ℚ) + 1 := (by exact_mod_cast (by omega : 7 ≤ n + 1))
      have hfn : (0 : ℚ) < (factorial n : ℚ) := (by positivity)
      exact (div_le_div_of_nonneg_left (c := 7 * (factorial n : ℚ))
        (by positivity) (by positivity) (by nlinarith)).trans_eq (by ring)
    dsimp only [F]; rw [hSn]; linarith
  have hF_antitone : ∀ r : ℕ, F (6 + r) ≤ F 6 := fun r => by
    induction r with | zero => rfl | succ r ih =>
      rw [show 6 + (r + 1) = (6 + r) + 1 by omega]; exact (hF_step _ (by omega)).trans ih
  have hFk : F k ≤ F 6 := (by rw [show k = 6 + (k - 6) by omega]; exact hF_antitone (k - 6))
  have hF6 : F 6 < 21 := (by dsimp [F, S]; norm_num [Finset.sum_range_succ, factorial]); linarith
/-- **Cold-P2 Pure-Rational Universal Bound (`chebQ_ceilSqrt_le_48`):** For every `N ≥ 2`, `T_{⌈√N⌉}(1 + 2/N) ≤ 48` over
  `ℚ` (purely algebraic, zero transcendental functions). -/
theorem chebQ_ceilSqrt_le_48 {N : ℕ} (hN : 2 ≤ N) : (chebQ (ceilSqrt N)).eval (1 + 2 / (N : ℚ)) ≤ 48 := by
  set m := ceilSqrt N; have hm2 : 2 ≤ m := two_le_ceilSqrt hN; have hN2q : (2 : ℚ) ≤ (N : ℚ) := (by exact_mod_cast hN)
  have h1_le : (1 : ℚ) ≤ 1 + 2 / (N : ℚ) := (by linarith [show (0 : ℚ) ≤ 2 / (N : ℚ) by positivity])
  by_cases hm_eq2 : m = 2
  · rw [hm_eq2]; have hx : 1 + 2 / (N : ℚ) ≤ 2 := (by linarith [(div_le_one (by positivity : (0 : ℚ) < N)).mpr hN2q])
    linarith [chebQ_mono_on_Ici_one 2 h1_le hx, show (chebQ 2).eval 2 = 7 by norm_num [chebQ, chebZ]]
  · by_cases hm_eq3 : m = 3
    · have hN5 : 5 ≤ N := by
        have hgt := pred_ceilSqrt_sq_lt (by omega : 1 ≤ N); rw [show ceilSqrt N = 3 from hm_eq3] at hgt; omega
      rw [hm_eq3]
      have hx : 1 + 2 / (N : ℚ) ≤ 7 / 5 := by
        linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 2) (by norm_num)
          (by exact_mod_cast hN5 : (5 : ℚ) ≤ N)]
      linarith [chebQ_mono_on_Ici_one 3 h1_le hx, show (chebQ 3).eval (7 / 5) = 847 / 125 by norm_num [chebQ, chebZ]]
    · have hm4 : 4 ≤ m := (by omega); let k : ℕ := 2 * (m - 1); have hk6 : 6 ≤ k := (by omega); let u : ℚ := 3 / (k : ℚ)
      have hpred : (m - 1) ^ 2 < N := pred_ceilSqrt_sq_lt (by omega)
      have hm1_ge1 : (1 : ℚ) ≤ ((m - 1 : ℕ) : ℚ) := (by exact_mod_cast (by omega : 1 ≤ m - 1))
      have hdu : 2 / (N : ℚ) ≤ u ^ 2 := by
        have hNq : ((m - 1 : ℕ) : ℚ) ^ 2 ≤ (N : ℚ) := (by exact_mod_cast hpred.le)
        refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) hNq).trans ?_
        rw [show (2 : ℚ) / ((m - 1 : ℕ) : ℚ) ^ 2 = 8 / (4 * ((m - 1 : ℕ) : ℚ) ^ 2) by ring]
        exact (div_le_div_of_nonneg_right (b := 9) (by norm_num) (by positivity)).trans_eq
          (by dsimp [u, k]; push_cast; ring)
      have hδ2 : 2 / (N : ℚ) ≤ 2 := (by linarith [(div_le_one (by positivity : (0 : ℚ) < N)).mpr hN2q])
      have hup := chebQ_upper_growth_rat (by positivity) hδ2 (by positivity) hdu m
      rw [show 2 * m = k + 2 by dsimp [k]; omega, pow_add] at hup
      have hk_bound : (1 + u) ^ k < 21 := one_add_three_div_pow_lt_21 hk6
      have hsq_bound : (1 + u) ^ 2 ≤ 9 / 4 := by
        have hu_half : u ≤ 1 / 2 := by
          dsimp [u]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith [show (6 : ℚ) ≤ (k : ℚ) by exact_mod_cast hk6]
        nlinarith [show 0 ≤ 1 + u by positivity]
      linarith [mul_le_mul hk_bound.le hsq_bound (by positivity) (by norm_num)]

/-! ## Section 3: Repaired Reciprocal Approximant `p₁(t)` (`[PP22-E1]` & Exact Clearing `6 A · p₁`) -/
/-- **`[PP22-E1]` Refutation 1:** Printed `PP22` `p₁(t)` evaluates to `-1/9 < 0` at `n = 5, t = 5`. -/
theorem pp22_e1_published_p1_negative_at_5 : Nat.sqrt (2 * (5 - 1)) = 2 ∧
      (chebQ 3).eval (1 - 2 * ((5 : ℚ) - 1) / (5 - 1)) / (chebQ 3).eval (((5 : ℚ) + 1) / (5 - 1)) = -1 / 9 :=
  ⟨le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by omega))) (Nat.le_sqrt.mpr (by omega)),
    by norm_num [chebQ, chebZ]⟩
/-- **`[PP22-E1]` Refutation 2:** Unscaled Sherstov `Cor 3.4` `(1 - q(u))/u` overshoots `1/u` at `N = 2, u = 3`. -/
theorem pp22_e1_sherstov_unscaled_cor34_overshoot : Nat.sqrt (2 * 2) + 1 = 3 ∧
      (1 - (chebQ 3).eval (1 - 2 * ((3 : ℚ) - 1) / 2) / (chebQ 3).eval (1 + 2 / 2)) / 3 = 9 / 26 ∧
      (1 / 3 : ℚ) < 9 / 26 := by
  have h4 : Nat.sqrt (2 * 2) = 2 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by omega))) (Nat.le_sqrt.mpr (by omega))
  exact ⟨by omega, by norm_num [chebQ, chebZ], by norm_num⟩
/-- Chebyshev degree `s = ⌊√(2N)⌋ + 1` used in `p₁(t)`. -/
def p1ChebDeg (N : ℕ) : ℕ := Nat.sqrt (2 * N) + 1
/-- Exact positive integer `A = N^s · T_s(1 + 2/N)` clearing denominators of `q(t + 1)`. -/
def p1DenomA (N : ℕ) : ℤ := let s := p1ChebDeg N
  ∑ i ∈ range (s + 1), (chebZ s).coeff i * (N : ℤ) ^ (s - i) * ((N : ℤ) + 2) ^ i
private theorem p1DenomA_cast_rat {N : ℕ} (hN : 1 ≤ N) :
    (p1DenomA N : ℚ) = (N : ℚ) ^ (p1ChebDeg N) * (chebQ (p1ChebDeg N)).eval (1 + 2 / (N : ℚ)) := by
  let s := p1ChebDeg N; have hNq : (N : ℚ) ≠ 0 := (by positivity)
  have hsum : (chebQ s).eval (1 + 2 / (N : ℚ)) =
      ∑ i ∈ range (s + 1), ((chebZ s).coeff i : ℚ) * (1 + 2 / (N : ℚ)) ^ i := by
    unfold chebQ; rw [map_rat_eq_sum_range (chebZ_natDegree s).le, finset_sum_eval]
    exact Finset.sum_congr rfl fun _ _ => by simp
  rw [hsum, Finset.mul_sum]; unfold p1DenomA; dsimp only [s]; push_cast; refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsplit : (N : ℚ) ^ s = (N : ℚ) ^ (s - i) * (N : ℚ) ^ i := (by rw [← pow_add, Nat.sub_add_cancel hi_le])
  have hNi : (N : ℚ) ^ i * (1 + 2 / (N : ℚ)) ^ i = ((N : ℚ) + 2) ^ i := (by rw [← mul_pow]; congr 1; field_simp [hNq])
  rw [hsplit, show (N : ℚ) ^ (s - i) * (N : ℚ) ^ i * (((chebZ s).coeff i : ℚ) * (1 + 2 / (N : ℚ)) ^ i) =
    ((chebZ s).coeff i : ℚ) * (N : ℚ) ^ (s - i) * ((N : ℚ) ^ i * (1 + 2 / (N : ℚ)) ^ i) by ring, hNi]
private theorem p1DenomA_ge_five_mul_pow {N : ℕ} (hN : 1 ≤ N) : 5 * (N : ℤ) ^ (p1ChebDeg N) ≤ p1DenomA N := by
  have hs2 : 2 * N < (p1ChebDeg N) ^ 2 := (by unfold p1ChebDeg; simpa [sq] using Nat.lt_succ_sqrt (2 * N))
  have hge5 : (5 : ℚ) ≤ (chebQ (p1ChebDeg N)).eval (1 + 2 / (N : ℚ)) := by
    have hg := chebQ_growth (δ := 2 / (N : ℚ)) (by positivity) (p1ChebDeg N)
    have h4 : (4 : ℚ) ≤ (p1ChebDeg N : ℚ) ^ 2 * (2 / (N : ℚ)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      linarith [show 2 * (N : ℚ) ≤ (p1ChebDeg N : ℚ) ^ 2 by exact_mod_cast hs2.le]
    linarith
  have hq : ((5 * (N : ℤ) ^ (p1ChebDeg N) : ℤ) : ℚ) ≤ (p1DenomA N : ℚ) := by
    rw [p1DenomA_cast_rat hN]; push_cast
    exact (mul_comm (5 : ℚ) _).le.trans (mul_le_mul_of_nonneg_left hge5 (by positivity))
  exact_mod_cast hq
/-- Upper bound `A ≤ (9 N)^s` for `N ≥ 1`. -/
theorem p1DenomA_le_nine_mul_pow {N : ℕ} (hN : 1 ≤ N) : p1DenomA N ≤ (9 * (N : ℤ)) ^ (p1ChebDeg N) := by
  have hle2 : 2 / (N : ℚ) ≤ 2 :=
    div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith [show (1 : ℚ) ≤ N by exact_mod_cast hN])
  have hup := chebQ_upper_growth_rat (u := 2) (by positivity) hle2 (by norm_num)
    (hle2.trans (by norm_num)) (p1ChebDeg N)
  rw [show (1 + (2 : ℚ)) ^ (2 * p1ChebDeg N) = (9 : ℚ) ^ (p1ChebDeg N) by rw [pow_mul]; norm_num] at hup
  have hq : (p1DenomA N : ℚ) ≤ (((9 * (N : ℤ)) ^ (p1ChebDeg N) : ℤ) : ℚ) := by
    rw [p1DenomA_cast_rat hN]; push_cast; rw [mul_pow, mul_comm ((9 : ℚ) ^ _)]
    exact mul_le_mul_of_nonneg_left hup (by positivity)
  exact_mod_cast hq
/-- Strictly positive integer `A > 0` for `N ≥ 1`. -/
theorem p1DenomA_pos {N : ℕ} (hN : 1 ≤ N) : 0 < p1DenomA N := by
  linarith [p1DenomA_ge_five_mul_pow hN, one_le_pow₀ (by exact_mod_cast hN : (1 : ℤ) ≤ N) (n := p1ChebDeg N)]
/-- Explicit integer polynomial `6 A · p₁(t) ∈ ℤ[X]` obtained via telescoping `(N + 2)^i - (N - 2X)^i = 2 (X + 1) ∑_{j <
  i} (N + 2)^{i - 1 - j} (N - 2X)^j`. -/
def p1ClearedZ (N : ℕ) : ℤ[X] := let s := p1ChebDeg N
  C 10 * ∑ i ∈ range (s + 1), C ((chebZ s).coeff i * (N : ℤ) ^ (s - i)) *
    ∑ j ∈ range i, C (((N : ℤ) + 2) ^ (i - 1 - j)) * (C (N : ℤ) - C 2 * X) ^ j
/-- Repaired reciprocal approximant `p₁(t) = (5/6)(1 - q(t + 1))/(t + 1) ∈ ℚ[X]`. -/
def p1PolyQ (N : ℕ) : ℚ[X] := C (1 / (6 * (p1DenomA N : ℚ))) * (p1ClearedZ N).map i2q
private theorem geom_diff_poly {R : Type*} [CommRing R] (a b : R[X]) (i : ℕ) :
    (a - b) * (∑ j ∈ range i, a ^ (i - 1 - j) * b ^ j) = a ^ i - b ^ i := by
  induction i with | zero => simp | succ i ih =>
    by_cases hi0 : i = 0; · subst hi0; simp
    have hsplit : ∑ j ∈ range (i + 1), a ^ (i - j) * b ^ j = a * (∑ j ∈ range i, a ^ (i - 1 - j) * b ^ j) + b ^ i := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : j < i := Finset.mem_range.mp hj; rw [← mul_assoc, ← pow_succ', show i - 1 - j + 1 = i - j by omega]
    simp only [Nat.add_sub_cancel]; rw [hsplit, mul_add, ← mul_assoc, mul_comm (a - b) a, mul_assoc, ih]; ring
private theorem p1ClearedZ_mul_X_add_one (N : ℕ) : (X + 1 : ℤ[X]) * p1ClearedZ N = C 5 * (C (p1DenomA N) -
        homogClear (chebZ (p1ChebDeg N)) (p1ChebDeg N) (N : ℤ) (C (N : ℤ) - C 2 * X)) := by
  let s := p1ChebDeg N
  have h2X1 : C (2 : ℤ) * (X + 1 : ℤ[X]) = C ((N : ℤ) + 2) - (C (N : ℤ) - C 2 * X) := (by rw [C_add]; ring)
  unfold p1ClearedZ p1DenomA homogClear; dsimp only [s]
  have h10 : (C 10 : ℤ[X]) = C 5 * C 2 := (by rw [← C_mul]; norm_num)
  set S : ℤ[X] := ∑ i ∈ range (s + 1), C ((chebZ s).coeff i * (N : ℤ) ^ (s - i)) *
    ∑ j ∈ range i, C (((N : ℤ) + 2) ^ (i - 1 - j)) * (C (N : ℤ) - C 2 * X) ^ j
  have hpull : (X + 1 : ℤ[X]) * (C 10 * S) = C 5 * ((C (2 : ℤ) * (X + 1)) * S) := (by rw [h10]; ring)
  rw [hpull]; congr 1
  dsimp only [S]; rw [Finset.mul_sum, C_finset_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  have hassoc : C (2 : ℤ) * (X + 1) * (C ((chebZ s).coeff i * (N : ℤ) ^ (s - i)) *
      ∑ j ∈ range i, C (((N : ℤ) + 2) ^ (i - 1 - j)) * (C (N : ℤ) - C 2 * X) ^ j) =
      C ((chebZ s).coeff i * (N : ℤ) ^ (s - i)) * ((C (2 : ℤ) * (X + 1)) * ∑ j ∈ range i,
          C ((N : ℤ) + 2) ^ (i - 1 - j) * (C (N : ℤ) - C 2 * X) ^ j) := by simp only [C_pow]; ring
  rw [hassoc, h2X1, geom_diff_poly, ← C_pow, mul_sub, ← C_mul]
/-- **Cold-P2 Exact Integer Clearing (`six_mul_A_mul_p1PolyQ`):** `6 A · p₁` equals `(p1ClearedZ N).map ℚ` with exact
  integer coefficients. -/
theorem six_mul_A_mul_p1PolyQ {N : ℕ} (hN : 1 ≤ N) : C (6 * (p1DenomA N : ℚ)) * p1PolyQ N = (p1ClearedZ N).map i2q := by
  have hA : (p1DenomA N : ℚ) ≠ 0 := (by exact_mod_cast (p1DenomA_pos hN).ne'); unfold p1PolyQ
  rw [← mul_assoc, ← C_mul,
    show (6 * (p1DenomA N : ℚ)) * (1 / (6 * (p1DenomA N : ℚ))) = 1 by field_simp [hA], C_1, one_mul]
/-- Degree bound `(p1ClearedZ N).natDegree ≤ Nat.sqrt (2 * N)`. -/
theorem p1ClearedZ_natDegree_le (N : ℕ) : (p1ClearedZ N).natDegree ≤ Nat.sqrt (2 * N) := by
  unfold p1ClearedZ; refine natDegree_mul_le.trans ?_; rw [natDegree_C, zero_add]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi_le : i ≤ Nat.sqrt (2 * N) + 1 := Nat.lt_succ_iff.mp (by simpa [p1ChebDeg] using Finset.mem_range.mp hi)
  refine natDegree_mul_le.trans ?_; rw [natDegree_C, zero_add]; refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hj_lt : j < i := Finset.mem_range.mp hj; refine natDegree_mul_le.trans ?_; rw [natDegree_C, zero_add]
  have hlin : (C (N : ℤ) - C 2 * X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  exact natDegree_pow_le.trans (by nlinarith)
private theorem p1PolyQ_natDegree_le (N : ℕ) : (p1PolyQ N).natDegree ≤ Nat.sqrt (2 * N) := by
  unfold p1PolyQ; refine natDegree_mul_le.trans ?_; rw [natDegree_C, zero_add]
  exact natDegree_map_le.trans (p1ClearedZ_natDegree_le N)
private theorem map_rat_C_sub_mul_X {N : ℕ} (hNq : (N : ℚ) ≠ 0) :
    C (1 / ((N : ℤ) : ℚ)) * ((C (N : ℤ) - C 2 * X).map i2q) = C 1 - C (2 / (N : ℚ)) * X := by
  rw [show (C 2 : ℤ[X]) = C (2 : ℤ) from rfl, Polynomial.map_sub, Polynomial.map_mul, map_C, map_C, map_X,
    eq_intCast, eq_intCast]; push_cast; rw [mul_sub, ← mul_assoc, ← C_mul, ← C_mul, one_div_mul_cancel hNq,
    one_div_mul_eq_div]
private theorem X_add_one_mul_p1PolyQ {N : ℕ} (hN : 1 ≤ N) : (X + 1 : ℚ[X]) * p1PolyQ N =
      C (5 / 6 : ℚ) * (1 - C (1 / (chebQ (p1ChebDeg N)).eval (1 + 2 / (N : ℚ))) *
        (chebQ (p1ChebDeg N)).comp (C 1 - C (2 / (N : ℚ)) * X)) := by
  let s := p1ChebDeg N; have hNz : (N : ℤ) ≠ 0 := (by omega); have hNq : (N : ℚ) ≠ 0 := (by positivity)
  have hmul := congrArg (map i2q) (p1ClearedZ_mul_X_add_one N)
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub, map_C, map_C,
    eq_intCast, eq_intCast, homogClear_map_rat (chebZ_natDegree s).le hNz, map_rat_C_sub_mul_X hNq] at hmul
  rw [show (X + 1 : ℤ[X]).map i2q = (X + 1 : ℚ[X]) by simp] at hmul; unfold p1PolyQ
  rw [show (X + 1 : ℚ[X]) * (C (1 / (6 * (p1DenomA N : ℚ))) * (p1ClearedZ N).map i2q) =
      C (1 / (6 * (p1DenomA N : ℚ))) * ((X + 1) * (p1ClearedZ N).map i2q) by ring, hmul]
  have hAc := p1DenomA_cast_rat hN
  have hTs : (chebQ s).eval (1 + 2 / (N : ℚ)) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hAc; exact (by exact_mod_cast (p1DenomA_pos hN).ne' : (p1DenomA N : ℚ) ≠ 0) hAc
  have hNs : (N : ℚ) ^ s ≠ 0 := pow_ne_zero s hNq
  change C (1 / (6 * (p1DenomA N : ℚ))) * (C ((5 : ℤ) : ℚ) * (C (p1DenomA N : ℚ) -
      C (((N : ℤ) : ℚ) ^ s) * (chebQ s).comp (C 1 - C (2 / (N : ℚ)) * X))) =
    C (5 / 6 : ℚ) * (C 1 - C (1 / (chebQ s).eval (1 + 2 / (N : ℚ))) * (chebQ s).comp (C 1 - C (2 / (N : ℚ)) * X))
  push_cast; rw [hAc]; set E : ℚ := (chebQ (p1ChebDeg N)).eval (1 + 2 / (N : ℚ)); have hE : E ≠ 0 := hTs
  have hNs' : (N : ℚ) ^ (p1ChebDeg N) ≠ 0 := hNs; rw [mul_sub, mul_sub, mul_sub]
  congr 1
  · simp only [← mul_assoc, ← C_mul]; congr 1; field_simp [hNs', hE]
  · simp only [← mul_assoc, ← C_mul]; congr 2; field_simp [hNs', hE]; rfl
private theorem polyWeightQ_p1PolyQ_le {N : ℕ} (hN : 1 ≤ N) :
    polyWeightQ (p1PolyQ N) ≤ (2 : ℚ) ^ (5 * p1ChebDeg N) := by
  let s := p1ChebDeg N
  have hlinZ : polyWeightZ (C (N : ℤ) - C 2 * X) ≤ 3 * N := by
    have h1 := polyWeightZ_sub_le (C (N : ℤ)) (C 2 * X); rw [polyWeightZ_C, polyWeightZ_C_mul, polyWeightZ_X] at h1
    have hNabs : (N : ℤ).natAbs = N := Int.natAbs_natCast N; rw [hNabs] at h1; omega
  have hclZ : polyWeightZ (p1ClearedZ N) ≤ 10 * polyWeightZ (chebZ s) * (s * 3 ^ s * N ^ s) := by
    unfold p1ClearedZ; dsimp only [s]; rw [polyWeightZ_C_mul]
    let inner (i j : ℕ) : ℤ[X] := C (((N : ℤ) + 2) ^ (i - 1 - j)) * (C (N : ℤ) - C 2 * X) ^ j
    let outer (i : ℕ) : ℤ[X] := C ((chebZ s).coeff i * (N : ℤ) ^ (s - i)) * ∑ j ∈ range i, inner i j
    change (10 : ℤ).natAbs * polyWeightZ (∑ i ∈ range (s + 1), outer i) ≤ _
    refine (Nat.mul_le_mul_left 10 (polyWeightZ_finset_sum_le (range (s + 1)) outer)).trans ?_
    have houter : ∀ i ∈ range (s + 1),
        polyWeightZ (outer i) ≤ ((chebZ s).coeff i).natAbs * (s * 3 ^ s * N ^ s) := fun i hi => by
      have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); dsimp only [outer]
      rw [polyWeightZ_C_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      have hinner : ∀ j ∈ range i, polyWeightZ (inner i j) ≤ 3 ^ s * N ^ i := fun j hj => by
        have hj_lt : j < i := Finset.mem_range.mp hj; dsimp only [inner]; rw [polyWeightZ_C_mul, Int.natAbs_pow]
        have hN2 : ((N : ℤ) + 2).natAbs ≤ 3 * N := by
          rw [show (N : ℤ) + 2 = ((N + 2 : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]; omega
        exact ((Nat.mul_le_mul (Nat.pow_le_pow_left hN2 _) ((polyWeightZ_pow_le _ j).trans
          (Nat.pow_le_pow_left hlinZ j))).trans_eq (by rw [← pow_add, mul_pow])).trans
          (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right hN (by omega)))
      have hsum_in : polyWeightZ (∑ j ∈ range i, inner i j) ≤ i * (3 ^ s * N ^ i) :=
        (polyWeightZ_finset_sum_le (range i) (inner i)).trans (by simpa using Finset.sum_le_sum hinner)
      refine ((Nat.mul_le_mul_left _ hsum_in).trans_eq (show ((chebZ s).coeff i).natAbs * N ^ (s - i) *
        (i * (3 ^ s * N ^ i)) = ((chebZ s).coeff i).natAbs * (i * 3 ^ s * (N ^ (s - i) * N ^ i)) by ring)).trans ?_
      rw [← pow_add, Nat.sub_add_cancel hi_le]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi_le))
    refine (Nat.mul_le_mul_left 10 (Finset.sum_le_sum houter)).trans ?_; rw [← Finset.sum_mul, ← Nat.mul_assoc]
    have hcsum : ∑ i ∈ range (s + 1), ((chebZ s).coeff i).natAbs = polyWeightZ (chebZ s) :=
      (Finset.sum_subset (support_subset_range_of_natDegree_le (chebZ_natDegree s).le) fun _ _ hi => by
        rw [notMem_support_iff.mp hi]; rfl).symm
    rw [hcsum]
  unfold p1PolyQ; rw [polyWeightQ_C_mul, polyWeightQ_map_int]
  have hA_ge : (30 : ℚ) * (N : ℚ) ^ s ≤ 6 * (p1DenomA N : ℚ) := by
    linarith [show (5 : ℚ) * (N : ℚ) ^ s ≤ (p1DenomA N : ℚ) by exact_mod_cast p1DenomA_ge_five_mul_pow hN]
  have hinv : |1 / (6 * (p1DenomA N : ℚ))| ≤ 1 / (30 * (N : ℚ) ^ s) := by
    rw [abs_of_nonneg (by have := p1DenomA_pos hN; positivity)]; exact one_div_le_one_div_of_le (by positivity) hA_ge
  have hclQ : (polyWeightZ (p1ClearedZ N) : ℚ) ≤
      10 * (polyWeightZ (chebZ s) : ℚ) * ((s : ℚ) * (3 : ℚ) ^ s * (N : ℚ) ^ s) := by exact_mod_cast hclZ
  have hs_pow : (s : ℚ) ≤ (2 : ℚ) ^ s := (by exact_mod_cast Nat.lt_two_pow_self.le)
  have hchebQ : (polyWeightZ (chebZ s) : ℚ) ≤ (2 : ℚ) ^ (2 * s) := (by exact_mod_cast polyWeightZ_chebZ_le s)
  have hNs : (N : ℚ) ^ s ≠ 0 := (by positivity)
  refine ((mul_le_mul hinv hclQ (Nat.cast_nonneg _) (by positivity)).trans_eq
    (show (1 / (30 * (N : ℚ) ^ s)) * (10 * (polyWeightZ (chebZ s) : ℚ) * ((s : ℚ) * (3 : ℚ) ^ s * (N : ℚ) ^ s)) =
      (1 / 3 : ℚ) * ((polyWeightZ (chebZ s) : ℚ) * ((s : ℚ) * (3 : ℚ) ^ s)) by field_simp [hNs]; ring)).trans ?_
  refine (mul_le_mul (by norm_num) (mul_le_mul hchebQ (mul_le_mul hs_pow
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℚ) ≤ 4) s) (by positivity) (by positivity))
    (by positivity) (by positivity)) (by positivity) (by norm_num : (0 : ℚ) ≤ 1)).trans_eq ?_
  rw [one_mul, show (4 : ℚ) ^ s = (2 : ℚ) ^ (2 * s) by rw [pow_mul]; norm_num, ← pow_add, ← pow_add]; congr 1; omega
/-- **Repaired Reciprocal Bounds (`p1PolyQ_bounds` — Sherstov Lem 3.3 + `5/6`-Scaled Cor 3.4):** For all `N ≥ 1` and `t
  ∈ [0, N]`, `2 / (3(t + 1)) ≤ p₁(t) ≤ 1 / (t + 1)`. -/
theorem p1PolyQ_bounds {N : ℕ} (hN : 1 ≤ N) {t : ℚ} (ht0 : 0 ≤ t) (htN : t ≤ (N : ℚ)) :
    2 / (3 * (t + 1)) ≤ (p1PolyQ N).eval t ∧ (p1PolyQ N).eval t ≤ 1 / (t + 1) := by
  let s := p1ChebDeg N; have ht1_pos : 0 < t + 1 := (by linarith)
  have hev := congrArg (fun P : ℚ[X] => P.eval t) (X_add_one_mul_p1PolyQ hN)
  simp only [eval_mul, eval_add, eval_X, eval_one, eval_C, eval_sub, eval_comp] at hev
  have harg : |1 - (2 / (N : ℚ)) * t| ≤ 1 := by
    have h0 : 0 ≤ (2 / (N : ℚ)) * t := (by positivity)
    have h2 : (2 / (N : ℚ)) * t ≤ 2 := (by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hT_num : |(chebQ s).eval (1 - (2 / (N : ℚ)) * t)| ≤ 1 := abs_chebQ_le_one s harg
  have hT_den : (5 : ℚ) ≤ (chebQ s).eval (1 + 2 / (N : ℚ)) := by
    have hAq : (5 : ℚ) * (N : ℚ) ^ s ≤ (p1DenomA N : ℚ) := (by exact_mod_cast p1DenomA_ge_five_mul_pow hN)
    rw [p1DenomA_cast_rat hN, mul_comm ((N : ℚ) ^ s)] at hAq; exact le_of_mul_le_mul_right hAq (by positivity)
  have hq_abs : |(1 / (chebQ s).eval (1 + 2 / (N : ℚ))) * (chebQ s).eval (1 - (2 / (N : ℚ)) * t)| ≤ 1 / 5 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul (one_div_le_one_div_of_le (by norm_num) hT_den) hT_num (abs_nonneg _) (by norm_num)).trans_eq
      (mul_one _)
  obtain ⟨hq_lo, hq_hi⟩ := abs_le.mp hq_abs
  exact ⟨(div_le_iff₀ (by positivity)).mpr (by nlinarith), (le_div_iff₀ ht1_pos).mpr (by nlinarith)⟩

/-! ## Section 4: Reciprocal-Power Approximant `p₂(t)` (`Sherstov Lemma 3.5`) -/
/-- Integer reciprocal-power Taylor approximant `p₂(t) = ∑_{i=0}^D C(i + d - 1, i)(1 - t)^i`. -/
def p2Z (d D : ℕ) : ℤ[X] := if d = 0 then 1 else ∑ i ∈ range (D + 1), C (choose (i + d - 1) i : ℤ) * (1 - X) ^ i
/-- Rational reciprocal-power Taylor approximant `p₂(t) ∈ ℚ[X]`. -/
def p2Q (d D : ℕ) : ℚ[X] := (p2Z d D).map i2q
private theorem p2Q_eval_of_pos {d : ℕ} (hd : 1 ≤ d) (D : ℕ) (u : ℚ) :
    (p2Q d D).eval u = ∑ i ∈ range (D + 1), (choose (i + d - 1) i : ℚ) * (1 - u) ^ i := by
  unfold p2Q p2Z; simp only [Nat.ne_of_gt hd, ↓reduceIte]; rw [Polynomial.map_sum, finset_sum_eval]
  exact Finset.sum_congr rfl fun _ _ => by simp
private theorem sum_choose_add_pred {d : ℕ} (hd : 1 ≤ d) (D : ℕ) :
    ∑ i ∈ range (D + 1), choose (i + d - 1) i = choose (D + d) d := by
  induction D with | zero => simp [Nat.choose_self] | succ D ih =>
    rw [Finset.sum_range_succ, ih]; rcases d with _ | d'; · omega
    have hs1 : choose (D + d' + 1) (d' + 1) = choose (D + d' + 1) D := by
      simpa [Nat.add_comm, Nat.add_assoc] using (Nat.choose_symm_add (a := D) (b := d' + 1)).symm
    have hs2 : choose ((D + d' + 1) + 1) (d' + 1) = choose ((D + d' + 1) + 1) (D + 1) := by
      rw [show (D + d' + 1) + 1 = (D + 1) + (d' + 1) by omega]
      exact (Nat.choose_symm_add (a := D + 1) (b := d' + 1)).symm
    rw [show D + (d' + 1) = D + d' + 1 by omega, show D + 1 + (d' + 1) - 1 = D + d' + 1 by omega,
      show D + 1 + (d' + 1) = (D + d' + 1) + 1 by omega, hs1, hs2, ← Nat.choose_succ_succ (D + d' + 1) D]
/-- Degree bound `(p2Z d D).natDegree ≤ D`. -/
theorem p2Z_natDegree_le (d D : ℕ) : (p2Z d D).natDegree ≤ D := by
  unfold p2Z; split_ifs; · simp
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => natDegree_mul_le.trans ?_
  have hi_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); rw [natDegree_C, zero_add]
  have h1X : (1 - X : ℤ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  exact natDegree_pow_le.trans (by nlinarith)
private theorem p2Q_natDegree_le (d D : ℕ) : (p2Q d D).natDegree ≤ D := natDegree_map_le.trans (p2Z_natDegree_le d D)
private theorem polyWeightQ_p2Q_le (d D : ℕ) : polyWeightQ (p2Q d D) ≤ (2 : ℚ) ^ (2 * D + d) := by
  unfold p2Q p2Z; split_ifs with hd0
  · simp only [Polynomial.map_one, polyWeightQ_one]; exact one_le_pow₀ (by norm_num)
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    let term (i : ℕ) : ℚ[X] := (C (choose (i + d - 1) i : ℤ) * (1 - X) ^ i).map i2q; rw [Polynomial.map_sum]
    refine le_trans (polyWeightQ_finset_sum_le (range (D + 1)) term) ?_
    have h1X : polyWeightQ (1 - X : ℚ[X]) ≤ 2 := (polyWeightQ_sub_le 1 X).trans (by norm_num)
    have hsum : ∑ i ∈ range (D + 1), polyWeightQ (term i) ≤
        ∑ i ∈ range (D + 1), (choose (i + d - 1) i : ℚ) * (2 : ℚ) ^ D := by
      refine Finset.sum_le_sum fun i hi => ?_; have hi_le : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      dsimp [term]; rw [Polynomial.map_mul, map_C, eq_intCast, Polynomial.map_pow, polyWeightQ_C_mul]; push_cast
      simp only [Polynomial.map_sub, Polynomial.map_one, map_X]; rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (le_trans (polyWeightQ_pow_le (1 - X) i)
          (le_trans (pow_le_pow_left₀ (polyWeightQ_nonneg _) h1X i) (pow_le_pow_right₀ (by norm_num) hi_le)))
        (Nat.cast_nonneg _)
    refine hsum.trans ?_
    rw [← Finset.sum_mul, show ∑ i ∈ range (D + 1), (choose (i + d - 1) i : ℚ) =
      (choose (D + d) d : ℚ) by exact_mod_cast sum_choose_add_pred hd D]
    have hch : (choose (D + d) d : ℚ) ≤ (2 : ℚ) ^ (D + d) := (by exact_mod_cast Nat.choose_le_two_pow (D + d) d)
    exact (mul_le_mul_of_nonneg_right hch (by positivity)).trans_eq (by rw [← pow_add]; congr 1; omega)
/-- Finite telescoping identity `1 - u^d p₂(u) = (1 - u)^{D + 1} ∑_{j < d} C(D + j, D) u^j`. -/
theorem one_sub_pow_mul_p2Q_eval (d D : ℕ) (u : ℚ) : 1 - u ^ d * (p2Q d D).eval u =
      (1 - u) ^ (D + 1) * ∑ j ∈ range d, (choose (D + j) D : ℚ) * u ^ j := by
  induction d with | zero => simp [p2Q, p2Z] | succ d ih =>
    by_cases hd0 : d = 0
    · subst hd0; rw [p2Q_eval_of_pos (le_refl 1)]
      simp only [zero_add, pow_one, Finset.range_one, Finset.sum_singleton, Nat.add_zero,
        Nat.choose_self, Nat.cast_one, pow_zero, mul_one, Nat.add_sub_cancel, one_mul]
      clear ih; induction D with | zero => simp | succ D ihD =>
        rw [Finset.sum_range_succ, mul_add, show 1 - (u * ∑ x ∈ range (D + 1), (1 - u) ^ x + u * (1 - u) ^ (D + 1)) =
            (1 - u * ∑ x ∈ range (D + 1), (1 - u) ^ x) - u * (1 - u) ^ (D + 1) by ring,
          ihD, pow_succ (1 - u) (D + 1)]; ring
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hstep : u * (p2Q (d + 1) D).eval u = (p2Q d D).eval u - (choose (D + d) D : ℚ) * (1 - u) ^ (D + 1) := by
        rw [p2Q_eval_of_pos (by omega), p2Q_eval_of_pos hd1]; simp only [Nat.add_succ_sub_one]; set y : ℚ := 1 - u
        rw [show u = 1 - y by dsimp [y]; ring]; clear ih
        induction D with | zero => simp | succ D ihD =>
          rw [Finset.sum_range_succ, mul_add, ihD,
            Finset.sum_range_succ (fun i => (choose (i + d - 1) i : ℚ) * y ^ i) (D + 1)]
          have hpascal : (choose (D + 1 + d) (D + 1) : ℚ) =
              (choose (D + d) D : ℚ) + (choose (D + 1 + d - 1) (D + 1) : ℚ) := by
            rw [show D + 1 + d - 1 = D + d by omega, show D + 1 + d = (D + d) + 1 by omega]
            exact_mod_cast Nat.choose_succ_succ (D + d) D
          rw [hpascal, pow_succ y (D + 1)]; ring
      rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ u d, mul_assoc, hstep]; ring
private theorem succ_mul_choose_eq' : ∀ n k : ℕ, (n + 1) * choose n k = choose (n + 1) (k + 1) * (k + 1)
  | 0, 0 => rfl
  | 0, k + 1 => by simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | _ + 1, 0 => by simp
  | n + 1, k + 1 => by
    have h1 := succ_mul_choose_eq' n k; have h2 := succ_mul_choose_eq' n (k + 1); rw [Nat.choose_succ_succ n k] at h1
    rw [Nat.choose_succ_succ n (k + 1)] at h2
    rw [Nat.choose_succ_succ (n + 1) (k + 1), Nat.choose_succ_succ n k, Nat.choose_succ_succ n (k + 1)]
    change (n + 2) * (n.choose k + n.choose (k + 1)) =
      (n.choose k + n.choose (k + 1) + (n.choose (k + 1) + n.choose (k + 2))) * (k + 2)
    change (n + 1) * n.choose k = (n.choose k + n.choose (k + 1)) * (k + 1) at h1
    change (n + 1) * n.choose (k + 1) = (n.choose (k + 1) + n.choose (k + 2)) * (k + 2) at h2; linarith
/-- **Sherstov '18 Lemma 3.5 (`sherstov18_lemma_3_5`):** For `d ≥ 1` and `D ≥ 0`, `|p₂(u)| ≤ C(D + d, d)` on `[0, 2]`
  and `|1 / u^d - p₂(u)| ≤ |1 - u|^{D + 1} · C(D + d, d) · d` on `[d / (d + D), 2 - d / (d + D)]`. -/
theorem sherstov18_lemma_3_5 {d : ℕ} (hd : 1 ≤ d) (D : ℕ) :
    (∀ u : ℚ, 0 ≤ u → u ≤ 2 → |(p2Q d D).eval u| ≤ (choose (D + d) d : ℚ)) ∧
    (∀ u : ℚ, (d : ℚ) / ((d + D : ℕ) : ℚ) ≤ u → u ≤ 2 - (d : ℚ) / ((d + D : ℕ) : ℚ) →
      |1 / u ^ d - (p2Q d D).eval u| ≤ |1 - u| ^ (D + 1) * (choose (D + d) d : ℚ) * (d : ℚ)) := by
  constructor
  · intro u hu0 hu2; rw [p2Q_eval_of_pos hd]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1u : |1 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc ∑ i ∈ range (D + 1), |(choose (i + d - 1) i : ℚ) * (1 - u) ^ i|
        ≤ ∑ i ∈ range (D + 1), (choose (i + d - 1) i : ℚ) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (abs_nonneg _) h1u)
      _ = (choose (D + d) d : ℚ) := by exact_mod_cast sum_choose_add_pred hd D
  · intro u hu_lo _
    have hu_pos : 0 < u :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast hd) (by exact_mod_cast (by omega : 0 < d + D))) hu_lo
    have hud_pos : 0 < u ^ d := pow_pos hu_pos d
    have hdiv : 1 / u ^ d - (p2Q d D).eval u = (1 - u ^ d * (p2Q d D).eval u) / u ^ d := (by field_simp [hud_pos.ne'])
    rw [hdiv, one_sub_pow_mul_p2Q_eval d D u, abs_div, abs_of_pos hud_pos, abs_mul, abs_pow, mul_div_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hud_pos).mpr ((Finset.abs_sum_le_sum_abs _ _).trans ?_)) (by positivity)
    have hratio : ∀ m : ℕ, m ≤ d → (choose (D + (d - m)) D : ℚ) ≤ (choose (D + d) d : ℚ) * u ^ m := fun m => by
      induction m with | zero => intro _; simp [Nat.choose_symm_add] | succ m ihm =>
        intro hmd; have ihm' := ihm (by omega); set j := d - (m + 1); rw [show d - m = j + 1 by omega] at ihm'
        have hch_nat : choose (D + j) D * (D + j + 1) = choose (D + (j + 1)) D * (j + 1) := by
          have h1 := succ_mul_choose_eq' (D + j) j; have hs1 := Nat.choose_symm_add (a := D) (b := j)
          have hs2 : choose (D + (j + 1)) D = choose (D + j + 1) (j + 1) := by
            rw [show D + (j + 1) = D + j + 1 by omega]; exact Nat.choose_symm_add (a := D) (b := j + 1)
          rw [hs1, hs2]; linarith
        have hstep_u : ((j + 1 : ℕ) : ℚ) / ((D + j + 1 : ℕ) : ℚ) ≤ u := by
          refine le_trans ?_ hu_lo; rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast (by omega : 0 < d + D))]
          have hjd : j + 1 ≤ d := (by omega); exact_mod_cast (by nlinarith : (j + 1) * (d + D) ≤ d * (D + j + 1))
        have h1 : (choose (D + j) D : ℚ) =
            (choose (D + (j + 1)) D : ℚ) * (((j + 1 : ℕ) : ℚ) / ((D + j + 1 : ℕ) : ℚ)) := by
          rw [mul_div_assoc', eq_div_iff (by positivity)]; exact_mod_cast hch_nat
        calc (choose (D + j) D : ℚ) ≤ (choose (D + (j + 1)) D : ℚ) * u := by
              rw [h1]; exact mul_le_mul_of_nonneg_left hstep_u (Nat.cast_nonneg _)
          _ ≤ ((choose (D + d) d : ℚ) * u ^ m) * u := mul_le_mul_of_nonneg_right ihm' hu_pos.le
          _ = (choose (D + d) d : ℚ) * u ^ (m + 1) := by rw [pow_succ]; ring
    calc ∑ j ∈ range d, |(choose (D + j) D : ℚ) * u ^ j|
        ≤ ∑ _j ∈ range d, (choose (D + d) d : ℚ) * u ^ d := Finset.sum_le_sum fun j hj => by
          have hj_lt : j < d := Finset.mem_range.mp hj
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (pow_pos hu_pos j)]
          have hr := hratio (d - j) (by omega); rw [Nat.sub_sub_self hj_lt.le] at hr
          exact (mul_le_mul_of_nonneg_right hr (by positivity)).trans_eq
            (by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj_lt.le])
      _ = (choose (D + d) d : ℚ) * (d : ℚ) * u ^ d := by simp [Finset.sum_const, nsmul_eq_mul]; ring
/-- Geometric error decay `0 ≤ 1 - u^d p₂(u) ≤ (8/9)^K` on `u ∈ [2/9, 1]` at `D = 40 d + K`. -/
theorem p2Q_decay_on_two_ninths_one (d K : ℕ) {u : ℚ} (hu_lo : 2 / 9 ≤ u) (hu_hi : u ≤ 1) :
    0 ≤ 1 - u ^ d * (p2Q d (40 * d + K)).eval u ∧ 1 - u ^ d * (p2Q d (40 * d + K)).eval u ≤ (8 / 9 : ℚ) ^ K := by
  by_cases hd0 : d = 0
  · subst hd0; simp only [pow_zero, one_mul, p2Q, p2Z, ↓reduceIte, Polynomial.map_one,
      eval_one, sub_self, le_refl, true_and]; positivity
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0; set D := 40 * d + K; rw [one_sub_pow_mul_p2Q_eval d D u]
    have h1u0 : 0 ≤ 1 - u := (by linarith); have hu0 : 0 ≤ u := (by linarith)
    refine ⟨mul_nonneg (pow_nonneg h1u0 _)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu0 _)), ?_⟩
    have hsum_le : ∑ j ∈ range d, (choose (D + j) D : ℚ) * u ^ j ≤ (choose (D + d) (D + 1) : ℚ) := by
      have hnat := sum_choose_add_pred (d := D + 1) (by omega) (d - 1)
      rw [Nat.sub_add_cancel hd1, show d - 1 + (D + 1) = D + d by omega] at hnat
      refine (Finset.sum_le_sum fun _ _ =>
        mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hu0 hu_hi)).trans_eq ?_
      rw [← Nat.cast_sum, ← hnat]; congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [show j + (D + 1) - 1 = D + j by omega, Nat.choose_symm_add]
    let b : ℕ → ℚ := fun M => (7 / 9 : ℚ) ^ (M + 1) * (choose (M + d) (M + 1) : ℚ)
    have hb_step : ∀ M : ℕ, 7 * d ≤ M → b (M + 1) ≤ (8 / 9 : ℚ) * b M := fun M hM => by
      dsimp only [b]; have hch := succ_mul_choose_eq' (M + d) (M + 1)
      have hch_q : (choose (M + 1 + d) (M + 2) : ℚ) =
          (choose (M + d) (M + 1) : ℚ) * (((M + 1 + d : ℕ) : ℚ) / ((M + 2 : ℕ) : ℚ)) := by
        rw [mul_div_assoc', eq_div_iff (by positivity), show M + 1 + d = M + d + 1 by omega]
        exact_mod_cast (by linarith : choose (M + d + 1) (M + 2) * (M + 2) = choose (M + d) (M + 1) * (M + d + 1))
      have hrat : (7 / 9 : ℚ) * (((M + 1 + d : ℕ) : ℚ) / ((M + 2 : ℕ) : ℚ)) ≤ 8 / 9 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; have hnat_ineq : 7 * (M + 1 + d) ≤ 8 * (M + 2) := (by omega)
        linarith [show (7 * ((M + 1 + d : ℕ) : ℚ)) ≤ 8 * ((M + 2 : ℕ) : ℚ) by exact_mod_cast hnat_ineq]
      rw [hch_q, pow_succ (7 / 9 : ℚ) (M + 1)]
      exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hrat (by positivity))
    have hb_iter : ∀ m : ℕ, b (7 * d + m) ≤ (8 / 9 : ℚ) ^ m * b (7 * d) := fun m => by
      induction m with | zero => simp | succ m ihm =>
        rw [show 7 * d + (m + 1) = (7 * d + m) + 1 by omega]
        exact (hb_step _ (by omega)).trans
          ((mul_le_mul_of_nonneg_left ihm (by norm_num)).trans_eq (by rw [pow_succ']; ring))
    have hb_base : b (7 * d) ≤ (45 : ℚ) ^ d := by
      dsimp only [b]
      have hch2 : (choose (7 * d + d) (7 * d + 1) : ℚ) ≤ (2 : ℚ) ^ (8 * d) := by
        rw [show 7 * d + d = 8 * d by omega]; exact_mod_cast Nat.choose_le_two_pow (8 * d) (7 * d + 1)
      rw [pow_succ]; refine ((mul_le_mul (mul_le_of_le_one_right (by positivity) (by norm_num))
        hch2 (Nat.cast_nonneg _) (by positivity)).trans_eq
        (show (7 / 9 : ℚ) ^ (7 * d) * (2 : ℚ) ^ (8 * d) = ((7 / 9 : ℚ) ^ 7 * (2 : ℚ) ^ 8) ^ d by
          rw [mul_pow, ← pow_mul, ← pow_mul])).trans (pow_le_pow_left₀ (by positivity) (by norm_num) d)
    have hbD : b D ≤ (8 / 9 : ℚ) ^ K := by
      rw [show D = 7 * d + (33 * d + K) by dsimp [D]; omega]
      have h1 : (8 / 9 : ℚ) ^ (33 * d + K) * b (7 * d) ≤ ((8 / 9 : ℚ) ^ (33 * d) * (8 / 9 : ℚ) ^ K) * 45 ^ d :=
        by rw [pow_add]; exact mul_le_mul_of_nonneg_left hb_base (by positivity)
      refine (hb_iter (33 * d + K)).trans (h1.trans ?_)
      rw [show ((8 / 9 : ℚ) ^ (33 * d) * (8 / 9 : ℚ) ^ K) * (45 : ℚ) ^ d =
        (8 / 9 : ℚ) ^ K * (((8 / 9 : ℚ) ^ 33 * 45) ^ d) by rw [mul_pow, ← pow_mul]; ring]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
    exact (mul_le_mul (pow_le_pow_left₀ h1u0 (by linarith) _) hsum_le
      (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu0 _)) (by positivity)).trans hbD

/-! ## Section 5: Pure-Rational `B₀ = 50` Step Polynomial `p₃(t)` & `P_{N, d, ε}` (`Theorem 3`) -/
/-- Exact rational normalization constant `B₀ = 50` replacing transcendental `e^7`. -/
def pp22B0 : ℕ := 50
/-- Integer Bernstein tail polynomial `B_{20r}(u) = ∑_{i=r}^{20r} C(20r, i) u^i (1 - u)^{20r - i} ∈ ℤ[X]`. -/
def bernsteinTailZ (r : ℕ) : ℤ[X] := ∑ i ∈ Icc r (20 * r), C (choose (20 * r) i : ℤ) * X ^ i * (1 - X) ^ (20 * r - i)
/-- Rational Bernstein tail polynomial `B_{20r}(u) ∈ ℚ[X]`. -/
def bernsteinTailQ (r : ℕ) : ℚ[X] := (bernsteinTailZ r).map i2q
private theorem bernsteinTailQ_eq_sum (r : ℕ) : bernsteinTailQ r =
    ∑ i ∈ Icc r (20 * r), C (choose (20 * r) i : ℚ) * X ^ i * (1 - X) ^ (20 * r - i) := by
  unfold bernsteinTailQ bernsteinTailZ; rw [Polynomial.map_sum]; exact Finset.sum_congr rfl fun _ _ => by simp
private theorem bernsteinTailQ_eval (r : ℕ) (u : ℚ) : (bernsteinTailQ r).eval u =
    ∑ i ∈ Icc r (20 * r), (choose (20 * r) i : ℚ) * u ^ i * (1 - u) ^ (20 * r - i) := by
  rw [bernsteinTailQ_eq_sum, finset_sum_eval]; exact Finset.sum_congr rfl fun _ _ => by simp
/-- Degree bound `(bernsteinTailZ r).natDegree ≤ 20 * r`. -/
theorem bernsteinTailZ_natDegree_le (r : ℕ) : (bernsteinTailZ r).natDegree ≤ 20 * r := by
  unfold bernsteinTailZ; refine natDegree_sum_le_of_forall_le _ _ fun i hi => natDegree_mul_le.trans ?_
  have hi_le := (Finset.mem_Icc.mp hi).2; have h1 : (C (choose (20 * r) i : ℤ) * X ^ i).natDegree ≤ i :=
    natDegree_mul_le.trans (by simp)
  have h1X : (1 - X : ℤ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have h2 : ((1 - X : ℤ[X]) ^ (20 * r - i)).natDegree ≤ 20 * r - i := natDegree_pow_le.trans (by nlinarith); omega
private theorem bernsteinTailQ_natDegree_le (r : ℕ) : (bernsteinTailQ r).natDegree ≤ 20 * r :=
  natDegree_map_le.trans (bernsteinTailZ_natDegree_le r)
private theorem polyWeightQ_bernsteinTailQ_le (r : ℕ) : polyWeightQ (bernsteinTailQ r) ≤ (2 : ℚ) ^ (40 * r) := by
  let term (i : ℕ) : ℚ[X] := C (choose (20 * r) i : ℚ) * X ^ i * (1 - X) ^ (20 * r - i); rw [bernsteinTailQ_eq_sum]
  refine le_trans (polyWeightQ_finset_sum_le (Icc r (20 * r)) term) ?_
  have h1X : polyWeightQ (1 - X : ℚ[X]) ≤ 2 := (polyWeightQ_sub_le 1 X).trans (by norm_num)
  have hterm : ∀ i ∈ Icc r (20 * r), polyWeightQ (term i) ≤ (choose (20 * r) i : ℚ) * (2 : ℚ) ^ (20 * r) :=
    fun i hi => by
      have hi_le : i ≤ 20 * r := (Finset.mem_Icc.mp hi).2; dsimp only [term]
      refine le_trans (polyWeightQ_mul_le (C (choose (20 * r) i : ℚ) * X ^ i) _) ?_
      rw [polyWeightQ_C_mul_X_pow, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (le_trans (polyWeightQ_pow_le (1 - X) _)
          (le_trans (pow_le_pow_left₀ (polyWeightQ_nonneg _) h1X _) (pow_le_pow_right₀ (by norm_num) (by omega))))
        (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_; rw [← Finset.sum_mul]
  have hsub : Icc r (20 * r) ⊆ range (20 * r + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  have hch : ∑ i ∈ Icc r (20 * r), (choose (20 * r) i : ℚ) ≤ (2 : ℚ) ^ (20 * r) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _).trans_eq
      (by exact_mod_cast Nat.sum_range_choose (20 * r))
  exact (mul_le_mul_of_nonneg_right hch (by positivity)).trans_eq (by rw [← pow_add]; congr 1; omega)
private theorem sum_binomial_pow (n : ℕ) (a b : ℚ) :
    ∑ i ∈ range (n + 1), (choose n i : ℚ) * a ^ i * b ^ (n - i) = (a + b) ^ n := by
  conv_rhs => rw [add_pow]
  exact Finset.sum_congr rfl fun _ _ => by ring
private theorem bernsteinTailQ_mem_unit (r : ℕ) {u : ℚ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ (bernsteinTailQ r).eval u ∧ (bernsteinTailQ r).eval u ≤ 1 := by
  have h1u : 0 ≤ 1 - u := (by linarith); rw [bernsteinTailQ_eval]
  refine ⟨Finset.sum_nonneg fun _ _ => by positivity, ?_⟩
  have hsub : Icc r (20 * r) ⊆ range (20 * r + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans_eq
    ((sum_binomial_pow (20 * r) u (1 - u)).trans (by rw [add_sub_cancel, one_pow]))
/-- **Pure-Rational MGF Upper Tail (`bernsteinTailQ_upper_mgf`):** For `u ∈ [0, 2/50]`, `B_{20r}(u) ≤ (49/50)^r`. -/
theorem bernsteinTailQ_upper_mgf (r : ℕ) {u : ℚ} (hu0 : 0 ≤ u) (hu_hi : u ≤ 2 / 50) :
    (bernsteinTailQ r).eval u ≤ (49 / 50 : ℚ) ^ r := by
  have h1u : 0 ≤ 1 - u := (by linarith); rw [bernsteinTailQ_eval]
  have hsub : Icc r (20 * r) ⊆ range (20 * r + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  have hbinom := (sum_binomial_pow (20 * r) ((5 / 4 : ℚ) * u) (1 - u)).trans
    (by rw [show (5 / 4 : ℚ) * u + (1 - u) = 1 + u / 4 by ring])
  have hmgf : ∑ i ∈ Icc r (20 * r), (choose (20 * r) i : ℚ) * u ^ i * (1 - u) ^ (20 * r - i) ≤
      (4 / 5 : ℚ) ^ r * (1 + u / 4) ^ (20 * r) := by
    rw [← hbinom, Finset.mul_sum]
    refine (Finset.sum_le_sum fun i hi => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    have h1 : (1 : ℚ) ≤ (4 / 5 : ℚ) ^ r * (5 / 4 : ℚ) ^ i :=
      (by rw [← mul_pow]; norm_num : (1 : ℚ) = (4 / 5 : ℚ) ^ r * (5 / 4 : ℚ) ^ r).le.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Finset.mem_Icc.mp hi).1) (by positivity))
    rw [mul_pow]; exact (le_mul_of_one_le_left (by positivity) h1).trans_eq (by ring)
  exact (hmgf.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith : 1 + u / 4 ≤ 101 / 100) _) (by positivity))).trans
    ((le_of_eq (by rw [pow_mul, ← mul_pow])).trans (pow_le_pow_left₀ (by positivity) (by norm_num) r))
/-- **Pure-Rational 2-Line MGF Lower Tail (`bernsteinTailQ_lower_mgf`):** For `u ∈ [3/50, 1]`, `1 - B_{20r}(u) ≤
  (99/100)^r` (purely algebraic). -/
theorem bernsteinTailQ_lower_mgf (r : ℕ) {u : ℚ} (hu_lo : 3 / 50 ≤ u) (hu1 : u ≤ 1) :
    1 - (bernsteinTailQ r).eval u ≤ (99 / 100 : ℚ) ^ r := by
  have hu0 : 0 ≤ u := (by linarith); have h1u : 0 ≤ 1 - u := (by linarith)
  have hcomp : 1 - (bernsteinTailQ r).eval u =
      ∑ i ∈ range r, (choose (20 * r) i : ℚ) * u ^ i * (1 - u) ^ (20 * r - i) := by
    have hfull := (sum_binomial_pow (20 * r) u (1 - u)).trans (by rw [add_sub_cancel, one_pow])
    have hdisj : Disjoint (range r) (Icc r (20 * r)) := Finset.disjoint_left.mpr fun i h1 h2 => by
      have := Finset.mem_range.mp h1; have := (Finset.mem_Icc.mp h2).1; omega
    have hunion : range r ∪ Icc r (20 * r) = range (20 * r + 1) := by
      ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj] at hfull; rw [bernsteinTailQ_eval]; linarith
  rw [hcomp]
  have hbinom := (sum_binomial_pow (20 * r) ((5 / 6 : ℚ) * u) (1 - u)).trans
    (by rw [show (5 / 6 : ℚ) * u + (1 - u) = 1 - u / 6 by ring])
  have hmgf : ∑ i ∈ range r, (choose (20 * r) i : ℚ) * u ^ i * (1 - u) ^ (20 * r - i) ≤
      (6 / 5 : ℚ) ^ r * (1 - u / 6) ^ (20 * r) := by
    rw [← hbinom, Finset.mul_sum]
    refine (Finset.sum_le_sum fun i hi => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by positivity)
    have h1 : (1 : ℚ) ≤ (6 / 5 : ℚ) ^ r * (5 / 6 : ℚ) ^ i :=
      (by rw [← mul_pow]; norm_num : (1 : ℚ) = (6 / 5 : ℚ) ^ i * (5 / 6 : ℚ) ^ i).le.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hi).le) (by positivity))
    rw [mul_pow]; exact (le_mul_of_one_le_left (by positivity) h1).trans_eq (by ring)
  exact (hmgf.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith)
    (by linarith : 1 - u / 6 ≤ 99 / 100) _) (by positivity))).trans
    ((le_of_eq (by rw [pow_mul, ← mul_pow])).trans (pow_le_pow_left₀ (by positivity) (by norm_num) r))
/-- Normalized argument polynomial `q*(t) = (T_{⌈√N⌉}(1 + (2 - t)/N) + 1) / 50 ∈ ℚ[X]`. -/
def qStarPolyQ (N : ℕ) : ℚ[X] :=
  C (1 / 50 : ℚ) * ((chebQ (ceilSqrt N)).comp (C (1 + 2 / (N : ℚ)) - C (1 / (N : ℚ)) * X) + 1)
/-- Pure-rational step approximant `p₃(t) = B_{20r}(q*(t)) ∈ ℚ[X]` (`Sherstov Lemma 3.6`). -/
def p3PolyQ (N r : ℕ) : ℚ[X] := (bernsteinTailQ r).comp (qStarPolyQ N)
private theorem p3PolyQ_natDegree_le (N r : ℕ) : (p3PolyQ N r).natDegree ≤ 20 * r * ceilSqrt N := by
  unfold p3PolyQ; refine natDegree_comp_le.trans (Nat.mul_le_mul (bernsteinTailQ_natDegree_le r) ?_); unfold qStarPolyQ
  refine natDegree_mul_le.trans ?_; rw [natDegree_C, zero_add]
  refine (natDegree_add_le _ _).trans (max_le ?_ (by simp)); refine natDegree_comp_le.trans ?_; rw [chebQ_natDegree]
  have hlin : (C (1 + 2 / (N : ℚ)) - C (1 / (N : ℚ)) * X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  nlinarith
private theorem polyWeightQ_p3PolyQ_le {N : ℕ} (hN : 2 ≤ N) (r : ℕ) :
    polyWeightQ (p3PolyQ N r) ≤ (2 : ℚ) ^ (120 * r * ceilSqrt N) := by
  let m := ceilSqrt N; have hm2 : 2 ≤ m := two_le_ceilSqrt hN; have hN2q : (2 : ℚ) ≤ (N : ℚ) := (by exact_mod_cast hN)
  have hlin_wt : polyWeightQ (C (1 + 2 / (N : ℚ)) - C (1 / (N : ℚ)) * X) ≤ 3 := by
    refine le_trans (polyWeightQ_sub_le (C (1 + 2 / (N : ℚ))) (C (1 / (N : ℚ)) * X)) ?_
    rw [polyWeightQ_C, polyWeightQ_C_mul, polyWeightQ_X, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    linarith [(div_le_one (by positivity : (0 : ℚ) < N)).mpr hN2q,
      one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) hN2q]
  have hq3_wt : polyWeightQ ((chebQ m).comp (C (1 + 2 / (N : ℚ)) - C (1 / (N : ℚ)) * X)) ≤ (12 : ℚ) ^ m :=
    (polyWeightQ_comp_le (chebQ_natDegree m).le (by norm_num) hlin_wt).trans
      ((mul_le_mul_of_nonneg_right (polyWeightQ_chebQ_le m) (by positivity)).trans_eq
        (by rw [pow_mul]; norm_num [← mul_pow]))
  have hqstar_wt : polyWeightQ (qStarPolyQ N) ≤ (16 : ℚ) ^ m := by
    unfold qStarPolyQ; rw [polyWeightQ_C_mul, abs_of_nonneg (by norm_num)]
    have hadd := polyWeightQ_add_le ((chebQ m).comp (C (1 + 2 / (N : ℚ)) - C (1 / (N : ℚ)) * X)) 1
    rw [polyWeightQ_one] at hadd; dsimp only [m] at hq3_wt hadd
    linarith [one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 12) (n := m),
      pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 12) (by norm_num : (12 : ℚ) ≤ 16) m]
  unfold p3PolyQ
  refine (polyWeightQ_comp_le (bernsteinTailQ_natDegree_le r) (one_le_pow₀ (by norm_num)) hqstar_wt).trans ?_
  have h16 : (((16 : ℚ) ^ m) ^ (20 * r)) = (2 : ℚ) ^ (80 * r * m) := by
    rw [show (16 : ℚ) = (2 : ℚ) ^ 4 by norm_num, ← pow_mul, ← pow_mul, show 4 * (m * (20 * r)) = 80 * r * m by ring]
  refine (mul_le_mul (polyWeightQ_bernsteinTailQ_le r) h16.le (by positivity) (by positivity)).trans ?_
  rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
/-- **Sherstov '18 Lemma 3.6 (`sherstov18_lemma_3_6`) with Pure-Rational `B₀ = 50`:** For `N ≥ 2` and `r : ℕ`, `p₃(t) ∈
  [0, 1]` on `[0, N]`, `|p₃(t) - 1| ≤ (99/100)^r` on `[0, 1]`, and `|p₃(t)| ≤ (49/50)^r` on `[2, N]`. -/
theorem sherstov18_lemma_3_6 {N : ℕ} (hN : 2 ≤ N) (r : ℕ) :
    (∀ t : ℚ, 0 ≤ t → t ≤ (N : ℚ) → 0 ≤ (p3PolyQ N r).eval t ∧ (p3PolyQ N r).eval t ≤ 1) ∧
    (∀ t : ℚ, 0 ≤ t → t ≤ 1 → |(p3PolyQ N r).eval t - 1| ≤ (99 / 100 : ℚ) ^ r) ∧
    (∀ t : ℚ, 2 ≤ t → t ≤ (N : ℚ) → |(p3PolyQ N r).eval t| ≤ (49 / 50 : ℚ) ^ r) := by
  let m := ceilSqrt N
  have hqstar_eval : ∀ t : ℚ, (qStarPolyQ N).eval t = ((chebQ m).eval (1 + (2 - t) / (N : ℚ)) + 1) / 50 := fun t => by
    unfold qStarPolyQ; simp only [eval_mul, eval_C, eval_add, eval_comp, eval_sub, eval_X, eval_one]
    have hNq : (N : ℚ) ≠ 0 := (by positivity)
    rw [show 1 + 2 / (N : ℚ) - (1 / (N : ℚ)) * t = 1 + (2 - t) / (N : ℚ) by field_simp [hNq]; ring]; ring
  have hqstar_unit : ∀ t : ℚ, 0 ≤ t → t ≤ (N : ℚ) →
      0 ≤ (qStarPolyQ N).eval t ∧ (qStarPolyQ N).eval t ≤ 1 := fun t ht0 htN => by
    rw [hqstar_eval t]; by_cases ht2 : t ≤ 2
    · have hx_lo : 1 ≤ 1 + (2 - t) / (N : ℚ) := by
        linarith [div_nonneg (by linarith : (0 : ℚ) ≤ 2 - t) (by positivity : (0 : ℚ) ≤ N)]
      have hx_hi : 1 + (2 - t) / (N : ℚ) ≤ 1 + 2 / (N : ℚ) := by
        linarith [div_le_div_of_nonneg_right (c := (N : ℚ)) (by linarith : 2 - t ≤ 2) (by positivity)]
      have hge1 : 1 ≤ (chebQ m).eval (1 + (2 - t) / (N : ℚ)) := by
        have hmon := chebQ_mono_on_Ici_one m (le_refl 1) hx_lo; have hg := chebQ_growth (le_refl (0 : ℚ)) m
        rw [add_zero] at hg; linarith [(abs_le.mp (abs_chebQ_le_one m (y := 1) (by norm_num))).2]
      have hle48 := (chebQ_mono_on_Ici_one m hx_lo hx_hi).trans (chebQ_ceilSqrt_le_48 hN)
      exact ⟨by linarith, by linarith⟩
    · have hlo : -1 ≤ (2 - t) / (N : ℚ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hhi : (2 - t) / (N : ℚ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      obtain ⟨h1, h2⟩ := abs_le.mp
        (abs_chebQ_le_one m (y := 1 + (2 - t) / (N : ℚ)) (abs_le.mpr ⟨by linarith, by linarith⟩))
      exact ⟨by linarith, by linarith⟩
  refine ⟨fun t ht0 htN => ?_, fun t ht0 ht1 => ?_, fun t ht2 htN => ?_⟩
  · unfold p3PolyQ; rw [eval_comp]; exact bernsteinTailQ_mem_unit r (hqstar_unit t ht0 htN).1 (hqstar_unit t ht0 htN).2
  · have htN : t ≤ (N : ℚ) := ht1.trans (by exact_mod_cast (by omega : 1 ≤ N)); obtain ⟨_, hu1⟩ := hqstar_unit t ht0 htN
    have hu_lo : 3 / 50 ≤ (qStarPolyQ N).eval t := by
      rw [hqstar_eval t]; have h1_le : (1 : ℚ) ≤ 1 + 1 / (N : ℚ) := (by linarith [show (0 : ℚ) ≤ 1 / N by positivity])
      have hdiv : (1 : ℚ) / (N : ℚ) ≤ (2 - t) / (N : ℚ) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hmon := chebQ_mono_on_Ici_one m (y := 1 + (2 - t) / (N : ℚ)) h1_le (by linarith)
      have hg := chebQ_growth (δ := 1 / (N : ℚ)) (by positivity) m
      have h1 : (1 : ℚ) ≤ (m : ℚ) ^ 2 * (1 / (N : ℚ)) := by
        rw [mul_one_div, one_le_div (by positivity)]; exact_mod_cast le_sq_ceilSqrt N
      linarith
    unfold p3PolyQ
    rw [eval_comp, abs_of_nonpos (by linarith [(bernsteinTailQ_mem_unit r (by linarith) hu1).2]), neg_sub]
    exact bernsteinTailQ_lower_mgf r hu_lo hu1
  · obtain ⟨hu0, _⟩ := hqstar_unit t (by linarith) htN
    have hu_hi : (qStarPolyQ N).eval t ≤ 2 / 50 := by
      rw [hqstar_eval t]; have hlo : -1 ≤ (2 - t) / (N : ℚ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hhi : (2 - t) / (N : ℚ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have hcheb_le1 :=
        (abs_le.mp (abs_chebQ_le_one m (y := 1 + (2 - t) / (N : ℚ)) (abs_le.mpr ⟨by linarith, by linarith⟩))).2
      linarith
    unfold p3PolyQ; rw [eval_comp, abs_of_nonneg (bernsteinTailQ_mem_unit r hu0 (by linarith)).1]
    exact bernsteinTailQ_upper_mgf r hu0 hu_hi
/-- Precision bit-depth `L(ε) = ⌊log₂ ⌈1/ε⌉⌋ + 3` ensuring `2^{-L(ε)} ≤ ε / 4` for `ε > 0`. -/
def pp22EpsBits (ε : ℚ) : ℕ := Nat.log 2 (Nat.ceil (1 / ε)) + 3
private theorem two_pow_neg_pp22EpsBits_le {ε : ℚ} (hε : 0 < ε) : (1 / 2 : ℚ) ^ (pp22EpsBits ε) ≤ ε / 4 := by
  let M : ℕ := Nat.ceil (1 / ε)
  have hpow : 1 / ε ≤ (2 : ℚ) ^ (Nat.log 2 M + 1) :=
    (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide) M).le)
  have hrec : (1 / 2 : ℚ) ^ (Nat.log 2 M + 1) ≤ ε := by
    rw [one_div_pow]; exact (one_div_le hε (by positivity)).mp (by simpa [one_div_one_div] using hpow)
  unfold pp22EpsBits; rw [show Nat.log 2 M + 3 = (Nat.log 2 M + 1) + 2 by omega, pow_add]
  exact (mul_le_mul_of_nonneg_right hrec (by norm_num)).trans_eq (by ring)
/-- Taylor degree parameter `D(d, ε) = 40 d + 6 · pp22EpsBits ε`. -/
def pp22TaylorDeg (d : ℕ) (ε : ℚ) : ℕ := 40 * d + 6 * pp22EpsBits ε
/-- Bernstein block parameter `r(d, ε) = 70 · (pp22TaylorDeg d ε + d + pp22EpsBits ε)`. -/
def pp22BernsteinBlocks (d : ℕ) (ε : ℚ) : ℕ := 70 * (pp22TaylorDeg d ε + d + pp22EpsBits ε)
/-- Explicit rational interval-decay polynomial `P_{N, d, ε}(t) ∈ ℚ[X]` (`PP22` Theorem 3 / Sherstov Theorem 3.7): `1`
  when `N < 2`, and `p₁(t)^d · p₂(p₁(t)) · p₃(t)` when `N ≥ 2`. -/
def pp22IntervalPolyQ (N d : ℕ) (ε : ℚ) : ℚ[X] := if N < 2 then 1
  else (p1PolyQ N) ^ d * (p2Q d (pp22TaylorDeg d ε)).comp (p1PolyQ N) * p3PolyQ N (pp22BernsteinBlocks d ε)
/-- **`PP22` Theorem 3 & Inlined Sherstov '18 Theorem 3.7 (`pp22_thm_3_rational_interval_approx`):** For every `N, d :
  ℕ` and rational `0 < ε < 1/2`, `P = pp22IntervalPolyQ N d ε` satisfies `|P(t) - 1| ≤ ε` on `[0, 1]`, `|P(t)| ≤ 1` on
  `[1, 2]`, `|P(t)| ≤ ε / t^d` on `[2, N]`, degree `≤ (d + D) ⌊√(2N)⌋ + 20 r ⌈√N⌉ = O((d + log(1/ε)) √N)`, and `L₁`
  weight `≤ 2^{7(d + D) s + 120 r ⌈√N⌉} = 2^{O((d + log(1/ε)) √N)}`. -/
theorem pp22_thm_3_rational_interval_approx (N d : ℕ) {ε : ℚ} (hε0 : 0 < ε) (_hε_half : ε < 1 / 2) :
    let P := pp22IntervalPolyQ N d ε; let D := pp22TaylorDeg d ε; let r := pp22BernsteinBlocks d ε
    (∀ t : ℚ, 0 ≤ t → t ≤ 1 → |P.eval t - 1| ≤ ε) ∧ (∀ t : ℚ, 1 ≤ t → t ≤ 2 → |P.eval t| ≤ 1) ∧
    (∀ t : ℚ, 2 ≤ t → t ≤ (N : ℚ) → |P.eval t| ≤ ε / t ^ d) ∧
    P.natDegree ≤ (d + D) * Nat.sqrt (2 * N) + 20 * r * ceilSqrt N ∧
    polyWeightQ P ≤ (2 : ℚ) ^ (7 * (d + D) * p1ChebDeg N + 120 * r * ceilSqrt N) := by
  dsimp only; by_cases hN2 : N < 2
  · refine ⟨fun _ _ _ => by simp [pp22IntervalPolyQ, hN2, hε0.le],
      fun _ _ _ => by simp [pp22IntervalPolyQ, hN2], fun t ht2 htN => ?_, by simp [pp22IntervalPolyQ, hN2],
      by simp only [pp22IntervalPolyQ, hN2, ↓reduceIte, polyWeightQ_one]; exact one_le_pow₀ (by norm_num)⟩
    have hN1 : (N : ℚ) ≤ 1 := (by exact_mod_cast (by omega : N ≤ 1)); linarith
  · have hN : 2 ≤ N := (by omega); have hN1 : 1 ≤ N := (by omega); set D := pp22TaylorDeg d ε
    set r := pp22BernsteinBlocks d ε; set L := pp22EpsBits ε; have hD_eq : 40 * d + 6 * L = D := rfl
    have hP_def : pp22IntervalPolyQ N d ε = (p1PolyQ N) ^ d * (p2Q d D).comp (p1PolyQ N) * p3PolyQ N r := by
      simp [pp22IntervalPolyQ, hN2, D, r]
    have h2L : (1 / 2 : ℚ) ^ L ≤ ε / 4 := two_pow_neg_pp22EpsBits_le hε0
    have h89_decay : (8 / 9 : ℚ) ^ (6 * L) ≤ ε / 4 :=
      (pow_mul (8 / 9 : ℚ) 6 L).le.trans ((pow_le_pow_left₀ (by positivity) (by norm_num) L).trans h2L)
    have h99_decay : (99 / 100 : ℚ) ^ r ≤ (ε / 4) * (1 / 2 : ℚ) ^ (D + d) := by
      rw [show r = 70 * (D + d + L) from rfl, pow_mul]
      exact ((pow_le_pow_left₀ (by positivity) (by norm_num : (99 / 100 : ℚ) ^ 70 ≤ 1 / 2) _).trans_eq
        (by rw [pow_add]; ring)).trans (mul_le_mul_of_nonneg_right h2L (by positivity))
    have h99_eps4 : (99 / 100 : ℚ) ^ r ≤ ε / 4 :=
      h99_decay.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
    obtain ⟨hp3_unit, hp3_pass, hp3_stop⟩ := sherstov18_lemma_3_6 hN r
    have hA_on_02 : ∀ t : ℚ, 0 ≤ t → t ≤ 2 → let A := ((p1PolyQ N).eval t) ^ d * ((p2Q d D).eval ((p1PolyQ N).eval t))
        0 ≤ A ∧ A ≤ 1 ∧ 1 - ε / 4 ≤ A := fun t ht0 ht2 => by
      obtain ⟨hp1_lo, hp1_hi⟩ := p1PolyQ_bounds hN1 ht0 (ht2.trans (by exact_mod_cast hN))
      have hu_lo : 2 / 9 ≤ (p1PolyQ N).eval t :=
        (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)).trans hp1_lo
      have hu_hi : (p1PolyQ N).eval t ≤ 1 := hp1_hi.trans ((div_le_one (by linarith)).mpr (by linarith))
      obtain ⟨hdec0, hdec1⟩ := p2Q_decay_on_two_ninths_one d (6 * L) hu_lo hu_hi; rw [hD_eq] at hdec0 hdec1
      have hdec_eps := hdec1.trans h89_decay; exact ⟨by linarith, by linarith, by linarith⟩
    refine ⟨fun t ht0 ht1 => ?_, fun t ht1 ht2 => ?_, fun t ht2 htN => ?_, ?_, ?_⟩
    · obtain ⟨_, hA_hi, hA_lo⟩ := hA_on_02 t ht0 (ht1.trans (by norm_num))
      obtain ⟨hB0, hB1⟩ := hp3_unit t ht0 (ht1.trans (by exact_mod_cast hN1))
      have hB_lo : 1 - ε / 4 ≤ (p3PolyQ N r).eval t := by linarith [(abs_le.mp ((hp3_pass t ht0 ht1).trans h99_eps4)).1]
      rw [hP_def]; simp only [eval_mul, eval_pow, eval_comp]; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · obtain ⟨hA_nn, hA_hi, _⟩ := hA_on_02 t (by linarith) ht2
      obtain ⟨hB0, hB1⟩ := hp3_unit t (by linarith) (ht2.trans (by exact_mod_cast hN)); rw [hP_def]
      simp only [eval_mul, eval_pow, eval_comp]; rw [abs_of_nonneg (mul_nonneg hA_nn hB0)]; nlinarith
    · have ht_pos : 0 < t := (by linarith); obtain ⟨hp1_lo, hp1_hi⟩ := p1PolyQ_bounds hN1 (by linarith) htN
      have hu0 : 0 ≤ (p1PolyQ N).eval t := (by linarith [show (0 : ℚ) < 2 / (3 * (t + 1)) by positivity])
      have hu_inv : (p1PolyQ N).eval t ≤ 1 / t := hp1_hi.trans (one_div_le_one_div_of_le ht_pos (by linarith))
      have hu2 : (p1PolyQ N).eval t ≤ 2 :=
        hu_inv.trans ((one_div_le_one_div_of_le (by norm_num) ht2).trans (by norm_num))
      have hp2_bnd : |(p2Q d D).eval ((p1PolyQ N).eval t)| ≤ (2 : ℚ) ^ (D + d) := by
        by_cases hd0 : d = 0
        · subst hd0; simpa [p2Q, p2Z] using (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2) (n := D))
        · exact ((sherstov18_lemma_3_5 (Nat.pos_of_ne_zero hd0) D).1 _ hu0 hu2).trans
            (by exact_mod_cast Nat.choose_le_two_pow (D + d) d)
      have htp1 : |((p1PolyQ N).eval t) ^ d| ≤ 1 / t ^ d := by
        rw [abs_of_nonneg (pow_nonneg hu0 d), ← one_div_pow]; exact pow_le_pow_left₀ hu0 hu_inv d
      have hp3_bnd : |(p3PolyQ N r).eval t| ≤ (ε / 4) * (1 / 2 : ℚ) ^ (D + d) :=
        ((hp3_stop t ht2 htN).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) r)).trans h99_decay
      rw [hP_def]; simp only [eval_mul, eval_pow, eval_comp, abs_mul]
      refine (mul_le_mul (mul_le_mul htp1 hp2_bnd (abs_nonneg _) (by positivity))
        hp3_bnd (abs_nonneg _) (by positivity)).trans ?_
      rw [show ((1 / t ^ d) * (2 : ℚ) ^ (D + d)) * ((ε / 4) * (1 / 2 : ℚ) ^ (D + d)) =
        (ε / 4) / t ^ d * (((2 : ℚ) * (1 / 2 : ℚ)) ^ (D + d)) by rw [mul_pow]; ring]
      norm_num; exact div_le_div_of_nonneg_right (by linarith) (pow_pos ht_pos d).le
    · rw [hP_def]; refine natDegree_mul_le.trans (Nat.add_le_add ?_ (p3PolyQ_natDegree_le N r))
      refine natDegree_mul_le.trans ?_
      have h1 := natDegree_pow_le.trans (Nat.mul_le_mul_left d (p1PolyQ_natDegree_le N))
      have h2 := natDegree_comp_le.trans (Nat.mul_le_mul (p2Q_natDegree_le d D) (p1PolyQ_natDegree_le N))
      exact (Nat.add_le_add h1 h2).trans_eq (Nat.add_mul d D _).symm
    · rw [hP_def]; let s := p1ChebDeg N; have hs1 : 1 ≤ s := Nat.succ_pos _; set P1 := p1PolyQ N
      set P2 := (p2Q d D).comp P1; set P3 := p3PolyQ N r
      have hw1 : polyWeightQ (P1 ^ d) ≤ (2 : ℚ) ^ (5 * d * s) := (le_trans (polyWeightQ_pow_le P1 d)
          (pow_le_pow_left₀ (polyWeightQ_nonneg P1) (polyWeightQ_p1PolyQ_le hN1) d)).trans_eq
          (by rw [← pow_mul]; congr 1; ring)
      have hw2 : polyWeightQ P2 ≤ (2 : ℚ) ^ (2 * D + d + 5 * D * s) :=
        (polyWeightQ_comp_le (p2Q_natDegree_le d D) (one_le_pow₀ (by norm_num))
          (polyWeightQ_p1PolyQ_le hN1)).trans ((mul_le_mul (polyWeightQ_p2Q_le d D)
            (le_of_eq (by rw [← pow_mul]; congr 1; ring)) (by positivity) (by positivity)).trans_eq
              (pow_add _ _ _).symm)
      have hw12 : polyWeightQ (P1 ^ d * P2) ≤ (2 : ℚ) ^ (5 * d * s) * (2 : ℚ) ^ (2 * D + d + 5 * D * s) :=
        le_trans (polyWeightQ_mul_le (P1 ^ d) P2) (mul_le_mul hw1 hw2 (polyWeightQ_nonneg P2) (by positivity))
      have hw123 : polyWeightQ (P1 ^ d * P2 * P3) ≤
          ((2 : ℚ) ^ (5 * d * s) * (2 : ℚ) ^ (2 * D + d + 5 * D * s)) * (2 : ℚ) ^ (120 * r * ceilSqrt N) :=
        le_trans (polyWeightQ_mul_le (P1 ^ d * P2) P3)
          (mul_le_mul hw12 (polyWeightQ_p3PolyQ_le hN r) (polyWeightQ_nonneg P3) (by positivity))
      refine le_trans hw123 ?_; rw [← pow_add, ← pow_add]; refine pow_le_pow_right₀ (by norm_num) ?_
      have hDs : D ≤ D * s := Nat.le_mul_of_pos_right D hs1; have hds : d ≤ d * s := Nat.le_mul_of_pos_right d hs1
      have hexp : 7 * (d + D) * s = 5 * (d * s) + d * s + d * s + 5 * (D * s) + D * s + D * s := (by ring)
      change 5 * d * s + (2 * D + d + 5 * D * s) + 120 * r * ceilSqrt N ≤ 7 * (d + D) * s + 120 * r * ceilSqrt N
      rw [show 5 * d * s = 5 * (d * s) by ring, show 5 * D * s = 5 * (D * s) by ring, hexp]; omega

end

end PNP.PP22RationalIntervalApproxCore
