/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Newman's Rational Approximation of `sign` and the Beigel–Reingold–Spielman Sign Combiner

This module contains the purely arithmetic half of the theorem of Beigel, Reingold, and
Spielman that `PP` is closed under intersection (R. Beigel, N. Reingold, D. Spielman, *PP is
closed under intersection*, J. Comput. System Sci. 50(2):191–202, 1995,
doi:10.1006/jcss.1995.1017; preliminary version in STOC 1991, pp. 1–9). The counting half lives
in `PNP.BRSPPIntersectionClosureCore`.

1. **Newman's product (`Section 1`).** For `t d : ℕ` and `y` in any commutative ring,
   `newmanP t d y = ∏_{k < d} (y + 2^k)^t`. This is D. J. Newman's 1964 product with ratio
   `α = 2`, raised to the power `t` to drive the error down. The odd and even parts
   `brsA = p(y) - p(-y)` and `brsB = p(y) + p(-y)` define the rational function
   `R(y) = brsA y / brsB y`, which is odd in `y`.
2. **The ratio bound (`Section 2`).** For every real `x` with `1 ≤ x < 2^d`,
   `3^t · |p(-x)| ≤ p(x)` (`newman_ratio`). The proof is elementary: every factor satisfies
   `|2^k - x| ≤ 2^k + x`, and the factor with `2^j ≤ x < 2^{j+1}` satisfies the sharper
   `3 · |2^j - x| ≤ 2^j + x`. Consequently the denominator `brsB` is positive and
   `(3^t - 1) · |R(x) - sign x| ≤ 2` on `1 ≤ |x| < 2^d` (`brs_err_bound`). Scaling by `2^d`
   turns this into Newman's statement on `[δ, 1]` with `δ = 2^{-d}`: degree `d · t` buys error
   `2 / (3^t - 1)`, so degree `O(log (1/δ) · log (1/ε))` buys error `ε`.
3. **The sign combiner (`Section 3`).** Let `y : ι → ℤ` be nonzero with `|y i| < 2^d`, let
   `w : ι → ℤ` and `θ : ℤ` be weights with `θ ≠ ∑ w i · sign (y i)`, and let
   `2 ∑ |w i| + 1 < 3^t`. Then the integer
   `brsH t d w θ y = ∑ i, w i · brsA (y i) · ∏_{j ≠ i} brsB (y j) - θ · ∏_j brsB (y j)`
   is nonzero, and it is positive exactly when `θ < ∑ w i · sign (y i)` (`brsH_pos_iff`). This
   is the denominator-clearing step of Beigel–Reingold–Spielman: `brsH` equals
   `(∑ w i · R (y i) - θ) · ∏_j brsB (y j)`, the second factor is positive, and the first is
   within `1` of the nonzero integer `∑ w i · sign (y i) - θ`.
4. **Explicit integer polynomials (`Section 4`).** `newmanPoly t d : ℤ[X]` together with the
   numerator `brsNum` and denominator `brsDen` realize `R` as a quotient of two integer
   polynomials of degree at most `d · t`. The denominator is positive at every nonzero integer
   of absolute value below `2^d`.
5. **Polynomials versus rational functions (`Section 5`).** A real polynomial that equals
   `sign` at the points `±1, …, ±M` has degree at least `M` (`exact_sign_interp_degree_ge`).
   More sharply, if a real polynomial approximates `sign` with error `ε` at the odd integers
   of `[-(2m - 1), 2m - 1]` and has degree below `2m - 1`, then `1 ≤ 2 (m - 1) ε`
   (`poly_sign_approx_lower`). The proof uses the vanishing of the `(2m - 1)`-st finite
   difference, a partial alternating binomial sum, and the bound
   `4^n ≤ 2n · C(2n, n)`. The rational function achieves error `1 / (2m)` with degree
   `O(log m · log m)` (`rational_vs_polynomial_sign_separation`).

## Attribution and Prior Art

The product construction is from D. J. Newman, *Rational approximation to `|x|`*, Michigan
Math. J. 11 (1964) 11–14. Beigel, Reingold, and Spielman adapted it to integers and introduced
the denominator-clearing argument. The finite-difference lower bound is the classical
discrete argument behind the Ehlich–Zeller and Paturi bounds; here only its simplest instance
is used. All results use only Lean's standard axioms (`[propext, Classical.choice,
Quot.sound]`).
-/

namespace PNP.BRSNewmanRationalSignCore

open Finset

/-! ## Section 1: Newman's Product and the Odd/Even Parts -/

section Generic

variable {R : Type*} [CommRing R]

/-- Newman's product `p(y) = ∏_{k < d} (y + 2^k)^t`. -/
def newmanP (t d : ℕ) (y : R) : R :=
  ∏ k ∈ range d, (y + 2 ^ k) ^ t

/-- Odd part `p(y) - p(-y)`, the numerator of the sign approximant. -/
def brsA (t d : ℕ) (y : R) : R :=
  newmanP t d y - newmanP t d (-y)

/-- Even part `p(y) + p(-y)`, the denominator of the sign approximant. -/
def brsB (t d : ℕ) (y : R) : R :=
  newmanP t d y + newmanP t d (-y)

/-- The Beigel–Reingold–Spielman combiner: the threshold expression
`∑ w i · R (y i) - θ` multiplied by the common denominator `∏_j brsB (y j)`. The `i`-th
summand replaces the `i`-th denominator by the `i`-th numerator. -/
def brsH {ι : Type*} [Fintype ι] [DecidableEq ι] (t d : ℕ) (w : ι → ℤ) (θ : ℤ)
    (y : ι → R) : R :=
  ∑ i, (w i : R) * ∏ j, (if j = i then brsA t d (y j) else brsB t d (y j)) -
    (θ : R) * ∏ j, brsB t d (y j)

/-- `newmanP` with no factors is `1`. -/
@[simp] theorem newmanP_zero_d (t : ℕ) (y : R) : newmanP t 0 y = 1 := by
  simp [newmanP]

/-- Peeling off the last factor of `newmanP`. -/
theorem newmanP_succ (t d : ℕ) (y : R) :
    newmanP t (d + 1) y = newmanP t d y * (y + 2 ^ d) ^ t := by
  simp [newmanP, prod_range_succ]

/-- The odd part is odd. -/
theorem brsA_neg (t d : ℕ) (y : R) : brsA t d (-y) = -brsA t d y := by
  simp [brsA]

/-- The even part is even. -/
theorem brsB_neg (t d : ℕ) (y : R) : brsB t d (-y) = brsB t d y := by
  simp [brsB, add_comm]

/-- Ring homomorphisms commute with `newmanP`. -/
theorem map_newmanP {S : Type*} [CommRing S] (f : R →+* S) (t d : ℕ) (y : R) :
    f (newmanP t d y) = newmanP t d (f y) := by
  unfold newmanP
  rw [map_prod]
  refine prod_congr rfl fun k _ => ?_
  rw [map_pow, map_add, map_pow, map_ofNat]

/-- Ring homomorphisms commute with `brsA`. -/
theorem map_brsA {S : Type*} [CommRing S] (f : R →+* S) (t d : ℕ) (y : R) :
    f (brsA t d y) = brsA t d (f y) := by
  simp [brsA, map_newmanP]

/-- Ring homomorphisms commute with `brsB`. -/
theorem map_brsB {S : Type*} [CommRing S] (f : R →+* S) (t d : ℕ) (y : R) :
    f (brsB t d y) = brsB t d (f y) := by
  simp [brsB, map_newmanP]

/-- Ring homomorphisms commute with the combiner `brsH`. -/
theorem map_brsH {S : Type*} [CommRing S] (f : R →+* S) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (t d : ℕ) (w : ι → ℤ) (θ : ℤ) (y : ι → R) :
    f (brsH t d w θ y) = brsH t d w θ (fun i => f (y i)) := by
  simp only [brsH, map_sub, map_sum, map_mul, map_prod, map_intCast, map_brsB]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  congr 1
  refine prod_congr rfl fun j _ => ?_
  split_ifs <;> simp [map_brsA, map_brsB]

/-- Over a field, the combiner factors as `(∑ w i · A_i / B_i - θ) · ∏_j B_j` whenever no
denominator vanishes. -/
theorem brsH_eq_mul {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t d : ℕ) (w : ι → ℤ) (θ : ℤ) (y : ι → F) (hB : ∀ i, brsB t d (y i) ≠ 0) :
    brsH t d w θ y =
      (∑ i, (w i : F) * (brsA t d (y i) / brsB t d (y i)) - θ) * ∏ j, brsB t d (y j) := by
  have key : ∀ i, ∏ j, (if j = i then brsA t d (y j) else brsB t d (y j)) =
      brsA t d (y i) / brsB t d (y i) * ∏ j, brsB t d (y j) := by
    intro i
    have h1 : ∀ j, (if j = i then brsA t d (y j) else brsB t d (y j)) =
        (if j = i then brsA t d (y j) / brsB t d (y j) else 1) * brsB t d (y j) := by
      intro j
      split_ifs
      · rw [div_mul_cancel₀ _ (hB j)]
      · rw [one_mul]
    rw [prod_congr rfl fun j _ => h1 j, prod_mul_distrib, prod_ite_eq' univ i]
    simp
  simp only [brsH, key, sub_mul, sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  ring

end Generic

/-! ## Section 2: Newman's Ratio Bound -/

/-- Every factor of `p(-x)` is dominated by the matching factor of `p(x)` when `x ≥ 0`. -/
theorem factor_abs_le (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : |-x + 2 ^ k| ≤ x + 2 ^ k := by
  rw [abs_le]
  constructor <;> nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]

/-- The factor nearest to `x` is three times smaller: if `2^j ≤ x ≤ 2^{j+1}` then
`3 · |2^j - x| ≤ 2^j + x`. -/
theorem factor_three_mul_abs_le (x : ℝ) (j : ℕ) (h1 : 2 ^ j ≤ x) (h2 : x ≤ 2 ^ (j + 1)) :
    3 * |-x + 2 ^ j| ≤ x + 2 ^ j := by
  rw [abs_of_nonpos (by linarith), pow_succ] at *
  linarith

/-- `p(x) > 0` whenever `x ≥ 0`. -/
theorem newmanP_pos (t d : ℕ) (x : ℝ) (hx : 0 ≤ x) : 0 < newmanP t d x := by
  unfold newmanP
  exact prod_pos fun k _ => pow_pos (by positivity) t

/-- The dyadic scale of a real `x ≥ 1`: some `j` with `2^j ≤ x < 2^{j+1}`. -/
theorem exists_dyadic_scale (x : ℝ) (hx : 1 ≤ x) : ∃ j : ℕ, 2 ^ j ≤ x ∧ x < 2 ^ (j + 1) :=
  exists_nat_pow_near hx (by norm_num)

/-- **Newman's ratio bound.** For every real `x` with `1 ≤ x < 2^d`,
`3^t · |p(-x)| ≤ p(x)`. -/
theorem newman_ratio (t d : ℕ) (x : ℝ) (h1 : 1 ≤ x) (h2 : x < 2 ^ d) :
    3 ^ t * |newmanP t d (-x)| ≤ newmanP t d x := by
  obtain ⟨j, hj1, hj2⟩ := exists_dyadic_scale x h1
  have hjd : j < d := by
    have : (2 : ℝ) ^ j < 2 ^ d := lt_of_le_of_lt hj1 h2
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
  have hjmem : j ∈ range d := mem_range.2 hjd
  have hx0 : 0 ≤ x := by linarith
  unfold newmanP
  rw [abs_prod, ← mul_prod_erase _ _ hjmem, ← mul_prod_erase _ _ hjmem, ← mul_assoc]
  apply mul_le_mul
  · rw [abs_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (factor_three_mul_abs_le x j hj1 hj2.le) t
  · refine prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (factor_abs_le x hx0 k) t
  · exact prod_nonneg fun k _ => abs_nonneg _
  · exact pow_nonneg (by positivity) t

/-- On `1 ≤ x < 2^d` with `t ≥ 1`: the denominator `brsB` is positive and
`(3^t - 1) · |brsA x - brsB x| ≤ 2 · brsB x`, i.e. `|R(x) - 1| ≤ 2 / (3^t - 1)`. -/
theorem brs_err_pos_side (t d : ℕ) (ht : 1 ≤ t) (x : ℝ) (h1 : 1 ≤ x) (h2 : x < 2 ^ d) :
    0 < brsB t d x ∧ (3 ^ t - 1) * |brsA t d x - brsB t d x| ≤ 2 * brsB t d x := by
  have hr := newman_ratio t d x h1 h2
  have ha := newmanP_pos t d x (by linarith)
  have hK : (3 : ℝ) ≤ 3 ^ t := by
    calc (3 : ℝ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ t := pow_le_pow_right₀ (by norm_num) ht
  set a := newmanP t d x
  set b := newmanP t d (-x)
  set K : ℝ := 3 ^ t
  have hb := neg_abs_le b
  have hu := abs_nonneg b
  have hAB : brsA t d x - brsB t d x = -2 * b := by simp only [brsA, brsB]; ring
  have hB : brsB t d x = a + b := rfl
  have hBpos : 0 < a + b := by nlinarith
  refine ⟨hB ▸ hBpos, ?_⟩
  rw [hAB, hB, abs_mul, abs_neg, abs_two]
  nlinarith

/-- The sign error in the integer form used by the combiner: for every nonzero integer `y`
with `|y| < 2^d` and `t ≥ 1`, `brsB y > 0` and
`(3^t - 1) · |brsA y - sign y · brsB y| ≤ 2 · brsB y` (computed in `ℝ`). -/
theorem brs_err_bound (t d : ℕ) (ht : 1 ≤ t) (y : ℤ) (hy : y ≠ 0) (hyd : |y| < 2 ^ d) :
    0 < brsB t d (y : ℝ) ∧
      (3 ^ t - 1) * |brsA t d (y : ℝ) - (Int.sign y : ℝ) * brsB t d (y : ℝ)| ≤
        2 * brsB t d (y : ℝ) := by
  have hyd' : |(y : ℝ)| < 2 ^ d := by exact_mod_cast hyd
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · have h1 : (1 : ℝ) ≤ -(y : ℝ) := by
      have : y ≤ -1 := by omega
      have : (y : ℝ) ≤ -1 := by exact_mod_cast this
      linarith
    have h2 : -(y : ℝ) < 2 ^ d := by
      rw [abs_of_neg (by exact_mod_cast hneg)] at hyd'; exact hyd'
    obtain ⟨hB, hE⟩ := brs_err_pos_side t d ht (-(y : ℝ)) h1 h2
    rw [brsB_neg] at hB hE
    rw [brsA_neg] at hE
    refine ⟨hB, ?_⟩
    rw [Int.sign_eq_neg_one_of_neg hneg]
    have : |brsA t d (y : ℝ) - ((-1 : ℤ) : ℝ) * brsB t d (y : ℝ)| =
        |-brsA t d (y : ℝ) - brsB t d (y : ℝ)| := by
      rw [← abs_neg]; congr 1; push_cast; ring
    rw [this]; exact hE
  · have h1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hpos
    have h2 : (y : ℝ) < 2 ^ d := by
      rw [abs_of_pos (by exact_mod_cast hpos)] at hyd'; exact hyd'
    obtain ⟨hB, hE⟩ := brs_err_pos_side t d ht (y : ℝ) h1 h2
    refine ⟨hB, ?_⟩
    rw [Int.sign_eq_one_of_pos hpos]
    simpa using hE


/-! ## Section 3: The Beigel–Reingold–Spielman Sign Combiner -/

/-- **The sign combiner.** Let `y : ι → ℤ` be nonzero with `|y i| < 2^d`, and let the weights
satisfy `2 ∑ |w i| + 1 < 3^t` and the nondegeneracy condition `∑ w i · sign (y i) ≠ θ`. Then
the integer `brsH t d w θ y` is nonzero and is positive exactly when
`θ < ∑ w i · sign (y i)`. -/
theorem brsH_sign {ι : Type*} [Fintype ι] [DecidableEq ι] (t d : ℕ) (w : ι → ℤ) (θ : ℤ)
    (y : ι → ℤ) (hy0 : ∀ i, y i ≠ 0) (hyd : ∀ i, |y i| < 2 ^ d)
    (ht : 2 * ∑ i, |w i| + 1 < 3 ^ t) (hT : ∑ i, w i * Int.sign (y i) ≠ θ) :
    (0 < brsH t d w θ y ↔ θ < ∑ i, w i * Int.sign (y i)) ∧ brsH t d w θ y ≠ 0 := by
  have hW : 0 ≤ ∑ i, |w i| := sum_nonneg fun i _ => abs_nonneg _
  have ht1 : 1 ≤ t := by
    by_contra h
    have h0 : t = 0 := by omega
    rw [h0, pow_zero] at ht
    omega
  have hKW : 2 * (∑ i, |(w i : ℝ)|) < (3 : ℝ) ^ t - 1 := by
    have h : ((2 * ∑ i, |w i| + 1 : ℤ) : ℝ) < ((3 ^ t : ℤ) : ℝ) := by exact_mod_cast ht
    push_cast at h
    linarith
  have hWr : 0 ≤ ∑ i, |(w i : ℝ)| := sum_nonneg fun i _ => abs_nonneg _
  have hK1 : (0 : ℝ) < 3 ^ t - 1 := by linarith
  have hBpos : ∀ i, 0 < brsB t d ((y i : ℤ) : ℝ) := fun i =>
    (brs_err_bound t d ht1 (y i) (hy0 i) (hyd i)).1
  have hErr : ∀ i, ((3 : ℝ) ^ t - 1) *
      |brsA t d ((y i : ℤ) : ℝ) / brsB t d ((y i : ℤ) : ℝ) - (Int.sign (y i) : ℝ)| ≤ 2 := by
    intro i
    obtain ⟨hB, hE⟩ := brs_err_bound t d ht1 (y i) (hy0 i) (hyd i)
    have hrw : brsA t d ((y i : ℤ) : ℝ) / brsB t d ((y i : ℤ) : ℝ) - (Int.sign (y i) : ℝ) =
        (brsA t d ((y i : ℤ) : ℝ) - (Int.sign (y i) : ℝ) * brsB t d ((y i : ℤ) : ℝ)) /
          brsB t d ((y i : ℤ) : ℝ) := by
      field_simp
    rw [hrw, abs_div, abs_of_pos hB, ← mul_div_assoc, div_le_iff₀ hB]
    exact hE
  have hcast : ((brsH t d w θ y : ℤ) : ℝ) = brsH t d w θ (fun i => ((y i : ℤ) : ℝ)) := by
    have h := map_brsH (Int.castRingHom ℝ) t d w θ y
    simpa using h
  rw [brsH_eq_mul _ _ _ _ _ (fun i => (hBpos i).ne')] at hcast
  set S : ℝ := ∑ i, (w i : ℝ) * (brsA t d ((y i : ℤ) : ℝ) / brsB t d ((y i : ℤ) : ℝ)) - θ
    with hSdef
  set P : ℝ := ∏ j, brsB t d ((y j : ℤ) : ℝ) with hPdef
  have hP : 0 < P := prod_pos fun j _ => hBpos j
  set T : ℤ := ∑ i, w i * Int.sign (y i) - θ with hTdef
  have hST : |S - T| < 1 := by
    have hdiff : S - (T : ℝ) = ∑ i, (w i : ℝ) *
        (brsA t d ((y i : ℤ) : ℝ) / brsB t d ((y i : ℤ) : ℝ) - (Int.sign (y i) : ℝ)) := by
      rw [hSdef, hTdef]
      push_cast
      simp only [mul_sub, sum_sub_distrib]
      ring
    have h1 : |S - T| ≤ ∑ i, |(w i : ℝ)| *
        |brsA t d ((y i : ℤ) : ℝ) / brsB t d ((y i : ℤ) : ℝ) - (Int.sign (y i) : ℝ)| := by
      rw [hdiff]
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      simp [abs_mul]
    have h2 : ((3 : ℝ) ^ t - 1) * ∑ i, |(w i : ℝ)| *
        |brsA t d ((y i : ℤ) : ℝ) / brsB t d ((y i : ℤ) : ℝ) - (Int.sign (y i) : ℝ)| ≤
          2 * ∑ i, |(w i : ℝ)| := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun i _ => ?_
      have := hErr i
      have hw := abs_nonneg (w i : ℝ)
      nlinarith
    by_contra hc
    push Not at hc
    nlinarith
  have hpos : 1 ≤ T → 0 < ((brsH t d w θ y : ℤ) : ℝ) := by
    intro h
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast h
    have hS : 0 < S := by linarith [(abs_lt.1 hST).1]
    rw [hcast]
    exact mul_pos hS hP
  have hneg : T ≤ -1 → ((brsH t d w θ y : ℤ) : ℝ) < 0 := by
    intro h
    have hT1 : (T : ℝ) ≤ -1 := by exact_mod_cast h
    have hS : S < 0 := by linarith [(abs_lt.1 hST).2]
    rw [hcast]
    exact mul_neg_of_neg_of_pos hS hP
  have hTne : T ≠ 0 := by
    intro h
    apply hT
    rw [hTdef] at h
    linarith
  refine ⟨⟨fun hH => ?_, fun hlt => ?_⟩, fun h0 => ?_⟩
  · by_contra hle
    have hT' : T ≤ -1 := by
      rcases lt_trichotomy T 0 with h | h | h
      · omega
      · exact absurd h hTne
      · exfalso; apply hle; rw [hTdef] at h; linarith
    have := hneg hT'
    have : (0 : ℝ) < ((brsH t d w θ y : ℤ) : ℝ) := by exact_mod_cast hH
    linarith
  · have hT' : 1 ≤ T := by rw [hTdef]; linarith
    exact_mod_cast hpos hT'
  · rcases lt_trichotomy T 0 with h | h | h
    · have := hneg (by omega)
      rw [h0] at this
      simp at this
    · exact hTne h
    · have := hpos (by omega)
      rw [h0] at this
      simp at this

/-- The combiner for `AND` of two nonzero integers: with `t = 2` and weights `w = (1, 1)`,
`θ = 1`, the integer `brsH` is positive exactly when both inputs are positive. -/
theorem brsH_and_two (d : ℕ) (y : Fin 2 → ℤ) (hy0 : ∀ i, y i ≠ 0) (hyd : ∀ i, |y i| < 2 ^ d) :
    (0 < brsH 2 d (fun _ => 1) 1 y ↔ 0 < y 0 ∧ 0 < y 1) ∧ brsH 2 d (fun _ => 1) 1 y ≠ 0 := by
  have hs : ∀ i, Int.sign (y i) = 1 ∨ Int.sign (y i) = -1 := by
    intro i
    rcases lt_or_gt_of_ne (hy0 i) with h | h
    · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
    · exact Or.inl (Int.sign_eq_one_of_pos h)
  have hT : ∑ i, (fun _ => (1 : ℤ)) i * Int.sign (y i) ≠ 1 := by
    simp only [Fin.sum_univ_two, one_mul]
    rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;> rw [h0, h1] <;> decide
  obtain ⟨hiff, hne⟩ := brsH_sign 2 d (fun _ => 1) 1 y hy0 hyd (by simp) hT
  refine ⟨?_, hne⟩
  rw [hiff]
  simp only [Fin.sum_univ_two, one_mul]
  rcases lt_or_gt_of_ne (hy0 0) with a | a <;> rcases lt_or_gt_of_ne (hy0 1) with b | b <;>
    simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, a, b] <;> omega

/-! ## Section 4: Explicit Integer Polynomials -/

open Polynomial

/-- Newman's product as an integer polynomial `∏_{k < d} (X + 2^k)^t ∈ ℤ[X]`. -/
noncomputable def newmanPoly (t d : ℕ) : ℤ[X] :=
  ∏ k ∈ range d, (X + C (2 ^ k)) ^ t

/-- Numerator `p(X) - p(-X) ∈ ℤ[X]` of the sign approximant. -/
noncomputable def brsNum (t d : ℕ) : ℤ[X] :=
  newmanPoly t d - (newmanPoly t d).comp (-X)

/-- Denominator `p(X) + p(-X) ∈ ℤ[X]` of the sign approximant. -/
noncomputable def brsDen (t d : ℕ) : ℤ[X] :=
  newmanPoly t d + (newmanPoly t d).comp (-X)

/-- Evaluating `newmanPoly` gives `newmanP`. -/
theorem newmanPoly_eval (t d : ℕ) (y : ℤ) : (newmanPoly t d).eval y = newmanP t d y := by
  simp [newmanPoly, newmanP, eval_prod]

/-- Evaluating `brsNum` gives `brsA`. -/
theorem brsNum_eval (t d : ℕ) (y : ℤ) : (brsNum t d).eval y = brsA t d y := by
  simp [brsNum, brsA, newmanPoly_eval, eval_comp]

/-- Evaluating `brsDen` gives `brsB`. -/
theorem brsDen_eval (t d : ℕ) (y : ℤ) : (brsDen t d).eval y = brsB t d y := by
  simp [brsDen, brsB, newmanPoly_eval, eval_comp]

/-- `newmanPoly t d` has degree at most `d · t`. -/
theorem newmanPoly_natDegree_le (t d : ℕ) : (newmanPoly t d).natDegree ≤ d * t := by
  unfold newmanPoly
  refine (natDegree_prod_le _ _).trans ?_
  have h : ∀ k ∈ range d, ((X + C ((2 : ℤ) ^ k)) ^ t).natDegree ≤ t := by
    intro k _
    refine natDegree_pow_le.trans ?_
    rw [natDegree_X_add_C, mul_one]
  refine (sum_le_sum h).trans ?_
  simp

/-- Substituting `-X` does not raise the degree. -/
theorem natDegree_comp_neg_X_le (p : ℤ[X]) : (p.comp (-X)).natDegree ≤ p.natDegree := by
  refine natDegree_comp_le.trans ?_
  simp [natDegree_neg, natDegree_X]

/-- The numerator has degree at most `d · t`. -/
theorem brsNum_natDegree_le (t d : ℕ) : (brsNum t d).natDegree ≤ d * t :=
  (natDegree_sub_le _ _).trans (max_le (newmanPoly_natDegree_le t d)
    ((natDegree_comp_neg_X_le _).trans (newmanPoly_natDegree_le t d)))

/-- The denominator has degree at most `d · t`. -/
theorem brsDen_natDegree_le (t d : ℕ) : (brsDen t d).natDegree ≤ d * t :=
  (natDegree_add_le _ _).trans (max_le (newmanPoly_natDegree_le t d)
    ((natDegree_comp_neg_X_le _).trans (newmanPoly_natDegree_le t d)))

/-- The numerator is odd. -/
theorem brsNum_eval_neg (t d : ℕ) (y : ℤ) : (brsNum t d).eval (-y) = -(brsNum t d).eval y := by
  rw [brsNum_eval, brsNum_eval, brsA_neg]

/-- The denominator is even. -/
theorem brsDen_eval_neg (t d : ℕ) (y : ℤ) : (brsDen t d).eval (-y) = (brsDen t d).eval y := by
  rw [brsDen_eval, brsDen_eval, brsB_neg]

/-- Integer cast of `brsA`. -/
theorem cast_brsA (t d : ℕ) (y : ℤ) : ((brsA t d y : ℤ) : ℝ) = brsA t d (y : ℝ) := by
  have h := map_brsA (Int.castRingHom ℝ) t d y
  simpa using h

/-- Integer cast of `brsB`. -/
theorem cast_brsB (t d : ℕ) (y : ℤ) : ((brsB t d y : ℤ) : ℝ) = brsB t d (y : ℝ) := by
  have h := map_brsB (Int.castRingHom ℝ) t d y
  simpa using h

/-- The denominator is positive at every nonzero integer of absolute value below `2^d`. -/
theorem brsDen_eval_pos (t d : ℕ) (ht : 1 ≤ t) (y : ℤ) (hy : y ≠ 0) (hyd : |y| < 2 ^ d) :
    0 < (brsDen t d).eval y := by
  rw [brsDen_eval]
  have h := (brs_err_bound t d ht y hy hyd).1
  rw [← cast_brsB] at h
  exact_mod_cast h

/-- **Integer-point sign approximation.** At every nonzero integer `y` with `|y| < 2^d`, the
quotient `brsNum(y) / brsDen(y)` is within `2 / (3^t - 1)` of `sign y`. -/
theorem brs_rational_sign_err (t d : ℕ) (ht : 1 ≤ t) (y : ℤ) (hy : y ≠ 0) (hyd : |y| < 2 ^ d) :
    |(((brsNum t d).eval y : ℤ) : ℝ) / (((brsDen t d).eval y : ℤ) : ℝ) - (Int.sign y : ℝ)| ≤
      2 / (3 ^ t - 1) := by
  obtain ⟨hB, hE⟩ := brs_err_bound t d ht y hy hyd
  have hK : (0 : ℝ) < 3 ^ t - 1 := by
    have : (3 : ℝ) ≤ 3 ^ t := by
      calc (3 : ℝ) = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ t := pow_le_pow_right₀ (by norm_num) ht
    linarith
  rw [brsNum_eval, brsDen_eval, cast_brsA, cast_brsB]
  have hrw : brsA t d (y : ℝ) / brsB t d (y : ℝ) - (Int.sign y : ℝ) =
      (brsA t d (y : ℝ) - (Int.sign y : ℝ) * brsB t d (y : ℝ)) / brsB t d (y : ℝ) := by
    field_simp
  rw [hrw, abs_div, abs_of_pos hB, div_le_div_iff₀ hB hK]
  linarith

/-- **The Beigel–Reingold–Spielman sign-approximating rational function.** For all `M, N ≥ 1`
there are integer polynomials `P` (odd) and `Q` (even) of degree at most
`(log₂ M + 1) · (log₃ (2N + 1) + 1)` such that, at every nonzero integer `y` with `|y| ≤ M`,
`Q(y) > 0` and `|P(y) / Q(y) - sign y| ≤ 1 / N`. -/
theorem brs_sign_rational_exists (M N : ℕ) (hN : 1 ≤ N) :
    ∃ P Q : ℤ[X],
      P.natDegree ≤ (Nat.log 2 M + 1) * (Nat.log 3 (2 * N + 1) + 1) ∧
      Q.natDegree ≤ (Nat.log 2 M + 1) * (Nat.log 3 (2 * N + 1) + 1) ∧
      (∀ y : ℤ, P.eval (-y) = -P.eval y ∧ Q.eval (-y) = Q.eval y) ∧
      ∀ y : ℤ, y ≠ 0 → |y| ≤ M →
        0 < Q.eval y ∧ |((P.eval y : ℤ) : ℝ) / ((Q.eval y : ℤ) : ℝ) - (Int.sign y : ℝ)| ≤
          1 / N := by
  set d := Nat.log 2 M + 1
  set t := Nat.log 3 (2 * N + 1) + 1
  refine ⟨brsNum t d, brsDen t d, brsNum_natDegree_le t d, brsDen_natDegree_le t d,
    fun y => ⟨brsNum_eval_neg t d y, brsDen_eval_neg t d y⟩, fun y hy hyM => ?_⟩
  have hMd : M < 2 ^ d := Nat.lt_pow_succ_log_self (by norm_num) M
  have hyd : |y| < 2 ^ d := by
    have : (M : ℤ) < 2 ^ d := by exact_mod_cast hMd
    linarith
  have ht : 1 ≤ t := by omega
  refine ⟨brsDen_eval_pos t d ht y hy hyd, (brs_rational_sign_err t d ht y hy hyd).trans ?_⟩
  have h3 : 2 * N + 1 < 3 ^ t := Nat.lt_pow_succ_log_self (by norm_num) _
  have h3' : (2 * (N : ℝ) + 1) < 3 ^ t := by exact_mod_cast h3
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h3'' : 2 * (N : ℝ) ≤ 3 ^ t - 1 := by
    have : 2 * N + 2 ≤ 3 ^ t := h3
    have : (2 * (N : ℝ) + 2) ≤ 3 ^ t := by exact_mod_cast this
    linarith
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-! ## Section 5: Polynomials Versus Rational Functions -/

/-- **Exact interpolation needs degree `M`.** A real polynomial with `P(i) = 1` for
`i = 1, …, M` and `P(-1) = -1` has degree at least `M`. -/
theorem exact_sign_interp_degree_ge (M : ℕ) (P : ℝ[X])
    (hpos : ∀ i : ℕ, 1 ≤ i → i ≤ M → P.eval (i : ℝ) = 1) (hneg : P.eval (-1) = -1) :
    M ≤ P.natDegree := by
  set Q : ℝ[X] := P - 1
  have hQ0 : Q ≠ 0 := by
    intro h
    have : Q.eval (-1) = 0 := by rw [h, eval_zero]
    simp [Q, hneg] at this
    norm_num at this
  set Z : Finset ℝ := (Finset.Icc 1 M).image (fun i : ℕ => (i : ℝ))
  have hZ : Z.val ⊆ Q.roots := by
    intro z hz
    have hz' : z ∈ Z := hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz'
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
    rw [mem_roots hQ0]
    simp [Q, hpos i h1 h2]
  have hcard : Z.card = M := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective]
    simp
  have h1 := card_le_degree_of_subset_roots hZ
  have h2 : Q.natDegree ≤ P.natDegree := by
    refine (natDegree_sub_le _ _).trans ?_
    simp
  omega

/-- Alternating sign identity: `(-1)^n · (-1)^(n - k) = (-1)^k` for `k ≤ n`. -/
theorem neg_one_pow_mul_pow_sub (n k : ℕ) (hk : k ≤ n) :
    (-1 : ℝ) ^ n * (-1) ^ (n - k) = (-1) ^ k := by
  rw [← pow_add, show n + (n - k) = 2 * (n - k) + k by omega, pow_add, pow_mul, neg_one_sq,
    one_pow, one_mul]

/-- **The finite-difference lower bound for approximating `sign`.** Let `m ≥ 2` and let `P` be
a real polynomial of degree below `2m - 1` with `|P(x) - sign x| ≤ ε` at the `2m` odd
integers `x = 2k - (2m - 1)`, `k < 2m`. Then `1 ≤ 2 (m - 1) ε`. -/
theorem poly_sign_approx_lower (m : ℕ) (hm : 2 ≤ m) (P : ℝ[X]) (ε : ℝ)
    (hdeg : P.natDegree < 2 * m - 1)
    (happrox : ∀ k : ℕ, k < 2 * m →
      |P.eval (2 * (k : ℝ) - (2 * m - 1)) - (if k < m then -1 else 1)| ≤ ε) :
    1 ≤ 2 * ((m : ℝ) - 1) * ε := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  set n := 2 * j + 3 with hn
  have hn' : 2 * (j + 2) - 1 = n := by omega
  rw [hn'] at hdeg
  set Q : ℝ[X] := P.comp (C 2 * X - C (2 * ((j + 2 : ℕ) : ℝ) - 1)) with hQ
  have hQdeg : Q.natDegree < n := by
    refine lt_of_le_of_lt ?_ hdeg
    refine natDegree_comp_le.trans ?_
    have h1 : (C (2 : ℝ) * X - C (2 * ((j + 2 : ℕ) : ℝ) - 1)).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
      exact natDegree_C_mul_le _ _ |>.trans (by simp)
    calc P.natDegree * _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ h1
      _ = P.natDegree := mul_one _
  have hQeval : ∀ k : ℕ, Q.eval (k : ℝ) = P.eval (2 * (k : ℝ) - (2 * ((j + 2 : ℕ) : ℝ) - 1)) := by
    intro k
    simp [hQ, eval_comp]
  -- The `n`-th finite difference of `Q` vanishes.
  have hzero0 : ∑ k ∈ range (n + 1),
      ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) • Q.eval ((0 : ℝ) + k • (1 : ℝ)) = 0 := by
    have h := fwdDiff_iter_eq_sum_shift (h := (1 : ℝ)) Q.eval n 0
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hQdeg, Pi.zero_apply] at h
    exact h.symm
  set c : ℕ → ℝ := fun k => (-1 : ℝ) ^ k * (n.choose k : ℝ) with hc
  have hzero : ∑ k ∈ range (n + 1), c k * Q.eval (k : ℝ) = 0 := by
    have h := congrArg (fun z => (-1 : ℝ) ^ n * z) hzero0
    simp only [mul_zero, mul_sum] at h
    rw [← h]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    simp only [hc, zsmul_eq_mul, nsmul_eq_mul, mul_one, zero_add]
    push_cast
    rw [← mul_assoc, ← mul_assoc, neg_one_pow_mul_pow_sub n k hk']
  -- Partial and total alternating binomial sums.
  have hpart : ∑ k ∈ range (j + 2), c k = (-1 : ℝ) ^ (j + 1) * ((2 * j + 2).choose (j + 1) : ℝ) := by
    have h := @Int.alternating_sum_range_choose_eq_choose (2 * j + 2) (j + 1)
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at h'
    simpa [hc, hn] using h'
  have htot : ∑ k ∈ range (n + 1), c k = 0 := by
    have h := @Int.alternating_sum_range_choose_of_ne n (by omega)
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at h'
    simpa [hc] using h'
  set s : ℕ → ℝ := fun k => if k < j + 2 then -1 else 1 with hs
  have hsplit : ∀ f : ℕ → ℝ, ∑ k ∈ range (n + 1), f k =
      ∑ k ∈ range (j + 2), f k + ∑ k ∈ Ico (j + 2) (n + 1), f k := fun f =>
    (sum_range_add_sum_Ico f (by omega)).symm
  have hV : ∑ k ∈ range (n + 1), c k * s k = -2 * ∑ k ∈ range (j + 2), c k := by
    have hlo : ∑ k ∈ range (j + 2), c k * s k = -∑ k ∈ range (j + 2), c k := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun k hk => ?_
      simp [hs, mem_range.1 hk]
    have hhi : ∑ k ∈ Ico (j + 2) (n + 1), c k * s k = ∑ k ∈ Ico (j + 2) (n + 1), c k := by
      refine sum_congr rfl fun k hk => ?_
      have : ¬ k < j + 2 := by have := (mem_Ico.1 hk).1; omega
      simp [hs, this]
    have hc2 := hsplit c
    rw [hsplit, hlo, hhi]
    linarith
  have hVabs : |∑ k ∈ range (n + 1), c k * s k| = 2 * ((2 * j + 2).choose (j + 1) : ℝ) := by
    rw [hV, hpart]
    simp [abs_mul, abs_pow]
  -- Bound the same sum through the approximation error.
  have hV2 : ∑ k ∈ range (n + 1), c k * s k = ∑ k ∈ range (n + 1), c k * (s k - Q.eval (k : ℝ)) := by
    simp only [mul_sub, sum_sub_distrib, hzero, sub_zero]
  have herr : ∀ k ∈ range (n + 1), |c k * (s k - Q.eval (k : ℝ))| ≤ (n.choose k : ℝ) * ε := by
    intro k hk
    have hk' : k < 2 * (j + 2) := by have := mem_range.1 hk; omega
    rw [abs_mul, hc]
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_sub_comm, hQeval k]
    have := happrox k hk'
    simpa [hs] using this
  have hbound : 2 * ((2 * j + 2).choose (j + 1) : ℝ) ≤ 2 ^ n * ε := by
    rw [← hVabs, hV2]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum herr).trans (le_of_eq ?_))
    rw [← sum_mul]
    congr 1
    exact_mod_cast Nat.sum_range_choose n
  -- Central binomial lower bound `4^(j+1) ≤ 2 (j+1) C(2j+2, j+1)`.
  have hcb := Nat.four_pow_le_two_mul_self_mul_centralBinom (j + 1) (by omega)
  have hcb' : (4 : ℝ) ^ (j + 1) ≤ 2 * ((j + 1 : ℕ) : ℝ) * ((2 * j + 2).choose (j + 1) : ℝ) := by
    have : (2 * (j + 1)).choose (j + 1) = (2 * j + 2).choose (j + 1) := by ring_nf
    rw [Nat.centralBinom, this] at hcb
    exact_mod_cast hcb
  have h2n : (2 : ℝ) ^ n = 2 * 4 ^ (j + 1) := by
    rw [hn, show 2 * j + 3 = 1 + 2 * (j + 1) by ring, pow_add, pow_mul]
    norm_num
  rw [h2n] at hbound
  have h4 : (0 : ℝ) < 4 ^ (j + 1) := by positivity
  push_cast at hcb' ⊢
  have hε : 0 ≤ ε := by
    have := happrox 0 (by omega)
    exact (abs_nonneg _).trans this
  nlinarith

/-- The finite-difference bound stated over all nonzero integers: a real polynomial that
approximates `sign` within `ε < 1 / (2 (m - 1))` at every nonzero integer `x` with
`|x| ≤ 2m - 1` has degree at least `2m - 1`. -/
theorem poly_sign_approx_degree_ge (m : ℕ) (hm : 2 ≤ m) (P : ℝ[X]) (ε : ℝ)
    (hε : 2 * ((m : ℝ) - 1) * ε < 1)
    (happrox : ∀ x : ℤ, x ≠ 0 → |x| ≤ 2 * m - 1 → |P.eval (x : ℝ) - (Int.sign x : ℝ)| ≤ ε) :
    2 * m - 1 ≤ P.natDegree := by
  by_contra hlt
  push Not at hlt
  refine absurd (poly_sign_approx_lower m hm P ε hlt fun k hk => ?_) (not_le.2 hε)
  set x : ℤ := 2 * (k : ℤ) - (2 * m - 1) with hx
  have hxodd : x ≠ 0 := by omega
  have hxabs : |x| ≤ 2 * m - 1 := by rw [abs_le]; constructor <;> omega
  have h := happrox x hxodd hxabs
  have hcast : (x : ℝ) = 2 * (k : ℝ) - (2 * m - 1) := by rw [hx]; push_cast; ring
  rw [hcast] at h
  convert h using 3
  split_ifs with hkm
  · rw [Int.sign_eq_neg_one_of_neg (by omega)]; simp
  · rw [Int.sign_eq_one_of_pos (by omega)]; simp

/-- **Sharp polynomial-versus-rational separation for `sign` on `{±1, …, ±(2m - 1)}`.** For
every `m ≥ 2`:

* every real polynomial approximating `sign` there within `ε < 1 / (2 (m - 1))` has degree
  at least `2m - 1`, linear in the size of the domain;
* the BRS rational function `brsNum / brsDen` with `d = log₂ (2m - 1) + 1` and
  `t = log₃ (4m) + 1` has numerator and denominator of degree at most `d · t`, a positive
  denominator, and error at most `1 / (2m) < 1 / (2 (m - 1))` at every point. -/
theorem rational_vs_polynomial_sign_separation (m : ℕ) (hm : 2 ≤ m) :
    (∀ (P : ℝ[X]) (ε : ℝ), 2 * ((m : ℝ) - 1) * ε < 1 →
      (∀ x : ℤ, x ≠ 0 → |x| ≤ 2 * m - 1 → |P.eval (x : ℝ) - (Int.sign x : ℝ)| ≤ ε) →
        2 * m - 1 ≤ P.natDegree) ∧
    (let d := Nat.log 2 (2 * m - 1) + 1
     let t := Nat.log 3 (4 * m) + 1
     (brsNum t d).natDegree ≤ d * t ∧ (brsDen t d).natDegree ≤ d * t ∧
      ∀ x : ℤ, x ≠ 0 → |x| ≤ 2 * m - 1 →
        0 < (brsDen t d).eval x ∧
        |(((brsNum t d).eval x : ℤ) : ℝ) / (((brsDen t d).eval x : ℤ) : ℝ) -
            (Int.sign x : ℝ)| ≤ 1 / (2 * m)) := by
  refine ⟨fun P ε hε h => poly_sign_approx_degree_ge m hm P ε hε h, ?_⟩
  intro d t
  refine ⟨brsNum_natDegree_le t d, brsDen_natDegree_le t d, fun x hx hxM => ?_⟩
  have hMd : 2 * m - 1 < 2 ^ d := Nat.lt_pow_succ_log_self (by norm_num) _
  have hxd : |x| < 2 ^ d := by
    have : ((2 * m - 1 : ℕ) : ℤ) < 2 ^ d := by exact_mod_cast hMd
    have h2 : ((2 * m - 1 : ℕ) : ℤ) = 2 * m - 1 := by omega
    linarith
  have ht : 1 ≤ t := by omega
  refine ⟨brsDen_eval_pos t d ht x hx hxd, (brs_rational_sign_err t d ht x hx hxd).trans ?_⟩
  have h3 : 4 * m < 3 ^ t := Nat.lt_pow_succ_log_self (by norm_num) _
  have h3' : 4 * (m : ℝ) + 1 ≤ 3 ^ t := by
    have : 4 * m + 1 ≤ 3 ^ t := h3
    exact_mod_cast this
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

end PNP.BRSNewmanRationalSignCore
