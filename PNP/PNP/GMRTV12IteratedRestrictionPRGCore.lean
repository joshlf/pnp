/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore
import PNP.GMRTV12PseudorandomRestrictCore

/-!
# GMRTV (`2012`) Milder Pseudorandom Restrictions & Iterative Shrinkage Engine (`GMRTV12IteratedRestrictionPRGCore`)

This module implements the core analytic engine of Parikshit Gopalan, Raghu Meka, Omer Reingold,
Luca Trevisan, and Salil Vadhan (*Better Pseudorandom Generators from Milder Pseudorandom
Restrictions*, *2012 IEEE 53rd Annual Symposium on Foundations of Computer Science (FOCS 2012)*,
pp. 120–129, 2012, `doi:10.1109/focs.2012.77`), entirely in exact rational (`ℚ`) arithmetic:

1. **Pure-Rational Bonferroni Inclusion-Exclusion, Collision Bounds, & Weight Decay (`Section 1`):**
   - Recursive elementary symmetric polynomials `elemSymList`, exact alternating Bonferroni upper
     and lower sandwiches (`bonferroni_even_ge`, `bonferroni_odd_le`), exact collision gap
     `0 ≤ S^d / d! - elemSymList xs d ≤ (1/2) * (∑ x_i^2) * S^(d-2) / (d-2)!`
     (`pow_div_fact_sub_elemSymList_le`), and rational exponential-tail bounds
     (`pow_div_fact_le_inv_two_pow`, `sum_pow_div_fact_le_taylorCap`).
   - Rational product decay (`prod_one_sub_le_inv_two_pow_of_weight`) and minimal bounded-weight
     prefix extraction (`rocnf_prefix_of_weight_ge`) for high-weight `ROCNF`s.
2. **Bonferroni Fooling for Bounded-Clause, Restricted, & High-Weight `ROCNF`s (`Section 2`):**
   - Exact expectation, Fourier `L₁`, and `k`-wise independence inductions on `elemSymList` of
     pairwise variable-disjoint functions (`elemSymList_disjoint_expect_and_fourierL1`,
     `elemSymList_disjoint_kWise_expect`).
   - Bounded-clause small-bias fooling (`bonferroni_epsBiased_prod_fooling`), fixed-mask restricted
     small-bias fooling (`rocnf_restricted_bonferroni_epsBiased`), and high-weight bounded-width
     `k`-wise fooling (`gmrtv12_large_weight_kwise_core`).
3. **GMRTV Milder Restriction Expectation Preservation (`Section 3`):**
   - Exact `L₁` norm `= 1` for the alive-width decay factor `T ↦ 2^{-|C ∩ T|}`
     (`alivePow_expect_and_fourierL1`), yielding `𝔼_T[2^{-|C ∩ T|}] ≤ (3/4)^{|C|} + δ_T`.
   - Second-moment concentration of the wide-clause restriction expectation around a fixed rational
     constant `c_wide` (`gmrtv12_wide_expect_concentration`) and the full unconditional
     **GMRTV Expectation Preservation Theorem (`gmrtv12_expectation_preservation`)** holding for
     every `ROCNF n` regardless of weight.
4. **Multi-Round Milder Restriction Shrinkage & Iterated Generator `gmrtvIterBitGen` (`Section 4`):**
   - `R`-round iterated restriction distribution `gmrtvIterDist`, composite restriction distribution
     `gmrtvCompRestrictDist`, and bit-string generator `gmrtvIterBitGen` with exact seed length
     `R * (2 * d_T + 2 * d_y) + 2 * d_0` (`gmrtvIterBitGen_dist_eq`, `gmrtvIterDist_isEpsBiased`).
   - Multi-round clause-survival shrinkage (`gmrtv12_iter_clause_survival_le`,
     `gmrtv12_iter_expected_surviving_clauses_le`) showing `R = ⌈log₂ W⌉` rounds shrink expected
     surviving clauses to `≤ 3 * μ(f) + m * R * (δ_T + δ_y)`, plus exact `R`-round error
     telescoping (`gmrtv12_iter_error_telescoping`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GMRTV12IteratedRestrictionPRGCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.GMRTV12PseudorandomRestrictCore

attribute [local instance 2000] Fintype.decidablePiFintype

/-! ## Section 1: Pure-Rational Bonferroni Inclusion-Exclusion & Weight-Potential Decay -/

section BonferroniAndWeight

/-- Elementary symmetric polynomial `e_d(xs)` defined recursively over a list `xs : List ℚ`. -/
def elemSymList : List ℚ → Nat → ℚ
  | [], 0 => 1
  | [], _ + 1 => 0
  | _ :: _, 0 => 1
  | a :: as, d + 1 => elemSymList as (d + 1) + a * elemSymList as d

/-- `elemSymList xs 0 = 1`. -/
@[simp] theorem elemSymList_zero (xs : List ℚ) : elemSymList xs 0 = 1 := by
  cases xs <;> rfl

/-- `elemSymList xs 1 = xs.sum`. -/
theorem elemSymList_one (xs : List ℚ) : elemSymList xs 1 = xs.sum := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      simp only [elemSymList, elemSymList_zero, mul_one, ih, List.sum_cons]
      ring

/-- Nonnegativity of `elemSymList` on nonnegative lists. -/
theorem elemSymList_nonneg (xs : List ℚ) (hnn : ∀ x ∈ xs, 0 ≤ x) (d : Nat) :
    0 ≤ elemSymList xs d := by
  induction xs generalizing d with
  | nil =>
      cases d <;> simp [elemSymList]
  | cons a as ih =>
      have ha : 0 ≤ a := hnn a List.mem_cons_self
      have has : ∀ x ∈ as, 0 ≤ x := fun x hx => hnn x (List.mem_cons_of_mem a hx)
      cases d with
      | zero => simp [elemSymList]
      | succ d =>
          simp only [elemSymList]
          have h1 := ih has (d + 1)
          have h2 := ih has d
          positivity

/-- Truncated alternating Bonferroni sum `∑_{d = 0}^{m} (-1)^d e_d(xs)`. -/
def bonferroniSum (xs : List ℚ) (m : Nat) : ℚ :=
  ∑ d ∈ Finset.range (m + 1), (-1 : ℚ) ^ d * elemSymList xs d

/-- Exact Pascal recurrence for `bonferroniSum` upon prepending `a`. -/
theorem bonferroniSum_cons (a : ℚ) (as : List ℚ) (m : Nat) :
    bonferroniSum (a :: as) m =
      (1 - a) * bonferroniSum as m + a * ((-1 : ℚ) ^ m * elemSymList as m) := by
  induction m with
  | zero =>
      unfold bonferroniSum
      simp [elemSymList]
  | succ m ih =>
      unfold bonferroniSum at ih ⊢
      rw [Finset.sum_range_succ, ih]
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [elemSymList]
      rw [pow_succ']
      ring

/-- **Exact Bonferroni Upper Bound (`bonferroni_even_ge`):**
For `xs` with entries in `[0, 1]`, `∏ (1 - x_i) ≤ bonferroniSum xs (2 * r)`. -/
theorem bonferroni_even_ge (xs : List ℚ) (h01 : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) (r : Nat) :
    (xs.map (fun x => 1 - x)).prod ≤ bonferroniSum xs (2 * r) := by
  induction xs with
  | nil =>
      unfold bonferroniSum
      cases r with
      | zero => simp [elemSymList]
      | succ r =>
          rw [Finset.sum_range_succ']
          have hz : ∑ k ∈ Finset.range (2 * (r + 1)),
              (-1 : ℚ) ^ (k + 1) * elemSymList [] (k + 1) = 0 :=
            Finset.sum_eq_zero fun k _ => by simp [elemSymList]
          simp [hz]
  | cons a as ih =>
      have ha := h01 a List.mem_cons_self
      have has : ∀ x ∈ as, 0 ≤ x ∧ x ≤ 1 := fun x hx => h01 x (List.mem_cons_of_mem a hx)
      have hih := ih has
      rw [List.map_cons, List.prod_cons, bonferroniSum_cons]
      have heven : (-1 : ℚ) ^ (2 * r) = 1 := by
        rw [pow_mul]; norm_num
      rw [heven, one_mul]
      have he_nn : 0 ≤ elemSymList as (2 * r) := elemSymList_nonneg as (fun x hx => (has x hx).1) _
      have h1a : 0 ≤ 1 - a := by linarith [ha.2]
      have hmul : (1 - a) * (as.map (fun x => 1 - x)).prod ≤ (1 - a) * bonferroniSum as (2 * r) :=
        mul_le_mul_of_nonneg_left hih h1a
      nlinarith [ha.1]

/-- **Exact Bonferroni Lower Bound (`bonferroni_odd_le`):**
For `xs` with entries in `[0, 1]`, `bonferroniSum xs (2 * r + 1) ≤ ∏ (1 - x_i)`. -/
theorem bonferroni_odd_le (xs : List ℚ) (h01 : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) (r : Nat) :
    bonferroniSum xs (2 * r + 1) ≤ (xs.map (fun x => 1 - x)).prod := by
  induction xs with
  | nil =>
      unfold bonferroniSum
      rw [Finset.sum_range_succ']
      have hz : ∑ k ∈ Finset.range (2 * r + 1),
          (-1 : ℚ) ^ (k + 1) * elemSymList [] (k + 1) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [elemSymList]
      simp [hz]
  | cons a as ih =>
      have ha := h01 a List.mem_cons_self
      have has : ∀ x ∈ as, 0 ≤ x ∧ x ≤ 1 := fun x hx => h01 x (List.mem_cons_of_mem a hx)
      have hih := ih has
      rw [List.map_cons, List.prod_cons, bonferroniSum_cons]
      have hodd : (-1 : ℚ) ^ (2 * r + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hodd]
      have he_nn : 0 ≤ elemSymList as (2 * r + 1) :=
        elemSymList_nonneg as (fun x hx => (has x hx).1) _
      have h1a : 0 ≤ 1 - a := by linarith [ha.2]
      have hmul : (1 - a) * bonferroniSum as (2 * r + 1) ≤ (1 - a) * (as.map (fun x => 1 - x)).prod :=
        mul_le_mul_of_nonneg_left hih h1a
      nlinarith [ha.1]

/-- Exact gap between consecutive Bonferroni sums:
`bonferroniSum xs (2 * r) - bonferroniSum xs (2 * r - 1)` is bounded by `elemSymList xs (2 * r)`. -/
theorem bonferroniSum_even_sub_odd (xs : List ℚ) (r : Nat) :
    bonferroniSum xs (2 * r + 2) - bonferroniSum xs (2 * r + 1) =
      elemSymList xs (2 * r + 2) := by
  unfold bonferroniSum
  rw [Finset.sum_range_succ, add_sub_cancel_left]
  have hev : (-1 : ℚ) ^ (2 * r + 2) = 1 := by
    rw [show 2 * r + 2 = 2 * (r + 1) by omega, pow_mul]; norm_num
  rw [hev, one_mul]

/-- Auxiliary binomial identity for `(a + S)^d / d!`. -/
private theorem add_pow_div_fact (a S : ℚ) (d : Nat) :
    (a + S) ^ d / (d.factorial : ℚ) =
      ∑ j ∈ Finset.range (d + 1),
        (a ^ j / (j.factorial : ℚ)) * (S ^ (d - j) / ((d - j).factorial : ℚ)) := by
  rw [add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch := Nat.choose_mul_factorial_mul_factorial hle
  have hchQ : (Nat.choose d j : ℚ) * (j.factorial : ℚ) * ((d - j).factorial : ℚ) =
      (d.factorial : ℚ) := by exact_mod_cast hch
  have hdj : (d.factorial : ℚ) ≠ 0 := by positivity
  have hjf : (j.factorial : ℚ) ≠ 0 := by positivity
  have hmj : ((d - j).factorial : ℚ) ≠ 0 := by positivity
  rw [← hchQ]
  field_simp [hjf, hmj]
  have hch_ne : (Nat.choose d j : ℚ) ≠ 0 := by
    have : 0 < Nat.choose d j := Nat.choose_pos hle
    positivity
  field_simp [hch_ne]

/-- **Exact Collision Bound (`elemSymList_le_pow_div_fact` & `pow_div_fact_sub_elemSymList_le`):**
For every nonnegative list `xs` with `S = xs.sum` and `Q = (xs.map (· ^ 2)).sum`, and every `d`:
1. `elemSymList xs d ≤ S ^ d / d!`, and
2. for `d ≥ 2`, `S ^ d / d! - elemSymList xs d ≤ (1/2) * Q * S ^ (d - 2) / (d - 2)!`. -/
theorem pow_div_fact_sub_elemSymList_bounds (xs : List ℚ) (hnn : ∀ x ∈ xs, 0 ≤ x) (d : Nat) :
    0 ≤ xs.sum ^ d / (d.factorial : ℚ) - elemSymList xs d ∧
    (2 ≤ d → xs.sum ^ d / (d.factorial : ℚ) - elemSymList xs d ≤
      (1 / 2 : ℚ) * (xs.map (fun x => x ^ 2)).sum *
        xs.sum ^ (d - 2) / ((d - 2).factorial : ℚ)) := by
  induction xs generalizing d with
  | nil =>
      cases d with
      | zero => simp [elemSymList]
      | succ d =>
          simp only [List.sum_nil, zero_pow (Nat.succ_ne_zero d), zero_div, elemSymList,
            sub_zero, le_refl, true_and, List.map_nil, mul_zero, zero_mul]
          intro _; trivial
  | cons a as ih =>
      have ha : 0 ≤ a := hnn a List.mem_cons_self
      have has : ∀ x ∈ as, 0 ≤ x := fun x hx => hnn x (List.mem_cons_of_mem a hx)
      have hS_nn : 0 ≤ as.sum := List.sum_nonneg has
      have hQ_nn : 0 ≤ (as.map (fun x => x ^ 2)).sum :=
        List.sum_nonneg (by intro q hq; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hq; positivity)
      cases d with
      | zero =>
          simp [elemSymList]
      | succ d' =>
          cases d' with
          | zero =>
              simp [elemSymList, elemSymList_one, List.sum_cons, add_comm]
          | succ m =>
              -- Degree is d = m + 2 ≥ 2.
              have hbin := add_pow_div_fact a as.sum (m + 2)
              -- Split j = 0, j = 1, and j ≥ 2 in the binomial sum.
              have hsplit :
                  ∑ j ∈ Finset.range (m + 3),
                    (a ^ j / (j.factorial : ℚ)) * (as.sum ^ (m + 2 - j) / ((m + 2 - j).factorial : ℚ)) =
                  as.sum ^ (m + 2) / ((m + 2).factorial : ℚ) +
                    a * (as.sum ^ (m + 1) / ((m + 1).factorial : ℚ)) +
                    ∑ i ∈ Finset.range (m + 1),
                      (a ^ (i + 2) / ((i + 2).factorial : ℚ)) *
                        (as.sum ^ (m - i) / ((m - i).factorial : ℚ)) := by
                rw [Finset.sum_range_succ', Finset.sum_range_succ']
                simp only [Nat.zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
                  one_mul, Nat.sub_zero, pow_one, Nat.factorial_one,
                  show m + 2 - 1 = m + 1 by omega]
                have hshift :
                    ∑ k ∈ Finset.range (m + 1),
                      (a ^ (k + 1 + 1) / ((k + 1 + 1).factorial : ℚ)) *
                        (as.sum ^ (m + 2 - (k + 1 + 1)) / ((m + 2 - (k + 1 + 1)).factorial : ℚ)) =
                    ∑ i ∈ Finset.range (m + 1),
                      (a ^ (i + 2) / ((i + 2).factorial : ℚ)) *
                        (as.sum ^ (m - i) / ((m - i).factorial : ℚ)) := by
                  refine Finset.sum_congr rfl fun i _ => by
                    have hsub : m + 2 - (i + 1 + 1) = m - i := by omega
                    rw [hsub]
                rw [hshift]
                ring
              have hdiff_eq :
                  (a + as.sum) ^ (m + 2) / ((m + 2).factorial : ℚ) - elemSymList (a :: as) (m + 2) =
                  (as.sum ^ (m + 2) / ((m + 2).factorial : ℚ) - elemSymList as (m + 2)) +
                  a * (as.sum ^ (m + 1) / ((m + 1).factorial : ℚ) - elemSymList as (m + 1)) +
                  ∑ i ∈ Finset.range (m + 1),
                    (a ^ (i + 2) / ((i + 2).factorial : ℚ)) *
                      (as.sum ^ (m - i) / ((m - i).factorial : ℚ)) := by
                rw [hbin, hsplit]
                simp only [elemSymList]
                ring
              have htail_nn : 0 ≤ ∑ i ∈ Finset.range (m + 1),
                  (a ^ (i + 2) / ((i + 2).factorial : ℚ)) *
                    (as.sum ^ (m - i) / ((m - i).factorial : ℚ)) :=
                Finset.sum_nonneg fun i _ => by positivity
              have ih2 := ih has (m + 2)
              have ih1 := ih has (m + 1)
              have hnn_goal : 0 ≤ (a + as.sum) ^ (m + 2) / ((m + 2).factorial : ℚ) -
                  elemSymList (a :: as) (m + 2) := by
                rw [hdiff_eq]
                have h1 := ih2.1
                have h2 := ih1.1
                nlinarith
              refine ⟨by simpa [List.sum_cons] using hnn_goal, fun _ => ?_⟩
              simp only [List.sum_cons, List.map_cons, Nat.add_sub_cancel]
              rw [hdiff_eq]
              -- Bound the tail sum by (1/2) * a^2 * (a + as.sum)^m / m!.
              have htail_le :
                  ∑ i ∈ Finset.range (m + 1),
                    (a ^ (i + 2) / ((i + 2).factorial : ℚ)) *
                      (as.sum ^ (m - i) / ((m - i).factorial : ℚ)) ≤
                  (1 / 2 : ℚ) * a ^ 2 * ((a + as.sum) ^ m / (m.factorial : ℚ)) := by
                rw [add_pow_div_fact a as.sum m, Finset.mul_sum]
                refine Finset.sum_le_sum fun i _ => ?_
                have hfac : (2 : ℚ) * (i.factorial : ℚ) ≤ ((i + 2).factorial : ℚ) := by
                  have hnat : 2 * i.factorial ≤ (i + 2).factorial := by
                    rw [Nat.factorial_succ, Nat.factorial_succ]
                    have h1 : 2 ≤ (i + 2) * (i + 1) := by nlinarith
                    nlinarith [Nat.factorial_pos i]
                  exact_mod_cast hnat
                have hinv : (1 : ℚ) / ((i + 2).factorial : ℚ) ≤
                    (1 / 2 : ℚ) * (1 / (i.factorial : ℚ)) := by
                  have hpos1 : (0 : ℚ) < ((i + 2).factorial : ℚ) := by positivity
                  have hpos2 : (0 : ℚ) < (2 : ℚ) * (i.factorial : ℚ) := by positivity
                  calc
                    (1 : ℚ) / ((i + 2).factorial : ℚ)
                        ≤ (1 : ℚ) / ((2 : ℚ) * (i.factorial : ℚ)) :=
                          one_div_le_one_div_of_le hpos2 hfac
                    _ = (1 / 2 : ℚ) * (1 / (i.factorial : ℚ)) := by ring
                have hpow : a ^ (i + 2) = a ^ 2 * a ^ i := by ring
                rw [hpow]
                have hrest_nn : 0 ≤ a ^ 2 * a ^ i * (as.sum ^ (m - i) / ((m - i).factorial : ℚ)) := by
                  positivity
                calc
                  a ^ 2 * a ^ i / ((i + 2).factorial : ℚ) *
                      (as.sum ^ (m - i) / ((m - i).factorial : ℚ))
                      = (1 / ((i + 2).factorial : ℚ)) *
                          (a ^ 2 * a ^ i * (as.sum ^ (m - i) / ((m - i).factorial : ℚ))) := by ring
                  _ ≤ ((1 / 2 : ℚ) * (1 / (i.factorial : ℚ))) *
                          (a ^ 2 * a ^ i * (as.sum ^ (m - i) / ((m - i).factorial : ℚ))) :=
                        mul_le_mul_of_nonneg_right hinv hrest_nn
                  _ = (1 / 2 : ℚ) * a ^ 2 *
                          (a ^ i / (i.factorial : ℚ) * (as.sum ^ (m - i) / ((m - i).factorial : ℚ))) := by
                        ring
              -- Bound the IH terms by (1/2) * Q * (a + as.sum)^m / m!.
              have hih_bound :
                  (as.sum ^ (m + 2) / ((m + 2).factorial : ℚ) - elemSymList as (m + 2)) +
                  a * (as.sum ^ (m + 1) / ((m + 1).factorial : ℚ) - elemSymList as (m + 1)) ≤
                  (1 / 2 : ℚ) * (as.map (fun x => x ^ 2)).sum *
                    ((a + as.sum) ^ m / (m.factorial : ℚ)) := by
                have hb2 := ih2.2 (by omega)
                simp only [Nat.add_sub_cancel] at hb2
                cases m with
                | zero =>
                    have h1eq : as.sum ^ 1 / ((1 : Nat).factorial : ℚ) - elemSymList as 1 = 0 := by
                      rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one, elemSymList_one, sub_self]
                    rw [h1eq, mul_zero, add_zero]
                    simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] using hb2
                | succ m' =>
                    have hb1 := ih1.2 (by omega)
                    rw [show m' + 1 + 1 - 2 = m' by omega] at hb1
                    have hcomb :
                        as.sum ^ (m' + 1) / ((m' + 1).factorial : ℚ) +
                        a * (as.sum ^ m' / (m'.factorial : ℚ)) ≤
                        (a + as.sum) ^ (m' + 1) / ((m' + 1).factorial : ℚ) := by
                      rw [add_pow_div_fact a as.sum (m' + 1), Finset.sum_range_succ',
                        Finset.sum_range_succ']
                      simp only [Nat.zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
                        one_mul, Nat.sub_zero, pow_one, Nat.factorial_one, Nat.add_sub_cancel]
                      have hrem : 0 ≤ ∑ x ∈ Finset.range m',
                          a ^ (x + 1 + 1) / ((x + 1 + 1).factorial : ℚ) *
                            (as.sum ^ (m' + 1 - (x + 1 + 1)) /
                              ((m' + 1 - (x + 1 + 1)).factorial : ℚ)) :=
                        Finset.sum_nonneg fun x _ => by positivity
                      linarith
                    have hmulQ :
                        (1 / 2 : ℚ) * (as.map (fun x => x ^ 2)).sum *
                          (as.sum ^ (m' + 1) / ((m' + 1).factorial : ℚ) +
                            a * (as.sum ^ m' / (m'.factorial : ℚ))) ≤
                        (1 / 2 : ℚ) * (as.map (fun x => x ^ 2)).sum *
                          ((a + as.sum) ^ (m' + 1) / ((m' + 1).factorial : ℚ)) :=
                      mul_le_mul_of_nonneg_left hcomb (by positivity)
                    have ha_hb1 :
                        a * (as.sum ^ (m' + 1 + 1) / ((m' + 1 + 1).factorial : ℚ) -
                          elemSymList as (m' + 1 + 1)) ≤
                        a * ((1 / 2 : ℚ) * (as.map (fun x => x ^ 2)).sum *
                          as.sum ^ m' / (m'.factorial : ℚ)) :=
                      mul_le_mul_of_nonneg_left hb1 ha
                    have hrew :
                        (1 / 2 : ℚ) * (as.map (fun x => x ^ 2)).sum *
                          as.sum ^ (m' + 1) / ((m' + 1).factorial : ℚ) +
                        a * ((1 / 2 : ℚ) * (as.map (fun x => x ^ 2)).sum *
                          as.sum ^ m' / (m'.factorial : ℚ)) =
                        (1 / 2 : ℚ) * (as.map (fun x => x ^ 2)).sum *
                          (as.sum ^ (m' + 1) / ((m' + 1).factorial : ℚ) +
                            a * (as.sum ^ m' / (m'.factorial : ℚ))) := by ring
                    linarith
              calc
                (as.sum ^ (m + 2) / ((m + 2).factorial : ℚ) - elemSymList as (m + 2)) +
                    a * (as.sum ^ (m + 1) / ((m + 1).factorial : ℚ) - elemSymList as (m + 1)) +
                    ∑ i ∈ Finset.range (m + 1),
                      (a ^ (i + 2) / ((i + 2).factorial : ℚ)) *
                        (as.sum ^ (m - i) / ((m - i).factorial : ℚ))
                    ≤ (1 / 2 : ℚ) * (as.map (fun x => x ^ 2)).sum *
                        ((a + as.sum) ^ m / (m.factorial : ℚ)) +
                      (1 / 2 : ℚ) * a ^ 2 * ((a + as.sum) ^ m / (m.factorial : ℚ)) :=
                      add_le_add hih_bound htail_le
                _ = (1 / 2 : ℚ) * (a ^ 2 + (as.map (fun x => x ^ 2)).sum) *
                      (a + as.sum) ^ m / (m.factorial : ℚ) := by ring

/-- Upper bound `elemSymList xs d ≤ xs.sum ^ d / d!` on nonnegative lists. -/
theorem elemSymList_le_pow_div_fact (xs : List ℚ) (hnn : ∀ x ∈ xs, 0 ≤ x) (d : Nat) :
    elemSymList xs d ≤ xs.sum ^ d / (d.factorial : ℚ) := by
  linarith [(pow_div_fact_sub_elemSymList_bounds xs hnn d).1]

/-- Pure-rational bound `(1 + 1 / k)^k ≤ 3` for all `k ≥ 1`. -/
theorem one_add_inv_pow_le_three (k : Nat) (hk : 1 ≤ k) :
    (1 + (1 : ℚ) / (k : ℚ)) ^ k ≤ 3 := by
  have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have h1 : (1 + (1 : ℚ) / (k : ℚ)) ^ k =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℚ) / (k : ℚ) ^ j := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => by
      simp only [one_pow, mul_one, one_div, inv_pow, div_eq_mul_inv, mul_comm]
  rw [h1]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℚ) / (k : ℚ) ^ j ≤ (1 : ℚ) / (j.factorial : ℚ) := by
    intro j hj
    have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : (Nat.choose k j : ℚ) * (j.factorial : ℚ) ≤ (k : ℚ) ^ j := by
      have hnat : Nat.choose k j * j.factorial ≤ k ^ j := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose k j]
        exact Nat.descFactorial_le_pow k j
      exact_mod_cast hnat
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simpa [one_mul] using hch
  have hsum1 : ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℚ) / (k : ℚ) ^ j ≤
      ∑ j ∈ Finset.range (k + 1), (1 : ℚ) / (j.factorial : ℚ) :=
    Finset.sum_le_sum hterm
  have hfact_sum : ∀ m : Nat,
      ∑ j ∈ Finset.range (m + 1), (1 : ℚ) / (j.factorial : ℚ) ≤
        if m = 0 then 1 else 3 - (1 : ℚ) / (2 : ℚ) ^ (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ]
        cases m with
        | zero => simp; norm_num
        | succ m' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel] at ih ⊢
            have hnat : 2 ^ (m' + 1) ≤ (m' + 2).factorial := by
              clear ih hsum1 hterm h1 hk hkpos k
              induction m' with
              | zero => decide
              | succ m' ihm =>
                  rw [Nat.pow_succ, Nat.factorial_succ]
                  have h2 : 2 ≤ m' + 3 := by omega
                  nlinarith
            have h2pow : (2 : ℚ) ^ (m' + 1) ≤ ((m' + 2).factorial : ℚ) := by exact_mod_cast hnat
            have hinv : (1 : ℚ) / ((m' + 2).factorial : ℚ) ≤ (1 : ℚ) / (2 : ℚ) ^ (m' + 1) :=
              one_div_le_one_div_of_le (by positivity) h2pow
            have hhalf : (1 : ℚ) / (2 : ℚ) ^ m' - (1 : ℚ) / (2 : ℚ) ^ (m' + 1) =
                (1 : ℚ) / (2 : ℚ) ^ (m' + 1) := by
              rw [pow_succ]; ring
            linarith
  have hle3 : (if k = 0 then (1 : ℚ) else 3 - (1 : ℚ) / (2 : ℚ) ^ (k - 1)) ≤ 3 := by
    split_ifs
    · norm_num
    · have : (0 : ℚ) ≤ (1 : ℚ) / (2 : ℚ) ^ (k - 1) := by positivity
      linarith
  exact le_trans hsum1 (le_trans (hfact_sum k) hle3)

/-- Pure-rational upper bound `M^M / M! ≤ 3^M` for all `M : Nat`. -/
theorem nat_pow_div_fact_le_three_pow (M : Nat) :
    (M : ℚ) ^ M / (M.factorial : ℚ) ≤ (3 : ℚ) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
      cases M with
      | zero => simp
      | succ M' =>
          have hMpos : (0 : ℚ) < ((M' + 1 : Nat) : ℚ) := by positivity
          have hratio :
              ((M' + 2 : Nat) : ℚ) ^ (M' + 2) / ((M' + 2).factorial : ℚ) =
                (1 + (1 : ℚ) / ((M' + 1 : Nat) : ℚ)) ^ (M' + 1) *
                  (((M' + 1 : Nat) : ℚ) ^ (M' + 1) / ((M' + 1).factorial : ℚ)) := by
            have h1 : ((M' + 2 : Nat) : ℚ) = ((M' + 1 : Nat) : ℚ) + 1 := by push_cast; ring
            have hfac : ((M' + 2).factorial : ℚ) =
                ((M' + 2 : Nat) : ℚ) * ((M' + 1).factorial : ℚ) := by
              have : (M' + 2).factorial = (M' + 2) * (M' + 1).factorial := Nat.factorial_succ _
              exact_mod_cast this
            rw [hfac, pow_succ, h1]
            have hne1 : ((M' + 1 : Nat) : ℚ) ≠ 0 := ne_of_gt hMpos
            have hne2 : (((M' + 1 : Nat) : ℚ) + 1) ≠ 0 := by positivity
            have hne3 : ((M' + 1).factorial : ℚ) ≠ 0 := by positivity
            have hbase : 1 + (1 : ℚ) / ((M' + 1 : Nat) : ℚ) =
                (((M' + 1 : Nat) : ℚ) + 1) / ((M' + 1 : Nat) : ℚ) := by
              field_simp [hne1]
            rw [hbase, div_pow]
            field_simp [hne1, hne2, hne3]
          rw [hratio]
          conv_rhs => rw [pow_succ']
          have h3 := one_add_inv_pow_le_three (M' + 1) (by omega)
          exact mul_le_mul h3 ih (by positivity) (by norm_num)

/-- For all `M d : Nat`, `M^d / d! ≤ M^M / M! ≤ 3^M`. -/
theorem nat_pow_div_fact_le_three_pow_any (M d : Nat) :
    (M : ℚ) ^ d / (d.factorial : ℚ) ≤ (3 : ℚ) ^ M := by
  have hmax : (M : ℚ) ^ d / (d.factorial : ℚ) ≤ (M : ℚ) ^ M / (M.factorial : ℚ) := by
    by_cases hle : d ≤ M
    · have hinc : ∀ k : Nat, d + k ≤ M →
          (M : ℚ) ^ d / (d.factorial : ℚ) ≤ (M : ℚ) ^ (d + k) / ((d + k).factorial : ℚ) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
            intro hdk_le
            have hstep : (M : ℚ) ^ (d + k) / ((d + k).factorial : ℚ) ≤
                (M : ℚ) ^ (d + (k + 1)) / ((d + (k + 1)).factorial : ℚ) := by
              have hfac : ((d + (k + 1)).factorial : ℚ) =
                  ((d + k + 1 : Nat) : ℚ) * ((d + k).factorial : ℚ) := by
                have : (d + (k + 1)).factorial = (d + k + 1) * (d + k).factorial := by
                  rw [show d + (k + 1) = (d + k) + 1 by omega]; exact Nat.factorial_succ _
                exact_mod_cast this
              rw [hfac, show d + (k + 1) = (d + k) + 1 by omega, pow_succ]
              have hden : (0 : ℚ) < ((d + k + 1 : Nat) : ℚ) := by positivity
              have hdk : ((d + k + 1 : Nat) : ℚ) ≤ (M : ℚ) := by
                have : d + k + 1 ≤ M := by omega
                exact_mod_cast this
              have hfacpos : (0 : ℚ) < ((d + k).factorial : ℚ) := by positivity
              rw [div_le_div_iff₀ hfacpos (mul_pos hden hfacpos)]
              have hmul : (M : ℚ) ^ (d + k) * ((d + k + 1 : Nat) : ℚ) ≤
                  (M : ℚ) ^ (d + k) * (M : ℚ) :=
                mul_le_mul_of_nonneg_left hdk (by positivity)
              nlinarith
            exact le_trans (ih (by omega)) hstep
      have hres := hinc (M - d) (by omega)
      rw [Nat.add_sub_of_le hle] at hres
      exact hres
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hle)
      clear hle
      induction k with
      | zero => simp
      | succ k ih =>
          have hstep : (M : ℚ) ^ (M + (k + 1)) / ((M + (k + 1)).factorial : ℚ) ≤
              (M : ℚ) ^ (M + k) / ((M + k).factorial : ℚ) := by
            have hfac : ((M + (k + 1)).factorial : ℚ) =
                ((M + k + 1 : Nat) : ℚ) * ((M + k).factorial : ℚ) := by
              have : (M + (k + 1)).factorial = (M + k + 1) * (M + k).factorial := by
                rw [show M + (k + 1) = (M + k) + 1 by omega]; exact Nat.factorial_succ _
              exact_mod_cast this
            rw [hfac, show M + (k + 1) = (M + k) + 1 by omega, pow_succ]
            have hden : (0 : ℚ) < ((M + k + 1 : Nat) : ℚ) := by positivity
            have hmk : (M : ℚ) ≤ ((M + k + 1 : Nat) : ℚ) := by
              have : M ≤ M + k + 1 := by omega
              exact_mod_cast this
            have hfacpos : (0 : ℚ) < ((M + k).factorial : ℚ) := by positivity
            rw [div_le_div_iff₀ (mul_pos hden hfacpos) hfacpos]
            have hmul : (M : ℚ) ^ (M + k) * (M : ℚ) ≤
                (M : ℚ) ^ (M + k) * ((M + k + 1 : Nat) : ℚ) :=
              mul_le_mul_of_nonneg_left hmk (by positivity)
            nlinarith
          exact le_trans hstep ih
  exact le_trans hmax (nat_pow_div_fact_le_three_pow M)

/-- **Pure-Rational Exponential-Tail Factorial Bound (`pow_div_fact_le_inv_two_pow`):**
For `0 ≤ B ≤ M` (`M : Nat`) and any `s ≥ 4 * M + t`, `B ^ s / s! ≤ 1 / 2 ^ t`. -/
theorem pow_div_fact_le_inv_two_pow {B : ℚ} {M t s : Nat}
    (hB0 : 0 ≤ B) (hBM : B ≤ (M : ℚ)) (hs : 4 * M + t ≤ s) :
    B ^ s / (s.factorial : ℚ) ≤ (1 : ℚ) / (2 : ℚ) ^ t := by
  have hBMpow : B ^ s / (s.factorial : ℚ) ≤ (M : ℚ) ^ s / (s.factorial : ℚ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hB0 hBM s) (by positivity)
  refine le_trans hBMpow ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hs
  -- Step from 2 * M up to 4 * M + t + r: each step multiplies by M / i ≤ 1 / 2.
  have hdecay : ∀ k : Nat,
      (M : ℚ) ^ (2 * M + k) / ((2 * M + k).factorial : ℚ) ≤
        ((M : ℚ) ^ (2 * M) / ((2 * M).factorial : ℚ)) * ((1 : ℚ) / (2 : ℚ) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hstep : (M : ℚ) ^ (2 * M + (k + 1)) / ((2 * M + (k + 1)).factorial : ℚ) ≤
            (1 / 2 : ℚ) * ((M : ℚ) ^ (2 * M + k) / ((2 * M + k).factorial : ℚ)) := by
          have hfac : ((2 * M + (k + 1)).factorial : ℚ) =
              ((2 * M + k + 1 : Nat) : ℚ) * ((2 * M + k).factorial : ℚ) := by
            have : (2 * M + (k + 1)).factorial = (2 * M + k + 1) * (2 * M + k).factorial := by
              rw [show 2 * M + (k + 1) = (2 * M + k) + 1 by omega]; exact Nat.factorial_succ _
            exact_mod_cast this
          rw [hfac, show 2 * M + (k + 1) = (2 * M + k) + 1 by omega, pow_succ]
          have h2M : (2 : ℚ) * (M : ℚ) ≤ ((2 * M + k + 1 : Nat) : ℚ) := by
            have : 2 * M ≤ 2 * M + k + 1 := by omega
            exact_mod_cast this
          have hpos1 : (0 : ℚ) < ((2 * M + k + 1 : Nat) : ℚ) := by positivity
          have hpos2 : (0 : ℚ) < ((2 * M + k).factorial : ℚ) := by positivity
          have hrew : (1 / 2 : ℚ) * ((M : ℚ) ^ (2 * M + k) / ((2 * M + k).factorial : ℚ)) =
              (M : ℚ) ^ (2 * M + k) / (2 * ((2 * M + k).factorial : ℚ)) := by ring
          rw [hrew, div_le_div_iff₀ (mul_pos hpos1 hpos2) (by positivity)]
          have hmul : (M : ℚ) ^ (2 * M + k) * (2 * (M : ℚ)) ≤
              (M : ℚ) ^ (2 * M + k) * ((2 * M + k + 1 : Nat) : ℚ) :=
            mul_le_mul_of_nonneg_left h2M (by positivity)
          nlinarith
        have hpow : (1 : ℚ) / (2 : ℚ) ^ (k + 1) = (1 / 2 : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ k) := by
          rw [pow_succ]; ring
        rw [hpow]
        nlinarith [ih]
  have heq : 4 * M + t + r = 2 * M + (2 * M + t + r) := by omega
  rw [heq]
  have hd := hdecay (2 * M + t + r)
  have h2M_le : (M : ℚ) ^ (2 * M) / ((2 * M).factorial : ℚ) ≤ (3 : ℚ) ^ M :=
    nat_pow_div_fact_le_three_pow_any M (2 * M)
  have h3over4 : (3 : ℚ) ^ M * ((1 : ℚ) / (2 : ℚ) ^ (2 * M + t + r)) ≤ (1 : ℚ) / (2 : ℚ) ^ t := by
    have hpow_split : (2 : ℚ) ^ (2 * M + t + r) = (4 : ℚ) ^ M * (2 : ℚ) ^ t * (2 : ℚ) ^ r := by
      rw [pow_add, pow_add, pow_mul]; norm_num
    rw [hpow_split]
    have h34 : (3 : ℚ) ^ M ≤ (4 : ℚ) ^ M := pow_le_pow_left₀ (by norm_num) (by norm_num) M
    have h1r : (1 : ℚ) ≤ (2 : ℚ) ^ r := by
      have : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
      exact_mod_cast this
    have hpos : (0 : ℚ) < (4 : ℚ) ^ M * (2 : ℚ) ^ t * (2 : ℚ) ^ r := by positivity
    rw [mul_one_div, div_le_div_iff₀ hpos (by positivity)]
    have hmul : (3 : ℚ) ^ M * (1 : ℚ) ≤ (4 : ℚ) ^ M * (2 : ℚ) ^ r :=
      mul_le_mul h34 h1r (by norm_num) (by positivity)
    nlinarith [show (0 : ℚ) < (2 : ℚ) ^ t by positivity]
  exact le_trans hd (le_trans (mul_le_mul_of_nonneg_right h2M_le (by positivity)) h3over4)

/-- Pure-rational cap `2 ^ (4 * M + 2)` bounding `∑_{d < K} S^d / d!` for all `0 ≤ S ≤ M`. -/
def taylorCap (M : Nat) : ℚ := (2 : ℚ) ^ (4 * M + 2)

/-- `taylorCap M` is strictly positive. -/
theorem taylorCap_pos (M : Nat) : 0 < taylorCap M := by
  unfold taylorCap; positivity

/-- **Pure-Rational Exponential Series Bound (`sum_pow_div_fact_le_taylorCap`):**
For `0 ≤ S ≤ M` (`M : Nat`) and ANY truncation `K`, `∑_{d < K} S^d / d! ≤ taylorCap M`. -/
theorem sum_pow_div_fact_le_taylorCap {S : ℚ} {M : Nat} (hS0 : 0 ≤ S) (hSM : S ≤ (M : ℚ))
    (K : Nat) :
    ∑ d ∈ Finset.range K, S ^ d / (d.factorial : ℚ) ≤ taylorCap M := by
  have hle_M : ∑ d ∈ Finset.range K, S ^ d / (d.factorial : ℚ) ≤
      ∑ d ∈ Finset.range (max K (4 * M)), (M : ℚ) ^ d / (d.factorial : ℚ) := by
    refine le_trans (Finset.sum_le_sum fun d _ =>
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hS0 hSM d) (by positivity)) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (le_max_left K (4 * M))) (fun _ _ _ => by positivity)
  refine le_trans hle_M ?_
  obtain ⟨L, hL⟩ := Nat.exists_eq_add_of_le (le_max_right K (4 * M))
  rw [hL, Finset.sum_range_add]
  have hhead : ∑ d ∈ Finset.range (4 * M), (M : ℚ) ^ d / (d.factorial : ℚ) ≤
      (4 * M : ℚ) * (3 : ℚ) ^ M := by
    calc
      ∑ d ∈ Finset.range (4 * M), (M : ℚ) ^ d / (d.factorial : ℚ)
          ≤ ∑ _d ∈ Finset.range (4 * M), (3 : ℚ) ^ M :=
            Finset.sum_le_sum fun d _ => nat_pow_div_fact_le_three_pow_any M d
      _ = (4 * M : ℚ) * (3 : ℚ) ^ M := by simp [Finset.sum_const, nsmul_eq_mul]
  have htail : ∑ d ∈ Finset.range L, (M : ℚ) ^ (4 * M + d) / ((4 * M + d).factorial : ℚ) ≤ 2 := by
    have hgeom : ∀ m : Nat, ∑ d ∈ Finset.range m, (1 : ℚ) / (2 : ℚ) ^ d ≤ 2 := by
      intro m
      have hclose : ∀ m : Nat,
          ∑ d ∈ Finset.range m, (1 : ℚ) / (2 : ℚ) ^ d = 2 - (2 : ℚ) / (2 : ℚ) ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
            rw [Finset.sum_range_succ, ihm, pow_succ]
            ring
      rw [hclose m]
      have : (0 : ℚ) ≤ (2 : ℚ) / (2 : ℚ) ^ m := by positivity
      linarith
    refine le_trans (Finset.sum_le_sum fun d _ => ?_) (hgeom L)
    exact pow_div_fact_le_inv_two_pow (by positivity) le_rfl (le_refl (4 * M + d))
  have hcap : (4 * M : ℚ) * (3 : ℚ) ^ M + 2 ≤ taylorCap M := by
    unfold taylorCap
    clear hhead htail hle_M hL L K hS0 hSM S
    induction M with
    | zero => norm_num
    | succ M ih =>
        have hstep : (4 * (M + 1 : Nat) : ℚ) * (3 : ℚ) ^ (M + 1) + 2 ≤
            16 * ((4 * M : ℚ) * (3 : ℚ) ^ M + 2) := by
          cases M with
          | zero => norm_num
          | succ M' =>
              rw [pow_succ']
              push_cast
              have h3pos : (1 : ℚ) ≤ (3 : ℚ) ^ (M' + 1) := by
                have : 1 ≤ 3 ^ (M' + 1) := Nat.one_le_pow _ _ (by decide)
                exact_mod_cast this
              have hM0 : (0 : ℚ) ≤ (M' : ℚ) := Nat.cast_nonneg M'
              nlinarith
        have hpow : (2 : ℚ) ^ (4 * (M + 1) + 2) = 16 * (2 : ℚ) ^ (4 * M + 2) := by
          rw [show 4 * (M + 1) + 2 = (4 * M + 2) + 4 by omega, pow_add]; ring
        rw [hpow]
        linarith
  linarith

/-- Truncated alternating Taylor polynomial `T_m(S) = ∑_{d = 0}^{m} (-1)^d S^d / d!`. -/
def taylorExpNeg (S : ℚ) (m : Nat) : ℚ :=
  ∑ d ∈ Finset.range (m + 1), (-1 : ℚ) ^ d * (S ^ d / (d.factorial : ℚ))

/-- Exact rational approximation of `∏ (1 - x_i)` by `taylorExpNeg (∑ x_i) (2 * r)`:
for `x_i ∈ [0, 1]` with `S = ∑ x_i ≤ M` and `Q = ∑ x_i^2`,
`|∏ (1 - x_i) - taylorExpNeg S (2 * r)| ≤ S^(2r) / (2r)! + (1/2) * Q * taylorCap M`. -/
theorem prod_one_sub_sub_taylorExpNeg_le (xs : List ℚ) (h01 : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1)
    {M : Nat} (hSM : xs.sum ≤ (M : ℚ)) (r : Nat) :
    |(xs.map (fun x => 1 - x)).prod - taylorExpNeg xs.sum (2 * r)| ≤
      xs.sum ^ (2 * r) / ((2 * r).factorial : ℚ) +
        (1 / 2 : ℚ) * (xs.map (fun x => x ^ 2)).sum * taylorCap M := by
  have hnn : ∀ x ∈ xs, 0 ≤ x := fun x hx => (h01 x hx).1
  have hS0 : 0 ≤ xs.sum := List.sum_nonneg hnn
  have hQ0 : 0 ≤ (xs.map (fun x => x ^ 2)).sum :=
    List.sum_nonneg (by intro q hq; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hq; positivity)
  have hbonf_diff : |bonferroniSum xs (2 * r) - taylorExpNeg xs.sum (2 * r)| ≤
      (1 / 2 : ℚ) * (xs.map (fun x => x ^ 2)).sum * taylorCap M := by
    unfold bonferroniSum taylorExpNeg
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ d ∈ Finset.range (2 * r + 1),
          ((-1 : ℚ) ^ d * elemSymList xs d - (-1 : ℚ) ^ d * (xs.sum ^ d / (d.factorial : ℚ)))|
          ≤ ∑ d ∈ Finset.range (2 * r + 1),
              |(-1 : ℚ) ^ d * elemSymList xs d - (-1 : ℚ) ^ d * (xs.sum ^ d / (d.factorial : ℚ))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ d ∈ Finset.range (2 * r + 1),
              (xs.sum ^ d / (d.factorial : ℚ) - elemSymList xs d) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            have hrew : (-1 : ℚ) ^ d * elemSymList xs d - (-1 : ℚ) ^ d * (xs.sum ^ d / (d.factorial : ℚ)) =
                -((-1 : ℚ) ^ d) * (xs.sum ^ d / (d.factorial : ℚ) - elemSymList xs d) := by ring
            rw [hrew, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (pow_div_fact_sub_elemSymList_bounds xs hnn d).1]
      _ ≤ (1 / 2 : ℚ) * (xs.map (fun x => x ^ 2)).sum *
              ∑ d ∈ Finset.range (2 * r + 1), xs.sum ^ d / (d.factorial : ℚ) := by
            have hsplit : ∑ d ∈ Finset.range (2 * r + 1),
                (xs.sum ^ d / (d.factorial : ℚ) - elemSymList xs d) ≤
                ∑ d ∈ Finset.range (2 * r + 1),
                  (if 2 ≤ d then
                    (1 / 2 : ℚ) * (xs.map (fun x => x ^ 2)).sum *
                      (xs.sum ^ (d - 2) / ((d - 2).factorial : ℚ))
                   else 0) := by
              refine Finset.sum_le_sum fun d _ => ?_
              by_cases hd : 2 ≤ d
              · simp only [hd, ↓reduceIte]
                have hb := (pow_div_fact_sub_elemSymList_bounds xs hnn d).2 hd
                rw [mul_div_assoc] at hb
                exact hb
              · simp only [hd, ↓reduceIte]
                have hd01 : d = 0 ∨ d = 1 := by omega
                rcases hd01 with rfl | rfl
                · simp [elemSymList]
                · simp [elemSymList_one]
            refine le_trans hsplit ?_
            cases r with
            | zero =>
                simp; positivity
            | succ r' =>
                have hreidx : ∑ d ∈ Finset.range (2 * (r' + 1) + 1),
                    (if 2 ≤ d then
                      (1 / 2 : ℚ) * (xs.map (fun x => x ^ 2)).sum *
                        (xs.sum ^ (d - 2) / ((d - 2).factorial : ℚ))
                     else 0) =
                    (1 / 2 : ℚ) * (xs.map (fun x => x ^ 2)).sum *
                      ∑ k ∈ Finset.range (2 * r' + 1), xs.sum ^ k / (k.factorial : ℚ) := by
                  rw [show 2 * (r' + 1) + 1 = (2 * r' + 1) + 1 + 1 by omega]
                  rw [Finset.sum_range_succ', Finset.sum_range_succ']
                  simp only [show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega, ↓reduceIte,
                    add_zero, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  have hk2 : 2 ≤ k + 1 + 1 := by omega
                  have hsub : k + 1 + 1 - 2 = k := by omega
                  simp [hk2, hsub]
                rw [hreidx]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
      _ ≤ (1 / 2 : ℚ) * (xs.map (fun x => x ^ 2)).sum * taylorCap M :=
            mul_le_mul_of_nonneg_left (sum_pow_div_fact_le_taylorCap hS0 hSM _) (by positivity)
  have hprod_le : (xs.map (fun x => 1 - x)).prod ≤ bonferroniSum xs (2 * r) :=
    bonferroni_even_ge xs h01 r
  have hprod_ge : bonferroniSum xs (2 * r) - elemSymList xs (2 * r) ≤ (xs.map (fun x => 1 - x)).prod := by
    cases r with
    | zero =>
        simp only [Nat.mul_zero, bonferroniSum, Nat.zero_add, Finset.sum_range_one, pow_zero,
          elemSymList_zero, one_mul, sub_self]
        have h01' : ∀ q ∈ xs.map (fun x => 1 - x), 0 ≤ q := by
          intro q hq
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
          linarith [(h01 x hx).2]
        exact List.prod_nonneg h01'
    | succ r' =>
        have hlo := bonferroni_odd_le xs h01 r'
        have hgap := bonferroniSum_even_sub_odd xs r'
        rw [show 2 * (r' + 1) = 2 * r' + 2 by omega]
        linarith
  have he_le : elemSymList xs (2 * r) ≤ xs.sum ^ (2 * r) / ((2 * r).factorial : ℚ) :=
    elemSymList_le_pow_div_fact xs hnn (2 * r)
  have h1 : |(xs.map (fun x => 1 - x)).prod - bonferroniSum xs (2 * r)| ≤
      xs.sum ^ (2 * r) / ((2 * r).factorial : ℚ) := by
    rw [abs_le]
    constructor <;> linarith
  have htri : |(xs.map (fun x => 1 - x)).prod - taylorExpNeg xs.sum (2 * r)| ≤
      |(xs.map (fun x => 1 - x)).prod - bonferroniSum xs (2 * r)| +
      |bonferroniSum xs (2 * r) - taylorExpNeg xs.sum (2 * r)| := by
    have : (xs.map (fun x => 1 - x)).prod - taylorExpNeg xs.sum (2 * r) =
        ((xs.map (fun x => 1 - x)).prod - bonferroniSum xs (2 * r)) +
        (bonferroniSum xs (2 * r) - taylorExpNeg xs.sum (2 * r)) := by ring
    rw [this]; exact abs_add_le _ _
  linarith

/-- Lipschitz bound for `taylorExpNeg`: for `0 ≤ S, μ ≤ M`,
`|taylorExpNeg S m - taylorExpNeg μ m| ≤ |S - μ| * taylorCap M`. -/
theorem abs_taylorExpNeg_sub_le {S μ : ℚ} {M : Nat}
    (hS0 : 0 ≤ S) (hμ0 : 0 ≤ μ) (hSM : S ≤ (M : ℚ)) (hμM : μ ≤ (M : ℚ)) (m : Nat) :
    |taylorExpNeg S m - taylorExpNeg μ m| ≤ |S - μ| * taylorCap M := by
  unfold taylorExpNeg
  rw [← Finset.sum_sub_distrib]
  have hpow_lip : ∀ d : Nat, |S ^ (d + 1) - μ ^ (d + 1)| ≤
      ((d + 1 : Nat) : ℚ) * (M : ℚ) ^ d * |S - μ| := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
        have hdecomp : S ^ (d + 2) - μ ^ (d + 2) =
            S * (S ^ (d + 1) - μ ^ (d + 1)) + μ ^ (d + 1) * (S - μ) := by ring
        rw [hdecomp]
        have h1 : |S * (S ^ (d + 1) - μ ^ (d + 1))| ≤ (M : ℚ) * (((d + 1 : Nat) : ℚ) * (M : ℚ) ^ d * |S - μ|) := by
          rw [abs_mul, abs_of_nonneg hS0]
          exact mul_le_mul hSM ih (abs_nonneg _) (by positivity)
        have h2 : |μ ^ (d + 1) * (S - μ)| ≤ (M : ℚ) ^ (d + 1) * |S - μ| := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hμ0 _)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hμ0 hμM _) (abs_nonneg _)
        have htri := abs_add_le (S * (S ^ (d + 1) - μ ^ (d + 1))) (μ ^ (d + 1) * (S - μ))
        have hrhs : (M : ℚ) * (((d + 1 : Nat) : ℚ) * (M : ℚ) ^ d * |S - μ|) +
            (M : ℚ) ^ (d + 1) * |S - μ| =
            ((d + 2 : Nat) : ℚ) * (M : ℚ) ^ (d + 1) * |S - μ| := by
          rw [pow_succ']; push_cast; ring
        linarith
  calc
    |∑ d ∈ Finset.range (m + 1),
        ((-1 : ℚ) ^ d * (S ^ d / (d.factorial : ℚ)) - (-1 : ℚ) ^ d * (μ ^ d / (d.factorial : ℚ)))|
        ≤ ∑ d ∈ Finset.range (m + 1),
            |(-1 : ℚ) ^ d * (S ^ d / (d.factorial : ℚ)) - (-1 : ℚ) ^ d * (μ ^ d / (d.factorial : ℚ))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ Finset.range (m + 1), |S ^ d - μ ^ d| / (d.factorial : ℚ) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          have hrew : (-1 : ℚ) ^ d * (S ^ d / (d.factorial : ℚ)) -
              (-1 : ℚ) ^ d * (μ ^ d / (d.factorial : ℚ)) =
              (-1 : ℚ) ^ d * ((S ^ d - μ ^ d) / (d.factorial : ℚ)) := by ring
          have hfpos : (0 : ℚ) < (d.factorial : ℚ) := by positivity
          rw [hrew, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div,
            abs_of_pos hfpos]
    _ ≤ |S - μ| * ∑ d ∈ Finset.range m, (M : ℚ) ^ d / (d.factorial : ℚ) := by
          rw [Finset.sum_range_succ']
          simp only [pow_zero, sub_self, abs_zero, zero_div, add_zero, Finset.mul_sum]
          refine Finset.sum_le_sum fun d _ => ?_
          have hfac : ((d + 1).factorial : ℚ) = ((d + 1 : Nat) : ℚ) * (d.factorial : ℚ) := by
            exact_mod_cast Nat.factorial_succ d
          rw [hfac]
          have hlip := hpow_lip d
          have hne : ((d + 1 : Nat) : ℚ) ≠ 0 := by positivity
          have hfne : (d.factorial : ℚ) ≠ 0 := by positivity
          calc
            |S ^ (d + 1) - μ ^ (d + 1)| / (((d + 1 : Nat) : ℚ) * (d.factorial : ℚ))
                ≤ (((d + 1 : Nat) : ℚ) * (M : ℚ) ^ d * |S - μ|) /
                    (((d + 1 : Nat) : ℚ) * (d.factorial : ℚ)) :=
                  div_le_div_of_nonneg_right hlip (by positivity)
            _ = |S - μ| * ((M : ℚ) ^ d / (d.factorial : ℚ)) := by
                  field_simp [hne, hfne]
    _ ≤ |S - μ| * taylorCap M :=
          mul_le_mul_of_nonneg_left
            (sum_pow_div_fact_le_taylorCap (by positivity) le_rfl m) (abs_nonneg _)

/-- Elementary rational product inequality: `1 + ∑ p_i ≤ ∏ (1 + p_i)` for `p_i ≥ 0`. -/
theorem one_add_sum_le_prod_one_add (ps : List ℚ) (hnn : ∀ p ∈ ps, 0 ≤ p) :
    1 + ps.sum ≤ (ps.map (fun p => 1 + p)).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      have hp := hnn p List.mem_cons_self
      have hps := fun q hq => hnn q (List.mem_cons_of_mem p hq)
      have hih := ih hps
      have hsum : 0 ≤ ps.sum := List.sum_nonneg hps
      simp only [List.sum_cons, List.map_cons, List.prod_cons]
      nlinarith

/-- Elementary rational product inequality: `(∏ (1 - p_i)) * (1 + ∑ p_i) ≤ 1` for `p_i ∈ [0, 1]`. -/
theorem prod_one_sub_mul_one_add_sum_le_one (ps : List ℚ) (h01 : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    (ps.map (fun p => 1 - p)).prod * (1 + ps.sum) ≤ 1 := by
  have hprod_le : (ps.map (fun p => 1 - p)).prod * (ps.map (fun p => 1 + p)).prod ≤ 1 := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
        have hp := h01 p List.mem_cons_self
        have hps := fun q hq => h01 q (List.mem_cons_of_mem p hq)
        have hih := ih hps
        have h1 : (1 - p) * (1 + p) ≤ 1 := by nlinarith [hp.1]
        have h2 : 0 ≤ (ps.map (fun q => 1 - q)).prod :=
          List.prod_nonneg (by intro q hq; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq; linarith [(hps r hr).2])
        have h3 : 0 ≤ (ps.map (fun q => 1 + q)).prod :=
          List.prod_nonneg (by intro q hq; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq; linarith [(hps r hr).1])
        simp only [List.map_cons, List.prod_cons]
        have hrew : (1 - p) * (ps.map (fun q => 1 - q)).prod *
            ((1 + p) * (ps.map (fun q => 1 + q)).prod) =
            ((1 - p) * (1 + p)) * ((ps.map (fun q => 1 - q)).prod * (ps.map (fun q => 1 + q)).prod) := by
          ring
        rw [hrew]
        have h23 : 0 ≤ (ps.map (fun q => 1 - q)).prod * (ps.map (fun q => 1 + q)).prod :=
          mul_nonneg h2 h3
        nlinarith [hp.1, hp.2]
  have hsub_nn : 0 ≤ (ps.map (fun p => 1 - p)).prod :=
    List.prod_nonneg (by intro q hq; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq; linarith [(h01 r hr).2])
  exact le_trans (mul_le_mul_of_nonneg_left
    (one_add_sum_le_prod_one_add ps (fun p hp => (h01 p hp).1)) hsub_nn) hprod_le

/-- Split a list of values `≤ 1/2` with sum `≥ B` into a prefix with sum in `[B, B + 1/2]` and suffix. -/
theorem list_split_prefix_weight (ps : List ℚ) (hbound : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1 / 2)
    {B : ℚ} (hB0 : 0 ≤ B) (hge : B ≤ ps.sum) :
    ∃ pre suf : List ℚ, ps = pre ++ suf ∧ B ≤ pre.sum ∧ pre.sum ≤ B + 1 / 2 := by
  induction ps generalizing B with
  | nil =>
      simp only [List.sum_nil] at hge
      exact ⟨[], [], rfl, by simp; linarith, by simp; linarith⟩
  | cons p ps ih =>
      have hp := hbound p List.mem_cons_self
      have hps : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1 / 2 := fun q hq => hbound q (List.mem_cons_of_mem p hq)
      by_cases hBp : B ≤ p
      · exact ⟨[p], ps, rfl, by simpa using hBp, by simp; linarith [hp.2]⟩
      · have hB'0 : 0 ≤ B - p := by linarith
        have hge' : B - p ≤ ps.sum := by simp only [List.sum_cons] at hge; linarith
        obtain ⟨pre, suf, heq, hlo, hhi⟩ := ih hps hB'0 hge'
        refine ⟨p :: pre, suf, by simp [heq], ?_, ?_⟩
        · simp only [List.sum_cons]; linarith
        · simp only [List.sum_cons]; linarith

/-- **Pure-Rational Product Decay (`prod_one_sub_le_inv_two_pow_of_weight`):**
If every `p ∈ ps` satisfies `0 ≤ p ≤ 1/2` and `2 * t ≤ ps.sum`, then `∏ (1 - p) ≤ 1 / 2 ^ t`. -/
theorem prod_one_sub_le_inv_two_pow_of_weight (ps : List ℚ)
    (hbound : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1 / 2) (t : Nat) (hge : 2 * (t : ℚ) ≤ ps.sum) :
    (ps.map (fun p => 1 - p)).prod ≤ (1 : ℚ) / (2 : ℚ) ^ t := by
  induction t generalizing ps with
  | zero =>
      simp only [pow_zero, div_one]
      have hle1 : ∀ q ∈ ps.map (fun p => 1 - p), 0 ≤ q ∧ q ≤ 1 := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        constructor <;> linarith [(hbound p hp).1, (hbound p hp).2]
      clear hge hbound
      induction ps with
      | nil => simp
      | cons p ps ih =>
          simp only [List.map_cons, List.prod_cons]
          have h1 := hle1 (1 - p) (by simp)
          have h2 := ih (fun q hq => hle1 q (by simp [hq]))
          have hnn : 0 ≤ (ps.map (fun r => 1 - r)).prod :=
            List.prod_nonneg (fun q hq => (hle1 q (by simp [hq])).1)
          nlinarith
  | succ t ih =>
      have hge1 : (1 : ℚ) ≤ ps.sum := by push_cast at hge; linarith
      obtain ⟨pre, suf, heq, hpre_lo, hpre_hi⟩ :=
        list_split_prefix_weight ps hbound (by norm_num) hge1
      have hpre_b : ∀ p ∈ pre, 0 ≤ p ∧ p ≤ 1 := fun p hp => by
        have hm := hbound p (by rw [heq]; exact List.mem_append_left suf hp)
        exact ⟨hm.1, by linarith [hm.2]⟩
      have hsuf_b : ∀ p ∈ suf, 0 ≤ p ∧ p ≤ 1 / 2 := fun p hp =>
        hbound p (by rw [heq]; exact List.mem_append_right pre hp)
      have hpre_prod : (pre.map (fun p => 1 - p)).prod ≤ 1 / 2 := by
        have hm := prod_one_sub_mul_one_add_sum_le_one pre hpre_b
        have hnn : 0 ≤ (pre.map (fun p => 1 - p)).prod :=
          List.prod_nonneg (by intro q hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; linarith [(hpre_b p hp).2])
        nlinarith
      have hsuf_sum : 2 * (t : ℚ) ≤ suf.sum := by
        have htot : ps.sum = pre.sum + suf.sum := by rw [heq, List.sum_append]
        push_cast at hge
        linarith
      have hsuf_prod := ih suf hsuf_b hsuf_sum
      have hsuf_nn : 0 ≤ (suf.map (fun p => 1 - p)).prod :=
        List.prod_nonneg (by intro q hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; linarith [(hsuf_b p hp).2])
      rw [heq, List.map_append, List.prod_append, pow_succ']
      have hrew : (1 : ℚ) / (2 * (2 : ℚ) ^ t) = (1 / 2 : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ t) := by ring
      rw [hrew]
      exact mul_le_mul hpre_prod hsuf_prod hsuf_nn (by norm_num)

/-- **Minimal Bounded-Weight Prefix Extraction (`rocnf_prefix_of_weight_ge`):**
If every clause of `f : ROCNF n` is nonempty (`1 ≤ c.width`) and `B ≤ f.weight` (`0 ≤ B`), then
there exists an `ROCNF n` `f'` whose clause list is a prefix of `f.clauses`, satisfying
`B ≤ f'.weight ≤ B + 1/2`, `f'.clauses.length ≤ f.clauses.length`, and `∀ x, f.evalQ x ≤ f'.evalQ x`. -/
theorem rocnf_prefix_of_weight_ge {n : Nat} (f : ROCNF n)
    (hne : ∀ c ∈ f.clauses, 1 ≤ c.width) {B : ℚ} (hB0 : 0 ≤ B) (hge : B ≤ f.weight) :
    ∃ f' : ROCNF n,
      B ≤ f'.weight ∧ f'.weight ≤ B + 1 / 2 ∧
      f'.clauses.length ≤ f.clauses.length ∧
      (∀ c ∈ f'.clauses, c ∈ f.clauses) ∧
      (∀ x : Fin n → Bool, f.evalQ x ≤ f'.evalQ x) := by
  have haux : ∀ (cs : List (ROClause n)),
      cs.Pairwise (fun c₁ c₂ => Disjoint c₁.vars c₂.vars) →
      (∀ c ∈ cs, 1 ≤ c.width) →
      ∀ (B : ℚ), 0 ≤ B → B ≤ (cs.map (fun c => (1 : ℚ) / (2 : ℚ) ^ c.width)).sum →
      ∃ pre : List (ROClause n), pre.Sublist cs ∧
        B ≤ (pre.map (fun c => (1 : ℚ) / (2 : ℚ) ^ c.width)).sum ∧
        (pre.map (fun c => (1 : ℚ) / (2 : ℚ) ^ c.width)).sum ≤ B + 1 / 2 := by
    intro cs
    induction cs with
    | nil =>
        intro _ _ B hB0 hge
        simp only [List.map_nil, List.sum_nil] at hge
        exact ⟨[], List.Sublist.slnil, by simp; linarith, by simp; linarith⟩
    | cons c cs ih =>
        intro hpw hpos B hB0 hge
        have hpw' := (List.pairwise_cons.mp hpw).2
        have hpos' : ∀ d ∈ cs, 1 ≤ d.width := fun d hd => hpos d (List.mem_cons_of_mem c hd)
        have hc1 : 1 ≤ c.width := hpos c List.mem_cons_self
        have hcw_le : (1 : ℚ) / (2 : ℚ) ^ c.width ≤ 1 / 2 := by
          have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ c.width := by
            have : 2 ^ 1 ≤ 2 ^ c.width := Nat.pow_le_pow_right (by decide) hc1
            exact_mod_cast this
          exact one_div_le_one_div_of_le (by norm_num) h2
        by_cases hBc : B ≤ (1 : ℚ) / (2 : ℚ) ^ c.width
        · refine ⟨[c], List.Sublist.cons_cons c (List.nil_sublist cs), by simpa using hBc, ?_⟩
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          linarith
        · have hB'0 : 0 ≤ B - (1 : ℚ) / (2 : ℚ) ^ c.width := by linarith
          have hge' : B - (1 : ℚ) / (2 : ℚ) ^ c.width ≤
              (cs.map (fun d => (1 : ℚ) / (2 : ℚ) ^ d.width)).sum := by
            simp only [List.map_cons, List.sum_cons] at hge; linarith
          obtain ⟨pre, hsub, hlo, hhi⟩ := ih hpw' hpos' _ hB'0 hge'
          refine ⟨c :: pre, List.Sublist.cons_cons c hsub, ?_, ?_⟩
          · simp only [List.map_cons, List.sum_cons]; linarith
          · simp only [List.map_cons, List.sum_cons]; linarith
  obtain ⟨pre, hsub, hlo, hhi⟩ := haux f.clauses f.disjoint_clauses hne B hB0 hge
  let f' : ROCNF n := ⟨pre, f.disjoint_clauses.sublist hsub⟩
  refine ⟨f', hlo, hhi, hsub.length_le, fun c hc => hsub.subset hc, fun x => ?_⟩
  unfold ROCNF.evalQ ROCNF.eval
  by_cases h : f.clauses.all (fun c => c.eval x) = true
  · have h' : f'.clauses.all (fun c => c.eval x) = true :=
      List.all_eq_true.mpr fun c hc => (List.all_eq_true.mp h) c (hsub.subset hc)
    simp [h, h']
  · have hf : f.clauses.all (fun c => c.eval x) = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> norm_num

/-- Uniform acceptance decay of a high-weight `ROCNF`: if every clause is nonempty (`1 ≤ c.width`)
and `2 * t ≤ f.weight`, then `expect (unifDist _) f.evalQ ≤ 1 / 2 ^ t`. -/
theorem rocnf_expect_unif_le_inv_two_pow_of_weight {n t : Nat} (f : ROCNF n)
    (hne : ∀ c ∈ f.clauses, 1 ≤ c.width) (hwt : 2 * (t : ℚ) ≤ f.weight) :
    expect (unifDist (Fin n → Bool)) f.evalQ ≤ (1 : ℚ) / (2 : ℚ) ^ t := by
  have hpeq : expect (unifDist (Fin n → Bool)) f.evalQ =
      probEvent (unifDist (Fin n → Bool)) f.eval :=
    (probEvent_eq_expect_ite (unifDist (Fin n → Bool)) f.eval).symm
  rw [hpeq, rocnf_expect_unif]
  have hbd : ∀ p ∈ f.clauses.map (fun c => (1 : ℚ) / (2 : ℚ) ^ c.width),
      0 ≤ p ∧ p ≤ 1 / 2 := by
    intro p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    have hc1 : 1 ≤ c.width := hne c hc
    have h2nat : 2 ≤ 2 ^ c.width := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) hc1
      simpa using this
    have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ c.width := by exact_mod_cast h2nat
    have h2pos : (0 : ℚ) < 2 := by norm_num
    exact ⟨div_nonneg zero_le_one (pow_nonneg (le_of_lt h2pos) _), one_div_le_one_div_of_le h2pos h2⟩
  have hmap : (f.clauses.map (fun c => 1 - (1 : ℚ) / (2 : ℚ) ^ c.width)).prod =
      ((f.clauses.map (fun c => (1 : ℚ) / (2 : ℚ) ^ c.width)).map (fun p => 1 - p)).prod := by
    rw [List.map_map]; rfl
  rw [hmap]
  exact prod_one_sub_le_inv_two_pow_of_weight _ hbd t (by unfold ROCNF.weight at hwt; exact hwt)

end BonferroniAndWeight

/-! ## Section 2: Bonferroni Fooling for Bounded-Clause, Restricted, & High-Weight `ROCNF`s -/

section BonferroniFooling

/-- Pointwise evaluation of `elemSymList` on a list of coordinate-annotated functions. -/
def elemSymFun {n : Nat} (fs : List (Finset (Fin n) × ((Fin n → Bool) → ℚ))) (d : Nat)
    (x : Fin n → Bool) : ℚ :=
  elemSymList (fs.map (fun p => p.2 x)) d

/-- Exact uniform expectation and Fourier `L₁` upper bound for `elemSymFun fs d` when the
functions in `fs` depend on pairwise disjoint coordinate sets and have `fourierL1 ≤ 1`. -/
theorem elemSymFun_disjoint_expect_and_fourierL1 {n : Nat}
    (fs : List (Finset (Fin n) × ((Fin n → Bool) → ℚ)))
    (hdep : ∀ p ∈ fs, DependsOnlyOn p.1 p.2)
    (hpw : fs.Pairwise (fun p q => Disjoint p.1 q.1))
    (hl1 : ∀ p ∈ fs, fourierL1 p.2 ≤ 1) (d : Nat) :
    expect (unifDist (Fin n → Bool)) (elemSymFun fs d) =
      elemSymList (fs.map (fun p => expect (unifDist (Fin n → Bool)) p.2)) d ∧
    fourierL1 (elemSymFun fs d) ≤ (Nat.choose fs.length d : ℚ) := by
  have haux : ∀ (gs : List (Finset (Fin n) × ((Fin n → Bool) → ℚ))),
      (∀ p ∈ gs, DependsOnlyOn p.1 p.2) →
      gs.Pairwise (fun p q => Disjoint p.1 q.1) →
      (∀ p ∈ gs, fourierL1 p.2 ≤ 1) →
      ∀ d : Nat,
        DependsOnlyOn (gs.foldr (fun q acc => q.1 ∪ acc) ∅) (elemSymFun gs d) ∧
        expect (unifDist (Fin n → Bool)) (elemSymFun gs d) =
          elemSymList (gs.map (fun p => expect (unifDist (Fin n → Bool)) p.2)) d ∧
        fourierL1 (elemSymFun gs d) ≤ (Nat.choose gs.length d : ℚ) := by
    intro gs
    induction gs with
    | nil =>
        intro _ _ _ d
        cases d with
        | zero =>
            refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
            · unfold elemSymFun elemSymList expect
              simp [(unifDist (Fin n → Bool)).sum_one]
            · unfold elemSymFun elemSymList
              simp [fourierL1_const]
        | succ d =>
            refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
            · unfold elemSymFun elemSymList expect; simp
            · unfold elemSymFun elemSymList; simp [fourierL1_const]
    | cons p ps ih =>
        intro hdep hpw hl1 d
        obtain ⟨hdisj, hpw'⟩ := List.pairwise_cons.mp hpw
        have hp_dep := hdep p List.mem_cons_self
        have hps_dep := fun q hq => hdep q (List.mem_cons_of_mem p hq)
        have hp_l1 := hl1 p List.mem_cons_self
        have hps_l1 := fun q hq => hl1 q (List.mem_cons_of_mem p hq)
        cases d with
        | zero =>
            refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
            · unfold elemSymFun elemSymList expect
              simp [(unifDist (Fin n → Bool)).sum_one]
            · unfold elemSymFun elemSymList
              simp [fourierL1_const]
        | succ d =>
            obtain ⟨ihdep1, ihE1, ihL1⟩ := ih hps_dep hpw' hps_l1 (d + 1)
            obtain ⟨ihdep0, ihE0, ihL0⟩ := ih hps_dep hpw' hps_l1 d
            have hdisjU : ∀ (qs : List (Finset (Fin n) × ((Fin n → Bool) → ℚ))),
                (∀ q ∈ qs, Disjoint p.1 q.1) →
                Disjoint p.1 (qs.foldr (fun q acc => q.1 ∪ acc) ∅) := by
              intro qs
              induction qs with
              | nil => intro _; simp
              | cons q qs ihq =>
                  intro hq
                  simp only [List.foldr_cons]
                  exact Finset.disjoint_union_right.mpr
                    ⟨hq q List.mem_cons_self, ihq (fun r hr => hq r (List.mem_cons_of_mem q hr))⟩
            have hdU := hdisjU ps hdisj
            have hfun : elemSymFun (p :: ps) (d + 1) =
                fun x => elemSymFun ps (d + 1) x + p.2 x * elemSymFun ps d x := by
              funext x; rfl
            refine ⟨?_, ?_, ?_⟩
            · intro x y hxy
              rw [hfun]
              dsimp only
              have h1 := ihdep1 x y (fun i hi => hxy i (Finset.mem_union_right _ hi))
              have h2 := hp_dep x y (fun i hi => hxy i (Finset.mem_union_left _ hi))
              have h3 := ihdep0 x y (fun i hi => hxy i (Finset.mem_union_right _ hi))
              rw [h1, h2, h3]
            · rw [hfun]
              have hadd : expect (unifDist (Fin n → Bool))
                  (fun x => elemSymFun ps (d + 1) x + p.2 x * elemSymFun ps d x) =
                  expect (unifDist (Fin n → Bool)) (elemSymFun ps (d + 1)) +
                  expect (unifDist (Fin n → Bool)) (fun x => p.2 x * elemSymFun ps d x) := by
                unfold expect
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun x _ => by ring
              rw [hadd, expect_mul_disjoint_unif hdU hp_dep ihdep0, ihE1, ihE0]
              rfl
            · rw [hfun]
              have htri := fourierL1_add_le (elemSymFun ps (d + 1)) (fun x => p.2 x * elemSymFun ps d x)
              rw [fourierL1_mul_disjoint hdU hp_dep ihdep0] at htri
              have hmul : fourierL1 p.2 * fourierL1 (elemSymFun ps d) ≤
                  1 * (Nat.choose ps.length d : ℚ) :=
                mul_le_mul hp_l1 ihL0 (fourierL1_nonneg _) zero_le_one
              simp only [List.length_cons, Nat.choose_succ_succ, Nat.cast_add]
              linarith
  have h := haux fs hdep hpw hl1 d
  exact ⟨h.2.1, h.2.2⟩

/-- Exact `k`-wise expectation preservation for `elemSymFun fs d`: if every function in `fs`
depends on at most `W` variables and `D` is `(d * W)`-wise independent, then
`𝔼_D[elemSymFun fs d] = 𝔼_U[elemSymFun fs d]`. -/
theorem elemSymFun_disjoint_kWise_expect {n W k : Nat} {D : Dist (Fin n → Bool)}
    (hD : IsKWiseIndep D k)
    (fs : List (Finset (Fin n) × ((Fin n → Bool) → ℚ)))
    (hdep : ∀ p ∈ fs, DependsOnlyOn p.1 p.2)
    (hcard : ∀ p ∈ fs, p.1.card ≤ W) :
    ∀ (d : Nat) (U : Finset (Fin n)) (g : (Fin n → Bool) → ℚ),
      DependsOnlyOn U g → U.card + d * W ≤ k →
      expect D (fun x => g x * elemSymFun fs d x) =
        expect (unifDist (Fin n → Bool)) (fun x => g x * elemSymFun fs d x) := by
  induction fs with
  | nil =>
      intro d U g hg hUk
      cases d with
      | zero =>
          have hfun : (fun x : Fin n → Bool => g x * elemSymFun [] 0 x) = g := by
            funext x; simp [elemSymFun, elemSymList]
          rw [hfun]
          exact isKWiseIndep_expect_eq_unif hD (by omega) hg
      | succ d =>
          have hfun : (fun x : Fin n → Bool => g x * elemSymFun [] (d + 1) x) = fun _ => 0 := by
            funext x; simp [elemSymFun, elemSymList]
          rw [hfun]
          unfold expect; simp
  | cons p ps ih =>
      intro d U g hg hUk
      have hp_dep := hdep p List.mem_cons_self
      have hps_dep := fun q hq => hdep q (List.mem_cons_of_mem p hq)
      have hp_card := hcard p List.mem_cons_self
      have hps_card := fun q hq => hcard q (List.mem_cons_of_mem p hq)
      cases d with
      | zero =>
          have hfun : (fun x : Fin n → Bool => g x * elemSymFun (p :: ps) 0 x) = g := by
            funext x; simp [elemSymFun, elemSymList]
          rw [hfun]
          exact isKWiseIndep_expect_eq_unif hD (by omega) hg
      | succ d =>
          have hsplit : (fun x : Fin n → Bool => g x * elemSymFun (p :: ps) (d + 1) x) =
              fun x => g x * elemSymFun ps (d + 1) x + (g x * p.2 x) * elemSymFun ps d x := by
            funext x; simp only [elemSymFun, List.map_cons, elemSymList]; ring
          have hlin : ∀ (P : Dist (Fin n → Bool)) (A B : (Fin n → Bool) → ℚ),
              expect P (fun x => A x + B x) = expect P A + expect P B := by
            intro P A B; unfold expect; rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => by ring
          rw [hsplit, hlin D, hlin (unifDist (Fin n → Bool))]
          have h1 := ih hps_dep hps_card (d + 1) U g hg hUk
          have hgp_dep : DependsOnlyOn (U ∪ p.1) (fun x => g x * p.2 x) := fun x y hxy => by
            dsimp only
            rw [hg x y (fun i hi => hxy i (Finset.mem_union_left _ hi)),
                hp_dep x y (fun i hi => hxy i (Finset.mem_union_right _ hi))]
          have hUp_card : (U ∪ p.1).card + d * W ≤ k := by
            have hle := Finset.card_union_le U p.1
            have hmul : (d + 1) * W = d * W + W := by ring
            omega
          have h2 := ih hps_dep hps_card d (U ∪ p.1) (fun x => g x * p.2 x) hgp_dep hUp_card
          rw [h1, h2]

/-- Elementary binomial sum bound `∑_{d = 0}^{m} choose M d ≤ (M + 1)^m`. -/
theorem sum_choose_le_succ_pow (M m : Nat) :
    ∑ d ∈ Finset.range (m + 1), (Nat.choose M d : ℚ) ≤ ((M + 1 : Nat) : ℚ) ^ m := by
  have hnat : ∀ d : Nat, Nat.choose M d ≤ M ^ d := by
    intro d
    induction d generalizing M with
    | zero => simp
    | succ d ih =>
        have h1 := Nat.descFactorial_le_pow M (d + 1)
        have h2 : Nat.choose M (d + 1) * (d + 1).factorial = M.descFactorial (d + 1) := by
          rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose M (d + 1)).symm
        have hpos : 1 ≤ (d + 1).factorial := Nat.factorial_pos _
        nlinarith
  have hsum : ∑ d ∈ Finset.range (m + 1), (Nat.choose M d : ℚ) ≤
      ∑ d ∈ Finset.range (m + 1), (M : ℚ) ^ d :=
    Finset.sum_le_sum fun d _ => by exact_mod_cast hnat d
  refine le_trans hsum ?_
  have hbin : ((M + 1 : Nat) : ℚ) ^ m = ∑ d ∈ Finset.range (m + 1), (Nat.choose m d : ℚ) * (M : ℚ) ^ d := by
    rw [show ((M + 1 : Nat) : ℚ) = (M : ℚ) + 1 by push_cast; ring, add_pow]
    refine Finset.sum_congr rfl fun d _ => by simp [mul_comm]
  rw [hbin]
  refine Finset.sum_le_sum fun d hd => ?_
  have hle : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have h1 : (1 : ℚ) ≤ (Nat.choose m d : ℚ) := by exact_mod_cast Nat.choose_pos hle
  nlinarith [show (0 : ℚ) ≤ (M : ℚ) ^ d by positivity]

/-- **Bonferroni Small-Bias Fooling Theorem for Pairwise-Disjoint Products
(`bonferroni_epsBiased_prod_fooling`):**
For any list `fs` of `≤ M` pairwise variable-disjoint `[0, 1]`-valued functions with
`fourierL1 ≤ 1` and total uniform weight `∑ 𝔼_U[f_i] ≤ BNat`, any `δ`-biased distribution `D`
fools `∏ (1 - f_i)` to error at most `1 / 2 ^ t + 2 * δ * (M + 1) ^ (4 * BNat + t + 2)`. -/
theorem bonferroni_epsBiased_prod_fooling {n M BNat t : Nat} {D : Dist (Fin n → Bool)} {δ : ℚ}
    (hD : IsEpsBiased D δ) (hδ : 0 ≤ δ)
    (fs : List (Finset (Fin n) × ((Fin n → Bool) → ℚ)))
    (hdep : ∀ p ∈ fs, DependsOnlyOn p.1 p.2)
    (hpw : fs.Pairwise (fun p q => Disjoint p.1 q.1))
    (h01 : ∀ p ∈ fs, ∀ x, 0 ≤ p.2 x ∧ p.2 x ≤ 1)
    (hl1 : ∀ p ∈ fs, fourierL1 p.2 ≤ 1)
    (hlen : fs.length ≤ M)
    (hwt : (fs.map (fun p => expect (unifDist (Fin n → Bool)) p.2)).sum ≤ (BNat : ℚ)) :
    |expect D (fun x => (fs.map (fun p => 1 - p.2 x)).prod) -
      expect (unifDist (Fin n → Bool)) (fun x => (fs.map (fun p => 1 - p.2 x)).prod)| ≤
      (1 : ℚ) / (2 : ℚ) ^ t + δ * ((M + 1 : Nat) : ℚ) ^ (4 * BNat + t + 2) := by
  let r : Nat := 2 * BNat + t / 2
  -- So 2 * r + 2 ≥ 4 * BNat + t, and 2 * r + 2 ≤ 4 * BNat + t + 2.
  have h2r_ge : 4 * BNat + t ≤ 2 * r + 2 := by dsimp only [r]; omega
  have h2r_le : 2 * r + 2 ≤ 4 * BNat + t + 2 := by dsimp only [r]; omega
  have h2r1_le : 2 * r + 1 ≤ 4 * BNat + t + 2 := by omega
  let prodF : (Fin n → Bool) → ℚ := fun x => (fs.map (fun p => 1 - p.2 x)).prod
  let upF : (Fin n → Bool) → ℚ := fun x => bonferroniSum (fs.map (fun p => p.2 x)) (2 * r + 2)
  let loF : (Fin n → Bool) → ℚ := fun x => bonferroniSum (fs.map (fun p => p.2 x)) (2 * r + 1)
  have hlo_le_prod : ∀ x, loF x ≤ prodF x := fun x => by
    have hmap : ∀ q ∈ fs.map (fun p => p.2 x), 0 ≤ q ∧ q ≤ 1 := by
      intro q hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact h01 p hp x
    have h := bonferroni_odd_le (fs.map (fun p => p.2 x)) hmap r
    simpa only [loF, prodF, List.map_map, Function.comp_def] using h
  have hprod_le_up : ∀ x, prodF x ≤ upF x := fun x => by
    have hmap : ∀ q ∈ fs.map (fun p => p.2 x), 0 ≤ q ∧ q ≤ 1 := by
      intro q hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact h01 p hp x
    have h := bonferroni_even_ge (fs.map (fun p => p.2 x)) hmap (r + 1)
    simpa only [upF, prodF, List.map_map, Function.comp_def,
      show 2 * (r + 1) = 2 * r + 2 by omega] using h
  have hExp_lo_D : expect D loF ≤ expect D prodF :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hlo_le_prod x) (D.nonneg x)
  have hExp_up_D : expect D prodF ≤ expect D upF :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hprod_le_up x) (D.nonneg x)
  have hExp_lo_U : expect (unifDist (Fin n → Bool)) loF ≤ expect (unifDist (Fin n → Bool)) prodF :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hlo_le_prod x) ((unifDist _).nonneg x)
  have hExp_up_U : expect (unifDist (Fin n → Bool)) prodF ≤ expect (unifDist (Fin n → Bool)) upF :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hprod_le_up x) ((unifDist _).nonneg x)
  have hbonf_err : ∀ m : Nat, m ≤ 4 * BNat + t + 2 →
      |expect D (fun x => bonferroniSum (fs.map (fun p => p.2 x)) m) -
       expect (unifDist (Fin n → Bool)) (fun x => bonferroniSum (fs.map (fun p => p.2 x)) m)| ≤
        δ * ((M + 1 : Nat) : ℚ) ^ (4 * BNat + t + 2) := by
    intro m hm
    have hlin : ∀ P : Dist (Fin n → Bool),
        expect P (fun x => bonferroniSum (fs.map (fun p => p.2 x)) m) =
        ∑ d ∈ Finset.range (m + 1), (-1 : ℚ) ^ d * expect P (elemSymFun fs d) := by
      intro P
      unfold expect bonferroniSum elemSymFun
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hlin D, hlin (unifDist (Fin n → Bool)), ← Finset.sum_sub_distrib]
    calc
      |∑ d ∈ Finset.range (m + 1),
          ((-1 : ℚ) ^ d * expect D (elemSymFun fs d) -
            (-1 : ℚ) ^ d * expect (unifDist (Fin n → Bool)) (elemSymFun fs d))|
          ≤ ∑ d ∈ Finset.range (m + 1),
              |(-1 : ℚ) ^ d * expect D (elemSymFun fs d) -
                (-1 : ℚ) ^ d * expect (unifDist (Fin n → Bool)) (elemSymFun fs d)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.range (m + 1), δ * (Nat.choose fs.length d : ℚ) := by
            refine Finset.sum_le_sum fun d _ => ?_
            have hrew : (-1 : ℚ) ^ d * expect D (elemSymFun fs d) -
                (-1 : ℚ) ^ d * expect (unifDist (Fin n → Bool)) (elemSymFun fs d) =
                (-1 : ℚ) ^ d * (expect D (elemSymFun fs d) -
                  expect (unifDist (Fin n → Bool)) (elemSymFun fs d)) := by ring
            rw [hrew, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact le_trans (epsBiased_expect_sub_le_l1 hD hδ (elemSymFun fs d))
              (mul_le_mul_of_nonneg_left
                (elemSymFun_disjoint_expect_and_fourierL1 fs hdep hpw hl1 d).2 hδ)
      _ = δ * ∑ d ∈ Finset.range (m + 1), (Nat.choose fs.length d : ℚ) := by
            rw [← Finset.mul_sum]
      _ ≤ δ * ∑ d ∈ Finset.range (m + 1), (Nat.choose M d : ℚ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => ?_) hδ
            exact_mod_cast Nat.choose_le_choose d hlen
      _ ≤ δ * ((M + 1 : Nat) : ℚ) ^ m :=
            mul_le_mul_of_nonneg_left (sum_choose_le_succ_pow M m) hδ
      _ ≤ δ * ((M + 1 : Nat) : ℚ) ^ (4 * BNat + t + 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hδ
            have h1 : (1 : ℚ) ≤ ((M + 1 : Nat) : ℚ) := by norm_cast; omega
            exact pow_le_pow_right₀ h1 hm
  have hgap_U : expect (unifDist (Fin n → Bool)) upF - expect (unifDist (Fin n → Bool)) loF ≤
      (1 : ℚ) / (2 : ℚ) ^ t := by
    have hdiff : ∀ x, upF x - loF x = elemSymFun fs (2 * r + 2) x := fun x =>
      bonferroniSum_even_sub_odd (fs.map (fun p => p.2 x)) r
    have hE : expect (unifDist (Fin n → Bool)) upF - expect (unifDist (Fin n → Bool)) loF =
        expect (unifDist (Fin n → Bool)) (elemSymFun fs (2 * r + 2)) := by
      unfold expect
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by rw [← hdiff x]; ring
    rw [hE, (elemSymFun_disjoint_expect_and_fourierL1 fs hdep hpw hl1 (2 * r + 2)).1]
    have hnn_map : ∀ q ∈ fs.map (fun p => expect (unifDist (Fin n → Bool)) p.2), 0 ≤ q := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact Finset.sum_nonneg fun x _ => mul_nonneg ((unifDist _).nonneg x) (h01 p hp x).1
    exact le_trans (elemSymList_le_pow_div_fact _ hnn_map (2 * r + 2))
      (pow_div_fact_le_inv_two_pow (List.sum_nonneg hnn_map) hwt h2r_ge)
  have herr_up := hbonf_err (2 * r + 2) h2r_le
  have herr_lo := hbonf_err (2 * r + 1) h2r1_le
  rw [abs_le] at herr_up herr_lo ⊢
  constructor <;> linarith

/-- **Fixed-Mask Restricted `ROCNF` Bonferroni Small-Bias Fooling
(`rocnf_restricted_bonferroni_epsBiased`):**
For ANY fixed alive mask `T`, ANY `ROCNF` `f` with `≤ M` clauses and weight `f.weight ≤ BNat`,
and ANY `δ`-biased fill distribution `D_y`:
`|𝔼_{y ~ D_y}[𝔼_{U}[f(⟨T, y⟩.apply U)]] - 𝔼_U[f]| ≤ 1 / 2^t + δ * (M + 1)^(4 * BNat + t + 2)`. -/
theorem rocnf_restricted_bonferroni_epsBiased {n M BNat t : Nat} {D_y : Dist (Fin n → Bool)} {δ : ℚ}
    (hD : IsEpsBiased D_y δ) (hδ : 0 ≤ δ) (f : ROCNF n) (T : Fin n → Bool)
    (hlen : f.clauses.length ≤ M) (hwt : f.weight ≤ (BNat : ℚ)) :
    |expect D_y (fun y => expect (unifDist (Fin n → Bool))
        (fun x => f.evalQ (PRRestriction.apply ⟨T, y⟩ x))) -
      expect (unifDist (Fin n → Bool)) f.evalQ| ≤
      (1 : ℚ) / (2 : ℚ) ^ t + δ * ((M + 1 : Nat) : ℚ) ^ (4 * BNat + t + 2) := by
  let fs : List (Finset (Fin n) × ((Fin n → Bool) → ℚ)) :=
    f.clauses.map (fun c => ((c.fixedSubclause T).vars,
      fun y => ((1 : ℚ) / (2 : ℚ) ^ (c.aliveSubclause T).width) * (c.fixedSubclause T).falseInd y))
  have hdep : ∀ p ∈ fs, DependsOnlyOn p.1 p.2 := by
    intro p hp
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
    intro x y hxy
    dsimp only
    rw [(c.fixedSubclause T).falseInd_dependsOnlyOn x y hxy]
  have hpw : fs.Pairwise (fun p q => Disjoint p.1 q.1) := by
    rw [List.pairwise_map]
    refine f.disjoint_clauses.imp ?_
    intro c₁ c₂ hdisj
    refine Disjoint.mono ?_ ?_ hdisj
    · intro v hv
      simp only [ROClause.vars, ROClause.fixedSubclause, List.mem_toFinset, List.mem_map,
        List.mem_filter] at hv ⊢
      obtain ⟨l, ⟨hl, _⟩, rfl⟩ := hv; exact ⟨l, hl, rfl⟩
    · intro v hv
      simp only [ROClause.vars, ROClause.fixedSubclause, List.mem_toFinset, List.mem_map,
        List.mem_filter] at hv ⊢
      obtain ⟨l, ⟨hl, _⟩, rfl⟩ := hv; exact ⟨l, hl, rfl⟩
  have h01 : ∀ p ∈ fs, ∀ y, 0 ≤ p.2 y ∧ p.2 y ≤ 1 := by
    intro p hp y
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
    dsimp only
    have hpow : (1 : ℚ) / (2 : ℚ) ^ (c.aliveSubclause T).width ≤ 1 := by
      have : (1 : ℚ) ≤ (2 : ℚ) ^ (c.aliveSubclause T).width := by
        exact_mod_cast Nat.one_le_pow _ _ (by decide)
      exact div_le_one_of_le₀ this (by positivity)
    unfold ROClause.falseInd
    split_ifs
    · constructor <;> norm_num
    · constructor
      · positivity
      · linarith
  have hl1 : ∀ p ∈ fs, fourierL1 p.2 ≤ 1 := by
    intro p hp
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
    dsimp only
    rw [fourierL1_smul, roClause_falseInd_fourierL1, mul_one, abs_of_nonneg (by positivity)]
    have : (1 : ℚ) ≤ (2 : ℚ) ^ (c.aliveSubclause T).width := by
      exact_mod_cast Nat.one_le_pow _ _ (by decide)
    exact div_le_one_of_le₀ this (by positivity)
  have hwt_eq : (fs.map (fun p => expect (unifDist (Fin n → Bool)) p.2)).sum = f.weight := by
    unfold ROCNF.weight
    simp only [fs, List.map_map]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    dsimp only [Function.comp_def]
    have hlin : expect (unifDist (Fin n → Bool))
        (fun y => ((1 : ℚ) / (2 : ℚ) ^ (c.aliveSubclause T).width) * (c.fixedSubclause T).falseInd y) =
        ((1 : ℚ) / (2 : ℚ) ^ (c.aliveSubclause T).width) *
          expect (unifDist (Fin n → Bool)) (c.fixedSubclause T).falseInd := by
      unfold expect
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hlin, roClause_falseInd_expect_unif]
    have hadd := c.width_alive_add_fixed T
    rw [← hadd, pow_add]; ring
  have hprod_eq : ∀ y : Fin n → Bool,
      expect (unifDist (Fin n → Bool)) (fun x => f.evalQ (PRRestriction.apply ⟨T, y⟩ x)) =
      (fs.map (fun p => 1 - p.2 y)).prod := fun y => by
    rw [gmrtv12_restriction_expect_eq_prod f ⟨T, y⟩]
    simp only [fs, List.map_map]; rfl
  have hmain := bonferroni_epsBiased_prod_fooling (M := M) (BNat := BNat) (t := t)
    hD hδ fs hdep hpw h01 hl1 (by simpa [fs] using hlen) (by rw [hwt_eq]; exact hwt)
  have hD_eq : expect D_y (fun y => expect (unifDist (Fin n → Bool))
      (fun x => f.evalQ (PRRestriction.apply ⟨T, y⟩ x))) =
      expect D_y (fun y => (fs.map (fun p => 1 - p.2 y)).prod) := by
    exact Finset.sum_congr rfl fun y _ => congrArg (D_y.p y * ·) (hprod_eq y)
  have hU_eq : expect (unifDist (Fin n → Bool)) f.evalQ =
      expect (unifDist (Fin n → Bool)) (fun y => (fs.map (fun p => 1 - p.2 y)).prod) := by
    rw [← expect_fixed_mask_unif T f.evalQ]
    exact Finset.sum_congr rfl fun y _ => congrArg ((unifDist (Fin n → Bool)).p y * ·) (hprod_eq y)
  rw [hD_eq, hU_eq]
  exact hmain

/-- **Unrestricted Bounded-Clause `ROCNF` Bonferroni Small-Bias Fooling
(`rocnf_bonferroni_epsBiased_fooling`):**
Specialization of `rocnf_restricted_bonferroni_epsBiased` to the all-fixed mask `T = fun _ => false`,
covering any `ROCNF` with `≤ M` clauses and arbitrary weight (via prefix truncation when `weight > 2t`)! -/
theorem rocnf_bonferroni_epsBiased_fooling {n M t : Nat} {D : Dist (Fin n → Bool)} {δ : ℚ}
    (hD : IsEpsBiased D δ) (hδ : 0 ≤ δ) (f : ROCNF n) (hlen : f.clauses.length ≤ M) :
    |probEvent D f.eval - probEvent (unifDist (Fin n → Bool)) f.eval| ≤
      (2 : ℚ) / (2 : ℚ) ^ t + δ * ((M + 1 : Nat) : ℚ) ^ (8 * t + t + 6) := by
  have hprob_eq : ∀ P : Dist (Fin n → Bool), probEvent P f.eval = expect P f.evalQ := fun P =>
    probEvent_eq_expect_ite P f.eval
  rw [hprob_eq D, hprob_eq (unifDist (Fin n → Bool))]
  by_cases hemp : ∃ c ∈ f.clauses, c.width = 0
  · obtain ⟨c, hc, hw0⟩ := hemp
    have hnil : c.lits = [] := List.eq_nil_of_length_eq_zero hw0
    have hzero : ∀ x : Fin n → Bool, f.evalQ x = 0 := fun x => by
      have hf : f.eval x = false := by
        unfold ROCNF.eval
        rw [List.all_eq_false]
        exact ⟨c, hc, by simp [ROClause.eval, hnil]⟩
      simp [ROCNF.evalQ, hf]
    have hED : expect D f.evalQ = 0 := by unfold expect; simp [hzero]
    have hEU : expect (unifDist (Fin n → Bool)) f.evalQ = 0 := by unfold expect; simp [hzero]
    rw [hED, hEU, sub_self, abs_zero]
    positivity
  · push Not at hemp
    have hne : ∀ c ∈ f.clauses, 1 ≤ c.width := fun c hc => Nat.pos_of_ne_zero (hemp c hc)
    have hfixed_apply : ∀ (h : ROCNF n) (y : Fin n → Bool),
        expect (unifDist (Fin n → Bool))
          (fun x => h.evalQ (PRRestriction.apply ⟨fun _ => false, y⟩ x)) = h.evalQ y := by
      intro h y
      have heq : ∀ x, PRRestriction.apply ⟨fun _ => false, y⟩ x = y := fun x => by
        funext i; simp [PRRestriction.apply]
      simp_rw [heq]
      unfold expect
      rw [← Finset.sum_mul, (unifDist (Fin n → Bool)).sum_one, one_mul]
    by_cases hwt : f.weight ≤ ((2 * t + 1 : Nat) : ℚ)
    · have hb := rocnf_restricted_bonferroni_epsBiased (M := M) (BNat := 2 * t + 1) (t := t)
        hD hδ f (fun _ => false) hlen hwt
      simp_rw [hfixed_apply] at hb
      have h1 : 4 * (2 * t + 1) + t + 2 = 8 * t + t + 6 := by omega
      rw [h1] at hb
      have h2t : (2 : ℚ) / (2 : ℚ) ^ t = (1 : ℚ) / (2 : ℚ) ^ t + (1 : ℚ) / (2 : ℚ) ^ t := by ring
      have hpos : (0 : ℚ) ≤ (1 : ℚ) / (2 : ℚ) ^ t := by positivity
      have hb' : |expect D f.evalQ - expect (unifDist (Fin n → Bool)) f.evalQ| ≤
          (1 : ℚ) / (2 : ℚ) ^ t + δ * ((M + 1 : Nat) : ℚ) ^ (8 * t + t + 6) := hb
      linarith
    · push Not at hwt
      have hge2t : (2 * (t : ℚ)) ≤ f.weight := by push_cast at hwt; linarith
      obtain ⟨f', hlo, hhi, hlen', hmem', hmon⟩ :=
        rocnf_prefix_of_weight_ge f hne (by positivity) hge2t
      have hwt' : f'.weight ≤ ((2 * t + 1 : Nat) : ℚ) := by push_cast; linarith
      have hb := rocnf_restricted_bonferroni_epsBiased (M := M) (BNat := 2 * t + 1) (t := t)
        hD hδ f' (fun _ => false) (le_trans hlen' hlen) hwt'
      simp_rw [hfixed_apply] at hb
      have h1 : 4 * (2 * t + 1) + t + 2 = 8 * t + t + 6 := by omega
      rw [h1] at hb
      have hb' : |expect D f'.evalQ - expect (unifDist (Fin n → Bool)) f'.evalQ| ≤
          (1 : ℚ) / (2 : ℚ) ^ t + δ * ((M + 1 : Nat) : ℚ) ^ (8 * t + t + 6) := hb
      have hU_f' : expect (unifDist (Fin n → Bool)) f'.evalQ ≤ (1 : ℚ) / (2 : ℚ) ^ t :=
        rocnf_expect_unif_le_inv_two_pow_of_weight f' (fun c hc => hne c (hmem' c hc)) hlo
      have hED_nn : 0 ≤ expect D f.evalQ :=
        Finset.sum_nonneg fun x _ => mul_nonneg (D.nonneg x) (by unfold ROCNF.evalQ; split_ifs <;> norm_num)
      have hEU_nn : 0 ≤ expect (unifDist (Fin n → Bool)) f.evalQ :=
        Finset.sum_nonneg fun x _ => mul_nonneg ((unifDist _).nonneg x)
          (by unfold ROCNF.evalQ; split_ifs <;> norm_num)
      have hED_le : expect D f.evalQ ≤ expect D f'.evalQ :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmon x) (D.nonneg x)
      have hEU_le : expect (unifDist (Fin n → Bool)) f.evalQ ≤
          expect (unifDist (Fin n → Bool)) f'.evalQ :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmon x) ((unifDist _).nonneg x)
      have h2t : (2 : ℚ) / (2 : ℚ) ^ t = (1 : ℚ) / (2 : ℚ) ^ t + (1 : ℚ) / (2 : ℚ) ^ t := by ring
      have hδM : 0 ≤ δ * ((M + 1 : Nat) : ℚ) ^ (8 * t + t + 6) := by positivity
      have hpos : (0 : ℚ) ≤ (1 : ℚ) / (2 : ℚ) ^ t := by positivity
      rw [abs_le] at hb' ⊢
      constructor <;> linarith

/-- **Large-Weight Bounded-Width `k`-Wise Independence Fooling (`gmrtv12_large_weight_kwise_core`):**
If `f : ROCNF n` has every clause of width `1 ≤ c.width ≤ W` and weight `f.weight ≥ 2 * t`, then
ANY `k`-wise independent distribution `D` with `k ≥ W * (9 * t + 6)` satisfies
`probEvent D f.eval ≤ 2 / 2 ^ t` and `|probEvent D f.eval - probEvent unif f.eval| ≤ 2 / 2 ^ t`. -/
theorem gmrtv12_large_weight_kwise_core {n W t k : Nat} {D : Dist (Fin n → Bool)}
    (hD : IsKWiseIndep D k) (hk : W * (9 * t + 6) ≤ k)
    (f : ROCNF n) (hne : ∀ c ∈ f.clauses, 1 ≤ c.width)
    (hW : ∀ c ∈ f.clauses, c.width ≤ W) (hwt : 2 * (t : ℚ) ≤ f.weight) :
    probEvent D f.eval ≤ (2 : ℚ) / (2 : ℚ) ^ t ∧
    |probEvent D f.eval - probEvent (unifDist (Fin n → Bool)) f.eval| ≤ (2 : ℚ) / (2 : ℚ) ^ t := by
  obtain ⟨f', hlo, hhi, _, hmem', hmon⟩ := rocnf_prefix_of_weight_ge f hne (by positivity) hwt
  let BNat : Nat := 2 * t + 1
  let r : Nat := 2 * BNat + t / 2
  have h2r_ge : 4 * BNat + t ≤ 2 * r + 2 := by dsimp only [r]; omega
  have h2r_k : (2 * r + 2) * W ≤ k := by
    have h1 : 2 * r + 2 ≤ 9 * t + 6 := by dsimp only [r, BNat]; omega
    have h2 : (2 * r + 2) * W ≤ (9 * t + 6) * W := Nat.mul_le_mul_right W h1
    have h3 : (9 * t + 6) * W = W * (9 * t + 6) := Nat.mul_comm _ _
    omega
  let fs : List (Finset (Fin n) × ((Fin n → Bool) → ℚ)) :=
    f'.clauses.map (fun c => (c.vars, c.falseInd))
  have hdep : ∀ p ∈ fs, DependsOnlyOn p.1 p.2 := by
    intro p hp; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp; exact c.falseInd_dependsOnlyOn
  have hpw : fs.Pairwise (fun p q => Disjoint p.1 q.1) := by
    rw [List.pairwise_map]; exact f'.disjoint_clauses
  have hcard : ∀ p ∈ fs, p.1.card ≤ W := by
    intro p hp; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    rw [c.card_vars]; exact hW c (hmem' c hc)
  have hl1 : ∀ p ∈ fs, fourierL1 p.2 ≤ 1 := by
    intro p hp; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
    rw [roClause_falseInd_fourierL1]
  have h01 : ∀ p ∈ fs, ∀ x, 0 ≤ p.2 x ∧ p.2 x ≤ 1 := by
    intro p hp x; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
    dsimp only; unfold ROClause.falseInd; split_ifs <;> constructor <;> norm_num
  -- Exact matching of degree ≤ 2r + 2 Bonferroni polynomial under D and unifDist!
  have hup_eq :
      expect D (fun x => bonferroniSum (fs.map (fun p => p.2 x)) (2 * r + 2)) =
      expect (unifDist (Fin n → Bool))
        (fun x => bonferroniSum (fs.map (fun p => p.2 x)) (2 * r + 2)) := by
    have hlin : ∀ P : Dist (Fin n → Bool),
        expect P (fun x => bonferroniSum (fs.map (fun p => p.2 x)) (2 * r + 2)) =
        ∑ d ∈ Finset.range (2 * r + 3), (-1 : ℚ) ^ d * expect P (elemSymFun fs d) := by
      intro P; unfold expect bonferroniSum elemSymFun
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hlin D, hlin (unifDist (Fin n → Bool))]
    refine Finset.sum_congr rfl fun d hd => ?_
    congr 1
    have hd_le : d ≤ 2 * r + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hdW : (∅ : Finset (Fin n)).card + d * W ≤ k := by
      simp only [Finset.card_empty, zero_add]
      exact le_trans (Nat.mul_le_mul_right W hd_le) h2r_k
    have hmatch := elemSymFun_disjoint_kWise_expect hD fs hdep hcard d ∅ (fun _ => 1)
      (fun _ _ _ => rfl) hdW
    simpa only [one_mul] using hmatch
  have hf'_prod : ∀ x, f'.evalQ x = (fs.map (fun p => 1 - p.2 x)).prod := fun x => by
    rw [f'.evalQ_eq_prod]
    simp only [fs, List.map_map]
    congr 1
    exact List.map_congr_left fun c _ => c.evalQ_eq_one_sub_falseInd x
  have hD_le_up : expect D f'.evalQ ≤
      expect D (fun x => bonferroniSum (fs.map (fun p => p.2 x)) (2 * r + 2)) := by
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (D.nonneg x)
    rw [hf'_prod x]
    have hmap : ∀ q ∈ fs.map (fun p => p.2 x), 0 ≤ q ∧ q ≤ 1 := by
      intro q hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact h01 p hp x
    have h := bonferroni_even_ge (fs.map (fun p => p.2 x)) hmap (r + 1)
    simpa only [List.map_map, Function.comp_def, show 2 * (r + 1) = 2 * r + 2 by omega] using h
  have hup_U_le :
      expect (unifDist (Fin n → Bool))
        (fun x => bonferroniSum (fs.map (fun p => p.2 x)) (2 * r + 2)) ≤
      expect (unifDist (Fin n → Bool)) f'.evalQ + (1 : ℚ) / (2 : ℚ) ^ t := by
    have hlo_le :
        expect (unifDist (Fin n → Bool))
          (fun x => bonferroniSum (fs.map (fun p => p.2 x)) (2 * r + 1)) ≤
        expect (unifDist (Fin n → Bool)) f'.evalQ := by
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ((unifDist _).nonneg x)
      rw [hf'_prod x]
      have hmap : ∀ q ∈ fs.map (fun p => p.2 x), 0 ≤ q ∧ q ≤ 1 := by
        intro q hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact h01 p hp x
      simpa only [List.map_map, Function.comp_def] using
        bonferroni_odd_le (fs.map (fun p => p.2 x)) hmap r
    have hgap :
        expect (unifDist (Fin n → Bool))
          (fun x => bonferroniSum (fs.map (fun p => p.2 x)) (2 * r + 2)) -
        expect (unifDist (Fin n → Bool))
          (fun x => bonferroniSum (fs.map (fun p => p.2 x)) (2 * r + 1)) ≤
        (1 : ℚ) / (2 : ℚ) ^ t := by
      have hE :
          expect (unifDist (Fin n → Bool))
            (fun x => bonferroniSum (fs.map (fun p => p.2 x)) (2 * r + 2)) -
          expect (unifDist (Fin n → Bool))
            (fun x => bonferroniSum (fs.map (fun p => p.2 x)) (2 * r + 1)) =
          expect (unifDist (Fin n → Bool)) (elemSymFun fs (2 * r + 2)) := by
        unfold expect
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by
          dsimp only
          have := bonferroniSum_even_sub_odd (fs.map (fun p => p.2 x)) r
          unfold elemSymFun
          rw [← mul_sub, this]
      rw [hE, (elemSymFun_disjoint_expect_and_fourierL1 fs hdep hpw hl1 (2 * r + 2)).1]
      have hwt_eq : (fs.map (fun p => expect (unifDist (Fin n → Bool)) p.2)).sum = f'.weight := by
        unfold ROCNF.weight; simp only [fs, List.map_map]
        congr 1; exact List.map_congr_left fun c _ => roClause_falseInd_expect_unif c
      have hnn_m : ∀ q ∈ fs.map (fun p => expect (unifDist (Fin n → Bool)) p.2), 0 ≤ q := by
        intro q hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact Finset.sum_nonneg fun x _ => mul_nonneg ((unifDist _).nonneg x) (h01 p hp x).1
      exact le_trans (elemSymList_le_pow_div_fact _ hnn_m (2 * r + 2))
        (pow_div_fact_le_inv_two_pow (List.sum_nonneg hnn_m)
          (by rw [hwt_eq]; push_cast [BNat]; linarith) h2r_ge)
    linarith
  have hU_f' : expect (unifDist (Fin n → Bool)) f'.evalQ ≤ (1 : ℚ) / (2 : ℚ) ^ t :=
    rocnf_expect_unif_le_inv_two_pow_of_weight f' (fun c hc => hne c (hmem' c hc)) hlo
  have hED_le : probEvent D f.eval ≤ expect D f'.evalQ := by
    rw [probEvent_eq_expect_ite]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmon x) (D.nonneg x)
  have hEU_le : probEvent (unifDist (Fin n → Bool)) f.eval ≤
      expect (unifDist (Fin n → Bool)) f'.evalQ := by
    rw [probEvent_eq_expect_ite]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmon x) ((unifDist _).nonneg x)
  have h2t : (2 : ℚ) / (2 : ℚ) ^ t = (1 : ℚ) / (2 : ℚ) ^ t + (1 : ℚ) / (2 : ℚ) ^ t := by ring
  have hpos : (0 : ℚ) ≤ (1 : ℚ) / (2 : ℚ) ^ t := by positivity
  have hD_bd : probEvent D f.eval ≤ (2 : ℚ) / (2 : ℚ) ^ t := by linarith
  have hD_nn := probEvent_nonneg D f.eval
  have hU_nn := probEvent_nonneg (unifDist (Fin n → Bool)) f.eval
  refine ⟨hD_bd, ?_⟩
  rw [abs_le]
  constructor <;> linarith

end BonferroniFooling

/-! ## Section 3: GMRTV Milder Restriction Expectation Preservation -/

section ExpectationPreservation

/-- Alive-width decay factor `2^{-|c ∩ T|}` as a function of the alive mask `T : Fin n → Bool`. -/
def alivePow {n : Nat} (c : ROClause n) (T : Fin n → Bool) : ℚ :=
  (1 : ℚ) / (2 : ℚ) ^ (c.aliveSubclause T).width

/-- Single-coordinate factor `(3/4) + (1/4) * boolSign (T v)` equal to `1/2` if `T v = true` and
`1` if `T v = false`. -/
def aliveLitFactor {n : Nat} (v : Fin n) (T : Fin n → Bool) : ℚ :=
  (3 / 4 : ℚ) + (1 / 4 : ℚ) * boolSign (T v)

/-- Exact evaluation of `aliveLitFactor`. -/
theorem aliveLitFactor_eq {n : Nat} (v : Fin n) (T : Fin n → Bool) :
    aliveLitFactor v T = if T v then 1 / 2 else 1 := by
  unfold aliveLitFactor boolSign
  cases T v <;> norm_num

/-- Uniform expectation of `aliveLitFactor` is `3/4`. -/
theorem expect_unif_aliveLitFactor {n : Nat} (v : Fin n) :
    expect (unifDist (Fin n → Bool)) (aliveLitFactor v) = 3 / 4 := by
  have hfun : aliveLitFactor v = fun T => (3 / 4 : ℚ) + (1 / 4 : ℚ) * chi {v} T := by
    funext T; unfold aliveLitFactor; simp [chi_singleton]
  rw [hfun]
  have hlin : expect (unifDist (Fin n → Bool)) (fun T => (3 / 4 : ℚ) + (1 / 4 : ℚ) * chi {v} T) =
      (3 / 4 : ℚ) * expect (unifDist (Fin n → Bool)) (fun _ => 1) +
      (1 / 4 : ℚ) * expect (unifDist (Fin n → Bool)) (chi {v}) := by
    unfold expect; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun T _ => by ring
  rw [hlin, expect_unif_chi]
  have h1 : expect (unifDist (Fin n → Bool)) (fun _ => 1) = 1 := by
    unfold expect; simp [(unifDist (Fin n → Bool)).sum_one]
  rw [h1]; simp [Finset.singleton_ne_empty]

/-- Exact Fourier `L₁` norm of `aliveLitFactor` is `1`. -/
theorem fourierL1_aliveLitFactor {n : Nat} (v : Fin n) :
    fourierL1 (aliveLitFactor v) = 1 := by
  have hcoeff : ∀ S : Finset (Fin n),
      fourierCoeff (aliveLitFactor v) S =
        if S = ∅ then 3 / 4 else if S = {v} then 1 / 4 else 0 := by
    intro S
    have hfun : aliveLitFactor v = fun T => (3 / 4 : ℚ) * chi ∅ T + (1 / 4 : ℚ) * chi {v} T := by
      funext T; unfold aliveLitFactor; simp [chi_singleton]
    rw [hfun, fourierCoeff_add, fourierCoeff_smul, fourierCoeff_smul]
    have hc1 : fourierCoeff (chi (∅ : Finset (Fin n))) S = if ∅ = S then 1 else 0 :=
      expect_unif_chi_mul ∅ S
    have hc2 : fourierCoeff (chi ({v} : Finset (Fin n))) S = if {v} = S then 1 else 0 :=
      expect_unif_chi_mul {v} S
    rw [hc1, hc2]
    by_cases h0 : S = ∅
    · subst h0; simp [Finset.singleton_ne_empty]
    · by_cases h1 : S = {v}
      · subst h1; simp [h0, (Finset.singleton_ne_empty v).symm]
      · simp [h0, h1, Ne.symm h0, Ne.symm h1]
  unfold fourierL1
  have hsub : ∀ S : Finset (Fin n), S ∉ ({∅, {v}} : Finset (Finset (Fin n))) →
      |fourierCoeff (aliveLitFactor v) S| = 0 := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
    rw [hcoeff S]; simp [hS.1, hS.2]
  rw [← Finset.sum_subset (Finset.subset_univ ({∅, {v}} : Finset (Finset (Fin n))))
    (fun S _ hS => hsub S hS), Finset.sum_pair (Finset.singleton_ne_empty v).symm,
    hcoeff ∅, hcoeff {v}]
  simp [Finset.singleton_ne_empty]
  norm_num

/-- Product factorization of `alivePow c T`. -/
theorem alivePow_eq_prod {n : Nat} (c : ROClause n) (T : Fin n → Bool) :
    alivePow c T = (c.lits.map (fun l => aliveLitFactor l.var T)).prod := by
  rcases c with ⟨ls, hnd⟩
  unfold alivePow ROClause.aliveSubclause ROClause.width
  dsimp only
  clear hnd
  induction ls with
  | nil => simp
  | cons l ls ih =>
      simp only [List.filter_cons, List.map_cons, List.prod_cons]
      rw [aliveLitFactor_eq l.var T]
      cases hT : T l.var
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; exact ih
      · simp only [↓reduceIte, List.length_cons, pow_succ', ← ih]
        ring

/-- **Exact Uniform Expectation and `L₁ = 1` of `alivePow` (`alivePow_expect_and_fourierL1`):**
For every read-once clause `c`, `𝔼_U[2^{-|c ∩ T|}] = (3/4)^{|c|}` and `fourierL1 (alivePow c) = 1`. -/
theorem alivePow_expect_and_fourierL1 {n : Nat} (c : ROClause n) :
    expect (unifDist (Fin n → Bool)) (alivePow c) = (3 / 4 : ℚ) ^ c.width ∧
    fourierL1 (alivePow c) = 1 := by
  let fs : List (Finset (Fin n) × ((Fin n → Bool) → ℚ)) :=
    c.lits.map (fun l => ({l.var}, aliveLitFactor l.var))
  have hdep : ∀ p ∈ fs, DependsOnlyOn p.1 p.2 := by
    intro p hp; obtain ⟨l, _, rfl⟩ := List.mem_map.mp hp
    intro x y hxy; dsimp only; unfold aliveLitFactor; rw [hxy l.var (Finset.mem_singleton_self _)]
  have hpw : fs.Pairwise (fun p q => Disjoint p.1 q.1) := by
    rw [List.pairwise_map]
    have hpw_v : (c.lits.map Literal.var).Pairwise (· ≠ ·) := c.vars_nodup
    rw [List.pairwise_map] at hpw_v
    exact hpw_v.imp fun hne => Finset.disjoint_singleton.mpr hne
  have hfun : alivePow c = fun T => (fs.map (fun p => p.2 T)).prod := by
    funext T; rw [alivePow_eq_prod]; simp only [fs, List.map_map]; rfl
  obtain ⟨hE, hL1⟩ := expect_and_fourierL1_list_prod_disjoint fs hdep hpw
  rw [← hfun] at hE hL1
  constructor
  · rw [hE]
    have hmap : fs.map (fun p => expect (unifDist (Fin n → Bool)) p.2) =
        List.replicate c.width (3 / 4 : ℚ) := by
      simp only [fs, List.map_map, Function.comp_def, expect_unif_aliveLitFactor, ROClause.width]
      exact List.map_const'
    rw [hmap, List.prod_replicate]
  · rw [hL1]
    have hmap : fs.map (fun p => fourierL1 p.2) = List.replicate c.width (1 : ℚ) := by
      simp only [fs, List.map_map, Function.comp_def, fourierL1_aliveLitFactor, ROClause.width]
      exact List.map_const'
    rw [hmap, List.prod_replicate, one_pow]

/-- Under any `δ_T`-biased mask `D_T`, `𝔼_{D_T}[2^{-|c ∩ T|}] ≤ (3/4)^{|c|} + δ_T`. -/
theorem expect_alivePow_le_of_epsBiased {n : Nat} {D_T : Dist (Fin n → Bool)} {δ_T : ℚ}
    (hT : IsEpsBiased D_T δ_T) (hδ : 0 ≤ δ_T) (c : ROClause n) :
    expect D_T (alivePow c) ≤ (3 / 4 : ℚ) ^ c.width + δ_T := by
  have hb := epsBiased_expect_sub_le_l1 hT hδ (alivePow c)
  rw [(alivePow_expect_and_fourierL1 c).1, (alivePow_expect_and_fourierL1 c).2, mul_one] at hb
  exact (abs_le.mp hb).2 |> fun h => by linarith

/-- Restriction-expectation function `g_f(T, y) = 𝔼_{x ~ U}[f(⟨T, y⟩.apply x)]`. -/
def restrictExpect {n : Nat} (f : ROCNF n) (T y : Fin n → Bool) : ℚ :=
  expect (unifDist (Fin n → Bool)) (fun x => f.evalQ (PRRestriction.apply ⟨T, y⟩ x))

/-- `0 ≤ restrictExpect f T y ≤ 1`. -/
theorem restrictExpect_bounds {n : Nat} (f : ROCNF n) (T y : Fin n → Bool) :
    0 ≤ restrictExpect f T y ∧ restrictExpect f T y ≤ 1 := by
  unfold restrictExpect
  constructor
  · exact Finset.sum_nonneg fun x _ =>
      mul_nonneg ((unifDist _).nonneg x)
        (by dsimp only; unfold ROCNF.evalQ; split_ifs <;> norm_num)
  · calc
      expect (unifDist (Fin n → Bool)) (fun x => f.evalQ (PRRestriction.apply ⟨T, y⟩ x))
          ≤ expect (unifDist (Fin n → Bool)) (fun _ => 1) :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left
                (by dsimp only; unfold ROCNF.evalQ; split_ifs <;> norm_num)
                ((unifDist _).nonneg x)
      _ = 1 := by unfold expect; simp [(unifDist (Fin n → Bool)).sum_one]

/-- Clause-level falsification term `u_c(T, y) = 2^{-|c ∩ T|} * I_{c \ T}(y)`. -/
def clauseTerm {n : Nat} (c : ROClause n) (T y : Fin n → Bool) : ℚ :=
  alivePow c T * (c.fixedSubclause T).falseInd y

/-- `0 ≤ clauseTerm c T y ≤ 1`. -/
theorem clauseTerm_bounds {n : Nat} (c : ROClause n) (T y : Fin n → Bool) :
    0 ≤ clauseTerm c T y ∧ clauseTerm c T y ≤ 1 := by
  unfold clauseTerm alivePow ROClause.falseInd
  have hpow : (1 : ℚ) / (2 : ℚ) ^ (c.aliveSubclause T).width ≤ 1 := by
    have : (1 : ℚ) ≤ (2 : ℚ) ^ (c.aliveSubclause T).width := by
      exact_mod_cast Nat.one_le_pow _ _ (by decide)
    exact div_le_one_of_le₀ this (by positivity)
  split_ifs
  · constructor <;> norm_num
  · constructor
    · positivity
    · linarith

/-- Sum of `clauseTerm` over all clauses of `f`: `Z_f(T, y) = ∑_{c ∈ f} 2^{-|c ∩ T|} I_{c \ T}(y)`. -/
def clauseTermSum {n : Nat} (f : ROCNF n) (T y : Fin n → Bool) : ℚ :=
  (f.clauses.map (fun c => clauseTerm c T y)).sum

/-- Sum of squared `clauseTerm` over all clauses of `f`. -/
def clauseTermSqSum {n : Nat} (f : ROCNF n) (T y : Fin n → Bool) : ℚ :=
  (f.clauses.map (fun c => (clauseTerm c T y) ^ 2)).sum

/-- For fixed `T` and `δ_y`-biased `D_y`, expectation of `clauseTermSqSum` is bounded by
`∑_c 2^{-|c ∩ T|} 2^{-|c|} + |f| * δ_y`. -/
theorem expect_clauseTermSqSum_le {n : Nat} {D_y : Dist (Fin n → Bool)} {δ_y : ℚ}
    (hy : IsEpsBiased D_y δ_y) (hδ : 0 ≤ δ_y) (f : ROCNF n) (T : Fin n → Bool) :
    expect D_y (fun y => clauseTermSqSum f T y) ≤
      (f.clauses.map (fun c => alivePow c T * ((1 : ℚ) / (2 : ℚ) ^ c.width))).sum +
        (f.clauses.length : ℚ) * δ_y := by
  have haux : ∀ cs : List (ROClause n),
      expect D_y (fun y => (cs.map (fun c => (clauseTerm c T y) ^ 2)).sum) ≤
        (cs.map (fun c => alivePow c T * ((1 : ℚ) / (2 : ℚ) ^ c.width))).sum +
          (cs.length : ℚ) * δ_y := by
    intro cs
    induction cs with
    | nil => unfold expect; simp
    | cons c cs ih =>
        have hsq : ∀ y, (clauseTerm c T y) ^ 2 =
            (alivePow c T) ^ 2 * (c.fixedSubclause T).falseInd y := fun y => by
          unfold clauseTerm ROClause.falseInd
          split_ifs <;> ring
        have hlin : expect D_y (fun y => ((c :: cs).map (fun d => (clauseTerm d T y) ^ 2)).sum) =
            (alivePow c T) ^ 2 * expect D_y (c.fixedSubclause T).falseInd +
            expect D_y (fun y => (cs.map (fun d => (clauseTerm d T y) ^ 2)).sum) := by
          unfold expect
          simp only [List.map_cons, List.sum_cons, hsq, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [hlin]
        have hbias := epsBiased_expect_sub_le_l1 hy hδ (c.fixedSubclause T).falseInd
        rw [roClause_falseInd_expect_unif, roClause_falseInd_fourierL1, mul_one] at hbias
        have he_le : expect D_y (c.fixedSubclause T).falseInd ≤
            (1 : ℚ) / (2 : ℚ) ^ (c.fixedSubclause T).width + δ_y := by
          linarith [(abs_le.mp hbias).2]
        have ha_le1 : alivePow c T ≤ 1 := by
          unfold alivePow
          have : (1 : ℚ) ≤ (2 : ℚ) ^ (c.aliveSubclause T).width := by
            exact_mod_cast Nat.one_le_pow _ _ (by decide)
          exact div_le_one_of_le₀ this (by positivity)
        have ha_nn : 0 ≤ alivePow c T := by unfold alivePow; positivity
        have hprod : (alivePow c T) ^ 2 * ((1 : ℚ) / (2 : ℚ) ^ (c.fixedSubclause T).width) =
            alivePow c T * ((1 : ℚ) / (2 : ℚ) ^ c.width) := by
          unfold alivePow
          have hadd := c.width_alive_add_fixed T
          rw [← hadd, pow_add]; ring
        have hsq_le : (alivePow c T) ^ 2 * expect D_y (c.fixedSubclause T).falseInd ≤
            alivePow c T * ((1 : ℚ) / (2 : ℚ) ^ c.width) + δ_y := by
          have h1 : (alivePow c T) ^ 2 * expect D_y (c.fixedSubclause T).falseInd ≤
              (alivePow c T) ^ 2 * ((1 : ℚ) / (2 : ℚ) ^ (c.fixedSubclause T).width + δ_y) :=
            mul_le_mul_of_nonneg_left he_le (by positivity)
          have h2 : (alivePow c T) ^ 2 ≤ 1 := by nlinarith
          have h3 : (alivePow c T) ^ 2 * δ_y ≤ δ_y := by nlinarith
          linarith
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
  exact haux f.clauses

/-- For fixed `T` and `δ_y`-biased `D_y`, second central moment
`𝔼_{D_y}[(Z_f(T, y) - f.weight)^2]` is bounded by
`∑_c 2^{-|c ∩ T|} 2^{-|c|} + (|f|^2 + 2 * f.weight * |f|) * δ_y`. -/
theorem expect_clauseTermSum_var_le {n : Nat} {D_y : Dist (Fin n → Bool)} {δ_y : ℚ}
    (hy : IsEpsBiased D_y δ_y) (hδ : 0 ≤ δ_y) (f : ROCNF n) (T : Fin n → Bool) :
    expect D_y (fun y => (clauseTermSum f T y - f.weight) ^ 2) ≤
      (f.clauses.map (fun c => alivePow c T * ((1 : ℚ) / (2 : ℚ) ^ c.width))).sum +
        ((f.clauses.length : ℚ) ^ 2 + 2 * f.weight * (f.clauses.length : ℚ)) * δ_y := by
  -- Expand (Z - μ)^2 = Z^2 - 2 μ Z + μ^2, compare 𝔼_{D_y} to 𝔼_U using L₁ = 1 on I_i and I_i * I_j.
  have hpair_l1 : ∀ (c₁ c₂ : ROClause n), Disjoint c₁.vars c₂.vars →
      fourierL1 (fun y => (c₁.fixedSubclause T).falseInd y * (c₂.fixedSubclause T).falseInd y) = 1 := by
    intro c₁ c₂ hdisj
    have hdisjF : Disjoint (c₁.fixedSubclause T).vars (c₂.fixedSubclause T).vars := by
      refine Disjoint.mono ?_ ?_ hdisj
      · intro v hv
        simp only [ROClause.vars, ROClause.fixedSubclause, List.mem_toFinset, List.mem_map,
          List.mem_filter] at hv ⊢
        obtain ⟨l, ⟨hl, _⟩, rfl⟩ := hv; exact ⟨l, hl, rfl⟩
      · intro v hv
        simp only [ROClause.vars, ROClause.fixedSubclause, List.mem_toFinset, List.mem_map,
          List.mem_filter] at hv ⊢
        obtain ⟨l, ⟨hl, _⟩, rfl⟩ := hv; exact ⟨l, hl, rfl⟩
    rw [fourierL1_mul_disjoint hdisjF (c₁.fixedSubclause T).falseInd_dependsOnlyOn
      (c₂.fixedSubclause T).falseInd_dependsOnlyOn,
      roClause_falseInd_fourierL1, roClause_falseInd_fourierL1, mul_one]
  -- Bound |𝔼_{D_y}[Z] - 𝔼_U[Z]| ≤ |f| * δ_y and 𝔼_U[Z] = f.weight.
  have hZ_mean : expect (unifDist (Fin n → Bool)) (fun y => clauseTermSum f T y) = f.weight ∧
      |expect D_y (fun y => clauseTermSum f T y) - f.weight| ≤ (f.clauses.length : ℚ) * δ_y := by
    have haux : ∀ cs : List (ROClause n),
        expect (unifDist (Fin n → Bool)) (fun y => (cs.map (fun c => clauseTerm c T y)).sum) =
          (cs.map (fun c => (1 : ℚ) / (2 : ℚ) ^ c.width)).sum ∧
        |expect D_y (fun y => (cs.map (fun c => clauseTerm c T y)).sum) -
          (cs.map (fun c => (1 : ℚ) / (2 : ℚ) ^ c.width)).sum| ≤ (cs.length : ℚ) * δ_y := by
      intro cs
      induction cs with
      | nil =>
          constructor
          · unfold expect; simp
          · unfold expect; simp
      | cons c cs ih =>
          have hlin : ∀ P : Dist (Fin n → Bool),
              expect P (fun y => ((c :: cs).map (fun d => clauseTerm d T y)).sum) =
              alivePow c T * expect P (c.fixedSubclause T).falseInd +
              expect P (fun y => (cs.map (fun d => clauseTerm d T y)).sum) := by
            intro P; unfold expect
            simp only [List.map_cons, List.sum_cons, clauseTerm, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun y _ => by ring
          have hprod : alivePow c T * ((1 : ℚ) / (2 : ℚ) ^ (c.fixedSubclause T).width) =
              (1 : ℚ) / (2 : ℚ) ^ c.width := by
            unfold alivePow; rw [← c.width_alive_add_fixed T, pow_add]; ring
          have hU1 : alivePow c T * expect (unifDist (Fin n → Bool)) (c.fixedSubclause T).falseInd =
              (1 : ℚ) / (2 : ℚ) ^ c.width := by
            rw [roClause_falseInd_expect_unif, hprod]
          constructor
          · rw [hlin, hU1, ih.1]; simp
          · rw [hlin]
            have hb := epsBiased_expect_sub_le_l1 hy hδ (c.fixedSubclause T).falseInd
            rw [roClause_falseInd_expect_unif, roClause_falseInd_fourierL1, mul_one] at hb
            have ha_le1 : alivePow c T ≤ 1 := by
              unfold alivePow
              have : (1 : ℚ) ≤ (2 : ℚ) ^ (c.aliveSubclause T).width := by
                exact_mod_cast Nat.one_le_pow _ _ (by decide)
              exact div_le_one_of_le₀ this (by positivity)
            have ha_nn : 0 ≤ alivePow c T := by unfold alivePow; positivity
            have h1 : |alivePow c T * expect D_y (c.fixedSubclause T).falseInd -
                (1 : ℚ) / (2 : ℚ) ^ c.width| ≤ δ_y := by
              rw [← hprod, ← mul_sub, abs_mul, abs_of_nonneg ha_nn]
              exact le_trans (mul_le_mul_of_nonneg_left hb ha_nn) (by nlinarith)
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have hih2 := ih.2
            rw [abs_le] at h1 hih2 ⊢; constructor <;> linarith
    exact haux f.clauses
  -- Bound |𝔼_{D_y}[Z^2] - 𝔼_U[Z^2]| ≤ |f|^2 * δ_y and Var_U(Z) ≤ ∑_c 2^{-|c ∩ T|} 2^{-|c|}.
  have hZ2_aux : ∀ cs : List (ROClause n),
      cs.Pairwise (fun c₁ c₂ => Disjoint c₁.vars c₂.vars) →
      expect (unifDist (Fin n → Bool))
        (fun y => ((cs.map (fun c => clauseTerm c T y)).sum -
          (cs.map (fun c => (1 : ℚ) / (2 : ℚ) ^ c.width)).sum) ^ 2) ≤
        (cs.map (fun c => alivePow c T * ((1 : ℚ) / (2 : ℚ) ^ c.width))).sum ∧
      |expect D_y (fun y => ((cs.map (fun c => clauseTerm c T y)).sum) ^ 2) -
        expect (unifDist (Fin n → Bool)) (fun y => ((cs.map (fun c => clauseTerm c T y)).sum) ^ 2)| ≤
        (cs.length : ℚ) ^ 2 * δ_y := by
    intro cs
    induction cs with
    | nil =>
        intro _
        constructor
        · unfold expect; simp
        · unfold expect; simp
    | cons c cs ih =>
        intro hpw
        obtain ⟨hdisj, hpw'⟩ := List.pairwise_cons.mp hpw
        obtain ⟨ihVar, ihSq⟩ := ih hpw'
        let S_cs : (Fin n → Bool) → ℚ := fun y => (cs.map (fun d => clauseTerm d T y)).sum
        let μ_cs : ℚ := (cs.map (fun d => (1 : ℚ) / (2 : ℚ) ^ d.width)).sum
        let μ_c : ℚ := (1 : ℚ) / (2 : ℚ) ^ c.width
        have halive_le1 : ∀ d : ROClause n, alivePow d T ≤ 1 := fun d => by
          unfold alivePow
          exact div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_pow _ 2 (by decide)) (by positivity)
        have hdisjU : ∀ (ds : List (ROClause n)), (∀ d ∈ ds, Disjoint c.vars d.vars) →
            Disjoint c.vars (ds.foldr (fun (d : ROClause n) acc => d.vars ∪ acc) ∅) := by
          intro ds; induction ds with
          | nil => intro _; simp
          | cons d ds ihd =>
              intro hd; simp only [List.foldr_cons]
              exact Finset.disjoint_union_right.mpr
                ⟨hd d List.mem_cons_self, ihd (fun e he => hd e (List.mem_cons_of_mem d he))⟩
        have hct_dep : ∀ d : ROClause n, DependsOnlyOn d.vars (fun y => clauseTerm d T y) := by
          intro d x y hxy; dsimp only; unfold clauseTerm; congr 1
          refine (d.fixedSubclause T).falseInd_dependsOnlyOn x y fun i hi => ?_
          apply hxy
          simp only [ROClause.vars, ROClause.fixedSubclause, List.mem_toFinset,
            List.mem_map, List.mem_filter] at hi ⊢
          obtain ⟨l, ⟨hl, _⟩, rfl⟩ := hi; exact ⟨l, hl, rfl⟩
        have hS_dep : ∀ (ds : List (ROClause n)),
            DependsOnlyOn (ds.foldr (fun (d : ROClause n) acc => d.vars ∪ acc) ∅)
              (fun y => (ds.map (fun d => clauseTerm d T y)).sum) := by
          intro ds; induction ds with
          | nil => intro _ _ _; simp
          | cons d ds ihd =>
              intro x y hxy; dsimp only; simp only [List.map_cons, List.sum_cons]
              have hd := hct_dep d x y (fun i hi => hxy i (Finset.mem_union_left _ hi))
              have hrest := ihd x y (fun i hi => hxy i (Finset.mem_union_right _ hi))
              dsimp only at hd hrest; rw [hd, hrest]
        have hc_dep : DependsOnlyOn c.vars (fun y => clauseTerm c T y - μ_c) := fun x y hxy => by
          have h := hct_dep c x y hxy; dsimp only at h ⊢; rw [h]
        have hSc_dep : DependsOnlyOn (cs.foldr (fun (d : ROClause n) acc => d.vars ∪ acc) ∅)
            (fun y => S_cs y - μ_cs) := fun x y hxy => by
          dsimp only; congr 1; exact hS_dep cs x y hxy
        have hEc_zero : expect (unifDist (Fin n → Bool)) (fun y => clauseTerm c T y - μ_c) = 0 := by
          have h1 : expect (unifDist (Fin n → Bool)) (fun y => clauseTerm c T y - μ_c) =
              alivePow c T * expect (unifDist (Fin n → Bool)) (c.fixedSubclause T).falseInd - μ_c := by
            unfold expect clauseTerm
            conv_rhs => rw [← one_mul μ_c, ← (unifDist (Fin n → Bool)).sum_one]
            rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun y _ => by ring
          rw [h1, roClause_falseInd_expect_unif]
          unfold alivePow μ_c; rw [← c.width_alive_add_fixed T, pow_add]; ring
        have hcross_zero :
            expect (unifDist (Fin n → Bool)) (fun y => (clauseTerm c T y - μ_c) * (S_cs y - μ_cs)) = 0 := by
          rw [expect_mul_disjoint_unif (hdisjU cs hdisj) hc_dep hSc_dep, hEc_zero, zero_mul]
        have hvar_c :
            expect (unifDist (Fin n → Bool)) (fun y => (clauseTerm c T y - μ_c) ^ 2) ≤
              alivePow c T * μ_c := by
          have hlin : expect (unifDist (Fin n → Bool)) (fun y => (clauseTerm c T y - μ_c) ^ 2) =
              expect (unifDist (Fin n → Bool)) (fun y => (clauseTerm c T y) ^ 2) -
              2 * μ_c * expect (unifDist (Fin n → Bool)) (fun y => clauseTerm c T y - μ_c) - μ_c ^ 2 := by
            unfold expect
            rw [← one_mul (μ_c ^ 2), ← (unifDist (Fin n → Bool)).sum_one, Finset.mul_sum,
              Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun y _ => by ring
          have hsq : expect (unifDist (Fin n → Bool)) (fun y => (clauseTerm c T y) ^ 2) =
              alivePow c T * μ_c := by
            have hpt : ∀ y, (clauseTerm c T y) ^ 2 = (alivePow c T) ^ 2 * (c.fixedSubclause T).falseInd y :=
              fun y => by unfold clauseTerm ROClause.falseInd; split_ifs <;> ring
            simp_rw [hpt]
            have h2 : expect (unifDist (Fin n → Bool))
                (fun y => (alivePow c T) ^ 2 * (c.fixedSubclause T).falseInd y) =
                (alivePow c T) ^ 2 * expect (unifDist (Fin n → Bool)) (c.fixedSubclause T).falseInd := by
              unfold expect; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
            rw [h2, roClause_falseInd_expect_unif]
            unfold alivePow μ_c; rw [← c.width_alive_add_fixed T, pow_add]; ring
          rw [hlin, hEc_zero, hsq]
          have : 0 ≤ μ_c ^ 2 := by positivity
          linarith
        constructor
        · have hdecomp :
              expect (unifDist (Fin n → Bool))
                (fun y => (((c :: cs).map (fun d => clauseTerm d T y)).sum -
                  ((c :: cs).map (fun d => (1 : ℚ) / (2 : ℚ) ^ d.width)).sum) ^ 2) =
              expect (unifDist (Fin n → Bool)) (fun y => (clauseTerm c T y - μ_c) ^ 2) +
              2 * expect (unifDist (Fin n → Bool)) (fun y => (clauseTerm c T y - μ_c) * (S_cs y - μ_cs)) +
              expect (unifDist (Fin n → Bool)) (fun y => (S_cs y - μ_cs) ^ 2) := by
            unfold expect
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun y _ => by simp only [List.map_cons, List.sum_cons, S_cs, μ_cs, μ_c]; ring
          rw [hdecomp, hcross_zero]; simp only [List.map_cons, List.sum_cons]; linarith
        · have hlin2 : ∀ P : Dist (Fin n → Bool),
              expect P (fun y => (((c :: cs).map (fun d => clauseTerm d T y)).sum) ^ 2) =
              expect P (fun y => (clauseTerm c T y) ^ 2) +
              2 * expect P (fun y => clauseTerm c T y * S_cs y) +
              expect P (fun y => (S_cs y) ^ 2) := by
            intro P; unfold expect
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun y _ => by simp only [List.map_cons, List.sum_cons, S_cs]; ring
          rw [hlin2 D_y, hlin2 (unifDist (Fin n → Bool))]
          have herr_c2 : |expect D_y (fun y => (clauseTerm c T y) ^ 2) -
              expect (unifDist (Fin n → Bool)) (fun y => (clauseTerm c T y) ^ 2)| ≤ δ_y := by
            have hpt : (fun y => (clauseTerm c T y) ^ 2) =
                fun y => (alivePow c T) ^ 2 * (c.fixedSubclause T).falseInd y :=
              funext fun y => by unfold clauseTerm ROClause.falseInd; split_ifs <;> ring
            rw [hpt]
            have hb := epsBiased_expect_sub_le_l1 hy hδ
              (fun y => (alivePow c T) ^ 2 * (c.fixedSubclause T).falseInd y)
            have habs : |(alivePow c T) ^ 2| = (alivePow c T) ^ 2 := abs_of_nonneg (by positivity)
            rw [fourierL1_smul, roClause_falseInd_fourierL1, mul_one, habs] at hb
            have ha_nn : 0 ≤ alivePow c T := by unfold alivePow; positivity
            have hsq1 : (alivePow c T) ^ 2 ≤ 1 := by nlinarith [halive_le1 c]
            exact le_trans hb (by nlinarith)
          have herr_cross : |expect D_y (fun y => clauseTerm c T y * S_cs y) -
              expect (unifDist (Fin n → Bool)) (fun y => clauseTerm c T y * S_cs y)| ≤
              (cs.length : ℚ) * δ_y := by
            have hcross_aux : ∀ (ds : List (ROClause n)), (∀ d ∈ ds, Disjoint c.vars d.vars) →
                |expect D_y (fun y => clauseTerm c T y * (ds.map (fun d => clauseTerm d T y)).sum) -
                 expect (unifDist (Fin n → Bool))
                   (fun y => clauseTerm c T y * (ds.map (fun d => clauseTerm d T y)).sum)| ≤
                (ds.length : ℚ) * δ_y := by
              intro ds; induction ds with
              | nil => intro _; unfold expect; simp
              | cons d ds ihd =>
                  intro hds
                  have hlin3 : ∀ P : Dist (Fin n → Bool),
                      expect P (fun y => clauseTerm c T y * ((d :: ds).map (fun e => clauseTerm e T y)).sum) =
                      expect P (fun y => clauseTerm c T y * clauseTerm d T y) +
                      expect P (fun y => clauseTerm c T y * (ds.map (fun e => clauseTerm e T y)).sum) := by
                    intro P; unfold expect; rw [← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun y _ => by simp only [List.map_cons, List.sum_cons]; ring
                  rw [hlin3 D_y, hlin3 (unifDist (Fin n → Bool))]
                  have hcd_err : |expect D_y (fun y => clauseTerm c T y * clauseTerm d T y) -
                      expect (unifDist (Fin n → Bool)) (fun y => clauseTerm c T y * clauseTerm d T y)| ≤ δ_y := by
                    have hpt : (fun y => clauseTerm c T y * clauseTerm d T y) =
                        fun y => (alivePow c T * alivePow d T) *
                          ((c.fixedSubclause T).falseInd y * (d.fixedSubclause T).falseInd y) :=
                      funext fun y => by unfold clauseTerm; ring
                    rw [hpt]
                    have hb := epsBiased_expect_sub_le_l1 hy hδ
                      (fun y => (alivePow c T * alivePow d T) *
                        ((c.fixedSubclause T).falseInd y * (d.fixedSubclause T).falseInd y))
                    have habs : |alivePow c T * alivePow d T| = alivePow c T * alivePow d T :=
                      abs_of_nonneg (by unfold alivePow; positivity)
                    rw [fourierL1_smul, hpair_l1 c d (hds d List.mem_cons_self), mul_one, habs] at hb
                    have ha1_nn : 0 ≤ alivePow c T := by unfold alivePow; positivity
                    have ha2_nn : 0 ≤ alivePow d T := by unfold alivePow; positivity
                    have hmul1 : alivePow c T * alivePow d T ≤ 1 := by
                      nlinarith [halive_le1 c, halive_le1 d]
                    exact le_trans hb (by nlinarith)
                  have hihd := ihd (fun e he => hds e (List.mem_cons_of_mem d he))
                  simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
                  rw [abs_le] at hcd_err hihd ⊢; constructor <;> linarith
            exact hcross_aux cs hdisj
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          rw [abs_le] at herr_c2 herr_cross ihSq ⊢
          constructor <;> nlinarith
  obtain ⟨hVarU, hSqErr⟩ := hZ2_aux f.clauses f.disjoint_clauses
  have hexpand : ∀ P : Dist (Fin n → Bool),
      expect P (fun y => (clauseTermSum f T y - f.weight) ^ 2) =
        expect P (fun y => (clauseTermSum f T y) ^ 2) -
        2 * f.weight * expect P (fun y => clauseTermSum f T y) + f.weight ^ 2 := by
    intro P; unfold expect
    have hsum1 := P.sum_one
    calc
      ∑ y, P.p y * (clauseTermSum f T y - f.weight) ^ 2
          = ∑ y, P.p y * (clauseTermSum f T y) ^ 2 -
            2 * f.weight * ∑ y, P.p y * clauseTermSum f T y +
            (∑ y, P.p y) * f.weight ^ 2 := by
            rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun y _ => by ring
      _ = _ := by rw [hsum1, one_mul]
  rw [hexpand D_y]
  have hU_exp := hexpand (unifDist (Fin n → Bool))
  have hU_var : expect (unifDist (Fin n → Bool)) (fun y => (clauseTermSum f T y - f.weight) ^ 2) ≤
      (f.clauses.map (fun c => alivePow c T * ((1 : ℚ) / (2 : ℚ) ^ c.width))).sum := hVarU
  have hZ1 := hZ_mean.1
  have hZ2 := (abs_le.mp hZ_mean.2).1
  have hSq2 : expect D_y (fun y => (clauseTermSum f T y) ^ 2) -
      expect (unifDist (Fin n → Bool)) (fun y => (clauseTermSum f T y) ^ 2) ≤
      (f.clauses.length : ℚ) ^ 2 * δ_y := (abs_le.mp hSqErr).2
  have hwt_nn := f.weight_nonneg
  nlinarith

/-- Clamping helper `clamp01 q = max 0 (min 1 q)`. -/
def clamp01 (q : ℚ) : ℚ := max 0 (min 1 q)

/-- `clamp01 q` always lies in `[0, 1]` and is 1-Lipschitz relative to any `p ∈ [0, 1]`. -/
theorem clamp01_bounds_and_lip (q p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ clamp01 q ∧ clamp01 q ≤ 1 ∧ |p - clamp01 q| ≤ |p - q| := by
  unfold clamp01
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _), ?_⟩
  by_cases hq1 : q ≤ 1
  · rw [min_eq_right hq1]
    by_cases hq0 : 0 ≤ q
    · rw [max_eq_right hq0]
    · rw [max_eq_left (le_of_not_ge hq0)]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  · rw [min_eq_left (le_of_not_ge hq1), max_eq_right zero_le_one]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-- Fubini factorization of expectation over a product distribution. -/
theorem expect_prodDist_eq {α β : Type} [Fintype α] [Fintype β]
    (D₁ : Dist α) (D₂ : Dist β) (g : α × β → ℚ) :
    expect (prodDist D₁ D₂) g = expect D₁ (fun a => expect D₂ (fun b => g (a, b))) := by
  unfold expect prodDist
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

/-- Expectation of a constant function under any distribution is that constant. -/
theorem expect_const {α : Type} [Fintype α] (D : Dist α) (c : ℚ) :
    expect D (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, D.sum_one, one_mul]

/-- Linearity of `expect`: addition. -/
theorem expect_add {α : Type} [Fintype α] (D : Dist α) (f g : α → ℚ) :
    expect D (fun x => f x + g x) = expect D f + expect D g := by
  unfold expect
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Linearity of `expect`: left scalar multiplication. -/
theorem expect_mul_const {α : Type} [Fintype α] (D : Dist α) (c : ℚ) (f : α → ℚ) :
    expect D (fun x => c * f x) = c * expect D f := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **Wide-Clause Restriction-Expectation Concentration (`gmrtv12_wide_expect_concentration`):**
If every clause of `f : ROCNF n` has width `c.width ≥ W₀`, `f.clauses.length ≤ n`, and
`f.weight ≤ BNat`, then for any `δ_T`-biased `D_T`, `δ_y`-biased `D_y`, tail level `t_tail`, and
tolerance `0 < γ ≤ 1`, letting `r := 2 * (BNat + 1) + (t_tail + 1) / 2` and
`c_wide := clamp01 (taylorExpNeg f.weight (2 * r))`:
`𝔼_{T, y}[|restrictExpect f T y - c_wide|]` is bounded purely in terms of `(3/4)^{W₀}`, `δ_T`,
`δ_y`, `γ`, `BNat`, and `t_tail`. -/
theorem gmrtv12_wide_expect_concentration {n W₀ BNat t_tail : Nat}
    {D_T D_y : Dist (Fin n → Bool)} {δ_T δ_y γ : ℚ}
    (hT : IsEpsBiased D_T δ_T) (hδT : 0 ≤ δ_T)
    (hy : IsEpsBiased D_y δ_y) (hδy : 0 ≤ δ_y)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (f : ROCNF n) (hwide : ∀ c ∈ f.clauses, W₀ ≤ c.width)
    (hlen : f.clauses.length ≤ n) (hwt : f.weight ≤ (BNat : ℚ)) :
    let r := 2 * (BNat + 1) + (t_tail + 1) / 2
    let c_wide := clamp01 (taylorExpNeg f.weight (2 * r))
    expect (prodDist D_T D_y) (fun p => |restrictExpect f p.1 p.2 - c_wide|) ≤
      (1 : ℚ) / (2 : ℚ) ^ t_tail +
      (3 / 2 : ℚ) * γ * taylorCap (BNat + 1) +
      (1 / γ ^ 2) * ((((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ)) +
        ((n : ℚ) ^ 2 + 2 * (BNat : ℚ) * (n : ℚ)) * δ_y) +
      (1 / γ) * ((((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ)) + (n : ℚ) * δ_y) := by
  intro r c_wide
  have h2r_ge : 4 * (BNat + 1) + t_tail ≤ 2 * r := by dsimp only [r]; omega
  have hpointwise : ∀ T y : Fin n → Bool,
      |restrictExpect f T y - c_wide| ≤
        (1 : ℚ) / (2 : ℚ) ^ t_tail +
        (3 / 2 : ℚ) * γ * taylorCap (BNat + 1) +
        (1 / γ ^ 2) * (clauseTermSum f T y - f.weight) ^ 2 +
        (1 / γ) * clauseTermSqSum f T y := by
    intro T y
    have hg := restrictExpect_bounds f T y
    have hc := clamp01_bounds_and_lip (taylorExpNeg f.weight (2 * r)) (restrictExpect f T y) hg.1 hg.2
    have hZ_nn : 0 ≤ clauseTermSum f T y :=
      List.sum_nonneg (by
        intro q hq; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq; exact (clauseTerm_bounds c T y).1)
    have hQ_nn : 0 ≤ clauseTermSqSum f T y :=
      List.sum_nonneg (by intro q hq; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq; positivity)
    have hcap_pos : 0 < taylorCap (BNat + 1) := taylorCap_pos (BNat + 1)
    have ht_nn : (0 : ℚ) ≤ (1 : ℚ) / (2 : ℚ) ^ t_tail := by positivity
    have hterm_var_nn : 0 ≤ (1 / γ ^ 2) * (clauseTermSum f T y - f.weight) ^ 2 := by positivity
    have hterm_sq_nn : 0 ≤ (1 / γ) * clauseTermSqSum f T y := by positivity
    by_cases hgood : |clauseTermSum f T y - f.weight| ≤ γ ∧ clauseTermSqSum f T y ≤ γ
    · have hZ_le : clauseTermSum f T y ≤ ((BNat + 1 : Nat) : ℚ) := by
        have h1 := (abs_le.mp hgood.1).2
        push_cast; linarith
      have hμ_le : f.weight ≤ ((BNat + 1 : Nat) : ℚ) := by push_cast; linarith
      let us : List ℚ := f.clauses.map (fun c => clauseTerm c T y)
      have hus01 : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1 := by
        intro u hu; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hu; exact clauseTerm_bounds c T y
      have hus_sum : us.sum = clauseTermSum f T y := rfl
      have hus_sq : (us.map (fun u => u ^ 2)).sum = clauseTermSqSum f T y := by
        unfold clauseTermSqSum; simp only [us, List.map_map]; rfl
      have hprod_eq : restrictExpect f T y = (us.map (fun u => 1 - u)).prod := by
        unfold restrictExpect
        rw [gmrtv12_restriction_expect_eq_prod f ⟨T, y⟩]
        simp only [us, List.map_map, clauseTerm, alivePow]; rfl
      have happrox := prod_one_sub_sub_taylorExpNeg_le us hus01 (M := BNat + 1)
        (by rw [hus_sum]; exact hZ_le) r
      rw [← hprod_eq, hus_sum, hus_sq] at happrox
      have htail : clauseTermSum f T y ^ (2 * r) / ((2 * r).factorial : ℚ) ≤
          (1 : ℚ) / (2 : ℚ) ^ t_tail :=
        pow_div_fact_le_inv_two_pow hZ_nn hZ_le h2r_ge
      have hlip := abs_taylorExpNeg_sub_le hZ_nn f.weight_nonneg hZ_le hμ_le (2 * r)
      have hlip_le : |taylorExpNeg (clauseTermSum f T y) (2 * r) - taylorExpNeg f.weight (2 * r)| ≤
          γ * taylorCap (BNat + 1) :=
        le_trans hlip (mul_le_mul_of_nonneg_right hgood.1 (le_of_lt hcap_pos))
      have hQ_le : (1 / 2 : ℚ) * clauseTermSqSum f T y * taylorCap (BNat + 1) ≤
          (1 / 2 : ℚ) * γ * taylorCap (BNat + 1) := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hgood.2 (by norm_num : (0 : ℚ) ≤ 1 / 2))
          (le_of_lt hcap_pos)
        linarith
      have htri : |restrictExpect f T y - taylorExpNeg f.weight (2 * r)| ≤
          |restrictExpect f T y - taylorExpNeg (clauseTermSum f T y) (2 * r)| +
          |taylorExpNeg (clauseTermSum f T y) (2 * r) - taylorExpNeg f.weight (2 * r)| := by
        have hrew : restrictExpect f T y - taylorExpNeg f.weight (2 * r) =
            (restrictExpect f T y - taylorExpNeg (clauseTermSum f T y) (2 * r)) +
            (taylorExpNeg (clauseTermSum f T y) (2 * r) - taylorExpNeg f.weight (2 * r)) := by ring
        rw [hrew]; exact abs_add_le _ _
      have hclip : |restrictExpect f T y - c_wide| ≤
          |restrictExpect f T y - taylorExpNeg f.weight (2 * r)| := hc.2.2
      linarith
    · have habs_le1 : |restrictExpect f T y - c_wide| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hg.1, hg.2, hc.1, hc.2.1]
      have hbad : 1 ≤ (1 / γ ^ 2) * (clauseTermSum f T y - f.weight) ^ 2 +
          (1 / γ) * clauseTermSqSum f T y := by
        rw [not_and_or] at hgood
        rcases hgood with hZbad | hQbad
        · push Not at hZbad
          have hsq : γ ^ 2 ≤ (clauseTermSum f T y - f.weight) ^ 2 := by
            have := mul_le_mul (le_of_lt hZbad) (le_of_lt hZbad) (le_of_lt hγ0) (abs_nonneg _)
            rw [← sq, ← sq, sq_abs] at this; exact this
          have h1 : 1 ≤ (1 / γ ^ 2) * (clauseTermSum f T y - f.weight) ^ 2 := by
            rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
            exact hsq
          linarith
        · push Not at hQbad
          have h1 : 1 ≤ (1 / γ) * clauseTermSqSum f T y := by
            rw [one_div, inv_mul_eq_div, one_le_div hγ0]
            exact le_of_lt hQbad
          linarith
      have hγcap : 0 ≤ (3 / 2 : ℚ) * γ * taylorCap (BNat + 1) := by positivity
      linarith
  have hE_le : expect (prodDist D_T D_y) (fun p => |restrictExpect f p.1 p.2 - c_wide|) ≤
      (1 : ℚ) / (2 : ℚ) ^ t_tail +
      (3 / 2 : ℚ) * γ * taylorCap (BNat + 1) +
      (1 / γ ^ 2) * expect (prodDist D_T D_y) (fun p => (clauseTermSum f p.1 p.2 - f.weight) ^ 2) +
      (1 / γ) * expect (prodDist D_T D_y) (fun p => clauseTermSqSum f p.1 p.2) := by
    have hpt := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpointwise p.1 p.2) ((prodDist D_T D_y).nonneg p)
    have hsum_rhs : expect (prodDist D_T D_y) (fun p =>
        (1 : ℚ) / (2 : ℚ) ^ t_tail +
        (3 / 2 : ℚ) * γ * taylorCap (BNat + 1) +
        (1 / γ ^ 2) * (clauseTermSum f p.1 p.2 - f.weight) ^ 2 +
        (1 / γ) * clauseTermSqSum f p.1 p.2) =
        (1 : ℚ) / (2 : ℚ) ^ t_tail +
        (3 / 2 : ℚ) * γ * taylorCap (BNat + 1) +
        (1 / γ ^ 2) * expect (prodDist D_T D_y) (fun p => (clauseTermSum f p.1 p.2 - f.weight) ^ 2) +
        (1 / γ) * expect (prodDist D_T D_y) (fun p => clauseTermSqSum f p.1 p.2) := by
      rw [expect_add, expect_add, expect_add, expect_const, expect_const,
        expect_mul_const, expect_mul_const]
    exact le_trans hpt (le_of_eq hsum_rhs)
  have hS_T : expect D_T (fun T =>
      (f.clauses.map (fun c => alivePow c T * ((1 : ℚ) / (2 : ℚ) ^ c.width))).sum) ≤
      ((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ) := by
    have haux : ∀ cs : List (ROClause n), (∀ c ∈ cs, W₀ ≤ c.width) →
        expect D_T (fun T => (cs.map (fun c => alivePow c T * ((1 : ℚ) / (2 : ℚ) ^ c.width))).sum) ≤
        ((3 / 4 : ℚ) ^ W₀ + δ_T) * (cs.map (fun c => (1 : ℚ) / (2 : ℚ) ^ c.width)).sum := by
      intro cs hcs
      induction cs with
      | nil => unfold expect; simp
      | cons c cs ih =>
          have hlin : expect D_T (fun T =>
              ((c :: cs).map (fun d => alivePow d T * ((1 : ℚ) / (2 : ℚ) ^ d.width))).sum) =
              expect D_T (alivePow c) * ((1 : ℚ) / (2 : ℚ) ^ c.width) +
              expect D_T (fun T =>
                (cs.map (fun d => alivePow d T * ((1 : ℚ) / (2 : ℚ) ^ d.width))).sum) := by
            simp only [List.map_cons, List.sum_cons, expect_add]
            congr 1
            unfold expect; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun T _ => by ring
          rw [hlin]
          have ha := expect_alivePow_le_of_epsBiased hT hδT c
          have hpow : (3 / 4 : ℚ) ^ c.width ≤ (3 / 4 : ℚ) ^ W₀ :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (hcs c List.mem_cons_self)
          have h1 : expect D_T (alivePow c) * ((1 : ℚ) / (2 : ℚ) ^ c.width) ≤
              ((3 / 4 : ℚ) ^ W₀ + δ_T) * ((1 : ℚ) / (2 : ℚ) ^ c.width) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have h2 := ih (fun d hd => hcs d (List.mem_cons_of_mem c hd))
          simp only [List.map_cons, List.sum_cons]
          linarith
    exact le_trans (haux f.clauses hwide)
      (mul_le_mul_of_nonneg_left hwt (by positivity))
  have hlen_q : (f.clauses.length : ℚ) ≤ (n : ℚ) := by exact_mod_cast hlen
  have hvar_bd : expect (prodDist D_T D_y) (fun p => (clauseTermSum f p.1 p.2 - f.weight) ^ 2) ≤
      ((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ) + ((n : ℚ) ^ 2 + 2 * (BNat : ℚ) * (n : ℚ)) * δ_y := by
    rw [expect_prodDist_eq]
    have hstep : expect D_T (fun T => expect D_y (fun y => (clauseTermSum f T y - f.weight) ^ 2)) ≤
        expect D_T (fun T =>
          (f.clauses.map (fun c => alivePow c T * ((1 : ℚ) / (2 : ℚ) ^ c.width))).sum +
          ((f.clauses.length : ℚ) ^ 2 + 2 * f.weight * (f.clauses.length : ℚ)) * δ_y) :=
      Finset.sum_le_sum fun T _ =>
        mul_le_mul_of_nonneg_left (expect_clauseTermSum_var_le hy hδy f T) (D_T.nonneg T)
    rw [expect_add, expect_const] at hstep
    have hcoeff : (f.clauses.length : ℚ) ^ 2 + 2 * f.weight * (f.clauses.length : ℚ) ≤
        (n : ℚ) ^ 2 + 2 * (BNat : ℚ) * (n : ℚ) := by
      have hwt_nn := f.weight_nonneg
      have hlen_nn : (0 : ℚ) ≤ (f.clauses.length : ℚ) := Nat.cast_nonneg _
      nlinarith
    have hmul : ((f.clauses.length : ℚ) ^ 2 + 2 * f.weight * (f.clauses.length : ℚ)) * δ_y ≤
        ((n : ℚ) ^ 2 + 2 * (BNat : ℚ) * (n : ℚ)) * δ_y :=
      mul_le_mul_of_nonneg_right hcoeff hδy
    linarith
  have hsq_bd : expect (prodDist D_T D_y) (fun p => clauseTermSqSum f p.1 p.2) ≤
      ((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ) + (n : ℚ) * δ_y := by
    rw [expect_prodDist_eq]
    have hstep : expect D_T (fun T => expect D_y (fun y => clauseTermSqSum f T y)) ≤
        expect D_T (fun T =>
          (f.clauses.map (fun c => alivePow c T * ((1 : ℚ) / (2 : ℚ) ^ c.width))).sum +
          (f.clauses.length : ℚ) * δ_y) :=
      Finset.sum_le_sum fun T _ =>
        mul_le_mul_of_nonneg_left (expect_clauseTermSqSum_le hy hδy f T) (D_T.nonneg T)
    rw [expect_add, expect_const] at hstep
    have hmul : (f.clauses.length : ℚ) * δ_y ≤ (n : ℚ) * δ_y :=
      mul_le_mul_of_nonneg_right hlen_q hδy
    linarith
  have h1 : (1 / γ ^ 2) * expect (prodDist D_T D_y)
      (fun p => (clauseTermSum f p.1 p.2 - f.weight) ^ 2) ≤
      (1 / γ ^ 2) * ((((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ)) +
        ((n : ℚ) ^ 2 + 2 * (BNat : ℚ) * (n : ℚ)) * δ_y) :=
    mul_le_mul_of_nonneg_left hvar_bd (by positivity)
  have h2 : (1 / γ) * expect (prodDist D_T D_y) (fun p => clauseTermSqSum f p.1 p.2) ≤
      (1 / γ) * ((((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ)) + (n : ℚ) * δ_y) :=
    mul_le_mul_of_nonneg_left hsq_bd (by positivity)
  linarith

/-- Filter the clauses of an `ROCNF` by a boolean predicate `p`, preserving pairwise disjointness. -/
def filterClauses {n : Nat} (f : ROCNF n) (p : ROClause n → Bool) : ROCNF n where
  clauses := f.clauses.filter p
  disjoint_clauses := f.disjoint_clauses.sublist List.filter_sublist

/-- Filtering a list by `p` and `!p` splits any mapped product into two factors. -/
theorem list_map_prod_filter_split {α : Type} (xs : List α) (p : α → Bool) (g : α → ℚ) :
    (xs.map g).prod =
      ((xs.filter p).map g).prod * ((xs.filter (fun a => !p a)).map g).prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.map_cons, List.prod_cons, List.filter_cons]
      cases hp : p a
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.map_cons, List.prod_cons]
        rw [ih]; ring
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.map_cons, List.prod_cons]
        rw [ih]; ring

/-- Filtering clauses of an `ROCNF` does not increase its total weight. -/
theorem rocnf_filterClauses_weight_le {n : Nat} (f : ROCNF n) (p : ROClause n → Bool) :
    (filterClauses f p).weight ≤ f.weight := by
  have haux : ∀ cs : List (ROClause n),
      ((cs.filter p).map (fun c => (1 : ℚ) / (2 : ℚ) ^ c.width)).sum ≤
      (cs.map (fun c => (1 : ℚ) / (2 : ℚ) ^ c.width)).sum := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases p c
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have : (0 : ℚ) ≤ (1 : ℚ) / (2 : ℚ) ^ c.width := by positivity
          linarith
        · simp only [↓reduceIte, List.map_cons, List.sum_cons]
          linarith
  exact haux f.clauses

/-- Splitting an `ROCNF` by a clause predicate splits `restrictExpect` into a product. -/
theorem restrictExpect_filter_split {n : Nat} (f : ROCNF n) (p : ROClause n → Bool)
    (T y : Fin n → Bool) :
    restrictExpect f T y =
      restrictExpect (filterClauses f p) T y *
      restrictExpect (filterClauses f (fun c => !p c)) T y := by
  unfold restrictExpect
  rw [gmrtv12_restriction_expect_eq_prod f ⟨T, y⟩,
    gmrtv12_restriction_expect_eq_prod (filterClauses f p) ⟨T, y⟩,
    gmrtv12_restriction_expect_eq_prod (filterClauses f (fun c => !p c)) ⟨T, y⟩]
  exact list_map_prod_filter_split f.clauses p _

/-- Clause count bound for narrow clauses: if every clause of `f` has `c.width < W₀` and
`f.weight ≤ BNat`, then `f.clauses.length ≤ BNat * 2 ^ W₀`. -/
theorem rocnf_narrow_length_le {n W₀ BNat : Nat} (f : ROCNF n)
    (hnarrow : ∀ c ∈ f.clauses, c.width < W₀) (hwt : f.weight ≤ (BNat : ℚ)) :
    f.clauses.length ≤ BNat * 2 ^ W₀ := by
  have hsum_ge : (f.clauses.length : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ W₀) ≤ f.weight := by
    have haux : ∀ cs : List (ROClause n), (∀ c ∈ cs, c.width < W₀) →
        (cs.length : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ W₀) ≤
        (cs.map (fun c => (1 : ℚ) / (2 : ℚ) ^ c.width)).sum := by
      intro cs hcs
      induction cs with
      | nil => simp
      | cons c cs ih =>
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
          have hcw : c.width ≤ W₀ := le_of_lt (hcs c List.mem_cons_self)
          have h2 : (2 : ℚ) ^ c.width ≤ (2 : ℚ) ^ W₀ := by
            exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hcw
          have h1 : (1 : ℚ) / (2 : ℚ) ^ W₀ ≤ (1 : ℚ) / (2 : ℚ) ^ c.width :=
            one_div_le_one_div_of_le (by positivity) h2
          have hih := ih (fun d hd => hcs d (List.mem_cons_of_mem c hd))
          linarith
    exact haux f.clauses hnarrow
  have h2W : (0 : ℚ) < (2 : ℚ) ^ W₀ := by positivity
  have hq : (f.clauses.length : ℚ) ≤ (BNat : ℚ) * (2 : ℚ) ^ W₀ := by
    have hmul := mul_le_mul_of_nonneg_right (le_trans hsum_ge hwt) (le_of_lt h2W)
    have hsimp : (f.clauses.length : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ W₀) * (2 : ℚ) ^ W₀ =
        (f.clauses.length : ℚ) := by field_simp [ne_of_gt h2W]
    linarith
  exact_mod_cast hq

/-- **Bounded-Weight Single-Round Expectation Preservation
(`gmrtv12_expectation_preservation_bounded`):**
For any `f : ROCNF n` with nonempty clauses (`1 ≤ c.width`) and weight `f.weight ≤ BNat`, any width
split `W₀`, tail level `t_tail`, tolerance `0 < γ ≤ 1`, and `δ_T`-biased `D_T`, `δ_y`-biased `D_y`:
`|𝔼_{T~D_T, y~D_y}[restrictExpect f T y] - 𝔼_U[f.evalQ]|` is bounded by the narrow-clause Bonferroni
error plus twice the wide-clause concentration error (once under `(D_T, D_y)` and once under
`(D_T, U)`). -/
theorem gmrtv12_expectation_preservation_bounded {n W₀ BNat t_tail : Nat}
    {D_T D_y : Dist (Fin n → Bool)} {δ_T δ_y γ : ℚ}
    (hT : IsEpsBiased D_T δ_T) (hδT : 0 ≤ δ_T)
    (hy : IsEpsBiased D_y δ_y) (hδy : 0 ≤ δ_y)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (f : ROCNF n) (hne : ∀ c ∈ f.clauses, 1 ≤ c.width) (hwt : f.weight ≤ (BNat : ℚ)) :
    |expect (prodDist D_T D_y) (fun p => restrictExpect f p.1 p.2) -
        expect (unifDist (Fin n → Bool)) f.evalQ| ≤
      (3 : ℚ) / (2 : ℚ) ^ t_tail +
      3 * γ * taylorCap (BNat + 1) +
      δ_y * ((BNat * 2 ^ W₀ + 1 : Nat) : ℚ) ^ (4 * BNat + t_tail + 2) +
      (2 / γ ^ 2) * (((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ)) +
      (1 / γ ^ 2) * (((n : ℚ) ^ 2 + 2 * (BNat : ℚ) * (n : ℚ)) * δ_y) +
      (2 / γ) * (((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ)) +
      (1 / γ) * ((n : ℚ) * δ_y) := by
  let pNar : ROClause n → Bool := fun c => decide (c.width < W₀)
  let fNar : ROCNF n := filterClauses f pNar
  let fWide : ROCNF n := filterClauses f (fun c => !pNar c)
  have hfNar_wt : fNar.weight ≤ (BNat : ℚ) :=
    le_trans (rocnf_filterClauses_weight_le f pNar) hwt
  have hfWide_wt : fWide.weight ≤ (BNat : ℚ) :=
    le_trans (rocnf_filterClauses_weight_le f (fun c => !pNar c)) hwt
  have hfNar_lt : ∀ c ∈ fNar.clauses, c.width < W₀ := by
    intro c hc
    have hmem := (List.mem_filter.mp hc).2
    simpa [pNar] using hmem
  have hfWide_ge : ∀ c ∈ fWide.clauses, W₀ ≤ c.width := by
    intro c hc
    have hmem := (List.mem_filter.mp hc).2
    simp only [pNar, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hmem
    exact hmem
  have hfNar_len : fNar.clauses.length ≤ BNat * 2 ^ W₀ :=
    rocnf_narrow_length_le fNar hfNar_lt hfNar_wt
  have hfWide_len : fWide.clauses.length ≤ n :=
    ROCNF.clauses_length_le_of_nonempty fWide (fun c hc => hne c (List.mem_filter.mp hc).1)
  let r := 2 * (BNat + 1) + (t_tail + 1) / 2
  let c_wide := clamp01 (taylorExpNeg fWide.weight (2 * r))
  have hc_bd : 0 ≤ c_wide ∧ c_wide ≤ 1 := by
    have := clamp01_bounds_and_lip (taylorExpNeg fWide.weight (2 * r)) 0 (le_refl 0) zero_le_one
    exact ⟨this.1, this.2.1⟩
  have hwide_Dy := gmrtv12_wide_expect_concentration (W₀ := W₀) (BNat := BNat) (t_tail := t_tail)
    hT hδT hy hδy hγ0 hγ1 fWide hfWide_ge hfWide_len hfWide_wt
  have hwide_U := gmrtv12_wide_expect_concentration (W₀ := W₀) (BNat := BNat) (t_tail := t_tail)
    hT hδT (unifDist_isEpsBiased_zero n) (le_refl 0) hγ0 hγ1 fWide hfWide_ge hfWide_len hfWide_wt
  have hU_eq : expect (unifDist (Fin n → Bool)) f.evalQ =
      expect (prodDist D_T (unifDist (Fin n → Bool))) (fun p => restrictExpect f p.1 p.2) := by
    rw [expect_prodDist_eq]
    have hinner : ∀ T : Fin n → Bool,
        expect (unifDist (Fin n → Bool)) (fun y => restrictExpect f T y) =
          expect (unifDist (Fin n → Bool)) f.evalQ := fun T =>
      expect_fixed_mask_unif T f.evalQ
    simp_rw [hinner]
    rw [expect_const]
  have hU_nar : expect (unifDist (Fin n → Bool)) fNar.evalQ =
      expect (prodDist D_T (unifDist (Fin n → Bool))) (fun p => restrictExpect fNar p.1 p.2) := by
    rw [expect_prodDist_eq]
    have hinner : ∀ T : Fin n → Bool,
        expect (unifDist (Fin n → Bool)) (fun y => restrictExpect fNar T y) =
          expect (unifDist (Fin n → Bool)) fNar.evalQ := fun T =>
      expect_fixed_mask_unif T fNar.evalQ
    simp_rw [hinner]
    rw [expect_const]
  have hnar_err :
      |expect (prodDist D_T D_y) (fun p => restrictExpect fNar p.1 p.2) -
        expect (prodDist D_T (unifDist (Fin n → Bool))) (fun p => restrictExpect fNar p.1 p.2)| ≤
      (1 : ℚ) / (2 : ℚ) ^ t_tail +
        δ_y * ((BNat * 2 ^ W₀ + 1 : Nat) : ℚ) ^ (4 * BNat + t_tail + 2) := by
    rw [← hU_nar, expect_prodDist_eq]
    have hsub : expect D_T (fun T => expect D_y (fun y => restrictExpect fNar T y)) -
        expect (unifDist (Fin n → Bool)) fNar.evalQ =
        expect D_T (fun T => expect D_y (fun y => restrictExpect fNar T y) -
          expect (unifDist (Fin n → Bool)) fNar.evalQ) := by
      have h1 : expect (unifDist (Fin n → Bool)) fNar.evalQ =
          expect D_T (fun _ => expect (unifDist (Fin n → Bool)) fNar.evalQ) :=
        (expect_const D_T _).symm
      conv_lhs => rw [h1]
      unfold expect
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun T _ => by ring
    rw [hsub]
    calc
      |expect D_T (fun T => expect D_y (fun y => restrictExpect fNar T y) -
          expect (unifDist (Fin n → Bool)) fNar.evalQ)|
          ≤ ∑ T, D_T.p T * |expect D_y (fun y => restrictExpect fNar T y) -
              expect (unifDist (Fin n → Bool)) fNar.evalQ| := by
            unfold expect
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun T _ => ?_)
            rw [abs_mul, abs_of_nonneg (D_T.nonneg T)]
      _ ≤ ∑ T, D_T.p T * ((1 : ℚ) / (2 : ℚ) ^ t_tail +
            δ_y * ((BNat * 2 ^ W₀ + 1 : Nat) : ℚ) ^ (4 * BNat + t_tail + 2)) :=
            Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left
              (rocnf_restricted_bonferroni_epsBiased (M := BNat * 2 ^ W₀) (BNat := BNat)
                (t := t_tail) hy hδy fNar T hfNar_len hfNar_wt)
              (D_T.nonneg T)
      _ = (1 : ℚ) / (2 : ℚ) ^ t_tail +
            δ_y * ((BNat * 2 ^ W₀ + 1 : Nat) : ℚ) ^ (4 * BNat + t_tail + 2) := by
            rw [← Finset.sum_mul, D_T.sum_one, one_mul]
  have hcouple : ∀ P : Dist (Fin n → Bool),
      |expect (prodDist D_T P) (fun p => restrictExpect f p.1 p.2) -
        c_wide * expect (prodDist D_T P) (fun p => restrictExpect fNar p.1 p.2)| ≤
      expect (prodDist D_T P) (fun p => |restrictExpect fWide p.1 p.2 - c_wide|) := by
    intro P
    have hdiff : expect (prodDist D_T P) (fun p => restrictExpect f p.1 p.2) -
        c_wide * expect (prodDist D_T P) (fun p => restrictExpect fNar p.1 p.2) =
        expect (prodDist D_T P) (fun p =>
          restrictExpect fNar p.1 p.2 * (restrictExpect fWide p.1 p.2 - c_wide)) := by
      unfold expect
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only
      rw [restrictExpect_filter_split f pNar p.1 p.2]
      dsimp only [fNar, fWide]
      ring
    rw [hdiff]
    unfold expect
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul, abs_of_nonneg ((prodDist D_T P).nonneg p), abs_mul]
    have hnb := restrictExpect_bounds fNar p.1 p.2
    rw [abs_of_nonneg hnb.1]
    exact mul_le_mul_of_nonneg_left
      (by
        have := mul_le_mul_of_nonneg_right hnb.2 (abs_nonneg (restrictExpect fWide p.1 p.2 - c_wide))
        linarith)
      ((prodDist D_T P).nonneg p)
  have h1 := hcouple D_y
  have h2 := hcouple (unifDist (Fin n → Bool))
  rw [hU_eq]
  simp only [mul_zero, add_zero] at hwide_U
  have hnar_bd : |c_wide * (expect (prodDist D_T D_y) (fun p => restrictExpect fNar p.1 p.2) -
      expect (prodDist D_T (unifDist (Fin n → Bool))) (fun p => restrictExpect fNar p.1 p.2))| ≤
      (1 : ℚ) / (2 : ℚ) ^ t_tail +
        δ_y * ((BNat * 2 ^ W₀ + 1 : Nat) : ℚ) ^ (4 * BNat + t_tail + 2) := by
    rw [abs_mul, abs_of_nonneg hc_bd.1]
    have hcm := mul_le_mul_of_nonneg_right hc_bd.2
      (abs_nonneg (expect (prodDist D_T D_y) (fun p => restrictExpect fNar p.1 p.2) -
        expect (prodDist D_T (unifDist (Fin n → Bool))) (fun p => restrictExpect fNar p.1 p.2)))
    linarith
  rw [abs_le] at h1 h2 hnar_bd ⊢
  have hrew_dy :
      (1 / γ ^ 2) * ((((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ)) +
        ((n : ℚ) ^ 2 + 2 * (BNat : ℚ) * (n : ℚ)) * δ_y) +
      (1 / γ) * ((((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ)) + (n : ℚ) * δ_y) =
      (1 / γ ^ 2) * (((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ)) +
      (1 / γ ^ 2) * (((n : ℚ) ^ 2 + 2 * (BNat : ℚ) * (n : ℚ)) * δ_y) +
      (1 / γ) * (((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ)) +
      (1 / γ) * ((n : ℚ) * δ_y) := by ring
  have h2a : (2 / γ ^ 2 : ℚ) * (((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ)) =
      2 * ((1 / γ ^ 2) * (((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ))) := by ring
  have h2b : (2 / γ : ℚ) * (((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ)) =
      2 * ((1 / γ) * (((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ))) := by ring
  have h3t : (3 : ℚ) / (2 : ℚ) ^ t_tail = 3 * ((1 : ℚ) / (2 : ℚ) ^ t_tail) := by ring
  constructor <;> linarith

/-- **Unconditional Single-Round Milder Restriction Expectation Preservation
(`gmrtv12_expectation_preservation`):**
For EVERY `f : ROCNF n` (with NO weight, width, or clause-count assumption!), any width split `W₀`,
tail level `t_tail`, tolerance `0 < γ ≤ 1`, and `δ_T`-biased `D_T`, `δ_y`-biased `D_y`, setting
`BNat := 2 * t_tail + 1`:
`|𝔼_{T~D_T, y~D_y}[restrictExpect f T y] - 𝔼_U[f.evalQ]|` is bounded uniformly across all `ROCNF n`
by a pure-rational expression whose narrow-clause Bonferroni exponent is `O(t_tail)` and whose
wide-clause error decays as `(3/4)^{W₀}` plus `δ_T, δ_y` terms. -/
theorem gmrtv12_expectation_preservation {n W₀ t_tail : Nat}
    {D_T D_y : Dist (Fin n → Bool)} {δ_T δ_y γ : ℚ}
    (hT : IsEpsBiased D_T δ_T) (hδT : 0 ≤ δ_T)
    (hy : IsEpsBiased D_y δ_y) (hδy : 0 ≤ δ_y)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (f : ROCNF n) :
    let BNat := 2 * t_tail + 1
    |expect (prodDist D_T D_y) (fun p => restrictExpect f p.1 p.2) -
        expect (unifDist (Fin n → Bool)) f.evalQ| ≤
      (4 : ℚ) / (2 : ℚ) ^ t_tail +
      3 * γ * taylorCap (BNat + 1) +
      δ_y * ((BNat * 2 ^ W₀ + 1 : Nat) : ℚ) ^ (4 * BNat + t_tail + 2) +
      (2 / γ ^ 2) * (((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ)) +
      (1 / γ ^ 2) * (((n : ℚ) ^ 2 + 2 * (BNat : ℚ) * (n : ℚ)) * δ_y) +
      (2 / γ) * (((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ)) +
      (1 / γ) * ((n : ℚ) * δ_y) := by
  intro BNat
  have hcap_pos : 0 < taylorCap (BNat + 1) := taylorCap_pos (BNat + 1)
  have htail_nn : (0 : ℚ) ≤ (1 : ℚ) / (2 : ℚ) ^ t_tail := by positivity
  have hrest_nn : (0 : ℚ) ≤
      3 * γ * taylorCap (BNat + 1) +
      δ_y * ((BNat * 2 ^ W₀ + 1 : Nat) : ℚ) ^ (4 * BNat + t_tail + 2) +
      (2 / γ ^ 2) * (((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ)) +
      (1 / γ ^ 2) * (((n : ℚ) ^ 2 + 2 * (BNat : ℚ) * (n : ℚ)) * δ_y) +
      (2 / γ) * (((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ)) +
      (1 / γ) * ((n : ℚ) * δ_y) := by positivity
  by_cases hemp : ∃ c ∈ f.clauses, c.width = 0
  · obtain ⟨c, hc, hw0⟩ := hemp
    have hnil : c.lits = [] := List.eq_nil_of_length_eq_zero hw0
    have hzero : ∀ x : Fin n → Bool, f.evalQ x = 0 := fun x => by
      have hf : f.eval x = false := by
        unfold ROCNF.eval; rw [List.all_eq_false]
        exact ⟨c, hc, by simp [ROClause.eval, hnil]⟩
      simp [ROCNF.evalQ, hf]
    have hR0 : ∀ T y, restrictExpect f T y = 0 := fun T y => by
      unfold restrictExpect expect; simp [hzero]
    have hE1 : expect (prodDist D_T D_y) (fun p => restrictExpect f p.1 p.2) = 0 := by
      unfold expect; simp [hR0]
    have hE2 : expect (unifDist (Fin n → Bool)) f.evalQ = 0 := by
      unfold expect; simp [hzero]
    rw [hE1, hE2, sub_self, abs_zero]
    have h4 : (0 : ℚ) ≤ (4 : ℚ) / (2 : ℚ) ^ t_tail := by positivity
    linarith
  · push Not at hemp
    have hne : ∀ c ∈ f.clauses, 1 ≤ c.width := fun c hc => Nat.pos_of_ne_zero (hemp c hc)
    by_cases hwt : f.weight ≤ (BNat : ℚ)
    · have hb := gmrtv12_expectation_preservation_bounded (W₀ := W₀) (BNat := BNat) (t_tail := t_tail)
        hT hδT hy hδy hγ0 hγ1 f hne hwt
      have h43 : (4 : ℚ) / (2 : ℚ) ^ t_tail = (3 : ℚ) / (2 : ℚ) ^ t_tail + (1 : ℚ) / (2 : ℚ) ^ t_tail := by
        ring
      linarith
    · push Not at hwt
      have hge2t : 2 * (t_tail : ℚ) ≤ f.weight := by
        have : (BNat : ℚ) = 2 * (t_tail : ℚ) + 1 := by dsimp only [BNat]; push_cast; ring
        linarith
      obtain ⟨f', hlo, hhi, _, hmem', hmon⟩ :=
        rocnf_prefix_of_weight_ge f hne (by positivity) hge2t
      have hne' : ∀ c ∈ f'.clauses, 1 ≤ c.width := fun c hc => hne c (hmem' c hc)
      have hwt' : f'.weight ≤ (BNat : ℚ) := by
        have : (BNat : ℚ) = 2 * (t_tail : ℚ) + 1 := by dsimp only [BNat]; push_cast; ring
        linarith
      have hb := gmrtv12_expectation_preservation_bounded (W₀ := W₀) (BNat := BNat) (t_tail := t_tail)
        hT hδT hy hδy hγ0 hγ1 f' hne' hwt'
      have hU_f' : expect (unifDist (Fin n → Bool)) f'.evalQ ≤ (1 : ℚ) / (2 : ℚ) ^ t_tail :=
        rocnf_expect_unif_le_inv_two_pow_of_weight f' hne' hlo
      have hED_nn : 0 ≤ expect (prodDist D_T D_y) (fun p => restrictExpect f p.1 p.2) :=
        Finset.sum_nonneg fun p _ => mul_nonneg ((prodDist D_T D_y).nonneg p) (restrictExpect_bounds f p.1 p.2).1
      have hEU_nn : 0 ≤ expect (unifDist (Fin n → Bool)) f.evalQ :=
        Finset.sum_nonneg fun x _ => mul_nonneg ((unifDist _).nonneg x)
          (by unfold ROCNF.evalQ; split_ifs <;> norm_num)
      have hED_le : expect (prodDist D_T D_y) (fun p => restrictExpect f p.1 p.2) ≤
          expect (prodDist D_T D_y) (fun p => restrictExpect f' p.1 p.2) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmon _) ((unifDist _).nonneg x))
          ((prodDist D_T D_y).nonneg p)
      have hEU_le : expect (unifDist (Fin n → Bool)) f.evalQ ≤
          expect (unifDist (Fin n → Bool)) f'.evalQ :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmon x) ((unifDist _).nonneg x)
      have h43 : (4 : ℚ) / (2 : ℚ) ^ t_tail = (3 : ℚ) / (2 : ℚ) ^ t_tail + (1 : ℚ) / (2 : ℚ) ^ t_tail := by
        ring
      rw [abs_le] at hb ⊢
      constructor <;> linarith

end ExpectationPreservation

/-! ## Section 4: Iterated Restriction PRG, Multi-Round Survival, & Telescoping -/

section IteratedRestrictionPRG

/-- Two finite distributions with identical expectations on all rational functions are equal. -/
theorem dist_ext_expect {α : Type} [Fintype α] [DecidableEq α] {D₁ D₂ : Dist α}
    (h : ∀ g : α → ℚ, expect D₁ g = expect D₂ g) : D₁ = D₂ := by
  ext a
  have ha := h (fun x => if x = a then 1 else 0)
  unfold expect at ha
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using ha

/-- Identity restriction leaving every coordinate alive (`alive _ = true`, `fill _ = false`). -/
def idRestrict (n : Nat) : PRRestriction n where
  alive _ := true
  fill _ := false

/-- Applying `idRestrict` leaves every vector unchanged. -/
theorem idRestrict_apply {n : Nat} (x : Fin n → Bool) :
    (idRestrict n).apply x = x := by
  funext i; simp [idRestrict, PRRestriction.apply]

/-- Point-mass distribution on `idRestrict n`. -/
def idRestrictDist (n : Nat) : Dist (PRRestriction n) where
  p ρ := if ρ = idRestrict n then 1 else 0
  nonneg ρ := by split_ifs <;> norm_num
  sum_one := by simp

/-- Expectation under `idRestrictDist n` evaluates at `idRestrict n`. -/
theorem expect_idRestrictDist {n : Nat} (g : PRRestriction n → ℚ) :
    expect (idRestrictDist n) g = g (idRestrict n) := by
  unfold expect idRestrictDist
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Applying `idRestrictDist` to any distribution `X` returns `X`. -/
theorem applyRestrictDist_id_left {n : Nat} (X : Dist (Fin n → Bool)) :
    applyRestrictDist (idRestrictDist n) X = X := by
  apply dist_ext_expect; intro g
  simp only [applyRestrictDist, expect_mapDist, expect_prodDist_eq, expect_idRestrictDist,
    idRestrict_apply]

/-- `R`-round composed pseudorandom restriction distribution: `ρ₁ ∘ (ρ₂ ∘ ... ∘ ρ_R)`. -/
def gmrtvCompRestrictDist {n : Nat} : Nat → Dist (Fin n → Bool) → Dist (Fin n → Bool) →
    Dist (PRRestriction n)
  | 0, _, _ => idRestrictDist n
  | R + 1, D_T, D_y =>
      mapDist (fun p : PRRestriction n × PRRestriction n => p.1.comp p.2)
        (prodDist (mkRestrictDist D_T D_y) (gmrtvCompRestrictDist R D_T D_y))

/-- `R`-round GMRTV iterated pseudorandom restriction PRG distribution. -/
def gmrtvIterDist {n : Nat} (R : Nat) (D_T D_y D_0 : Dist (Fin n → Bool)) :
    Dist (Fin n → Bool) :=
  applyRestrictDist (gmrtvCompRestrictDist R D_T D_y) D_0

/-- Composition law for `applyRestrictDist` over a composed restriction distribution. -/
theorem applyRestrictDist_comp {n : Nat} (R₁ R₂ : Dist (PRRestriction n))
    (X : Dist (Fin n → Bool)) :
    applyRestrictDist (mapDist (fun p => p.1.comp p.2) (prodDist R₁ R₂)) X =
      applyRestrictDist R₁ (applyRestrictDist R₂ X) := by
  apply dist_ext_expect; intro g
  simp only [applyRestrictDist, expect_mapDist, expect_prodDist_eq, PRRestriction.apply_comp]

/-- Zero-round `gmrtvIterDist` equals `D_0`. -/
theorem gmrtvIterDist_zero {n : Nat} (D_T D_y D_0 : Dist (Fin n → Bool)) :
    gmrtvIterDist 0 D_T D_y D_0 = D_0 :=
  applyRestrictDist_id_left D_0

/-- Inductive step for `gmrtvIterDist` (adding one outer round). -/
theorem gmrtvIterDist_succ {n : Nat} (R : Nat) (D_T D_y D_0 : Dist (Fin n → Bool)) :
    gmrtvIterDist (R + 1) D_T D_y D_0 =
      applyRestrictDist (mkRestrictDist D_T D_y) (gmrtvIterDist R D_T D_y D_0) := by
  change applyRestrictDist
      (mapDist (fun p => p.1.comp p.2)
        (prodDist (mkRestrictDist D_T D_y) (gmrtvCompRestrictDist R D_T D_y))) D_0 =
    applyRestrictDist (mkRestrictDist D_T D_y)
      (applyRestrictDist (gmrtvCompRestrictDist R D_T D_y) D_0)
  exact applyRestrictDist_comp _ _ _

/-- Right-splitting of `R + 1` i.i.d. restriction rounds: peeling one inner round off the right. -/
theorem applyRestrictDist_gmrtvComp_succ_right {n : Nat} (R : Nat)
    (D_T D_y X : Dist (Fin n → Bool)) :
    applyRestrictDist (gmrtvCompRestrictDist (R + 1) D_T D_y) X =
      applyRestrictDist (gmrtvCompRestrictDist R D_T D_y)
        (applyRestrictDist (mkRestrictDist D_T D_y) X) := by
  induction R with
  | zero =>
      change applyRestrictDist
          (mapDist (fun p => p.1.comp p.2) (prodDist (mkRestrictDist D_T D_y) (idRestrictDist n))) X =
        applyRestrictDist (idRestrictDist n) (applyRestrictDist (mkRestrictDist D_T D_y) X)
      rw [applyRestrictDist_comp, applyRestrictDist_id_left, applyRestrictDist_id_left]
  | succ R ih =>
      calc
        applyRestrictDist (gmrtvCompRestrictDist (R + 2) D_T D_y) X
            = applyRestrictDist (mkRestrictDist D_T D_y)
                (applyRestrictDist (gmrtvCompRestrictDist (R + 1) D_T D_y) X) :=
              applyRestrictDist_comp _ _ _
        _ = applyRestrictDist (mkRestrictDist D_T D_y)
              (applyRestrictDist (gmrtvCompRestrictDist R D_T D_y)
                (applyRestrictDist (mkRestrictDist D_T D_y) X)) := by rw [ih]
        _ = applyRestrictDist (gmrtvCompRestrictDist (R + 1) D_T D_y)
              (applyRestrictDist (mkRestrictDist D_T D_y) X) :=
              (applyRestrictDist_comp _ _ _).symm

/-- **Small-Bias Preservation of `gmrtvIterDist` (`gmrtvIterDist_isEpsBiased`):**
If `D_y` and `D_0` are both `δ`-biased (`0 ≤ δ`), then `gmrtvIterDist R D_T D_y D_0` is `δ`-biased
for ANY number of rounds `R` and ANY mask distribution `D_T`. -/
theorem gmrtvIterDist_isEpsBiased {n : Nat} (R : Nat) (D_T : Dist (Fin n → Bool))
    {D_y D_0 : Dist (Fin n → Bool)} {δ : ℚ}
    (hy : IsEpsBiased D_y δ) (h0 : IsEpsBiased D_0 δ) (hδ : 0 ≤ δ) :
    IsEpsBiased (gmrtvIterDist R D_T D_y D_0) δ := by
  induction R with
  | zero => rw [gmrtvIterDist_zero]; exact h0
  | succ R ih =>
      rw [gmrtvIterDist_succ]
      exact isEpsBiased_restrictApply D_T hy ih hδ

/-- Bit-vector concatenation equivalence `(Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool)`. -/
def splitBitsEquiv (a b : Nat) :
    (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun s := (fun j => s ⟨j.1, by omega⟩, fun j => s ⟨a + j.1, by omega⟩)
  invFun p i := if h : i.1 < a then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - a, by omega⟩
  left_inv s := by
    funext i
    by_cases h : i.1 < a
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨u, v⟩
    ext j
    · simp [j.isLt]
    · have hnot : ¬ (a + j.1 < a) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; ext; dsimp; omega

/-- Pushing uniform distribution across any equivalence yields the uniform distribution. -/
theorem mapDist_equiv_unif {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    [Nonempty α] [Nonempty β] (e : α ≃ β) :
    mapDist e (unifDist α) = unifDist β := by
  apply dist_ext_expect; intro g
  rw [expect_mapDist]
  unfold expect unifDist
  dsimp only
  have hcard : (Fintype.card α : ℚ) = (Fintype.card β : ℚ) := by
    exact_mod_cast Fintype.card_congr e
  rw [hcard]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Uniform distribution pushed forward by `splitBitsEquiv` is the product of uniform distributions. -/
theorem mapDist_splitBitsEquiv_unif (a b : Nat) :
    mapDist (splitBitsEquiv a b) (unifDist (Fin (a + b) → Bool)) =
      prodDist (unifDist (Fin a → Bool)) (unifDist (Fin b → Bool)) := by
  rw [mapDist_equiv_unif (splitBitsEquiv a b)]
  apply dist_ext_expect; intro g
  rw [expect_prodDist_eq]
  unfold expect unifDist
  dsimp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Fintype.card_prod, Nat.cast_mul]
  ring

/-- Pushforward of a mapped product distribution equals mapping both coordinates first. -/
theorem mapDist_prodMap {α₁ α₂ β₁ β₂ : Type} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq β₁] [DecidableEq β₂]
    (f₁ : α₁ → β₁) (f₂ : α₂ → β₂) (D₁ : Dist α₁) (D₂ : Dist α₂) :
    mapDist (fun p : α₁ × α₂ => (f₁ p.1, f₂ p.2)) (prodDist D₁ D₂) =
      prodDist (mapDist f₁ D₁) (mapDist f₂ D₂) := by
  apply dist_ext_expect; intro g
  simp only [expect_mapDist, expect_prodDist_eq]

/-- Functoriality of `mapDist`: `mapDist g (mapDist f D) = mapDist (g ∘ f) D`. -/
theorem mapDist_mapDist {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (f : α → β) (g : β → γ) (D : Dist α) :
    mapDist g (mapDist f D) = mapDist (fun a => g (f a)) D := by
  apply dist_ext_expect; intro h
  simp only [expect_mapDist]

/-- Seed length `R * (2 * d_T + 2 * d_y) + 2 * d_0` for the explicit `R`-round GMRTV PRG. -/
def gmrtvSeedLen (R d_T d_y d_0 : Nat) : Nat :=
  R * (2 * d_T + 2 * d_y) + 2 * d_0

/-- Explicit bit-seed generator for the `R`-round GMRTV iterated restriction PRG using AGHP
small-bias generators for masks `T_i`, fills `y_i`, and base assignment `Z_0`. -/
noncomputable def gmrtvIterBitGen (n : Nat) :
    (R d_T d_y d_0 : Nat) → (0 < d_T) → (0 < d_y) → (0 < d_0) →
    (Fin (gmrtvSeedLen R d_T d_y d_0) → Bool) → (Fin n → Bool)
  | 0, _, _, d_0, _, _, hd0, seed =>
      aghpBitGen d_0 n hd0 (fun i => seed ⟨i.1, by unfold gmrtvSeedLen; omega⟩)
  | R + 1, d_T, d_y, d_0, hdT, hdy, hd0, seed =>
      let seed' : Fin ((2 * d_T + 2 * d_y) + gmrtvSeedLen R d_T d_y d_0) → Bool :=
        fun i => seed ⟨i.1, by
          have hi := i.isLt
          unfold gmrtvSeedLen at hi ⊢
          have hm : (R + 1) * (2 * d_T + 2 * d_y) = R * (2 * d_T + 2 * d_y) + (2 * d_T + 2 * d_y) :=
            Nat.succ_mul R (2 * d_T + 2 * d_y)
          omega⟩
      let sp := splitBitsEquiv (2 * d_T + 2 * d_y) (gmrtvSeedLen R d_T d_y d_0) seed'
      let sp1 := splitBitsEquiv (2 * d_T) (2 * d_y) sp.1
      let T := aghpBitGen d_T n hdT sp1.1
      let y := aghpBitGen d_y n hdy sp1.2
      let rest := gmrtvIterBitGen n R d_T d_y d_0 hdT hdy hd0 sp.2
      PRRestriction.apply ⟨T, y⟩ rest

/-- Exact distribution equivalence: pushing uniform bits through `gmrtvIterBitGen` produces
`gmrtvIterDist` with AGHP mask, fill, and base distributions. -/
theorem gmrtvIterBitGen_dist_eq (n R d_T d_y d_0 : Nat)
    (hdT : 0 < d_T) (hdy : 0 < d_y) (hd0 : 0 < d_0) :
    mapDist (gmrtvIterBitGen n R d_T d_y d_0 hdT hdy hd0)
        (unifDist (Fin (gmrtvSeedLen R d_T d_y d_0) → Bool)) =
      gmrtvIterDist R
        (mapDist (aghpBitGen d_T n hdT) (unifDist (Fin (2 * d_T) → Bool)))
        (mapDist (aghpBitGen d_y n hdy) (unifDist (Fin (2 * d_y) → Bool)))
        (mapDist (aghpBitGen d_0 n hd0) (unifDist (Fin (2 * d_0) → Bool))) := by
  induction R with
  | zero =>
      rw [gmrtvIterDist_zero]
      have hcast : gmrtvSeedLen 0 d_T d_y d_0 = 2 * d_0 := by unfold gmrtvSeedLen; omega
      let e : (Fin (gmrtvSeedLen 0 d_T d_y d_0) → Bool) ≃ (Fin (2 * d_0) → Bool) :=
        { toFun := fun s i => s ⟨i.1, by omega⟩
          invFun := fun s i => s ⟨i.1, by omega⟩
          left_inv := fun s => by funext i; rfl
          right_inv := fun s => by funext i; rfl }
      calc
        mapDist (gmrtvIterBitGen n 0 d_T d_y d_0 hdT hdy hd0)
            (unifDist (Fin (gmrtvSeedLen 0 d_T d_y d_0) → Bool))
            = mapDist (aghpBitGen d_0 n hd0)
                (mapDist e (unifDist (Fin (gmrtvSeedLen 0 d_T d_y d_0) → Bool))) :=
              (mapDist_mapDist e (aghpBitGen d_0 n hd0) _).symm
        _ = mapDist (aghpBitGen d_0 n hd0) (unifDist (Fin (2 * d_0) → Bool)) := by
              rw [mapDist_equiv_unif e]
  | succ R ih =>
      rw [gmrtvIterDist_succ, ← ih]
      let a := 2 * d_T + 2 * d_y
      let b := gmrtvSeedLen R d_T d_y d_0
      have hlen : gmrtvSeedLen (R + 1) d_T d_y d_0 = a + b := by
        dsimp only [a, b]; unfold gmrtvSeedLen; rw [Nat.succ_mul]; omega
      let e : (Fin (gmrtvSeedLen (R + 1) d_T d_y d_0) → Bool) ≃ (Fin (a + b) → Bool) :=
        { toFun := fun s i => s ⟨i.1, by omega⟩
          invFun := fun s i => s ⟨i.1, by omega⟩
          left_inv := fun s => by funext i; rfl
          right_inv := fun s => by funext i; rfl }
      let f1 : (Fin a → Bool) → PRRestriction n := fun u =>
        let sp1 := splitBitsEquiv (2 * d_T) (2 * d_y) u
        ⟨aghpBitGen d_T n hdT sp1.1, aghpBitGen d_y n hdy sp1.2⟩
      let f2 : (Fin b → Bool) → (Fin n → Bool) :=
        gmrtvIterBitGen n R d_T d_y d_0 hdT hdy hd0
      have hf1_dist : mapDist f1 (unifDist (Fin a → Bool)) =
          mkRestrictDist
            (mapDist (aghpBitGen d_T n hdT) (unifDist (Fin (2 * d_T) → Bool)))
            (mapDist (aghpBitGen d_y n hdy) (unifDist (Fin (2 * d_y) → Bool))) := by
        calc
          mapDist f1 (unifDist (Fin a → Bool))
              = mapDist (fun p : (Fin n → Bool) × (Fin n → Bool) => (⟨p.1, p.2⟩ : PRRestriction n))
                  (mapDist (fun q : (Fin (2 * d_T) → Bool) × (Fin (2 * d_y) → Bool) =>
                      (aghpBitGen d_T n hdT q.1, aghpBitGen d_y n hdy q.2))
                    (mapDist (splitBitsEquiv (2 * d_T) (2 * d_y)) (unifDist (Fin a → Bool)))) := by
                rw [mapDist_mapDist, mapDist_mapDist]
          _ = mkRestrictDist
                (mapDist (aghpBitGen d_T n hdT) (unifDist (Fin (2 * d_T) → Bool)))
                (mapDist (aghpBitGen d_y n hdy) (unifDist (Fin (2 * d_y) → Bool))) := by
                dsimp only [a]; rw [mapDist_splitBitsEquiv_unif, mapDist_prodMap]; rfl
      calc
        mapDist (gmrtvIterBitGen n (R + 1) d_T d_y d_0 hdT hdy hd0)
            (unifDist (Fin (gmrtvSeedLen (R + 1) d_T d_y d_0) → Bool))
            = mapDist (fun p : PRRestriction n × (Fin n → Bool) => p.1.apply p.2)
                (mapDist (fun q : (Fin a → Bool) × (Fin b → Bool) => (f1 q.1, f2 q.2))
                  (mapDist (splitBitsEquiv a b)
                    (mapDist e (unifDist (Fin (gmrtvSeedLen (R + 1) d_T d_y d_0) → Bool))))) := by
              rw [mapDist_mapDist, mapDist_mapDist, mapDist_mapDist]; rfl
        _ = applyRestrictDist
              (mkRestrictDist
                (mapDist (aghpBitGen d_T n hdT) (unifDist (Fin (2 * d_T) → Bool)))
                (mapDist (aghpBitGen d_y n hdy) (unifDist (Fin (2 * d_y) → Bool))))
              (mapDist f2 (unifDist (Fin b → Bool))) := by
              rw [mapDist_equiv_unif e, mapDist_splitBitsEquiv_unif, mapDist_prodMap, hf1_dist]; rfl

/-- Indicator (`1` if clause `c` survives restriction `ρ`, `0` if `ρ` satisfies `c`). -/
def clauseSurvivesInd {n : Nat} (c : ROClause n) (ρ : PRRestriction n) : ℚ :=
  if c.satByRestrict ρ then 0 else 1

/-- Exact composition factorization of clause survival: `c` survives `ρ₁.comp ρ₂` iff `c` is not
satisfied by `ρ₁` (`(c.fixedSubclause ρ₁.alive).falseInd ρ₁.fill = 1`) and `c.aliveSubclause ρ₁.alive`
survives `ρ₂`. -/
theorem clauseSurvivesInd_comp {n : Nat} (c : ROClause n) (ρ₁ ρ₂ : PRRestriction n) :
    clauseSurvivesInd c (ρ₁.comp ρ₂) =
      (c.fixedSubclause ρ₁.alive).falseInd ρ₁.fill *
      clauseSurvivesInd (c.aliveSubclause ρ₁.alive) ρ₂ := by
  have hsat : c.satByRestrict (ρ₁.comp ρ₂) =
      ((c.fixedSubclause ρ₁.alive).eval ρ₁.fill || (c.aliveSubclause ρ₁.alive).satByRestrict ρ₂) := by
    rcases c with ⟨ls, hnd⟩
    unfold ROClause.satByRestrict ROClause.fixedSubclause ROClause.aliveSubclause ROClause.eval
      PRRestriction.comp
    dsimp only
    clear hnd
    have hlit : ∀ l : Literal n,
        Literal.eval (fun i => if ρ₁.alive i = true then ρ₂.fill i else ρ₁.fill i) l =
          if ρ₁.alive l.var = true then Literal.eval ρ₂.fill l else Literal.eval ρ₁.fill l := by
      intro l; unfold Literal.eval; cases h : ρ₁.alive l.var <;> simp [h]
    induction ls with
    | nil => simp
    | cons l ls ih =>
        simp only [List.any_cons, List.filter_cons]
        rw [hlit l, ih]
        cases h1 : ρ₁.alive l.var
        · simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            List.any_cons]
          cases l.eval ρ₁.fill <;> simp [Bool.or_assoc]
        · simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_cons]
          cases ρ₂.alive l.var <;> cases l.eval ρ₂.fill <;> simp [Bool.or_assoc, Bool.or_left_comm]
  unfold clauseSurvivesInd ROClause.falseInd
  rw [hsat]
  cases (c.fixedSubclause ρ₁.alive).eval ρ₁.fill <;>
    cases (c.aliveSubclause ρ₁.alive).satByRestrict ρ₂ <;> norm_num

/-- Single-coordinate survival factor `(if T v then q else 1/2)` expressed in the Fourier basis. -/
def surviveLitFactor {n : Nat} (q : ℚ) (v : Fin n) (T : Fin n → Bool) : ℚ :=
  ((q + 1 / 2) / 2) + ((1 / 2 - q) / 2) * boolSign (T v)

/-- Exact evaluation of `surviveLitFactor`. -/
theorem surviveLitFactor_eq {n : Nat} (q : ℚ) (v : Fin n) (T : Fin n → Bool) :
    surviveLitFactor q v T = if T v then q else 1 / 2 := by
  unfold surviveLitFactor boolSign
  cases T v <;> simp <;> ring

/-- Uniform expectation of `surviveLitFactor q v` is `(q + 1/2) / 2`. -/
theorem expect_unif_surviveLitFactor {n : Nat} (q : ℚ) (v : Fin n) :
    expect (unifDist (Fin n → Bool)) (surviveLitFactor q v) = (q + 1 / 2) / 2 := by
  have hfun : surviveLitFactor q v =
      fun T => ((q + 1 / 2) / 2) + ((1 / 2 - q) / 2) * chi {v} T := by
    funext T; unfold surviveLitFactor; simp [chi_singleton]
  rw [hfun, expect_add, expect_const, expect_mul_const, expect_unif_chi]
  simp [Finset.singleton_ne_empty]

/-- For `1/2 ≤ q ≤ 1`, the Fourier `L₁` norm of `surviveLitFactor q v` is `q` (`≤ 1`). -/
theorem fourierL1_surviveLitFactor {n : Nat} {q : ℚ} (hqlo : 1 / 2 ≤ q) (v : Fin n) :
    fourierL1 (surviveLitFactor q v) = q := by
  have hcoeff : ∀ S : Finset (Fin n),
      fourierCoeff (surviveLitFactor q v) S =
        if S = ∅ then (q + 1 / 2) / 2 else if S = {v} then (1 / 2 - q) / 2 else 0 := by
    intro S
    have hfun : surviveLitFactor q v =
        fun T => ((q + 1 / 2) / 2) * chi ∅ T + ((1 / 2 - q) / 2) * chi {v} T := by
      funext T; unfold surviveLitFactor; simp [chi_singleton]
    rw [hfun, fourierCoeff_add, fourierCoeff_smul, fourierCoeff_smul]
    have hc1 : fourierCoeff (chi (∅ : Finset (Fin n))) S = if ∅ = S then 1 else 0 :=
      expect_unif_chi_mul ∅ S
    have hc2 : fourierCoeff (chi ({v} : Finset (Fin n))) S = if {v} = S then 1 else 0 :=
      expect_unif_chi_mul {v} S
    rw [hc1, hc2]
    by_cases h0 : S = ∅
    · subst h0; simp [Finset.singleton_ne_empty]
    · by_cases h1 : S = {v}
      · subst h1; simp [h0, (Finset.singleton_ne_empty v).symm]
      · simp [h0, h1, Ne.symm h0, Ne.symm h1]
  unfold fourierL1
  have hsub : ∀ S : Finset (Fin n), S ∉ ({∅, {v}} : Finset (Finset (Fin n))) →
      |fourierCoeff (surviveLitFactor q v) S| = 0 := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
    rw [hcoeff S]; simp [hS.1, hS.2]
  rw [← Finset.sum_subset (Finset.subset_univ ({∅, {v}} : Finset (Finset (Fin n))))
    (fun S _ hS => hsub S hS), Finset.sum_pair (Finset.singleton_ne_empty v).symm,
    hcoeff ∅, hcoeff {v}]
  simp only [↓reduceIte, Finset.singleton_ne_empty]
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  ring

/-- Product factorization of `(1/2)^{|c \ T|} * q^{|c ∩ T|}` over literals of `c`. -/
theorem survivePow_eq_prod {n : Nat} (q : ℚ) (c : ROClause n) (T : Fin n → Bool) :
    ((1 : ℚ) / (2 : ℚ) ^ (c.fixedSubclause T).width) * q ^ (c.aliveSubclause T).width =
      (c.lits.map (fun l => surviveLitFactor q l.var T)).prod := by
  rcases c with ⟨ls, hnd⟩
  unfold ROClause.fixedSubclause ROClause.aliveSubclause ROClause.width
  dsimp only; clear hnd
  induction ls with
  | nil => simp
  | cons l ls ih =>
      simp only [List.filter_cons, List.map_cons, List.prod_cons]
      rw [surviveLitFactor_eq q l.var T]
      cases hT : T l.var
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.length_cons, pow_succ', ← ih]
        ring
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons, pow_succ', ← ih]
        ring

/-- **Multi-Round Clause Survival Bound (`gmrtv12_iter_clause_survival_le`):**
Under `R` rounds of `δ_T`-biased alive masks and `δ_y`-biased fills, every clause `c : ROClause n`
survives with probability at most `((1 + 1 / 2^R) / 2) ^ c.width + R * (δ_T + δ_y)`. -/
theorem gmrtv12_iter_clause_survival_le {n : Nat} (R : Nat)
    {D_T D_y : Dist (Fin n → Bool)} {δ_T δ_y : ℚ}
    (hT : IsEpsBiased D_T δ_T) (hδT : 0 ≤ δ_T)
    (hy : IsEpsBiased D_y δ_y) (hδy : 0 ≤ δ_y) (c : ROClause n) :
    expect (gmrtvCompRestrictDist R D_T D_y) (clauseSurvivesInd c) ≤
      ((1 + (1 : ℚ) / (2 : ℚ) ^ R) / 2) ^ c.width + (R : ℚ) * (δ_T + δ_y) := by
  induction R generalizing c with
  | zero =>
      simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]
      have h1 : ((1 + 1) / 2 : ℚ) ^ c.width = 1 := by norm_num
      rw [h1]
      change expect (idRestrictDist n) (clauseSurvivesInd c) ≤ 1
      rw [expect_idRestrictDist]
      unfold clauseSurvivesInd; split_ifs <;> norm_num
  | succ R ih =>
      let q : ℚ := (1 + (1 : ℚ) / (2 : ℚ) ^ R) / 2
      have hq_lo : (1 / 2 : ℚ) ≤ q := by
        dsimp only [q]
        have : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ R := by positivity
        linarith
      have hq_hi : q ≤ 1 := by
        dsimp only [q]
        have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ R := by exact_mod_cast Nat.one_le_pow R 2 (by decide)
        have h2 : (1 : ℚ) / (2 : ℚ) ^ R ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
        linarith
      have hq_next : (q + 1 / 2) / 2 = (1 + (1 : ℚ) / (2 : ℚ) ^ (R + 1)) / 2 := by
        dsimp only [q]; rw [pow_succ']; field_simp; ring
      have hstep_eq : expect (gmrtvCompRestrictDist (R + 1) D_T D_y) (clauseSurvivesInd c) =
          expect D_T (fun T =>
            expect D_y (c.fixedSubclause T).falseInd *
            expect (gmrtvCompRestrictDist R D_T D_y) (clauseSurvivesInd (c.aliveSubclause T))) := by
        change expect (mapDist (fun p => p.1.comp p.2)
            (prodDist (mkRestrictDist D_T D_y) (gmrtvCompRestrictDist R D_T D_y)))
            (clauseSurvivesInd c) = _
        rw [expect_mapDist, expect_prodDist_eq]
        unfold mkRestrictDist
        rw [expect_mapDist, expect_prodDist_eq]
        refine Finset.sum_congr rfl fun T _ => congrArg (D_T.p T * ·) ?_
        have hinner : ∀ y : Fin n → Bool,
            expect (gmrtvCompRestrictDist R D_T D_y)
              (fun ρ₂ => clauseSurvivesInd c (PRRestriction.comp ⟨T, y⟩ ρ₂)) =
            (c.fixedSubclause T).falseInd y *
              expect (gmrtvCompRestrictDist R D_T D_y) (clauseSurvivesInd (c.aliveSubclause T)) :=
          fun y => by simp_rw [clauseSurvivesInd_comp]; exact expect_mul_const _ _ _
        simp_rw [hinner]
        unfold expect; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [hstep_eq]
      have hinner_le : ∀ T : Fin n → Bool,
          expect D_y (c.fixedSubclause T).falseInd *
            expect (gmrtvCompRestrictDist R D_T D_y) (clauseSurvivesInd (c.aliveSubclause T)) ≤
          ((1 : ℚ) / (2 : ℚ) ^ (c.fixedSubclause T).width) * q ^ (c.aliveSubclause T).width +
            (R : ℚ) * (δ_T + δ_y) + δ_y := by
        intro T
        have hErest_nn : 0 ≤ expect (gmrtvCompRestrictDist R D_T D_y)
            (clauseSurvivesInd (c.aliveSubclause T)) :=
          Finset.sum_nonneg fun ρ _ => mul_nonneg ((gmrtvCompRestrictDist R D_T D_y).nonneg ρ)
            (by unfold clauseSurvivesInd; split_ifs <;> norm_num)
        have hErest_le1 : expect (gmrtvCompRestrictDist R D_T D_y)
            (clauseSurvivesInd (c.aliveSubclause T)) ≤ 1 := by
          calc
            expect (gmrtvCompRestrictDist R D_T D_y) (clauseSurvivesInd (c.aliveSubclause T))
                ≤ expect (gmrtvCompRestrictDist R D_T D_y) (fun _ => 1) :=
                  Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left
                    (by unfold clauseSurvivesInd; split_ifs <;> norm_num)
                    ((gmrtvCompRestrictDist R D_T D_y).nonneg ρ)
            _ = 1 := expect_const _ 1
        have hy_bd : expect D_y (c.fixedSubclause T).falseInd ≤
            (1 : ℚ) / (2 : ℚ) ^ (c.fixedSubclause T).width + δ_y := by
          have hb := epsBiased_expect_sub_le_l1 hy hδy (c.fixedSubclause T).falseInd
          rw [(roClause_falseInd_expect_and_fourierL1 (c.fixedSubclause T)).1,
            (roClause_falseInd_expect_and_fourierL1 (c.fixedSubclause T)).2, mul_one] at hb
          linarith [(abs_le.mp hb).2]
        have hrest_bd := ih (c.aliveSubclause T)
        have hpow_le1 : (1 : ℚ) / (2 : ℚ) ^ (c.fixedSubclause T).width ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_pow _ 2 (by decide)) (by positivity)
        have h1 : expect D_y (c.fixedSubclause T).falseInd *
            expect (gmrtvCompRestrictDist R D_T D_y) (clauseSurvivesInd (c.aliveSubclause T)) ≤
            ((1 : ℚ) / (2 : ℚ) ^ (c.fixedSubclause T).width + δ_y) *
              expect (gmrtvCompRestrictDist R D_T D_y) (clauseSurvivesInd (c.aliveSubclause T)) :=
          mul_le_mul_of_nonneg_right hy_bd hErest_nn
        have h2 : ((1 : ℚ) / (2 : ℚ) ^ (c.fixedSubclause T).width) *
            expect (gmrtvCompRestrictDist R D_T D_y) (clauseSurvivesInd (c.aliveSubclause T)) ≤
            ((1 : ℚ) / (2 : ℚ) ^ (c.fixedSubclause T).width) *
              (q ^ (c.aliveSubclause T).width + (R : ℚ) * (δ_T + δ_y)) :=
          mul_le_mul_of_nonneg_left hrest_bd (by positivity)
        have h3 : ((1 : ℚ) / (2 : ℚ) ^ (c.fixedSubclause T).width) * ((R : ℚ) * (δ_T + δ_y)) ≤
            (R : ℚ) * (δ_T + δ_y) := by
          have := mul_le_mul_of_nonneg_right hpow_le1 (by positivity : 0 ≤ (R : ℚ) * (δ_T + δ_y))
          linarith
        have h4 : δ_y * expect (gmrtvCompRestrictDist R D_T D_y)
            (clauseSurvivesInd (c.aliveSubclause T)) ≤ δ_y := by
          have := mul_le_mul_of_nonneg_left hErest_le1 hδy; linarith
        nlinarith
      let g : (Fin n → Bool) → ℚ := fun T =>
        ((1 : ℚ) / (2 : ℚ) ^ (c.fixedSubclause T).width) * q ^ (c.aliveSubclause T).width
      have hg_fourier : expect (unifDist (Fin n → Bool)) g = ((q + 1 / 2) / 2) ^ c.width ∧
          fourierL1 g ≤ 1 := by
        let fs : List (Finset (Fin n) × ((Fin n → Bool) → ℚ)) :=
          c.lits.map (fun l => ({l.var}, surviveLitFactor q l.var))
        have hdep : ∀ p ∈ fs, DependsOnlyOn p.1 p.2 := by
          intro p hp; obtain ⟨l, _, rfl⟩ := List.mem_map.mp hp
          intro x y hxy; dsimp only; unfold surviveLitFactor
          rw [hxy l.var (Finset.mem_singleton_self _)]
        have hpw : fs.Pairwise (fun p q => Disjoint p.1 q.1) := by
          rw [List.pairwise_map]
          have hpw_v : (c.lits.map Literal.var).Pairwise (· ≠ ·) := c.vars_nodup
          rw [List.pairwise_map] at hpw_v
          exact hpw_v.imp fun hne => Finset.disjoint_singleton.mpr hne
        have hfun : g = fun T => (fs.map (fun p => p.2 T)).prod := by
          funext T; dsimp only [g]; rw [survivePow_eq_prod]; simp only [fs, List.map_map]; rfl
        obtain ⟨hE, hL1⟩ := expect_and_fourierL1_list_prod_disjoint fs hdep hpw
        rw [← hfun] at hE hL1
        constructor
        · rw [hE]
          have hmap : fs.map (fun p => expect (unifDist (Fin n → Bool)) p.2) =
              List.replicate c.width ((q + 1 / 2) / 2) := by
            simp only [fs, List.map_map, Function.comp_def, expect_unif_surviveLitFactor, ROClause.width]
            exact List.map_const'
          rw [hmap, List.prod_replicate]
        · rw [hL1]
          have hmap : fs.map (fun p => fourierL1 p.2) = List.replicate c.width q := by
            simp only [fs, List.map_map, Function.comp_def, fourierL1_surviveLitFactor hq_lo, ROClause.width]
            exact List.map_const'
          rw [hmap, List.prod_replicate]
          exact pow_le_one₀ (by linarith) hq_hi
      have hEg_bd : expect D_T g ≤ ((q + 1 / 2) / 2) ^ c.width + δ_T := by
        have hb := epsBiased_expect_sub_le_l1 hT hδT g
        rw [hg_fourier.1] at hb
        have hmul : δ_T * fourierL1 g ≤ δ_T := by
          have := mul_le_mul_of_nonneg_left hg_fourier.2 hδT; linarith
        linarith [(abs_le.mp hb).2]
      have hET : expect D_T (fun T =>
          expect D_y (c.fixedSubclause T).falseInd *
            expect (gmrtvCompRestrictDist R D_T D_y) (clauseSurvivesInd (c.aliveSubclause T))) ≤
          expect D_T g + (R : ℚ) * (δ_T + δ_y) + δ_y := by
        have hpt := Finset.sum_le_sum fun T (_ : T ∈ Finset.univ) =>
          mul_le_mul_of_nonneg_left (hinner_le T) (D_T.nonneg T)
        have hrhs : expect D_T (fun T => g T + (R : ℚ) * (δ_T + δ_y) + δ_y) =
            expect D_T g + (R : ℚ) * (δ_T + δ_y) + δ_y := by
          rw [expect_add, expect_add, expect_const, expect_const]
        exact le_trans hpt (le_of_eq hrhs)
      rw [← hq_next]
      push_cast
      linarith

/-- **Multi-Round Expected Surviving Clause Count (`gmrtv12_iter_expected_surviving_clauses_le`):**
If every clause of `f : ROCNF n` has width `c.width ≤ 2 ^ R`, then after `R` rounds of
`δ_T`-biased masks and `δ_y`-biased fills, the expected number of surviving clauses in `f.restrict ρ`
is at most `3 * f.weight + f.clauses.length * R * (δ_T + δ_y)`. -/
theorem gmrtv12_iter_expected_surviving_clauses_le {n R : Nat}
    {D_T D_y : Dist (Fin n → Bool)} {δ_T δ_y : ℚ}
    (hT : IsEpsBiased D_T δ_T) (hδT : 0 ≤ δ_T)
    (hy : IsEpsBiased D_y δ_y) (hδy : 0 ≤ δ_y)
    (f : ROCNF n) (hW : ∀ c ∈ f.clauses, c.width ≤ 2 ^ R) :
    expect (gmrtvCompRestrictDist R D_T D_y) (fun ρ => ((f.restrict ρ).clauses.length : ℚ)) ≤
      3 * f.weight + (f.clauses.length : ℚ) * (R : ℚ) * (δ_T + δ_y) := by
  have hlen_eq : ∀ ρ : PRRestriction n,
      ((f.restrict ρ).clauses.length : ℚ) = (f.clauses.map (fun c => clauseSurvivesInd c ρ)).sum := by
    intro ρ
    unfold ROCNF.restrict
    dsimp only
    rw [List.length_map]
    have haux : ∀ cs : List (ROClause n),
        ((cs.filter (fun c => !(c.satByRestrict ρ))).length : ℚ) =
        (cs.map (fun c => clauseSurvivesInd c ρ)).sum := by
      intro cs
      induction cs with
      | nil => simp
      | cons c cs ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          have hc : clauseSurvivesInd c ρ = if c.satByRestrict ρ then 0 else 1 := rfl
          rw [hc]
          cases c.satByRestrict ρ
          · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.length_cons,
              Nat.cast_add, Nat.cast_one, ih]
            ring
          · simp [ih]
    exact haux f.clauses
  simp_rw [hlen_eq]
  have haux : ∀ cs : List (ROClause n), (∀ c ∈ cs, c.width ≤ 2 ^ R) →
      expect (gmrtvCompRestrictDist R D_T D_y) (fun ρ => (cs.map (fun c => clauseSurvivesInd c ρ)).sum) ≤
      3 * (cs.map (fun c => (1 : ℚ) / (2 : ℚ) ^ c.width)).sum +
        (cs.length : ℚ) * (R : ℚ) * (δ_T + δ_y) := by
    intro cs hcs
    induction cs with
    | nil => unfold expect; simp
    | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons, expect_add, List.length_cons,
          Nat.cast_add, Nat.cast_one]
        have hsurv := gmrtv12_iter_clause_survival_le R hT hδT hy hδy c
        have hpow_le : ((1 + (1 : ℚ) / (2 : ℚ) ^ R) / 2) ^ c.width ≤
            3 * ((1 : ℚ) / (2 : ℚ) ^ c.width) := by
          have hrew : ((1 + (1 : ℚ) / (2 : ℚ) ^ R) / 2) ^ c.width =
              (1 + (1 : ℚ) / (2 : ℚ) ^ R) ^ c.width * ((1 : ℚ) / (2 : ℚ) ^ c.width) := by
            rw [div_pow]; ring
          rw [hrew]
          have hbase_ge1 : (1 : ℚ) ≤ 1 + (1 : ℚ) / (2 : ℚ) ^ R := by
            have : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ R := by positivity
            linarith
          have hle2R : (1 + (1 : ℚ) / (2 : ℚ) ^ R) ^ c.width ≤
              (1 + (1 : ℚ) / (2 : ℚ) ^ R) ^ (2 ^ R) :=
            pow_le_pow_right₀ hbase_ge1 (hcs c List.mem_cons_self)
          have hle3 : (1 + (1 : ℚ) / (2 : ℚ) ^ R) ^ (2 ^ R) ≤ 3 := by
            have h := one_add_inv_pow_le_three (2 ^ R) (Nat.one_le_pow R 2 (by decide))
            have hcast : ((2 ^ R : Nat) : ℚ) = (2 : ℚ) ^ R := by exact_mod_cast rfl
            rw [hcast] at h; exact h
          exact mul_le_mul_of_nonneg_right (le_trans hle2R hle3) (by positivity)
        have hih := ih (fun d hd => hcs d (List.mem_cons_of_mem c hd))
        linarith
  exact haux f.clauses hW

/-- **Exact `R`-Round Error Telescoping (`gmrtv12_iter_error_telescoping`):**
If every `ROCNF n` has single-round expectation preservation error at most `η_round` under
`(D_T, D_y)`, then for any `f : ROCNF n`:
`|probEvent (gmrtvIterDist R D_T D_y D_0) f.eval - probEvent unif f.eval| ≤
  R * η_round + 𝔼_{ρ ~ comp(R)}[|probEvent D_0 (f.restrict ρ).eval - probEvent unif (f.restrict ρ).eval|]`. -/
theorem gmrtv12_iter_error_telescoping {n R : Nat}
    {D_T D_y D_0 : Dist (Fin n → Bool)} {η_round : ℚ}
    (hstep : ∀ h : ROCNF n,
      |expect (prodDist D_T D_y) (fun p => restrictExpect h p.1 p.2) -
        expect (unifDist (Fin n → Bool)) h.evalQ| ≤ η_round)
    (f : ROCNF n) :
    |probEvent (gmrtvIterDist R D_T D_y D_0) f.eval -
        probEvent (unifDist (Fin n → Bool)) f.eval| ≤
      (R : ℚ) * η_round +
        expect (gmrtvCompRestrictDist R D_T D_y) (fun ρ =>
          |probEvent D_0 (f.restrict ρ).eval -
            probEvent (unifDist (Fin n → Bool)) (f.restrict ρ).eval|) := by
  have hhybrid_telescoping : ∀ r : Nat,
      |expect (applyRestrictDist (gmrtvCompRestrictDist r D_T D_y) (unifDist (Fin n → Bool))) f.evalQ -
          expect (unifDist (Fin n → Bool)) f.evalQ| ≤ (r : ℚ) * η_round := by
    intro r
    induction r with
    | zero =>
        rw [gmrtvCompRestrictDist, applyRestrictDist_id_left, sub_self, abs_zero, Nat.cast_zero, zero_mul]
    | succ r ih =>
        have hstep_r :
            |expect (applyRestrictDist (gmrtvCompRestrictDist (r + 1) D_T D_y)
                (unifDist (Fin n → Bool))) f.evalQ -
              expect (applyRestrictDist (gmrtvCompRestrictDist r D_T D_y)
                (unifDist (Fin n → Bool))) f.evalQ| ≤ η_round := by
          rw [applyRestrictDist_gmrtvComp_succ_right]
          have hE1 : expect (applyRestrictDist (gmrtvCompRestrictDist r D_T D_y)
              (applyRestrictDist (mkRestrictDist D_T D_y) (unifDist (Fin n → Bool)))) f.evalQ =
              expect (gmrtvCompRestrictDist r D_T D_y) (fun ρ =>
                expect (prodDist D_T D_y) (fun p => restrictExpect (f.restrict ρ) p.1 p.2)) := by
            unfold applyRestrictDist mkRestrictDist
            rw [expect_mapDist, expect_prodDist_eq]
            refine Finset.sum_congr rfl fun ρ _ => congrArg ((gmrtvCompRestrictDist r D_T D_y).p ρ * ·) ?_
            dsimp only
            rw [expect_mapDist, expect_prodDist_eq, expect_mapDist]
            refine Finset.sum_congr rfl fun p _ => congrArg ((prodDist D_T D_y).p p * ·) ?_
            dsimp only
            unfold restrictExpect
            refine Finset.sum_congr rfl fun x _ => congrArg ((unifDist _).p x * ·) ?_
            dsimp only; exact (rocnf_restrict_evalQ f ρ _).symm
          have hE2 : expect (applyRestrictDist (gmrtvCompRestrictDist r D_T D_y)
              (unifDist (Fin n → Bool))) f.evalQ =
              expect (gmrtvCompRestrictDist r D_T D_y) (fun ρ =>
                expect (unifDist (Fin n → Bool)) (f.restrict ρ).evalQ) := by
            unfold applyRestrictDist
            rw [expect_mapDist, expect_prodDist_eq]
            refine Finset.sum_congr rfl fun ρ _ => congrArg ((gmrtvCompRestrictDist r D_T D_y).p ρ * ·) ?_
            dsimp only
            refine Finset.sum_congr rfl fun x _ => congrArg ((unifDist _).p x * ·) ?_
            dsimp only; exact (rocnf_restrict_evalQ f ρ x).symm
          rw [hE1, hE2]
          have hdiff : expect (gmrtvCompRestrictDist r D_T D_y) (fun ρ =>
                expect (prodDist D_T D_y) (fun p => restrictExpect (f.restrict ρ) p.1 p.2)) -
              expect (gmrtvCompRestrictDist r D_T D_y) (fun ρ =>
                expect (unifDist (Fin n → Bool)) (f.restrict ρ).evalQ) =
              expect (gmrtvCompRestrictDist r D_T D_y) (fun ρ =>
                expect (prodDist D_T D_y) (fun p => restrictExpect (f.restrict ρ) p.1 p.2) -
                expect (unifDist (Fin n → Bool)) (f.restrict ρ).evalQ) := by
            unfold expect; rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun ρ _ => by ring
          rw [hdiff]
          calc
            |expect (gmrtvCompRestrictDist r D_T D_y) (fun ρ =>
                expect (prodDist D_T D_y) (fun p => restrictExpect (f.restrict ρ) p.1 p.2) -
                expect (unifDist (Fin n → Bool)) (f.restrict ρ).evalQ)|
                ≤ ∑ ρ, (gmrtvCompRestrictDist r D_T D_y).p ρ *
                    |expect (prodDist D_T D_y) (fun p => restrictExpect (f.restrict ρ) p.1 p.2) -
                      expect (unifDist (Fin n → Bool)) (f.restrict ρ).evalQ| := by
                  unfold expect
                  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ρ _ => ?_)
                  rw [abs_mul, abs_of_nonneg ((gmrtvCompRestrictDist r D_T D_y).nonneg ρ)]
            _ ≤ ∑ ρ, (gmrtvCompRestrictDist r D_T D_y).p ρ * η_round :=
                  Finset.sum_le_sum fun ρ _ =>
                    mul_le_mul_of_nonneg_left (hstep (f.restrict ρ))
                      ((gmrtvCompRestrictDist r D_T D_y).nonneg ρ)
            _ = η_round := by rw [← Finset.sum_mul, (gmrtvCompRestrictDist r D_T D_y).sum_one, one_mul]
        push_cast
        rw [abs_le] at hstep_r ih ⊢; constructor <;> linarith
  have hbase :
      |expect (gmrtvIterDist R D_T D_y D_0) f.evalQ -
        expect (applyRestrictDist (gmrtvCompRestrictDist R D_T D_y)
          (unifDist (Fin n → Bool))) f.evalQ| ≤
      expect (gmrtvCompRestrictDist R D_T D_y) (fun ρ =>
        |probEvent D_0 (f.restrict ρ).eval -
          probEvent (unifDist (Fin n → Bool)) (f.restrict ρ).eval|) := by
    have hE_app : ∀ X : Dist (Fin n → Bool),
        expect (applyRestrictDist (gmrtvCompRestrictDist R D_T D_y) X) f.evalQ =
        expect (gmrtvCompRestrictDist R D_T D_y) (fun ρ => probEvent X (f.restrict ρ).eval) := by
      intro X
      unfold applyRestrictDist
      rw [expect_mapDist, expect_prodDist_eq]
      refine Finset.sum_congr rfl fun ρ _ => congrArg ((gmrtvCompRestrictDist R D_T D_y).p ρ * ·) ?_
      dsimp only
      rw [probEvent_eq_expect_ite]
      refine Finset.sum_congr rfl fun x _ => congrArg (X.p x * ·) ?_
      exact (rocnf_restrict_evalQ f ρ x).symm
    unfold gmrtvIterDist
    rw [hE_app D_0, hE_app (unifDist (Fin n → Bool))]
    have hdiff : expect (gmrtvCompRestrictDist R D_T D_y) (fun ρ => probEvent D_0 (f.restrict ρ).eval) -
        expect (gmrtvCompRestrictDist R D_T D_y)
          (fun ρ => probEvent (unifDist (Fin n → Bool)) (f.restrict ρ).eval) =
        expect (gmrtvCompRestrictDist R D_T D_y) (fun ρ =>
          probEvent D_0 (f.restrict ρ).eval -
            probEvent (unifDist (Fin n → Bool)) (f.restrict ρ).eval) := by
      unfold expect; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ρ _ => by ring
    rw [hdiff]
    unfold expect
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ρ _ => ?_)
    rw [abs_mul, abs_of_nonneg ((gmrtvCompRestrictDist R D_T D_y).nonneg ρ)]
  have hpeq : ∀ P : Dist (Fin n → Bool), probEvent P f.eval = expect P f.evalQ := fun P =>
    probEvent_eq_expect_ite P f.eval
  rw [hpeq (gmrtvIterDist R D_T D_y D_0), hpeq (unifDist (Fin n → Bool))]
  have htel := hhybrid_telescoping R
  rw [abs_le] at hbase htel ⊢; constructor <;> linarith

end IteratedRestrictionPRG

end PNP.GMRTV12IteratedRestrictionPRGCore

