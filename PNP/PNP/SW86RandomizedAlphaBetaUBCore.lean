/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Logic.Equiv.Fin.Basic
import PNP.SW86GameTreeDecisionCore

/-!
# Saks–Wigderson & Snir Randomized Alpha–Beta Upper Bound `R_0(NAND_h) ≤ O(((1 + √33)/4)^h)`

This module constructs the canonical Saks–Wigderson (*27th IEEE FOCS*, 1986, pp. 29–38,
`doi:10.1109/SFCS.1986.44`) and Snir (*Theor. Comput. Sci.* 37:107–126, 1985) randomized
alpha–beta evaluation algorithm `randEval h` for depth-`h` uniform binary `NAND` game trees and
proves its exact worst-case expected query complexity:

1. **Saks–Wigderson Constant `swAlpha = (1 + √33)/4` and Snir Depth-2 Closed Form:**
   - Defines `swAlpha := (1 + Real.sqrt 33) / 4` and its algebraic conjugate
     `swBeta := (1 - Real.sqrt 33) / 4`, proving the characteristic quadratic
     `swAlpha ^ 2 = (1 / 2) * swAlpha + 2`, `swAlpha + swBeta = 1 / 2`, `swAlpha * swBeta = -2`,
     Snir's exact alternating depth-2 factor `swAlpha ^ 2 = (17 + Real.sqrt 33) / 8`, and
     numerical bounds `3 / 2 < swAlpha < 17 / 10 < 2`.
2. **Exact Coupled Recurrence `(swCost0, swCost1)` and Closed Forms:**
   - Defines the coupled worst-case expected cost sequences `swCost0` (`A_h`, root value `0`) and
     `swCost1` (`B_h`, root value `1`) with `A_0 = B_0 = 1`, `A_{h+1} = 2 B_h`, and
     `B_{h+1} = A_h + (1/2) B_h`.
   - Proves the exact second-order recurrences `2 B_{h+2} = B_{h+1} + 4 B_h` and
     `2 A_{h+2} = A_{h+1} + 4 A_h`, exact Binet closed forms in terms of `swAlpha ^ h` and
     `swBeta ^ h`, monotonicity/ratio bounds `swCost1 h ≤ swCost0 h ≤ (3 / 2) * swCost1 h`,
     and uniform exponential bounds `swAlpha ^ h ≤ swCost0 h ≤ (2 / swAlpha) * swAlpha ^ h` and
     `swCost1 h ≤ swAlpha ^ h`.
3. **Randomized Alpha–Beta Algorithm `randEval h` and Exact Zero-Error Upper Bound:**
   - Defines deterministic tree combinators (`shiftLeftTree`, `shiftRightTree`, `negateTree`,
     `nandComposeLeftFirst`, `nandComposeRightFirst`) implementing short-circuiting `NAND`
     composition, and constructs `randEval h : RandTree (2 ^ h)`.
   - Proves `randEval_isZeroError`: `randEval h` is exact (zero-error) on every Boolean input.
   - Proves `randEval_expCost_le`: on every `0`-input, expected cost is at most `swCost0 h`; on
     every `1`-input, expected cost is at most `swCost1 h`; hence
     `(randEval h).worstExpCost ≤ swCost0 h ≤ (2 / swAlpha) * swAlpha ^ h ≤ 2 * swAlpha ^ h`.
   - Derives the Snir alternating `AND`–`OR` bound `((17 + √33)/8)^d` and the unconditional
     polynomial separation between `R_0(NAND_h) = O(((1 + √33)/4)^h)` and `D(NAND_h) = 2 ^ h`.

## References

- Michael Saks and Avi Wigderson (1986), *Probabilistic Boolean decision trees and the complexity
  of evaluating game trees*, 27th IEEE FOCS, pp. 29–38, `doi:10.1109/SFCS.1986.44`.
- Marc Snir (1985), *Lower bounds on probabilistic linear decision trees*, Theor. Comput. Sci.
  37:107–126.
-/

namespace PNP.SW86RandomizedAlphaBetaUBCore

open Finset
open PNP.SW86GameTreeDecisionCore

/-! ## Section 1: The Saks–Wigderson Constant `α = (1 + √33) / 4` and Snir Depth-2 Factor -/

/-- The Saks–Wigderson branching constant `α = (1 + √33) / 4 ≈ 1.68614`. -/
noncomputable def swAlpha : ℝ := (1 + Real.sqrt 33) / 4

/-- The algebraic conjugate `β = (1 - √33) / 4 ≈ -1.18614` of `swAlpha`. -/
noncomputable def swBeta : ℝ := (1 - Real.sqrt 33) / 4

/-- Square of `√33` equals `33`. -/
theorem sq_sqrt_33 : Real.sqrt 33 ^ 2 = 33 :=
  Real.sq_sqrt (by norm_num)

/-- Characteristic quadratic for `swAlpha`: `α ^ 2 = (1 / 2) * α + 2`. -/
theorem swAlpha_sq : swAlpha ^ 2 = (1 / 2) * swAlpha + 2 := by
  unfold swAlpha
  have hsq : Real.sqrt 33 ^ 2 = 33 := sq_sqrt_33
  nlinarith

/-- Characteristic quadratic for `swBeta`: `β ^ 2 = (1 / 2) * β + 2`. -/
theorem swBeta_sq : swBeta ^ 2 = (1 / 2) * swBeta + 2 := by
  unfold swBeta
  have hsq : Real.sqrt 33 ^ 2 = 33 := sq_sqrt_33
  nlinarith

/-- Vieta sum of roots: `α + β = 1 / 2`. -/
theorem swAlpha_add_swBeta : swAlpha + swBeta = 1 / 2 := by
  unfold swAlpha swBeta; ring

/-- Vieta product of roots: `α * β = -2`. -/
theorem swAlpha_mul_swBeta : swAlpha * swBeta = -2 := by
  unfold swAlpha swBeta
  have hsq : Real.sqrt 33 ^ 2 = 33 := sq_sqrt_33
  nlinarith

/-- Difference of roots: `α - β = √33 / 2`. -/
theorem swAlpha_sub_swBeta : swAlpha - swBeta = Real.sqrt 33 / 2 := by
  unfold swAlpha swBeta; ring

/-- Snir's exact alternating `AND`–`OR` depth-2 growth factor: `α ^ 2 = (17 + √33) / 8`. -/
theorem swAlpha_sq_snir : swAlpha ^ 2 = (17 + Real.sqrt 33) / 8 := by
  rw [swAlpha_sq]
  unfold swAlpha
  ring

/-- Lower bound `5 < √33` (in fact `5.7 < √33`). -/
theorem sqrt_33_gt_57_div_10 : (57 : ℝ) / 10 < Real.sqrt 33 := by
  have h0 : (0 : ℝ) ≤ 57 / 10 := by norm_num
  have hlt : ((57 : ℝ) / 10) ^ 2 < 33 := by norm_num
  exact (Real.lt_sqrt h0).mpr hlt

/-- Upper bound `√33 < 58 / 10`. -/
theorem sqrt_33_lt_58_div_10 : Real.sqrt 33 < (58 : ℝ) / 10 := by
  have hlt : (33 : ℝ) < ((58 : ℝ) / 10) ^ 2 := by norm_num
  exact (Real.sqrt_lt' (by norm_num)).mpr hlt

/-- Strict lower bound `3 / 2 < swAlpha`. -/
theorem swAlpha_gt_three_halves : (3 : ℝ) / 2 < swAlpha := by
  unfold swAlpha
  have := sqrt_33_gt_57_div_10
  linarith

/-- Positivity of `swAlpha`. -/
theorem swAlpha_pos : 0 < swAlpha := by
  linarith [swAlpha_gt_three_halves]

/-- Strict upper bound `swAlpha < 17 / 10`. -/
theorem swAlpha_lt_17_div_10 : swAlpha < (17 : ℝ) / 10 := by
  unfold swAlpha
  have := sqrt_33_lt_58_div_10
  linarith

/-- Strict upper bound `swAlpha < 2`, establishing a polynomial speedup over `2 ^ h`. -/
theorem swAlpha_lt_two : swAlpha < 2 := by
  linarith [swAlpha_lt_17_div_10]

/-- Snir depth-2 factor satisfies `swAlpha ^ 2 < 3 < 4`. -/
theorem swAlpha_sq_lt_three : swAlpha ^ 2 < 3 := by
  rw [swAlpha_sq_snir]
  have := sqrt_33_lt_58_div_10
  linarith

/-! ## Section 2: Exact Coupled Recurrence `(swCost0, swCost1)` and Closed Forms -/

/-- Coupled Saks–Wigderson worst-case expected query cost pair `(A_h, B_h)` for `0`-inputs
and `1`-inputs of `NAND_h`:
`A_0 = B_0 = 1`, `A_{h+1} = 2 B_h`, `B_{h+1} = A_h + (1 / 2) B_h`. -/
noncomputable def swCostPair : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | h + 1 =>
    let p := swCostPair h
    (2 * p.2, p.1 + (1 / 2) * p.2)

/-- Worst-case expected query cost `A_h` on `0`-inputs of `NAND_h`. -/
noncomputable def swCost0 (h : ℕ) : ℝ := (swCostPair h).1

/-- Worst-case expected query cost `B_h` on `1`-inputs of `NAND_h`. -/
noncomputable def swCost1 (h : ℕ) : ℝ := (swCostPair h).2

/-- Base value `A_0 = 1`. -/
@[simp] theorem swCost0_zero : swCost0 0 = 1 := rfl

/-- Base value `B_0 = 1`. -/
@[simp] theorem swCost1_zero : swCost1 0 = 1 := rfl

/-- Coupled recurrence `A_{h+1} = 2 B_h`. -/
@[simp] theorem swCost0_succ (h : ℕ) : swCost0 (h + 1) = 2 * swCost1 h := rfl

/-- Coupled recurrence `B_{h+1} = A_h + (1 / 2) B_h`. -/
@[simp] theorem swCost1_succ (h : ℕ) : swCost1 (h + 1) = swCost0 h + (1 / 2) * swCost1 h := rfl

/-- Exact value `A_1 = 2`. -/
theorem swCost0_one : swCost0 1 = 2 := by simp

/-- Exact value `B_1 = 3 / 2`. -/
theorem swCost1_one : swCost1 1 = 3 / 2 := by simp; norm_num

/-- Exact value `A_2 = 3`. -/
theorem swCost0_two : swCost0 2 = 3 := by simp; norm_num

/-- Exact value `B_2 = 11 / 4`. -/
theorem swCost1_two : swCost1 2 = 11 / 4 := by simp; norm_num

/-- Exact linear recurrence for `B_h`: `2 B_{h+2} = B_{h+1} + 4 B_h`. -/
theorem swCost1_recurrence (h : ℕ) :
    2 * swCost1 (h + 2) = swCost1 (h + 1) + 4 * swCost1 h := by
  simp only [swCost1_succ, swCost0_succ]
  ring

/-- Exact linear recurrence for `A_h`: `2 A_{h+2} = A_{h+1} + 4 A_h`. -/
theorem swCost0_recurrence (h : ℕ) :
    2 * swCost0 (h + 2) = swCost0 (h + 1) + 4 * swCost0 h := by
  simp only [swCost0_succ, swCost1_succ]
  ring

/-- Positivity of `swCost0 h` and `swCost1 h` for all `h : ℕ`. -/
theorem swCost_pos : ∀ h : ℕ, 0 < swCost0 h ∧ 0 < swCost1 h
  | 0 => by simp
  | h + 1 => by
    obtain ⟨h0, h1⟩ := swCost_pos h
    exact ⟨by simp; linarith, by simp; linarith⟩

/-- Uniform ratio invariant `B_h ≤ A_h ≤ (3 / 2) B_h` for all `h : ℕ`. -/
theorem swCost1_le_swCost0_and_ratio :
    ∀ h : ℕ, swCost1 h ≤ swCost0 h ∧ swCost0 h ≤ (3 / 2) * swCost1 h
  | 0 => by simp; norm_num
  | h + 1 => by
    obtain ⟨hlo, hhi⟩ := swCost1_le_swCost0_and_ratio h
    have ⟨_, h1pos⟩ := swCost_pos h
    constructor
    · simp only [swCost0_succ, swCost1_succ]; linarith
    · simp only [swCost0_succ, swCost1_succ]; linarith

/-- `swCost1 h ≤ swCost0 h` for every `h : ℕ`. -/
theorem swCost1_le_swCost0 (h : ℕ) : swCost1 h ≤ swCost0 h :=
  (swCost1_le_swCost0_and_ratio h).1

/-- Binet coefficient `c₁ = (5 + √33) / (2 √33)` for `swCost1`. -/
noncomputable def binetC1 : ℝ := (5 + Real.sqrt 33) / (2 * Real.sqrt 33)

/-- Binet coefficient `c₂ = (√33 - 5) / (2 √33)` for `swCost1`. -/
noncomputable def binetC2 : ℝ := (Real.sqrt 33 - 5) / (2 * Real.sqrt 33)

/-- Exact Binet closed form for `B_h = c₁ α^h + c₂ β^h`. -/
theorem swCost1_binet (h : ℕ) :
    swCost1 h = binetC1 * swAlpha ^ h + binetC2 * swBeta ^ h := by
  have hsqrt_ne : Real.sqrt 33 ≠ 0 := by
    have := sqrt_33_gt_57_div_10; linarith
  have hbase0 : swCost1 0 = binetC1 * swAlpha ^ 0 + binetC2 * swBeta ^ 0 := by
    simp only [swCost1_zero, pow_zero, mul_one, binetC1, binetC2]
    field_simp [hsqrt_ne]
    ring
  have hbase1 : swCost1 1 = binetC1 * swAlpha ^ 1 + binetC2 * swBeta ^ 1 := by
    simp only [swCost1_one, pow_one, binetC1, binetC2, swAlpha, swBeta]
    have hsq : Real.sqrt 33 ^ 2 = 33 := sq_sqrt_33
    field_simp [hsqrt_ne]
    nlinarith
  have hstep : ∀ k : ℕ,
      swCost1 k = binetC1 * swAlpha ^ k + binetC2 * swBeta ^ k ∧
      swCost1 (k + 1) = binetC1 * swAlpha ^ (k + 1) + binetC2 * swBeta ^ (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨hbase0, hbase1⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hrec := swCost1_recurrence m
      have ha : swAlpha ^ (m + 2) = (1 / 2) * swAlpha ^ (m + 1) + 2 * swAlpha ^ m := by
        have h2 := swAlpha_sq
        calc swAlpha ^ (m + 2) = swAlpha ^ m * swAlpha ^ 2 := by ring
          _ = swAlpha ^ m * ((1 / 2) * swAlpha + 2) := by rw [h2]
          _ = (1 / 2) * swAlpha ^ (m + 1) + 2 * swAlpha ^ m := by ring
      have hb : swBeta ^ (m + 2) = (1 / 2) * swBeta ^ (m + 1) + 2 * swBeta ^ m := by
        have h2 := swBeta_sq
        calc swBeta ^ (m + 2) = swBeta ^ m * swBeta ^ 2 := by ring
          _ = swBeta ^ m * ((1 / 2) * swBeta + 2) := by rw [h2]
          _ = (1 / 2) * swBeta ^ (m + 1) + 2 * swBeta ^ m := by ring
      change swCost1 (m + 2) = binetC1 * swAlpha ^ (m + 2) + binetC2 * swBeta ^ (m + 2)
      rw [ha, hb]
      linarith [hrec, ih.1, ih.2]
  exact (hstep h).1

/-- Exact Binet closed form for `A_{h+1} = 2 (c₁ α^h + c₂ β^h)`. -/
theorem swCost0_succ_binet (h : ℕ) :
    swCost0 (h + 1) = 2 * (binetC1 * swAlpha ^ h + binetC2 * swBeta ^ h) := by
  rw [swCost0_succ, swCost1_binet]

/-- Uniform upper bound `B_h ≤ α^h` for every `h : ℕ`. -/
theorem swCost1_le_swAlpha_pow (h : ℕ) : swCost1 h ≤ swAlpha ^ h := by
  have hpair : ∀ k : ℕ, swCost1 k ≤ swAlpha ^ k ∧ swCost1 (k + 1) ≤ swAlpha ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp, ?_⟩
      rw [swCost1_one, pow_one]
      exact le_of_lt swAlpha_gt_three_halves
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hrec := swCost1_recurrence m
      have ha : swAlpha ^ (m + 2) = (1 / 2) * swAlpha ^ (m + 1) + 2 * swAlpha ^ m := by
        calc swAlpha ^ (m + 2) = swAlpha ^ m * swAlpha ^ 2 := by ring
          _ = swAlpha ^ m * ((1 / 2) * swAlpha + 2) := by rw [swAlpha_sq]
          _ = (1 / 2) * swAlpha ^ (m + 1) + 2 * swAlpha ^ m := by ring
      linarith [ih.1, ih.2]
  exact (hpair h).1

/-- Uniform lower bound `α^h ≤ A_h` for every `h : ℕ` (with exact unit constant `1`). -/
theorem swAlpha_pow_le_swCost0 (h : ℕ) : swAlpha ^ h ≤ swCost0 h := by
  have hpair : ∀ k : ℕ, swAlpha ^ k ≤ swCost0 k ∧ swAlpha ^ (k + 1) ≤ swCost0 (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp, ?_⟩
      rw [swCost0_one, pow_one]
      exact le_of_lt swAlpha_lt_two
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hrec := swCost0_recurrence m
      have ha : swAlpha ^ (m + 2) = (1 / 2) * swAlpha ^ (m + 1) + 2 * swAlpha ^ m := by
        calc swAlpha ^ (m + 2) = swAlpha ^ m * swAlpha ^ 2 := by ring
          _ = swAlpha ^ m * ((1 / 2) * swAlpha + 2) := by rw [swAlpha_sq]
          _ = (1 / 2) * swAlpha ^ (m + 1) + 2 * swAlpha ^ m := by ring
      linarith [ih.1, ih.2]
  exact (hpair h).1

/-- Uniform upper bound `A_h ≤ (2 / α) * α^h` for every `h : ℕ`. -/
theorem swCost0_le_two_div_swAlpha_mul (h : ℕ) :
    swCost0 h ≤ (2 / swAlpha) * swAlpha ^ h := by
  have hpos : 0 < swAlpha := swAlpha_pos
  cases h with
  | zero =>
    rw [swCost0_zero, pow_zero, mul_one]
    rw [le_div_iff₀ hpos]
    linarith [swAlpha_lt_two]
  | succ k =>
    rw [swCost0_succ]
    have hle := swCost1_le_swAlpha_pow k
    have heq : (2 / swAlpha) * swAlpha ^ (k + 1) = 2 * swAlpha ^ k := by
      have hne : swAlpha ≠ 0 := ne_of_gt hpos
      field_simp [hne]
      ring
    rw [heq]
    linarith

/-- Convenient uniform upper bound `A_h ≤ 2 * α^h` for every `h : ℕ`. -/
theorem swCost0_le_two_mul_swAlpha_pow (h : ℕ) :
    swCost0 h ≤ 2 * swAlpha ^ h := by
  have hpos : 0 < swAlpha := swAlpha_pos
  have hpow : 0 ≤ swAlpha ^ h := pow_nonneg (le_of_lt hpos) h
  have h1 : 2 / swAlpha ≤ 2 := by
    rw [div_le_iff₀ hpos]
    linarith [swAlpha_gt_three_halves]
  exact (swCost0_le_two_div_swAlpha_mul h).trans (mul_le_mul_of_nonneg_right h1 hpow)

/-! ## Section 3: Short-Circuiting Tree Combinators and Randomized Alpha–Beta `randEval` -/

/-- Lift a decision tree on `2 ^ h` leaves to query the left half of `2 ^ (h + 1)` leaves. -/
def shiftLeftTree {h : ℕ} : DetTree (2 ^ h) → DetTree (2 ^ (h + 1))
  | .leaf v => .leaf v
  | .query i lo hi => .query (leftIdx i) (shiftLeftTree lo) (shiftLeftTree hi)

/-- Lift a decision tree on `2 ^ h` leaves to query the right half of `2 ^ (h + 1)` leaves. -/
def shiftRightTree {h : ℕ} : DetTree (2 ^ h) → DetTree (2 ^ (h + 1))
  | .leaf v => .leaf v
  | .query i lo hi => .query (rightIdx i) (shiftRightTree lo) (shiftRightTree hi)

/-- Negate the Boolean output at every leaf of a decision tree without changing queries. -/
def negateTree {n : ℕ} : DetTree n → DetTree n
  | .leaf v => .leaf (!v)
  | .query i lo hi => .query i (negateTree lo) (negateTree hi)

/-- Evaluation of `shiftLeftTree`. -/
@[simp] theorem shiftLeftTree_eval {h : ℕ} :
    ∀ (t : DetTree (2 ^ h)) (x : Assignment (2 ^ (h + 1))),
      (shiftLeftTree t).eval x = t.eval (leftHalf x)
  | .leaf _, _ => rfl
  | .query i lo hi, x => by
    simp only [shiftLeftTree, DetTree.eval]
    change (if leftHalf x i then (shiftLeftTree hi).eval x else (shiftLeftTree lo).eval x) = _
    split_ifs
    · exact shiftLeftTree_eval hi x
    · exact shiftLeftTree_eval lo x

/-- Query cost of `shiftLeftTree`. -/
@[simp] theorem shiftLeftTree_cost {h : ℕ} :
    ∀ (t : DetTree (2 ^ h)) (x : Assignment (2 ^ (h + 1))),
      (shiftLeftTree t).cost x = t.cost (leftHalf x)
  | .leaf _, _ => rfl
  | .query i lo hi, x => by
    simp only [shiftLeftTree, DetTree.cost]
    change 1 + (if leftHalf x i then (shiftLeftTree hi).cost x else (shiftLeftTree lo).cost x) = _
    split_ifs
    · rw [shiftLeftTree_cost hi x]
    · rw [shiftLeftTree_cost lo x]

/-- Evaluation of `shiftRightTree`. -/
@[simp] theorem shiftRightTree_eval {h : ℕ} :
    ∀ (t : DetTree (2 ^ h)) (x : Assignment (2 ^ (h + 1))),
      (shiftRightTree t).eval x = t.eval (rightHalf x)
  | .leaf _, _ => rfl
  | .query i lo hi, x => by
    simp only [shiftRightTree, DetTree.eval]
    change (if rightHalf x i then (shiftRightTree hi).eval x else (shiftRightTree lo).eval x) = _
    split_ifs
    · exact shiftRightTree_eval hi x
    · exact shiftRightTree_eval lo x

/-- Query cost of `shiftRightTree`. -/
@[simp] theorem shiftRightTree_cost {h : ℕ} :
    ∀ (t : DetTree (2 ^ h)) (x : Assignment (2 ^ (h + 1))),
      (shiftRightTree t).cost x = t.cost (rightHalf x)
  | .leaf _, _ => rfl
  | .query i lo hi, x => by
    simp only [shiftRightTree, DetTree.cost]
    change 1 + (if rightHalf x i then (shiftRightTree hi).cost x else (shiftRightTree lo).cost x) = _
    split_ifs
    · rw [shiftRightTree_cost hi x]
    · rw [shiftRightTree_cost lo x]

/-- Evaluation of `negateTree`. -/
@[simp] theorem negateTree_eval {n : ℕ} :
    ∀ (t : DetTree n) (x : Assignment n), (negateTree t).eval x = !t.eval x
  | .leaf _, _ => rfl
  | .query i lo hi, x => by
    simp only [negateTree, DetTree.eval]
    split_ifs
    · exact negateTree_eval hi x
    · exact negateTree_eval lo x

/-- Query cost of `negateTree` is unchanged. -/
@[simp] theorem negateTree_cost {n : ℕ} :
    ∀ (t : DetTree n) (x : Assignment n), (negateTree t).cost x = t.cost x
  | .leaf _, _ => rfl
  | .query i lo hi, x => by
    simp only [negateTree, DetTree.cost]
    split_ifs
    · rw [negateTree_cost hi x]
    · rw [negateTree_cost lo x]

/-- Short-circuiting `NAND` sequential composition: run `first`; on leaf `false`, immediately
output `true` (alpha–beta cutoff); on leaf `true`, continue with `negateTree second`. -/
def nandSeqCompose {n : ℕ} : DetTree n → DetTree n → DetTree n
  | .leaf false, _ => .leaf true
  | .leaf true, second => negateTree second
  | .query i lo hi, second => .query i (nandSeqCompose lo second) (nandSeqCompose hi second)

/-- Exact evaluation of `nandSeqCompose`: `!(first.eval x && second.eval x)`. -/
theorem nandSeqCompose_eval {n : ℕ} :
    ∀ (first second : DetTree n) (x : Assignment n),
      (nandSeqCompose first second).eval x = !(first.eval x && second.eval x)
  | .leaf false, _, _ => rfl
  | .leaf true, second, x => by simp [nandSeqCompose, DetTree.eval]
  | .query i lo hi, second, x => by
    simp only [nandSeqCompose, DetTree.eval]
    split_ifs
    · exact nandSeqCompose_eval hi second x
    · exact nandSeqCompose_eval lo second x

/-- Exact query cost of `nandSeqCompose`: short-circuits when `first.eval x = false`. -/
theorem nandSeqCompose_cost {n : ℕ} :
    ∀ (first second : DetTree n) (x : Assignment n),
      (nandSeqCompose first second).cost x =
        first.cost x + if first.eval x then second.cost x else 0
  | .leaf false, _, _ => by simp [nandSeqCompose, DetTree.cost, DetTree.eval]
  | .leaf true, second, x => by simp [nandSeqCompose, DetTree.cost, DetTree.eval]
  | .query i lo hi, second, x => by
    simp only [nandSeqCompose, DetTree.cost, DetTree.eval]
    by_cases hx : x i = true
    · simp only [hx, ↓reduceIte]
      rw [nandSeqCompose_cost hi second x]
      omega
    · have hf : x i = false := Bool.eq_false_iff.mpr hx
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [nandSeqCompose_cost lo second x]
      omega

/-- Left-first alpha–beta `NAND` composition of subtree algorithms `tL` and `tR`. -/
def nandComposeLeftFirst {h : ℕ} (tL tR : DetTree (2 ^ h)) : DetTree (2 ^ (h + 1)) :=
  nandSeqCompose (shiftLeftTree tL) (shiftRightTree tR)

/-- Right-first alpha–beta `NAND` composition of subtree algorithms `tL` and `tR`. -/
def nandComposeRightFirst {h : ℕ} (tL tR : DetTree (2 ^ h)) : DetTree (2 ^ (h + 1)) :=
  nandSeqCompose (shiftRightTree tR) (shiftLeftTree tL)

/-- Evaluation of `nandComposeLeftFirst`. -/
theorem nandComposeLeftFirst_eval {h : ℕ} (tL tR : DetTree (2 ^ h))
    (x : Assignment (2 ^ (h + 1))) :
    (nandComposeLeftFirst tL tR).eval x = !(tL.eval (leftHalf x) && tR.eval (rightHalf x)) := by
  simp [nandComposeLeftFirst, nandSeqCompose_eval]

/-- Evaluation of `nandComposeRightFirst`. -/
theorem nandComposeRightFirst_eval {h : ℕ} (tL tR : DetTree (2 ^ h))
    (x : Assignment (2 ^ (h + 1))) :
    (nandComposeRightFirst tL tR).eval x = !(tL.eval (leftHalf x) && tR.eval (rightHalf x)) := by
  simp only [nandComposeRightFirst, nandSeqCompose_eval, shiftRightTree_eval, shiftLeftTree_eval]
  rw [Bool.and_comm]

/-- Cost of `nandComposeLeftFirst`. -/
theorem nandComposeLeftFirst_cost {h : ℕ} (tL tR : DetTree (2 ^ h))
    (x : Assignment (2 ^ (h + 1))) :
    (nandComposeLeftFirst tL tR).cost x =
      tL.cost (leftHalf x) + if tL.eval (leftHalf x) then tR.cost (rightHalf x) else 0 := by
  simp [nandComposeLeftFirst, nandSeqCompose_cost]

/-- Cost of `nandComposeRightFirst`. -/
theorem nandComposeRightFirst_cost {h : ℕ} (tL tR : DetTree (2 ^ h))
    (x : Assignment (2 ^ (h + 1))) :
    (nandComposeRightFirst tL tR).cost x =
      tR.cost (rightHalf x) + if tR.eval (rightHalf x) then tL.cost (leftHalf x) else 0 := by
  simp [nandComposeRightFirst, nandSeqCompose_cost]

/-- Equivalence between `Bool` and `Fin 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolFinTwoEquiv : Bool ≃ Fin 2 where
  toFun b := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  invFun i := i.val == 1
  left_inv b := by cases b <;> rfl
  right_inv i := by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

/-- Equivalence between `Bool × (Fin m × Fin m)` and `Fin (2 * (m * m))` for recursive
randomized tree construction. -/
def coinProdEquiv (m : ℕ) : Bool × (Fin m × Fin m) ≃ Fin (2 * (m * m)) :=
  (Equiv.prodCongr boolFinTwoEquiv finProdFinEquiv).trans finProdFinEquiv

/-- Base-case deterministic tree querying the unique leaf of `NAND_0`. -/
def baseRandEval : RandTree (2 ^ 0) where
  k := 1
  weight := fun _ => 1
  tree := fun _ => .query ⟨0, by decide⟩ (.leaf false) (.leaf true)
  nonneg := fun _ => by norm_num
  sum_one := by simp

/-- Recursive step constructing the Saks–Wigderson randomized alpha–beta tree `randEval (h + 1)`
from `R = randEval h`: toss a fair coin to choose left-first vs. right-first short-circuiting
evaluation with independent recursive copies of `R`. -/
noncomputable def stepRandEval {h : ℕ} (R : RandTree (2 ^ h)) : RandTree (2 ^ (h + 1)) where
  k := 2 * (R.k * R.k)
  weight := fun idx =>
    let p := (coinProdEquiv R.k).symm idx
    (1 / 2 : ℝ) * R.weight p.2.1 * R.weight p.2.2
  tree := fun idx =>
    let p := (coinProdEquiv R.k).symm idx
    match p.1 with
    | false => nandComposeLeftFirst (R.tree p.2.1) (R.tree p.2.2)
    | true  => nandComposeRightFirst (R.tree p.2.1) (R.tree p.2.2)
  nonneg := fun idx => by
    dsimp only
    have h1 := R.nonneg ((coinProdEquiv R.k).symm idx).2.1
    have h2 := R.nonneg ((coinProdEquiv R.k).symm idx).2.2
    positivity
  sum_one := by
    let e := coinProdEquiv R.k
    change ∑ idx : Fin (2 * (R.k * R.k)),
      (1 / 2 : ℝ) * R.weight (e.symm idx).2.1 * R.weight (e.symm idx).2.2 = 1
    rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hpair : ∑ p : Fin R.k × Fin R.k, (1 / 2 : ℝ) * R.weight p.1 * R.weight p.2 = 1 / 2 := by
      rw [Fintype.sum_prod_type]
      calc ∑ i : Fin R.k, ∑ j : Fin R.k, (1 / 2 : ℝ) * R.weight i * R.weight j
          = ∑ i : Fin R.k, ((1 / 2 : ℝ) * R.weight i) * (∑ j : Fin R.k, R.weight j) := by
            apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
        _ = ∑ i : Fin R.k, (1 / 2 : ℝ) * R.weight i := by simp [R.sum_one]
        _ = (1 / 2 : ℝ) * ∑ i : Fin R.k, R.weight i := by rw [← Finset.mul_sum]
        _ = 1 / 2 := by rw [R.sum_one, mul_one]
    linarith

/-- The canonical Saks–Wigderson / Snir randomized alpha–beta algorithm `randEval h` for `NAND_h`. -/
noncomputable def randEval : ∀ h : ℕ, RandTree (2 ^ h)
  | 0 => baseRandEval
  | h + 1 => stepRandEval (randEval h)

/-- `randEval h` is exact (zero-error) on every Boolean input `x : Assignment (2 ^ h)`. -/
theorem randEval_isZeroError : ∀ h : ℕ, (randEval h).IsZeroError (nandEval h)
  | 0 => by
    intro i _ x
    simp only [randEval, baseRandEval, DetTree.eval, nandEval_zero]
    cases x ⟨0, by decide⟩ <;> rfl
  | h + 1 => by
    intro idx hpos x
    have ih := randEval_isZeroError h
    dsimp only [randEval, stepRandEval] at hpos ⊢
    set p := (coinProdEquiv (randEval h).k).symm idx
    have hw1 : 0 < (randEval h).weight p.2.1 := by
      by_contra hle
      have h0 : (randEval h).weight p.2.1 = 0 :=
        le_antisymm (not_lt.mp hle) ((randEval h).nonneg p.2.1)
      simp [h0] at hpos
    have hw2 : 0 < (randEval h).weight p.2.2 := by
      by_contra hle
      have h0 : (randEval h).weight p.2.2 = 0 :=
        le_antisymm (not_lt.mp hle) ((randEval h).nonneg p.2.2)
      simp [h0] at hpos
    have hc1 := ih p.2.1 hw1 (leftHalf x)
    have hc2 := ih p.2.2 hw2 (rightHalf x)
    cases p.1 with
    | false =>
      simp only [nandComposeLeftFirst_eval, nandEval, hc1, hc2]
    | true =>
      simp only [nandComposeRightFirst_eval, nandEval, hc1, hc2]

/-- Exact recursive expected-cost identity for `randEval (h + 1)` on any input `x`:
each branch evaluates its chosen child and short-circuits iff that child evaluates to `false`. -/
theorem randEval_succ_expCost (h : ℕ) (x : Assignment (2 ^ (h + 1))) :
    (randEval (h + 1)).expCost x =
      (1 / 2 : ℝ) * ((randEval h).expCost (leftHalf x) +
        if nandEval h (leftHalf x) then (randEval h).expCost (rightHalf x) else 0) +
      (1 / 2 : ℝ) * ((randEval h).expCost (rightHalf x) +
        if nandEval h (rightHalf x) then (randEval h).expCost (leftHalf x) else 0) := by
  let R := randEval h
  let e := coinProdEquiv R.k
  have hzero := randEval_isZeroError h
  change ∑ idx : Fin (2 * (R.k * R.k)),
    ((1 / 2 : ℝ) * R.weight (e.symm idx).2.1 * R.weight (e.symm idx).2.2) *
      ((match (e.symm idx).1 with
        | false => nandComposeLeftFirst (R.tree (e.symm idx).2.1) (R.tree (e.symm idx).2.2)
        | true  => nandComposeRightFirst (R.tree (e.symm idx).2.1) (R.tree (e.symm idx).2.2)).cost x : ℝ) = _
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hFalse :
      ∑ p : Fin R.k × Fin R.k,
        (1 / 2 : ℝ) * R.weight p.1 * R.weight p.2 *
          ((nandComposeLeftFirst (R.tree p.1) (R.tree p.2)).cost x : ℝ) =
      (1 / 2 : ℝ) * (R.expCost (leftHalf x) +
        if nandEval h (leftHalf x) then R.expCost (rightHalf x) else 0) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin R.k,
        ∑ j : Fin R.k, (1 / 2 : ℝ) * R.weight i * R.weight j *
          ((nandComposeLeftFirst (R.tree i) (R.tree j)).cost x : ℝ) =
        (1 / 2 : ℝ) * R.weight i * (((R.tree i).cost (leftHalf x) : ℝ) +
          if nandEval h (leftHalf x) then R.expCost (rightHalf x) else 0) := by
      intro i
      rcases eq_or_lt_of_le (R.nonneg i) with hi0 | hipos
      · simp [← hi0]
      · have hev : (R.tree i).eval (leftHalf x) = nandEval h (leftHalf x) :=
          hzero i hipos (leftHalf x)
        calc ∑ j : Fin R.k, (1 / 2 : ℝ) * R.weight i * R.weight j *
              ((nandComposeLeftFirst (R.tree i) (R.tree j)).cost x : ℝ)
            = ∑ j : Fin R.k, ((1 / 2 : ℝ) * R.weight i) *
                (R.weight j * ((R.tree i).cost (leftHalf x) : ℝ) +
                 if nandEval h (leftHalf x) then
                   R.weight j * ((R.tree j).cost (rightHalf x) : ℝ)
                 else 0) := by
              apply Finset.sum_congr rfl
              intro j _
              rw [nandComposeLeftFirst_cost, hev, Nat.cast_add]
              split_ifs <;> simp <;> ring
          _ = ((1 / 2 : ℝ) * R.weight i) *
                ∑ j : Fin R.k, (R.weight j * ((R.tree i).cost (leftHalf x) : ℝ) +
                 if nandEval h (leftHalf x) then
                   R.weight j * ((R.tree j).cost (rightHalf x) : ℝ)
                 else 0) := by rw [← Finset.mul_sum]
          _ = (1 / 2 : ℝ) * R.weight i * (((R.tree i).cost (leftHalf x) : ℝ) +
                if nandEval h (leftHalf x) then R.expCost (rightHalf x) else 0) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, R.sum_one, one_mul]
              congr 2
              split_ifs <;> simp [RandTree.expCost]
    simp_rw [hinner]
    calc ∑ i : Fin R.k, (1 / 2 : ℝ) * R.weight i * (((R.tree i).cost (leftHalf x) : ℝ) +
            if nandEval h (leftHalf x) then R.expCost (rightHalf x) else 0)
        = (1 / 2 : ℝ) * ∑ i : Fin R.k,
            (R.weight i * ((R.tree i).cost (leftHalf x) : ℝ) +
             R.weight i * (if nandEval h (leftHalf x) then R.expCost (rightHalf x) else 0)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = (1 / 2 : ℝ) * (R.expCost (leftHalf x) +
            if nandEval h (leftHalf x) then R.expCost (rightHalf x) else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, R.sum_one, one_mul]
          rfl
  have hTrue :
      ∑ p : Fin R.k × Fin R.k,
        (1 / 2 : ℝ) * R.weight p.1 * R.weight p.2 *
          ((nandComposeRightFirst (R.tree p.1) (R.tree p.2)).cost x : ℝ) =
      (1 / 2 : ℝ) * (R.expCost (rightHalf x) +
        if nandEval h (rightHalf x) then R.expCost (leftHalf x) else 0) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ j : Fin R.k,
        ∑ i : Fin R.k, (1 / 2 : ℝ) * R.weight i * R.weight j *
          ((nandComposeRightFirst (R.tree i) (R.tree j)).cost x : ℝ) =
        (1 / 2 : ℝ) * R.weight j * (((R.tree j).cost (rightHalf x) : ℝ) +
          if nandEval h (rightHalf x) then R.expCost (leftHalf x) else 0) := by
      intro j
      rcases eq_or_lt_of_le (R.nonneg j) with hj0 | hjpos
      · simp [← hj0]
      · have hev : (R.tree j).eval (rightHalf x) = nandEval h (rightHalf x) :=
          hzero j hjpos (rightHalf x)
        calc ∑ i : Fin R.k, (1 / 2 : ℝ) * R.weight i * R.weight j *
              ((nandComposeRightFirst (R.tree i) (R.tree j)).cost x : ℝ)
            = ∑ i : Fin R.k, ((1 / 2 : ℝ) * R.weight j) *
                (R.weight i * ((R.tree j).cost (rightHalf x) : ℝ) +
                 if nandEval h (rightHalf x) then
                   R.weight i * ((R.tree i).cost (leftHalf x) : ℝ)
                 else 0) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [nandComposeRightFirst_cost, hev, Nat.cast_add]
              split_ifs <;> simp <;> ring
          _ = ((1 / 2 : ℝ) * R.weight j) *
                ∑ i : Fin R.k, (R.weight i * ((R.tree j).cost (rightHalf x) : ℝ) +
                 if nandEval h (rightHalf x) then
                   R.weight i * ((R.tree i).cost (leftHalf x) : ℝ)
                 else 0) := by rw [← Finset.mul_sum]
          _ = (1 / 2 : ℝ) * R.weight j * (((R.tree j).cost (rightHalf x) : ℝ) +
                if nandEval h (rightHalf x) then R.expCost (leftHalf x) else 0) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, R.sum_one, one_mul]
              congr 2
              split_ifs <;> simp [RandTree.expCost]
    simp_rw [hinner]
    calc ∑ j : Fin R.k, (1 / 2 : ℝ) * R.weight j * (((R.tree j).cost (rightHalf x) : ℝ) +
            if nandEval h (rightHalf x) then R.expCost (leftHalf x) else 0)
        = (1 / 2 : ℝ) * ∑ j : Fin R.k,
            (R.weight j * ((R.tree j).cost (rightHalf x) : ℝ) +
             R.weight j * (if nandEval h (rightHalf x) then R.expCost (leftHalf x) else 0)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ = (1 / 2 : ℝ) * (R.expCost (rightHalf x) +
            if nandEval h (rightHalf x) then R.expCost (leftHalf x) else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, R.sum_one, one_mul]
          rfl
  rw [hTrue, hFalse]
  ring

/-- **Exact Coupled Expected-Cost Upper Bound for `randEval`:**
On every `0`-input, `(randEval h).expCost x ≤ swCost0 h`; on every `1`-input,
`(randEval h).expCost x ≤ swCost1 h`. -/
theorem randEval_expCost_le : ∀ (h : ℕ) (x : Assignment (2 ^ h)),
    (randEval h).expCost x ≤ if nandEval h x then swCost1 h else swCost0 h
  | 0, x => by
    have h1 : (randEval 0).expCost x = 1 := by
      simp [randEval, baseRandEval, RandTree.expCost, DetTree.cost]
      rfl
    rw [h1]
    simp only [swCost0_zero, swCost1_zero]
    split_ifs <;> linarith
  | h + 1, x => by
    rw [randEval_succ_expCost]
    have hL := randEval_expCost_le h (leftHalf x)
    have hR := randEval_expCost_le h (rightHalf x)
    have h1pos : 0 < swCost1 h := (swCost_pos h).2
    rcases Bool.eq_false_or_eq_true (nandEval h (leftHalf x)) with hvL | hvL <;>
    rcases Bool.eq_false_or_eq_true (nandEval h (rightHalf x)) with hvR | hvR <;>
    · simp [hvL, hvR, nandEval] at hL hR ⊢
      linarith

/-- **Worst-Case Expected Cost Upper Bound (`R_0(NAND_h) ≤ A_h ≤ (2 / α) α^h`):**
`randEval h` has worst-case expected query cost at most `swCost0 h`, hence at most
`(2 / swAlpha) * swAlpha ^ h ≤ 2 * swAlpha ^ h`. -/
theorem randEval_worstExpCost_le (h : ℕ) :
    (randEval h).worstExpCost ≤ swCost0 h ∧
    (randEval h).worstExpCost ≤ (2 / swAlpha) * swAlpha ^ h ∧
    (randEval h).worstExpCost ≤ 2 * swAlpha ^ h := by
  have hle : (randEval h).worstExpCost ≤ swCost0 h := by
    rw [RandTree.worstExpCost_le_iff]
    intro x
    have hx := randEval_expCost_le h x
    cases hv : nandEval h x
    · simpa [hv] using hx
    · simp only [hv, ↓reduceIte] at hx
      exact hx.trans (swCost1_le_swCost0 h)
  exact ⟨hle, hle.trans (swCost0_le_two_div_swAlpha_mul h),
    hle.trans (swCost0_le_two_mul_swAlpha_pow h)⟩

/-- **Snir Alternating `AND`–`OR` Upper Bound:**
For the depth-`2d` alternating `OR`-of-`AND`s game tree `andOrEval d`, `randEval (2 * d)` is
zero-error and queries at most `2 * ((17 + √33) / 8) ^ d` leaves in expectation. -/
theorem snir_andOr_upper_bound (d : ℕ) :
    (randEval (2 * d)).IsZeroError (andOrEval d) ∧
    (randEval (2 * d)).worstExpCost ≤ 2 * ((17 + Real.sqrt 33) / 8) ^ d := by
  constructor
  · intro i hpos x
    rw [andOrEval_eq_nandEval]
    exact randEval_isZeroError (2 * d) i hpos x
  · have hbound := (randEval_worstExpCost_le (2 * d)).2.2
    have hpow : swAlpha ^ (2 * d) = ((17 + Real.sqrt 33) / 8) ^ d := by
      rw [pow_mul, swAlpha_sq_snir]
    simpa [hpow] using hbound

/-- **Unconditional Polynomial Separation `R_0(NAND_h) ≪ D(NAND_h)`:**
For every `h ≥ 2`, `randEval h` is a zero-error randomized algorithm for `NAND_h` whose worst-case
expected query cost is strictly less than `2 ^ h = D(NAND_h)` (indeed `≤ 2 * swAlpha ^ h` with
exponential savings factor `swAlpha / 2 < 17 / 20`). -/
theorem sw86_rand_vs_det_separation (h : ℕ) :
    (randEval h).IsZeroError (nandEval h) ∧
    (randEval h).worstExpCost ≤ 2 * swAlpha ^ h ∧
    (∀ t : DetTree (2 ^ h), t.Computes (nandEval h) → (2 ^ h : ℝ) ≤ (t.worstCost : ℝ)) ∧
    swAlpha / 2 < (17 : ℝ) / 20 ∧
    (2 ≤ h → (randEval h).worstExpCost < (2 ^ h : ℝ)) := by
  refine ⟨randEval_isZeroError h, (randEval_worstExpCost_le h).2.2, ?_, ?_, ?_⟩
  · intro t ht
    have hnat := ((det_nand_tree_eq_leaves h).1 t ht).2.1
    exact_mod_cast hnat
  · linarith [swAlpha_lt_17_div_10]
  · intro hh
    have hbound := (randEval_worstExpCost_le h).1
    have hstrict : ∀ k : ℕ, 2 ≤ k → swCost0 k < (2 : ℝ) ^ k := by
      have hpair : ∀ k : ℕ, swCost0 (k + 2) < (2 : ℝ) ^ (k + 2) ∧
          swCost0 (k + 3) < (2 : ℝ) ^ (k + 3) := by
        intro k
        induction k with
        | zero =>
          constructor
          · rw [swCost0_two]; norm_num
          · simp only [Nat.zero_add, swCost0_succ, swCost1_two]; norm_num
        | succ m ih =>
          refine ⟨ih.2, ?_⟩
          have hrec : 2 * swCost0 (m + 4) = swCost0 (m + 3) + 4 * swCost0 (m + 2) :=
            swCost0_recurrence (m + 2)
          have h2 : (2 : ℝ) ^ (m + 4) = 2 * (2 : ℝ) ^ (m + 3) := by ring
          have h1 : (2 : ℝ) ^ (m + 3) = 2 * (2 : ℝ) ^ (m + 2) := by ring
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + 2) := by positivity
          change swCost0 (m + 4) < (2 : ℝ) ^ (m + 4)
          linarith [ih.1, ih.2]
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact (hpair m).1
    have hlt := hstrict h hh
    have hcast : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; rfl
    linarith

end PNP.SW86RandomizedAlphaBetaUBCore
