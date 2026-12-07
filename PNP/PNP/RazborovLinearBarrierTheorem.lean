/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazborovMatrixMeasureCore
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring

/-!
# Razborov's Universal `O(n)` Barrier for Matrix-Rank & Submodular Complexity Measures

This module proves Alexander A. Razborov's unconditional `O(n)` barrier for submodular formal
complexity measures and matrix-rank formula lower-bound methods over arbitrary fields
(*Combinatorica* **10**(1):81–93, 1990, `doi:10.1007/bf02122698`; *Boolean Function Complexity*,
LMS Lecture Note Series 169, pp. 76–83, 1992), establishes constant-factor tightness on
`parityFn n`, and contrasts the barrier with Khrapchenko's `Ω(n²)` formula lower bound:

1. **Universal Submodular `O(n)` Barrier (`razborov_submodular_linear_barrier`):**
   - Proves by finite double-counting over `Assignment k → Bool` (`k ≤ n`) that every submodular
     measure `μ : (Assignment n → Bool) → Nat` satisfies the exact average bound
     `2 * ∑ h, μ h ≤ 2^(2^n) * ∑ i, (μ x_i + μ ¬x_i)` (`submodular_avg_bound`, for `1 ≤ n`).
   - Proves by 4-fold uniformization over `(g, r) : (Assignment n → Bool)²` that for every `f`,
     `2^(2^n) * (μ f + μ ¬f + μ 0 + μ 1) ≤ 4 * ∑ h, μ h` (`submodular_pointwise_le_four_avg`).
   - Combines both unconditionally to obtain
     `μ f + μ (notFn f) + μ (constFalseFn n) + μ (constTrueFn n) ≤ 2 * ∑ i, (μ x_i + μ ¬x_i)`,
     yielding `μ f ≤ 4 * n * M` for arbitrary submodular measures and `μ f ≤ 2 * n * M` for
     negation-symmetric submodular measures (`razborov_submodular_le_4n`,
     `razborov_symmetric_submodular_le_2n`).

2. **Razborov's 1990 Matrix-Rank `O(n)` Barrier Over Every Field `F`
   (`razborov_1990_matrix_rank_barrier`):**
   - Instantiating the universal barrier on `g ↦ (funcMat A πU πV g).rank` via
     `PNP.RazborovMatrixMeasureCore.razborov_matrix_rank_submodular`, proves unconditionally over
     **every** field `F` (characteristic zero and positive characteristic alike), for **every**
     `n : Nat`, **every** Boolean function `f : Assignment n → Bool`, **every** `U ⊆ f⁻¹(1)` and
     `V ⊆ f⁻¹(0)`, and **every** matrix `A : Matrix U V F`:
     `A.rank ≤ 2 * ∑ i, (rank(A_{x_i}) + rank(A_{¬x_i})) ≤ 4 * n * maxLitRank A πU πV`
     (with both cleared-denominator `Nat` and rational-ratio `ℚ` forms).

3. **Constant-Factor Tightness on `parityFn n` (`razborov_barrier_tight_parity_2n`):**
   - Constructs explicit injective witnesses on `parityFn n` over every field `F` achieving
     `A.rank = n` with `maxLitRank A = 1` for all `n ≥ 3`, and `A.rank = 2 * n` with
     `maxLitRank A = 1` for all `n ≥ 5`, showing Razborov's `4 * n` barrier is tight within a
     factor of `2`.

4. **Khrapchenko's `Ω(n²)` Formula Lower Bound & Non-Submodularity Contrast:**
   - Formalizes Hamming-1 boundary edges `khrapchenkoCount U V` and proves Khrapchenko's (1971)
     quadratic formula lower bound `(khrapchenkoCount U V)² ≤ φ.leafSize * U.card * V.card`
     (`khrapchenko_formula_lb`) via exact `Nat` Cauchy–Schwarz induction, deducing
     `n² ≤ φ.leafSize` for every `DeMorganFormula n` computing `parityFn n`
     (`khrapchenko_parity_quad_lb`).
   - Evaluates the exact Khrapchenko measure `khrapchenkoMeasure` (`= 1` on literals, `= n²` on
     `parityFn n`) and proves `¬IsSubmodularMeasure (khrapchenkoMeasure (n := n))` for all
     `n ≥ 5` (`khrapchenko_not_submodular`), explaining precisely why Khrapchenko escapes
     Razborov's `O(n)` barrier.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RazborovLinearBarrierTheorem

open scoped BigOperators
open Matrix
open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (parityFn parityFn_update_not)
open PNP.RazborovMatrixMeasureCore

/-! ## Section 1: Universal Submodular `O(n)` Barrier -/

/-- Project an `n`-bit assignment onto its first `k` coordinates (`k ≤ n`). -/
def projPrefix {k n : Nat} (hk : k ≤ n) (x : Assignment n) : Assignment k :=
  fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩

/-- Lift a `k`-variable Boolean function to an `n`-variable Boolean function (`k ≤ n`). -/
def liftPrefix {k n : Nat} (hk : k ≤ n) (h : Assignment k → Bool) : Assignment n → Bool :=
  fun x => h (projPrefix hk x)

/-- Append one bit `b` at coordinate `k` of a `k`-bit assignment. -/
def extendBit {k : Nat} (y : Assignment k) (b : Bool) : Assignment (k + 1) :=
  fun i => if hi : i.val < k then y ⟨i.val, hi⟩ else b

/-- Projecting `extendBit y b` back to its first `k` coordinates recovers `y`. -/
@[simp] theorem projPrefix_extendBit {k : Nat} (y : Assignment k) (b : Bool) :
    projPrefix (Nat.le_succ k) (extendBit y b) = y := by
  ext i
  simp [projPrefix, extendBit, i.isLt]

/-- The last coordinate of `extendBit y b` equals `b`. -/
@[simp] theorem extendBit_last {k : Nat} (y : Assignment k) (b : Bool) :
    extendBit y b ⟨k, Nat.lt_succ_self k⟩ = b := by
  simp [extendBit]

/-- Reconstructing a `(k + 1)`-bit assignment from its prefix and last bit. -/
theorem extendBit_projPrefix {k : Nat} (x : Assignment (k + 1)) :
    extendBit (projPrefix (Nat.le_succ k) x) (x ⟨k, Nat.lt_succ_self k⟩) = x := by
  ext i
  by_cases hi : i.val < k
  · simp [extendBit, projPrefix, hi]
  · have heq : i = ⟨k, Nat.lt_succ_self k⟩ := by
      apply Fin.ext; dsimp only; omega
    subst heq
    simp [extendBit]

/-- Multiplex two `k`-variable Boolean functions on bit `k` to form a `(k + 1)`-variable function. -/
def muxStep {k : Nat} (h₀ h₁ : Assignment k → Bool) : Assignment (k + 1) → Bool :=
  fun x =>
    if x ⟨k, Nat.lt_succ_self k⟩ then h₁ (projPrefix (Nat.le_succ k) x)
    else h₀ (projPrefix (Nat.le_succ k) x)

/-- Bijection between pairs `(h₀, h₁)` of `k`-variable Boolean functions and `(k + 1)`-variable
Boolean functions via Shannon expansion on coordinate `k`. -/
def muxEquiv (k : Nat) :
    (Assignment k → Bool) × (Assignment k → Bool) ≃ (Assignment (k + 1) → Bool) where
  toFun p := muxStep p.1 p.2
  invFun h := (fun y => h (extendBit y false), fun y => h (extendBit y true))
  left_inv p := by
    ext y <;> simp [muxStep]
  right_inv h := by
    ext x
    dsimp only [muxStep]
    cases hx : x ⟨k, Nat.lt_succ_self k⟩ with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← hx, extendBit_projPrefix]
    | true =>
        simp only [↓reduceIte]
        rw [← hx, extendBit_projPrefix]

/-- Swapped Shannon bijection `(h₀, h₁) ↦ muxStep h₁ h₀`. -/
def muxSwapEquiv (k : Nat) :
    (Assignment k → Bool) × (Assignment k → Bool) ≃ (Assignment (k + 1) → Bool) :=
  (Equiv.prodComm _ _).trans (muxEquiv k)

/-- Exact cardinality of the space of `k`-variable Boolean functions: `2 ^ (2 ^ k)`. -/
theorem card_boolFun (k : Nat) : Fintype.card (Assignment k → Bool) = 2 ^ (2 ^ k) := by
  simp [Assignment]

/-- Pointwise 4-step submodularity inequality for Shannon multiplexing on variable `k`. -/
theorem submodular_mux_step {k n : Nat} (hk : k < n)
    {μ : (Assignment n → Bool) → Nat} (hμ : IsSubmodularMeasure μ)
    (h₀ h₁ : Assignment k → Bool) :
    μ (liftPrefix hk (muxStep h₀ h₁)) + μ (liftPrefix hk (muxStep h₁ h₀)) +
        μ (constFalseFn n) + μ (constTrueFn n) ≤
      μ (litFn ⟨k, hk⟩ true) + μ (litFn ⟨k, hk⟩ false) +
        μ (liftPrefix (Nat.le_of_lt hk) h₀) + μ (liftPrefix (Nat.le_of_lt hk) h₁) := by
  let xk : Assignment n → Bool := litFn ⟨k, hk⟩ true
  let nxk : Assignment n → Bool := litFn ⟨k, hk⟩ false
  let H₀ : Assignment n → Bool := liftPrefix (Nat.le_of_lt hk) h₀
  let H₁ : Assignment n → Bool := liftPrefix (Nat.le_of_lt hk) h₁
  let A : Assignment n → Bool := liftPrefix hk (muxStep h₀ h₁)
  let B : Assignment n → Bool := liftPrefix hk (muxStep h₁ h₀)
  have hproj : ∀ x : Assignment n,
      projPrefix (Nat.le_succ k) (projPrefix hk x) = projPrefix (Nat.le_of_lt hk) x := by
    intro x; ext i; rfl
  have h1_or : orFn (orFn xk H₀) (orFn nxk H₁) = constTrueFn n := by
    ext x; simp only [orFn, xk, nxk, litFn, constTrueFn, ↓reduceIte, Bool.false_eq_true]
    cases x ⟨k, hk⟩ <;> simp
  have h1_and : andFn (orFn xk H₀) (orFn nxk H₁) = A := by
    ext x
    simp only [andFn, orFn, xk, nxk, H₀, H₁, A, litFn, liftPrefix, muxStep, ↓reduceIte,
      Bool.false_eq_true, hproj]
    change ((x ⟨k, hk⟩ || h₀ (projPrefix (Nat.le_of_lt hk) x)) &&
        (!x ⟨k, hk⟩ || h₁ (projPrefix (Nat.le_of_lt hk) x))) =
      if x ⟨k, hk⟩ then h₁ (projPrefix (Nat.le_of_lt hk) x)
      else h₀ (projPrefix (Nat.le_of_lt hk) x)
    cases x ⟨k, hk⟩ <;> simp
  have h2_or : orFn (andFn xk H₀) (andFn nxk H₁) = B := by
    ext x
    simp only [andFn, orFn, xk, nxk, H₀, H₁, B, litFn, liftPrefix, muxStep, ↓reduceIte,
      Bool.false_eq_true, hproj]
    change ((x ⟨k, hk⟩ && h₀ (projPrefix (Nat.le_of_lt hk) x)) ||
        (!x ⟨k, hk⟩ && h₁ (projPrefix (Nat.le_of_lt hk) x))) =
      if x ⟨k, hk⟩ then h₀ (projPrefix (Nat.le_of_lt hk) x)
      else h₁ (projPrefix (Nat.le_of_lt hk) x)
    cases x ⟨k, hk⟩ <;> simp
  have h2_and : andFn (andFn xk H₀) (andFn nxk H₁) = constFalseFn n := by
    ext x; simp only [andFn, xk, nxk, litFn, constFalseFn, ↓reduceIte, Bool.false_eq_true]
    cases x ⟨k, hk⟩ <;> simp
  have s1 := hμ (orFn xk H₀) (orFn nxk H₁)
  rw [h1_or, h1_and] at s1
  have s2 := hμ (andFn xk H₀) (andFn nxk H₁)
  rw [h2_or, h2_and] at s2
  have s3 := hμ xk H₀
  have s4 := hμ nxk H₁
  change μ A + μ B + μ (constFalseFn n) + μ (constTrueFn n) ≤
    μ xk + μ nxk + μ H₀ + μ H₁
  omega

/-- Inductive sum step across Shannon expansion from `k` to `k + 1` variables. -/
theorem submodular_sum_step {k n : Nat} (hk : k < n)
    {μ : (Assignment n → Bool) → Nat} (hμ : IsSubmodularMeasure μ) :
    2 * (∑ h : Assignment (k + 1) → Bool, μ (liftPrefix hk h)) +
        2 ^ (2 ^ (k + 1)) * (μ (constFalseFn n) + μ (constTrueFn n)) ≤
      2 ^ (2 ^ (k + 1)) * (μ (litFn ⟨k, hk⟩ true) + μ (litFn ⟨k, hk⟩ false)) +
        2 * 2 ^ (2 ^ k) * (∑ h : Assignment k → Bool, μ (liftPrefix (Nat.le_of_lt hk) h)) := by
  let S_pair := Finset.univ (α := (Assignment k → Bool) × (Assignment k → Bool))
  have hsum :
      ∑ p ∈ S_pair, (μ (liftPrefix hk (muxStep p.1 p.2)) + μ (liftPrefix hk (muxStep p.2 p.1)) +
          μ (constFalseFn n) + μ (constTrueFn n)) ≤
      ∑ p ∈ S_pair, (μ (litFn ⟨k, hk⟩ true) + μ (litFn ⟨k, hk⟩ false) +
          μ (liftPrefix (Nat.le_of_lt hk) p.1) + μ (liftPrefix (Nat.le_of_lt hk) p.2)) :=
    Finset.sum_le_sum fun p _ => submodular_mux_step hk hμ p.1 p.2
  have hcard_pair : Fintype.card ((Assignment k → Bool) × (Assignment k → Bool)) =
      2 ^ (2 ^ (k + 1)) := by
    rw [Fintype.card_prod, card_boolFun, ← Nat.pow_add, Nat.pow_succ, Nat.mul_two]
  have hA : ∑ p : (Assignment k → Bool) × (Assignment k → Bool),
      μ (liftPrefix hk (muxStep p.1 p.2)) =
      ∑ h : Assignment (k + 1) → Bool, μ (liftPrefix hk h) :=
    Fintype.sum_equiv (muxEquiv k) _ _ fun _ => rfl
  have hB : ∑ p : (Assignment k → Bool) × (Assignment k → Bool),
      μ (liftPrefix hk (muxStep p.2 p.1)) =
      ∑ h : Assignment (k + 1) → Bool, μ (liftPrefix hk h) :=
    Fintype.sum_equiv (muxSwapEquiv k) _ _ fun _ => rfl
  have hH0 : ∑ p : (Assignment k → Bool) × (Assignment k → Bool),
      μ (liftPrefix (Nat.le_of_lt hk) p.1) =
      2 ^ (2 ^ k) * ∑ h : Assignment k → Bool, μ (liftPrefix (Nat.le_of_lt hk) h) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, card_boolFun, smul_eq_mul, ← Finset.mul_sum]
  have hH1 : ∑ p : (Assignment k → Bool) × (Assignment k → Bool),
      μ (liftPrefix (Nat.le_of_lt hk) p.2) =
      2 ^ (2 ^ k) * ∑ h : Assignment k → Bool, μ (liftPrefix (Nat.le_of_lt hk) h) := by
    rw [Fintype.sum_prod_type_right]
    simp only [Finset.sum_const, Finset.card_univ, card_boolFun, smul_eq_mul, ← Finset.mul_sum]
  simp only [S_pair, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, hcard_pair] at hsum
  rw [hA, hB, hH0, hH1] at hsum
  have hlhs :
      (∑ h : Assignment (k + 1) → Bool, μ (liftPrefix hk h)) +
          (∑ h : Assignment (k + 1) → Bool, μ (liftPrefix hk h)) +
          2 ^ 2 ^ (k + 1) * μ (constFalseFn n) + 2 ^ 2 ^ (k + 1) * μ (constTrueFn n) =
        2 * (∑ h : Assignment (k + 1) → Bool, μ (liftPrefix hk h)) +
          2 ^ 2 ^ (k + 1) * (μ (constFalseFn n) + μ (constTrueFn n)) := by ring
  have hrhs :
      2 ^ 2 ^ (k + 1) * μ (litFn ⟨k, hk⟩ true) + 2 ^ 2 ^ (k + 1) * μ (litFn ⟨k, hk⟩ false) +
          2 ^ 2 ^ k * (∑ h : Assignment k → Bool, μ (liftPrefix (Nat.le_of_lt hk) h)) +
          2 ^ 2 ^ k * (∑ h : Assignment k → Bool, μ (liftPrefix (Nat.le_of_lt hk) h)) =
        2 ^ 2 ^ (k + 1) * (μ (litFn ⟨k, hk⟩ true) + μ (litFn ⟨k, hk⟩ false)) +
          2 * 2 ^ 2 ^ k * (∑ h : Assignment k → Bool, μ (liftPrefix (Nat.le_of_lt hk) h)) := by ring
  omega

/-- Exact average upper bound over `k`-variable prefix functions (`k ≤ n`) for any submodular
measure `μ`:
`2 * ∑ h : Assignment k → Bool, μ (liftPrefix hk h) ≤ 2^(2^k) * (μ 0 + μ 1 + ∑_{i < k} (μ x_i + μ ¬x_i))`
and for `1 ≤ k`, the constant term `μ 0 + μ 1` cancels completely! -/
theorem submodular_prefix_avg_bound {n : Nat} {μ : (Assignment n → Bool) → Nat}
    (hμ : IsSubmodularMeasure μ) :
    ∀ k (hk : k ≤ n), 1 ≤ k →
      2 * (∑ h : Assignment k → Bool, μ (liftPrefix hk h)) ≤
        2 ^ (2 ^ k) * ∑ i : Fin k,
          (μ (litFn ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ true) +
            μ (litFn ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ false)) := by
  intro k
  induction k with
  | zero => intro _ h1; omega
  | succ m ih =>
      intro hmn _
      have hlt : m < n := hmn
      have hstep := submodular_sum_step hlt hμ
      by_cases hm : m = 0
      · subst hm
        have h0sum : (∑ h : Assignment 0 → Bool, μ (liftPrefix (Nat.zero_le n) h)) =
            μ (constFalseFn n) + μ (constTrueFn n) := by
          let e0 : Bool ≃ (Assignment 0 → Bool) :=
            { toFun := fun b _ => b
              invFun := fun h => h Fin.elim0
              left_inv := fun _ => rfl
              right_inv := fun h => by
                ext x
                have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
                rw [hx] }
          rw [← Fintype.sum_equiv e0 (fun b => μ (liftPrefix (Nat.zero_le n) (e0 b)))
            (fun h => μ (liftPrefix (Nat.zero_le n) h)) (fun _ => rfl)]
          rw [Fintype.sum_bool]
          have ht : liftPrefix (Nat.zero_le n) (e0 true) = constTrueFn n := rfl
          have hf : liftPrefix (Nat.zero_le n) (e0 false) = constFalseFn n := rfl
          rw [ht, hf, Nat.add_comm]
        rw [h0sum] at hstep
        simp only [Nat.zero_add, Fin.sum_univ_one]
        have hpow1 : 2 ^ (2 ^ (0 + 1)) = 4 := by decide
        have hpow0 : 2 ^ (2 ^ 0) = 2 := by decide
        rw [hpow1, hpow0] at hstep
        change 2 * (∑ h : Assignment (0 + 1) → Bool, μ (liftPrefix hlt h)) ≤
          4 * (μ (litFn ⟨0, hlt⟩ true) + μ (litFn ⟨0, hlt⟩ false))
        omega
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
        have hih := ih (Nat.le_of_lt hlt) hm1
        have hmul := Nat.mul_le_mul_left (2 ^ (2 ^ m)) hih
        have hpow : 2 ^ (2 ^ m) * 2 ^ (2 ^ m) = 2 ^ (2 ^ (m + 1)) := by
          rw [← Nat.pow_add, Nat.pow_succ, Nat.mul_two]
        have hsum_split :
            (∑ i : Fin (m + 1),
              (μ (litFn ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩ true) +
                μ (litFn ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩ false))) =
            (∑ i : Fin m,
              (μ (litFn ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hlt)⟩ true) +
                μ (litFn ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hlt)⟩ false))) +
              (μ (litFn ⟨m, hlt⟩ true) + μ (litFn ⟨m, hlt⟩ false)) := by
          rw [Fin.sum_univ_castSucc]; rfl
        rw [hsum_split, Nat.mul_add]
        have hre : 2 * 2 ^ (2 ^ m) *
            (∑ h : Assignment m → Bool, μ (liftPrefix (Nat.le_of_lt hlt) h)) =
            2 ^ (2 ^ m) * (2 * ∑ h : Assignment m → Bool, μ (liftPrefix (Nat.le_of_lt hlt) h)) := by
          ring
        rw [hre] at hstep
        have hmul' : 2 ^ (2 ^ m) *
              (2 * ∑ h : Assignment m → Bool, μ (liftPrefix (Nat.le_of_lt hlt) h)) ≤
            2 ^ (2 ^ (m + 1)) * ∑ i : Fin m,
              (μ (litFn ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hlt)⟩ true) +
                μ (litFn ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hlt)⟩ false)) := by
          calc 2 ^ (2 ^ m) *
                (2 * ∑ h : Assignment m → Bool, μ (liftPrefix (Nat.le_of_lt hlt) h))
              ≤ 2 ^ (2 ^ m) * (2 ^ (2 ^ m) * ∑ i : Fin m,
                (μ (litFn ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hlt)⟩ true) +
                  μ (litFn ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hlt)⟩ false))) := hmul
            _ = (2 ^ (2 ^ m) * 2 ^ (2 ^ m)) * ∑ i : Fin m,
                (μ (litFn ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hlt)⟩ true) +
                  μ (litFn ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hlt)⟩ false)) := by ring
            _ = 2 ^ (2 ^ (m + 1)) * ∑ i : Fin m,
                (μ (litFn ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hlt)⟩ true) +
                  μ (litFn ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hlt)⟩ false)) := by
                rw [hpow]
        omega

/-- Full-dimension average bound for any submodular measure `μ` on `n ≥ 1` variables. -/
theorem submodular_avg_bound {n : Nat} (hn : 1 ≤ n)
    {μ : (Assignment n → Bool) → Nat} (hμ : IsSubmodularMeasure μ) :
    2 * (∑ h : Assignment n → Bool, μ h) ≤
      2 ^ (2 ^ n) * ∑ i : Fin n, (μ (litFn i true) + μ (litFn i false)) := by
  have h := submodular_prefix_avg_bound hμ n (Nat.le_refl n) hn
  have hlift : ∀ g : Assignment n → Bool, liftPrefix (Nat.le_refl n) g = g := by
    intro g; ext x; rfl
  simp_rw [hlift] at h
  exact h

/-- Conditional blend of two Boolean functions controlled by `f`: picks `a x` when `f x = true`
and `b x` when `f x = false`. -/
def blendFn {n : Nat} (f a b : Assignment n → Bool) : Assignment n → Bool :=
  fun x => if f x then a x else b x

/-- Involution `(g, r) ↦ (blendFn f r g, blendFn f g r)` on pairs of Boolean functions. -/
def blendSwapEquiv {n : Nat} (f : Assignment n → Bool) :
    (Assignment n → Bool) × (Assignment n → Bool) ≃
      (Assignment n → Bool) × (Assignment n → Bool) where
  toFun p := (blendFn f p.2 p.1, blendFn f p.1 p.2)
  invFun p := (blendFn f p.2 p.1, blendFn f p.1 p.2)
  left_inv p := by
    ext x <;> dsimp only [blendFn] <;> cases f x <;> rfl
  right_inv p := by
    ext x <;> dsimp only [blendFn] <;> cases f x <;> rfl

/-- Pointwise negation equivalence on `Assignment n → Bool`. -/
def notFnEquiv (n : Nat) : (Assignment n → Bool) ≃ (Assignment n → Bool) where
  toFun := notFn
  invFun := notFn
  left_inv g := by ext x; simp [notFn]
  right_inv g := by ext x; simp [notFn]

/-- Pointwise 4-fold uniformization inequality for any submodular measure `μ`:
`μ f + μ (¬f) + μ 0 + μ 1` is bounded by the sum of `μ` on four uniformly distributed blends. -/
theorem submodular_pointwise_blend_bound {n : Nat}
    {μ : (Assignment n → Bool) → Nat} (hμ : IsSubmodularMeasure μ)
    (f g r : Assignment n → Bool) :
    μ f + μ (notFn f) + μ (constFalseFn n) + μ (constTrueFn n) ≤
      μ (blendFn f r g) + μ (blendFn f (notFn r) g) +
        μ (blendFn f r (notFn g)) + μ (blendFn f (notFn r) (notFn g)) := by
  have h1_or : orFn (blendFn f r g) (blendFn f (notFn r) g) = orFn f g := by
    ext x; simp only [orFn, blendFn, notFn]; cases f x <;> cases r x <;> cases g x <;> rfl
  have h1_and : andFn (blendFn f r g) (blendFn f (notFn r) g) = andFn (notFn f) g := by
    ext x; simp only [andFn, blendFn, notFn]; cases f x <;> cases r x <;> cases g x <;> rfl
  have h2_or : orFn (blendFn f r (notFn g)) (blendFn f (notFn r) (notFn g)) = orFn f (notFn g) := by
    ext x; simp only [orFn, blendFn, notFn]; cases f x <;> cases r x <;> cases g x <;> rfl
  have h2_and : andFn (blendFn f r (notFn g)) (blendFn f (notFn r) (notFn g)) =
      andFn (notFn f) (notFn g) := by
    ext x; simp only [andFn, blendFn, notFn]; cases f x <;> cases r x <;> cases g x <;> rfl
  have h3_or : orFn (orFn f g) (orFn f (notFn g)) = constTrueFn n := by
    ext x; simp only [orFn, notFn, constTrueFn]; cases f x <;> cases g x <;> rfl
  have h3_and : andFn (orFn f g) (orFn f (notFn g)) = f := by
    ext x; simp only [andFn, orFn, notFn]; cases f x <;> cases g x <;> rfl
  have h4_or : orFn (andFn (notFn f) g) (andFn (notFn f) (notFn g)) = notFn f := by
    ext x; simp only [orFn, andFn, notFn]; cases f x <;> cases g x <;> rfl
  have h4_and : andFn (andFn (notFn f) g) (andFn (notFn f) (notFn g)) = constFalseFn n := by
    ext x; simp only [andFn, notFn, constFalseFn]; cases f x <;> cases g x <;> rfl
  have s1 := hμ (blendFn f r g) (blendFn f (notFn r) g)
  rw [h1_or, h1_and] at s1
  have s2 := hμ (blendFn f r (notFn g)) (blendFn f (notFn r) (notFn g))
  rw [h2_or, h2_and] at s2
  have s3 := hμ (orFn f g) (orFn f (notFn g))
  rw [h3_or, h3_and] at s3
  have s4 := hμ (andFn (notFn f) g) (andFn (notFn f) (notFn g))
  rw [h4_or, h4_and] at s4
  omega

/-- Averaged 4-fold uniformization: for every `f : Assignment n → Bool`,
`2^(2^n) * (μ f + μ (¬f) + μ 0 + μ 1) ≤ 4 * ∑ h, μ h`. -/
theorem submodular_pointwise_le_four_avg {n : Nat}
    {μ : (Assignment n → Bool) → Nat} (hμ : IsSubmodularMeasure μ)
    (f : Assignment n → Bool) :
    2 ^ (2 ^ n) * (μ f + μ (notFn f) + μ (constFalseFn n) + μ (constTrueFn n)) ≤
      4 * ∑ h : Assignment n → Bool, μ h := by
  let S := Finset.univ (α := (Assignment n → Bool) × (Assignment n → Bool))
  have hsum :
      ∑ _p ∈ S, (μ f + μ (notFn f) + μ (constFalseFn n) + μ (constTrueFn n)) ≤
      ∑ p ∈ S, (μ (blendFn f p.2 p.1) + μ (blendFn f (notFn p.2) p.1) +
          μ (blendFn f p.2 (notFn p.1)) + μ (blendFn f (notFn p.2) (notFn p.1))) :=
    Finset.sum_le_sum fun p _ => submodular_pointwise_blend_bound hμ f p.1 p.2
  have hblend_sum : ∀ (eG eR : (Assignment n → Bool) ≃ (Assignment n → Bool)),
      ∑ p : (Assignment n → Bool) × (Assignment n → Bool), μ (blendFn f (eR p.2) (eG p.1)) =
        2 ^ (2 ^ n) * ∑ h : Assignment n → Bool, μ h := by
    intro eG eR
    let e := (Equiv.prodCongr eG eR).trans (blendSwapEquiv f)
    have h1 : ∑ p : (Assignment n → Bool) × (Assignment n → Bool),
          μ (blendFn f (eR p.2) (eG p.1)) =
        ∑ q : (Assignment n → Bool) × (Assignment n → Bool), μ q.1 :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    rw [h1, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, card_boolFun, smul_eq_mul, ← Finset.mul_sum]
  have h1 := hblend_sum (Equiv.refl _) (Equiv.refl _)
  have h2 := hblend_sum (Equiv.refl _) (notFnEquiv n)
  have h3 := hblend_sum (notFnEquiv n) (Equiv.refl _)
  have h4 := hblend_sum (notFnEquiv n) (notFnEquiv n)
  have hlhs_eq : ∑ _p ∈ S, (μ f + μ (notFn f) + μ (constFalseFn n) + μ (constTrueFn n)) =
      2 ^ (2 ^ n) * 2 ^ (2 ^ n) *
        (μ f + μ (notFn f) + μ (constFalseFn n) + μ (constTrueFn n)) := by
    simp [S, Finset.sum_const, Fintype.card_prod, card_boolFun]
  rw [hlhs_eq] at hsum
  simp only [S, Finset.sum_add_distrib] at hsum
  simp only [Equiv.refl_apply, notFnEquiv, Equiv.coe_fn_mk] at h1 h2 h3 h4
  rw [h1, h2, h3, h4] at hsum
  have hpos : 0 < 2 ^ (2 ^ n) := Nat.pow_pos (by decide)
  have hmul : 2 ^ (2 ^ n) *
      (2 ^ (2 ^ n) * (μ f + μ (notFn f) + μ (constFalseFn n) + μ (constTrueFn n))) ≤
      2 ^ (2 ^ n) * (4 * ∑ h : Assignment n → Bool, μ h) := by
    calc 2 ^ (2 ^ n) *
          (2 ^ (2 ^ n) * (μ f + μ (notFn f) + μ (constFalseFn n) + μ (constTrueFn n)))
        = 2 ^ (2 ^ n) * 2 ^ (2 ^ n) *
            (μ f + μ (notFn f) + μ (constFalseFn n) + μ (constTrueFn n)) := by ring
      _ ≤ 2 ^ (2 ^ n) * (∑ h, μ h) + 2 ^ (2 ^ n) * (∑ h, μ h) +
            2 ^ (2 ^ n) * (∑ h, μ h) + 2 ^ (2 ^ n) * (∑ h, μ h) := hsum
      _ = 2 ^ (2 ^ n) * (4 * ∑ h, μ h) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hpos

/-- **Razborov's Universal Submodular `O(n)` Barrier (`razborov_submodular_linear_barrier`):**
For every `n ≥ 1`, every submodular complexity measure `μ : (Assignment n → Bool) → Nat`, and
every Boolean function `f : Assignment n → Bool`:
`μ f + μ (¬f) + μ 0 + μ 1 ≤ 2 * ∑ i : Fin n, (μ x_i + μ ¬x_i)`. -/
theorem razborov_submodular_linear_barrier {n : Nat} (hn : 1 ≤ n)
    {μ : (Assignment n → Bool) → Nat} (hμ : IsSubmodularMeasure μ)
    (f : Assignment n → Bool) :
    μ f + μ (notFn f) + μ (constFalseFn n) + μ (constTrueFn n) ≤
      2 * ∑ i : Fin n, (μ (litFn i true) + μ (litFn i false)) := by
  have h1 := submodular_pointwise_le_four_avg hμ f
  have h2 := submodular_avg_bound hn hμ
  have hpos : 0 < 2 ^ (2 ^ n) := Nat.pow_pos (by decide)
  have hmul : 2 ^ (2 ^ n) * (μ f + μ (notFn f) + μ (constFalseFn n) + μ (constTrueFn n)) ≤
      2 ^ (2 ^ n) * (2 * ∑ i : Fin n, (μ (litFn i true) + μ (litFn i false))) := by
    calc 2 ^ (2 ^ n) * (μ f + μ (notFn f) + μ (constFalseFn n) + μ (constTrueFn n))
        ≤ 4 * ∑ h : Assignment n → Bool, μ h := h1
      _ = 2 * (2 * ∑ h : Assignment n → Bool, μ h) := by ring
      _ ≤ 2 * (2 ^ (2 ^ n) * ∑ i : Fin n, (μ (litFn i true) + μ (litFn i false))) :=
        Nat.mul_le_mul_left 2 h2
      _ = 2 ^ (2 ^ n) * (2 * ∑ i : Fin n, (μ (litFn i true) + μ (litFn i false))) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hpos

/-- **Universal `4n` Bound for Submodular Formal Complexity Measures (`razborov_submodular_le_4n`):**
Every submodular measure `μ` vanishing on constants with literal bound `M` satisfies
`μ f ≤ 4 * n * M` for **every** `n : Nat` and **every** `f : Assignment n → Bool`. -/
theorem razborov_submodular_le_4n {n M : Nat} {μ : (Assignment n → Bool) → Nat}
    (hμ : IsSubmodularMeasure μ) (h0 : μ (constFalseFn n) = 0) (h1 : μ (constTrueFn n) = 0)
    (hlit : ∀ (i : Fin n) (pos : Bool), μ (litFn i pos) ≤ M)
    (f : Assignment n → Bool) :
    μ f ≤ 4 * n * M := by
  cases n with
  | zero =>
      cases hf : f Fin.elim0 with
      | false =>
          have heq : f = constFalseFn 0 := by
            ext x
            have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
            rw [hx, hf]; rfl
          rw [heq, h0]; omega
      | true =>
          have heq : f = constTrueFn 0 := by
            ext x
            have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
            rw [hx, hf]; rfl
          rw [heq, h1]; omega
  | succ m =>
      have hbar : μ f + μ (notFn f) + μ (constFalseFn (m + 1)) + μ (constTrueFn (m + 1)) ≤
          2 * ∑ i : Fin (m + 1), (μ (litFn i true) + μ (litFn i false)) :=
        razborov_submodular_linear_barrier (Nat.succ_pos m) hμ f
      have hsum : ∑ i : Fin (m + 1), (μ (litFn i true) + μ (litFn i false)) ≤
          (m + 1) * (2 * M) := by
        calc ∑ i : Fin (m + 1), (μ (litFn i true) + μ (litFn i false))
            ≤ ∑ _i : Fin (m + 1), (M + M) :=
              Finset.sum_le_sum fun i _ => Nat.add_le_add (hlit i true) (hlit i false)
          _ = (m + 1) * (2 * M) := by simp [Nat.two_mul]
      have hfin : 2 * ∑ i : Fin (m + 1), (μ (litFn i true) + μ (litFn i false)) ≤
          4 * (m + 1) * M := by
        calc 2 * ∑ i : Fin (m + 1), (μ (litFn i true) + μ (litFn i false))
            ≤ 2 * ((m + 1) * (2 * M)) := Nat.mul_le_mul_left 2 hsum
          _ = 4 * (m + 1) * M := by ring
      exact (show μ f ≤ 2 * ∑ i : Fin (m + 1), (μ (litFn i true) + μ (litFn i false)) by omega).trans hfin

/-- **Sharper `2n` Bound for Negation-Symmetric Submodular Measures
(`razborov_symmetric_submodular_le_2n`):** If `μ (notFn f) = μ f`, then `μ f ≤ 2 * n * M`. -/
theorem razborov_symmetric_submodular_le_2n {n M : Nat} {μ : (Assignment n → Bool) → Nat}
    (hμ : IsSubmodularMeasure μ) (h0 : μ (constFalseFn n) = 0) (h1 : μ (constTrueFn n) = 0)
    (hlit : ∀ (i : Fin n) (pos : Bool), μ (litFn i pos) ≤ M)
    (f : Assignment n → Bool) (hsym : μ (notFn f) = μ f) :
    μ f ≤ 2 * n * M := by
  cases n with
  | zero =>
      have h := razborov_submodular_le_4n hμ h0 h1 hlit f
      omega
  | succ m =>
      have hbar : μ f + μ (notFn f) + μ (constFalseFn (m + 1)) + μ (constTrueFn (m + 1)) ≤
          2 * ∑ i : Fin (m + 1), (μ (litFn i true) + μ (litFn i false)) :=
        razborov_submodular_linear_barrier (Nat.succ_pos m) hμ f
      have hsum : ∑ i : Fin (m + 1), (μ (litFn i true) + μ (litFn i false)) ≤
          (m + 1) * (2 * M) := by
        calc ∑ i : Fin (m + 1), (μ (litFn i true) + μ (litFn i false))
            ≤ ∑ _i : Fin (m + 1), (M + M) :=
              Finset.sum_le_sum fun i _ => Nat.add_le_add (hlit i true) (hlit i false)
          _ = (m + 1) * (2 * M) := by simp [Nat.two_mul]
      rw [hsym] at hbar
      have hfin : 2 * ∑ i : Fin (m + 1), (μ (litFn i true) + μ (litFn i false)) ≤
          2 * (2 * (m + 1) * M) := by
        calc 2 * ∑ i : Fin (m + 1), (μ (litFn i true) + μ (litFn i false))
            ≤ 2 * ((m + 1) * (2 * M)) := Nat.mul_le_mul_left 2 hsum
          _ = 2 * (2 * (m + 1) * M) := by ring
      have h2f : 2 * μ f ≤ 2 * (2 * (m + 1) * M) :=
        (show 2 * μ f ≤ 2 * ∑ i : Fin (m + 1), (μ (litFn i true) + μ (litFn i false)) by omega).trans hfin
      exact Nat.le_of_mul_le_mul_left h2f (by decide)

/-! ## Section 2: Razborov's 1990 Matrix-Rank `O(n)` Barrier Over Every Field `F` -/

/-- **Razborov's 1990 Matrix-Rank Sum Barrier (`razborov_1990_matrix_rank_sum_barrier`):**
Over **every** field `F`, for **every** `n : Nat`, **every** Boolean function
`f : Assignment n → Bool`, **every** `U ⊆ f⁻¹(1)` and `V ⊆ f⁻¹(0)`, and **every** matrix
`A : Matrix U V F`:
`A.rank ≤ 2 * ∑ i : Fin n, (rank(A_{x_i}) + rank(A_{¬x_i}))`. -/
theorem razborov_1990_matrix_rank_sum_barrier {n : Nat} {U V F : Type*}
    [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n)
    {f : Assignment n → Bool} (hU : ∀ u, f (πU u) = true) (hV : ∀ v, f (πV v) = false) :
    A.rank ≤ 2 * ∑ i : Fin n,
      ((funcMat A πU πV (litFn i true)).rank + (funcMat A πU πV (litFn i false)).rank) := by
  cases n with
  | zero =>
      have hA0 : A = 0 := by
        ext u v
        have hEq : πU u = πV v := funext fun i => Fin.elim0 i
        have hu := hU u
        have hv := hV v
        rw [hEq] at hu
        exact absurd (hu.symm.trans hv) (by decide)
      rw [hA0, Matrix.rank_zero]
      exact Nat.zero_le _
  | succ m =>
      have hsub : IsSubmodularMeasure (fun g => (funcMat A πU πV g).rank) :=
        razborov_matrix_rank_submodular A πU πV
      have hbar : (funcMat A πU πV f).rank + (funcMat A πU πV (notFn f)).rank +
          (funcMat A πU πV (constFalseFn (m + 1))).rank +
          (funcMat A πU πV (constTrueFn (m + 1))).rank ≤
          2 * ∑ i : Fin (m + 1),
            ((funcMat A πU πV (litFn i true)).rank + (funcMat A πU πV (litFn i false)).rank) :=
        razborov_submodular_linear_barrier (Nat.succ_pos m) hsub f
      rw [funcMat_eq_self A πU πV hU hV] at hbar
      omega

/-- **Razborov's 1990 Matrix-Rank `O(n)` Barrier (`razborov_1990_matrix_rank_barrier`):**
Over **every** field `F` (characteristic zero or prime characteristic), for **every** `n : Nat`,
**every** Boolean function `f : Assignment n → Bool`, **every** `U ⊆ f⁻¹(1)` and `V ⊆ f⁻¹(0)`,
and **every** matrix `A : Matrix U V F`:
`A.rank ≤ 4 * n * maxLitRank A πU πV`.
Thus Razborov's matrix-rank lower-bound method can never prove a super-linear (`ω(n)`) lower
bound on general non-monotone De Morgan formula size over any field. -/
theorem razborov_1990_matrix_rank_barrier {n : Nat} {U V F : Type*}
    [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n)
    {f : Assignment n → Bool} (hU : ∀ u, f (πU u) = true) (hV : ∀ v, f (πV v) = false) :
    A.rank ≤ 4 * n * maxLitRank A πU πV := by
  have hsub : IsSubmodularMeasure (fun g => (funcMat A πU πV g).rank) :=
    razborov_matrix_rank_submodular A πU πV
  have h := razborov_submodular_le_4n hsub
    (by simp [funcMat_constFalse, Matrix.rank_zero])
    (by simp [funcMat_constTrue, Matrix.rank_zero])
    (rank_funcMat_lit_le_maxLitRank A πU πV) f
  rwa [funcMat_eq_self A πU πV hU hV] at h

/-- Rational-ratio form of Razborov's 1990 `O(n)` barrier:
whenever `0 < maxLitRank A πU πV`, `(A.rank : ℚ) / (maxLitRank A πU πV : ℚ) ≤ 4 * n`. -/
theorem razborov_1990_matrix_rank_barrier_rat {n : Nat} {U V F : Type*}
    [Fintype U] [Fintype V] [Field F]
    (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n)
    {f : Assignment n → Bool} (hU : ∀ u, f (πU u) = true) (hV : ∀ v, f (πV v) = false)
    (hpos : 0 < maxLitRank A πU πV) :
    (A.rank : ℚ) / (maxLitRank A πU πV : ℚ) ≤ 4 * (n : ℚ) := by
  have hnat := razborov_1990_matrix_rank_barrier A πU πV hU hV
  have hq : (A.rank : ℚ) ≤ (4 * (n : ℚ)) * (maxLitRank A πU πV : ℚ) := by
    exact_mod_cast hnat
  have hqpos : (0 : ℚ) < (maxLitRank A πU πV : ℚ) := by exact_mod_cast hpos
  exact (div_le_iff₀ hqpos).mpr hq

/-! ## Section 3: Tightness of the `O(n)` Barrier on `parityFn n` Over Every Field `F` -/

/-- The all-false assignment on `n` bits. -/
def zeroAssign (n : Nat) : Assignment n := fun _ => false

/-- `parityFn n` evaluates to `false` on `zeroAssign n`. -/
theorem parityFn_zeroAssign (n : Nat) : parityFn n (zeroAssign n) = false := by
  unfold parityFn zeroAssign
  suffices h : ∀ (l : List (Fin n)), l.foldl (fun acc _ => xor acc false) false = false from
    h (List.finRange n)
  intro l
  induction l with
  | nil => rfl
  | cons _ ls ih => simp [ih]

/-- Cyclic successor `(i + k) mod n` in `Fin n`. -/
def cyclicShift {n : Nat} (i : Fin n) (k : Nat) : Fin n :=
  ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- Flipping coordinate `j` of an assignment `x`. -/
def flipBit {n : Nat} (x : Assignment n) (j : Fin n) : Assignment n :=
  Function.update x j (!(x j))

/-- `parityFn` flips on every `flipBit`. -/
theorem parityFn_flipBit {n : Nat} (x : Assignment n) (j : Fin n) :
    parityFn n (flipBit x j) = !(parityFn n x) :=
  parityFn_update_not x j

/-- Row assignments for the `2n`-witness tightness construction on `parityFn n` (`n ≥ 5`):
- `(i, false)` has single `1`-bit at `i + 1` (odd weight `1`);
- `(i, true)` has three `1`-bits at `{i, i + 1, i + 3}` (odd weight `3`). -/
def parityTight2U {n : Nat} (p : Fin n × Bool) : Assignment n :=
  match p.2 with
  | false => flipBit (zeroAssign n) (cyclicShift p.1 1)
  | true =>
      flipBit (flipBit (flipBit (zeroAssign n) (cyclicShift p.1 3)) (cyclicShift p.1 1)) p.1

/-- Column assignments for the `2n`-witness tightness construction on `parityFn n` (`n ≥ 5`):
- `(i, false)` has two `1`-bits at `{i, i + 1}` (even weight `2`);
- `(i, true)` has two `1`-bits at `{i + 1, i + 3}` (even weight `2`). -/
def parityTight2V {n : Nat} (p : Fin n × Bool) : Assignment n :=
  match p.2 with
  | false => flipBit (flipBit (zeroAssign n) (cyclicShift p.1 1)) p.1
  | true => flipBit (flipBit (zeroAssign n) (cyclicShift p.1 3)) (cyclicShift p.1 1)

/-- Helper: cyclic shifts by `0, 1, 3` are pairwise distinct when `n ≥ 5`. -/
private theorem cyclicShift_ne_013 {n : Nat} (hn : 5 ≤ n) (i : Fin n) :
    i ≠ cyclicShift i 1 ∧ i ≠ cyclicShift i 3 ∧ cyclicShift i 1 ≠ cyclicShift i 3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hv := congrArg Fin.val h
    simp only [cyclicShift] at hv
    have hi := i.isLt
    by_cases h1 : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have : (i.val + 1) % n = i.val + 1 - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · intro h
    have hv := congrArg Fin.val h
    simp only [cyclicShift] at hv
    have hi := i.isLt
    by_cases h3 : i.val + 3 < n
    · rw [Nat.mod_eq_of_lt h3] at hv; omega
    · have : (i.val + 3) % n = i.val + 3 - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · intro h
    have hv := congrArg Fin.val h
    simp only [cyclicShift] at hv
    have hi := i.isLt
    have h1 : (i.val + 1) % n = if i.val + 1 < n then i.val + 1 else i.val + 1 - n := by
      split_ifs with hc
      · exact Nat.mod_eq_of_lt hc
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h3 : (i.val + 3) % n = if i.val + 3 < n then i.val + 3 else i.val + 3 - n := by
      split_ifs with hc
      · exact Nat.mod_eq_of_lt hc
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1, h3] at hv
    split_ifs at hv <;> omega

/-- Every row witness `parityTight2U p` satisfies `parityFn n = true`. -/
theorem parityTight2U_eval {n : Nat} (p : Fin n × Bool) :
    parityFn n (parityTight2U p) = true := by
  rcases p with ⟨i, b⟩
  cases b <;> simp [parityTight2U, parityFn_flipBit, parityFn_zeroAssign]

/-- Every column witness `parityTight2V p` satisfies `parityFn n = false`. -/
theorem parityTight2V_eval {n : Nat} (p : Fin n × Bool) :
    parityFn n (parityTight2V p) = false := by
  rcases p with ⟨i, b⟩
  cases b <;> simp [parityTight2V, parityFn_flipBit, parityFn_zeroAssign]

/-- Coordinate evaluation of `parityTight2U` and `parityTight2V`: for every `p = (i, b)`,
`parityTight2U p` and `parityTight2V p` differ **strictly** at coordinate `i`, where
`litFn i b (parityTight2U p) = true` and `litFn i b (parityTight2V p) = false`. -/
theorem parityTight2_lit_iff {n : Nat} (hn : 5 ≤ n) (p : Fin n × Bool) (j : Fin n) (pos : Bool) :
    (litFn j pos (parityTight2U p) && !(litFn j pos (parityTight2V p))) =
      decide (p = (j, pos)) := by
  rcases p with ⟨i, b⟩
  have ⟨h01, h03, h13⟩ := cyclicShift_ne_013 hn i
  by_cases hji : j = i
  · subst hji
    have h10 : j ≠ cyclicShift j 1 := h01
    have h30 : j ≠ cyclicShift j 3 := h03
    cases b <;> cases pos <;>
      simp [parityTight2U, parityTight2V, litFn, flipBit, zeroAssign,
        Function.update_apply, h10, h30]
  · have hne : (i, b) ≠ (j, pos) := fun h => hji (congrArg Prod.fst h).symm
    have hneq_ij : j ≠ i := hji
    have hsame : parityTight2U (i, b) j = parityTight2V (i, b) j := by
      cases b <;> simp [parityTight2U, parityTight2V, flipBit, Function.update_apply, hneq_ij]
    simp only [litFn, hsame, decide_eq_false hne]
    cases pos <;> cases parityTight2V (i, b) j <;> rfl

/-- Injectivity of `parityTight2U` for `n ≥ 5` (distinct rows represent distinct `1`-inputs of
`parityFn n`). -/
theorem parityTight2U_injective {n : Nat} (hn : 5 ≤ n) :
    Function.Injective (parityTight2U (n := n)) := by
  intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  have hbit : ∀ x : Fin n, parityTight2U (i₁, b₁) x = parityTight2U (i₂, b₂) x :=
    congrFun h
  have ⟨h1_01, h1_03, h1_13⟩ := cyclicShift_ne_013 hn i₁
  have ⟨h2_01, h2_03, h2_13⟩ := cyclicShift_ne_013 hn i₂
  have heval_f : ∀ i x : Fin n, parityTight2U (i, false) x = decide (x = cyclicShift i 1) := by
    intro i x
    by_cases hx : x = cyclicShift i 1
    · subst hx; simp [parityTight2U, flipBit, zeroAssign]
    · simp [parityTight2U, flipBit, zeroAssign, hx]
  have heval_t : ∀ i x : Fin n,
      parityTight2U (i, true) x =
        (decide (x = i) || decide (x = cyclicShift i 1) || decide (x = cyclicShift i 3)) := by
    intro i x
    have ⟨ha, hb, hc⟩ := cyclicShift_ne_013 hn i
    by_cases hx0 : x = i
    · subst hx0; simp [parityTight2U, flipBit, zeroAssign, ha, hb]
    · by_cases hx1 : x = cyclicShift i 1
      · subst hx1; simp [parityTight2U, flipBit, zeroAssign, Ne.symm ha, hc]
      · by_cases hx3 : x = cyclicShift i 3
        · subst hx3; simp [parityTight2U, flipBit, zeroAssign, Ne.symm hb, Ne.symm hc]
        · simp [parityTight2U, flipBit, zeroAssign, hx0, hx1, hx3]
  have hshift1_inj : ∀ a b : Fin n, cyclicShift a 1 = cyclicShift b 1 → a = b := by
    intro a b heq
    have hv := congrArg Fin.val heq
    simp only [cyclicShift] at hv
    have ha := a.isLt; have hb := b.isLt
    have hma : (a.val + 1) % n = if a.val + 1 < n then a.val + 1 else a.val + 1 - n := by
      split_ifs with hc
      · exact Nat.mod_eq_of_lt hc
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hmb : (b.val + 1) % n = if b.val + 1 < n then b.val + 1 else b.val + 1 - n := by
      split_ifs with hc
      · exact Nat.mod_eq_of_lt hc
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hma, hmb] at hv
    exact Fin.ext (by split_ifs at hv <;> omega)
  cases b₁ <;> cases b₂
  · have h1 := hbit (cyclicShift i₁ 1)
    rw [heval_f, heval_f] at h1
    simp only [decide_true, true_eq_decide_iff] at h1
    exact Prod.ext (hshift1_inj i₁ i₂ h1) rfl
  · exfalso
    have h1 := hbit i₂
    have h2 := hbit (cyclicShift i₂ 1)
    rw [heval_f, heval_t] at h1 h2
    simp only [decide_true, Bool.true_or, Bool.or_true, decide_eq_true_eq] at h1 h2
    exact h2_01 (h1.trans h2.symm)
  · exfalso
    have h1 := hbit i₁
    have h2 := hbit (cyclicShift i₁ 1)
    rw [heval_t, heval_f] at h1 h2
    simp only [decide_true, Bool.true_or, Bool.or_true, true_eq_decide_iff] at h1 h2
    exact h1_01 (h1.trans h2.symm)
  · -- Both `true`: unique consecutive pair `(i, i+1)` inside `{i, i+1, i+3}` mod `n ≥ 5`.
    have hmem : ∀ x : Fin n,
        (x = i₁ ∨ x = cyclicShift i₁ 1 ∨ x = cyclicShift i₁ 3) ↔
        (x = i₂ ∨ x = cyclicShift i₂ 1 ∨ x = cyclicShift i₂ 3) := by
      intro x
      have hx := hbit x
      rw [heval_t, heval_t] at hx
      simpa [Bool.or_eq_true, or_assoc] using (show (decide (x = i₁) || decide (x = cyclicShift i₁ 1) ||
        decide (x = cyclicShift i₁ 3)) = true ↔
        (decide (x = i₂) || decide (x = cyclicShift i₂ 1) ||
        decide (x = cyclicShift i₂ 3)) = true by rw [hx])
    have h0_in := (hmem i₁).mp (Or.inl rfl)
    have h1_in := (hmem (cyclicShift i₁ 1)).mp (Or.inr (Or.inl rfl))
    have h3_in := (hmem (cyclicShift i₁ 3)).mp (Or.inr (Or.inr rfl))
    have hval_diff : ∀ a b : Fin n, ∀ d₁ d₂ : Nat, d₁ < 5 → d₂ < 5 →
        cyclicShift a d₁ = cyclicShift b d₂ →
        (a.val + d₁) % n = (b.val + d₂) % n := fun _ _ _ _ _ _ heq => congrArg Fin.val heq
    have hmod_eq : ∀ x d : Nat, x < n → d < n →
        (x + d) % n = if x + d < n then x + d else x + d - n := by
      intro x d hx hd
      split_ifs with hc
      · exact Nat.mod_eq_of_lt hc
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rcases h0_in with heq | heq | heq
    · exact Prod.ext heq rfl
    · exfalso
      -- `i₁ = i₂ + 1` implies `i₁ + 1 = i₂ + 2`, which cannot lie in `{i₂, i₂+1, i₂+3}` for `n ≥ 5`.
      have hv0 := congrArg Fin.val heq
      simp only [cyclicShift] at hv0
      have hi1 := i₁.isLt; have hi2 := i₂.isLt
      rcases h1_in with h1e | h1e | h1e <;>
        (have hv1 := congrArg Fin.val h1e; simp only [cyclicShift] at hv1
         rw [hmod_eq i₂.val 1 hi2 (by omega)] at hv0
         rw [hmod_eq i₁.val 1 hi1 (by omega)] at hv1
         try rw [hmod_eq i₂.val 1 hi2 (by omega)] at hv1
         try rw [hmod_eq i₂.val 3 hi2 (by omega)] at hv1
         split_ifs at hv0 hv1 <;> omega)
    · exfalso
      -- `i₁ = i₂ + 3` implies `i₁ + 1 = i₂ + 4`, which cannot lie in `{i₂, i₂+1, i₂+3}` for `n ≥ 5`.
      have hv0 := congrArg Fin.val heq
      simp only [cyclicShift] at hv0
      have hi1 := i₁.isLt; have hi2 := i₂.isLt
      rcases h1_in with h1e | h1e | h1e <;>
        (have hv1 := congrArg Fin.val h1e; simp only [cyclicShift] at hv1
         rw [hmod_eq i₂.val 3 hi2 (by omega)] at hv0
         rw [hmod_eq i₁.val 1 hi1 (by omega)] at hv1
         try rw [hmod_eq i₂.val 1 hi2 (by omega)] at hv1
         try rw [hmod_eq i₂.val 3 hi2 (by omega)] at hv1
         split_ifs at hv0 hv1 <;> omega)

/-- Injectivity of `parityTight2V` for `n ≥ 5` (distinct columns represent distinct `0`-inputs
of `parityFn n`). -/
theorem parityTight2V_injective {n : Nat} (hn : 5 ≤ n) :
    Function.Injective (parityTight2V (n := n)) := by
  intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  have hbit : ∀ x : Fin n, parityTight2V (i₁, b₁) x = parityTight2V (i₂, b₂) x :=
    congrFun h
  have heval_f : ∀ i x : Fin n,
      parityTight2V (i, false) x = (decide (x = i) || decide (x = cyclicShift i 1)) := by
    intro i x
    have ⟨h01, _, _⟩ := cyclicShift_ne_013 hn i
    by_cases hx0 : x = i
    · subst hx0; simp [parityTight2V, flipBit, zeroAssign, h01]
    · by_cases hx1 : x = cyclicShift i 1
      · subst hx1; simp [parityTight2V, flipBit, zeroAssign, Ne.symm h01]
      · simp [parityTight2V, flipBit, zeroAssign, hx0, hx1]
  have heval_t : ∀ i x : Fin n,
      parityTight2V (i, true) x =
        (decide (x = cyclicShift i 1) || decide (x = cyclicShift i 3)) := by
    intro i x
    have ⟨_, _, h13⟩ := cyclicShift_ne_013 hn i
    by_cases hx1 : x = cyclicShift i 1
    · subst hx1; simp [parityTight2V, flipBit, zeroAssign, h13]
    · by_cases hx3 : x = cyclicShift i 3
      · subst hx3; simp [parityTight2V, flipBit, zeroAssign, Ne.symm h13]
      · simp [parityTight2V, flipBit, zeroAssign, hx1, hx3]
  have hmod_eq : ∀ x d : Nat, x < n → d < n →
      (x + d) % n = if x + d < n then x + d else x + d - n := by
    intro x d hx hd
    split_ifs with hc
    · exact Nat.mod_eq_of_lt hc
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hi1 := i₁.isLt; have hi2 := i₂.isLt
  cases b₁ <;> cases b₂
  · have h0 := (hbit i₁).symm
    have h1 := (hbit (cyclicShift i₁ 1)).symm
    rw [heval_f, heval_f] at h0 h1
    simp only [decide_true, Bool.true_or, Bool.or_true, Bool.or_eq_true,
      decide_eq_true_eq] at h0 h1
    rcases h0 with h0e | h0e
    · exact Prod.ext h0e rfl
    · exfalso
      have hv0 := congrArg Fin.val h0e; simp only [cyclicShift] at hv0
      rw [hmod_eq i₂.val 1 hi2 (by omega)] at hv0
      rcases h1 with h1e | h1e <;>
        (have hv1 := congrArg Fin.val h1e; simp only [cyclicShift] at hv1
         rw [hmod_eq i₁.val 1 hi1 (by omega)] at hv1
         try rw [hmod_eq i₂.val 1 hi2 (by omega)] at hv1
         split_ifs at hv0 hv1 <;> omega)
  · exfalso
    have h0 := (hbit i₁).symm
    have h1 := (hbit (cyclicShift i₁ 1)).symm
    rw [heval_f, heval_t] at h0 h1
    simp only [decide_true, Bool.true_or, Bool.or_true, Bool.or_eq_true,
      decide_eq_true_eq] at h0 h1
    rcases h0 with h0e | h0e <;> rcases h1 with h1e | h1e <;>
      (have hv0 := congrArg Fin.val h0e; have hv1 := congrArg Fin.val h1e
       simp only [cyclicShift] at hv0 hv1
       rw [hmod_eq i₁.val 1 hi1 (by omega)] at hv1
       try rw [hmod_eq i₂.val 1 hi2 (by omega)] at hv0
       try rw [hmod_eq i₂.val 3 hi2 (by omega)] at hv0
       try rw [hmod_eq i₂.val 1 hi2 (by omega)] at hv1
       try rw [hmod_eq i₂.val 3 hi2 (by omega)] at hv1
       split_ifs at hv0 hv1 <;> omega)
  · exfalso
    have h0 := hbit i₂
    have h1 := hbit (cyclicShift i₂ 1)
    rw [heval_t, heval_f] at h0 h1
    simp only [decide_true, Bool.true_or, Bool.or_true, Bool.or_eq_true,
      decide_eq_true_eq] at h0 h1
    rcases h0 with h0e | h0e <;> rcases h1 with h1e | h1e <;>
      (have hv0 := congrArg Fin.val h0e; have hv1 := congrArg Fin.val h1e
       simp only [cyclicShift] at hv0 hv1
       rw [hmod_eq i₂.val 1 hi2 (by omega)] at hv1
       try rw [hmod_eq i₁.val 1 hi1 (by omega)] at hv0
       try rw [hmod_eq i₁.val 3 hi1 (by omega)] at hv0
       try rw [hmod_eq i₁.val 1 hi1 (by omega)] at hv1
       try rw [hmod_eq i₁.val 3 hi1 (by omega)] at hv1
       split_ifs at hv0 hv1 <;> omega)
  · have h1 := (hbit (cyclicShift i₁ 1)).symm
    have h3 := (hbit (cyclicShift i₁ 3)).symm
    rw [heval_t, heval_t] at h1 h3
    simp only [decide_true, Bool.true_or, Bool.or_true, Bool.or_eq_true,
      decide_eq_true_eq] at h1 h3
    rcases h1 with h1e | h1e
    · have hv1 := congrArg Fin.val h1e; simp only [cyclicShift] at hv1
      rw [hmod_eq i₁.val 1 hi1 (by omega), hmod_eq i₂.val 1 hi2 (by omega)] at hv1
      have heq : i₁.val = i₂.val := by split_ifs at hv1 <;> omega
      exact Prod.ext (Fin.ext heq) rfl
    · exfalso
      have hv1 := congrArg Fin.val h1e; simp only [cyclicShift] at hv1
      rw [hmod_eq i₁.val 1 hi1 (by omega), hmod_eq i₂.val 3 hi2 (by omega)] at hv1
      rcases h3 with h3e | h3e <;>
        (have hv3 := congrArg Fin.val h3e; simp only [cyclicShift] at hv3
         rw [hmod_eq i₁.val 3 hi1 (by omega)] at hv3
         try rw [hmod_eq i₂.val 1 hi2 (by omega)] at hv3
         try rw [hmod_eq i₂.val 3 hi2 (by omega)] at hv3
         split_ifs at hv1 hv3 <;> omega)

/-- **Exact `2n` Tightness of Razborov's Barrier on `parityFn n`
(`razborov_barrier_tight_parity_2n`):** Over **every** field `F` and for every `n ≥ 5`, the
explicit `2n × 2n` identity matrix on the injective witness sets `(parityTight2U, parityTight2V)`
for `parityFn n` achieves `A.rank = 2 * n` and `maxLitRank A = 1`, proving Razborov's `4 * n`
barrier is tight within a factor of `2`. -/
theorem razborov_barrier_tight_parity_2n (F : Type*) [Field F] {n : Nat} (hn : 5 ≤ n) :
    let A : Matrix (Fin n × Bool) (Fin n × Bool) F := 1
    Function.Injective (parityTight2U (n := n)) ∧
    Function.Injective (parityTight2V (n := n)) ∧
    (∀ p, parityFn n (parityTight2U p) = true) ∧
    (∀ p, parityFn n (parityTight2V p) = false) ∧
    A.rank = 2 * n ∧
    maxLitRank A parityTight2U parityTight2V = 1 := by
  classical
  dsimp only
  refine ⟨parityTight2U_injective hn, parityTight2V_injective hn,
    parityTight2U_eval, parityTight2V_eval, ?_, ?_⟩
  · rw [Matrix.rank_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]
  · have hlit_rank : ∀ (j : Fin n) (pos : Bool),
        (funcMat (1 : Matrix (Fin n × Bool) (Fin n × Bool) F)
          parityTight2U parityTight2V (litFn j pos)).rank = 1 := by
      intro j pos
      have hdiag :
          funcMat (1 : Matrix (Fin n × Bool) (Fin n × Bool) F)
            parityTight2U parityTight2V (litFn j pos) =
          Matrix.diagonal fun p : Fin n × Bool => if p = (j, pos) then (1 : F) else 0 := by
        ext p q
        simp only [funcMat, restrictMat, of_apply, Matrix.one_apply, Matrix.diagonal_apply]
        by_cases hpq : p = q
        · subst hpq
          rw [parityTight2_lit_iff hn p j pos]
          by_cases hp : p = (j, pos) <;> simp [hp]
        · simp [hpq]
      rw [hdiag, Matrix.rank_diagonal]
      have hcard : Fintype.card {p : Fin n × Bool // (if p = (j, pos) then (1 : F) else 0) ≠ 0} =
          1 := by
        refine Fintype.card_eq_one_iff.mpr ⟨⟨(j, pos), by simp⟩, fun ⟨p, hp⟩ => ?_⟩
        apply Subtype.ext
        by_contra hne
        simp [hne] at hp
      exact hcard
    apply le_antisymm
    · exact maxLitRank_le_of_forall _ _ _ fun j pos => (hlit_rank j pos).le
    · have h0 : Fin n := ⟨0, by omega⟩
      have hle := rank_funcMat_lit_le_maxLitRank
        (1 : Matrix (Fin n × Bool) (Fin n × Bool) F) parityTight2U parityTight2V h0 true
      rw [hlit_rank h0 true] at hle
      exact hle

/-! ## Section 4: Khrapchenko's `Ω(n²)` Lower Bound & Non-Submodularity Contrast -/

/-- Boolean predicate asserting that two `n`-bit assignments differ in exact Hamming distance `1`. -/
def hammingOne {n : Nat} (u v : Assignment n) : Bool :=
  decide ((Finset.univ.filter fun i : Fin n => u i ≠ v i).card = 1)

/-- Number of hypercube boundary edges between `U` and `V` (Hamming-1 pairs `(u, v) ∈ U × V`). -/
def khrapchenkoCount {n : Nat} (U V : Finset (Assignment n)) : Nat :=
  ((U ×ˢ V).filter fun p => hammingOne p.1 p.2 = true).card

/-- `hammingOne u v = true` iff `v = flipBit u i` for some unique coordinate `i : Fin n`. -/
theorem hammingOne_iff_exists_flipBit {n : Nat} (u v : Assignment n) :
    hammingOne u v = true ↔ ∃ i : Fin n, v = flipBit u i := by
  unfold hammingOne
  simp only [decide_eq_true_eq, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, funext fun j => ?_⟩
    have hmem : ∀ k : Fin n, u k ≠ v k ↔ k = i := by
      intro k
      have hk := Finset.ext_iff.mp hi k
      simpa using hk
    by_cases hji : j = i
    · subst hji
      have hne : u j ≠ v j := (hmem j).mpr rfl
      simp only [flipBit, Function.update_self]
      cases hu : u j <;> cases hv : v j <;> simp_all
    · have heq : u j = v j := Classical.byContradiction fun hne => hji ((hmem j).mp hne)
      simp [flipBit, Function.update_of_ne hji, heq]
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji
      simp [flipBit]
    · simp [flipBit, Function.update_of_ne hji, hji]

/-- Exact `Nat` Cauchy–Schwarz step used in Khrapchenko's induction:
if `h₁² ≤ L₁ * a₁ * b` and `h₂² ≤ L₂ * a₂ * b`, then
`(h₁ + h₂)² ≤ (L₁ + L₂) * (a₁ + a₂) * b`. -/
theorem khrapchenko_cauchy_step {h₁ h₂ L₁ L₂ a₁ a₂ b : Nat}
    (h1 : h₁ ^ 2 ≤ L₁ * a₁ * b) (h2 : h₂ ^ 2 ≤ L₂ * a₂ * b) :
    (h₁ + h₂) ^ 2 ≤ (L₁ + L₂) * (a₁ + a₂) * b := by
  by_cases hL1 : L₁ = 0
  · subst hL1
    have hh1 : h₁ = 0 := by nlinarith
    subst hh1
    simp only [Nat.zero_add]
    exact h2.trans (Nat.mul_le_mul_right b (Nat.mul_le_mul_left L₂ (Nat.le_add_left a₂ a₁)))
  · by_cases hL2 : L₂ = 0
    · subst hL2
      have hh2 : h₂ = 0 := by nlinarith
      subst hh2
      simp only [Nat.add_zero]
      exact h1.trans (Nat.mul_le_mul_right b (Nat.mul_le_mul_left L₁ (Nat.le_add_right a₁ a₂)))
    · have hL12 : 0 < L₁ * L₂ := Nat.mul_pos (Nat.pos_of_ne_zero hL1) (Nat.pos_of_ne_zero hL2)
      have hmul : L₁ * L₂ * (h₁ + h₂) ^ 2 ≤
          L₁ * L₂ * ((L₁ + L₂) * (a₁ + a₂) * b) := by
        have hstep1 : L₁ * L₂ * (h₁ + h₂) ^ 2 ≤
            (L₁ + L₂) * (L₂ * h₁ ^ 2 + L₁ * h₂ ^ 2) := by
          zify; nlinarith [sq_nonneg ((L₁ : Int) * h₂ - (L₂ : Int) * h₁)]
        have hstep2 : L₂ * h₁ ^ 2 + L₁ * h₂ ^ 2 ≤
            L₂ * (L₁ * a₁ * b) + L₁ * (L₂ * a₂ * b) :=
          Nat.add_le_add (Nat.mul_le_mul_left L₂ h1) (Nat.mul_le_mul_left L₁ h2)
        have hstep3 : (L₁ + L₂) * (L₂ * h₁ ^ 2 + L₁ * h₂ ^ 2) ≤
            (L₁ + L₂) * (L₂ * (L₁ * a₁ * b) + L₁ * (L₂ * a₂ * b)) :=
          Nat.mul_le_mul_left (L₁ + L₂) hstep2
        have hring : (L₁ + L₂) * (L₂ * (L₁ * a₁ * b) + L₁ * (L₂ * a₂ * b)) =
            L₁ * L₂ * ((L₁ + L₂) * (a₁ + a₂) * b) := by ring
        omega
      exact Nat.le_of_mul_le_mul_left hmul hL12

/-- On a single literal leaf, every `u ∈ U` has at most one Hamming-1 neighbor in `V` and every
`v ∈ V` has at most one Hamming-1 neighbor in `U`. -/
private theorem khrapchenko_lit_bound {n : Nat} (i : Fin n) (pos : Bool)
    (U V : Finset (Assignment n))
    (hU : ∀ u ∈ U, litFn i pos u = true) (hV : ∀ v ∈ V, litFn i pos v = false) :
    (khrapchenkoCount U V) ^ 2 ≤ U.card * V.card := by
  let E := (U ×ˢ V).filter fun p => hammingOne p.1 p.2 = true
  have hflip : ∀ p ∈ E, p.2 = flipBit p.1 i := by
    intro ⟨u, v⟩ hp
    simp only [E, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨huU, hvV⟩, h1⟩ := hp
    obtain ⟨j, rfl⟩ := (hammingOne_iff_exists_flipBit u v).mp h1
    have hji : j = i := by
      by_contra hne
      have hu := hU u huU
      have hv := hV (flipBit u j) hvV
      have heq : flipBit u j i = u i := Function.update_of_ne (Ne.symm hne) _ _
      simp only [litFn, heq] at hv
      exact absurd (hu.symm.trans hv) (by decide)
    subst hji; rfl
  have hleU : E.card ≤ U.card := by
    have hinj : Set.InjOn Prod.fst (E : Set (Assignment n × Assignment n)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hf1 := hflip p₁ hp₁
      have hf2 := hflip p₂ hp₂
      exact Prod.ext heq (by rw [hf1, hf2, heq])
    calc E.card = (E.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ U.card := Finset.card_le_card fun u hu => by
          obtain ⟨⟨u', v'⟩, hp, rfl⟩ := Finset.mem_image.mp hu
          exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hleV : E.card ≤ V.card := by
    have hinj : Set.InjOn Prod.snd (E : Set (Assignment n × Assignment n)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hf1 := hflip p₁ hp₁
      have hf2 := hflip p₂ hp₂
      have hfst : p₁.1 = p₂.1 := by
        have h1 : flipBit (flipBit p₁.1 i) i = p₁.1 := by
          ext k; by_cases hk : k = i <;> simp [flipBit, hk]
        have h2 : flipBit (flipBit p₂.1 i) i = p₂.1 := by
          ext k; by_cases hk : k = i <;> simp [flipBit, hk]
        rw [← h1, ← h2, ← hf1, ← hf2, heq]
      exact Prod.ext hfst heq
    calc E.card = (E.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ V.card := Finset.card_le_card fun v hv => by
          obtain ⟨⟨u', v'⟩, hp, rfl⟩ := Finset.mem_image.mp hv
          exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  change E.card ^ 2 ≤ U.card * V.card
  rw [sq]
  exact Nat.mul_le_mul hleU hleV

/-- **Khrapchenko's Formula Lower Bound (`khrapchenko_formula_lb`):** For every
`φ : DeMorganFormula n` and any subsets `U ⊆ φ⁻¹(1)` and `V ⊆ φ⁻¹(0)`:
`(khrapchenkoCount U V)² ≤ φ.leafSize * U.card * V.card`. -/
theorem khrapchenko_formula_lb {n : Nat} (φ : DeMorganFormula n)
    (U V : Finset (Assignment n))
    (hU : ∀ u ∈ U, φ.eval u = true) (hV : ∀ v ∈ V, φ.eval v = false) :
    (khrapchenkoCount U V) ^ 2 ≤ φ.leafSize * U.card * V.card := by
  induction φ generalizing U V with
  | const b =>
      cases b
      · have hU0 : U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu =>
          Bool.false_ne_true (hU u hu)
        subst hU0; simp [khrapchenkoCount]
      · have hV0 : V = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
          False.elim (Bool.noConfusion (hV v hv))
        subst hV0; simp [khrapchenkoCount]
  | literal i pos =>
      simpa [DeMorganFormula.leafSize, Nat.one_mul] using
        khrapchenko_lit_bound i pos U V hU hV
  | or l r ihl ihr =>
      let U₁ := U.filter fun u => l.eval u = true
      let U₂ := U.filter fun u => l.eval u = false
      have hdisj : Disjoint U₁ U₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
        absurd (h1.symm.trans h2) (by decide)
      have hunion : U₁ ∪ U₂ = U := by
        ext u; simp only [U₁, U₂, Finset.mem_union, Finset.mem_filter]
        cases l.eval u <;> simp
      have hcardU : U.card = U₁.card + U₂.card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hU₁ : ∀ u ∈ U₁, l.eval u = true := fun u hu => (Finset.mem_filter.mp hu).2
      have hV₁ : ∀ v ∈ V, l.eval v = false := fun v hv =>
        (Bool.or_eq_false_iff.mp (hV v hv)).1
      have hU₂ : ∀ u ∈ U₂, r.eval u = true := by
        intro u hu
        have ⟨huU, hlf⟩ := Finset.mem_filter.mp hu
        have hor := hU u huU
        simp only [DeMorganFormula.eval, hlf, Bool.false_or] at hor
        exact hor
      have hV₂ : ∀ v ∈ V, r.eval v = false := fun v hv =>
        (Bool.or_eq_false_iff.mp (hV v hv)).2
      have h1 := ihl U₁ V hU₁ hV₁
      have h2 := ihr U₂ V hU₂ hV₂
      have hcount : khrapchenkoCount U V = khrapchenkoCount U₁ V + khrapchenkoCount U₂ V := by
        unfold khrapchenkoCount
        have heq : (U ×ˢ V).filter (fun p => hammingOne p.1 p.2 = true) =
            ((U₁ ×ˢ V).filter fun p => hammingOne p.1 p.2 = true) ∪
            ((U₂ ×ˢ V).filter fun p => hammingOne p.1 p.2 = true) := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, U₁, U₂]
          cases l.eval u <;> tauto
        have hd : Disjoint
            ((U₁ ×ˢ V).filter fun p => hammingOne p.1 p.2 = true)
            ((U₂ ×ˢ V).filter fun p => hammingOne p.1 p.2 = true) :=
          Finset.disjoint_left.mpr fun ⟨u, _⟩ h1m h2m =>
            Finset.disjoint_left.mp hdisj
              (Finset.mem_product.mp (Finset.mem_filter.mp h1m).1).1
              (Finset.mem_product.mp (Finset.mem_filter.mp h2m).1).1
        rw [heq, Finset.card_union_of_disjoint hd]
      rw [hcount, DeMorganFormula.leafSize, hcardU]
      exact khrapchenko_cauchy_step h1 h2
  | and l r ihl ihr =>
      let V₁ := V.filter fun v => l.eval v = false
      let V₂ := V.filter fun v => l.eval v = true
      have hdisj : Disjoint V₁ V₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
        Bool.false_ne_true (h1.symm.trans h2)
      have hunion : V₁ ∪ V₂ = V := by
        ext v; simp only [V₁, V₂, Finset.mem_union, Finset.mem_filter]
        cases l.eval v <;> simp
      have hcardV : V.card = V₁.card + V₂.card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hU₁ : ∀ u ∈ U, l.eval u = true := fun u hu =>
        (Bool.and_eq_true_iff.mp (hU u hu)).1
      have hV₁ : ∀ v ∈ V₁, l.eval v = false := fun v hv => (Finset.mem_filter.mp hv).2
      have hU₂ : ∀ u ∈ U, r.eval u = true := fun u hu =>
        (Bool.and_eq_true_iff.mp (hU u hu)).2
      have hV₂ : ∀ v ∈ V₂, r.eval v = false := by
        intro v hv
        have ⟨hvV, hlt⟩ := Finset.mem_filter.mp hv
        have hand := hV v hvV
        simp only [DeMorganFormula.eval, hlt, Bool.true_and] at hand
        exact hand
      have h1 := ihl U V₁ hU₁ hV₁
      have h2 := ihr U V₂ hU₂ hV₂
      have hcount : khrapchenkoCount U V = khrapchenkoCount U V₁ + khrapchenkoCount U V₂ := by
        unfold khrapchenkoCount
        have heq : (U ×ˢ V).filter (fun p => hammingOne p.1 p.2 = true) =
            ((U ×ˢ V₁).filter fun p => hammingOne p.1 p.2 = true) ∪
            ((U ×ˢ V₂).filter fun p => hammingOne p.1 p.2 = true) := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, V₁, V₂]
          cases l.eval v <;> tauto
        have hd : Disjoint
            ((U ×ˢ V₁).filter fun p => hammingOne p.1 p.2 = true)
            ((U ×ˢ V₂).filter fun p => hammingOne p.1 p.2 = true) :=
          Finset.disjoint_left.mpr fun ⟨_, v⟩ h1m h2m =>
            Finset.disjoint_left.mp hdisj
              (Finset.mem_product.mp (Finset.mem_filter.mp h1m).1).2
              (Finset.mem_product.mp (Finset.mem_filter.mp h2m).1).2
        rw [heq, Finset.card_union_of_disjoint hd]
      rw [hcount, DeMorganFormula.leafSize, hcardV]
      have h1' : (khrapchenkoCount U V₁) ^ 2 ≤ l.leafSize * V₁.card * U.card := by
        simpa [Nat.mul_right_comm] using h1
      have h2' : (khrapchenkoCount U V₂) ^ 2 ≤ r.leafSize * V₂.card * U.card := by
        simpa [Nat.mul_right_comm] using h2
      have hcs := khrapchenko_cauchy_step h1' h2'
      simpa [Nat.mul_right_comm] using hcs

/-- The `1`-set `f⁻¹(1)` of a Boolean function `f : Assignment n → Bool`. -/
def trueSet {n : Nat} (f : Assignment n → Bool) : Finset (Assignment n) :=
  Finset.univ.filter fun x => f x = true

/-- The `0`-set `f⁻¹(0)` of a Boolean function `f : Assignment n → Bool`. -/
def falseSet {n : Nat} (f : Assignment n → Bool) : Finset (Assignment n) :=
  Finset.univ.filter fun x => f x = false

/-- Exact `Nat`-valued Khrapchenko complexity measure `⌊|H(U, V)|² / (|U| · |V|)⌋` on
`Assignment n → Bool`. -/
def khrapchenkoMeasure {n : Nat} (f : Assignment n → Bool) : Nat :=
  let U := trueSet f
  let V := falseSet f
  (khrapchenkoCount U V) ^ 2 / (U.card * V.card)

/-- Exact size of `trueSet (parityFn n)` and `falseSet (parityFn n)` for `n ≥ 1`. -/
theorem parityFn_true_false_card {n : Nat} (hn : 1 ≤ n) :
    (trueSet (parityFn n)).card = 2 ^ (n - 1) ∧
    (falseSet (parityFn n)).card = 2 ^ (n - 1) := by
  let j0 : Fin n := ⟨0, hn⟩
  have hbij : (trueSet (parityFn n)).card = (falseSet (parityFn n)).card := by
    refine Finset.card_bij (fun x _ => flipBit x j0) ?_ ?_ ?_
    · intro x hx
      simp only [trueSet, falseSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [parityFn_flipBit, hx]; rfl
    · intro x₁ _ x₂ _ h
      have h1 : flipBit (flipBit x₁ j0) j0 = x₁ := by
        ext k; by_cases hk : k = j0 <;> simp [flipBit, hk]
      have h2 : flipBit (flipBit x₂ j0) j0 = x₂ := by
        ext k; by_cases hk : k = j0 <;> simp [flipBit, hk]
      rw [← h1, ← h2, h]
    · intro y hy
      refine ⟨flipBit y j0, ?_, ?_⟩
      · simp only [trueSet, falseSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [parityFn_flipBit, hy]; rfl
      · ext k; by_cases hk : k = j0 <;> simp [flipBit, hk]
  have htot : (trueSet (parityFn n)).card + (falseSet (parityFn n)).card = 2 ^ n := by
    have hunion : trueSet (parityFn n) ∪ falseSet (parityFn n) = Finset.univ := by
      ext x; simp only [trueSet, falseSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]; cases parityFn n x <;> simp
    have hdisj : Disjoint (trueSet (parityFn n)) (falseSet (parityFn n)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => absurd (h1.symm.trans h2) (by decide)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    simp [Assignment]
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.pow_succ, Nat.mul_two]
  omega

/-- Exact hypercube boundary count for `parityFn n`: `khrapchenkoCount U V = n * 2^(n - 1)`. -/
theorem khrapchenkoCount_parity {n : Nat} (hn : 1 ≤ n) :
    khrapchenkoCount (trueSet (parityFn n)) (falseSet (parityFn n)) = n * 2 ^ (n - 1) := by
  let U := trueSet (parityFn n)
  let V := falseSet (parityFn n)
  let E := (U ×ˢ V).filter fun p => hammingOne p.1 p.2 = true
  have hbij : E.card = (U ×ˢ (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij
      (fun p hp => (p.1, Classical.choose ((hammingOne_iff_exists_flipBit p.1 p.2).mp
        (Finset.mem_filter.mp hp).2))) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, and_true]
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
      have hu : u₁ = u₂ := congrArg Prod.fst heq
      set j₁ := Classical.choose ((hammingOne_iff_exists_flipBit u₁ v₁).mp
        (Finset.mem_filter.mp hp₁).2)
      set j₂ := Classical.choose ((hammingOne_iff_exists_flipBit u₂ v₂).mp
        (Finset.mem_filter.mp hp₂).2)
      have hi : j₁ = j₂ := congrArg Prod.snd heq
      have hv1 : v₁ = flipBit u₁ j₁ := Classical.choose_spec
        ((hammingOne_iff_exists_flipBit u₁ v₁).mp (Finset.mem_filter.mp hp₁).2)
      have hv2 : v₂ = flipBit u₂ j₂ := Classical.choose_spec
        ((hammingOne_iff_exists_flipBit u₂ v₂).mp (Finset.mem_filter.mp hp₂).2)
      refine Prod.ext hu ?_
      rw [hv1, hv2, hu, hi]
    · intro ⟨u, i⟩ hmem
      have huU : u ∈ U := (Finset.mem_product.mp hmem).1
      have hvV : flipBit u i ∈ V := by
        simp only [U, V, trueSet, falseSet, Finset.mem_filter, Finset.mem_univ, true_and] at huU ⊢
        rw [parityFn_flipBit, huU]; rfl
      have h1 : hammingOne u (flipBit u i) = true :=
        (hammingOne_iff_exists_flipBit u (flipBit u i)).mpr ⟨i, rfl⟩
      refine ⟨(u, flipBit u i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huU, hvV⟩, h1⟩, ?_⟩
      refine Prod.ext rfl ?_
      dsimp only
      set j := Classical.choose ((hammingOne_iff_exists_flipBit u (flipBit u i)).mp h1)
      have hj : flipBit u i = flipBit u j :=
        Classical.choose_spec ((hammingOne_iff_exists_flipBit u (flipBit u i)).mp h1)
      by_contra hne
      have hval := congrFun hj i
      simp only [flipBit, Function.update_self, Function.update_of_ne (Ne.symm hne)] at hval
      cases u i <;> simp at hval
  change E.card = n * 2 ^ (n - 1)
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    (parityFn_true_false_card hn).1, Nat.mul_comm]

/-- **Khrapchenko's Quadratic Lower Bound for Parity (`khrapchenko_parity_quad_lb`):**
Every `DeMorganFormula n` computing `parityFn n` has at least `n²` literal leaves. -/
theorem khrapchenko_parity_quad_lb {n : Nat} (φ : DeMorganFormula n)
    (hφ : ComputesDeMorgan φ (parityFn n)) :
    n ^ 2 ≤ φ.leafSize := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ m =>
      have hn : 1 ≤ m + 1 := Nat.succ_pos m
      have hlb := khrapchenko_formula_lb φ
        (trueSet (parityFn (m + 1))) (falseSet (parityFn (m + 1)))
        (fun u hu => (hφ u).trans (Finset.mem_filter.mp hu).2)
        (fun v hv => (hφ v).trans (Finset.mem_filter.mp hv).2)
      rw [khrapchenkoCount_parity hn, (parityFn_true_false_card hn).1,
        (parityFn_true_false_card hn).2] at hlb
      have hpos : 0 < 2 ^ m * 2 ^ m := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      have hmul : (m + 1) ^ 2 * (2 ^ m * 2 ^ m) ≤ φ.leafSize * (2 ^ m * 2 ^ m) := by
        calc (m + 1) ^ 2 * (2 ^ m * 2 ^ m)
            = ((m + 1) * 2 ^ m) ^ 2 := by ring
          _ ≤ φ.leafSize * 2 ^ m * 2 ^ m := by simpa using hlb
          _ = φ.leafSize * (2 ^ m * 2 ^ m) := by ring
      exact Nat.le_of_mul_le_mul_right hmul hpos

/-- Exact value of `khrapchenkoMeasure (parityFn n) = n²` for every `n ≥ 1`. -/
theorem khrapchenkoMeasure_parity {n : Nat} (hn : 1 ≤ n) :
    khrapchenkoMeasure (parityFn n) = n ^ 2 := by
  dsimp only [khrapchenkoMeasure]
  rw [khrapchenkoCount_parity hn, (parityFn_true_false_card hn).1,
    (parityFn_true_false_card hn).2]
  have hpos : 0 < 2 ^ (n - 1) * 2 ^ (n - 1) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hrew : (n * 2 ^ (n - 1)) ^ 2 = n ^ 2 * (2 ^ (n - 1) * 2 ^ (n - 1)) := by ring
  rw [hrew, Nat.mul_div_cancel _ hpos]

/-- `khrapchenkoMeasure` vanishes on constant `false`. -/
@[simp] theorem khrapchenkoMeasure_constFalse (n : Nat) :
    khrapchenkoMeasure (constFalseFn n) = 0 := by
  have hU : trueSet (constFalseFn n) = ∅ := by
    ext x; simp [trueSet, constFalseFn]
  simp [khrapchenkoMeasure, hU]

/-- `khrapchenkoMeasure` vanishes on constant `true`. -/
@[simp] theorem khrapchenkoMeasure_constTrue (n : Nat) :
    khrapchenkoMeasure (constTrueFn n) = 0 := by
  have hV : falseSet (constTrueFn n) = ∅ := by
    ext x; simp [falseSet, constTrueFn]
  simp [khrapchenkoMeasure, hV]

/-- `khrapchenkoMeasure` is at most `1` on every literal `litFn i pos`. -/
theorem khrapchenkoMeasure_lit_le_one {n : Nat} (i : Fin n) (pos : Bool) :
    khrapchenkoMeasure (litFn i pos) ≤ 1 := by
  unfold khrapchenkoMeasure
  have h := khrapchenko_lit_bound i pos (trueSet (litFn i pos)) (falseSet (litFn i pos))
    (fun u hu => (Finset.mem_filter.mp hu).2) (fun v hv => (Finset.mem_filter.mp hv).2)
  exact Nat.div_le_of_le_mul (by simpa [Nat.one_mul] using h)

/-- **Khrapchenko Escapes Razborov's Barrier by Failing Submodularity
(`khrapchenko_not_submodular`):** For every `n ≥ 5`, `khrapchenkoMeasure` is **not** a
submodular complexity measure (proved directly by contrasting `khrapchenkoMeasure (parityFn n) = n²`
against `razborov_submodular_le_4n`, which caps every submodular measure at `4 * n`). -/
theorem khrapchenko_not_submodular {n : Nat} (hn : 5 ≤ n) :
    ¬IsSubmodularMeasure (khrapchenkoMeasure (n := n)) := by
  intro hsub
  have hbar := razborov_submodular_le_4n hsub
    (khrapchenkoMeasure_constFalse n)
    (khrapchenkoMeasure_constTrue n)
    khrapchenkoMeasure_lit_le_one
    (parityFn n)
  rw [khrapchenkoMeasure_parity (by omega)] at hbar
  nlinarith

end PNP.RazborovLinearBarrierTheorem
