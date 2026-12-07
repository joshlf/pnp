/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
5. **Concrete `SC²` Machine Model & Compiler Combinators (`SCMachine`, `InSC2`, `SCBlock`):**
   - Defines `SCInstr`, `SCState`, `SCMachine`, `InSC2`, `SCBlock`, `SCFits`, `SCReachesBounded`, and
     verified combinators (`whileLt`, `whileStk`, `forRange`, `dispatchFrom`, primitive atoms).
-/
import PNP.VLAndVNLMachineCore
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Matrix `L₁` Operator Norm and Nisan (1994) Matrix-Squaring Error Telescoping

This module builds the finite rational stochastic-matrix foundation for Noam Nisan's *RL ⊆ SC*
(*Comput. Complex.* 4(1):1–11, 1994; *STOC* 1992, pp. 619–623) derandomization:

1. **`L₁` Row-Sum Operator Norm (`rowL1Norm`):**
   - Defines `QMat N := Matrix (Fin N) (Fin N) ℚ`, row `L₁` mass `rowAbsSum`, and the induced
     `∞`-operator norm `rowL1Norm A := max_u ∑_v |A u v|`.
   - Proves nonnegativity, triangle inequality, absolute entry/subset bounds, submultiplicativity
     `rowL1Norm_mul_le`, and the commutator squaring bound
     `rowL1Norm_sq_diff_le : ‖A² - B²‖_∞ ≤ (‖A‖_∞ + ‖B‖_∞) · ‖A - B‖_∞`.
2. **Stochastic Matrices (`StochMat N`) & Iterative Squaring Telescope:**
   - Formalizes row-stochastic matrices (`nonneg`, `row_sum = 1`), proves closure under identity,
     multiplication, and powers (`stochMat_one`, `stochMat_mul`, `stochMat_pow`), and proves
     `stochMat_rowL1Norm_eq_one` (`‖M‖_∞ = 1` for `0 < N`).
   - Proves `nisan_matrix_squaring_telescope`: if `M 0 = M₀` and `‖M (i + 1) - (M i)²‖_∞ ≤ δ` for
     every `i < k`, then `‖M k - M₀^(2^k)‖_∞ ≤ (2^k - 1) · δ` (only a `2^k = T` factor loss across
     `k` recursive squaring levels).
3. **Markov Walk & Coin-Padding Equivalence:**
   - Connects any finite deterministic coin-driven transition function `step : Fin N → Fin D → Fin N`
     to its stochastic transition matrix `transMat step`, proving exact agreement between
     `(transMat step)^t` and `t`-step random-walk acceptance probabilities
     (`transMat_pow_eq_walkProb`), coin-padding invariance (`transMat_padStep1_eq`), and
     halting-absorbing time padding (`walkProb_absorbing_eq`).
4. **Concrete Randomized Logspace Machines (`RLMachine`, `InRL`, `InBPL`):**
   - Defines `RLInstr`, `RLMachine`, `InRL`, and `InBPL`, proving `inL_subset_inRL`,
     `inRL_subset_inNL`, and the 2-pass clocked amplification `inRL_subset_inBPL`.
-/

set_option autoImplicit false

namespace PNP.NisanRLInSC

/-! ## Section 1: Finite Rational Matrices and `L₁` Row-Sum Operator Norm -/

/-- Finite `N × N` matrix over `ℚ`. -/
abbrev QMat (N : Nat) : Type := Matrix (Fin N) (Fin N) ℚ

/-- Row-wise `L₁` absolute mass `∑ v, |A u v|` of row `u` in `A : QMat N`. -/
def rowAbsSum {N : Nat} (A : QMat N) (u : Fin N) : ℚ :=
  ∑ v : Fin N, |A u v|

/-- Maximum over a list of rationals starting from initial accumulator `init`. -/
private def listMaxRat (init : ℚ) (xs : List ℚ) : ℚ :=
  xs.foldl max init

private theorem le_listMaxRat (init : ℚ) (xs : List ℚ) : init ≤ listMaxRat init xs := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons x rest ih =>
      exact le_trans (le_max_left init x) (ih (max init x))

private theorem mem_le_listMaxRat (init : ℚ) (xs : List ℚ) {a : ℚ} (ha : a ∈ xs) :
    a ≤ listMaxRat init xs := by
  induction xs generalizing init with
  | nil => cases ha
  | cons x rest ih =>
      rcases List.mem_cons.mp ha with rfl | hrest
      · exact le_trans (le_max_right init a) (le_listMaxRat (max init a) rest)
      · exact ih (max init x) hrest

private theorem listMaxRat_le_iff (init : ℚ) (xs : List ℚ) (c : ℚ) :
    listMaxRat init xs ≤ c ↔ init ≤ c ∧ ∀ a ∈ xs, a ≤ c := by
  induction xs generalizing init with
  | nil => simp [listMaxRat]
  | cons x rest ih =>
      dsimp only [listMaxRat, List.foldl_cons]
      change listMaxRat (max init x) rest ≤ c ↔ _
      rw [ih (max init x), max_le_iff]
      constructor
      · rintro ⟨⟨hi, hx⟩, hall⟩
        refine ⟨hi, fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with rfl | hr
        · exact hx
        · exact hall a hr
      · rintro ⟨hi, hall⟩
        exact ⟨⟨hi, hall x List.mem_cons_self⟩, fun a ha => hall a (List.mem_cons_of_mem x ha)⟩

/-- Induced `L₁ → L₁` (equivalently `L_∞` row-sum) operator norm `max_u ∑_v |A u v|` on `QMat N`
(defined as `0` when `N = 0`). -/
def rowL1Norm {N : Nat} (A : QMat N) : ℚ :=
  listMaxRat 0 ((List.finRange N).map (rowAbsSum A))

/-- `rowAbsSum A u` is always nonnegative. -/
theorem rowAbsSum_nonneg {N : Nat} (A : QMat N) (u : Fin N) : 0 ≤ rowAbsSum A u :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- `rowL1Norm A` is always nonnegative. -/
theorem rowL1Norm_nonneg {N : Nat} (A : QMat N) : 0 ≤ rowL1Norm A :=
  le_listMaxRat 0 _

/-- Every row's `L₁` mass is bounded by `rowL1Norm A`. -/
theorem rowAbsSum_le_rowL1Norm {N : Nat} (A : QMat N) (u : Fin N) :
    rowAbsSum A u ≤ rowL1Norm A :=
  mem_le_listMaxRat 0 _ (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)

/-- Characterization `rowL1Norm A ≤ c ↔ 0 ≤ c ∧ ∀ u, rowAbsSum A u ≤ c`. -/
theorem rowL1Norm_le_iff {N : Nat} (A : QMat N) (c : ℚ) :
    rowL1Norm A ≤ c ↔ 0 ≤ c ∧ ∀ u : Fin N, rowAbsSum A u ≤ c := by
  unfold rowL1Norm
  rw [listMaxRat_le_iff]
  constructor
  · rintro ⟨hc, hall⟩
    exact ⟨hc, fun u => hall _ (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)⟩
  · rintro ⟨hc, hall⟩
    refine ⟨hc, fun a ha => ?_⟩
    rcases List.mem_map.mp ha with ⟨u, _, rfl⟩
    exact hall u

/-- `rowL1Norm 0 = 0`. -/
@[simp] theorem rowL1Norm_zero (N : Nat) : rowL1Norm (0 : QMat N) = 0 := by
  apply le_antisymm _ (rowL1Norm_nonneg _)
  rw [rowL1Norm_le_iff]
  exact ⟨le_rfl, fun u => by simp [rowAbsSum]⟩

/-- Negation invariance `rowL1Norm (-A) = rowL1Norm A`. -/
@[simp] theorem rowL1Norm_neg {N : Nat} (A : QMat N) : rowL1Norm (-A) = rowL1Norm A := by
  have hrow : ∀ u, rowAbsSum (-A) u = rowAbsSum A u := fun u => by
    simp [rowAbsSum, abs_neg]
  unfold rowL1Norm
  congr 1
  exact List.map_congr_left fun u _ => hrow u

/-- Triangle inequality for `rowL1Norm`. -/
theorem rowL1Norm_add_le {N : Nat} (A B : QMat N) :
    rowL1Norm (A + B) ≤ rowL1Norm A + rowL1Norm B := by
  rw [rowL1Norm_le_iff]
  refine ⟨add_nonneg (rowL1Norm_nonneg A) (rowL1Norm_nonneg B), fun u => ?_⟩
  calc rowAbsSum (A + B) u
      = ∑ v : Fin N, |A u v + B u v| := rfl
    _ ≤ ∑ v : Fin N, (|A u v| + |B u v|) := Finset.sum_le_sum fun v _ => abs_add_le _ _
    _ = rowAbsSum A u + rowAbsSum B u := Finset.sum_add_distrib
    _ ≤ rowL1Norm A + rowL1Norm B :=
        add_le_add (rowAbsSum_le_rowL1Norm A u) (rowAbsSum_le_rowL1Norm B u)

/-- Difference triangle inequality for `rowL1Norm`. -/
theorem rowL1Norm_sub_le {N : Nat} (A B C : QMat N) :
    rowL1Norm (A - C) ≤ rowL1Norm (A - B) + rowL1Norm (B - C) := by
  have heq : A - C = (A - B) + (B - C) := by abel
  rw [heq]
  exact rowL1Norm_add_le (A - B) (B - C)

/-- Symmetry `rowL1Norm (A - B) = rowL1Norm (B - A)`. -/
theorem rowL1Norm_sub_comm {N : Nat} (A B : QMat N) :
    rowL1Norm (A - B) = rowL1Norm (B - A) := by
  rw [← rowL1Norm_neg (B - A), neg_sub]

/-- Every matrix entry satisfies `|A u v| ≤ rowL1Norm A`. -/
theorem abs_entry_le_rowL1Norm {N : Nat} (A : QMat N) (u v : Fin N) :
    |A u v| ≤ rowL1Norm A := by
  have hsingle : |A u v| ≤ rowAbsSum A u :=
    Finset.single_le_sum (fun w _ => abs_nonneg (A u w)) (Finset.mem_univ v)
  exact le_trans hsingle (rowAbsSum_le_rowL1Norm A u)

/-- Any row subset sum difference is bounded by `rowL1Norm (A - B)`. -/
theorem abs_sum_subset_le_rowL1Norm {N : Nat} (A : QMat N) (S : Finset (Fin N)) (u : Fin N) :
    |∑ v ∈ S, A u v| ≤ rowL1Norm A := by
  calc |∑ v ∈ S, A u v|
      ≤ ∑ v ∈ S, |A u v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ (Finset.univ : Finset (Fin N)), |A u v| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => abs_nonneg _
    _ = rowAbsSum A u := rfl
    _ ≤ rowL1Norm A := rowAbsSum_le_rowL1Norm A u

/-- Entrywise bound `|A u v| ≤ c / N` implies `rowL1Norm A ≤ c`. -/
theorem rowL1Norm_le_of_entry_le {N : Nat} (hN : 0 < N) {A : QMat N} {c : ℚ} (hc : 0 ≤ c)
    (h : ∀ u v : Fin N, |A u v| ≤ c / (N : ℚ)) :
    rowL1Norm A ≤ c := by
  rw [rowL1Norm_le_iff]
  refine ⟨hc, fun u => ?_⟩
  have hsum : rowAbsSum A u ≤ ∑ _v : Fin N, (c / (N : ℚ)) :=
    Finset.sum_le_sum fun v _ => h u v
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  calc rowAbsSum A u
      ≤ ∑ _v : Fin N, (c / (N : ℚ)) := hsum
    _ = (N : ℚ) * (c / (N : ℚ)) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = c := mul_div_cancel₀ c hN0

/-- Submultiplicativity of the `L₁` row-sum operator norm: `‖A * B‖_∞ ≤ ‖A‖_∞ · ‖B‖_∞`. -/
theorem rowL1Norm_mul_le {N : Nat} (A B : QMat N) :
    rowL1Norm (A * B) ≤ rowL1Norm A * rowL1Norm B := by
  rw [rowL1Norm_le_iff]
  refine ⟨mul_nonneg (rowL1Norm_nonneg A) (rowL1Norm_nonneg B), fun u => ?_⟩
  calc rowAbsSum (A * B) u
      = ∑ w : Fin N, |∑ v : Fin N, A u v * B v w| := by
          simp only [rowAbsSum, Matrix.mul_apply]
    _ ≤ ∑ w : Fin N, ∑ v : Fin N, |A u v * B v w| :=
          Finset.sum_le_sum fun w _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ v : Fin N, ∑ w : Fin N, |A u v| * |B v w| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => abs_mul _ _
    _ = ∑ v : Fin N, |A u v| * rowAbsSum B v := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.mul_sum]; rfl
    _ ≤ ∑ v : Fin N, |A u v| * rowL1Norm B :=
          Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (rowAbsSum_le_rowL1Norm B v) (abs_nonneg _)
    _ = rowAbsSum A u * rowL1Norm B := (Finset.sum_mul _ _ _).symm
    _ ≤ rowL1Norm A * rowL1Norm B :=
          mul_le_mul_of_nonneg_right (rowAbsSum_le_rowL1Norm A u) (rowL1Norm_nonneg B)

/-- Squaring perturbation inequality: `‖A² - B²‖_∞ ≤ (‖A‖_∞ + ‖B‖_∞) · ‖A - B‖_∞`. -/
theorem rowL1Norm_sq_diff_le {N : Nat} (A B : QMat N) :
    rowL1Norm (A * A - B * B) ≤ (rowL1Norm A + rowL1Norm B) * rowL1Norm (A - B) := by
  have heq : A * A - B * B = (A - B) * A + B * (A - B) := by
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [heq]
  calc rowL1Norm ((A - B) * A + B * (A - B))
      ≤ rowL1Norm ((A - B) * A) + rowL1Norm (B * (A - B)) := rowL1Norm_add_le _ _
    _ ≤ rowL1Norm (A - B) * rowL1Norm A + rowL1Norm B * rowL1Norm (A - B) :=
        add_le_add (rowL1Norm_mul_le (A - B) A) (rowL1Norm_mul_le B (A - B))
    _ = (rowL1Norm A + rowL1Norm B) * rowL1Norm (A - B) := by ring

/-! ## Section 2: Stochastic Transition Matrices and Iterative Squaring Telescope -/

/-- Row-stochastic `N × N` matrix over `ℚ`: nonnegative entries with every row summing to `1`. -/
structure StochMat (N : Nat) where
  -- Underlying `N × N` rational matrix.
  mat : QMat N
  -- Entrywise nonnegativity.
  nonneg : ∀ u v : Fin N, 0 ≤ mat u v
  -- Unit row-sum condition.
  row_sum : ∀ u : Fin N, ∑ v : Fin N, mat u v = 1

/-- Every entry of a stochastic matrix is at most `1`. -/
theorem StochMat.le_one {N : Nat} (M : StochMat N) (u v : Fin N) : M.mat u v ≤ 1 := by
  have hsingle : M.mat u v ≤ ∑ w : Fin N, M.mat u w :=
    Finset.single_le_sum (fun w _ => M.nonneg u w) (Finset.mem_univ v)
  linarith [M.row_sum u]

/-- Every row of a stochastic matrix has `rowAbsSum` equal to `1`. -/
theorem StochMat.rowAbsSum_eq_one {N : Nat} (M : StochMat N) (u : Fin N) :
    rowAbsSum M.mat u = 1 := by
  unfold rowAbsSum
  calc ∑ v : Fin N, |M.mat u v|
      = ∑ v : Fin N, M.mat u v :=
          Finset.sum_congr rfl fun v _ => abs_of_nonneg (M.nonneg u v)
    _ = 1 := M.row_sum u

/-- Every non-empty stochastic matrix has `L₁` row-sum norm equal to `1`. -/
theorem stochMat_rowL1Norm_eq_one {N : Nat} (hN : 0 < N) (M : StochMat N) :
    rowL1Norm M.mat = 1 := by
  apply le_antisymm
  · rw [rowL1Norm_le_iff]
    exact ⟨by norm_num, fun u => le_of_eq (M.rowAbsSum_eq_one u)⟩
  · have h := rowAbsSum_le_rowL1Norm M.mat ⟨0, hN⟩
    rwa [M.rowAbsSum_eq_one] at h

/-- For general `N` (including `N = 0`), `rowL1Norm M.mat ≤ 1` for every `M : StochMat N`. -/
theorem stochMat_rowL1Norm_le_one {N : Nat} (M : StochMat N) : rowL1Norm M.mat ≤ 1 := by
  rw [rowL1Norm_le_iff]
  exact ⟨by norm_num, fun u => le_of_eq (M.rowAbsSum_eq_one u)⟩

/-- Identity matrix as a `StochMat N`. -/
def stochMatOne (N : Nat) : StochMat N where
  mat := 1
  nonneg u v := by
    by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
  row_sum u := by
    simp [Matrix.one_apply]

/-- Product of two stochastic matrices is stochastic. -/
def stochMatMul {N : Nat} (A B : StochMat N) : StochMat N where
  mat := A.mat * B.mat
  nonneg u w := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (A.nonneg u v) (B.nonneg v w)
  row_sum u := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ v : Fin N, ∑ w : Fin N, A.mat u v * B.mat v w
        = ∑ v : Fin N, A.mat u v * ∑ w : Fin N, B.mat v w :=
            Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ v : Fin N, A.mat u v := by simp [B.row_sum]
      _ = 1 := A.row_sum u

/-- Matrix power `M.mat ^ t` as a `StochMat N`. -/
def stochMatPow {N : Nat} (M : StochMat N) : Nat → StochMat N
  | 0 => stochMatOne N
  | t + 1 => stochMatMul (stochMatPow M t) M

/-- The underlying matrix of `stochMatPow M t` equals `M.mat ^ t`. -/
@[simp] theorem stochMatPow_mat {N : Nat} (M : StochMat N) :
    ∀ t : Nat, (stochMatPow M t).mat = M.mat ^ t
  | 0 => by simp [stochMatPow, stochMatOne]
  | t + 1 => by
      simp [stochMatPow, stochMatMul, stochMatPow_mat M t, pow_succ]

/-- **Nisan (1994) Iterative Matrix-Squaring Telescope (`nisan_matrix_squaring_telescope`):**
If `M 0 = M₀` and each squaring approximation step satisfies `‖M (i + 1) - (M i)²‖_∞ ≤ δ`,
then after `k` levels `‖M k - M₀^(2^k)‖_∞ ≤ (2^k - 1) · δ` (preserving polynomial precision across
logarithmic depth `k = O(log T)`). -/
theorem nisan_matrix_squaring_telescope {N : Nat} (M₀ : StochMat N) (M : Nat → StochMat N)
    (h0 : M 0 = M₀) (δ : ℚ) (_hδ : 0 ≤ δ)
    (k : Nat) (hstep : ∀ i < k, rowL1Norm ((M (i + 1)).mat - (M i).mat * (M i).mat) ≤ δ) :
    rowL1Norm ((M k).mat - M₀.mat ^ (2 ^ k)) ≤ ((2 ^ k - 1 : Nat) : ℚ) * δ := by
  induction k with
  | zero =>
      simp only [h0, Nat.pow_zero, Nat.sub_self, Nat.cast_zero, zero_mul, pow_one, sub_self,
        rowL1Norm_zero, le_refl]
  | succ k ih =>
      have hk := ih fun i hi => hstep i (Nat.lt_succ_of_lt hi)
      have hsq : M₀.mat ^ (2 ^ (k + 1)) = (M₀.mat ^ (2 ^ k)) * (M₀.mat ^ (2 ^ k)) := by
        rw [Nat.pow_succ, pow_mul, pow_two]
      rw [hsq]
      have h1 := hstep k (Nat.lt_succ_self k)
      have htri : rowL1Norm ((M (k + 1)).mat - (M₀.mat ^ (2 ^ k)) * (M₀.mat ^ (2 ^ k))) ≤
          rowL1Norm ((M (k + 1)).mat - (M k).mat * (M k).mat) +
          rowL1Norm ((M k).mat * (M k).mat - (M₀.mat ^ (2 ^ k)) * (M₀.mat ^ (2 ^ k))) :=
        rowL1Norm_sub_le _ _ _
      have hdiff : rowL1Norm ((M k).mat * (M k).mat - (M₀.mat ^ (2 ^ k)) * (M₀.mat ^ (2 ^ k))) ≤
          2 * rowL1Norm ((M k).mat - M₀.mat ^ (2 ^ k)) := by
        have hsqd := rowL1Norm_sq_diff_le (M k).mat (M₀.mat ^ (2 ^ k))
        have hMk : rowL1Norm (M k).mat ≤ 1 := stochMat_rowL1Norm_le_one (M k)
        have hMp : rowL1Norm (M₀.mat ^ (2 ^ k)) ≤ 1 := by
          rw [← stochMatPow_mat M₀ (2 ^ k)]
          exact stochMat_rowL1Norm_le_one _
        have hsum2 : rowL1Norm (M k).mat + rowL1Norm (M₀.mat ^ (2 ^ k)) ≤ 2 := by linarith
        exact le_trans hsqd (mul_le_mul_of_nonneg_right hsum2 (rowL1Norm_nonneg _))
      have hpow_ge : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      have hpow_ge2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
      have hnat : 2 ^ (k + 1) - 1 = 1 + 2 * (2 ^ k - 1) := by
        rw [Nat.pow_succ]
        omega
      calc rowL1Norm ((M (k + 1)).mat - (M₀.mat ^ (2 ^ k)) * (M₀.mat ^ (2 ^ k)))
          ≤ δ + 2 * rowL1Norm ((M k).mat - M₀.mat ^ (2 ^ k)) := by linarith
        _ ≤ δ + 2 * (((2 ^ k - 1 : Nat) : ℚ) * δ) := by linarith
        _ = ((1 + 2 * (2 ^ k - 1) : Nat) : ℚ) * δ := by
            push_cast
            ring
        _ = ((2 ^ (k + 1) - 1 : Nat) : ℚ) * δ := by rw [← hnat]

/-- Entrywise subset acceptance-probability error bound induced by `nisan_matrix_squaring_telescope`. -/
theorem nisan_subset_accept_error_le {N : Nat} (M₀ : StochMat N) (M : Nat → StochMat N)
    (h0 : M 0 = M₀) (δ : ℚ) (hδ : 0 ≤ δ) (k : Nat)
    (hstep : ∀ i < k, rowL1Norm ((M (i + 1)).mat - (M i).mat * (M i).mat) ≤ δ)
    (S : Finset (Fin N)) (u : Fin N) :
    |∑ v ∈ S, (M k).mat u v - ∑ v ∈ S, (M₀.mat ^ (2 ^ k)) u v| ≤
      ((2 ^ k - 1 : Nat) : ℚ) * δ := by
  have heq : ∑ v ∈ S, (M k).mat u v - ∑ v ∈ S, (M₀.mat ^ (2 ^ k)) u v =
      ∑ v ∈ S, ((M k).mat - M₀.mat ^ (2 ^ k)) u v := by
    rw [← Finset.sum_sub_distrib]
    rfl
  rw [heq]
  exact le_trans (abs_sum_subset_le_rowL1Norm _ S u)
    (nisan_matrix_squaring_telescope M₀ M h0 δ hδ k hstep)

/-! ## Section 3: Deterministic Coin-Driven Transition Matrices and Random Walks -/

/-- Number of local coin outcomes `x : Fin D` driving `step u x = v`. -/
def transCount {N D : Nat} (step : Fin N → Fin D → Fin N) (u v : Fin N) : Nat :=
  (Finset.univ.filter (fun x : Fin D => step u x = v)).card

/-- Row-sum identity `∑ v, transCount step u v = D`. -/
theorem sum_transCount_eq {N D : Nat} (step : Fin N → Fin D → Fin N) (u : Fin N) :
    ∑ v : Fin N, transCount step u v = D := by
  unfold transCount
  have hpart : (∑ v : Fin N, (Finset.univ.filter (fun x : Fin D => step u x = v)).card) =
      (Finset.univ : Finset (Fin D)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, exists_eq']
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hab (hx1.symm.trans hx2)
  simpa [Fintype.card_fin] using hpart

/-- Stochastic transition matrix induced by uniform coin selection `x : Fin D` over `step`. -/
def transMat {N D : Nat} (step : Fin N → Fin D → Fin N) (hD : 0 < D) : StochMat N where
  mat := Matrix.of fun u v => (transCount step u v : ℚ) / (D : ℚ)
  nonneg u v := by
    simp only [Matrix.of_apply]
    positivity
  row_sum u := by
    simp only [Matrix.of_apply]
    rw [← Finset.sum_div]
    norm_cast
    rw [sum_transCount_eq]
    have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    exact div_self hD0

/-- `t`-step trajectory of a finite coin-driven walk `step : Fin N → Fin D → Fin N` driven by
`xs : Fin t → Fin D`. -/
def walkStep {N D : Nat} (step : Fin N → Fin D → Fin N) (u : Fin N) :
    (t : Nat) → (Fin t → Fin D) → Fin N
  | 0, _ => u
  | t + 1, xs => step (walkStep step u t (fun i => xs i.castSucc)) (xs ⟨t, Nat.lt_succ_self t⟩)

private def splitFinSuccEquiv (t D : Nat) : (Fin (t + 1) → Fin D) ≃ (Fin t → Fin D) × Fin D where
  toFun xs := (fun i => xs i.castSucc, xs ⟨t, Nat.lt_succ_self t⟩)
  invFun p i := if h : i.val < t then p.1 ⟨i.val, h⟩ else p.2
  left_inv xs := by
    funext ⟨i, hi⟩
    by_cases h : i < t
    · simp only [h, ↓reduceDIte]; rfl
    · have heq : i = t := by omega
      subst heq
      simp
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (Fin.ext ?_)
    · simp [Fin.castSucc, i.isLt]
    · simp

private theorem walkStep_succ_split {N D : Nat} (step : Fin N → Fin D → Fin N) (u : Fin N) (t : Nat)
    (p : (Fin t → Fin D) × Fin D) :
    walkStep step u (t + 1) ((splitFinSuccEquiv t D).symm p) = step (walkStep step u t p.1) p.2 := by
  dsimp only [walkStep, splitFinSuccEquiv, Equiv.coe_fn_symm_mk]
  congr 1
  · congr 1
    funext i
    simp [Fin.castSucc, i.isLt]
  · simp

/-- Exact correspondence between `(transMat step hD)^t` entries and `t`-step uniform walk
probabilities over `Fin t → Fin D`. -/
theorem transMat_pow_eq_walkProb {N D : Nat} (step : Fin N → Fin D → Fin N) (hD : 0 < D)
    (u : Fin N) :
    ∀ (t : Nat) (v : Fin N),
      ((transMat step hD).mat ^ t) u v =
        ((Finset.univ.filter (fun xs : Fin t → Fin D => walkStep step u t xs = v)).card : ℚ) /
          (D : ℚ) ^ t
  | 0, v => by
      simp only [pow_zero, Matrix.one_apply, div_one]
      by_cases huv : u = v
      · subst huv
        simp [walkStep]
      · simp [walkStep, huv]
  | t + 1, w => by
      have ih := transMat_pow_eq_walkProb step hD u t
      rw [pow_succ, Matrix.mul_apply]
      have hcard :
          (Finset.univ.filter (fun xs : Fin (t + 1) → Fin D => walkStep step u (t + 1) xs = w)).card =
          ∑ v : Fin N,
            (Finset.univ.filter (fun xs : Fin t → Fin D => walkStep step u t xs = v)).card *
              transCount step v w := by
        have hbij :
            (Finset.univ.filter
              (fun xs : Fin (t + 1) → Fin D => walkStep step u (t + 1) xs = w)).card =
            (Finset.univ.filter (fun p : (Fin t → Fin D) × Fin D =>
              step (walkStep step u t p.1) p.2 = w)).card := by
          refine Finset.card_bij (fun xs _ => splitFinSuccEquiv t D xs) ?_ ?_ ?_
          · intro xs hxs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxs ⊢
            exact hxs
          · intro a _ b _ hab
            exact (splitFinSuccEquiv t D).injective hab
          · intro p hp
            refine ⟨(splitFinSuccEquiv t D).symm p, ?_, (splitFinSuccEquiv t D).apply_symm_apply p⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            rw [walkStep_succ_split]
            exact hp
        rw [hbij]
        have hpart :
            (Finset.univ.filter (fun p : (Fin t → Fin D) × Fin D =>
              step (walkStep step u t p.1) p.2 = w)).card =
            ∑ v : Fin N,
              ((Finset.univ.filter (fun xs : Fin t → Fin D => walkStep step u t xs = v)) ×ˢ
                (Finset.univ.filter (fun x : Fin D => step v x = w))).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext ⟨xs, x⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_product]
            constructor
            · intro h
              exact ⟨walkStep step u t xs, rfl, h⟩
            · rintro ⟨v, rfl, hv⟩
              exact hv
          · intro v₁ _ v₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro ⟨xs, x⟩ h1 h2
            simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact hne (h1.1.symm.trans h2.1)
        rw [hpart]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.card_product]
        rfl
      have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
      calc ∑ v : Fin N, ((transMat step hD).mat ^ t) u v * (transMat step hD).mat v w
          = ∑ v : Fin N,
              (((Finset.univ.filter (fun xs : Fin t → Fin D => walkStep step u t xs = v)).card : ℚ) /
                (D : ℚ) ^ t) * ((transCount step v w : ℚ) / (D : ℚ)) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [ih v]; rfl
        _ = (∑ v : Fin N,
              ((Finset.univ.filter (fun xs : Fin t → Fin D => walkStep step u t xs = v)).card : ℚ) *
                (transCount step v w : ℚ)) / (D : ℚ) ^ (t + 1) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [pow_succ]
              field_simp [hD0]
        _ = ((Finset.univ.filter
              (fun xs : Fin (t + 1) → Fin D => walkStep step u (t + 1) xs = w)).card : ℚ) /
              (D : ℚ) ^ (t + 1) := by
              norm_cast
              rw [hcard]

/-- Sum of `(transMat step hD)^t u v` over `v ∈ S` equals the exact `t`-step acceptance
probability `Pr[walkStep step u t xs ∈ S]`. -/
theorem transMat_pow_sum_subset_eq {N D : Nat} (step : Fin N → Fin D → Fin N) (hD : 0 < D)
    (u : Fin N) (t : Nat) (S : Finset (Fin N)) :
    ∑ v ∈ S, ((transMat step hD).mat ^ t) u v =
      ((Finset.univ.filter (fun xs : Fin t → Fin D => walkStep step u t xs ∈ S)).card : ℚ) /
        (D : ℚ) ^ t := by
  have hpart :
      (Finset.univ.filter (fun xs : Fin t → Fin D => walkStep step u t xs ∈ S)).card =
      ∑ v ∈ S, (Finset.univ.filter (fun xs : Fin t → Fin D => walkStep step u t xs = v)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext xs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h
        exact ⟨walkStep step u t xs, h, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact hv
    · intro v₁ _ v₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro xs h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  calc ∑ v ∈ S, ((transMat step hD).mat ^ t) u v
      = ∑ v ∈ S,
          ((Finset.univ.filter (fun xs : Fin t → Fin D => walkStep step u t xs = v)).card : ℚ) /
            (D : ℚ) ^ t :=
          Finset.sum_congr rfl fun v _ => transMat_pow_eq_walkProb step hD u t v
    _ = (∑ v ∈ S,
          ((Finset.univ.filter
            (fun xs : Fin t → Fin D => walkStep step u t xs = v)).card : ℚ)) /
          (D : ℚ) ^ t := (Finset.sum_div _ _ _).symm
    _ = ((Finset.univ.filter (fun xs : Fin t → Fin D => walkStep step u t xs ∈ S)).card : ℚ) /
          (D : ℚ) ^ t := by
          norm_cast
          rw [hpart]

/-- Two-way Boolean transition function `Fin N → Bool → Fin N` embedded into `Fin N → Fin 2 → Fin N`. -/
def boolStepToFin2 {N : Nat} (step1 : Fin N → Bool → Fin N) : Fin N → Fin 2 → Fin N :=
  fun u b => step1 u (decide (b.val = 1))

/-- Pad a 1-coin transition `step1 : Fin N → Bool → Fin N` to an `r`-bit seed transition
`Fin N → Fin (2 ^ r) → Fin N` (`0 < r`) by inspecting only the least-significant bit `x.val % 2`. -/
def padStep1 {N : Nat} (step1 : Fin N → Bool → Fin N) : Fin N → Nat → Fin N :=
  fun u x => step1 u (decide (x % 2 = 1))

/-- Padding a 1-bit transition `step1` to `Fin (2 ^ r)` (`1 ≤ r`) preserves its transition
matrix verbatim. -/
theorem transMat_padStep1_eq {N r : Nat} (hr : 1 ≤ r) (step1 : Fin N → Bool → Fin N) :
    (transMat (fun u (x : Fin (2 ^ r)) => padStep1 step1 u x.val) (Nat.pow_pos (by decide))).mat =
      (transMat (boolStepToFin2 step1) (by decide)).mat := by
  have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
  have hpow : 2 ^ r = 2 ^ (r - 1) * 2 := by
    conv_lhs => rw [hr_eq, Nat.pow_succ]
  have hhalf : ∀ (u v : Fin N),
      (Finset.univ.filter (fun x : Fin (2 ^ r) => padStep1 step1 u x.val = v)).card =
      2 ^ (r - 1) *
        (Finset.univ.filter (fun b : Fin 2 => boolStepToFin2 step1 u b = v)).card := by
    intro u v
    let e : Fin (2 ^ r) ≃ Fin (2 ^ (r - 1)) × Fin 2 :=
      { toFun x := ⟨⟨x.val / 2, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hpow]; exact x.isLt)⟩,
          ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩⟩
        invFun p := ⟨p.1.val * 2 + p.2.val, by
          have h1 := p.1.isLt
          have h2 := p.2.isLt
          rw [hpow]
          omega⟩
        left_inv x := Fin.ext (by
          dsimp
          have := Nat.div_add_mod x.val 2
          omega)
        right_inv p := by
          ext
          · dsimp
            have h2 := p.2.isLt
            omega
          · dsimp
            have h2 := p.2.isLt
            omega }
    have hcard :
        (Finset.univ.filter (fun x : Fin (2 ^ r) => padStep1 step1 u x.val = v)).card =
        (Finset.univ.filter (fun p : Fin (2 ^ (r - 1)) × Fin 2 =>
          boolStepToFin2 step1 u p.2 = v)).card := by
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx
      · intro a _ b _ hab
        exact e.injective hab
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hmod : (p.1.val * 2 + p.2.val) % 2 = p.2.val := by
          have h2 := p.2.isLt
          omega
        simpa [padStep1, boolStepToFin2, e, hmod] using hp
    rw [hcard]
    have hprod :
        Finset.univ.filter (fun p : Fin (2 ^ (r - 1)) × Fin 2 =>
          boolStepToFin2 step1 u p.2 = v) =
        (Finset.univ : Finset (Fin (2 ^ (r - 1)))) ×ˢ
          Finset.univ.filter (fun b : Fin 2 => boolStepToFin2 step1 u b = v) := by
      ext ⟨a, b⟩
      simp
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  ext u v
  simp only [transMat, Matrix.of_apply, transCount]
  rw [hhalf u v]
  have h2r : ((2 ^ r : Nat) : ℚ) = ((2 ^ (r - 1) : Nat) : ℚ) * 2 := by
    exact_mod_cast hpow
  have h2q : ((2 ^ (r - 1) : Nat) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
  rw [Nat.cast_mul, h2r, mul_div_mul_left _ _ h2q]
  norm_cast

/-- Exact `t`-step acceptance probability of a Boolean coin-driven transition system. -/
def walkAcceptProb {N : Nat} (step1 : Fin N → Bool → Fin N) (u : Fin N) (t : Nat)
    (accept : Fin N → Bool) : ℚ :=
  ((Finset.univ.filter (fun xs : Fin t → Fin 2 =>
    accept (walkStep (boolStepToFin2 step1) u t xs) = true)).card : ℚ) / (2 : ℚ) ^ t

/-- Connection between `walkAcceptProb` and `(transMat (boolStepToFin2 step1))^t`. -/
theorem walkAcceptProb_eq_mat_sum {N : Nat} (step1 : Fin N → Bool → Fin N) (u : Fin N) (t : Nat)
    (accept : Fin N → Bool) :
    walkAcceptProb step1 u t accept =
      ∑ v ∈ Finset.univ.filter (fun v : Fin N => accept v = true),
        ((transMat (boolStepToFin2 step1) (by decide)).mat ^ t) u v := by
  rw [transMat_pow_sum_subset_eq]
  unfold walkAcceptProb
  have hcard :
      (Finset.univ.filter (fun xs : Fin t → Fin 2 =>
        accept (walkStep (boolStepToFin2 step1) u t xs) = true)).card =
      (Finset.univ.filter (fun xs : Fin t → Fin 2 =>
        walkStep (boolStepToFin2 step1) u t xs ∈
          Finset.univ.filter (fun v : Fin N => accept v = true))).card := by
    congr 1
    ext xs
    simp
  rw [hcard]
  norm_cast

private theorem walkStep_add {N D : Nat} (step : Fin N → Fin D → Fin N) (u : Fin N) :
    ∀ (t d : Nat) (xs : Fin (t + d) → Fin D),
      walkStep step u (t + d) xs =
        walkStep step (walkStep step u t (fun i => xs ⟨i.val, by omega⟩)) d
          (fun j => xs ⟨t + j.val, by omega⟩)
  | t, 0, xs => by
      dsimp only [walkStep]
      congr 1
  | t, d + 1, xs => by
      change step (walkStep step u (t + d) (fun i => xs i.castSucc))
          (xs ⟨t + d, Nat.lt_succ_self (t + d)⟩) =
        step (walkStep step (walkStep step u t (fun i => xs ⟨i.val, by omega⟩)) d
          (fun j => xs ⟨t + j.val, by omega⟩))
          (xs ⟨t + d, by omega⟩)
      congr 1
      exact walkStep_add step u t d (fun i => xs i.castSucc)

private theorem walkStep_absorbing {N D : Nat} (step : Fin N → Fin D → Fin N) (u : Fin N)
    (hab : ∀ x : Fin D, step u x = u) :
    ∀ (d : Nat) (xs : Fin d → Fin D), walkStep step u d xs = u
  | 0, _ => rfl
  | d + 1, xs => by
      dsimp only [walkStep]
      rw [walkStep_absorbing step u hab d _, hab]

/-- If every computation path halts by step `T` in an absorbing state, then running for any
padded step count `T' ≥ T` yields the exact same acceptance probability. -/
theorem walkAcceptProb_absorbing_eq {N : Nat} (step1 : Fin N → Bool → Fin N) (u : Fin N)
    (isHalted accept : Fin N → Bool)
    (habs : ∀ w : Fin N, isHalted w = true → ∀ b : Bool, step1 w b = w)
    {T T' : Nat} (hle : T ≤ T')
    (hhalted : ∀ xs : Fin T → Fin 2, isHalted (walkStep (boolStepToFin2 step1) u T xs) = true) :
    walkAcceptProb step1 u T' accept = walkAcceptProb step1 u T accept := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  let e : (Fin (T + d) → Fin 2) ≃ (Fin T → Fin 2) × (Fin d → Fin 2) :=
    { toFun xs := (fun i => xs ⟨i.val, by omega⟩, fun j => xs ⟨T + j.val, by omega⟩)
      invFun p i := if h : i.val < T then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - T, by omega⟩
      left_inv xs := by
        funext ⟨i, hi⟩
        by_cases h : i < T
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1
          ext
          dsimp
          omega
      right_inv p := by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · simp [i.isLt]
        · have hnot : ¬ (T + j.val < T) := by omega
          simp only [hnot, ↓reduceDIte]
          have hj : (⟨T + j.val - T, by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
          rw [hj] }
  have hwalk_eq : ∀ xs : Fin (T + d) → Fin 2,
      walkStep (boolStepToFin2 step1) u (T + d) xs =
        walkStep (boolStepToFin2 step1) u T (e xs).1 := by
    intro xs
    rw [walkStep_add]
    exact walkStep_absorbing _ _ (fun x => habs _ (hhalted _) _) d _
  have hcard :
      (Finset.univ.filter (fun xs : Fin (T + d) → Fin 2 =>
        accept (walkStep (boolStepToFin2 step1) u (T + d) xs) = true)).card =
      2 ^ d *
        (Finset.univ.filter (fun xs : Fin T → Fin 2 =>
          accept (walkStep (boolStepToFin2 step1) u T xs) = true)).card := by
    have h1 :
        (Finset.univ.filter (fun xs : Fin (T + d) → Fin 2 =>
          accept (walkStep (boolStepToFin2 step1) u (T + d) xs) = true)).card =
        ((Finset.univ.filter (fun xs : Fin T → Fin 2 =>
          accept (walkStep (boolStepToFin2 step1) u T xs) = true)) ×ˢ
          (Finset.univ : Finset (Fin d → Fin 2))).card := by
      refine Finset.card_bij (fun xs _ => e xs) ?_ ?_ ?_
      · intro xs hxs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          and_true] at hxs ⊢
        rw [← hwalk_eq xs]
        exact hxs
      · intro a _ b _ hab
        exact e.injective hab
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true] at hp ⊢
        rw [hwalk_eq (e.symm p), e.apply_symm_apply p]
        exact hp
    rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Nat.mul_comm]
  unfold walkAcceptProb
  rw [hcard, pow_add]
  have h2d : (2 : ℚ) ^ d ≠ 0 := by positivity
  push_cast
  field_simp [h2d]

open PNP.VLVNLSecondOrder
open PNP.ParisWilkieAC0FregeIndependence (Word)
open PNP.OracleCircuit (lookup)

/-! ## Section 4: Concrete Randomized Logspace Machines (`RLMachine`, `InRL`, `InBPL`) -/

/-- Randomized `O(log n)`-space instruction set extending `LSInstr` with 1-bit `coinBranch`. -/
inductive RLInstr : Type where
  | det (ins : LSInstr)
  | coinBranch (next₀ next₁ : Nat)
  deriving DecidableEq, Repr

/-- Validity check for an `RLInstr`: all registers `< r` and jump targets `< lim`. -/
def RLInstr.valid (r lim : Nat) : RLInstr → Bool
  | .det ins => ins.valid r lim
  | .coinBranch n0 n1 => decide (n0 < lim) && decide (n1 < lim)

/-- Maps jump targets of an `RLInstr` via `f`. -/
def RLInstr.mapTarget (f : Nat → Nat) : RLInstr → RLInstr
  | .det ins => .det (ins.mapTarget f)
  | .coinBranch n0 n1 => .coinBranch (f n0) (f n1)

/-- Shifts jump targets of an `RLInstr` by `+ off`. -/
def RLInstr.shift (off : Nat) (ins : RLInstr) : RLInstr :=
  ins.mapTarget (· + off)

/-- Concrete polynomial-time, logarithmic-space randomized register machine. -/
structure RLMachine where
  -- Number of `O(log n)`-bit bounded registers `r`.
  numRegs : Nat
  -- Space exponent `k` giving register bound `B = (n + 2)^k`.
  spaceExp : Nat
  -- Polynomial time multiplier (`≥ 1`).
  timeCoeff : Nat
  -- Polynomial time exponent.
  timeExp : Nat
  -- Finite program of deterministic and coin-branch instructions.
  prog : List RLInstr
  deriving DecidableEq, Repr

/-- Configuration-space size `prog.length * ((n + 2)^spaceExp)^numRegs`. -/
def RLMachine.configCount (M : RLMachine) (n : Nat) : Nat :=
  lsConfigCount M.prog.length M.numRegs M.spaceExp n

/-- Polynomial step-time bound `timeCoeff * (n + 2)^timeExp`. -/
def RLMachine.timeBound (M : RLMachine) (n : Nat) : Nat :=
  M.timeCoeff * (n + 2) ^ M.timeExp

/-- Well-formedness of an `RLMachine`. -/
def RLMachine.WellFormed (M : RLMachine) : Prop :=
  0 < M.prog.length ∧ 1 ≤ M.spaceExp ∧ 1 ≤ M.timeCoeff ∧
  ∀ ins ∈ M.prog, ins.valid M.numRegs M.prog.length = true

/-- Positivity of `M.configCount n` for any well-formed `RLMachine`. -/
theorem RLMachine.configCount_pos {M : RLMachine} (hM : M.WellFormed) (n : Nat) :
    0 < M.configCount n := by
  dsimp only [RLMachine.configCount, lsConfigCount]
  exact Nat.mul_pos hM.1 (Nat.pow_pos (lsRegBound_pos _ _))

/-- Positivity of `M.timeBound n` for any well-formed `RLMachine`. -/
theorem RLMachine.timeBound_pos {M : RLMachine} (hM : M.WellFormed) (n : Nat) :
    0 < M.timeBound n := by
  dsimp only [RLMachine.timeBound]
  exact Nat.mul_pos hM.2.2.1 (Nat.pow_pos (by omega))

/-- Single-step coin-driven state transition `Fin (M.configCount |x|) → Bool → Fin (M.configCount |x|)`
of `RLMachine` on input `x`. -/
def rlStep1 (M : RLMachine) (_hM : M.WellFormed) (x : Word)
    (u : Fin (M.configCount x.length)) (coin : Bool) : Fin (M.configCount x.length) :=
  let B := lsRegBound M.spaceExp x.length
  let r := M.numRegs
  let pc := pcOf B r u.val
  let regs := decodeRegs B r u.val
  let st' : Nat × (Nat → Nat) :=
    match M.prog[pc]? with
    | none => (pc, regs)
    | some (.det ins) => lsExecInstr M.prog.length r B x pc regs ins
    | some (.coinBranch n0 n1) =>
        let nxt := if coin then n1 else n0
        (if nxt < M.prog.length then nxt else pc, regs)
  ⟨encodeCfg B r st'.1 st'.2, by
    have hB := lsRegBound_pos M.spaceExp x.length
    have hpc : pc < M.prog.length := by
      have hu : u.val < M.prog.length * B ^ r := u.isLt
      dsimp only [pc, pcOf]
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hst : st'.1 < M.prog.length := by
      dsimp only [st']
      cases hget : M.prog[pc]? with
      | none => exact hpc
      | some ri =>
          cases ri with
          | det ins => exact (lsExecInstr_valid hB x hpc (validRegs_decodeRegs hB r u.val) ins).1
          | coinBranch n0 n1 => dsimp only; split_ifs <;> assumption
    exact encodeCfg_lt hB hst _⟩

/-- Predicate testing whether configuration `u` is at any `.det (.halt _)` instruction. -/
def rlIsHalted (M : RLMachine) (n : Nat) (u : Fin (M.configCount n)) : Bool :=
  let B := lsRegBound M.spaceExp n
  match M.prog[pcOf B M.numRegs u.val]? with
  | some (.det (.halt _)) => true
  | _ => false

/-- Predicate testing whether configuration `u` is at an accepting `.det (.halt true)` instruction. -/
def rlIsAccept (M : RLMachine) (n : Nat) (u : Fin (M.configCount n)) : Bool :=
  let B := lsRegBound M.spaceExp n
  match M.prog[pcOf B M.numRegs u.val]? with
  | some (.det (.halt true)) => true
  | _ => false

/-- Halted configurations of `rlStep1` are absorbing under every coin flip. -/
theorem rlStep1_absorbing (M : RLMachine) (hM : M.WellFormed) (x : Word)
    (u : Fin (M.configCount x.length)) (hu : rlIsHalted M x.length u = true) (coin : Bool) :
    rlStep1 M hM x u coin = u := by
  apply Fin.ext
  dsimp only [rlIsHalted] at hu
  dsimp only [rlStep1]
  cases hget : M.prog[pcOf (lsRegBound M.spaceExp x.length) M.numRegs u.val]? with
  | none => rw [hget] at hu; simp at hu
  | some ri =>
      cases ri with
      | coinBranch _ _ => rw [hget] at hu; simp at hu
      | det ins =>
          cases ins with
          | halt b =>
              dsimp only [lsExecInstr]
              exact encodeCfg_decode (lsRegBound_pos M.spaceExp x.length) M.numRegs u.val
          | setConst _ _ _ | setLen _ _ | copy _ _ _ | inc _ _ | dec _ _ | add _ _ _ _
          | mul _ _ _ _ | divMod _ _ _ _ _ | branchEq _ _ _ _ | branchLt _ _ _ _
          | branchInput _ _ _ =>
              rw [hget] at hu; simp at hu

/-- Every computation path of `M` on `x` halts within `T` steps. -/
def RLHaltsWithin (M : RLMachine) (hM : M.WellFormed) (x : Word) (T : Nat) : Prop :=
  ∀ xs : Fin T → Fin 2,
    rlIsHalted M x.length
      (walkStep (boolStepToFin2 (rlStep1 M hM x)) ⟨0, M.configCount_pos hM x.length⟩ T xs) = true

/-- Exact `M.timeBound x.length`-step acceptance probability of `RLMachine` `M` on `x`. -/
def rlAcceptProb (M : RLMachine) (hM : M.WellFormed) (x : Word) : ℚ :=
  walkAcceptProb (rlStep1 M hM x) ⟨0, M.configCount_pos hM x.length⟩ (M.timeBound x.length)
    (rlIsAccept M x.length)

/-- Complexity class `RL` (`InRL`): one-sided error polynomial-time randomized logspace. -/
def InRL (L : Word → Bool) : Prop :=
  ∃ (M : RLMachine) (hM : M.WellFormed), ∀ x : Word,
    RLHaltsWithin M hM x (M.timeBound x.length) ∧
    (L x = true → (1 : ℚ) / 2 ≤ rlAcceptProb M hM x) ∧
    (L x = false → rlAcceptProb M hM x = 0)

/-- Complexity class `BPL` (`InBPL`): two-sided bounded-error polynomial-time randomized logspace. -/
def InBPL (L : Word → Bool) : Prop :=
  ∃ (M : RLMachine) (hM : M.WellFormed), ∀ x : Word,
    RLHaltsWithin M hM x (M.timeBound x.length) ∧
    (L x = true → (2 : ℚ) / 3 ≤ rlAcceptProb M hM x) ∧
    (L x = false → rlAcceptProb M hM x ≤ (1 : ℚ) / 3)

/-- Embeds any deterministic `LSMachine` directly into an `RLMachine` with `timeBound = configCount`. -/
def lsToRLMachine (M : LSMachine) : RLMachine where
  numRegs := M.numRegs
  spaceExp := M.spaceExp
  timeCoeff := M.prog.length
  timeExp := M.spaceExp * M.numRegs
  prog := M.prog.map RLInstr.det

/-- `lsToRLMachine` preserves `WellFormed`. -/
theorem lsToRLMachine_wf {M : LSMachine} (hM : M.WellFormed) :
    (lsToRLMachine M).WellFormed := by
  refine ⟨by simp [lsToRLMachine]; exact hM.1, hM.2.1, hM.1, fun ins hins => ?_⟩
  obtain ⟨ins0, h0, rfl⟩ := List.mem_map.mp hins
  simpa [lsToRLMachine, RLInstr.valid] using hM.2.2 ins0 h0

/-- `(lsToRLMachine M).timeBound n` equals `M.configCount n`. -/
theorem lsToRLMachine_timeBound_eq (M : LSMachine) (n : Nat) :
    (lsToRLMachine M).timeBound n = M.configCount n := by
  dsimp only [lsToRLMachine, RLMachine.timeBound, LSMachine.configCount, lsConfigCount, lsRegBound]
  rw [← Nat.pow_mul]

/-- Single step of `lsToRLMachine M` agrees identically with `lsStepCfg`. -/
private theorem rlStep1_lsToRLMachine (M : LSMachine) (hM : M.WellFormed) (x : Word)
    (u : Fin ((lsToRLMachine M).configCount x.length)) (b : Bool) :
    (rlStep1 (lsToRLMachine M) (lsToRLMachine_wf hM) x u b).val =
      lsStepCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x u.val := by
  dsimp only [rlStep1, lsToRLMachine, lsStepCfg, lsStepState]
  simp only [List.getElem?_map, List.length_map]
  cases M.prog[pcOf (lsRegBound M.spaceExp x.length) M.numRegs u.val]? <;> rfl

/-- Every step of `lsToRLMachine M` agrees with `lsRunCfg` on deterministic `LSMachine` `M`. -/
private theorem lsToRLMachine_walkStep_eq (M : LSMachine) (hM : M.WellFormed) (x : Word) :
    ∀ (t : Nat) (xs : Fin t → Fin 2),
      (walkStep (boolStepToFin2 (rlStep1 (lsToRLMachine M) (lsToRLMachine_wf hM) x))
        ⟨0, (lsToRLMachine M).configCount_pos (lsToRLMachine_wf hM) x.length⟩ t xs).val =
      lsRunCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x 0 t := by
  have hrun_comm : ∀ (t : Nat) (xs : Fin t → Fin 2),
      (walkStep (boolStepToFin2 (rlStep1 (lsToRLMachine M) (lsToRLMachine_wf hM) x))
        ⟨0, (lsToRLMachine M).configCount_pos (lsToRLMachine_wf hM) x.length⟩ t xs).val =
      (lsStepCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x)^[t] 0 := by
    intro t xs
    induction t with
    | zero => rfl
    | succ t ih =>
        rw [Function.iterate_succ_apply']
        dsimp only [walkStep, boolStepToFin2]
        rw [rlStep1_lsToRLMachine M hM, ih (fun i => xs i.castSucc)]
  have hls : ∀ t c, lsRunCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x c t =
      (lsStepCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x)^[t] c := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih => intro c; dsimp only [lsRunCfg]; rw [ih, Function.iterate_succ_apply]
  intro t xs
  rw [hrun_comm t xs, hls t 0]

/-- **Machine Inclusion `L ⊆ RL` (`inL_subset_inRL`):** Every deterministic logspace language lies
in `InRL`. -/
theorem inL_subset_inRL (L : Word → Bool) (hL : InL L) : InRL L := by
  obtain ⟨M, hM, hComp⟩ := hL; let M' := lsToRLMachine M; have hM' := lsToRLMachine_wf hM
  refine ⟨M', hM', fun x => ?_⟩
  have hhalt := hComp x; dsimp only [lsHaltsWith, lsHaltsWithFrom, lsIsHaltWith] at hhalt
  have hTime : M'.timeBound x.length = M.configCount x.length := lsToRLMachine_timeBound_eq M x.length
  have hEq : ∀ xs : Fin (M'.timeBound x.length) → Fin 2,
      (walkStep (boolStepToFin2 (rlStep1 M' hM' x))
        ⟨0, M'.configCount_pos hM' x.length⟩ (M'.timeBound x.length) xs).val =
      lsRunCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x 0 (M.configCount x.length) := by
    intro xs
    have hcast : walkStep (boolStepToFin2 (rlStep1 M' hM' x)) ⟨0, M'.configCount_pos hM' x.length⟩
        (M'.timeBound x.length) xs =
      walkStep (boolStepToFin2 (rlStep1 M' hM' x)) ⟨0, M'.configCount_pos hM' x.length⟩
        (M.configCount x.length) (fun i => xs ⟨i.val, hTime.symm ▸ i.isLt⟩) := by
      generalize M'.timeBound x.length = T at hTime xs ⊢; subst hTime; rfl
    rw [hcast]; exact lsToRLMachine_walkStep_eq M hM x _ _
  have hpc_match : M.prog[pcOf (lsRegBound M.spaceExp x.length) M.numRegs
      (lsRunCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x 0 (M.configCount x.length))]? =
      some (.halt (L x)) := by
    cases hget : M.prog[pcOf (lsRegBound M.spaceExp x.length) M.numRegs
        (lsRunCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x 0 (M.configCount x.length))]? with
    | none => rw [hget] at hhalt; simp at hhalt
    | some ins =>
        cases ins with
        | halt b => rw [hget] at hhalt; rw [(by simpa using hhalt : b = L x)]
        | _ => rw [hget] at hhalt; simp at hhalt
  refine ⟨fun xs => by unfold rlIsHalted; rw [hEq xs]; simp [M', lsToRLMachine, hpc_match],
    fun htrue => ?_, fun hfalse => ?_⟩
  · have hf : Finset.univ.filter (fun xs : Fin (M'.timeBound x.length) → Fin 2 =>
        rlIsAccept M' x.length (walkStep (boolStepToFin2 (rlStep1 M' hM' x))
          ⟨0, M'.configCount_pos hM' x.length⟩ (M'.timeBound x.length) xs) = true) = Finset.univ := by
      ext xs; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; unfold rlIsAccept; rw [hEq xs]
      dsimp only [M', lsToRLMachine]; rw [List.getElem?_map, hpc_match, htrue]; rfl
    dsimp only [rlAcceptProb, walkAcceptProb]
    rw [hf, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h2pos : (2 : ℚ) ^ (M'.timeBound x.length) ≠ 0 := by positivity
    push_cast; rw [div_self h2pos]; linarith
  · have hcard : (Finset.univ.filter (fun xs : Fin (M'.timeBound x.length) → Fin 2 =>
        rlIsAccept M' x.length (walkStep (boolStepToFin2 (rlStep1 M' hM' x))
          ⟨0, M'.configCount_pos hM' x.length⟩ (M'.timeBound x.length) xs) = true)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun xs _ => by
        unfold rlIsAccept; rw [hEq xs]; dsimp only [M', lsToRLMachine]
        rw [List.getElem?_map, hpc_match, hfalse]; decide)
    dsimp only [rlAcceptProb, walkAcceptProb]; rw [hcard]; simp

/-- Converts an `RLInstr` directly into an `NLInstr` (`coinBranch ↦ nondetBranch`). -/
def RLInstr.toNLInstr : RLInstr → NLInstr
  | .det ins => .det ins
  | .coinBranch n0 n1 => .nondetBranch n0 n1

/-- Converts an `RLMachine` into an `NLMachine` over the exact same configuration space. -/
def RLMachine.toNLMachine (M : RLMachine) : NLMachine where
  numRegs := M.numRegs
  spaceExp := M.spaceExp
  prog := M.prog.map RLInstr.toNLInstr

/-- `RLMachine.toNLMachine` preserves `WellFormed`. -/
theorem RLMachine.toNLMachine_wf {M : RLMachine} (hM : M.WellFormed) :
    M.toNLMachine.WellFormed := by
  refine ⟨by simp [toNLMachine]; exact hM.1, hM.2.1, fun ins hins => ?_⟩
  obtain ⟨ri, hri, rfl⟩ := List.mem_map.mp hins
  cases ri with
  | det ins0 =>
      simpa [RLMachine.toNLMachine, RLInstr.toNLInstr, NLInstr.valid, RLInstr.valid,
        List.length_map] using hM.2.2.2 _ hri
  | coinBranch n0 n1 =>
      simpa [RLMachine.toNLMachine, RLInstr.toNLInstr, NLInstr.valid, RLInstr.valid,
        List.length_map] using hM.2.2.2 _ hri

/-- **Machine Inclusion `RL ⊆ NL` (`inRL_subset_inNL`):** Every language in `InRL` lies in `InNL`. -/
theorem inRL_subset_inNL (L : Word → Bool) (hL : InRL L) : InNL L := by
  obtain ⟨M, hM, hRL⟩ := hL; refine ⟨M.toNLMachine, RLMachine.toNLMachine_wf hM, fun x => ?_⟩
  have hV_eq : M.toNLMachine.configCount x.length = M.configCount x.length := by
    simp [RLMachine.toNLMachine, NLMachine.configCount, RLMachine.configCount, lsConfigCount]
  have hedge_of_coin : ∀ (u : Fin (M.configCount x.length)) (b : Fin 2),
      nlStep M.toNLMachine.prog M.numRegs (lsRegBound M.spaceExp x.length) x
        u.val (boolStepToFin2 (rlStep1 M hM x) u b).val = true := by
    intro u b; let v := boolStepToFin2 (rlStep1 M hM x) u b
    have hu : u.val < M.toNLMachine.prog.length * (lsRegBound M.spaceExp x.length) ^ M.numRegs := by
      simpa [RLMachine.toNLMachine, RLMachine.configCount, lsConfigCount] using u.isLt
    have hv : v.val < M.toNLMachine.prog.length * (lsRegBound M.spaceExp x.length) ^ M.numRegs := by
      simpa [RLMachine.toNLMachine, RLMachine.configCount, lsConfigCount] using v.isLt
    dsimp only [nlStep]; rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hu, hv⟩ hn)]
    have hpc : pcOf (lsRegBound M.spaceExp x.length) M.numRegs u.val < M.prog.length :=
      Nat.div_lt_of_lt_mul (Nat.mul_comm M.prog.length _ ▸ u.isLt)
    dsimp only [RLMachine.toNLMachine, v, boolStepToFin2, rlStep1]
    simp only [List.getElem?_map, List.getElem?_eq_getElem hpc, Option.map_some, List.length_map]
    cases M.prog[pcOf (lsRegBound M.spaceExp x.length) M.numRegs u.val]'hpc with
    | det _ => simp [RLInstr.toNLInstr]
    | coinBranch _ _ =>
        simp only [RLInstr.toNLInstr, decide_eq_true_eq]
        by_cases hb : b.val = 1 <;> [exact Or.inr (by simp [hb]); exact Or.inl (by simp [hb])]
  have hwalk_to_nl : ∀ (t : Nat) (xs : Fin t → Fin 2), NLReachIn M.toNLMachine x t 0
      (walkStep (boolStepToFin2 (rlStep1 M hM x)) ⟨0, M.configCount_pos hM x.length⟩ t xs).val := by
    intro t; induction t with
    | zero => intro _; exact ⟨by rw [hV_eq]; exact M.configCount_pos hM x.length, rfl⟩
    | succ t ih =>
        intro xs; let w := walkStep (boolStepToFin2 (rlStep1 M hM x))
          ⟨0, M.configCount_pos hM x.length⟩ t (fun i => xs i.castSucc)
        exact Or.inr ⟨w.val, by rw [hV_eq]; exact w.isLt, ih _, hedge_of_coin w _⟩
  have hnl_to_walk : ∀ (k u v : Nat), NLReachIn M.toNLMachine x k u v →
      ∃ (m : Nat) (_hm : m ≤ k) (hu : u < M.configCount x.length) (hv : v < M.configCount x.length)
        (xs : Fin m → Fin 2), walkStep (boolStepToFin2 (rlStep1 M hM x)) ⟨u, hu⟩ m xs = ⟨v, hv⟩ := by
    intro k; induction k with
    | zero => intro u v ⟨hu, heq⟩; subst heq; exact ⟨0, le_rfl, hV_eq ▸ hu, hV_eq ▸ hu, Fin.elim0, Fin.ext rfl⟩
    | succ k ih =>
        intro u v h; rcases h with h1 | ⟨w, _, h1, hedge⟩
        · obtain ⟨m, hm, hu', hv', xs, hw⟩ := ih u v h1; exact ⟨m, Nat.le_succ_of_le hm, hu', hv', xs, hw⟩
        · obtain ⟨m, hm, hu', hw', xs, hwalk⟩ := ih u w h1
          have hv' : v < M.configCount x.length := by
            simpa [RLMachine.toNLMachine, RLMachine.configCount, lsConfigCount] using (nlStep_lt _ _ _ _ hedge).2
          have hstep1 : ∃ b : Fin 2, boolStepToFin2 (rlStep1 M hM x) ⟨w, hw'⟩ b = ⟨v, hv'⟩ := by
            dsimp only [nlStep, RLMachine.toNLMachine] at hedge; split_ifs at hedge
            have hpc : pcOf (lsRegBound M.spaceExp x.length) M.numRegs w < M.prog.length :=
              Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
            rw [List.getElem?_map, List.getElem?_eq_getElem hpc] at hedge
            cases hri : M.prog[pcOf (lsRegBound M.spaceExp x.length) M.numRegs w]'hpc with
            | det _ =>
                rw [hri] at hedge; simp only [Option.map_some, RLInstr.toNLInstr, decide_eq_true_eq] at hedge
                refine ⟨⟨0, by decide⟩, Fin.ext (by
                  simp [boolStepToFin2, rlStep1, hri, List.getElem?_eq_getElem hpc]
                  simpa [List.length_map] using hedge.symm)⟩
            | coinBranch _ _ =>
                rw [hri] at hedge; simp only [Option.map_some, RLInstr.toNLInstr, decide_eq_true_eq] at hedge
                rcases hedge with h0 | h1
                · refine ⟨⟨0, by decide⟩, Fin.ext (by
                    simp [boolStepToFin2, rlStep1, hri, List.getElem?_eq_getElem hpc]
                    simpa [List.length_map] using h0.symm)⟩
                · refine ⟨⟨1, by decide⟩, Fin.ext (by
                    simp [boolStepToFin2, rlStep1, hri, List.getElem?_eq_getElem hpc]
                    simpa [List.length_map] using h1.symm)⟩
          obtain ⟨b, hb⟩ := hstep1
          let xs' : Fin (m + 1) → Fin 2 := fun i => if hi : i.val < m then xs ⟨i.val, hi⟩ else b
          refine ⟨m + 1, Nat.succ_le_succ hm, hu', hv', xs', ?_⟩
          have hsub : (fun i : Fin m => xs' i.castSucc) = xs := funext fun i => by dsimp [xs']; simp
          have hlast : xs' ⟨m, Nat.lt_succ_self m⟩ = b := dite_eq_right_iff.mpr fun hp => absurd hp (Nat.lt_irrefl m)
          change boolStepToFin2 (rlStep1 M hM x) (walkStep (boolStepToFin2 (rlStep1 M hM x)) ⟨u, hu'⟩ m _) _ = _
          rw [hsub, hlast, hwalk, hb]
  obtain ⟨hHalt, hTrue, hFalse⟩ := hRL x; constructor
  · intro hLx; have hp := hTrue hLx
    have hpos : 0 < (Finset.univ.filter (fun xs : Fin (M.timeBound x.length) → Fin 2 =>
        rlIsAccept M x.length (walkStep (boolStepToFin2 (rlStep1 M hM x))
          ⟨0, M.configCount_pos hM x.length⟩ (M.timeBound x.length) xs) = true)).card := by
      by_contra h0; rw [Nat.not_lt, Nat.le_zero] at h0
      dsimp only [rlAcceptProb, walkAcceptProb] at hp; rw [h0] at hp; simp at hp; linarith
    obtain ⟨xs, hxs⟩ := Finset.card_pos.mp hpos; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxs
    let cAcc := walkStep (boolStepToFin2 (rlStep1 M hM x)) ⟨0, M.configCount_pos hM x.length⟩ (M.timeBound x.length) xs
    refine ⟨cAcc.val, by rw [hV_eq]; exact cAcc.isLt, (nlReachIn_cycle_elim M.toNLMachine x 0 cAcc.val).mp
      ⟨M.timeBound x.length, hwalk_to_nl (M.timeBound x.length) xs⟩, ?_⟩
    dsimp only [NLMachine.isAcceptCfg, RLMachine.toNLMachine]; dsimp only [rlIsAccept] at hxs
    have hpc : pcOf (lsRegBound M.spaceExp x.length) M.numRegs cAcc.val < M.prog.length :=
      Nat.div_lt_of_lt_mul (Nat.mul_comm M.prog.length _ ▸ cAcc.isLt)
    rw [List.getElem?_map, List.getElem?_eq_getElem hpc]; rw [List.getElem?_eq_getElem hpc] at hxs
    cases hri : M.prog[pcOf (lsRegBound M.spaceExp x.length) M.numRegs cAcc.val]'hpc with
    | coinBranch _ _ => rw [hri] at hxs; simp at hxs
    | det ins =>
        cases ins with
        | halt b => cases b <;> [ (rw [hri] at hxs; simp at hxs); rfl ]
        | _ => rw [hri] at hxs; simp at hxs
  · rintro ⟨cAcc, _, hReach, hAcc⟩; by_contra hLx; have hprob0 := hFalse (Bool.eq_false_iff.mpr hLx)
    obtain ⟨m, _, _, hcAcc_lt, xs, hwalk⟩ := hnl_to_walk _ 0 cAcc hReach
    have hpc : pcOf (lsRegBound M.spaceExp x.length) M.numRegs cAcc < M.prog.length :=
      Nat.div_lt_of_lt_mul (Nat.mul_comm M.prog.length _ ▸ hcAcc_lt)
    have hcAcc_acc : rlIsAccept M x.length ⟨cAcc, hcAcc_lt⟩ = true := by
      dsimp only [NLMachine.isAcceptCfg, RLMachine.toNLMachine] at hAcc; dsimp only [rlIsAccept]
      rw [List.getElem?_map, List.getElem?_eq_getElem hpc] at hAcc; rw [List.getElem?_eq_getElem hpc]
      cases hri : M.prog[pcOf (lsRegBound M.spaceExp x.length) M.numRegs cAcc]'hpc with
      | coinBranch _ _ => rw [hri] at hAcc; simp [RLInstr.toNLInstr] at hAcc
      | det ins =>
          rw [hri] at hAcc
          cases ins with
          | halt b => cases b <;> [simp [RLInstr.toNLInstr] at hAcc; rfl]
          | _ => simp [RLInstr.toNLInstr] at hAcc
    have hcAcc_halt : rlIsHalted M x.length ⟨cAcc, hcAcc_lt⟩ = true := by
      dsimp only [rlIsAccept] at hcAcc_acc; dsimp only [rlIsHalted]
      cases hget : M.prog[pcOf (lsRegBound M.spaceExp x.length) M.numRegs cAcc]? with
      | none => rw [hget] at hcAcc_acc; simp at hcAcc_acc
      | some ri => rw [hget] at hcAcc_acc; cases ri with
          | coinBranch _ _ => simp at hcAcc_acc
          | det ins => cases ins with | halt _ => rfl | _ => simp at hcAcc_acc
    let K := max m (M.timeBound x.length)
    have hK_prob : walkAcceptProb (rlStep1 M hM x) ⟨0, M.configCount_pos hM x.length⟩ K
        (rlIsAccept M x.length) = rlAcceptProb M hM x :=
      walkAcceptProb_absorbing_eq (rlStep1 M hM x) ⟨0, M.configCount_pos hM x.length⟩
        (rlIsHalted M x.length) (rlIsAccept M x.length) (rlStep1_absorbing M hM x) (le_max_right m _) hHalt
    let xsK : Fin K → Fin 2 := fun i => if hi : i.val < m then xs ⟨i.val, hi⟩ else ⟨0, by decide⟩
    have hwalkK : walkStep (boolStepToFin2 (rlStep1 M hM x))
        ⟨0, M.configCount_pos hM x.length⟩ K xsK = ⟨cAcc, hcAcc_lt⟩ := by
      have hpad : ∀ d (hd : m + d ≤ K) (ys : Fin (m + d) → Fin 2),
          (∀ i (hi : i < m), ys ⟨i, by omega⟩ = xs ⟨i, hi⟩) →
          walkStep (boolStepToFin2 (rlStep1 M hM x)) ⟨0, M.configCount_pos hM x.length⟩ (m + d) ys =
            ⟨cAcc, hcAcc_lt⟩ := by
        intro d; induction d with
        | zero => intro _ ys hys; exact (congrArg (walkStep _ _ m) (funext fun i => hys i.val i.isLt)).trans hwalk
        | succ d ih =>
            intro hd ys hys
            change boolStepToFin2 (rlStep1 M hM x) (walkStep (boolStepToFin2 (rlStep1 M hM x))
              ⟨0, M.configCount_pos hM x.length⟩ (m + d) _) _ = _
            rw [ih (by omega) _ (fun i hi => hys i hi)]; dsimp only [boolStepToFin2]
            exact rlStep1_absorbing M hM x ⟨cAcc, hcAcc_lt⟩ hcAcc_halt _
      have hKm : m + (K - m) = K := Nat.add_sub_cancel' (le_max_left m _)
      have hfin : ∀ {t : Nat} (ht : t = K) (ys : Fin t → Fin 2),
          (∀ i (hi : i < t), ys ⟨i, hi⟩ = xsK ⟨i, ht ▸ hi⟩) →
          walkStep (boolStepToFin2 (rlStep1 M hM x)) ⟨0, M.configCount_pos hM x.length⟩ K xsK =
          walkStep (boolStepToFin2 (rlStep1 M hM x)) ⟨0, M.configCount_pos hM x.length⟩ t ys := by
        intro t ht ys hy; subst ht; exact congrArg _ (funext fun i => (hy i.val i.isLt).symm)
      rw [hfin hKm (fun i => xsK ⟨i.val, by omega⟩) (fun _ _ => rfl)]
      exact hpad (K - m) (by omega) _ (fun i hi => by dsimp [xsK]; simp [hi])
    have hpos_prob : 0 < walkAcceptProb (rlStep1 M hM x) ⟨0, M.configCount_pos hM x.length⟩ K (rlIsAccept M x.length) :=
      div_pos (by exact_mod_cast Finset.card_pos.mpr ⟨xsK, by simp [hwalkK, hcAcc_acc]⟩) (by positivity)
    rw [hK_prob, hprob0] at hpos_prob; exact lt_irrefl (0 : ℚ) hpos_prob

/-! ### 2.1: Clock-Synchronized 2-Pass Error Amplification (`RL ⊆ BPL`) -/

/-- State-pair transition function corresponding to `rlStep1` before configuration encoding. -/
def rlStepState (M : RLMachine) (x : Word) (st : Nat × (Nat → Nat)) (coin : Bool) :
    Nat × (Nat → Nat) :=
  let B := lsRegBound M.spaceExp x.length
  let r := M.numRegs
  let pc := st.1
  let regs := st.2
  match M.prog[pc]? with
  | none => (pc, regs)
  | some (.det ins) => lsExecInstr M.prog.length r B x pc regs ins
  | some (.coinBranch n0 n1) =>
      let nxt := if coin then n1 else n0
      (if nxt < M.prog.length then nxt else pc, regs)

/-- Iterated `t`-step state-pair execution of `RLMachine`. -/
def rlWalkState (M : RLMachine) (x : Word) (st : Nat × (Nat → Nat)) :
    ∀ t : Nat, (Fin t → Fin 2) → Nat × (Nat → Nat)
  | 0, _ => st
  | t + 1, xs =>
      let prev := rlWalkState M x st t (fun i => xs i.castSucc)
      rlStepState M x prev (decide ((xs ⟨t, Nat.lt_succ_self t⟩).val = 1))

private theorem rlStepState_det (M : RLMachine) (x : Word) (pc : Nat) (regs : Nat → Nat)
    (ins : LSInstr) (coin : Bool) (hget : M.prog[pc]? = some (.det ins)) :
    rlStepState M x (pc, regs) coin =
      lsExecInstr M.prog.length M.numRegs (lsRegBound M.spaceExp x.length) x pc regs ins := by
  dsimp only [rlStepState]
  rw [hget]

private theorem rlStepState_coinBranch (M : RLMachine) (x : Word) (pc : Nat) (regs : Nat → Nat)
    (n0 n1 : Nat) (coin : Bool) (hget : M.prog[pc]? = some (.coinBranch n0 n1)) :
    rlStepState M x (pc, regs) coin =
      (if (if coin then n1 else n0) < M.prog.length then
        (if coin then n1 else n0) else pc, regs) := by
  dsimp only [rlStepState]
  rw [hget]

private theorem rlStepState_halt_eq (M : RLMachine) (x : Word) (pc : Nat) (regs : Nat → Nat)
    (b coin : Bool) (hget : M.prog[pc]? = some (.det (.halt b))) :
    rlStepState M x (pc, regs) coin = (pc, regs) := by
  dsimp only [rlStepState]
  rw [hget]
  rfl

private theorem rlWalkState_halt_absorbing (M : RLMachine) (x : Word) (pc : Nat)
    (regs : Nat → Nat) (b : Bool) (hget : M.prog[pc]? = some (.det (.halt b))) :
    ∀ (k : Nat) (xs : Fin k → Fin 2), rlWalkState M x (pc, regs) k xs = (pc, regs)
  | 0, _ => rfl
  | k + 1, xs => by
      have ih := rlWalkState_halt_absorbing M x pc regs b hget k (fun i => xs i.castSucc)
      dsimp only [rlWalkState]
      rw [ih, rlStepState_halt_eq M x pc regs b _ hget]

private theorem rlWalkState_step_det (M : RLMachine) (x : Word) (st0 : Nat × (Nat → Nat))
    (t : Nat) (ys : Fin (t + 1) → Fin 2) (pc : Nat) (regs : Nat → Nat) (ins : LSInstr)
    (hprev : rlWalkState M x st0 t (fun i => ys i.castSucc) = (pc, regs))
    (hget : M.prog[pc]? = some (.det ins)) :
    rlWalkState M x st0 (t + 1) ys =
      lsExecInstr M.prog.length M.numRegs (lsRegBound M.spaceExp x.length) x pc regs ins := by
  change rlStepState M x (rlWalkState M x st0 t (fun i => ys i.castSucc)) _ = _
  rw [hprev, rlStepState_det M x pc regs ins _ hget]

private theorem rlStepState_valid (M : RLMachine) (_hM : M.WellFormed) (x : Word)
    {pc : Nat} (hpc : pc < M.prog.length)
    {regs : Nat → Nat} (hregs : ValidRegs (lsRegBound M.spaceExp x.length) M.numRegs regs)
    (coin : Bool) :
    let st' := rlStepState M x (pc, regs) coin
    st'.1 < M.prog.length ∧ ValidRegs (lsRegBound M.spaceExp x.length) M.numRegs st'.2 := by
  have hB := lsRegBound_pos M.spaceExp x.length
  dsimp only [rlStepState]
  cases hget : M.prog[pc]? with
  | none => exact ⟨hpc, hregs⟩
  | some ri =>
      cases ri with
      | det ins => exact lsExecInstr_valid hB x hpc hregs ins
      | coinBranch n0 n1 =>
          dsimp only
          split_ifs <;> exact ⟨‹_›, hregs⟩

private theorem rlWalkState_valid (M : RLMachine) (hM : M.WellFormed) (x : Word)
    {pc : Nat} (hpc : pc < M.prog.length)
    {regs : Nat → Nat} (hregs : ValidRegs (lsRegBound M.spaceExp x.length) M.numRegs regs) :
    ∀ (t : Nat) (xs : Fin t → Fin 2),
      (rlWalkState M x (pc, regs) t xs).1 < M.prog.length ∧
      ValidRegs (lsRegBound M.spaceExp x.length) M.numRegs (rlWalkState M x (pc, regs) t xs).2
  | 0, _ => ⟨hpc, hregs⟩
  | t + 1, xs => by
      have ih := rlWalkState_valid M hM x hpc hregs t (fun i => xs i.castSucc)
      exact rlStepState_valid M hM x ih.1 ih.2 _

private theorem walkStep_rlStep1_eq_encodeCfg (M : RLMachine) (hM : M.WellFormed) (x : Word) :
    ∀ (t : Nat) (xs : Fin t → Fin 2),
      (walkStep (boolStepToFin2 (rlStep1 M hM x))
        ⟨0, M.configCount_pos hM x.length⟩ t xs).val =
      encodeCfg (lsRegBound M.spaceExp x.length) M.numRegs
        (rlWalkState M x (0, zeroRegs) t xs).1
        (rlWalkState M x (0, zeroRegs) t xs).2
  | 0, _ => by
      dsimp only [walkStep, rlWalkState]
      exact (encodeCfg_zero _ _).symm
  | t + 1, xs => by
      have hB := lsRegBound_pos M.spaceExp x.length
      have ih := walkStep_rlStep1_eq_encodeCfg M hM x t (fun i => xs i.castSucc)
      have hv := rlWalkState_valid M hM x hM.1 (validRegs_zeroRegs hB) t (fun i => xs i.castSucc)
      dsimp only [walkStep, boolStepToFin2, rlWalkState, rlStep1]
      rw [ih, pcOf_encodeCfg hB, decodeRegs_encodeCfg hB _ _ hv.2]
      rfl

private theorem rlWalkState_add (M : RLMachine) (x : Word) (st : Nat × (Nat → Nat))
    (t1 t2 : Nat) (xs : Fin (t1 + t2) → Fin 2) :
    rlWalkState M x st (t1 + t2) xs =
      rlWalkState M x (rlWalkState M x st t1 (fun i => xs ⟨i.val, by omega⟩)) t2
        (fun j => xs ⟨t1 + j.val, by omega⟩) := by
  induction t2 with
  | zero =>
      dsimp only [rlWalkState]
      congr 1
  | succ t2 ih =>
      have h1 : rlWalkState M x st (t1 + (t2 + 1)) xs =
          rlStepState M x (rlWalkState M x st (t1 + t2) (fun i => xs ⟨i.val, by omega⟩))
            (decide ((xs ⟨t1 + t2, by omega⟩).val = 1)) := rfl
      rw [h1, ih (fun i => xs ⟨i.val, by omega⟩)]
      rfl

private def safeTarget2 (base len i nxt : Nat) : Nat :=
  if nxt < len then base + 3 * nxt else base + 3 * i

private def compilePassInst (base rAcc rTimer rOldB rScratch padPc len i : Nat) :
    RLInstr → List RLInstr
  | .det ins =>
      let s0 : RLInstr := .det (.inc rTimer (base + 3 * i + 1))
      let nxt2 := base + 3 * i + 2
      match ins with
      | .setConst d v nxt =>
          [s0, .det (.setConst d v nxt2), .det (.divMod rScratch d d rOldB (safeTarget2 base len i nxt))]
      | .setLen d nxt =>
          [s0, .det (.setLen d nxt2), .det (.divMod rScratch d d rOldB (safeTarget2 base len i nxt))]
      | .copy d s nxt =>
          [s0, .det (.copy d s nxt2), .det (.divMod rScratch d d rOldB (safeTarget2 base len i nxt))]
      | .inc d nxt =>
          [s0, .det (.inc d nxt2), .det (.divMod rScratch d d rOldB (safeTarget2 base len i nxt))]
      | .dec d nxt =>
          [s0, .det (.dec d nxt2), .det (.divMod rScratch d d rOldB (safeTarget2 base len i nxt))]
      | .add d a b nxt =>
          [s0, .det (.add d a b nxt2), .det (.divMod rScratch d d rOldB (safeTarget2 base len i nxt))]
      | .mul d a b nxt =>
          [s0, .det (.mul d a b nxt2), .det (.divMod rScratch d d rOldB (safeTarget2 base len i nxt))]
      | .divMod q rm a b nxt =>
          [s0, .det (.divMod q rm a b nxt2),
           .det (.branchEq rTimer rTimer (safeTarget2 base len i nxt) (safeTarget2 base len i nxt))]
      | .branchEq a b n1 n2 =>
          [s0, .det (.branchEq rTimer rTimer nxt2 nxt2),
           .det (.branchEq a b (safeTarget2 base len i n1) (safeTarget2 base len i n2))]
      | .branchLt a b n1 n2 =>
          [s0, .det (.branchEq rTimer rTimer nxt2 nxt2),
           .det (.branchLt a b (safeTarget2 base len i n1) (safeTarget2 base len i n2))]
      | .branchInput a n1 n0 =>
          [s0, .det (.branchEq rTimer rTimer nxt2 nxt2),
           .det (.branchInput a (safeTarget2 base len i n1) (safeTarget2 base len i n0))]
      | .halt b =>
          [s0, .det (.setConst rAcc (if b then 1 else 0) nxt2), .det (.branchEq rTimer rTimer padPc padPc)]
  | .coinBranch n0 n1 =>
      [.det (.inc rTimer (base + 3 * i + 1)), .det (.branchEq rTimer rTimer (base + 3 * i + 2) (base + 3 * i + 2)),
       .coinBranch (safeTarget2 base len i n0) (safeTarget2 base len i n1)]

private theorem compilePassInst_length (base rAcc rTimer rOldB rScratch padPc len i : Nat)
    (ri : RLInstr) :
    (compilePassInst base rAcc rTimer rOldB rScratch padPc len i ri).length = 3 := by
  cases ri with
  | det ins => cases ins <;> rfl
  | coinBranch _ _ => rfl

private def compilePassBody (M : RLMachine) (base rAcc rTimer rOldB rScratch padPc : Nat) :
    List RLInstr :=
  (List.range M.prog.length).flatMap fun i =>
    compilePassInst base rAcc rTimer rOldB rScratch padPc M.prog.length i
      (M.prog[i]?.getD (.det (.halt false)))

private def compilePadLoop (rTimer rLim padPc : Nat) : List RLInstr :=
  [.det (.branchLt rTimer rLim (padPc + 1) (padPc + 3)),
   .det (.inc rTimer (padPc + 2)),
   .det (.branchEq rTimer rTimer padPc padPc)]

private def compilePass (M : RLMachine) (base rAcc rTimer rOldB rScratch rLim : Nat) :
    List RLInstr :=
  let padPc := base + 3 * M.prog.length
  compilePassBody M base rAcc rTimer rOldB rScratch padPc ++ compilePadLoop rTimer rLim padPc

private theorem compilePassBody_length (M : RLMachine)
    (base rAcc rTimer rOldB rScratch padPc : Nat) :
    (compilePassBody M base rAcc rTimer rOldB rScratch padPc).length = 3 * M.prog.length := by
  unfold compilePassBody
  rw [List.length_flatMap]
  have heq : ((List.range M.prog.length).map fun i =>
      (compilePassInst base rAcc rTimer rOldB rScratch padPc M.prog.length i
        (M.prog[i]?.getD (.det (.halt false)))).length) =
      List.replicate M.prog.length 3 := by
    apply List.ext_getElem (by simp)
    intro i _ _
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    exact compilePassInst_length _ _ _ _ _ _ _ _ _
  rw [heq, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

private theorem compilePass_length (M : RLMachine)
    (base rAcc rTimer rOldB rScratch rLim : Nat) :
    (compilePass M base rAcc rTimer rOldB rScratch rLim).length = 3 * M.prog.length + 3 := by
  unfold compilePass compilePadLoop
  rw [List.length_append, compilePassBody_length]
  rfl

private theorem rlWalkState_cast (M : RLMachine) (x : Word) (st : Nat × (Nat → Nat))
    {t1 t2 : Nat} (h : t1 = t2) (ys : Fin t1 → Fin 2) :
    rlWalkState M x st t1 ys = rlWalkState M x st t2 (fun i => ys ⟨i.val, h.symm ▸ i.isLt⟩) := by
  subst h; rfl

private theorem rlWalkState_congr_time (M : RLMachine) (x : Word) (st : Nat × (Nat → Nat))
    {t1 t2 : Nat} (h : t1 = t2) (ys1 : Fin t1 → Fin 2) (ys2 : Fin t2 → Fin 2)
    (hys : ∀ i (hi : i < t1), ys1 ⟨i, hi⟩ = ys2 ⟨i, h ▸ hi⟩) :
    rlWalkState M x st t1 ys1 = rlWalkState M x st t2 ys2 := by
  subst h; congr 1; funext i; exact hys i.val i.isLt

private theorem flatMap_fixed3_getElem {α : Type} (n : Nat) (f : Nat → List α)
    (hlen : ∀ i, (f i).length = 3) :
    ∀ (i : Nat), i < n → ∀ (k : Nat), k < 3 →
      let xs := (List.range n).flatMap f;
      let fi := f i;
      xs[3 * i + k]? = fi[k]? := by
  have haux : ∀ (m : Nat), ∀ (j : Nat), j < m → ∀ (k : Nat), k < 3 →
      let xm := (List.range m).flatMap f;
      let fj := f j;
      xm[3 * j + k]? = fj[k]? := by
    intro m
    induction m with
    | zero => intro j hj; omega
    | succ m ih =>
        intro j hj k hk
        dsimp only
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have hlen_pre : ((List.range m).flatMap f).length = 3 * m := by
          rw [List.length_flatMap]
          have hrep : ((List.range m).map fun q => (f q).length) = List.replicate m 3 := by
            apply List.ext_getElem (by simp)
            intro a _ _; simp [hlen a]
          rw [hrep, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
        by_cases hjm : j < m
        · have hidx : 3 * j + k < ((List.range m).flatMap f).length := by omega
          rw [List.getElem?_append_left hidx]
          exact ih j hjm k hk
        · have heq : j = m := by omega
          subst heq
          have hle : ((List.range j).flatMap f).length ≤ 3 * j + k := by omega
          rw [List.getElem?_append_right hle, hlen_pre, Nat.add_sub_cancel_left]
  exact fun i hi k hk => haux n i hi k hk

private def bplSetupOldB (r spaceExp : Nat) : List RLInstr :=
  [.det (.setLen (r + 3) 1), .det (.inc (r + 3) 2), .det (.inc (r + 3) 3),
   .det (.setConst (r + 2) 1 4)] ++
  (List.range spaceExp).map (fun i => .det (.mul (r + 2) (r + 2) (r + 3) (5 + i)))

private def bplSetupLim (r spaceExp timeCoeff timeExp : Nat) : List RLInstr :=
  let b1 := 4 + spaceExp
  [.det (.setConst (r + 1) timeCoeff (b1 + 1))] ++
  (List.range timeExp).map (fun i => .det (.mul (r + 1) (r + 1) (r + 3) (b1 + 2 + i))) ++
  [.det (.inc (r + 1) (b1 + 2 + timeExp))]

private def bplSetupProg (M : RLMachine) : List RLInstr :=
  bplSetupOldB M.numRegs M.spaceExp ++ bplSetupLim M.numRegs M.spaceExp M.timeCoeff M.timeExp

private def bplResetProg (r p1Exit : Nat) : List RLInstr :=
  (List.range r).map (fun j => .det (.setConst j 0 (p1Exit + j + 1))) ++
  [.det (.setConst r 0 (p1Exit + r + 1))]

private def bplFinishProg (rScratch rAcc1 rAcc2 p2Exit : Nat) : List RLInstr :=
  [.det (.setConst rScratch 1 (p2Exit + 1)),
   .det (.branchEq rAcc1 rScratch (p2Exit + 3) (p2Exit + 2)),
   .det (.branchEq rAcc2 rScratch (p2Exit + 3) (p2Exit + 4)),
   .det (.halt true),
   .det (.halt false)]

private theorem bplSetupOldB_length (r s : Nat) : (bplSetupOldB r s).length = 4 + s := by
  simp [bplSetupOldB]; omega

private theorem bplSetupLim_length (r s c e : Nat) : (bplSetupLim r s c e).length = 2 + e := by
  simp [bplSetupLim]; omega

private theorem bplSetupProg_length (M : RLMachine) :
    (bplSetupProg M).length = 6 + M.spaceExp + M.timeExp := by
  simp [bplSetupProg, bplSetupOldB_length, bplSetupLim_length]; omega

private theorem bplResetProg_length (r p : Nat) : (bplResetProg r p).length = r + 1 := by
  simp [bplResetProg]

private theorem bplFinishProg_length (a b c p : Nat) : (bplFinishProg a b c p).length = 5 := rfl

private abbrev bplP1Base (M : RLMachine) : Nat := 6 + M.spaceExp + M.timeExp
private abbrev bplP1Exit (M : RLMachine) : Nat := bplP1Base M + (3 * M.prog.length + 3)
private abbrev bplP2Base (M : RLMachine) : Nat := bplP1Exit M + (M.numRegs + 1)
private abbrev bplP2Exit (M : RLMachine) : Nat := bplP2Base M + (3 * M.prog.length + 3)

private def bplBoostMachine (M : RLMachine) : RLMachine :=
  let r := M.numRegs
  { numRegs := r + 6
    spaceExp := M.spaceExp + M.timeCoeff + M.timeExp + 3
    timeCoeff := 7 * M.timeCoeff + M.spaceExp + M.timeExp + r + 30
    timeExp := M.timeExp
    prog := bplSetupProg M ++ compilePass M (bplP1Base M) (r + 4) r (r + 2) (r + 3) (r + 1) ++
      bplResetProg r (bplP1Exit M) ++ compilePass M (bplP2Base M) (r + 5) r (r + 2) (r + 3) (r + 1) ++
      bplFinishProg (r + 3) (r + 4) (r + 5) (bplP2Exit M) }

private theorem bplBoostMachine_prog_length (M : RLMachine) :
    (bplBoostMachine M).prog.length = bplP2Exit M + 5 := by
  dsimp only [bplBoostMachine, bplP2Exit, bplP2Base, bplP1Exit, bplP1Base]
  simp only [List.length_append, bplSetupProg_length, compilePass_length, bplResetProg_length,
    bplFinishProg_length]

private theorem safeTarget2_lt {base len i nxt lim : Nat} (hi : i < len)
    (hbase : base + 3 * len + 3 < lim) : safeTarget2 base len i nxt < lim := by
  dsimp only [safeTarget2]; split_ifs <;> omega

private theorem compilePass_valid (M : RLMachine) (hM : M.WellFormed)
    (base rAcc rTimer rOldB rScratch rLim lim : Nat)
    (hbase : base + 3 * M.prog.length + 3 < lim)
    (hrAcc : rAcc < M.numRegs + 6) (hrTimer : rTimer < M.numRegs + 6)
    (hrLim : rLim < M.numRegs + 6) (hrOldB : rOldB < M.numRegs + 6)
    (hrScratch : rScratch < M.numRegs + 6) :
    ∀ ins ∈ compilePass M base rAcc rTimer rOldB rScratch rLim,
      ins.valid (M.numRegs + 6) lim = true := by
  intro ins hins
  dsimp only [compilePass, compilePassBody, compilePadLoop] at hins
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hins
  rcases hins with ⟨i, hi, hi_mem⟩ | hpad
  · have hi_valid := hM.2.2.2 _ (List.getElem_mem hi)
    cases hri : M.prog[i] with
    | coinBranch n0 n1 =>
        rw [List.getElem?_eq_getElem hi, hri] at hi_mem
        rw [hri] at hi_valid
        simp only [compilePassInst, Option.getD_some, List.mem_cons, List.not_mem_nil,
          or_false] at hi_mem
        rcases hi_mem with rfl | rfl | rfl
        · simp only [RLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq]; omega
        · simp only [RLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq]; omega
        · exact Bool.and_intro (decide_eq_true (safeTarget2_lt hi hbase))
            (decide_eq_true (safeTarget2_lt hi hbase))
    | det ins0 =>
        rw [List.getElem?_eq_getElem hi, hri] at hi_mem
        rw [hri] at hi_valid
        cases ins0 <;>
          simp only [compilePassInst, Option.getD_some, List.mem_cons, List.not_mem_nil,
            or_false] at hi_mem <;>
          simp only [RLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hi_valid <;>
          · rcases hi_mem with rfl | rfl | rfl
            all_goals
              (simp only [RLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq];
               try omega)
            all_goals (dsimp only [safeTarget2]; split_ifs <;> omega)
  · rcases hpad with rfl | rfl | rfl <;>
      (simp only [RLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq]; omega)

private theorem bplBoostMachine_wf {M : RLMachine} (hM : M.WellFormed) :
    (bplBoostMachine M).WellFormed := by
  have hlen := bplBoostMachine_prog_length M
  refine ⟨by rw [hlen]; dsimp only [bplP2Exit, bplP2Base, bplP1Exit, bplP1Base]; omega,
    by dsimp [bplBoostMachine]; omega, by dsimp [bplBoostMachine]; omega, fun ins hins => ?_⟩
  rw [hlen]
  dsimp only [bplBoostMachine] at hins ⊢
  simp only [List.mem_append] at hins
  rcases hins with (((hsetup | hp1) | hreset) | hp2) | hfin
  · dsimp only [bplSetupProg, bplSetupOldB, bplSetupLim] at hsetup
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hsetup
    rcases hsetup with ((rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩) | ((rfl | ⟨i, hi, rfl⟩) | rfl) <;>
      (simp only [RLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq,
        bplP2Exit, bplP2Base, bplP1Exit, bplP1Base]; omega)
  · exact compilePass_valid M hM (bplP1Base M) (M.numRegs + 4) M.numRegs (M.numRegs + 2)
      (M.numRegs + 3) (M.numRegs + 1) (bplP2Exit M + 5)
      (by dsimp only [bplP2Exit, bplP2Base, bplP1Exit, bplP1Base]; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) ins hp1
  · dsimp only [bplResetProg] at hreset
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hreset
    rcases hreset with ⟨j, hj, rfl⟩ | rfl <;>
      (simp only [RLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq,
        bplP2Exit, bplP2Base, bplP1Exit, bplP1Base]; omega)
  · exact compilePass_valid M hM (bplP2Base M) (M.numRegs + 5) M.numRegs (M.numRegs + 2)
      (M.numRegs + 3) (M.numRegs + 1) (bplP2Exit M + 5)
      (by dsimp only [bplP2Exit, bplP2Base, bplP1Exit, bplP1Base]; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) ins hp2
  · dsimp only [bplFinishProg] at hfin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfin
    rcases hfin with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [RLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq,
        bplP2Exit, bplP2Base, bplP1Exit, bplP1Base]; try omega)

private theorem bplBoostMachine_setup_getElem (M : RLMachine) {i : Nat} (hi : i < bplP1Base M) :
    let p := bplSetupProg M; (bplBoostMachine M).prog[i]? = p[i]? := by
  dsimp only [bplBoostMachine]; simp only [List.append_assoc]
  exact List.getElem?_append_left (by rw [bplSetupProg_length]; dsimp only [bplP1Base] at hi; exact hi)

private theorem bplBoostMachine_pass_getElem (M : RLMachine) (isPass2 : Bool) {idx : Nat}
    (hi : idx < 3 * M.prog.length + 3) :
    let off := if isPass2 then bplP2Base M else bplP1Base M
    let outReg := if isPass2 then M.numRegs + 5 else M.numRegs + 4
    let cp := compilePass M off outReg M.numRegs (M.numRegs + 2) (M.numRegs + 3) (M.numRegs + 1)
    (bplBoostMachine M).prog[off + idx]? = cp[idx]? := by
  cases isPass2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [bplBoostMachine]
  · rw [List.getElem?_append_left (by
        simp [bplSetupProg_length, compilePass_length, bplResetProg_length, bplP1Base]; omega),
      List.getElem?_append_left (by
        simp [bplSetupProg_length, compilePass_length, bplResetProg_length, bplP1Base]; omega),
      List.getElem?_append_left (by simp [bplSetupProg_length, compilePass_length, bplP1Base]; omega),
      List.getElem?_append_right (by rw [bplSetupProg_length]; dsimp only [bplP1Base]; omega), bplSetupProg_length]
    dsimp only [bplP1Base]; rw [Nat.add_sub_cancel_left]
  · rw [List.getElem?_append_left (by
        simp [bplSetupProg_length, compilePass_length, bplResetProg_length, bplP2Base, bplP1Exit, bplP1Base]; omega),
      List.getElem?_append_right (by
        simp [bplSetupProg_length, compilePass_length, bplResetProg_length, bplP2Base, bplP1Exit, bplP1Base]; omega)]
    simp only [List.length_append, bplSetupProg_length, compilePass_length, bplResetProg_length,
      bplP2Base, bplP1Exit, bplP1Base, Nat.add_assoc]; congr 1; omega

private theorem bplBoostMachine_reset_getElem (M : RLMachine) {j : Nat} (hj : j < M.numRegs + 1) :
    let rp := bplResetProg M.numRegs (bplP1Exit M); (bplBoostMachine M).prog[bplP1Exit M + j]? = rp[j]? := by
  dsimp only [bplBoostMachine]
  rw [List.getElem?_append_left (by
      simp [bplSetupProg_length, compilePass_length, bplResetProg_length, bplP1Exit, bplP1Base]; omega),
    List.getElem?_append_left (by
      simp [bplSetupProg_length, compilePass_length, bplResetProg_length, bplP1Exit, bplP1Base]; omega),
    List.getElem?_append_right (by simp [bplSetupProg_length, compilePass_length, bplP1Exit, bplP1Base])]
  simp only [List.length_append, bplSetupProg_length, compilePass_length, bplP1Exit, bplP1Base, Nat.add_sub_cancel_left]

private theorem bplBoostMachine_finish_getElem (M : RLMachine) {j : Nat} (hj : j < 5) :
    let fp := bplFinishProg (M.numRegs + 3) (M.numRegs + 4) (M.numRegs + 5) (bplP2Exit M)
    (bplBoostMachine M).prog[bplP2Exit M + j]? = fp[j]? := by
  dsimp only [bplBoostMachine]
  rw [List.getElem?_append_right (by
    simp [bplSetupProg_length, compilePass_length, bplResetProg_length, bplP2Exit, bplP2Base,
      bplP1Exit, bplP1Base]; omega)]
  simp only [List.length_append, bplSetupProg_length, compilePass_length, bplResetProg_length]
  congr 1; dsimp only [bplP2Exit, bplP2Base, bplP1Exit, bplP1Base]; omega

/-- Base-`n + 2` exponential dominance `c ≤ (n + 2) ^ c`. -/
theorem pow_add_two_ge_coeff (c n : Nat) : c ≤ (n + 2) ^ c := by
  have h2 : c ≤ 2 ^ c := by
    induction c with
    | zero => decide
    | succ c ih => rw [Nat.pow_succ]; have hpos : 1 ≤ 2 ^ c := Nat.pow_pos (by decide); omega
  exact le_trans h2 (Nat.pow_le_pow_left (by omega) c)

private theorem bpl_time_lt_space (M : RLMachine) (n : Nat) :
    3 * M.timeBound n + 4 < lsRegBound (M.spaceExp + M.timeCoeff + M.timeExp + 3) n := by
  dsimp only [RLMachine.timeBound, lsRegBound]
  have hc : M.timeCoeff ≤ (n + 2) ^ M.timeCoeff := pow_add_two_ge_coeff M.timeCoeff n
  have hT : M.timeCoeff * (n + 2) ^ M.timeExp ≤ (n + 2) ^ (M.timeCoeff + M.timeExp) := by
    rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hc
  have hbase : 8 ≤ (n + 2) ^ 3 :=
    calc 8 = 2 ^ 3 := rfl
      _ ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h1 : 1 ≤ (n + 2) ^ (M.timeCoeff + M.timeExp) := Nat.pow_pos (by omega)
  have h3 : 3 * (M.timeCoeff * (n + 2) ^ M.timeExp) + 4 < (n + 2) ^ (M.timeCoeff + M.timeExp + 3) := by
    rw [Nat.pow_add]; nlinarith
  have hmono : (n + 2) ^ (M.timeCoeff + M.timeExp + 3) ≤
      (n + 2) ^ (M.spaceExp + M.timeCoeff + M.timeExp + 3) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem bpl_two_complement_bound (p : ℚ) (hp1 : p ≤ 1) :
    ((1 : ℚ) / 2 ≤ p → (2 : ℚ) / 3 ≤ 1 - (1 - p) ^ 2) ∧
    (p = 0 → 1 - (1 - p) ^ 2 ≤ (1 : ℚ) / 3) := by
  constructor
  · intro hp; have h1 : 1 - p ≤ 1 / 2 := by linarith
    have h2 : 0 ≤ 1 - p := by linarith
    have hsq : (1 - p) ^ 2 ≤ 1 / 4 := by nlinarith
    linarith
  · intro hp; subst hp; norm_num

private theorem bpl_reg_lt {M : RLMachine} {j : Nat} (hj : j < M.numRegs + 6) :
    j < (bplBoostMachine M).numRegs := hj

private theorem bpl_setup_exec (M : RLMachine) (hM : M.WellFormed) (x : Word)
    (xs : Fin (bplP1Base M) → Fin 2) :
    let M2 := bplBoostMachine M; let B2 := lsRegBound M2.spaceExp x.length
    let r := M.numRegs; let T := M.timeBound x.length
    let st := rlWalkState M2 x (0, zeroRegs) (bplP1Base M) xs
    st.1 = bplP1Base M ∧ ValidRegs B2 M2.numRegs st.2 ∧ (∀ j < r, st.2 j = 0) ∧
    st.2 r = 0 ∧ st.2 (r + 1) = T + 1 ∧ st.2 (r + 2) = lsRegBound M.spaceExp x.length ∧
    st.2 (r + 4) = 0 ∧ st.2 (r + 5) = 0 := by
  let M2 := bplBoostMachine M; let B2 := lsRegBound M2.spaceExp x.length
  let r := M.numRegs; let T := M.timeBound x.length
  have hM2r : M2.numRegs = r + 6 := rfl; have hB2 : 0 < B2 := lsRegBound_pos _ _
  have hlen := bplBoostMachine_prog_length M; have hT_lt : 3 * T + 4 < B2 := bpl_time_lt_space M x.length
  have hn2_lt : x.length + 2 < B2 :=
    lt_of_eq_of_lt (Nat.pow_one _).symm (Nat.pow_lt_pow_right (by omega) (by dsimp [M2, bplBoostMachine]; omega))
  have hOldB_lt : lsRegBound M.spaceExp x.length < B2 := by
    have := hM.2.2.1; dsimp [B2, lsRegBound, M2, bplBoostMachine]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hSetup_lt : ∀ i < bplP1Base M, let p := bplSetupProg M; M2.prog[i]? = p[i]? :=
    fun i hi => bplBoostMachine_setup_getElem M hi
  have hl1 : r + 1 < M2.numRegs := by rw [hM2r]; omega
  have hl2 : r + 2 < M2.numRegs := by rw [hM2r]; omega
  have hl3 : r + 3 < M2.numRegs := by rw [hM2r]; omega
  have hlenM2 : ∀ k < 7 + M.spaceExp + M.timeExp, k < M2.prog.length := fun k hk => by
    rw [hlen]; dsimp [bplP2Exit, bplP2Base, bplP1Exit, bplP1Base]; omega
  have hpref : ∀ (s : Nat) (_hs : s ≤ M.spaceExp) (ys : Fin (4 + s) → Fin 2),
      let st := rlWalkState M2 x (0, zeroRegs) (4 + s) ys
      st.1 = 4 + s ∧ ValidRegs B2 M2.numRegs st.2 ∧ (∀ j < r, st.2 j = 0) ∧ st.2 r = 0 ∧
      st.2 (r + 2) = (x.length + 2) ^ s ∧ st.2 (r + 3) = x.length + 2 ∧ st.2 (r + 4) = 0 ∧ st.2 (r + 5) = 0 := by
    intro s hs; induction s with
    | zero =>
        intro ys
        have hs1 := rlWalkState_step_det M2 x (0, zeroRegs) 0 (fun i => ys i.castSucc.castSucc.castSucc)
          0 zeroRegs (.setLen (r + 3) 1) rfl (hSetup_lt 0 (by dsimp [bplP1Base]; omega))
        dsimp only [lsExecInstr] at hs1; rw [ite_eq_left_iff.mpr (fun hn => absurd (hlenM2 1 (by omega)) hn)] at hs1
        have hs2 := rlWalkState_step_det M2 x (0, zeroRegs) 1 (fun i => ys i.castSucc.castSucc) _ _
          (.inc (r + 3) 2) hs1 (hSetup_lt 1 (by dsimp [bplP1Base]; omega))
        dsimp only [lsExecInstr] at hs2; rw [ite_eq_left_iff.mpr (fun hn => absurd (hlenM2 2 (by omega)) hn)] at hs2
        have hs3 := rlWalkState_step_det M2 x (0, zeroRegs) 2 (fun i => ys i.castSucc) _ _
          (.inc (r + 3) 3) hs2 (hSetup_lt 2 (by dsimp [bplP1Base]; omega))
        dsimp only [lsExecInstr] at hs3; rw [ite_eq_left_iff.mpr (fun hn => absurd (hlenM2 3 (by omega)) hn)] at hs3
        have hs4 := rlWalkState_step_det M2 x (0, zeroRegs) 3 ys _ _
          (.setConst (r + 2) 1 4) hs3 (hSetup_lt 3 (by dsimp [bplP1Base]; omega))
        dsimp only [lsExecInstr] at hs4; rw [ite_eq_left_iff.mpr (fun hn => absurd (hlenM2 4 (by omega)) hn)] at hs4
        rw [hs4]
        refine ⟨rfl, validRegs_updateReg hB2 (validRegs_updateReg hB2 (validRegs_updateReg hB2
          (validRegs_updateReg hB2 (validRegs_zeroRegs hB2) _ _) _ _) _ _) _ _,
          fun j hj => by
            dsimp; simp only [updateReg_ne (by omega : j ≠ r + 2), updateReg_ne (by omega : j ≠ r + 3)]; rfl,
          by dsimp; simp only [updateReg_ne (by omega : r ≠ r + 2), updateReg_ne (by omega : r ≠ r + 3)]; rfl,
          by dsimp; rw [updateReg_same hl2]; exact Nat.mod_eq_of_lt (by omega),
          by dsimp; rw [updateReg_ne (by omega : r + 3 ≠ r + 2), updateReg_same hl3, updateReg_same hl3,
            updateReg_same hl3, Nat.mod_eq_of_lt (show x.length < B2 by omega),
            Nat.mod_eq_of_lt (show x.length + 1 < B2 by omega)]; exact Nat.mod_eq_of_lt hn2_lt,
          by dsimp; simp only [updateReg_ne (by omega : r + 4 ≠ r + 2), updateReg_ne (by omega : r + 4 ≠ r + 3)]; rfl,
          by dsimp; simp only [updateReg_ne (by omega : r + 5 ≠ r + 2), updateReg_ne (by omega : r + 5 ≠ r + 3)]; rfl⟩
    | succ s ih =>
        intro ys; obtain ⟨hpc, hv, hj0, hr0, hpow, hbase, hacc1, hacc2⟩ := ih (by omega) (fun i => ys i.castSucc)
        have hm : M2.prog[4 + s]? = some (.det (.mul (r + 2) (r + 2) (r + 3) (5 + s))) := by
          rw [hSetup_lt (4 + s) (by dsimp [bplP1Base]; omega)]; dsimp only [bplSetupProg, bplSetupOldB]
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp),
            List.length_cons, List.length_cons, List.length_cons, List.length_singleton,
            Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range (by omega)]; rfl
        have hstep := rlWalkState_step_det M2 x (0, zeroRegs) (4 + s) ys _ _ _ (Prod.ext hpc rfl) hm
        dsimp only [lsExecInstr] at hstep; rw [ite_eq_left_iff.mpr (fun hn => absurd (hlenM2 _ (by omega)) hn)] at hstep
        have hpow_lt : (x.length + 2) ^ s * (x.length + 2) < B2 := by
          rw [← Nat.pow_succ]; exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hs) hOldB_lt
        rw [rlWalkState_congr_time M2 x (0, zeroRegs) (by omega : 4 + (s + 1) = 4 + s + 1) ys ys (fun _ _ => rfl),
          hstep]
        refine ⟨by omega, validRegs_updateReg hB2 hv _ _,
          fun j hj => by dsimp; rw [updateReg_ne (by omega)]; exact hj0 j hj,
          by dsimp; rw [updateReg_ne (by omega)]; exact hr0, ?_, by dsimp; rw [updateReg_ne (by omega)]; exact hbase,
          by dsimp; rw [updateReg_ne (by omega)]; exact hacc1, by dsimp; rw [updateReg_ne (by omega)]; exact hacc2⟩
        dsimp; rw [updateReg_same hl2, Nat.mod_eq_of_lt (lt_of_eq_of_lt (congrArg₂ (· * ·) hpow hbase) hpow_lt),
          Nat.pow_succ]; exact congrArg₂ (· * ·) hpow hbase
  let xsM : Fin (4 + M.spaceExp) → Fin 2 := fun i => xs ⟨i.val, by dsimp [bplP1Base]; omega⟩
  let xsC : Fin (4 + M.spaceExp + 1) → Fin 2 := fun i => xs ⟨i.val, by dsimp [bplP1Base]; omega⟩
  obtain ⟨hpc_m, hv_m, hj0_m, hr0_m, hpow_m, hbase_m, hacc1_m, hacc2_m⟩ := hpref M.spaceExp le_rfl xsM
  have hc_instr : M2.prog[4 + M.spaceExp]? = some (.det (.setConst (r + 1) M.timeCoeff (5 + M.spaceExp))) := by
    rw [hSetup_lt (4 + M.spaceExp) (by dsimp [bplP1Base]; omega)]; dsimp only [bplSetupProg]
    rw [List.getElem?_append_right (by rw [bplSetupOldB_length]), bplSetupOldB_length, Nat.sub_self]
    dsimp only [bplSetupLim]; rw [List.getElem?_append_left (by simp), List.getElem?_append_left (by simp),
      List.getElem?_cons_zero]; dsimp only [r]; congr 3; omega
  have hafter_c :
      let stc := rlWalkState M2 x (0, zeroRegs) (5 + M.spaceExp) (fun i => xs ⟨i.val, by dsimp [bplP1Base]; omega⟩)
      stc.1 = 5 + M.spaceExp ∧ ValidRegs B2 M2.numRegs stc.2 ∧ (∀ j < r, stc.2 j = 0) ∧
      stc.2 r = 0 ∧ stc.2 (r + 1) = M.timeCoeff ∧ stc.2 (r + 2) = lsRegBound M.spaceExp x.length ∧
      stc.2 (r + 3) = x.length + 2 ∧ stc.2 (r + 4) = 0 ∧ stc.2 (r + 5) = 0 := by
    have hstep_c := rlWalkState_step_det M2 x (0, zeroRegs) (4 + M.spaceExp) xsC _ _ _ (Prod.ext hpc_m rfl) hc_instr
    dsimp only [lsExecInstr] at hstep_c; rw [ite_eq_left_iff.mpr (fun hn => absurd (hlenM2 _ (by omega)) hn)] at hstep_c
    have htc_lt : M.timeCoeff < B2 :=
      lt_of_le_of_lt (by have : M.timeCoeff ≤ T := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)); omega) hT_lt
    dsimp only; rw [rlWalkState_congr_time M2 x (0, zeroRegs)
      (by omega : 5 + M.spaceExp = 4 + M.spaceExp + 1) _ xsC (fun _ _ => rfl), hstep_c]
    change _ ∧ ValidRegs B2 M2.numRegs (updateReg M2.numRegs B2 (rlWalkState M2 x (0, zeroRegs)
      (4 + M.spaceExp) xsM).2 (r + 1) M.timeCoeff) ∧ _
    refine ⟨rfl, validRegs_updateReg hB2 hv_m _ _,
      fun j hj => by dsimp; rw [updateReg_ne (by omega)]; exact hj0_m j hj,
      by dsimp; rw [updateReg_ne (by omega)]; exact hr0_m,
      by dsimp; rw [updateReg_same hl1]; exact Nat.mod_eq_of_lt htc_lt,
      by dsimp; rw [updateReg_ne (by omega)]; exact hpow_m, by dsimp; rw [updateReg_ne (by omega)]; exact hbase_m,
      by dsimp; rw [updateReg_ne (by omega)]; exact hacc1_m, by dsimp; rw [updateReg_ne (by omega)]; exact hacc2_m⟩
  have htloop : ∀ (s : Nat) (_hs : s ≤ M.timeExp) (ys : Fin (5 + M.spaceExp + s) → Fin 2),
      (∀ i : Fin (5 + M.spaceExp + s), ys i = xs ⟨i.val, by dsimp [bplP1Base]; omega⟩) →
      let st := rlWalkState M2 x (0, zeroRegs) (5 + M.spaceExp + s) ys
      st.1 = 5 + M.spaceExp + s ∧ ValidRegs B2 M2.numRegs st.2 ∧ (∀ j < r, st.2 j = 0) ∧
      st.2 r = 0 ∧ st.2 (r + 1) = M.timeCoeff * (x.length + 2) ^ s ∧ st.2 (r + 2) = lsRegBound M.spaceExp x.length ∧
      st.2 (r + 3) = x.length + 2 ∧ st.2 (r + 4) = 0 ∧ st.2 (r + 5) = 0 := by
    intro s hs; induction s with
    | zero =>
        intro ys hys; obtain rfl : ys = fun i => xs ⟨i.val, by dsimp [bplP1Base]; omega⟩ := funext hys
        simpa only [Nat.add_zero, Nat.pow_zero, Nat.mul_one] using hafter_c
    | succ s ih =>
        intro ys hys; obtain ⟨hpc, hv, hj0, hr0, hpow, hrold, hbase, hacc1, hacc2⟩ :=
          ih (by omega) (fun i => ys i.castSucc) (fun i => hys _)
        have hm : M2.prog[5 + M.spaceExp + s]? =
            some (.det (.mul (r + 1) (r + 1) (r + 3) (6 + M.spaceExp + s))) := by
          rw [hSetup_lt (5 + M.spaceExp + s) (by dsimp [bplP1Base]; omega)]; dsimp only [bplSetupProg]
          rw [List.getElem?_append_right (by rw [bplSetupOldB_length]; omega), bplSetupOldB_length,
            show 5 + M.spaceExp + s - (4 + M.spaceExp) = 1 + s by omega]
          dsimp only [bplSetupLim, r]; rw [List.getElem?_append_left (by simp; omega),
            List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left,
            List.getElem?_map, List.getElem?_range (by omega)]; dsimp [Option.map]; congr 3; omega
        have hstep := rlWalkState_step_det M2 x (0, zeroRegs) (5 + M.spaceExp + s) ys _ _ _ (Prod.ext hpc rfl) hm
        dsimp only [lsExecInstr] at hstep; rw [ite_eq_left_iff.mpr (fun hn => absurd (hlenM2 _ (by omega)) hn)] at hstep
        have hprod_lt : M.timeCoeff * (x.length + 2) ^ s * (x.length + 2) < B2 := by
          rw [Nat.mul_assoc, ← Nat.pow_succ]
          have hle : M.timeCoeff * (x.length + 2) ^ s.succ ≤ T :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hs)
          omega
        rw [rlWalkState_congr_time M2 x (0, zeroRegs)
          (by omega : 5 + M.spaceExp + (s + 1) = 5 + M.spaceExp + s + 1) ys ys (fun _ _ => rfl), hstep]
        refine ⟨by omega, validRegs_updateReg hB2 hv _ _,
          fun j hj => by dsimp; rw [updateReg_ne (by omega)]; exact hj0 j hj,
          by dsimp; rw [updateReg_ne (by omega)]; exact hr0, ?_, by dsimp; rw [updateReg_ne (by omega)]; exact hrold,
          by dsimp; rw [updateReg_ne (by omega)]; exact hbase, by dsimp; rw [updateReg_ne (by omega)]; exact hacc1,
          by dsimp; rw [updateReg_ne (by omega)]; exact hacc2⟩
        dsimp; rw [updateReg_same hl1, Nat.mod_eq_of_lt (lt_of_eq_of_lt (congrArg₂ (· * ·) hpow hbase) hprod_lt),
          Nat.pow_succ, ← Nat.mul_assoc]; exact congrArg₂ (· * ·) hpow hbase
  let xsE : Fin (5 + M.spaceExp + M.timeExp) → Fin 2 := fun i => xs ⟨i.val, by dsimp [bplP1Base]; omega⟩
  let xsF : Fin (5 + M.spaceExp + M.timeExp + 1) → Fin 2 := fun i => xs ⟨i.val, by dsimp [bplP1Base]; omega⟩
  obtain ⟨hpc_e, hv_e, hj0_e, hr0_e, hpow_e, hrold_e, _, hacc1_e, hacc2_e⟩ := htloop M.timeExp le_rfl xsE (fun _ => rfl)
  have hinc : M2.prog[5 + M.spaceExp + M.timeExp]? = some (.det (.inc (r + 1) (6 + M.spaceExp + M.timeExp))) := by
    rw [hSetup_lt (5 + M.spaceExp + M.timeExp) (by dsimp [bplP1Base]; omega)]; dsimp only [bplSetupProg]
    rw [List.getElem?_append_right (by rw [bplSetupOldB_length]; omega), bplSetupOldB_length,
      show 5 + M.spaceExp + M.timeExp - (4 + M.spaceExp) = 1 + M.timeExp by omega]
    dsimp only [bplSetupLim, r]; rw [List.getElem?_append_right (by simp), List.length_append,
      List.length_singleton, List.length_map, List.length_range, Nat.sub_self]
    dsimp only [List.getElem?_cons_zero]; congr 3; omega
  have hfinal := rlWalkState_step_det M2 x (0, zeroRegs) (5 + M.spaceExp + M.timeExp) xsF _ _ _
    (Prod.ext hpc_e rfl) hinc
  dsimp only [lsExecInstr] at hfinal; rw [ite_eq_left_iff.mpr (fun hn => absurd (hlenM2 _ (by omega)) hn)] at hfinal
  rw [show (fun i : Fin (5 + M.spaceExp + M.timeExp) => xsF i.castSucc) = xsE from rfl] at hfinal
  dsimp only; rw [rlWalkState_congr_time M2 x (0, zeroRegs)
    (by dsimp [bplP1Base]; omega : bplP1Base M = _) xs xsF (fun _ _ => rfl), hfinal]
  change _ ∧ ValidRegs B2 M2.numRegs (updateReg M2.numRegs B2 _ (r + 1) _) ∧ _
  have hT1_lt : T + 1 < B2 := by omega
  refine ⟨rfl, validRegs_updateReg hB2 hv_e _ _, fun j hj => by dsimp; rw [updateReg_ne (by omega)]; exact hj0_e j hj,
    by dsimp; rw [updateReg_ne (by omega)]; exact hr0_e, ?_,
    by dsimp; rw [updateReg_ne (by omega)]; exact hrold_e, by dsimp; rw [updateReg_ne (by omega)]; exact hacc1_e,
    by dsimp; rw [updateReg_ne (by omega)]; exact hacc2_e⟩
  dsimp; rw [updateReg_same hl1]
  exact (Nat.mod_eq_of_lt (lt_of_eq_of_lt (congrArg (· + 1) hpow_e) hT1_lt)).trans (congrArg (· + 1) hpow_e)

private theorem mod_dvd_regBound (e1 e2 : Nat) (hle : e1 ≤ e2) (n v : Nat) :
    (v % lsRegBound e2 n) % lsRegBound e1 n = v % lsRegBound e1 n :=
  Nat.mod_mod_of_dvd v (Nat.pow_dvd_pow (n + 2) hle)

private theorem mod_bound_absorb {e1 e2 n v : Nat} (hle : e1 ≤ e2) (hlt : e1 < e2) :
    ((v % lsRegBound e2 n) % lsRegBound e1 n) % lsRegBound e2 n = v % lsRegBound e1 n := by
  have hpos1 : 0 < lsRegBound e1 n := lsRegBound_pos e1 n
  have hltB : lsRegBound e1 n < lsRegBound e2 n := by
    dsimp only [lsRegBound]; exact Nat.pow_lt_pow_right (by omega) hlt
  rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ hpos1) hltB)]
  exact mod_dvd_regBound e1 e2 hle n v

private theorem bpl_mod3_regs (M : RLMachine) (x : Word) (regs : Nat → Nat)
    (otherAcc d k w : Nat) (hd : d < M.numRegs)
    (hother : otherAcc = M.numRegs + 4 ∨ otherAcc = M.numRegs + 5) (ht : regs M.numRegs = k)
    (hk1 : k + 1 < lsRegBound (bplBoostMachine M).spaceExp x.length)
    (hl : regs (M.numRegs + 1) = M.timeBound x.length + 1)
    (hb : regs (M.numRegs + 2) = lsRegBound M.spaceExp x.length) :
    let nr := (bplBoostMachine M).numRegs; let B2 := lsRegBound (bplBoostMachine M).spaceExp x.length
    let s1 := updateReg nr B2 regs M.numRegs (regs M.numRegs + 1); let s2 := updateReg nr B2 s1 d w
    let s3 := updateReg nr B2 (updateReg nr B2 s2 (M.numRegs + 3)
      (if s2 (M.numRegs + 2) = 0 then 0 else s2 d / s2 (M.numRegs + 2)))
      d (if s2 (M.numRegs + 2) = 0 then 0 else s2 d % s2 (M.numRegs + 2))
    s3 M.numRegs = k + 1 ∧ s3 (M.numRegs + 1) = M.timeBound x.length + 1 ∧
    s3 (M.numRegs + 2) = lsRegBound M.spaceExp x.length ∧ s3 otherAcc = regs otherAcc ∧
    ∀ j < M.numRegs, s3 j = if j = d then w % lsRegBound M.spaceExp x.length else regs j := by
  intro nr B2 s1 s2 s3
  have hr_lt : M.numRegs < nr := bpl_reg_lt (by omega)
  have hd_lt : d < nr := bpl_reg_lt (by omega)
  have hs2b : s2 (M.numRegs + 2) = lsRegBound M.spaceExp x.length := by
    dsimp only [s2, s1]
    rw [updateReg_ne (by omega : M.numRegs + 2 ≠ d), updateReg_ne (by omega : M.numRegs + 2 ≠ M.numRegs), hb]
  have hs2d : s2 d = w % B2 := by dsimp only [s2]; exact updateReg_same hd_lt s1
  have hBold_ne : lsRegBound M.spaceExp x.length ≠ 0 := (lsRegBound_pos _ _).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [s3, s2, s1]; rw [updateReg_ne (by omega : M.numRegs ≠ d),
      updateReg_ne (by omega : M.numRegs ≠ M.numRegs + 3), updateReg_ne (by omega : M.numRegs ≠ d),
      updateReg_same hr_lt, ht, Nat.mod_eq_of_lt hk1]
  · dsimp only [s3, s2, s1]; rw [updateReg_ne (by omega : M.numRegs + 1 ≠ d),
      updateReg_ne (by omega : M.numRegs + 1 ≠ M.numRegs + 3),
      updateReg_ne (by omega : M.numRegs + 1 ≠ d), updateReg_ne (by omega : M.numRegs + 1 ≠ M.numRegs), hl]
  · dsimp only [s3]; rw [updateReg_ne (by omega : M.numRegs + 2 ≠ d),
      updateReg_ne (by omega : M.numRegs + 2 ≠ M.numRegs + 3)]; exact hs2b
  · rcases hother with rfl | rfl <;> (dsimp only [s3, s2, s1]; rw [updateReg_ne (by omega : _ ≠ d),
      updateReg_ne (by omega : _ ≠ M.numRegs + 3), updateReg_ne (by omega : _ ≠ d),
      updateReg_ne (by omega : _ ≠ M.numRegs)])
  · intro j hj; by_cases hjd : j = d
    · subst hjd; dsimp only [s3]; rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn), updateReg_same hd_lt,
        hs2b, ite_eq_right_iff.mpr (fun h => absurd h hBold_ne), hs2d]
      exact mod_bound_absorb (by dsimp [bplBoostMachine]; omega) (by dsimp [bplBoostMachine]; omega)
    · dsimp only [s3, s2, s1]; rw [ite_eq_right_iff.mpr (fun hp => absurd hp hjd), updateReg_ne hjd,
        updateReg_ne (by omega : j ≠ M.numRegs + 3), updateReg_ne hjd,
        updateReg_ne (by omega : j ≠ M.numRegs)]

private theorem bpl_pass_pad_tail (M : RLMachine) (x : Word) (base _accReg padPc : Nat)
    (_hpadPc : padPc = base + 3 * M.prog.length) (hlt_prog : padPc + 3 < (bplBoostMachine M).prog.length)
    (hGetPad : ∀ q < 3, let pl := compilePadLoop M.numRegs (M.numRegs + 1) padPc;
      (bplBoostMachine M).prog[padPc + q]? = pl[q]?)
    (stRegs : Nat → Nat) (hl : stRegs (M.numRegs + 1) = M.timeBound x.length + 1) (c3 : Bool) :
    let M2 := bplBoostMachine M; let B2 := lsRegBound M2.spaceExp x.length
    let r := M.numRegs; let T := M.timeBound x.length
    (stRegs r = T + 1 → rlStepState M2 x (padPc, stRegs) c3 = (padPc + 3, stRegs)) ∧
    (stRegs r = T → ∀ c0 c1 c2 : Bool,
      rlStepState M2 x (rlStepState M2 x (rlStepState M2 x (rlStepState M2 x (padPc, stRegs)
        c0) c1) c2) c3 = (padPc + 3, updateReg M2.numRegs B2 stRegs r (stRegs r + 1))) := by
  let M2 := bplBoostMachine M; let B2 := lsRegBound M2.spaceExp x.length
  let r := M.numRegs; let T := M.timeBound x.length
  have hlenM2 : padPc + 3 < M2.prog.length := hlt_prog
  have hT_lt : 3 * T + 4 < B2 := bpl_time_lt_space M x.length
  have hT1_lt : T + 1 < B2 := by omega
  have hp0 : M2.prog[padPc]? = some (.det (.branchLt r (r + 1) (padPc + 1) (padPc + 3))) := by
    have h := hGetPad 0 (by decide); dsimp only [compilePadLoop, List.getElem?_cons_zero] at h
    simpa only [Nat.add_zero] using h
  have hp1 : M2.prog[padPc + 1]? = some (.det (.inc r (padPc + 2))) := hGetPad 1 (by decide)
  have hp2 : M2.prog[padPc + 2]? = some (.det (.branchEq r r padPc padPc)) := hGetPad 2 (by decide)
  have hterm : ∀ (regs : Nat → Nat), regs r = T + 1 → regs (r + 1) = T + 1 → ∀ coin,
      rlStepState M2 x (padPc, regs) coin = (padPc + 3, regs) := by
    intro regs hrt hrl coin; rw [rlStepState_det M2 x _ _ _ _ hp0]; dsimp only [lsExecInstr]
    have hlt3 : padPc + 3 < M2.prog.length := by omega
    rw [hrt, hrl]; simp only [Nat.lt_irrefl, ↓reduceIte, hlt3]
  refine ⟨fun hk1 => hterm stRegs hk1 hl c3, fun hk c0 c1 c2 => ?_⟩
  have hlt0 : padPc < M2.prog.length := by omega
  have hlt1 : padPc + 1 < M2.prog.length := by omega
  have hlt2 : padPc + 2 < M2.prog.length := by omega
  rw [rlStepState_det M2 x _ _ _ _ hp0]; dsimp only [lsExecInstr]
  rw [show stRegs r = T from hk, show stRegs (r + 1) = T + 1 from hl]
  simp only [Nat.lt_succ_self, ↓reduceIte, hlt1]
  rw [rlStepState_det M2 x _ _ _ _ hp1]; dsimp only [lsExecInstr]; simp only [hlt2, ↓reduceIte]
  rw [rlStepState_det M2 x _ _ _ _ hp2]; dsimp only [lsExecInstr]; simp only [hlt0, ↓reduceIte]
  have hrt : updateReg M2.numRegs B2 stRegs r (stRegs r + 1) r = T + 1 := by
    rw [updateReg_same (bpl_reg_lt (by omega)), hk]; exact Nat.mod_eq_of_lt hT1_lt
  have hrl : updateReg M2.numRegs B2 stRegs r (stRegs r + 1) (r + 1) = T + 1 := by
    rw [updateReg_ne (by omega : r + 1 ≠ r), hl]
  rw [hterm _ hrt hrl c3, show stRegs r = T from hk]

private theorem bpl_pass_exec (M : RLMachine) (hM : M.WellFormed) (x : Word)
    (base accReg : Nat) (hacc : accReg = M.numRegs + 4 ∨ accReg = M.numRegs + 5)
    (hbase : base + 3 * M.prog.length + 3 < (bplBoostMachine M).prog.length)
    (hsub : ∀ idx < 3 * M.prog.length + 3,
      let cp := compilePass M base accReg M.numRegs (M.numRegs + 2) (M.numRegs + 3) (M.numRegs + 1);
      (bplBoostMachine M).prog[base + idx]? = cp[idx]?)
    (regs0 : Nat → Nat)
    (hv0 : ValidRegs (lsRegBound (bplBoostMachine M).spaceExp x.length) (bplBoostMachine M).numRegs regs0)
    (hz0 : ∀ j < M.numRegs, regs0 j = 0) (ht0 : regs0 M.numRegs = 0)
    (hl0 : regs0 (M.numRegs + 1) = M.timeBound x.length + 1)
    (hb0 : regs0 (M.numRegs + 2) = lsRegBound M.spaceExp x.length)
    (hHalt : RLHaltsWithin M hM x (M.timeBound x.length))
    (ys : Fin (3 * M.timeBound x.length + 4) → Fin 2) :
    let M2 := bplBoostMachine M; let B2 := lsRegBound M2.spaceExp x.length
    let r := M.numRegs; let T := M.timeBound x.length
    let otherAcc := if accReg = r + 4 then r + 5 else r + 4
    let coins : Fin T → Fin 2 := fun t => ys ⟨3 * t.val + 2, by omega⟩
    let uEnd := rlWalkState M x (0, zeroRegs) T coins; let stEnd := rlWalkState M2 x (base, regs0) (3 * T + 4) ys
    stEnd.1 = base + 3 * M.prog.length + 3 ∧ ValidRegs B2 M2.numRegs stEnd.2 ∧ stEnd.2 (r + 1) = T + 1 ∧
    stEnd.2 (r + 2) = lsRegBound M.spaceExp x.length ∧ stEnd.2 otherAcc = regs0 otherAcc ∧
    stEnd.2 accReg = (if rlIsAccept M x.length
        ⟨encodeCfg (lsRegBound M.spaceExp x.length) r uEnd.1 uEnd.2, encodeCfg_lt (lsRegBound_pos _ _)
          (rlWalkState_valid M hM x hM.1 (validRegs_zeroRegs (lsRegBound_pos _ _)) T coins).1 _⟩
      then 1 else 0) := by
  let M2 := bplBoostMachine M; let B2 := lsRegBound M2.spaceExp x.length
  let Bold := lsRegBound M.spaceExp x.length; let r := M.numRegs; let T := M.timeBound x.length
  let padPc := base + 3 * M.prog.length; let otherAcc := if accReg = r + 4 then r + 5 else r + 4
  have hM2r : M2.numRegs = r + 6 := rfl
  have hbaseM2 : base + 3 * M.prog.length + 3 < M2.prog.length := hbase
  have hB2 : 0 < B2 := lsRegBound_pos _ _; have hBold : 0 < Bold := lsRegBound_pos _ _
  have hT_lt : 3 * T + 4 < B2 := bpl_time_lt_space M x.length
  have hBold_lt : Bold < B2 := by
    have := hM.2.2.1; dsimp [Bold, B2, lsRegBound, M2, bplBoostMachine]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hOtherSpec : otherAcc = r + 4 ∨ otherAcc = r + 5 := by
    rcases hacc with rfl | rfl <;> dsimp [otherAcc] <;> split_ifs <;> simp
  have hAccNe : accReg ≠ r ∧ accReg ≠ r + 1 ∧ accReg ≠ r + 2 ∧ accReg ≠ r + 3 ∧
      otherAcc ≠ r ∧ otherAcc ≠ r + 1 ∧ otherAcc ≠ r + 2 ∧ otherAcc ≠ r + 3 ∧
      accReg ≠ otherAcc ∧ accReg < M2.numRegs ∧ otherAcc < M2.numRegs := by
    rcases hacc with rfl | rfl <;> dsimp [otherAcc] <;> rw [hM2r] <;> split_ifs <;> omega
  let coins : Fin T → Fin 2 := fun t => ys ⟨3 * t.val + 2, by omega⟩
  have hGetInst : ∀ i < M.prog.length, ∀ q < 3,
      let ci := compilePassInst base accReg r (r + 2) (r + 3) padPc M.prog.length i
        (M.prog[i]?.getD (.det (.halt false))); M2.prog[base + 3 * i + q]? = ci[q]? := by
    intro i hi q hq; rw [Nat.add_assoc base (3 * i) q, hsub (3 * i + q) (by omega)]; dsimp only [compilePass]
    have hblen := compilePassBody_length M base accReg r (r + 2) (r + 3) padPc
    rw [List.getElem?_append_left (by rw [hblen]; omega)]
    exact flatMap_fixed3_getElem M.prog.length (fun j => compilePassInst base accReg r (r + 2) (r + 3) padPc
      M.prog.length j (M.prog[j]?.getD (.det (.halt false)))) (fun j => compilePassInst_length _ _ _ _ _ _ _ _ _)
      i hi q hq
  have hGetPad : ∀ q < 3, let pl := compilePadLoop r (r + 1) padPc; M2.prog[padPc + q]? = pl[q]? := by
    intro q hq; dsimp; rw [show padPc + q = base + (3 * M.prog.length + q) by omega,
      hsub (3 * M.prog.length + q) (by omega)]; dsimp only [compilePass]
    have hblen := compilePassBody_length M base accReg r (r + 2) (r + 3) padPc
    rw [List.getElem?_append_right (by rw [hblen]; omega), hblen, Nat.add_sub_cancel_left]
  let Inv (k : Nat) (hk : k ≤ T) : Prop :=
    let st := rlWalkState M2 x (base, regs0) (3 * k) (fun i => ys ⟨i.val, by omega⟩)
    let u := rlWalkState M x (0, zeroRegs) k (fun t => coins ⟨t.val, by omega⟩)
    ValidRegs B2 M2.numRegs st.2 ∧ st.2 r = k ∧ st.2 (r + 1) = T + 1 ∧ st.2 (r + 2) = Bold ∧
    st.2 otherAcc = regs0 otherAcc ∧ ((st.1 = base + 3 * u.1 ∧ ∀ j < r, st.2 j = u.2 j) ∨
      (st.1 = padPc ∧ ∃ b : Bool, M.prog[u.1]? = some (.det (.halt b)) ∧ st.2 accReg = if b then 1 else 0))
  have hInv : ∀ k (hk : k ≤ T), Inv k hk := by
    intro k; induction k with
    | zero => intro hk; refine ⟨hv0, ht0, hl0, hb0, rfl, Or.inl ⟨rfl, fun j hj => hz0 j hj⟩⟩
    | succ k ih =>
        intro hk; obtain ⟨hv_k, ht_k, hl_k, hb_k, ho_k, hdisj⟩ := ih (Nat.le_of_succ_le hk)
        have hu_valid := rlWalkState_valid M hM x hM.1 (validRegs_zeroRegs hBold) k (fun t => coins ⟨t.val, by omega⟩)
        let st_k := rlWalkState M2 x (base, regs0) (3 * k) (fun i => ys ⟨i.val, by omega⟩)
        let u_k := rlWalkState M x (0, zeroRegs) k (fun t => coins ⟨t.val, by omega⟩)
        have h3steps : rlWalkState M2 x (base, regs0) (3 * (k + 1)) (fun i => ys ⟨i.val, by omega⟩) =
            rlStepState M2 x (rlStepState M2 x (rlStepState M2 x st_k (decide ((ys ⟨3 * k, by omega⟩).val = 1)))
              (decide ((ys ⟨3 * k + 1, by omega⟩).val = 1))) (decide ((ys ⟨3 * k + 2, by omega⟩).val = 1)) := rfl
        have hu_step : rlWalkState M x (0, zeroRegs) (k + 1) (fun t => coins ⟨t.val, by omega⟩) =
            rlStepState M x u_k (decide ((coins ⟨k, by omega⟩).val = 1)) := rfl
        dsimp only [Inv]; rw [h3steps, hu_step]
        have hk1_lt : k + 1 < B2 := by omega
        have hr_lt : r < M2.numRegs := by rw [hM2r]; omega
        rcases hdisj with ⟨hpc_k, hreg_k⟩ | ⟨hpad_k, b, hb_halt, hacc_k⟩
        · have hpc_u : u_k.1 < M.prog.length := hu_valid.1
          have hstep1_lt : base + 3 * u_k.1 + 1 < M2.prog.length := by omega
          have hstep2_lt : base + 3 * u_k.1 + 2 < M2.prog.length := by omega
          have hpad_lt : padPc < M2.prog.length := by dsimp [padPc]; omega
          have hri_valid := hM.2.2.2 _ (List.getElem_mem hpc_u)
          have hi0 := hGetInst u_k.1 hpc_u 0 (by decide); have hi1 := hGetInst u_k.1 hpc_u 1 (by decide)
          have hi2 := hGetInst u_k.1 hpc_u 2 (by decide)
          simp only [Nat.add_zero] at hi0; rw [List.getElem?_eq_getElem hpc_u, Option.getD_some] at hi0 hi1 hi2
          have hs0_instr : M2.prog[base + 3 * u_k.1]? = some (.det (.inc r (base + 3 * u_k.1 + 1))) := by
            rw [hi0]; cases htmp : M.prog[u_k.1] with | coinBranch _ _ => rfl | det ins => cases ins <;> rfl
          have hstep0 : rlStepState M2 x st_k (decide ((ys ⟨3 * k, by omega⟩).val = 1)) =
              (base + 3 * u_k.1 + 1, updateReg M2.numRegs B2 st_k.2 r (st_k.2 r + 1)) := by
            rw [show st_k = (base + 3 * u_k.1, st_k.2) from Prod.ext hpc_k rfl, rlStepState_det M2 x _ _ _ _ hs0_instr]
            dsimp only [lsExecInstr]; rw [ite_eq_left_iff.mpr (fun hn => absurd hstep1_lt hn)]
          rw [hstep0]; cases hri : M.prog[u_k.1] with
          | coinBranch n0 n1 =>
              rw [hri] at hi1 hi2 hri_valid
              simp only [compilePassInst, List.getElem?_cons_zero, List.getElem?_cons_succ] at hi1 hi2
              simp only [RLInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hri_valid
              rw [rlStepState_det M2 x _ _ _ _ hi1]; dsimp only [lsExecInstr]; simp only [↓reduceIte]
              rw [ite_eq_left_iff.mpr (fun hn => absurd hstep2_lt hn),
                rlStepState_coinBranch M2 x (base + 3 * u_k.1 + 2) _ _ _ _ hi2]
              have hc : decide ((ys ⟨3 * k + 2, by omega⟩).val = 1) = decide ((coins ⟨k, by omega⟩).val = 1) := rfl
              rw [hc]
              have hs_pc : (if decide ((coins ⟨k, by omega⟩).val = 1) then n1 else n0) < M.prog.length := by
                cases decide ((coins ⟨k, by omega⟩).val = 1) <;> simp [hri_valid.1, hri_valid.2]
              have hsafe : (if decide ((coins ⟨k, by omega⟩).val = 1) then safeTarget2 base M.prog.length u_k.1 n1
                else safeTarget2 base M.prog.length u_k.1 n0) =
                base + 3 * (if decide ((coins ⟨k, by omega⟩).val = 1) then n1 else n0) := by
                  cases decide ((coins ⟨k, by omega⟩).val = 1) <;> simp [safeTarget2, hri_valid.1, hri_valid.2]
              have hdst_lt : base + 3 * (if decide ((coins ⟨k, by omega⟩).val = 1) then n1 else n0) <
                  M2.prog.length := by split_ifs <;> have := hri_valid.1 <;> have := hri_valid.2 <;> omega
              rw [hsafe]; simp only [hdst_lt, ↓reduceIte]
              have hu_cb := rlStepState_coinBranch M x u_k.1 u_k.2 n0 n1 (decide ((coins ⟨k, by omega⟩).val = 1))
                (by rw [List.getElem?_eq_getElem hpc_u, hri])
              rw [ite_eq_left_iff.mpr (fun hn => absurd hs_pc hn)] at hu_cb
              refine ⟨validRegs_updateReg hB2 hv_k _ _,
                by rw [updateReg_same hr_lt, ht_k]; exact Nat.mod_eq_of_lt hk1_lt,
                by rw [updateReg_ne (by omega)]; exact hl_k, by rw [updateReg_ne (by omega)]; exact hb_k,
                by rw [updateReg_ne hAccNe.2.2.2.2.1]; exact ho_k, Or.inl ⟨by rw [hu_cb], fun j hj => by
                  rw [hu_cb, updateReg_ne (by omega : j ≠ r)]; exact hreg_k j hj⟩⟩
          | det ins =>
              rw [hri] at hi1 hi2 hri_valid; cases ins with
              | halt b =>
                  rw [rlStepState_halt_eq M x u_k.1 u_k.2 b _ (by rw [List.getElem?_eq_getElem hpc_u, hri])]
                  simp only [compilePassInst, List.getElem?_cons_zero, List.getElem?_cons_succ] at hi1 hi2
                  rw [rlStepState_det M2 x _ _ _ _ hi1]; dsimp only [lsExecInstr]
                  rw [ite_eq_left_iff.mpr (fun hn => absurd hstep2_lt hn), rlStepState_det M2 x _ _ _ _ hi2]
                  dsimp only [lsExecInstr]; simp only [↓reduceIte, ite_eq_left_iff.mpr (fun hn => absurd hpad_lt hn)]
                  have h1b : (if b then 1 else 0) < B2 := by cases b <;> simp <;> omega
                  refine ⟨validRegs_updateReg hB2 (validRegs_updateReg hB2 hv_k _ _) _ _,
                    by rw [updateReg_ne hAccNe.1.symm, updateReg_same hr_lt, ht_k]; exact Nat.mod_eq_of_lt hk1_lt,
                    by rw [updateReg_ne hAccNe.2.1.symm, updateReg_ne (by omega)]; exact hl_k,
                    by rw [updateReg_ne hAccNe.2.2.1.symm, updateReg_ne (by omega)]; exact hb_k,
                    by rw [updateReg_ne hAccNe.2.2.2.2.2.2.2.2.1.symm, updateReg_ne hAccNe.2.2.2.2.1]; exact ho_k,
                    Or.inr ⟨by simp, b, by rw [List.getElem?_eq_getElem hpc_u, hri],
                      by rw [updateReg_same hAccNe.2.2.2.2.2.2.2.2.2.1]; exact Nat.mod_eq_of_lt h1b⟩⟩
              | branchEq a b n1 n2 | branchLt a b n1 n2 | branchInput a n1 n2 => all_goals (
                  simp only [compilePassInst, List.getElem?_cons_zero, List.getElem?_cons_succ] at hi1 hi2
                  simp only [RLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hri_valid
                  rw [rlStepState_det M2 x _ _ _ _ hi1]; dsimp only [lsExecInstr]; simp only [↓reduceIte]
                  rw [ite_eq_left_iff.mpr (fun hn => absurd hstep2_lt hn), rlStepState_det M2 x _ _ _ _ hi2]
                  dsimp only [lsExecInstr]
                  rw [rlStepState_det M x u_k.1 u_k.2 _ _ (by rw [List.getElem?_eq_getElem hpc_u, hri])]
                  dsimp only [lsExecInstr]
                  try rw [updateReg_ne (by omega : a ≠ r), hreg_k a (by omega)]
                  try rw [updateReg_ne (by omega : b ≠ r), hreg_k b (by omega)]
                  have hn1_lt : n1 < M.prog.length := by omega
                  have hn2_lt : n2 < M.prog.length := by omega
                  have h1_lt2 : base + 3 * n1 < M2.prog.length := by omega
                  have h2_lt2 : base + 3 * n2 < M2.prog.length := by omega
                  refine ⟨validRegs_updateReg hB2 hv_k _ _,
                    by rw [updateReg_same hr_lt, ht_k]; exact Nat.mod_eq_of_lt hk1_lt,
                    by rw [updateReg_ne (by omega)]; exact hl_k, by rw [updateReg_ne (by omega)]; exact hb_k,
                    by rw [updateReg_ne hAccNe.2.2.2.2.1]; exact ho_k, Or.inl ⟨?_, fun j hj => by
                      rw [updateReg_ne (by omega : j ≠ r)]; exact hreg_k j hj⟩⟩
                  simp only [safeTarget2, hn1_lt, hn2_lt, ↓reduceIte]; split_ifs <;> omega)
              | divMod q rm a b nxt =>
                  simp only [compilePassInst, List.getElem?_cons_zero, List.getElem?_cons_succ] at hi1 hi2
                  simp only [RLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hri_valid
                  rw [rlStepState_det M2 x _ _ _ _ hi1]; dsimp only [lsExecInstr]
                  rw [ite_eq_left_iff.mpr (fun hn => absurd hstep2_lt hn), rlStepState_det M2 x _ _ _ _ hi2]
                  dsimp only [lsExecInstr]; simp only [↓reduceIte]
                  rw [rlStepState_det M x u_k.1 u_k.2 _ _ (by rw [List.getElem?_eq_getElem hpc_u, hri])]
                  dsimp only [lsExecInstr]; have hnxt_lt : nxt < M.prog.length := by omega
                  rw [show safeTarget2 base M.prog.length u_k.1 nxt = base + 3 * nxt by simp [safeTarget2, hnxt_lt],
                    ite_eq_left_iff.mpr (fun hn => absurd (by omega : base + 3 * nxt < M2.prog.length) hn),
                    ite_eq_left_iff.mpr (fun hn => absurd hnxt_lt hn)]
                  have ha : a < r := by omega
                  have hb : b < r := by omega
                  have hq : q < r := by omega
                  have hrm : rm < r := by omega
                  rw [updateReg_ne (by omega : a ≠ r), updateReg_ne (by omega : b ≠ r), hreg_k a ha, hreg_k b hb]
                  refine ⟨validRegs_updateReg hB2 (validRegs_updateReg hB2 (validRegs_updateReg hB2 hv_k _ _) _ _) _ _,
                    by rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_same hr_lt, ht_k]
                       exact Nat.mod_eq_of_lt hk1_lt,
                    by rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega)]; exact hl_k,
                    by rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega)]; exact hb_k,
                    by rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne hAccNe.2.2.2.2.1]; exact ho_k,
                    Or.inl ⟨rfl, fun j hj => ?_⟩⟩
                  have hqa : (if u_k.2 b = 0 then 0 else u_k.2 a / u_k.2 b) < Bold := by
                    split_ifs; exact hBold; exact lt_of_le_of_lt (Nat.div_le_self _ _) ((hu_valid.2 a).1 ha)
                  have hrma : (if u_k.2 b = 0 then 0 else u_k.2 a % u_k.2 b) < Bold := by
                    split_ifs with hbz; exact hBold
                    exact lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hbz)) ((hu_valid.2 b).1 hb)
                  by_cases hjrm : j = rm
                  · subst hjrm; rw [updateReg_same (bpl_reg_lt (by omega)), updateReg_same hrm,
                      Nat.mod_eq_of_lt (lt_trans hrma hBold_lt), Nat.mod_eq_of_lt hrma]
                  · rw [updateReg_ne hjrm, updateReg_ne hjrm]; by_cases hjq : j = q
                    · subst hjq; rw [updateReg_same (bpl_reg_lt (by omega)), updateReg_same hq,
                        Nat.mod_eq_of_lt (lt_trans hqa hBold_lt), Nat.mod_eq_of_lt hqa]
                    · rw [updateReg_ne hjq, updateReg_ne hjq, updateReg_ne (by omega : j ≠ r)]; exact hreg_k j hj
              | setConst d v nxt | setLen d nxt | copy d s nxt | inc d nxt | dec d nxt
              | add d a b nxt | mul d a b nxt => all_goals (
                  simp only [compilePassInst, List.getElem?_cons_zero, List.getElem?_cons_succ] at hi1 hi2
                  simp only [RLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hri_valid
                  rw [rlStepState_det M2 x _ _ _ _ hi1]; dsimp only [lsExecInstr]
                  rw [ite_eq_left_iff.mpr (fun hn => absurd hstep2_lt hn), rlStepState_det M2 x _ _ _ _ hi2]
                  dsimp only [lsExecInstr]
                  rw [rlStepState_det M x u_k.1 u_k.2 _ _ (by rw [List.getElem?_eq_getElem hpc_u, hri])]
                  dsimp only [lsExecInstr]
                  have hd : d < r := by omega
                  have hnxt : nxt < M.prog.length := by omega
                  rw [show safeTarget2 base M.prog.length u_k.1 nxt = base + 3 * nxt by simp [safeTarget2, hnxt],
                    ite_eq_left_iff.mpr (fun hn => absurd (by omega : base + 3 * nxt < M2.prog.length) hn),
                    ite_eq_left_iff.mpr (fun hn => absurd hnxt hn)]
                  try rw [updateReg_ne (by omega : a ≠ r), hreg_k a (by omega)]
                  try rw [updateReg_ne (by omega : b ≠ r), hreg_k b (by omega)]
                  try rw [updateReg_ne (by omega : s ≠ r), hreg_k s (by omega)]
                  try rw [updateReg_ne (by omega : d ≠ r), hreg_k d hd]
                  have hm3 (w : Nat) := bpl_mod3_regs M x st_k.2 otherAcc d k w hd hOtherSpec ht_k hk1_lt hl_k hb_k
                  refine ⟨validRegs_updateReg hB2 (validRegs_updateReg hB2 (validRegs_updateReg hB2
                    (validRegs_updateReg hB2 hv_k _ _) _ _) _ _) _ _, (hm3 _).1, (hm3 _).2.1, (hm3 _).2.2.1,
                    by rw [(hm3 _).2.2.2.1, ho_k], Or.inl ⟨rfl, fun j hj => ?_⟩⟩
                  rw [(hm3 _).2.2.2.2 j hj]; by_cases hjd : j = d
                  · subst hjd; rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn), updateReg_same hd]
                  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hjd), updateReg_ne hjd]; exact hreg_k j hj)
        · have hp0 : M2.prog[padPc]? = some (.det (.branchLt r (r + 1) (padPc + 1) (padPc + 3))) := by
            have h := hGetPad 0 (by decide); dsimp only [compilePadLoop, List.getElem?_cons_zero] at h
            simpa only [Nat.add_zero] using h
          have hp1 : M2.prog[padPc + 1]? = some (.det (.inc r (padPc + 2))) := hGetPad 1 (by decide)
          have hp2 : M2.prog[padPc + 2]? = some (.det (.branchEq r r padPc padPc)) := hGetPad 2 (by decide)
          have hlt_k1 : k < T + 1 := by omega
          have hlt_p0 : padPc < M2.prog.length := by omega
          have hlt_p1 : padPc + 1 < M2.prog.length := by omega
          have hlt_p2 : padPc + 2 < M2.prog.length := by omega
          rw [rlStepState_halt_eq M x u_k.1 u_k.2 b _ hb_halt,
            show st_k = (padPc, st_k.2) from Prod.ext hpad_k rfl, rlStepState_det M2 x _ _ _ _ hp0]
          dsimp only [lsExecInstr]; rw [ht_k, hl_k]; simp only [hlt_k1, hlt_p1, ↓reduceIte]
          rw [rlStepState_det M2 x _ _ _ _ hp1]; dsimp only [lsExecInstr]; simp only [hlt_p2, ↓reduceIte]
          rw [rlStepState_det M2 x _ _ _ _ hp2]; dsimp only [lsExecInstr]; simp only [hlt_p0, ↓reduceIte]
          refine ⟨validRegs_updateReg hB2 hv_k _ _, by rw [updateReg_same hr_lt, ht_k]; exact Nat.mod_eq_of_lt hk1_lt,
            by rw [updateReg_ne (by omega)]; exact hl_k, by rw [updateReg_ne (by omega)]; exact hb_k,
            by rw [updateReg_ne hAccNe.2.2.2.2.1]; exact ho_k, Or.inr ⟨trivial, b, hb_halt,
              by rw [updateReg_ne hAccNe.1]; exact hacc_k⟩⟩
  obtain ⟨hv_T, ht_T, hl_T, hb_T, ho_T, hdisj_T⟩ := hInv T le_rfl
  let st_T := rlWalkState M2 x (base, regs0) (3 * T) (fun i => ys ⟨i.val, by omega⟩)
  have hst_tail : rlWalkState M2 x (base, regs0) (3 * T + 4) ys =
      rlStepState M2 x (rlStepState M2 x (rlStepState M2 x (rlStepState M2 x st_T
        (decide ((ys ⟨3 * T, by omega⟩).val = 1))) (decide ((ys ⟨3 * T + 1, by omega⟩).val = 1)))
        (decide ((ys ⟨3 * T + 2, by omega⟩).val = 1))) (decide ((ys ⟨3 * T + 3, by omega⟩).val = 1)) := rfl
  have hHaltT := hHalt coins; dsimp only [rlIsHalted] at hHaltT
  rw [walkStep_rlStep1_eq_encodeCfg M hM x, pcOf_encodeCfg hBold] at hHaltT
  have hu_valid_T := rlWalkState_valid M hM x hM.1 (validRegs_zeroRegs hBold) T coins
  let u_T := rlWalkState M x (0, zeroRegs) T coins
  have hpc_uT_eq : pcOf Bold r (encodeCfg Bold r u_T.1 u_T.2) = u_T.1 := pcOf_encodeCfg hBold _ _ _
  have hT1_lt : T + 1 < B2 := by omega
  rcases hdisj_T with ⟨hpc_T, _⟩ | ⟨hpad_T, b, hb_halt, hacc_T⟩
  · have hbot : ∃ b : Bool, M.prog[u_T.1]? = some (.det (.halt b)) := by
      cases hget : M.prog[u_T.1]? with
      | none => rw [hget] at hHaltT; simp at hHaltT
      | some ri =>
          rw [hget] at hHaltT; cases ri with
          | coinBranch _ _ => simp at hHaltT
          | det ins =>
              cases ins with
              | halt b => exact ⟨b, rfl⟩
              | setConst _ _ _ | setLen _ _ | copy _ _ _ | inc _ _ | dec _ _ | add _ _ _ _
              | mul _ _ _ _ | divMod _ _ _ _ _ | branchEq _ _ _ _ | branchLt _ _ _ _
              | branchInput _ _ _ => simp at hHaltT
    obtain ⟨b, hb_get⟩ := hbot; have hpc_u : u_T.1 < M.prog.length := hu_valid_T.1
    have hi0 := hGetInst u_T.1 hpc_u 0 (by decide); have hi1 := hGetInst u_T.1 hpc_u 1 (by decide)
    have hi2 := hGetInst u_T.1 hpc_u 2 (by decide); simp only [Nat.add_zero] at hi0
    rw [hb_get] at hi0 hi1 hi2
    simp only [compilePassInst, Option.getD_some, List.getElem?_cons_zero, List.getElem?_cons_succ] at hi0 hi1 hi2
    let st_halt := updateReg M2.numRegs B2 (updateReg M2.numRegs B2 st_T.2 r (st_T.2 r + 1))
      accReg (if b then 1 else 0)
    have hst_halt_r : st_halt r = T + 1 := by
      dsimp [st_halt]; rw [updateReg_ne hAccNe.1.symm, updateReg_same (bpl_reg_lt (by omega)), ht_T]
      exact Nat.mod_eq_of_lt (by omega)
    have hst_halt_l : st_halt (r + 1) = T + 1 := by
      dsimp [st_halt]; rw [updateReg_ne hAccNe.2.1.symm, updateReg_ne (by omega : r + 1 ≠ r), hl_T]
    have h3 : rlStepState M2 x (rlStepState M2 x (rlStepState M2 x st_T
        (decide ((ys ⟨3 * T, by omega⟩).val = 1))) (decide ((ys ⟨3 * T + 1, by omega⟩).val = 1)))
        (decide ((ys ⟨3 * T + 2, by omega⟩).val = 1)) = (padPc, st_halt) := by
      dsimp only [rlStepState]; rw [hpc_T, hi0]; dsimp only [lsExecInstr]
      rw [ite_eq_left_iff.mpr (fun hn => absurd (by omega : base + 3 * u_T.1 + 1 < M2.prog.length) hn), hi1]
      dsimp only [lsExecInstr]
      rw [ite_eq_left_iff.mpr (fun hn => absurd (by omega : base + 3 * u_T.1 + 2 < M2.prog.length) hn), hi2]
      dsimp only [lsExecInstr]; simp only [↓reduceIte]
      rw [ite_eq_left_iff.mpr (fun hn => absurd (by omega : padPc < M2.prog.length) hn)]
    have htail := (bpl_pass_pad_tail M x base accReg padPc rfl hbaseM2 hGetPad st_halt hst_halt_l
      (decide ((ys ⟨3 * T + 3, by omega⟩).val = 1))).1 hst_halt_r
    have hacc_u : rlIsAccept M x.length ⟨encodeCfg Bold r u_T.1 u_T.2, encodeCfg_lt hBold hu_valid_T.1 _⟩ = b := by
      dsimp only [rlIsAccept]; rw [hpc_uT_eq, hb_get]; cases b <;> rfl
    dsimp only; rw [hst_tail, h3, htail, hacc_u]
    refine ⟨rfl, validRegs_updateReg hB2 (validRegs_updateReg hB2 hv_T _ _) _ _, hst_halt_l, ?_, ?_, ?_⟩
    · dsimp [st_halt]; rw [updateReg_ne hAccNe.2.2.1.symm, updateReg_ne (by omega : r + 2 ≠ r), hb_T]
    · dsimp [st_halt]; rw [updateReg_ne hAccNe.2.2.2.2.2.2.2.2.1.symm, updateReg_ne hAccNe.2.2.2.2.1, ho_T]
    · dsimp [st_halt]; rw [updateReg_same hAccNe.2.2.2.2.2.2.2.2.2.1]
      exact Nat.mod_eq_of_lt (by cases b <;> simp <;> omega)
  · have htail := (bpl_pass_pad_tail M x base accReg padPc rfl hbaseM2 hGetPad st_T.2 hl_T
      (decide ((ys ⟨3 * T + 3, by omega⟩).val = 1))).2 ht_T (decide ((ys ⟨3 * T, by omega⟩).val = 1))
      (decide ((ys ⟨3 * T + 1, by omega⟩).val = 1)) (decide ((ys ⟨3 * T + 2, by omega⟩).val = 1))
    have hacc_u : rlIsAccept M x.length ⟨encodeCfg Bold r u_T.1 u_T.2, encodeCfg_lt hBold hu_valid_T.1 _⟩ = b := by
      dsimp only [rlIsAccept]; rw [hpc_uT_eq, hb_halt]; cases b <;> rfl
    dsimp only; rw [hst_tail, show st_T = (padPc, st_T.2) from Prod.ext hpad_T rfl, htail, hacc_u]
    refine ⟨rfl, validRegs_updateReg hB2 hv_T _ _, ?_, ?_, ?_, ?_⟩
    · dsimp; rw [updateReg_ne (by omega : r + 1 ≠ r)]; exact hl_T
    · dsimp; rw [updateReg_ne (by omega : r + 2 ≠ r)]; exact hb_T
    · dsimp; rw [updateReg_ne hAccNe.2.2.2.2.1]; exact ho_T
    · dsimp; rw [updateReg_ne hAccNe.1]; exact hacc_T

private theorem bpl_reset_exec (M : RLMachine) (x : Word) (regs1 : Nat → Nat)
    (hv1 : ValidRegs (lsRegBound (bplBoostMachine M).spaceExp x.length) (bplBoostMachine M).numRegs regs1)
    (hl1 : regs1 (M.numRegs + 1) = M.timeBound x.length + 1)
    (hb1 : regs1 (M.numRegs + 2) = lsRegBound M.spaceExp x.length) (ys : Fin (M.numRegs + 1) → Fin 2) :
    let M2 := bplBoostMachine M; let B2 := lsRegBound M2.spaceExp x.length; let r := M.numRegs
    let st := rlWalkState M2 x (bplP1Exit M, regs1) (r + 1) ys
    st.1 = bplP2Base M ∧ ValidRegs B2 M2.numRegs st.2 ∧ (∀ j < r, st.2 j = 0) ∧ st.2 r = 0 ∧
    st.2 (r + 1) = M.timeBound x.length + 1 ∧ st.2 (r + 2) = lsRegBound M.spaceExp x.length ∧
    st.2 (r + 4) = regs1 (r + 4) ∧ st.2 (r + 5) = regs1 (r + 5) := by
  let M2 := bplBoostMachine M; let B2 := lsRegBound M2.spaceExp x.length
  have hB2 : 0 < B2 := lsRegBound_pos _ _; have hlen := bplBoostMachine_prog_length M
  have hloop : ∀ (k : Nat) (_hk : k ≤ M.numRegs) (zs : Fin k → Fin 2),
      let st := rlWalkState M2 x (bplP1Exit M, regs1) k zs
      st.1 = bplP1Exit M + k ∧ ValidRegs B2 M2.numRegs st.2 ∧ (∀ j < k, st.2 j = 0) ∧
      st.2 (M.numRegs + 1) = M.timeBound x.length + 1 ∧ st.2 (M.numRegs + 2) = lsRegBound M.spaceExp x.length ∧
      st.2 (M.numRegs + 4) = regs1 (M.numRegs + 4) ∧ st.2 (M.numRegs + 5) = regs1 (M.numRegs + 5) := by
    intro k; induction k with
    | zero => intro _ _; exact ⟨rfl, hv1, fun _ h => absurd h (Nat.not_lt_zero _), hl1, hb1, rfl, rfl⟩
    | succ k ih =>
        intro hk zs; obtain ⟨hpc, hv, hj0, hl, hb, ha1, ha2⟩ := ih (by omega) (fun i => zs i.castSucc)
        have hget : M2.prog[bplP1Exit M + k]? = some (.det (.setConst k 0 (bplP1Exit M + k + 1))) := by
          rw [bplBoostMachine_reset_getElem M (by omega)]; dsimp only [bplResetProg]
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_range (by omega)]; rfl
        have hstep := rlWalkState_step_det M2 x (bplP1Exit M, regs1) k zs _ _ _ (Prod.ext hpc rfl) hget
        dsimp only [lsExecInstr] at hstep; rw [ite_eq_left_iff.mpr (fun hn => absurd
          (by rw [hlen]; dsimp [bplP2Exit, bplP2Base, bplP1Exit, bplP1Base]; omega) hn)] at hstep
        rw [hstep]; refine ⟨rfl, validRegs_updateReg hB2 hv _ _, fun j hj => by
          dsimp; by_cases hjk : j = k
          · subst hjk; rw [updateReg_same (bpl_reg_lt (j := j) (by omega)), Nat.zero_mod]
          · rw [updateReg_ne hjk]; exact hj0 j (by omega),
          by dsimp; rw [updateReg_ne (by omega)]; exact hl, by dsimp; rw [updateReg_ne (by omega)]; exact hb,
          by dsimp; rw [updateReg_ne (by omega)]; exact ha1, by dsimp; rw [updateReg_ne (by omega)]; exact ha2⟩
  obtain ⟨hpc_r, hv_r, hj0_r, hl_r, hb_r, ha1_r, ha2_r⟩ := hloop M.numRegs le_rfl (fun i => ys i.castSucc)
  have hget_last : M2.prog[bplP1Exit M + M.numRegs]? =
      some (.det (.setConst M.numRegs 0 (bplP1Exit M + M.numRegs + 1))) := by
    rw [bplBoostMachine_reset_getElem M (Nat.lt_succ_self M.numRegs)]; dsimp only [bplResetProg]
    rw [List.getElem?_append_right (by simp), List.length_map, List.length_range, Nat.sub_self]; rfl
  have hstep := rlWalkState_step_det M2 x (bplP1Exit M, regs1) M.numRegs ys _ _ _ (Prod.ext hpc_r rfl) hget_last
  dsimp only [lsExecInstr] at hstep; rw [ite_eq_left_iff.mpr (fun hn => absurd
    (by rw [hlen]; dsimp [bplP2Exit, bplP2Base, bplP1Exit, bplP1Base]; omega) hn)] at hstep
  dsimp only; rw [hstep]
  refine ⟨by dsimp [bplP2Base]; omega, validRegs_updateReg hB2 hv_r _ _,
    fun j hj => by dsimp; rw [updateReg_ne (by omega)]; exact hj0_r j hj,
    by dsimp; rw [updateReg_same (bpl_reg_lt (by omega)), Nat.zero_mod],
    by dsimp; rw [updateReg_ne (by omega)]; exact hl_r, by dsimp; rw [updateReg_ne (by omega)]; exact hb_r,
    by dsimp; rw [updateReg_ne (by omega)]; exact ha1_r, by dsimp; rw [updateReg_ne (by omega)]; exact ha2_r⟩

private theorem bpl_finish_exec (M : RLMachine) (x : Word) (regs2 : Nat → Nat) (a1 a2 : Bool)
    (ha1 : regs2 (M.numRegs + 4) = if a1 then 1 else 0)
    (ha2 : regs2 (M.numRegs + 5) = if a2 then 1 else 0) (rem : Nat) (hrem : 3 ≤ rem) (ys : Fin rem → Fin 2) :
    let M2 := bplBoostMachine M; let st := rlWalkState M2 x (bplP2Exit M, regs2) rem ys
    M2.prog[st.1]? = some (.det (.halt (a1 || a2))) ∧ st.1 < M2.prog.length := by
  let M2 := bplBoostMachine M; let B2 := lsRegBound M2.spaceExp x.length; let r := M.numRegs
  have h1_lt : 1 < B2 := by
    have := lsRegBound_ge_add_two (show 1 ≤ M2.spaceExp by dsimp [M2, bplBoostMachine]; omega) x.length; omega
  have hlenM2 : M2.prog.length = bplP2Exit M + 5 := bplBoostMachine_prog_length M
  have hf0 := bplBoostMachine_finish_getElem M (j := 0) (by decide)
  have hf1 := bplBoostMachine_finish_getElem M (j := 1) (by decide)
  have hf2 := bplBoostMachine_finish_getElem M (j := 2) (by decide)
  have hf3 := bplBoostMachine_finish_getElem M (j := 3) (by decide)
  have hf4 := bplBoostMachine_finish_getElem M (j := 4) (by decide)
  dsimp only [bplFinishProg] at hf0 hf1 hf2 hf3 hf4
  dsimp only; rw [rlWalkState_cast M2 x (bplP2Exit M, regs2) (by omega : rem = 3 + (rem - 3)) ys, rlWalkState_add]
  let zs : Fin 3 → Fin 2 := fun i => ys ⟨i.val, by omega⟩
  have hlt1 : bplP2Exit M + 1 < M2.prog.length := by omega
  have hlt2 : bplP2Exit M + 2 < M2.prog.length := by omega
  have hlt3 : bplP2Exit M + 3 < M2.prog.length := by omega
  have hlt4 : bplP2Exit M + 4 < M2.prog.length := by omega
  have h1 := rlWalkState_step_det M2 x (bplP2Exit M, regs2) 0 (fun i => zs i.castSucc.castSucc)
    (bplP2Exit M) regs2 _ rfl (by simpa using hf0)
  dsimp only [lsExecInstr] at h1; simp only [hlt1, ↓reduceIte] at h1
  have h2 := rlWalkState_step_det M2 x (bplP2Exit M, regs2) 1 (fun i => zs i.castSucc) _ _ _ h1 (by simpa using hf1)
  dsimp only [lsExecInstr] at h2; rw [updateReg_ne (by omega : r + 4 ≠ r + 3), ha1,
    updateReg_same (bpl_reg_lt (by omega : r + 3 < r + 6)), Nat.mod_eq_of_lt h1_lt] at h2
  have hhalt3 : ∀ stR, rlWalkState M2 x (bplP2Exit M + 3, stR) (rem - 3)
      (fun j => ys ⟨3 + j.val, by omega⟩) = (bplP2Exit M + 3, stR) :=
    fun stR => rlWalkState_halt_absorbing M2 x (bplP2Exit M + 3) stR true (by simpa using hf3) _ _
  cases a1 with
  | true =>
      simp only [hlt3, ↓reduceIte] at h2
      have h3 : rlWalkState M2 x (bplP2Exit M, regs2) 3 zs =
          (bplP2Exit M + 3, updateReg M2.numRegs B2 regs2 (r + 3) 1) := by
        change rlStepState M2 x (rlWalkState M2 x (bplP2Exit M, regs2) 2 (fun i => zs i.castSucc)) _ = _
        rw [h2]; exact rlStepState_halt_eq M2 x (bplP2Exit M + 3) _ true _ (by simpa using hf3)
      rw [show (fun i : Fin 3 => ys ⟨i.val, by omega⟩) = zs from rfl, h3, hhalt3]; exact ⟨by simpa using hf3, hlt3⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one, hlt2] at h2
      have h3 := rlWalkState_step_det M2 x (bplP2Exit M, regs2) 2 zs _ _ _ h2 (by simpa using hf2)
      dsimp only [lsExecInstr] at h3; rw [updateReg_ne (by omega : r + 5 ≠ r + 3), ha2,
        updateReg_same (bpl_reg_lt (by omega : r + 3 < r + 6)), Nat.mod_eq_of_lt h1_lt] at h3
      cases a2 with
      | true =>
          simp only [hlt3, ↓reduceIte] at h3
          rw [show (fun i : Fin 3 => ys ⟨i.val, by omega⟩) = zs from rfl, h3, hhalt3]
          exact ⟨by simpa using hf3, hlt3⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one, hlt4] at h3
          rw [show (fun i : Fin 3 => ys ⟨i.val, by omega⟩) = zs from rfl, h3,
            rlWalkState_halt_absorbing M2 x (bplP2Exit M + 4) _ false (by simpa using hf4)]
          exact ⟨by simpa using hf4, hlt4⟩

private theorem rlWalkState_split5 (M : RLMachine) (x : Word) (st : Nat × (Nat → Nat))
    {t1 t2 t3 t4 t5 total : Nat} (htot : total = t1 + t2 + t3 + t4 + t5) (xs : Fin total → Fin 2) :
    rlWalkState M x st total xs =
      let s1 := rlWalkState M x st t1 (fun i => xs ⟨i.val, by omega⟩)
      let s2 := rlWalkState M x s1 t2 (fun i => xs ⟨t1 + i.val, by omega⟩)
      let s3 := rlWalkState M x s2 t3 (fun i => xs ⟨t1 + t2 + i.val, by omega⟩)
      let s4 := rlWalkState M x s3 t4 (fun i => xs ⟨t1 + t2 + t3 + i.val, by omega⟩)
      rlWalkState M x s4 t5 (fun i => xs ⟨t1 + t2 + t3 + t4 + i.val, by omega⟩) := by
  subst htot; rw [rlWalkState_add, rlWalkState_add, rlWalkState_add, rlWalkState_add]

private theorem card_filter_or_prod {T : Nat} (f : (Fin T → Fin 2) → Bool) :
    let A := Fin T → Fin 2
    ((Finset.univ.filter (fun p : A × A => f p.1 || f p.2)).card : ℚ) / ((2 : ℚ) ^ T * (2 : ℚ) ^ T) =
      1 - (1 - ((Finset.univ.filter (fun c : A => f c = true)).card : ℚ) / (2 : ℚ) ^ T) ^ 2 := by
  intro A
  have hcard_split : ∀ {α : Type} [Fintype α] (q : α → Bool),
      (Finset.univ.filter (fun a => q a = true)).card +
      (Finset.univ.filter (fun a => !(q a))).card = Fintype.card α := by
    intro α _ q
    rw [← Finset.card_disjUnion _ _ (Finset.disjoint_filter.mpr fun a _ h1 h2 => by simp_all)]
    congr 1; ext a; simp only [Finset.mem_disjUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    cases q a <;> simp
  let c := (Finset.univ.filter (fun a : A => f a = true)).card
  let nc := (Finset.univ.filter (fun a : A => !(f a))).card
  have hsum1 : c + nc = Fintype.card A := hcard_split f
  have hcardA : Fintype.card A = 2 ^ T := by simp [A, Fintype.card_fin]
  let p_not := Finset.univ.filter (fun p : A × A => !(f p.1 || f p.2))
  have hsum2 : (Finset.univ.filter (fun p : A × A => f p.1 || f p.2)).card + p_not.card =
      Fintype.card (A × A) := hcard_split (fun p : A × A => f p.1 || f p.2)
  have hp_not_eq : p_not = Finset.univ.filter (fun a : A => !(f a)) ×ˢ
      Finset.univ.filter (fun b : A => !(f b)) := by ext ⟨a, b⟩; simp [p_not, Finset.mem_product, Bool.not_or]
  have hp_not_card : p_not.card = nc * nc := by rw [hp_not_eq, Finset.card_product]
  have hcardAA : Fintype.card (A × A) = 2 ^ T * 2 ^ T := by rw [Fintype.card_prod, hcardA]
  have h2pos : (2 : ℚ) ^ T ≠ 0 := by positivity
  have hc_q : (c : ℚ) + (nc : ℚ) = (2 : ℚ) ^ T := by exact_mod_cast (hsum1.trans hcardA)
  have hnc_q : (nc : ℚ) = (2 : ℚ) ^ T - (c : ℚ) := by linarith
  have hp_q : ((Finset.univ.filter (fun p : A × A => f p.1 || f p.2)).card : ℚ) +
      (nc : ℚ) * (nc : ℚ) = (2 : ℚ) ^ T * (2 : ℚ) ^ T := by
    exact_mod_cast (by rw [← hp_not_card]; exact hsum2.trans hcardAA)
  have hmain : ((Finset.univ.filter (fun p : A × A => f p.1 || f p.2)).card : ℚ) =
      (2 : ℚ) ^ T * (2 : ℚ) ^ T - ((2 : ℚ) ^ T - (c : ℚ)) * ((2 : ℚ) ^ T - (c : ℚ)) := by
    rw [hnc_q] at hp_q; linarith
  rw [hmain]; field_simp [h2pos]; ring

/-- **Machine Inclusion `RL ⊆ BPL` (`inRL_subset_inBPL`):** Every one-sided randomized logspace
language has a bounded-error (`2/3` vs `1/3`) machine running two independent clock-synchronized
passes sequentially using disjoint coin flips. -/
theorem inRL_subset_inBPL (L : Word → Bool) (hL : InRL L) : InBPL L := by
  obtain ⟨M, hM, hRL⟩ := hL; refine ⟨bplBoostMachine M, bplBoostMachine_wf hM, fun x => ?_⟩
  obtain ⟨hHalt, hTrue, hFalse⟩ := hRL x
  let M2 := bplBoostMachine M; let B2 := lsRegBound M2.spaceExp x.length
  let Bold := lsRegBound M.spaceExp x.length; let r := M.numRegs; let T := M.timeBound x.length
  let totalT := M2.timeBound x.length; let S1 := bplP1Base M; let P := 3 * T + 4; let R := r + 1
  let off1 := S1; let off2 := S1 + P + R
  have hB2 : 0 < B2 := lsRegBound_pos _ _; have hBold : 0 < Bold := lsRegBound_pos _ _
  have hlen := bplBoostMachine_prog_length M
  have hTotal_ge : off2 + P + 3 ≤ totalT := by
    dsimp only [off2, P, R, S1, bplP1Base, totalT, M2, bplBoostMachine, RLMachine.timeBound, T]
    have hpow : 1 ≤ (x.length + 2) ^ M.timeExp := Nat.pow_pos (by omega)
    have h1 : 6 * (M.timeCoeff * (x.length + 2) ^ M.timeExp) ≤
        7 * (M.timeCoeff * (x.length + 2) ^ M.timeExp) := by omega
    have h2 : M.spaceExp + M.timeExp + M.numRegs + 18 ≤
        (M.spaceExp + M.timeExp + M.numRegs + 30) * (x.length + 2) ^ M.timeExp :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ hpow)
    nlinarith
  let coins1 (xs : Fin totalT → Fin 2) : Fin T → Fin 2 := fun t => xs ⟨off1 + (3 * t.val + 2), by omega⟩
  let coins2 (xs : Fin totalT → Fin 2) : Fin T → Fin 2 := fun t => xs ⟨off2 + (3 * t.val + 2), by omega⟩
  let accOf (c : Fin T → Fin 2) : Bool :=
    let u := rlWalkState M x (0, zeroRegs) T c
    rlIsAccept M x.length ⟨encodeCfg Bold r u.1 u.2,
      encodeCfg_lt hBold (rlWalkState_valid M hM x hM.1 (validRegs_zeroRegs hBold) T c).1 _⟩
  have hEndState : ∀ xs : Fin totalT → Fin 2, let st := rlWalkState M2 x (0, zeroRegs) totalT xs
      M2.prog[st.1]? = some (.det (.halt (accOf (coins1 xs) || accOf (coins2 xs)))) ∧ st.1 < M2.prog.length := by
    intro xs; dsimp only
    rw [rlWalkState_split5 M2 x (0, zeroRegs)
      (by dsimp [off2] at hTotal_ge; omega : totalT = S1 + P + R + P + (totalT - (off2 + P))) xs]; dsimp only
    let xs1 : Fin S1 → Fin 2 := fun i => xs ⟨i.val, by omega⟩
    let xp1 : Fin P → Fin 2 := fun j => xs ⟨S1 + j.val, by omega⟩
    let xrst : Fin R → Fin 2 := fun j => xs ⟨S1 + P + j.val, by omega⟩
    let xp2 : Fin P → Fin 2 := fun j => xs ⟨S1 + P + R + j.val, by omega⟩
    let xfin : Fin (totalT - (off2 + P)) → Fin 2 := fun j => xs ⟨S1 + P + R + P + j.val, by omega⟩
    let st_s := rlWalkState M2 x (0, zeroRegs) S1 xs1
    obtain ⟨hs_pc, hs_v, hs_j, hs_r, hs_l, hs_b, _, _⟩ := bpl_setup_exec M hM x xs1
    rw [show rlWalkState M2 x (0, zeroRegs) S1 xs1 = (S1, st_s.2) from Prod.ext hs_pc rfl]
    let st_p1 := rlWalkState M2 x (S1, st_s.2) P xp1
    obtain ⟨hp1_pc, hp1_v, hp1_l, hp1_b, _, hp1_a⟩ := bpl_pass_exec M hM x S1 (r + 4) (Or.inl rfl)
      (by rw [hlen]; dsimp [bplP2Exit, bplP2Base, bplP1Exit, bplP1Base, S1]; omega)
      (fun idx hi => bplBoostMachine_pass_getElem M false hi) st_s.2 hs_v hs_j hs_r hs_l hs_b hHalt xp1
    rw [show rlWalkState M2 x (S1, st_s.2) P xp1 = (bplP1Exit M, st_p1.2) from Prod.ext hp1_pc rfl]
    let st_r := rlWalkState M2 x (bplP1Exit M, st_p1.2) R xrst
    obtain ⟨hr_pc, hr_v, hr_j, hr_r, hr_l, hr_b, hr_a1, _⟩ := bpl_reset_exec M x st_p1.2 hp1_v hp1_l hp1_b xrst
    rw [show rlWalkState M2 x (bplP1Exit M, st_p1.2) R xrst = (bplP2Base M, st_r.2) from Prod.ext hr_pc rfl]
    let st_p2 := rlWalkState M2 x (bplP2Base M, st_r.2) P xp2
    obtain ⟨hp2_pc, _, _, _, hp2_o, hp2_a⟩ := bpl_pass_exec M hM x (bplP2Base M) (r + 5) (Or.inr rfl)
      (by rw [hlen]; dsimp [bplP2Exit, bplP2Base, bplP1Exit, bplP1Base]; omega)
      (fun idx hi => bplBoostMachine_pass_getElem M true hi) st_r.2 hr_v hr_j hr_r hr_l hr_b hHalt xp2
    rw [show rlWalkState M2 x (bplP2Base M, st_r.2) P xp2 = (bplP2Exit M, st_p2.2) from Prod.ext hp2_pc rfl]
    have ha1_val : st_p2.2 (r + 4) = if accOf (coins1 xs) then 1 else 0 := by
      have hoth : (if r + 5 = r + 4 then r + 5 else r + 4) = r + 4 :=
        ite_eq_right_iff.mpr (fun h => absurd h (by omega))
      dsimp [st_p2] at hp2_o ⊢; rw [hoth] at hp2_o; rw [hp2_o, hr_a1]; exact hp1_a
    exact bpl_finish_exec M x st_p2.2 (accOf (coins1 xs)) (accOf (coins2 xs)) ha1_val hp2_a
      (totalT - (off2 + P)) (by dsimp [off2] at hTotal_ge; omega) xfin
  have hCfgEq : ∀ xs : Fin totalT → Fin 2,
      (walkStep (boolStepToFin2 (rlStep1 M2 (bplBoostMachine_wf hM) x))
        ⟨0, M2.configCount_pos (bplBoostMachine_wf hM) x.length⟩ totalT xs).val =
      encodeCfg B2 M2.numRegs (rlWalkState M2 x (0, zeroRegs) totalT xs).1
        (rlWalkState M2 x (0, zeroRegs) totalT xs).2 :=
    fun xs => walkStep_rlStep1_eq_encodeCfg M2 (bplBoostMachine_wf hM) x totalT xs
  have hAccEq : ∀ xs : Fin totalT → Fin 2,
      rlIsAccept M2 x.length (walkStep (boolStepToFin2 (rlStep1 M2 (bplBoostMachine_wf hM) x))
        ⟨0, M2.configCount_pos (bplBoostMachine_wf hM) x.length⟩ totalT xs) =
        (accOf (coins1 xs) || accOf (coins2 xs)) := fun xs => by
    dsimp only [rlIsAccept]; rw [hCfgEq xs, pcOf_encodeCfg hB2, (hEndState xs).1]
    cases (accOf (coins1 xs) || accOf (coins2 xs)) <;> rfl
  have hPacc : rlAcceptProb M hM x =
      ((Finset.univ.filter (fun c : Fin T → Fin 2 => accOf c = true)).card : ℚ) / (2 : ℚ) ^ T := by
    dsimp only [rlAcceptProb, walkAcceptProb]
    have hcard_eq : (Finset.univ.filter (fun c : Fin T → Fin 2 =>
        rlIsAccept M x.length (walkStep (boolStepToFin2 (rlStep1 M hM x))
          ⟨0, M.configCount_pos hM x.length⟩ T c))).card =
        (Finset.univ.filter (fun c : Fin T → Fin 2 => accOf c = true)).card := by
      congr 1; refine Finset.filter_congr fun c _ => ?_; dsimp only [accOf]
      rw [show walkStep (boolStepToFin2 (rlStep1 M hM x)) ⟨0, M.configCount_pos hM x.length⟩ T c =
          ⟨encodeCfg Bold r (rlWalkState M x (0, zeroRegs) T c).1 (rlWalkState M x (0, zeroRegs) T c).2,
            encodeCfg_lt hBold (rlWalkState_valid M hM x hM.1 (validRegs_zeroRegs hBold) T c).1 _⟩
        from Fin.ext (walkStep_rlStep1_eq_encodeCfg M hM x T c)]
    dsimp only [T] at hcard_eq ⊢; rw [hcard_eq]
  let isC1 (j : Fin totalT) : Bool := decide (off1 ≤ j.val ∧ j.val < off1 + 3 * T ∧ (j.val - off1) % 3 = 2)
  let isC2 (j : Fin totalT) : Bool := decide (off2 ≤ j.val ∧ j.val < off2 + 3 * T ∧ (j.val - off2) % 3 = 2)
  let RestIdx := { j : Fin totalT // !(isC1 j || isC2 j) }
  let splitEquiv : (Fin totalT → Fin 2) ≃ ((Fin T → Fin 2) × (Fin T → Fin 2)) × (RestIdx → Fin 2) :=
    { toFun := fun xs => ((coins1 xs, coins2 xs), fun j => xs j.1)
      invFun := fun ⟨⟨c1, c2⟩, cr⟩ j =>
        if hc1 : off1 ≤ j.val ∧ j.val < off1 + 3 * T ∧ (j.val - off1) % 3 = 2 then c1 ⟨(j.val - off1) / 3, by omega⟩
        else if hc2 : off2 ≤ j.val ∧ j.val < off2 + 3 * T ∧ (j.val - off2) % 3 = 2 then
          c2 ⟨(j.val - off2) / 3, by omega⟩
        else cr ⟨j, by simp only [isC1, isC2, Bool.not_eq_true', Bool.or_eq_false_iff,
          decide_eq_false_iff_not]; exact ⟨hc1, hc2⟩⟩
      left_inv := fun xs => funext fun j => by
        dsimp; split_ifs <;> [ (dsimp [coins1]; congr 1; exact Fin.ext (by dsimp; omega));
          (dsimp [coins2]; congr 1; exact Fin.ext (by dsimp; omega)); rfl ]
      right_inv := fun ⟨⟨c1, c2⟩, cr⟩ => Prod.ext (Prod.ext (funext fun t => by
        dsimp [coins1]; have ht := t.isLt; split_ifs with h1 <;> [exact congrArg c1 (Fin.ext (by dsimp; omega));
          exact absurd ⟨by omega, by omega, by rw [Nat.add_sub_cancel_left]; omega⟩ h1;
          exact absurd ⟨by omega, by omega, by rw [Nat.add_sub_cancel_left]; omega⟩ h1])
        (funext fun t => by
          dsimp [coins2]; have ht := t.isLt; split_ifs with h1 h2 <;> [ (dsimp [off1, off2] at h1; omega);
            exact congrArg c2 (Fin.ext (by dsimp; omega));
            exact absurd ⟨by omega, by omega, by rw [Nat.add_sub_cancel_left]; omega⟩ h2]))
        (funext fun ⟨j, hj⟩ => by
          dsimp; simp only [isC1, isC2, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hj
          split_ifs with h1 h2 <;> [exact absurd h1 hj.1; exact absurd h2 hj.2; rfl]) }
  have hProb2 : rlAcceptProb M2 (bplBoostMachine_wf hM) x = 1 - (1 - rlAcceptProb M hM x) ^ 2 := by
    let A := Fin T → Fin 2; let Rfun := RestIdx → Fin 2
    have hcard_filt : (Finset.univ.filter (fun xs : Fin totalT → Fin 2 =>
          accOf (coins1 xs) || accOf (coins2 xs))).card =
        (Finset.univ.filter (fun p : A × A => accOf p.1 || accOf p.2)).card * Fintype.card Rfun := by
      rw [← Finset.card_univ (α := Rfun), ← Finset.card_product]
      refine Finset.card_bij (fun xs _ => splitEquiv xs)
        (fun xs hxs => by simpa [splitEquiv] using hxs) (fun _ _ _ _ h => splitEquiv.injective h)
        fun ⟨p, rfn⟩ hpr => ⟨splitEquiv.symm (p, rfn), by
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hpr ⊢
          have heq := splitEquiv.apply_symm_apply (p, rfn)
          rw [show coins1 (splitEquiv.symm (p, rfn)) = p.1 from congrArg (fun z => z.1.1) heq,
            show coins2 (splitEquiv.symm (p, rfn)) = p.2 from congrArg (fun z => z.1.2) heq]
          exact hpr.1, splitEquiv.apply_symm_apply _⟩
    have hcard_tot : 2 ^ totalT = (2 ^ T * 2 ^ T) * Fintype.card Rfun := by
      rw [← (by simp [Fintype.card_fin] : Fintype.card (Fin totalT → Fin 2) = 2 ^ totalT),
        ← (by simp [A, Fintype.card_prod, Fintype.card_fin] :
          Fintype.card ((A × A) × Rfun) = (2 ^ T * 2 ^ T) * Fintype.card Rfun)]
      exact Fintype.card_congr splitEquiv
    have hRpos : (Fintype.card Rfun : ℚ) ≠ 0 := by
      have : 0 < Fintype.card Rfun := Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩; positivity
    conv_lhs => dsimp only [rlAcceptProb, walkAcceptProb]
    have hfilt_eq : Finset.univ.filter (fun xs : Fin totalT → Fin 2 =>
        rlIsAccept M2 x.length (walkStep (boolStepToFin2 (rlStep1 M2 (bplBoostMachine_wf hM) x))
          ⟨0, M2.configCount_pos (bplBoostMachine_wf hM) x.length⟩ (M2.timeBound x.length) xs)) =
        Finset.univ.filter (fun xs : Fin totalT → Fin 2 => accOf (coins1 xs) || accOf (coins2 xs)) := by
      ext xs; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hAccEq xs]
    have hcard_tot_q : (2 : ℚ) ^ totalT = ((2 : ℚ) ^ T * (2 : ℚ) ^ T) * (Fintype.card Rfun : ℚ) := by
      exact_mod_cast hcard_tot
    change ((Finset.univ.filter _).card : ℚ) / (2 : ℚ) ^ totalT = _
    rw [hfilt_eq, hcard_filt]; push_cast
    rw [hcard_tot_q, mul_div_mul_right _ _ hRpos, card_filter_or_prod accOf, ← hPacc]
  have hp1 : rlAcceptProb M hM x ≤ 1 := by
    rw [hPacc]
    have hle : (Finset.univ.filter (fun c : Fin T → Fin 2 => accOf c = true)).card ≤ 2 ^ T :=
      le_trans (Finset.card_filter_le _ _) (by simp [Fintype.card_fin])
    exact div_le_one_of_le₀ (by exact_mod_cast hle) (by positivity)
  refine ⟨fun xs => ?_, fun hLx => ?_, fun hLx => ?_⟩
  · dsimp only [rlIsHalted]; rw [hCfgEq xs, pcOf_encodeCfg hB2, (hEndState xs).1]
  · rw [hProb2]; exact (bpl_two_complement_bound (rlAcceptProb M hM x) hp1).1 (hTrue hLx)
  · rw [hProb2]; exact (bpl_two_complement_bound (rlAcceptProb M hM x) hp1).2 (hFalse hLx)

/-! ## Section 5: Concrete `SC²` Machine Model & Structured Compiler Combinators -/

/-- Instruction set for deterministic `poly(n)`-time, `O(log² n)`-space machines operating over
`O(log n)`-bit word registers, a bounded word-list key store, and an explicit pair stack. -/
inductive SCInstr : Type where
  | det (ins : LSInstr)
  | sub (dst a b next : Nat)
  | bitTest (dst valReg bitReg next : Nat)
  | keyPush (src next : Nat)
  | keyGet (dst idxReg next : Nat)
  | stkPush (rLvl rSeed next : Nat)
  | stkPop (dLvl dSeed nEmpty nNonEmpty : Nat)
  deriving DecidableEq, Repr

/-- Register-index and jump-target validity predicate for an `SCInstr`. -/
def SCInstr.valid (r lim : Nat) : SCInstr → Bool
  | .det ins => ins.valid r lim
  | .sub d a b nxt => decide (d < r ∧ a < r ∧ b < r ∧ nxt < lim)
  | .bitTest d v b nxt => decide (d < r ∧ v < r ∧ b < r ∧ nxt < lim)
  | .keyPush s nxt => decide (s < r ∧ nxt < lim)
  | .keyGet d i nxt => decide (d < r ∧ i < r ∧ nxt < lim)
  | .stkPush l s nxt => decide (l < r ∧ s < r ∧ nxt < lim)
  | .stkPop l s nE nNE => decide (l < r ∧ s < r ∧ nE < lim ∧ nNE < lim)

/-- Concrete execution state of an `SCMachine`: program counter `pc`, word registers `regs`,
appended hash-key words `keys`, and DFS evaluation stack `stk`. -/
structure SCState where
  -- Current program counter.
  pc : Nat
  -- Bounded word registers (`< B`).
  regs : Nat → Nat
  -- Hash-key word table (`keys.length ≤ O(log n)`).
  keys : List Nat
  -- Explicit traversal stack (`stk.length ≤ O(log n)`).
  stk : List (Nat × Nat)

/-- Concrete simultaneous `poly(n)`-time, `O(log² n)`-space deterministic machine. -/
structure SCMachine where
  -- Constant number of `O(log n)`-bit word registers.
  numRegs : Nat
  -- Word exponent `k` giving register modulus `B = (n + 2)^k`.
  spaceExp : Nat
  -- Linear-logarithmic capacity multiplier for `keys`.
  memCoeff : Nat
  -- Linear-logarithmic capacity multiplier for `stk`.
  stkCoeff : Nat
  -- Polynomial step multiplier (`≥ 1`).
  timeCoeff : Nat
  -- Polynomial step exponent.
  timeExp : Nat
  -- `log²`-bit total space multiplier (`≥ 1`).
  spaceCoeff : Nat
  -- Finite instruction sequence.
  prog : List SCInstr
  deriving DecidableEq, Repr

/-- Capacity bound `O(log n)` words for `keys` on input length `n`. -/
def SCMachine.memCap (M : SCMachine) (n : Nat) : Nat := M.memCoeff * (Nat.log2 (n + 2) + 1)

/-- Capacity bound `O(log n)` frames for `stk` on input length `n`. -/
def SCMachine.stkCap (M : SCMachine) (n : Nat) : Nat := M.stkCoeff * (Nat.log2 (n + 2) + 1)

/-- Bit-width `O(log n)` per machine word on input length `n`. -/
def SCMachine.wordBits (M : SCMachine) (n : Nat) : Nat := M.spaceExp * (Nat.log2 (n + 2) + 1)

/-- Total active word count in an `SCState`. -/
def SCMachine.wordCount (M : SCMachine) (st : SCState) : Nat :=
  M.numRegs + st.keys.length + 2 * st.stk.length

/-- Total active bit-space used by `st` on input length `n`. -/
def SCMachine.bitSpace (M : SCMachine) (n : Nat) (st : SCState) : Nat :=
  M.wordCount st * M.wordBits n

/-- Deterministic `O(log² n)` bit-space bound `spaceCoeff * (log₂ (n + 2) + 1)²`. -/
def SCMachine.spaceBound (M : SCMachine) (n : Nat) : Nat :=
  M.spaceCoeff * (Nat.log2 (n + 2) + 1) ^ 2

/-- Deterministic polynomial time bound `timeCoeff * (n + 2)^timeExp`. -/
def SCMachine.timeBound (M : SCMachine) (n : Nat) : Nat :=
  M.timeCoeff * (n + 2) ^ M.timeExp

/-- Well-formedness of an `SCMachine`. -/
def SCMachine.WellFormed (M : SCMachine) : Prop :=
  0 < M.prog.length ∧ 1 ≤ M.numRegs ∧ 1 ≤ M.spaceExp ∧ 1 ≤ M.timeCoeff ∧ 1 ≤ M.spaceCoeff ∧
  (∀ ins ∈ M.prog, ins.valid M.numRegs M.prog.length = true) ∧
  (∀ n : Nat, (M.numRegs + M.memCap n + 2 * M.stkCap n) * M.wordBits n ≤ M.spaceBound n)

/-- Single deterministic small-step transition of an `SCMachine`. -/
def scStep (prog : List SCInstr) (r B memCap stkCap : Nat) (x : Word) (st : SCState) : SCState :=
  let jmp (nxt : Nat) : Nat := if nxt < prog.length then nxt else st.pc
  match prog[st.pc]? with
  | none => st
  | some (.det ins) =>
      let res := lsExecInstr prog.length r B x st.pc st.regs ins
      { st with pc := res.1, regs := res.2 }
  | some (.sub d a b nxt) =>
      { st with pc := jmp nxt, regs := updateReg r B st.regs d (st.regs a - st.regs b) }
  | some (.bitTest d v b nxt) =>
      let bit := if Nat.testBit (st.regs v) (st.regs b) then 1 else 0
      { st with pc := jmp nxt, regs := updateReg r B st.regs d bit }
  | some (.keyPush s nxt) =>
      let keys' := if st.keys.length < memCap then st.keys ++ [st.regs s % B] else st.keys
      { st with pc := jmp nxt, keys := keys' }
  | some (.keyGet d idx nxt) =>
      { st with pc := jmp nxt, regs := updateReg r B st.regs d (st.keys.getD (st.regs idx) 0) }
  | some (.stkPush l s nxt) =>
      let stk' := if st.stk.length < stkCap then (st.regs l % B, st.regs s % B) :: st.stk else st.stk
      { st with pc := jmp nxt, stk := stk' }
  | some (.stkPop l s nE nNE) =>
      match st.stk with
      | [] => { st with pc := jmp nE }
      | (lv, sd) :: rest =>
          { st with pc := jmp nNE, regs := updateReg r B (updateReg r B st.regs l lv) s sd, stk := rest }

/-- Initial all-zero state of an `SCMachine`. -/
def scInit : SCState := { pc := 0, regs := zeroRegs, keys := [], stk := [] }

/-- `t`-step state iteration from an arbitrary starting `SCState`. -/
def scIter (M : SCMachine) (x : Word) (st : SCState) (t : Nat) : SCState :=
  (scStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) (M.memCap x.length) (M.stkCap x.length) x)^[t] st

/-- `t`-step execution of `M` on input `x` from `scInit`. -/
def scRun (M : SCMachine) (x : Word) (t : Nat) : SCState := scIter M x scInit t

/-- Complexity class `SC² := DTIME(poly(n)) ∩ DSPACE(O(log² n))`: languages decided by a
well-formed `SCMachine` halting in `≤ M.timeBound |x|` steps while using `≤ O(log² |x|)` bits
at every single intermediate configuration. -/
def InSC2 (L : Word → Bool) : Prop :=
  ∃ (M : SCMachine) (_hM : M.WellFormed), ∀ x : Word,
    (∀ t ≤ M.timeBound x.length, M.bitSpace x.length (scRun M x t) ≤ M.spaceBound x.length) ∧
    M.prog[(scRun M x (M.timeBound x.length)).pc]? = some (.det (.halt (L x)))

private theorem lsExecInstr_pc_lt {progLen r B : Nat} (x : Word) {pc : Nat} (hpc : pc < progLen)
    (regs : Nat → Nat) (ins : LSInstr) : (lsExecInstr progLen r B x pc regs ins).1 < progLen := by
  cases ins <;> dsimp only [lsExecInstr]
  all_goals first | exact hpc | (split_ifs <;> assumption)

private theorem scStep_preserves_bounds (M : SCMachine) (_hM : M.WellFormed) (x : Word) (st : SCState)
    (hpc : st.pc < M.prog.length)
    (hkeys : st.keys.length ≤ M.memCap x.length) (hstk : st.stk.length ≤ M.stkCap x.length) :
    let st' := scStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) (M.memCap x.length)
      (M.stkCap x.length) x st
    st'.pc < M.prog.length ∧ st'.keys.length ≤ M.memCap x.length ∧ st'.stk.length ≤ M.stkCap x.length := by
  rcases st with ⟨pc, regs, keys, stk⟩
  dsimp only [scStep] at *
  cases hget : M.prog[pc]? with
  | none => exact ⟨hpc, hkeys, hstk⟩
  | some ins =>
      cases ins with
      | det i0 => exact ⟨lsExecInstr_pc_lt x hpc regs i0, hkeys, hstk⟩
      | sub _ _ _ nxt | bitTest _ _ _ nxt | keyGet _ _ nxt =>
          dsimp only; split_ifs <;> exact ⟨‹_›, hkeys, hstk⟩
      | keyPush s nxt =>
          dsimp only; refine ⟨by split_ifs <;> assumption, ?_, hstk⟩
          split_ifs with hk <;> simp [hkeys, hk]
      | stkPush l s nxt =>
          dsimp only; refine ⟨by split_ifs <;> assumption, hkeys, ?_⟩
          split_ifs with hs <;> simp [hstk, hs]
      | stkPop l s nE nNE =>
          cases stk with
          | nil => exact ⟨by dsimp; split_ifs <;> assumption, hkeys, by dsimp; omega⟩
          | cons hd rest =>
              dsimp at hstk ⊢; exact ⟨by split_ifs <;> assumption, hkeys, by omega⟩

private theorem lsExecInstr_validRegs {progLen r B : Nat} (hB : 0 < B) (x : Word) (pc : Nat)
    {regs : Nat → Nat} (hregs : ValidRegs B r regs) (ins : LSInstr) :
    ValidRegs B r (lsExecInstr progLen r B x pc regs ins).2 := by
  cases ins <;> dsimp only [lsExecInstr]
  all_goals first
    | exact hregs
    | exact validRegs_updateReg hB hregs _ _
    | exact validRegs_updateReg hB (validRegs_updateReg hB hregs _ _) _ _

private theorem scStep_preserves_validRegs (M : SCMachine) (x : Word) (st : SCState)
    (hregs : ValidRegs (lsRegBound M.spaceExp x.length) M.numRegs st.regs) :
    ValidRegs (lsRegBound M.spaceExp x.length) M.numRegs
      (scStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) (M.memCap x.length)
        (M.stkCap x.length) x st).regs := by
  have hB := lsRegBound_pos M.spaceExp x.length
  dsimp only [scStep]; cases M.prog[st.pc]? with
  | none => exact hregs
  | some ins =>
      cases ins with
      | det i0 => exact lsExecInstr_validRegs hB x st.pc hregs i0
      | sub _ _ _ _ | bitTest _ _ _ _ | keyGet _ _ _ => exact validRegs_updateReg hB hregs _ _
      | keyPush _ _ | stkPush _ _ _ => exact hregs
      | stkPop _ _ _ _ =>
          cases st.stk with
          | nil => exact hregs
          | cons _ _ => exact validRegs_updateReg hB (validRegs_updateReg hB hregs _ _) _ _

private theorem scRun_validRegs (M : SCMachine) (x : Word) :
    ∀ t : Nat, ValidRegs (lsRegBound M.spaceExp x.length) M.numRegs (scRun M x t).regs
  | 0 => validRegs_zeroRegs (lsRegBound_pos M.spaceExp x.length)
  | t + 1 => by
      dsimp only [scRun, scIter]; rw [Function.iterate_succ_apply']
      exact scStep_preserves_validRegs M x _ (scRun_validRegs M x t)

/-- Structured `SCMachine` compiler combinator or invariant `scRun_bitSpace_le`. -/
theorem scRun_bitSpace_le (M : SCMachine) (hM : M.WellFormed) (x : Word) :
    ∀ t : Nat, M.bitSpace x.length (scRun M x t) ≤ M.spaceBound x.length := by
  have hgen : ∀ t : Nat, (scRun M x t).pc < M.prog.length ∧
      (scRun M x t).keys.length ≤ M.memCap x.length ∧
      (scRun M x t).stk.length ≤ M.stkCap x.length := by
    intro t; induction t with
    | zero => exact ⟨hM.1, Nat.zero_le _, Nat.zero_le _⟩
    | succ t ih =>
        dsimp only [scRun, scIter]; rw [Function.iterate_succ_apply']
        exact scStep_preserves_bounds M hM x _ ih.1 ih.2.1 ih.2.2
  intro t
  have hb := hgen t
  have hwc : M.wordCount (scRun M x t) ≤ M.numRegs + M.memCap x.length + 2 * M.stkCap x.length := by
    dsimp only [SCMachine.wordCount]; omega
  exact le_trans (Nat.mul_le_mul_right _ hwc) (hM.2.2.2.2.2.2 x.length)

private theorem scStep_halt_absorbing (M : SCMachine) (x : Word) (st : SCState) (b : Bool)
    (h : M.prog[st.pc]? = some (.det (.halt b))) :
    scStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) (M.memCap x.length) (M.stkCap x.length) x st = st := by
  dsimp only [scStep]; rw [h]; rfl

/-- Structured `SCMachine` compiler combinator or invariant `scIter_halt_absorbing`. -/
theorem scIter_halt_absorbing (M : SCMachine) (x : Word) (st : SCState) (b : Bool)
    (h : M.prog[st.pc]? = some (.det (.halt b))) : ∀ k : Nat, scIter M x st k = st
  | 0 => rfl
  | k + 1 => by
      have ih := scIter_halt_absorbing M x st b h k
      dsimp only [scIter] at ih ⊢
      rw [Function.iterate_succ_apply, scStep_halt_absorbing M x st b h, ih]

/-- Structured single-exit control-flow AST compiling directly to flat `List SCInstr`. -/
inductive SCBlock : Type where
  | atom (mk : Nat → SCInstr)
  | seq (b₁ b₂ : SCBlock)
  | ifEq (a b : Nat) (bT bE : SCBlock)
  | ifLt (a b : Nat) (bT bE : SCBlock)
  | ifInput (idx : Nat) (b1 b0 : SCBlock)
  | whileLt (iReg bndReg : Nat) (body : SCBlock)
  | whileStk (dLvl dSeed : Nat) (body : SCBlock)

/-- Exact compiled instruction length of an `SCBlock`. -/
def SCBlock.len : SCBlock → Nat
  | .atom _ => 1
  | .seq b₁ b₂ => b₁.len + b₂.len
  | .ifEq _ _ bT bE | .ifLt _ _ bT bE | .ifInput _ bT bE => 1 + bT.len + 1 + bE.len
  | .whileLt _ _ body | .whileStk _ _ body => 1 + body.len + 1

/-- Unconditional jump encoded as `.branchEq 0 0 target target` (valid whenever `1 ≤ r`). -/
def scJump (target : Nat) : SCInstr := .det (.branchEq 0 0 target target)

/-- Helper embedding an `LSInstr` block builder into `SCBlock`. -/
def scDet (mk : Nat → LSInstr) : SCBlock := .atom fun nxt => .det (mk nxt)

/-- No-op single-step `SCBlock`. -/
def scSkip : SCBlock := .atom scJump

/-- Sequential list-fold composition of `SCBlock`s. -/
def scSeqList : List SCBlock → SCBlock
  | [] => scSkip
  | [b] => b
  | b :: bs => .seq b (scSeqList bs)

/-- Compiles `SCBlock` placed at absolute offset `off` into flat `List SCInstr`. -/
def scCompile (off : Nat) : SCBlock → List SCInstr
  | .atom mk => [mk (off + 1)]
  | .seq b₁ b₂ => scCompile off b₁ ++ scCompile (off + b₁.len) b₂
  | .ifEq a b bT bE =>
      [.det (.branchEq a b (off + 1) (off + 1 + bT.len + 1))] ++ scCompile (off + 1) bT ++
        [scJump (off + 1 + bT.len + 1 + bE.len)] ++ scCompile (off + 1 + bT.len + 1) bE
  | .ifLt a b bT bE =>
      [.det (.branchLt a b (off + 1) (off + 1 + bT.len + 1))] ++ scCompile (off + 1) bT ++
        [scJump (off + 1 + bT.len + 1 + bE.len)] ++ scCompile (off + 1 + bT.len + 1) bE
  | .ifInput idx b1 b0 =>
      [.det (.branchInput idx (off + 1) (off + 1 + b1.len + 1))] ++ scCompile (off + 1) b1 ++
        [scJump (off + 1 + b1.len + 1 + b0.len)] ++ scCompile (off + 1 + b1.len + 1) b0
  | .whileLt iReg bndReg body =>
      [.det (.branchLt iReg bndReg (off + 1) (off + 1 + body.len + 1))] ++
        scCompile (off + 1) body ++ [scJump off]
  | .whileStk dLvl dSeed body =>
      [.stkPop dLvl dSeed (off + 1 + body.len + 1) (off + 1)] ++
        scCompile (off + 1) body ++ [scJump off]

/-- Structured `SCMachine` compiler combinator or invariant `scCompile_length`. -/
theorem scCompile_length (off : Nat) (b : SCBlock) : (scCompile off b).length = b.len := by
  induction b generalizing off with
  | atom _ => rfl
  | seq b₁ b₂ ih₁ ih₂ => simp [scCompile, SCBlock.len, ih₁, ih₂]
  | ifEq _ _ _ _ ihT ihE | ifLt _ _ _ _ ihT ihE | ifInput _ _ _ ihT ihE =>
      simp [scCompile, SCBlock.len, ihT, ihE]; omega
  | whileLt _ _ _ ih | whileStk _ _ _ ih => simp [scCompile, SCBlock.len, ih]; omega

/-- Syntactic validity of an `SCBlock` relative to register count `r` and absolute exit bound `lim`. -/
def SCBlock.Valid (r off lim : Nat) (b : SCBlock) : Prop :=
  ∀ ins ∈ scCompile off b, ins.valid r lim = true

/-- Structured `SCMachine` compiler combinator or invariant `scBlock_valid_mono`. -/
theorem scBlock_valid_mono {r off l₁ l₂ : Nat} (hl : l₁ ≤ l₂) {b : SCBlock}
    (h : b.Valid r off l₁) : b.Valid r off l₂ := by
  intro ins hins; have hv := h ins hins
  cases ins with
  | det i0 => exact LSInstr.valid_mono le_rfl hl i0 hv
  | sub _ _ _ _ | bitTest _ _ _ _ | keyPush _ _ | keyGet _ _ _ | stkPush _ _ _ =>
      simp only [SCInstr.valid, decide_eq_true_eq] at hv ⊢; omega
  | stkPop _ _ _ _ => simp only [SCInstr.valid, decide_eq_true_eq] at hv ⊢; omega

/-- Slice embedding predicate stating `P[off .. off + b.len)` equals `scCompile off b`. -/
def SCFits (P : List SCInstr) (off : Nat) (b : SCBlock) : Prop :=
  off + b.len ≤ P.length ∧ ∀ i < b.len, let cs := scCompile off b; P[off + i]? = cs[i]?

/-- Structured `SCMachine` compiler combinator or invariant `scFits_refl`. -/
theorem scFits_refl (b : SCBlock) : SCFits (scCompile 0 b) 0 b :=
  ⟨by simp [scCompile_length], fun _ _ => by simp⟩

/-- Structured `SCMachine` compiler combinator or invariant `scFits_atom`. -/
theorem scFits_atom {P : List SCInstr} {off : Nat} {mk : Nat → SCInstr}
    (h : SCFits P off (.atom mk)) : P[off]? = some (mk (off + 1)) := by
  simpa [scCompile] using h.2 0 (by dsimp [SCBlock.len]; decide)

/-- Structured `SCMachine` compiler combinator or invariant `scFits_seq`. -/
theorem scFits_seq {P : List SCInstr} {off : Nat} {b₁ b₂ : SCBlock}
    (h : SCFits P off (.seq b₁ b₂)) : SCFits P off b₁ ∧ SCFits P (off + b₁.len) b₂ := by
  refine ⟨⟨by have := h.1; dsimp [SCBlock.len] at this; omega, fun i hi => ?_⟩,
    ⟨by have := h.1; dsimp [SCBlock.len] at this; omega, fun i hi => ?_⟩⟩
  · have h1 := h.2 i (by dsimp [SCBlock.len]; omega); dsimp only [scCompile] at h1
    rwa [List.getElem?_append_left (by rw [scCompile_length]; exact hi)] at h1
  · have h1 := h.2 (b₁.len + i) (by dsimp [SCBlock.len]; omega)
    rw [show off + (b₁.len + i) = off + b₁.len + i by omega] at h1; dsimp only [scCompile] at h1
    rwa [List.getElem?_append_right (by rw [scCompile_length]; omega), scCompile_length, Nat.add_sub_cancel_left] at h1

/-- Structured `SCMachine` compiler combinator or invariant `scFits_if_parts`. -/
theorem scFits_if_parts {P : List SCInstr} {off : Nat} (mk : SCBlock → SCBlock → SCBlock)
    (hd : Nat → Nat → SCInstr) (bT bE : SCBlock)
    (hcomp : scCompile off (mk bT bE) = [hd (off + 1) (off + 1 + bT.len + 1)] ++ scCompile (off + 1) bT ++
      [scJump (off + 1 + bT.len + 1 + bE.len)] ++ scCompile (off + 1 + bT.len + 1) bE)
    (hlen : (mk bT bE).len = 1 + bT.len + 1 + bE.len) (h : SCFits P off (mk bT bE)) :
    P[off]? = some (hd (off + 1) (off + 1 + bT.len + 1)) ∧ SCFits P (off + 1) bT ∧
    P[off + 1 + bT.len]? = some (scJump (off + (mk bT bE).len)) ∧ SCFits P (off + 1 + bT.len + 1) bE := by
  have hL : off + (1 + bT.len + 1 + bE.len) ≤ P.length := hlen ▸ h.1
  have h1c : (scCompile (off + 1) bT).length = bT.len := scCompile_length _ _
  refine ⟨?_, ⟨by omega, fun i hi => ?_⟩, ?_, ⟨by omega, fun i hi => ?_⟩⟩
  · have := h.2 0 (by rw [hlen]; omega); dsimp only at this; rwa [hcomp] at this
  · have hq := h.2 (1 + i) (by rw [hlen]; omega); dsimp only at hq
    rw [show off + (1 + i) = off + 1 + i by omega, hcomp, List.append_assoc, List.append_assoc,
      List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [h1c]; exact hi)] at hq; exact hq
  · have hq := h.2 (1 + bT.len) (by rw [hlen]; omega); dsimp only at hq
    rw [show off + (1 + bT.len) = off + 1 + bT.len by omega, hcomp, List.append_assoc, List.append_assoc,
      List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left,
      List.getElem?_append_right (by rw [h1c]), h1c, Nat.sub_self, List.getElem?_append_left (by simp)] at hq
    simpa [hlen, Nat.add_assoc] using hq
  · have hq := h.2 (1 + bT.len + 1 + i) (by rw [hlen]; omega); dsimp only at hq
    rw [show off + (1 + bT.len + 1 + i) = off + 1 + bT.len + 1 + i by omega, hcomp,
      List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp [h1c]; omega), List.getElem?_append_right (by simp [h1c]; omega)] at hq
    simp only [List.length_cons, List.length_nil, h1c] at hq
    rw [show 1 + bT.len + 1 + i - 1 - bT.len - 1 = i by omega] at hq; exact hq

/-- Structured `SCMachine` compiler combinator or invariant `scFits_while_parts`. -/
theorem scFits_while_parts {P : List SCInstr} {off : Nat} (mk : SCBlock → SCBlock)
    (hd : Nat → Nat → SCInstr) (body : SCBlock)
    (hcomp : scCompile off (mk body) =
      [hd (off + 1) (off + 1 + body.len + 1)] ++ scCompile (off + 1) body ++ [scJump off])
    (hlen : (mk body).len = 1 + body.len + 1) (h : SCFits P off (mk body)) :
    P[off]? = some (hd (off + 1) (off + 1 + body.len + 1)) ∧ SCFits P (off + 1) body ∧
    P[off + 1 + body.len]? = some (scJump off) := by
  have hL : off + (1 + body.len + 1) ≤ P.length := hlen ▸ h.1
  have hbc : (scCompile (off + 1) body).length = body.len := scCompile_length _ _
  refine ⟨?_, ⟨by omega, fun i hi => ?_⟩, ?_⟩
  · have := h.2 0 (by rw [hlen]; omega); dsimp only at this; rwa [hcomp] at this
  · have hq := h.2 (1 + i) (by rw [hlen]; omega); dsimp only at hq
    rw [show off + (1 + i) = off + 1 + i by omega, hcomp, List.append_assoc,
      List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [hbc]; exact hi)] at hq; exact hq
  · have hq := h.2 (1 + body.len) (by rw [hlen]; omega); dsimp only at hq
    rw [show off + (1 + body.len) = off + 1 + body.len by omega, hcomp, List.append_assoc,
      List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left,
      List.getElem?_append_right (by rw [hbc]), hbc, Nat.sub_self] at hq; exact hq

/-- Step-bounded execution specification: starting from `st₁`, `scIter M x st₁ t` reaches
a state satisfying `Post` within `t ≤ budget` steps. -/
def SCReachesBounded (M : SCMachine) (x : Word) (st₁ : SCState) (Post : SCState → Prop) (budget : Nat) : Prop :=
  ∃ t ≤ budget, Post (scIter M x st₁ t)

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_mono`. -/
theorem scReaches_mono {M : SCMachine} {x : Word} {st : SCState} {P Q : SCState → Prop}
    {b₁ b₂ : Nat} (h : SCReachesBounded M x st P b₁) (hb : b₁ ≤ b₂) (hpq : ∀ s, P s → Q s) :
    SCReachesBounded M x st Q b₂ :=
  let ⟨t, ht, hP⟩ := h; ⟨t, le_trans ht hb, hpq _ hP⟩

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_step`. -/
theorem scReaches_step {M : SCMachine} {x : Word} {st st' : SCState} {Post : SCState → Prop}
    (hs : scStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) (M.memCap x.length)
      (M.stkCap x.length) x st = st') (hp : Post st') : SCReachesBounded M x st Post 1 :=
  ⟨1, le_rfl, by dsimp only [scIter]; rw [Function.iterate_one, hs]; exact hp⟩

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_seq`. -/
theorem scReaches_seq {M : SCMachine} {x : Word} {st₁ : SCState} {Q R : SCState → Prop}
    {b₁ b₂ : Nat} (h₁ : SCReachesBounded M x st₁ Q b₁) (h₂ : ∀ s, Q s → SCReachesBounded M x s R b₂) :
    SCReachesBounded M x st₁ R (b₁ + b₂) := by
  obtain ⟨t₁, ht₁, hQ⟩ := h₁; obtain ⟨t₂, ht₂, hR⟩ := h₂ _ hQ
  refine ⟨t₂ + t₁, by omega, ?_⟩; dsimp only [scIter] at hR ⊢; rw [Function.iterate_add_apply]; exact hR

private theorem scReaches_if {M : SCMachine} {x : Word} {st : SCState} {off : Nat}
    {bT bE : SCBlock} {cond : Bool} {Post : SCState → Prop} {budget : Nat}
    (hp0 : scStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) (M.memCap x.length)
      (M.stkCap x.length) x st = { st with pc := if cond then off + 1 else off + 1 + bT.len + 1 })
    (hjmp : ∀ st', st'.pc = off + 1 + bT.len → scStep M.prog M.numRegs (lsRegBound M.spaceExp x.length)
      (M.memCap x.length) (M.stkCap x.length) x st' = { st' with pc := off + (1 + bT.len + 1 + bE.len) })
    (hT : cond = true → SCReachesBounded M x { st with pc := off + 1 }
      (fun s => s.pc = off + 1 + bT.len ∧ Post { s with pc := off + (1 + bT.len + 1 + bE.len) }) budget)
    (hE : cond = false → SCReachesBounded M x { st with pc := off + 1 + bT.len + 1 }
      (fun s => s.pc = off + (1 + bT.len + 1 + bE.len) ∧ Post s) budget) :
    SCReachesBounded M x st (fun s => s.pc = off + (1 + bT.len + 1 + bE.len) ∧ Post s) (budget + 2) := by
  cases hc : cond
  · rw [hc] at hp0
    exact scReaches_mono (scReaches_seq (scReaches_step hp0 rfl) (fun _ h => by subst h; exact hE hc))
      (by omega) fun _ h => h
  · rw [hc] at hp0
    have hs1 := scReaches_seq (scReaches_step hp0 rfl) (fun _ h => by subst h; exact hT hc)
    exact scReaches_mono (scReaches_seq hs1 fun s' ⟨hpc', hp'⟩ => scReaches_step (hjmp s' hpc')
      (Post := fun s => s.pc = off + (1 + bT.len + 1 + bE.len) ∧ Post s) ⟨rfl, hp'⟩) (by omega) fun _ h => h

/-- Structured `SCMachine` compiler combinator or invariant `scBlock_len_pos`. -/
theorem scBlock_len_pos (b : SCBlock) : 1 ≤ b.len := by
  induction b with
  | atom _ => dsimp [SCBlock.len]; decide
  | _ => dsimp [SCBlock.len]; omega

private theorem scBlock_valid_atom {r off lim : Nat} {mk : Nat → SCInstr}
    (h : (mk (off + 1)).valid r lim = true) : (SCBlock.atom mk).Valid r off lim := by
  intro ins hins; simp only [scCompile, List.mem_singleton] at hins; subst hins; exact h

/-- Structured `SCMachine` compiler combinator or invariant `scBlock_valid_det`. -/
theorem scBlock_valid_det {r off lim : Nat} {mk : Nat → LSInstr}
    (h : (mk (off + 1)).valid r lim = true) : (scDet mk).Valid r off lim := scBlock_valid_atom h

/-- Structured `SCMachine` compiler combinator or invariant `scBlock_valid_skip`. -/
theorem scBlock_valid_skip {r off lim : Nat} (h0 : 1 ≤ r) (hExit : off + 1 < lim) :
    scSkip.Valid r off lim :=
  scBlock_valid_atom (by simp [scJump, SCInstr.valid, LSInstr.valid, Nat.lt_of_lt_of_le Nat.zero_lt_one h0, hExit])

/-- Structured `SCMachine` compiler combinator or invariant `scBlock_valid_seq`. -/
theorem scBlock_valid_seq {r off lim : Nat} {b₁ b₂ : SCBlock}
    (h₁ : b₁.Valid r off lim) (h₂ : b₂.Valid r (off + b₁.len) lim) : (SCBlock.seq b₁ b₂).Valid r off lim := by
  intro ins hins; simp only [scCompile, List.mem_append] at hins
  rcases hins with h | h <;> [exact h₁ _ h; exact h₂ _ h]

/-- Structured `SCMachine` compiler combinator or invariant `scBlock_valid_seqList`. -/
theorem scBlock_valid_seqList {r : Nat} (h0 : 1 ≤ r) : ∀ (bs : List SCBlock) (off lim : Nat),
    off + (scSeqList bs).len < lim → (∀ b ∈ bs, ∀ o l, o + b.len < l → b.Valid r o l) →
    (scSeqList bs).Valid r off lim
  | [], off, lim, hExit, _ => scBlock_valid_skip h0 hExit
  | [b], off, lim, hExit, hall => hall b List.mem_cons_self off lim hExit
  | b :: b2 :: bs, off, lim, hExit, hall => by
      have hlen := scBlock_len_pos (scSeqList (b2 :: bs))
      have hs : (scSeqList (b :: b2 :: bs)).len = b.len + (scSeqList (b2 :: bs)).len := rfl
      refine scBlock_valid_seq (hall b List.mem_cons_self off lim (by rw [hs] at hExit; omega))
        (scBlock_valid_seqList h0 (b2 :: bs) (off + b.len) lim (by rw [hs] at hExit; omega)
          fun x hx => hall x (List.mem_cons_of_mem _ hx))

private theorem scBlock_valid_if {r off lim : Nat} (mk : SCBlock → SCBlock → SCBlock)
    (hd : Nat → Nat → SCInstr) (bT bE : SCBlock) (h0 : 1 ≤ r) (hlen : (mk bT bE).len = 1 + bT.len + 1 + bE.len)
    (hcomp : scCompile off (mk bT bE) = [hd (off + 1) (off + 1 + bT.len + 1)] ++ scCompile (off + 1) bT ++
      [scJump (off + 1 + bT.len + 1 + bE.len)] ++ scCompile (off + 1 + bT.len + 1) bE)
    (hExit : off + (mk bT bE).len < lim) (hhd : (hd (off + 1) (off + 1 + bT.len + 1)).valid r lim = true)
    (hT : bT.Valid r (off + 1) lim) (hE : bE.Valid r (off + 1 + bT.len + 1) lim) : (mk bT bE).Valid r off lim := by
  intro ins hins; rw [hcomp] at hins; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
  rw [hlen] at hExit; rcases hins with ((rfl | h) | rfl) | h <;> [exact hhd; exact hT _ h;
    (simp [SCInstr.valid, scJump, LSInstr.valid, Nat.lt_of_lt_of_le Nat.zero_lt_one h0]; omega); exact hE _ h]

/-- Structured `SCMachine` compiler combinator or invariant `scBlock_valid_ifEq`. -/
theorem scBlock_valid_ifEq {r off lim a b : Nat} {bT bE : SCBlock} (h0 : 1 ≤ r) (ha : a < r) (hb : b < r)
    (hExit : off + (SCBlock.ifEq a b bT bE).len < lim) (hT : bT.Valid r (off + 1) lim)
    (hE : bE.Valid r (off + 1 + bT.len + 1) lim) : (SCBlock.ifEq a b bT bE).Valid r off lim := by
  have hbE := scBlock_len_pos bE; dsimp [SCBlock.len] at hExit
  exact scBlock_valid_if (.ifEq a b) (fun nT nE => .det (.branchEq a b nT nE)) bT bE h0 rfl rfl hExit
    (by simp [SCInstr.valid, LSInstr.valid, ha, hb]; omega) hT hE

/-- Structured `SCMachine` compiler combinator or invariant `scBlock_valid_ifLt`. -/
theorem scBlock_valid_ifLt {r off lim a b : Nat} {bT bE : SCBlock} (h0 : 1 ≤ r) (ha : a < r) (hb : b < r)
    (hExit : off + (SCBlock.ifLt a b bT bE).len < lim) (hT : bT.Valid r (off + 1) lim)
    (hE : bE.Valid r (off + 1 + bT.len + 1) lim) : (SCBlock.ifLt a b bT bE).Valid r off lim := by
  have hbE := scBlock_len_pos bE; dsimp [SCBlock.len] at hExit
  exact scBlock_valid_if (.ifLt a b) (fun nT nE => .det (.branchLt a b nT nE)) bT bE h0 rfl rfl hExit
    (by simp [SCInstr.valid, LSInstr.valid, ha, hb]; omega) hT hE

/-- Structured `SCMachine` compiler combinator or invariant `scBlock_valid_ifInput`. -/
theorem scBlock_valid_ifInput {r off lim idx : Nat} {b1 b0 : SCBlock} (h0 : 1 ≤ r) (hidx : idx < r)
    (hExit : off + (SCBlock.ifInput idx b1 b0).len < lim) (h1 : b1.Valid r (off + 1) lim)
    (hB0 : b0.Valid r (off + 1 + b1.len + 1) lim) : (SCBlock.ifInput idx b1 b0).Valid r off lim := by
  have hb0 := scBlock_len_pos b0; dsimp [SCBlock.len] at hExit
  exact scBlock_valid_if (.ifInput idx) (fun nT nE => .det (.branchInput idx nT nE)) b1 b0 h0 rfl rfl hExit
    (by simp [SCInstr.valid, LSInstr.valid, hidx]; omega) h1 hB0

private theorem scBlock_valid_while {r off lim : Nat} (mk : SCBlock → SCBlock) (hd : Nat → Nat → SCInstr)
    (body : SCBlock) (h0 : 1 ≤ r) (hlen : (mk body).len = 1 + body.len + 1)
    (hcomp : scCompile off (mk body) =
      [hd (off + 1) (off + 1 + body.len + 1)] ++ scCompile (off + 1) body ++ [scJump off])
    (hExit : off + (mk body).len < lim) (hhd : (hd (off + 1) (off + 1 + body.len + 1)).valid r lim = true)
    (hB : body.Valid r (off + 1) lim) : (mk body).Valid r off lim := by
  intro ins hins; rw [hcomp] at hins; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
  rw [hlen] at hExit; rcases hins with (rfl | h) | rfl <;> [exact hhd; exact hB _ h;
    (simp [SCInstr.valid, scJump, LSInstr.valid, Nat.lt_of_lt_of_le Nat.zero_lt_one h0]; omega)]

/-- Structured `SCMachine` compiler combinator or invariant `scBlock_valid_whileLt`. -/
theorem scBlock_valid_whileLt {r off lim iReg bndReg : Nat} {body : SCBlock} (h0 : 1 ≤ r)
    (hi : iReg < r) (hb : bndReg < r) (hExit : off + (SCBlock.whileLt iReg bndReg body).len < lim)
    (hB : body.Valid r (off + 1) lim) : (SCBlock.whileLt iReg bndReg body).Valid r off lim := by
  dsimp [SCBlock.len] at hExit
  exact scBlock_valid_while (.whileLt iReg bndReg) (fun nB nE => .det (.branchLt iReg bndReg nB nE)) body h0 rfl rfl
    hExit (by simp [SCInstr.valid, LSInstr.valid, hi, hb]; omega) hB

/-- Structured `SCMachine` compiler combinator or invariant `scBlock_valid_whileStk`. -/
theorem scBlock_valid_whileStk {r off lim dLvl dSeed : Nat} {body : SCBlock} (h0 : 1 ≤ r)
    (hl : dLvl < r) (hs : dSeed < r) (hExit : off + (SCBlock.whileStk dLvl dSeed body).len < lim)
    (hB : body.Valid r (off + 1) lim) : (SCBlock.whileStk dLvl dSeed body).Valid r off lim := by
  dsimp [SCBlock.len] at hExit
  exact scBlock_valid_while (.whileStk dLvl dSeed) (fun nNE nE => .stkPop dLvl dSeed nE nNE) body h0 rfl rfl
    hExit (by simp [SCInstr.valid, hl, hs]; omega) hB

/-- Structured `SCMachine` compiler combinator or invariant `scStep_jump`. -/
theorem scStep_jump {M : SCMachine} {x : Word} {st : SCState} {tgt : Nat}
    (h : M.prog[st.pc]? = some (scJump tgt)) (htgt : tgt < M.prog.length) :
    scStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) (M.memCap x.length)
      (M.stkCap x.length) x st = { st with pc := tgt } := by
  dsimp only [scStep]; rw [h]; dsimp only [lsExecInstr, scJump]; simp [htgt]

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_seq_block`. -/
theorem scReaches_seq_block {M : SCMachine} {x : Word} {off : Nat} {b₁ b₂ : SCBlock}
    {st : SCState} {Q R : SCState → Prop} {k₁ k₂ : Nat}
    (h₁ : SCFits M.prog off b₁ → SCReachesBounded M x st Q k₁)
    (h₂ : SCFits M.prog (off + b₁.len) b₂ → ∀ s', Q s' → SCReachesBounded M x s' R k₂)
    (hFits : SCFits M.prog off (.seq b₁ b₂)) : SCReachesBounded M x st R (k₁ + k₂) :=
  scReaches_seq (h₁ (scFits_seq hFits).1) (h₂ (scFits_seq hFits).2)

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_skip`. -/
theorem scReaches_skip {M : SCMachine} {x : Word} {off : Nat} (hFits : SCFits M.prog off scSkip)
    (hExit : off + 1 < M.prog.length) (st : SCState) (hpc : st.pc = off) :
    SCReachesBounded M x st (fun s => s = { st with pc := off + 1 }) 1 :=
  scReaches_step (scStep_jump (by simpa [scSkip, hpc] using scFits_atom hFits) hExit) rfl

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_detAtom`. -/
theorem scReaches_detAtom {M : SCMachine} {x : Word} {off : Nat} {mk : Nat → LSInstr}
    (hFits : SCFits M.prog off (scDet mk)) (st : SCState) (hpc : st.pc = off) : SCReachesBounded M x st (fun s =>
    let res := lsExecInstr M.prog.length M.numRegs (lsRegBound M.spaceExp x.length) x off st.regs (mk (off + 1))
    s = { st with pc := res.1, regs := res.2 }) 1 := by
  refine scReaches_step ?_ rfl; have ha := scFits_atom (by simpa [scDet] using hFits); dsimp only [scStep]; rw [hpc, ha]

/-- Structured `SCMachine` compiler combinator or invariant `scStep_scAtom`. -/
theorem scStep_scAtom {M : SCMachine} {off : Nat} {mk : Nat → SCInstr}
    (hFits : SCFits M.prog off (.atom mk)) {st : SCState} (hpc : st.pc = off) :
    M.prog[st.pc]? = some (mk (off + 1)) := by
  rw [hpc]; exact scFits_atom hFits

private theorem scReaches_ifBranch {M : SCMachine} {x : Word} {st : SCState} {off : Nat}
    (mk : SCBlock → SCBlock → SCBlock) (hd : Nat → Nat → SCInstr) (bT bE : SCBlock) (cond : Bool)
    {Post : SCState → Prop} {budget : Nat} (hlen : (mk bT bE).len = 1 + bT.len + 1 + bE.len)
    (hcomp : scCompile off (mk bT bE) = [hd (off + 1) (off + 1 + bT.len + 1)] ++ scCompile (off + 1) bT ++
      [scJump (off + 1 + bT.len + 1 + bE.len)] ++ scCompile (off + 1 + bT.len + 1) bE)
    (hFits : SCFits M.prog off (mk bT bE)) (hExit : off + (mk bT bE).len < M.prog.length) (hpc : st.pc = off)
    (hp0 : M.prog[st.pc]? = some (hd (off + 1) (off + 1 + bT.len + 1)) →
      scStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) (M.memCap x.length) (M.stkCap x.length) x st =
        { st with pc := if cond then off + 1 else off + 1 + bT.len + 1 })
    (hT : cond = true → SCReachesBounded M x { st with pc := off + 1 }
      (fun s => s.pc = off + 1 + bT.len ∧ Post { s with pc := off + (1 + bT.len + 1 + bE.len) }) budget)
    (hE : cond = false → SCReachesBounded M x { st with pc := off + 1 + bT.len + 1 }
      (fun s => s.pc = off + (1 + bT.len + 1 + bE.len) ∧ Post s) budget) :
    SCReachesBounded M x st (fun s => s.pc = off + (1 + bT.len + 1 + bE.len) ∧ Post s) (budget + 2) := by
  obtain ⟨h0, _, hj, _⟩ := scFits_if_parts mk hd bT bE hcomp hlen hFits; rw [hlen] at hExit hj
  exact scReaches_if (hp0 (hpc ▸ h0)) (fun st' hpc' => scStep_jump (hpc' ▸ hj) hExit) hT hE

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_ifEq`. -/
theorem scReaches_ifEq {M : SCMachine} {x : Word} {st : SCState} {off a b : Nat}
    {bT bE : SCBlock} {Post : SCState → Prop} {budget : Nat} (hFits : SCFits M.prog off (.ifEq a b bT bE))
    (hExit : off + (SCBlock.ifEq a b bT bE).len < M.prog.length) (hpc : st.pc = off)
    (hT : st.regs a = st.regs b → SCReachesBounded M x { st with pc := off + 1 }
      (fun s => s.pc = off + 1 + bT.len ∧ Post { s with pc := off + (1 + bT.len + 1 + bE.len) }) budget)
    (hE : st.regs a ≠ st.regs b → SCReachesBounded M x { st with pc := off + 1 + bT.len + 1 }
      (fun s => s.pc = off + (1 + bT.len + 1 + bE.len) ∧ Post s) budget) :
    SCReachesBounded M x st (fun s => s.pc = off + (1 + bT.len + 1 + bE.len) ∧ Post s) (budget + 2) :=
  scReaches_ifBranch (.ifEq a b) (fun nT nE => .det (.branchEq a b nT nE)) bT bE
    (decide (st.regs a = st.regs b)) rfl rfl hFits hExit hpc (fun h0 => by
      have hlen : (SCBlock.ifEq a b bT bE).len = 1 + bT.len + 1 + bE.len := rfl
      have hltT : off + 1 < M.prog.length := by rw [hlen] at hExit; omega
      have hltE : off + 1 + bT.len + 1 < M.prog.length := by rw [hlen] at hExit; omega
      dsimp only [scStep]; rw [h0]; dsimp only [lsExecInstr]
      by_cases heq : st.regs a = st.regs b <;> simp [heq, hltT, hltE])
    (fun hd => hT (of_decide_eq_true hd)) (fun hd => hE (of_decide_eq_false hd))

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_ifLt`. -/
theorem scReaches_ifLt {M : SCMachine} {x : Word} {st : SCState} {off a b : Nat}
    {bT bE : SCBlock} {Post : SCState → Prop} {budget : Nat} (hFits : SCFits M.prog off (.ifLt a b bT bE))
    (hExit : off + (SCBlock.ifLt a b bT bE).len < M.prog.length) (hpc : st.pc = off)
    (hT : st.regs a < st.regs b → SCReachesBounded M x { st with pc := off + 1 }
      (fun s => s.pc = off + 1 + bT.len ∧ Post { s with pc := off + (1 + bT.len + 1 + bE.len) }) budget)
    (hE : ¬(st.regs a < st.regs b) → SCReachesBounded M x { st with pc := off + 1 + bT.len + 1 }
      (fun s => s.pc = off + (1 + bT.len + 1 + bE.len) ∧ Post s) budget) :
    SCReachesBounded M x st (fun s => s.pc = off + (1 + bT.len + 1 + bE.len) ∧ Post s) (budget + 2) :=
  scReaches_ifBranch (.ifLt a b) (fun nT nE => .det (.branchLt a b nT nE)) bT bE
    (decide (st.regs a < st.regs b)) rfl rfl hFits hExit hpc (fun h0 => by
      have hlen : (SCBlock.ifLt a b bT bE).len = 1 + bT.len + 1 + bE.len := rfl
      have hltT : off + 1 < M.prog.length := by rw [hlen] at hExit; omega
      have hltE : off + 1 + bT.len + 1 < M.prog.length := by rw [hlen] at hExit; omega
      dsimp only [scStep]; rw [h0]; dsimp only [lsExecInstr]
      by_cases hlt : st.regs a < st.regs b <;> simp [hlt, hltT, hltE])
    (fun hd => hT (of_decide_eq_true hd)) (fun hd => hE (of_decide_eq_false hd))

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_ifInput`. -/
theorem scReaches_ifInput {M : SCMachine} {x : Word} {st : SCState} {off idx : Nat}
    {b1 b0 : SCBlock} {Post : SCState → Prop} {budget : Nat} (hFits : SCFits M.prog off (.ifInput idx b1 b0))
    (hExit : off + (SCBlock.ifInput idx b1 b0).len < M.prog.length) (hpc : st.pc = off)
    (h1 : OracleCircuit.lookup x (st.regs idx) = true → SCReachesBounded M x { st with pc := off + 1 }
      (fun s => s.pc = off + 1 + b1.len ∧ Post { s with pc := off + (1 + b1.len + 1 + b0.len) }) budget)
    (hB0 : OracleCircuit.lookup x (st.regs idx) = false → SCReachesBounded M x { st with pc := off + 1 + b1.len + 1 }
      (fun s => s.pc = off + (1 + b1.len + 1 + b0.len) ∧ Post s) budget) :
    SCReachesBounded M x st (fun s => s.pc = off + (1 + b1.len + 1 + b0.len) ∧ Post s) (budget + 2) :=
  scReaches_ifBranch (.ifInput idx) (fun nT nE => .det (.branchInput idx nT nE)) b1 b0
    (OracleCircuit.lookup x (st.regs idx)) rfl rfl hFits hExit hpc (fun h0 => by
      have hlen : (SCBlock.ifInput idx b1 b0).len = 1 + b1.len + 1 + b0.len := rfl
      have hltT : off + 1 < M.prog.length := by rw [hlen] at hExit; omega
      have hltE : off + 1 + b1.len + 1 < M.prog.length := by rw [hlen] at hExit; omega
      dsimp only [scStep]; rw [h0]; dsimp only [lsExecInstr]
      cases OracleCircuit.lookup x (st.regs idx) <;> simp [hltT, hltE])
    h1 hB0

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_whileLt`. -/
theorem scReaches_whileLt {M : SCMachine} {x : Word} {off iReg bndReg : Nat}
    {body : SCBlock} (hFits : SCFits M.prog off (.whileLt iReg bndReg body))
    (hExit : off + (SCBlock.whileLt iReg bndReg body).len < M.prog.length)
    (Inv : (Nat → Nat) → List Nat → List (Nat × Nat) → Prop) (Post : SCState → Prop) (bodyB : Nat)
    (hStep : ∀ s, s.pc = off + 1 → Inv s.regs s.keys s.stk → s.regs iReg < s.regs bndReg →
      SCReachesBounded M x s (fun s' => s'.pc = off + 1 + body.len ∧ Inv s'.regs s'.keys s'.stk ∧
        s'.regs bndReg - s'.regs iReg < s.regs bndReg - s.regs iReg) bodyB)
    (hDone : ∀ s, s.pc = off + (1 + body.len + 1) → Inv s.regs s.keys s.stk → ¬(s.regs iReg < s.regs bndReg) → Post s) :
    ∀ (maxIters : Nat) (s : SCState), s.pc = off → Inv s.regs s.keys s.stk → s.regs bndReg - s.regs iReg ≤ maxIters →
      SCReachesBounded M x s (fun s' => s'.pc = off + (1 + body.len + 1) ∧ Post s') (maxIters * (bodyB + 2) + 1) := by
  obtain ⟨h0, _, hback⟩ := scFits_while_parts (.whileLt iReg bndReg)
    (fun nB nE => .det (.branchLt iReg bndReg nB nE)) body rfl rfl hFits
  have hlen : (SCBlock.whileLt iReg bndReg body).len = 1 + body.len + 1 := rfl
  have hlt0 : off < M.prog.length := by rw [hlen] at hExit; omega
  have hlt1 : off + 1 < M.prog.length := by rw [hlen] at hExit; omega
  have hltE2 : off + (1 + (body.len + 1)) < M.prog.length := by rw [hlen] at hExit; omega
  intro maxIters; induction maxIters with
  | zero =>
      intro s hpc hinv hrem; have hn : ¬(s.regs iReg < s.regs bndReg) := by omega
      have hs : scStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) (M.memCap x.length) (M.stkCap x.length) x s =
          { s with pc := off + (1 + body.len + 1) } := by
        dsimp only [scStep]; rw [hpc, h0]; dsimp only [lsExecInstr]; simp [hn, hltE2, Nat.add_assoc]
      exact scReaches_mono (scReaches_step hs (Post := fun s' => s'.pc = off + (1 + body.len + 1) ∧ Post s')
        ⟨rfl, hDone _ rfl hinv hn⟩) (by simp) fun _ h => h
  | succ maxIters ih =>
      intro s hpc hinv hrem; by_cases hlt : s.regs iReg < s.regs bndReg
      · have hs : scStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) (M.memCap x.length) (M.stkCap x.length) x s =
            { s with pc := off + 1 } := by
          dsimp only [scStep]; rw [hpc, h0]; dsimp only [lsExecInstr]; simp [hlt, hlt1]
        have hb := scReaches_seq (scReaches_step hs rfl) (fun s1 h1 => by subst h1; exact hStep _ rfl hinv hlt)
        have hb2 := scReaches_seq hb fun s' ⟨hpc', hinv', hdec⟩ => scReaches_step (scStep_jump (hpc' ▸ hback) hlt0)
          (Post := fun s'' => s''.pc = off ∧ Inv s''.regs s''.keys s''.stk ∧
            s''.regs bndReg - s''.regs iReg < s.regs bndReg - s.regs iReg) ⟨rfl, hinv', hdec⟩
        exact scReaches_mono (scReaches_seq hb2 fun s'' ⟨hpc'', hinv'', hdec''⟩ => ih s'' hpc'' hinv'' (by omega))
          (by ring_nf; omega) fun _ h => h
      · have hs : scStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) (M.memCap x.length) (M.stkCap x.length) x s =
            { s with pc := off + (1 + body.len + 1) } := by
          dsimp only [scStep]; rw [hpc, h0]; dsimp only [lsExecInstr]; simp [hlt, hltE2, Nat.add_assoc]
        exact scReaches_mono (scReaches_step hs (Post := fun s' => s'.pc = off + (1 + body.len + 1) ∧ Post s')
          ⟨rfl, hDone _ rfl hinv hlt⟩) (by omega) fun _ h => h

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_whileStk`. -/
theorem scReaches_whileStk {M : SCMachine} {x : Word} {off dLvl dSeed : Nat}
    {body : SCBlock} (hFits : SCFits M.prog off (.whileStk dLvl dSeed body))
    (hExit : off + (SCBlock.whileStk dLvl dSeed body).len < M.prog.length)
    (Inv : (Nat → Nat) → List Nat → List (Nat × Nat) → Prop) (Post : SCState → Prop)
    (pot : List (Nat × Nat) → Nat) (bodyB : Nat)
    (hStep : ∀ (s : SCState) (lv sd : Nat) (rest : List (Nat × Nat)),
      s.stk = (lv, sd) :: rest → Inv s.regs s.keys s.stk →
      let s₁ : SCState := SCState.mk (off + 1) (updateReg M.numRegs (lsRegBound M.spaceExp x.length)
        (updateReg M.numRegs (lsRegBound M.spaceExp x.length) s.regs dLvl lv) dSeed sd) s.keys rest
      SCReachesBounded M x s₁ (fun s' =>
        s'.pc = off + 1 + body.len ∧ Inv s'.regs s'.keys s'.stk ∧ pot s'.stk < pot s.stk) bodyB)
    (hDone : ∀ s, s.pc = off + (1 + body.len + 1) → Inv s.regs s.keys [] → Post s) :
    ∀ (maxIters : Nat) (s : SCState), s.pc = off → Inv s.regs s.keys s.stk → pot s.stk ≤ maxIters →
      SCReachesBounded M x s (fun s' => s'.pc = off + (1 + body.len + 1) ∧ Post s') (maxIters * (bodyB + 2) + 1) := by
  obtain ⟨h0, _, hback⟩ := scFits_while_parts (.whileStk dLvl dSeed)
    (fun nNE nE => .stkPop dLvl dSeed nE nNE) body rfl rfl hFits
  have hlen : (SCBlock.whileStk dLvl dSeed body).len = 1 + body.len + 1 := rfl
  have hlt0 : off < M.prog.length := by rw [hlen] at hExit; omega
  have hlt1 : off + 1 < M.prog.length := by rw [hlen] at hExit; omega
  have hltE2 : off + (1 + (body.len + 1)) < M.prog.length := by rw [hlen] at hExit; omega
  intro maxIters; induction maxIters with
  | zero =>
      intro s hpc hinv hpot; cases hstk : s.stk with
      | nil =>
          have hs : scStep M.prog M.numRegs (lsRegBound M.spaceExp x.length)
              (M.memCap x.length) (M.stkCap x.length) x s = { s with pc := off + (1 + body.len + 1) } := by
            dsimp only [scStep]; rw [hpc, h0, hstk]; simp [hltE2, Nat.add_assoc]
          exact scReaches_mono (scReaches_step hs (Post := fun s' => s'.pc = off + (1 + body.len + 1) ∧ Post s')
            ⟨rfl, hDone _ rfl (by rw [← hstk]; exact hinv)⟩) (by simp) fun _ h => h
      | cons hd rest =>
          rcases hd with ⟨lv, sd⟩; exfalso; obtain ⟨t, _, _, _, hdec⟩ := hStep s lv sd rest hstk hinv; omega
  | succ maxIters ih =>
      intro s hpc hinv hpot; cases hstk : s.stk with
      | nil =>
          have hs : scStep M.prog M.numRegs (lsRegBound M.spaceExp x.length)
              (M.memCap x.length) (M.stkCap x.length) x s = { s with pc := off + (1 + body.len + 1) } := by
            dsimp only [scStep]; rw [hpc, h0, hstk]; simp [hltE2, Nat.add_assoc]
          exact scReaches_mono (scReaches_step hs (Post := fun s' => s'.pc = off + (1 + body.len + 1) ∧ Post s')
            ⟨rfl, hDone _ rfl (by rw [← hstk]; exact hinv)⟩) (by omega) fun _ h => h
      | cons hd rest =>
          rcases hd with ⟨lv, sd⟩
          have hs : scStep M.prog M.numRegs (lsRegBound M.spaceExp x.length)
              (M.memCap x.length) (M.stkCap x.length) x s =
              SCState.mk (off + 1) (updateReg M.numRegs (lsRegBound M.spaceExp x.length)
                (updateReg M.numRegs (lsRegBound M.spaceExp x.length) s.regs dLvl lv) dSeed sd) s.keys rest := by
            dsimp only [scStep]; rw [hpc, h0, hstk]; simp [hlt1]
          have hb := scReaches_seq (scReaches_step hs rfl) (fun _ h => by subst h; exact hStep s lv sd rest hstk hinv)
          have hb2 := scReaches_seq hb fun s' ⟨hpc', hinv', hdec⟩ => scReaches_step (scStep_jump (hpc' ▸ hback) hlt0)
            (Post := fun s'' =>
              s''.pc = off ∧ Inv s''.regs s''.keys s''.stk ∧ pot s''.stk < pot s.stk) ⟨rfl, hinv', hdec⟩
          exact scReaches_mono (scReaches_seq hb2 fun s'' ⟨hpc'', hinv'', _⟩ => ih s'' hpc'' hinv'' (by omega))
            (by ring_nf; omega) fun _ h => h

/-! ### 5.1: Loop, Dispatch, and Primitive-Atom Compiler Combinators -/

/-- Structured `SCMachine` compiler combinator or invariant `scForRange`. -/
def scForRange : Nat → (Nat → SCBlock) → SCBlock
  | 0, _ => scSkip
  | n + 1, f => .seq (scForRange n f) (f n)

/-- Structured `SCMachine` compiler combinator or invariant `scBlock_valid_forRange`. -/
theorem scBlock_valid_forRange {r : Nat} (h0 : 1 ≤ r) (n : Nat) (fn : Nat → SCBlock)
    (hfn : ∀ i < n, ∀ o l, o + (fn i).len < l → (fn i).Valid r o l) :
    ∀ off lim, off + (scForRange n fn).len < lim → (scForRange n fn).Valid r off lim := by
  induction n with
  | zero => intro off lim hExit; exact scBlock_valid_skip h0 hExit
  | succ n ih =>
      intro off lim hExit
      have hlen : (scForRange (n + 1) fn).len = (scForRange n fn).len + (fn n).len := rfl
      have hpn := scBlock_len_pos (fn n)
      refine scBlock_valid_seq (ih (fun i hi => hfn i (Nat.lt_succ_of_lt hi)) off lim (by rw [hlen] at hExit; omega))
        (hfn n (Nat.lt_succ_self n) _ _ (by rw [hlen] at hExit; omega))

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_forRange`. -/
theorem scReaches_forRange {M : SCMachine} {x : Word} (n : Nat) (fn : Nat → SCBlock)
    (Inv : Nat → (Nat → Nat) → List Nat → List (Nat × Nat) → Prop) (stepB : Nat)
    (hStep : ∀ i < n, ∀ o s, SCFits M.prog o (fn i) → o + (fn i).len < M.prog.length →
      s.pc = o → Inv i s.regs s.keys s.stk →
      SCReachesBounded M x s (fun s' => s'.pc = o + (fn i).len ∧ Inv (i + 1) s'.regs s'.keys s'.stk) stepB) :
    ∀ off s, SCFits M.prog off (scForRange n fn) → off + (scForRange n fn).len < M.prog.length →
      s.pc = off → Inv 0 s.regs s.keys s.stk →
      SCReachesBounded M x s
        (fun s' => s'.pc = off + (scForRange n fn).len ∧ Inv n s'.regs s'.keys s'.stk) (n * (stepB + 1) + 1) := by
  induction n with
  | zero =>
      intro off s hFits hExit hpc h0
      exact scReaches_mono (scReaches_skip hFits hExit s hpc) (by simp) fun s' hs => by subst hs; exact ⟨rfl, h0⟩
  | succ n ih =>
      intro off s hFits hExit hpc h0
      have hlen : (scForRange (n + 1) fn).len = (scForRange n fn).len + (fn n).len := rfl
      have hpn := scBlock_len_pos (fn n)
      have hrec := scReaches_seq_block
        (fun hf => ih (fun i hi => hStep i (Nat.lt_succ_of_lt hi)) off s hf
          (by rw [hlen] at hExit; omega) hpc h0)
        (fun hf s' ⟨hpc', hInv⟩ => hStep n (Nat.lt_succ_self n) (off + (scForRange n fn).len) s' hf
          (by rw [hlen] at hExit; omega) hpc' hInv)
        hFits
      exact scReaches_mono hrec (by ring_nf; omega) fun s' ⟨hpc', hInv⟩ => ⟨by rw [hlen]; omega, hInv⟩

/-- Structured `SCMachine` compiler combinator or invariant `scDispatchFrom`. -/
def scDispatchFrom (rPC rIdx : Nat) (arms : Nat → SCBlock) : Nat → Nat → SCBlock
  | _, 0 => scSkip
  | i, m + 1 => .seq (scDet (.setConst rIdx i)) (.ifEq rPC rIdx (arms i) (scDispatchFrom rPC rIdx arms (i + 1) m))

/-- Structured `SCMachine` compiler combinator or invariant `scBlock_valid_dispatchFrom`. -/
theorem scBlock_valid_dispatchFrom {r rPC rIdx : Nat} (h0 : 1 ≤ r) (hrPC : rPC < r) (hrIdx : rIdx < r)
    (arms : Nat → SCBlock) (hArms : ∀ i o l, o + (arms i).len < l → (arms i).Valid r o l) :
    ∀ m i off lim, off + (scDispatchFrom rPC rIdx arms i m).len < lim →
      (scDispatchFrom rPC rIdx arms i m).Valid r off lim
  | 0, _, _, _, hExit => scBlock_valid_skip h0 hExit
  | m + 1, i, off, lim, hExit => by
      have h1_len : (scDet (.setConst rIdx i)).len = 1 := rfl
      have hlen : (scDispatchFrom rPC rIdx arms i (m + 1)).len =
          1 + (1 + (arms i).len + 1 + (scDispatchFrom rPC rIdx arms (i + 1) m).len) := rfl
      have hpA := scBlock_len_pos (arms i)
      have hpD := scBlock_len_pos (scDispatchFrom rPC rIdx arms (i + 1) m)
      rw [hlen] at hExit
      refine scBlock_valid_seq (scBlock_valid_det (by simp [LSInstr.valid, hrIdx]; omega)) ?_
      rw [h1_len]
      refine scBlock_valid_ifEq h0 hrPC hrIdx (by dsimp [SCBlock.len]; omega)
        (hArms i _ _ (by omega))
        (scBlock_valid_dispatchFrom h0 hrPC hrIdx arms hArms m (i + 1) _ _ (by omega))

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_dispatchFrom`. -/
theorem scReaches_dispatchFrom {M : SCMachine} {x : Word} {rPC rIdx : Nat}
    (hrPC : rPC < M.numRegs) (hrIdx : rIdx < M.numRegs) (hne : rPC ≠ rIdx) (arms : Nat → SCBlock)
    (Post : Nat → (Nat → Nat) → List Nat → List (Nat × Nat) → Prop) (armB : Nat)
    (hArms : ∀ i o s, SCFits M.prog o (arms i) → o + (arms i).len < M.prog.length →
      s.pc = o → s.regs rPC = i →
      SCReachesBounded M x s (fun s' => s'.pc = o + (arms i).len ∧ Post i s'.regs s'.keys s'.stk) armB) :
    ∀ m i off s, SCFits M.prog off (scDispatchFrom rPC rIdx arms i m) →
      off + (scDispatchFrom rPC rIdx arms i m).len < M.prog.length →
      s.pc = off → i ≤ s.regs rPC → s.regs rPC < i + m →
      i + m < lsRegBound M.spaceExp x.length →
      SCReachesBounded M x s (fun s' =>
        s'.pc = off + (scDispatchFrom rPC rIdx arms i m).len ∧ Post (s.regs rPC) s'.regs s'.keys s'.stk)
        (m * (armB + 4) + 1)
  | 0, _, _, _, _, _, _, hlo, hhi, _ => by omega
  | m + 1, i, off, s, hFits, hExit, hpc, hlo, hhi, hBnd => by
      let B := lsRegBound M.spaceExp x.length
      have h1_len : (scDet (.setConst rIdx i)).len = 1 := rfl
      have hlen : (scDispatchFrom rPC rIdx arms i (m + 1)).len =
          1 + (1 + (arms i).len + 1 + (scDispatchFrom rPC rIdx arms (i + 1) m).len) := rfl
      have hpA := scBlock_len_pos (arms i)
      have hpD := scBlock_len_pos (scDispatchFrom rPC rIdx arms (i + 1) m)
      have h1_lt : off + 1 < M.prog.length := by rw [hlen] at hExit; omega
      have hstep : SCReachesBounded M x s (fun s' =>
          s'.pc = off + (1 + (1 + (arms i).len + 1 + (scDispatchFrom rPC rIdx arms (i + 1) m).len)) ∧
          Post (s.regs rPC) s'.regs s'.keys s'.stk) (1 + (max armB (m * (armB + 4) + 1) + 2)) :=
        scReaches_seq_block
          (fun hf => scReaches_detAtom hf s hpc)
          (fun hf s1 hs1 => by
            dsimp only [lsExecInstr] at hs1; simp only [h1_lt, ↓reduceIte] at hs1; subst hs1
            rw [h1_len] at hf
            have hrPC1 : (updateReg M.numRegs B s.regs rIdx i) rPC = s.regs rPC := updateReg_ne hne _
            have hrIdx1 : (updateReg M.numRegs B s.regs rIdx i) rIdx = i := by
              rw [updateReg_same hrIdx]; exact Nat.mod_eq_of_lt (by omega)
            have hExitIf : off + 1 + (SCBlock.ifEq rPC rIdx (arms i)
                (scDispatchFrom rPC rIdx arms (i + 1) m)).len < M.prog.length := by
              dsimp [SCBlock.len]; rw [hlen] at hExit; omega
            refine scReaches_mono (scReaches_ifEq hf hExitIf rfl (budget := max armB (m * (armB + 4) + 1))
              (fun heq => by
                dsimp only at heq
                have hpc_eq : s.regs rPC = i := by rw [← hrPC1, heq, hrIdx1]
                refine scReaches_mono (hArms i (off + 1 + 1) _ (scFits_if_parts (.ifEq rPC rIdx)
                  (fun nT nE => .det (.branchEq rPC rIdx nT nE)) _ _ rfl rfl hf).2.1
                  (by rw [hlen] at hExit; omega) rfl (by dsimp only; rw [hrPC1, hpc_eq])) (le_max_left _ _)
                  fun s' ⟨hpc', hPost⟩ => ⟨hpc', by dsimp only; rw [← hpc_eq] at hPost; exact hPost⟩)
              (fun hne2 => by
                dsimp only at hne2
                have hne_pc : s.regs rPC ≠ i := fun h => hne2 (by rw [hrPC1, hrIdx1, h])
                have hFitsR := (scFits_if_parts (.ifEq rPC rIdx) (fun nT nE => .det (.branchEq rPC rIdx nT nE))
                  _ _ rfl rfl hf).2.2.2
                refine scReaches_mono (scReaches_dispatchFrom hrPC hrIdx hne arms Post armB hArms m (i + 1)
                  (off + 1 + 1 + (arms i).len + 1) _ hFitsR (by rw [hlen] at hExit; omega) rfl
                  (by dsimp only; rw [hrPC1]; omega) (by dsimp only; rw [hrPC1]; omega) (by omega))
                  (le_max_right _ _)
                  fun s' ⟨hpc', hPost⟩ => by dsimp only at hPost; rw [hrPC1] at hPost; exact ⟨by omega, hPost⟩))
              le_rfl fun s' ⟨hpc', hPost⟩ => ⟨by omega, hPost⟩)
          hFits
      exact scReaches_mono hstep (by
        rw [Nat.add_mul, Nat.one_mul]
        by_cases hle : armB ≤ m * (armB + 4) + 1
        · rw [max_eq_right hle]; omega
        · rw [max_eq_left (by omega)]; omega) fun _ h => h

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_subAtom`. -/
theorem scReaches_subAtom {M : SCMachine} {x : Word} {off d a b : Nat}
    (hFits : SCFits M.prog off (.atom (fun nxt => .sub d a b nxt)))
    (hExit : off + 1 < M.prog.length) (st : SCState) (hpc : st.pc = off) :
    SCReachesBounded M x st (fun s => s = SCState.mk (off + 1) (updateReg M.numRegs
      (lsRegBound M.spaceExp x.length) st.regs d (st.regs a - st.regs b)) st.keys st.stk) 1 := by
  refine scReaches_step ?_ rfl
  have ha := scFits_atom hFits; dsimp only [scStep]; rw [hpc, ha]; simp [hExit]

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_bitTestAtom`. -/
theorem scReaches_bitTestAtom {M : SCMachine} {x : Word} {off d v b : Nat}
    (hFits : SCFits M.prog off (.atom (fun nxt => .bitTest d v b nxt)))
    (hExit : off + 1 < M.prog.length) (st : SCState) (hpc : st.pc = off) :
    SCReachesBounded M x st (fun s => s = SCState.mk (off + 1) (updateReg M.numRegs
      (lsRegBound M.spaceExp x.length) st.regs d (if Nat.testBit (st.regs v) (st.regs b) then 1 else 0))
      st.keys st.stk) 1 := by
  refine scReaches_step ?_ rfl
  have ha := scFits_atom hFits; dsimp only [scStep]; rw [hpc, ha]; simp [hExit]

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_keyPushAtom`. -/
theorem scReaches_keyPushAtom {M : SCMachine} {x : Word} {off src : Nat}
    (hFits : SCFits M.prog off (.atom (fun nxt => .keyPush src nxt)))
    (hExit : off + 1 < M.prog.length) (st : SCState) (hpc : st.pc = off)
    (hcap : st.keys.length < M.memCap x.length) :
    SCReachesBounded M x st (fun s => s = SCState.mk (off + 1) st.regs
      (st.keys ++ [st.regs src % lsRegBound M.spaceExp x.length]) st.stk) 1 := by
  refine scReaches_step ?_ rfl
  have ha := scFits_atom hFits; dsimp only [scStep]; rw [hpc, ha]; simp [hExit, hcap]

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_keyGetAtom`. -/
theorem scReaches_keyGetAtom {M : SCMachine} {x : Word} {off dst idx : Nat}
    (hFits : SCFits M.prog off (.atom (fun nxt => .keyGet dst idx nxt)))
    (hExit : off + 1 < M.prog.length) (st : SCState) (hpc : st.pc = off) :
    SCReachesBounded M x st (fun s => s = SCState.mk (off + 1) (updateReg M.numRegs
      (lsRegBound M.spaceExp x.length) st.regs dst (st.keys.getD (st.regs idx) 0)) st.keys st.stk) 1 := by
  refine scReaches_step ?_ rfl
  have ha := scFits_atom hFits; dsimp only [scStep]; rw [hpc, ha]; simp [hExit]

/-- Structured `SCMachine` compiler combinator or invariant `scReaches_stkPushAtom`. -/
theorem scReaches_stkPushAtom {M : SCMachine} {x : Word} {off rL rS : Nat}
    (hFits : SCFits M.prog off (.atom (fun nxt => .stkPush rL rS nxt)))
    (hExit : off + 1 < M.prog.length) (st : SCState) (hpc : st.pc = off)
    (hcap : st.stk.length < M.stkCap x.length) :
    SCReachesBounded M x st (fun s => let B := lsRegBound M.spaceExp x.length
      s = SCState.mk (off + 1) st.regs st.keys ((st.regs rL % B, st.regs rS % B) :: st.stk)) 1 := by
  refine scReaches_step ?_ rfl
  have ha := scFits_atom hFits; dsimp only [scStep]; rw [hpc, ha]; simp [hExit, hcap]

end PNP.NisanRLInSC
