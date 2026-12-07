/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Log

/-!
# Borodin–Cook–Pippenger (1983) Core: Space-Bounded Probabilistic Machines & Exact Markov Matrices

This module formalizes concrete bounded-configuration probabilistic transition systems and their
exact rational/integer Markov-chain algebra, forming the foundation for Borodin, Cook, and
Pippenger, *Parallel computation for well-endowed rings and space-bounded probabilistic machines*
(*Information and Control* 58(1–3):113–136, 1983, `doi:10.1016/s0019-9958(83)80060-6`).

## Main Components

1. **Fair-Coin Markov Machines (`ProbLogSpaceMachine`):** Concrete `m`-state transition systems
   with designated `start`, `accept`, and `reject` states (`accept ≠ reject`), absorbing halting
   states, operational coin-string execution (`runCoins`), and exact rational acceptance
   probabilities `acceptProb M t : ℚ`.
2. **Exact Matrix-Powering Identities (`natTransMat_pow_eq_reachCount`, `acceptProb_eq_matPow`,
   `two_pow_mul_acceptProb_eq_intMatPow`):** Encodes the 1-step transition law as an integer
   matrix `2P = intTransMat M` (and nonnegative `natTransMat M`) and a row-stochastic rational
   matrix `P = ratTransMat M`, proving `acceptProb M t = (P ^ t) start accept` and
   `2^t * acceptProb M t = ((2P) ^ t) start accept` with zero rounding error.
3. **Absorbing Monotonicity & Cramer Denominator Bound (`acceptProb_mono`,
   `absorbingSystem_unique_cramer`, `absorbingProb_rational_denom_bound`):** Proves monotonicity
   of `acceptProb` in `t`, equivalence of harmonic absorbing probabilities with the linear system
   `absorbingSystemMat M *ᵥ h = absorbingRhs M`, and the explicit determinant/denominator bound
   `|(intAbsorbingSystemMat M).det| ≤ 4 ^ m` (and `≤ (2 * m) ^ m` for `2 ≤ m`).
4. **Input-Reading Machines & Probabilistic Log-Space Hierarchy (`InputProbLogSpaceMachine`,
   `freezeAtTime`, `orAmplifyTwo`, `InL`, `InRL`, `InBPL`, `InPL`):** Defines read-only-input
   probabilistic log-space machines with polynomially many configurations and steps, constructs
   time-freezing and two-trial OR-amplification machines, and proves the unconditional inclusion
   chain `InL ⊆ InRL ⊆ InBPL ⊆ InPL`.
-/

set_option autoImplicit false

namespace PNP.BCP83MarkovLogSpaceCore

open Finset BigOperators Matrix

/-! ## Section 1: Concrete Fair-Coin Probabilistic Transition Systems -/

/-- A concrete `m`-state fair-coin (`1/2`-branching) probabilistic transition system with
designated `start`, `accept`, and `reject` states, where `accept` and `reject` are distinct
and absorbing. Deterministic states have `next0 s = next1 s`. -/
structure ProbLogSpaceMachine (m : ℕ) where
  -- Initial configuration.
  start : Fin m
  -- Accepting absorbing configuration.
  accept : Fin m
  -- Rejecting absorbing configuration.
  reject : Fin m
  -- Accepting and rejecting configurations are distinct.
  accept_ne_reject : accept ≠ reject
  -- Transition taken on coin outcome `false` (`0`).
  next0 : Fin m → Fin m
  -- Transition taken on coin outcome `true` (`1`).
  next1 : Fin m → Fin m
  -- `accept` is absorbing on coin outcome `false`.
  accept_absorbing0 : next0 accept = accept
  -- `accept` is absorbing on coin outcome `true`.
  accept_absorbing1 : next1 accept = accept
  -- `reject` is absorbing on coin outcome `false`.
  reject_absorbing0 : next0 reject = reject
  -- `reject` is absorbing on coin outcome `true`.
  reject_absorbing1 : next1 reject = reject

/-- Executes a concrete list of coin-flip outcomes starting from state `s`. -/
def runCoins {m : ℕ} (M : ProbLogSpaceMachine m) (s : Fin m) : List Bool → Fin m
  | [] => s
  | false :: bs => runCoins M (M.next0 s) bs
  | true :: bs => runCoins M (M.next1 s) bs

/-- Exact count of length-`t` coin strings taking state `i` to state `j`. -/
def reachCount {m : ℕ} (M : ProbLogSpaceMachine m) : ℕ → Fin m → Fin m → ℕ
  | 0, i, j => if i = j then 1 else 0
  | t + 1, i, j => reachCount M t (M.next0 i) j + reachCount M t (M.next1 i) j

/-- Exact count of length-`t` coin strings leading from state `s` to `M.accept`. -/
def acceptCount {m : ℕ} (M : ProbLogSpaceMachine m) (t : ℕ) (s : Fin m) : ℕ :=
  reachCount M t s M.accept

/-- Exact count of length-`t` coin strings leading from state `s` to `M.reject`. -/
def rejectCount {m : ℕ} (M : ProbLogSpaceMachine m) (t : ℕ) (s : Fin m) : ℕ :=
  reachCount M t s M.reject

/-- Exact `t`-step rational acceptance probability starting from state `s`. -/
def acceptProbFrom {m : ℕ} (M : ProbLogSpaceMachine m) (t : ℕ) (s : Fin m) : ℚ :=
  (acceptCount M t s : ℚ) / (2 : ℚ) ^ t

/-- Exact `t`-step rational acceptance probability starting from `M.start`. -/
def acceptProb {m : ℕ} (M : ProbLogSpaceMachine m) (t : ℕ) : ℚ :=
  acceptProbFrom M t M.start

/-- Exact `t`-step rational rejection probability starting from state `s`. -/
def rejectProbFrom {m : ℕ} (M : ProbLogSpaceMachine m) (t : ℕ) (s : Fin m) : ℚ :=
  (rejectCount M t s : ℚ) / (2 : ℚ) ^ t

/-- Exact `t`-step rational halting probability (`accept` or `reject`) from state `s`. -/
def haltProbFrom {m : ℕ} (M : ProbLogSpaceMachine m) (t : ℕ) (s : Fin m) : ℚ :=
  acceptProbFrom M t s + rejectProbFrom M t s

/-- `reachCount M t i j` equals the exact cardinality of length-`t` Boolean coin vectors
`r : Fin t → Bool` driving state `i` to state `j` under `runCoins`. -/
theorem reachCount_eq_card_coins {m : ℕ} (M : ProbLogSpaceMachine m) :
    ∀ (t : ℕ) (i j : Fin m),
      reachCount M t i j =
        (Finset.univ.filter fun r : Fin t → Bool => runCoins M i (List.ofFn r) = j).card
  | 0, i, j => by
      simp only [reachCount, List.ofFn_zero, runCoins]
      split_ifs with h
      · subst h; simp
      · simp [h]
  | t + 1, i, j => by
      rw [reachCount, reachCount_eq_card_coins M t (M.next0 i) j,
        reachCount_eq_card_coins M t (M.next1 i) j]
      let S := Finset.univ.filter fun r : Fin (t + 1) → Bool => runCoins M i (List.ofFn r) = j
      let S0 := S.filter fun r => r 0 = false
      let S1 := S.filter fun r => r 0 = true
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]
        intro r hr0 hr1
        simp only [S0, S1, Finset.mem_filter] at hr0 hr1
        rw [hr0.2] at hr1
        exact Bool.false_ne_true hr1.2
      have hunion : S0 ∪ S1 = S := by
        ext r
        simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
        cases hr : r 0 <;> simp
      have hcard : S.card = S0.card + S1.card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      rw [show (Finset.univ.filter fun r : Fin (t + 1) → Bool =>
        runCoins M i (List.ofFn r) = j).card = S.card from rfl, hcard]
      have h0 :
          (Finset.univ.filter fun r : Fin t → Bool => runCoins M (M.next0 i) (List.ofFn r) = j).card
            = S0.card := by
        refine Finset.card_bij (fun r _ => Fin.cons false r) ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_zero]
          rw [List.ofFn_succ, Fin.cons_zero]
          simpa [runCoins, Fin.cons_succ] using hr
        · intro r₁ _ r₂ _ h
          ext k
          have hk := congrFun h k.succ
          simpa using hk
        · intro r hr
          simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          refine ⟨fun k => r k.succ, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hrun := hr.1
            rw [List.ofFn_succ, hr.2] at hrun
            exact hrun
          · ext k
            refine Fin.cases ?_ ?_ k
            · simp [hr.2]
            · intro k'; simp
      have h1 :
          (Finset.univ.filter fun r : Fin t → Bool => runCoins M (M.next1 i) (List.ofFn r) = j).card
            = S1.card := by
        refine Finset.card_bij (fun r _ => Fin.cons true r) ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_zero]
          rw [List.ofFn_succ, Fin.cons_zero]
          simpa [runCoins, Fin.cons_succ] using hr
        · intro r₁ _ r₂ _ h
          ext k
          have hk := congrFun h k.succ
          simpa using hk
        · intro r hr
          simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          refine ⟨fun k => r k.succ, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hrun := hr.1
            rw [List.ofFn_succ, hr.2] at hrun
            exact hrun
          · ext k
            refine Fin.cases ?_ ?_ k
            · simp [hr.2]
            · intro k'; simp
      rw [h0, h1]

/-! ## Section 2: Exact Transition Matrices and Matrix-Powering Identities -/

/-- Exact doubled transition matrix `2P` over `ℕ`: entry `(i, j)` counts how many of the two
fair-coin transitions from `i` land in `j` (`0`, `1`, or `2`). -/
def natTransMat {m : ℕ} (M : ProbLogSpaceMachine m) : Matrix (Fin m) (Fin m) ℕ :=
  fun i j => (if M.next0 i = j then 1 else 0) + (if M.next1 i = j then 1 else 0)

/-- Exact doubled transition matrix `2P` over `ℤ`. -/
def intTransMat {m : ℕ} (M : ProbLogSpaceMachine m) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => ((natTransMat M i j : ℕ) : ℤ)

/-- Exact 1-step rational Markov transition matrix `P = (1/2) • (2P)` over `ℚ`. -/
def ratTransMat {m : ℕ} (M : ProbLogSpaceMachine m) : Matrix (Fin m) (Fin m) ℚ :=
  fun i j => ((natTransMat M i j : ℕ) : ℚ) / 2

/-- Every entry of `natTransMat M` is at most `2`. -/
theorem natTransMat_le_two {m : ℕ} (M : ProbLogSpaceMachine m) (i j : Fin m) :
    natTransMat M i j ≤ 2 := by
  unfold natTransMat
  split_ifs <;> omega

/-- Every row of `natTransMat M` sums to `2`. -/
theorem natTransMat_rowSum {m : ℕ} (M : ProbLogSpaceMachine m) (i : Fin m) :
    ∑ j : Fin m, natTransMat M i j = 2 := by
  simp only [natTransMat, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Every entry of `ratTransMat M` is nonnegative. -/
theorem ratTransMat_nonneg {m : ℕ} (M : ProbLogSpaceMachine m) (i j : Fin m) :
    0 ≤ ratTransMat M i j := by
  unfold ratTransMat
  positivity

/-- Every row of `ratTransMat M` sums to `1` (row-stochasticity). -/
theorem ratTransMat_rowSum {m : ℕ} (M : ProbLogSpaceMachine m) (i : Fin m) :
    ∑ j : Fin m, ratTransMat M i j = 1 := by
  simp only [ratTransMat, ← Finset.sum_div, ← Nat.cast_sum, natTransMat_rowSum]
  norm_num

/-- Scaling `ratTransMat M` by `2` recovers the exact integer matrix `intTransMat M`. -/
theorem two_smul_ratTransMat {m : ℕ} (M : ProbLogSpaceMachine m) :
    (2 : ℚ) • ratTransMat M = (intTransMat M).map Int.cast := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, ratTransMat, Matrix.map_apply, intTransMat,
    Int.cast_natCast]
  ring

/-- Left-multiplication by `natTransMat M` advances `f : Fin m → ℕ` by summing the two
coin-successor values. -/
theorem natTransMat_mul_apply {m : ℕ} (M : ProbLogSpaceMachine m)
    (A : Matrix (Fin m) (Fin m) ℕ) (i j : Fin m) :
    (natTransMat M * A) i j = A (M.next0 i) j + A (M.next1 i) j := by
  simp only [Matrix.mul_apply, natTransMat, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **Exact `ℕ` Matrix-Powering Identity:** For every step count `t` and states `i, j`,
the `(i, j)` entry of `(natTransMat M) ^ t` equals `reachCount M t i j`. -/
theorem natTransMat_pow_eq_reachCount {m : ℕ} (M : ProbLogSpaceMachine m) :
    ∀ (t : ℕ) (i j : Fin m), (natTransMat M ^ t) i j = reachCount M t i j
  | 0, i, j => by
      simp [pow_zero, Matrix.one_apply, reachCount]
  | t + 1, i, j => by
      rw [pow_succ', natTransMat_mul_apply, reachCount,
        natTransMat_pow_eq_reachCount M t (M.next0 i) j,
        natTransMat_pow_eq_reachCount M t (M.next1 i) j]

/-- Casting `(natTransMat M) ^ t` to `ℤ` agrees with `(intTransMat M) ^ t`. -/
theorem intTransMat_pow_eq_natTransMat_pow {m : ℕ} (M : ProbLogSpaceMachine m) :
    ∀ (t : ℕ) (i j : Fin m), (intTransMat M ^ t) i j = ((natTransMat M ^ t) i j : ℤ)
  | 0, i, j => by
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> simp
  | t + 1, i, j => by
      rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
      simp only [Nat.cast_sum, Nat.cast_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [intTransMat_pow_eq_natTransMat_pow M t k j]
      rfl

/-- `(ratTransMat M) ^ t` equals `((natTransMat M) ^ t : ℚ) / 2 ^ t` entrywise. -/
theorem ratTransMat_pow_eq_div {m : ℕ} (M : ProbLogSpaceMachine m) :
    ∀ (t : ℕ) (i j : Fin m),
      (ratTransMat M ^ t) i j = ((natTransMat M ^ t) i j : ℚ) / (2 : ℚ) ^ t
  | 0, i, j => by
      simp only [pow_zero, Matrix.one_apply, div_one]
      split_ifs <;> simp
  | t + 1, i, j => by
      rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
      simp only [ratTransMat, Nat.cast_sum, Nat.cast_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ratTransMat_pow_eq_div M t k j, pow_succ']
      ring

/-- `acceptCount M t s` equals `((natTransMat M) ^ t) s M.accept`. -/
theorem acceptCount_eq_natTransMat_pow {m : ℕ} (M : ProbLogSpaceMachine m) (t : ℕ) (s : Fin m) :
    acceptCount M t s = (natTransMat M ^ t) s M.accept :=
  (natTransMat_pow_eq_reachCount M t s M.accept).symm

/-- `(acceptCount M t s : ℤ)` equals `((intTransMat M) ^ t) s M.accept`. -/
theorem acceptCount_eq_intTransMat_pow {m : ℕ} (M : ProbLogSpaceMachine m) (t : ℕ) (s : Fin m) :
    (acceptCount M t s : ℤ) = (intTransMat M ^ t) s M.accept := by
  rw [intTransMat_pow_eq_natTransMat_pow, acceptCount_eq_natTransMat_pow]

/-- **Exact Markov-Matrix Powering Identity (`acceptProb_eq_matPow`):**
The `t`-step acceptance probability of `M` equals `(ratTransMat M ^ t) M.start M.accept`. -/
theorem acceptProb_eq_matPow {m : ℕ} (M : ProbLogSpaceMachine m) (t : ℕ) :
    acceptProb M t = (ratTransMat M ^ t) M.start M.accept := by
  rw [acceptProb, acceptProbFrom, acceptCount_eq_natTransMat_pow, ratTransMat_pow_eq_div]

/-- Exact integer-scaled powering identity:
`2 ^ t * acceptProb M t = ((intTransMat M ^ t) M.start M.accept : ℚ)`. -/
theorem two_pow_mul_acceptProb_eq_intMatPow {m : ℕ} (M : ProbLogSpaceMachine m) (t : ℕ) :
    (2 : ℚ) ^ t * acceptProb M t = ((intTransMat M ^ t) M.start M.accept : ℚ) := by
  rw [acceptProb, acceptProbFrom, ← acceptCount_eq_intTransMat_pow, Int.cast_natCast]
  have h2 : (2 : ℚ) ^ t ≠ 0 := by positivity
  field_simp [h2]

/-- Every row of `(natTransMat M) ^ t` sums to exactly `2 ^ t`. -/
theorem natTransMat_pow_rowSum {m : ℕ} (M : ProbLogSpaceMachine m) :
    ∀ (t : ℕ) (i : Fin m), ∑ j : Fin m, (natTransMat M ^ t) i j = 2 ^ t
  | 0, i => by
      simp [pow_zero, Matrix.one_apply]
  | t + 1, i => by
      simp only [pow_succ', natTransMat_mul_apply, Finset.sum_add_distrib,
        natTransMat_pow_rowSum M t]
      ring

/-- Every entry of `(natTransMat M) ^ t` is bounded above by `2 ^ t`, so it fits in `t + 1` bits. -/
theorem natTransMat_pow_le {m : ℕ} (M : ProbLogSpaceMachine m) (t : ℕ) (i j : Fin m) :
    (natTransMat M ^ t) i j ≤ 2 ^ t := by
  have hle : (natTransMat M ^ t) i j ≤ ∑ k : Fin m, (natTransMat M ^ t) i k :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rwa [natTransMat_pow_rowSum] at hle

/-- Every row of `(ratTransMat M) ^ t` sums to `1`. -/
theorem ratTransMat_pow_rowSum {m : ℕ} (M : ProbLogSpaceMachine m) (t : ℕ) (i : Fin m) :
    ∑ j : Fin m, (ratTransMat M ^ t) i j = 1 := by
  simp only [ratTransMat_pow_eq_div, ← Finset.sum_div, ← Nat.cast_sum, natTransMat_pow_rowSum,
    Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℚ) ^ t ≠ 0 := by positivity
  exact div_self h2

/-- `acceptCount M t s ≤ 2 ^ t`. -/
theorem acceptCount_le_two_pow {m : ℕ} (M : ProbLogSpaceMachine m) (t : ℕ) (s : Fin m) :
    acceptCount M t s ≤ 2 ^ t := by
  rw [acceptCount_eq_natTransMat_pow]
  exact natTransMat_pow_le M t s M.accept

/-- `acceptCount M t s + rejectCount M t s ≤ 2 ^ t` because `accept ≠ reject`. -/
theorem acceptCount_add_rejectCount_le {m : ℕ} (M : ProbLogSpaceMachine m) (t : ℕ) (s : Fin m) :
    acceptCount M t s + rejectCount M t s ≤ 2 ^ t := by
  rw [acceptCount, rejectCount, ← natTransMat_pow_eq_reachCount, ← natTransMat_pow_eq_reachCount]
  have hsub : ({M.accept, M.reject} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset (f := fun j => (natTransMat M ^ t) s j) hsub
  rw [Finset.sum_pair M.accept_ne_reject, natTransMat_pow_rowSum] at hsum
  exact hsum

/-- `0 ≤ acceptProbFrom M t s`. -/
theorem acceptProbFrom_nonneg {m : ℕ} (M : ProbLogSpaceMachine m) (t : ℕ) (s : Fin m) :
    0 ≤ acceptProbFrom M t s := by
  unfold acceptProbFrom
  positivity

/-- `acceptProbFrom M t s ≤ 1`. -/
theorem acceptProbFrom_le_one {m : ℕ} (M : ProbLogSpaceMachine m) (t : ℕ) (s : Fin m) :
    acceptProbFrom M t s ≤ 1 := by
  unfold acceptProbFrom
  have hle : (acceptCount M t s : ℚ) ≤ (2 : ℚ) ^ t := by
    exact_mod_cast acceptCount_le_two_pow M t s
  have hpos : (0 : ℚ) < (2 : ℚ) ^ t := by positivity
  exact (div_le_one hpos).mpr hle

/-- `haltProbFrom M t s ≤ 1`. -/
theorem haltProbFrom_le_one {m : ℕ} (M : ProbLogSpaceMachine m) (t : ℕ) (s : Fin m) :
    haltProbFrom M t s ≤ 1 := by
  unfold haltProbFrom acceptProbFrom rejectProbFrom
  rw [← add_div]
  have hle : (acceptCount M t s : ℚ) + (rejectCount M t s : ℚ) ≤ (2 : ℚ) ^ t := by
    exact_mod_cast acceptCount_add_rejectCount_le M t s
  have hpos : (0 : ℚ) < (2 : ℚ) ^ t := by positivity
  exact (div_le_one hpos).mpr hle

/-! ## Section 3: Absorbing-State Monotonicity & Exact Rational Linear System -/

/-- Starting from `M.accept`, every length-`t` coin string stays in `M.accept`. -/
theorem acceptCount_accept {m : ℕ} (M : ProbLogSpaceMachine m) :
    ∀ t : ℕ, acceptCount M t M.accept = 2 ^ t
  | 0 => by simp [acceptCount, reachCount]
  | t + 1 => by
      simp only [acceptCount, reachCount, M.accept_absorbing0, M.accept_absorbing1]
      change acceptCount M t M.accept + acceptCount M t M.accept = 2 ^ (t + 1)
      rw [acceptCount_accept M t]
      ring

/-- Starting from `M.reject`, every length-`t` coin string stays in `M.reject`. -/
theorem rejectCount_reject {m : ℕ} (M : ProbLogSpaceMachine m) :
    ∀ t : ℕ, rejectCount M t M.reject = 2 ^ t
  | 0 => by simp [rejectCount, reachCount]
  | t + 1 => by
      simp only [rejectCount, reachCount, M.reject_absorbing0, M.reject_absorbing1]
      change rejectCount M t M.reject + rejectCount M t M.reject = 2 ^ (t + 1)
      rw [rejectCount_reject M t]
      ring

/-- Starting from `M.reject`, `acceptCount` is identically `0`. -/
theorem acceptCount_reject {m : ℕ} (M : ProbLogSpaceMachine m) :
    ∀ t : ℕ, acceptCount M t M.reject = 0
  | 0 => by simp [acceptCount, reachCount, M.accept_ne_reject.symm]
  | t + 1 => by
      simp only [acceptCount, reachCount, M.reject_absorbing0, M.reject_absorbing1]
      change acceptCount M t M.reject + acceptCount M t M.reject = 0
      rw [acceptCount_reject M t]

/-- Starting from `M.accept`, `rejectCount` is identically `0`. -/
theorem rejectCount_accept {m : ℕ} (M : ProbLogSpaceMachine m) :
    ∀ t : ℕ, rejectCount M t M.accept = 0
  | 0 => by simp [rejectCount, reachCount, M.accept_ne_reject]
  | t + 1 => by
      simp only [rejectCount, reachCount, M.accept_absorbing0, M.accept_absorbing1]
      change rejectCount M t M.accept + rejectCount M t M.accept = 0
      rw [rejectCount_accept M t]

/-- One-step absorbing monotonicity for `acceptCount`: `2 * acceptCount M t s ≤ acceptCount M (t+1) s`. -/
theorem acceptCount_succ_ge {m : ℕ} (M : ProbLogSpaceMachine m) :
    ∀ (t : ℕ) (s : Fin m), 2 * acceptCount M t s ≤ acceptCount M (t + 1) s
  | 0, s => by
      simp only [acceptCount, reachCount]
      by_cases hs : s = M.accept
      · subst hs
        simp [M.accept_absorbing0, M.accept_absorbing1]
      · simp [hs]
  | t + 1, s => by
      have h0 := acceptCount_succ_ge M t (M.next0 s)
      have h1 := acceptCount_succ_ge M t (M.next1 s)
      simp only [acceptCount, reachCount] at h0 h1 ⊢
      omega

/-- One-step absorbing monotonicity for `rejectCount`: `2 * rejectCount M t s ≤ rejectCount M (t+1) s`. -/
theorem rejectCount_succ_ge {m : ℕ} (M : ProbLogSpaceMachine m) :
    ∀ (t : ℕ) (s : Fin m), 2 * rejectCount M t s ≤ rejectCount M (t + 1) s
  | 0, s => by
      simp only [rejectCount, reachCount]
      by_cases hs : s = M.reject
      · subst hs
        simp [M.reject_absorbing0, M.reject_absorbing1]
      · simp [hs]
  | t + 1, s => by
      have h0 := rejectCount_succ_ge M t (M.next0 s)
      have h1 := rejectCount_succ_ge M t (M.next1 s)
      simp only [rejectCount, reachCount] at h0 h1 ⊢
      omega

/-- `acceptProbFrom M t s` is non-decreasing in the step horizon `t`. -/
theorem acceptProbFrom_mono {m : ℕ} (M : ProbLogSpaceMachine m) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (s : Fin m) : acceptProbFrom M t₁ s ≤ acceptProbFrom M t₂ s := by
  induction hle with
  | refl => exact le_refl _
  | @step k _ ih =>
      refine le_trans ih ?_
      unfold acceptProbFrom
      have hcnt : (2 : ℚ) * (acceptCount M k s : ℚ) ≤ (acceptCount M (k + 1) s : ℚ) := by
        exact_mod_cast acceptCount_succ_ge M k s
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (k + 1) := by positivity
      rw [show (acceptCount M k s : ℚ) / (2 : ℚ) ^ k =
        (2 * (acceptCount M k s : ℚ)) / (2 : ℚ) ^ (k + 1) by
          rw [pow_succ']; field_simp]
      exact div_le_div_of_nonneg_right hcnt (le_of_lt hpos)

/-- `acceptProb M t` is non-decreasing in the step horizon `t`. -/
theorem acceptProb_mono {m : ℕ} (M : ProbLogSpaceMachine m) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    acceptProb M t₁ ≤ acceptProb M t₂ :=
  acceptProbFrom_mono M hle M.start

/-- `rejectProbFrom M t s` is non-decreasing in the step horizon `t`. -/
theorem rejectProbFrom_mono {m : ℕ} (M : ProbLogSpaceMachine m) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (s : Fin m) : rejectProbFrom M t₁ s ≤ rejectProbFrom M t₂ s := by
  induction hle with
  | refl => exact le_refl _
  | @step k _ ih =>
      refine le_trans ih ?_
      unfold rejectProbFrom
      have hcnt : (2 : ℚ) * (rejectCount M k s : ℚ) ≤ (rejectCount M (k + 1) s : ℚ) := by
        exact_mod_cast rejectCount_succ_ge M k s
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (k + 1) := by positivity
      rw [show (rejectCount M k s : ℚ) / (2 : ℚ) ^ k =
        (2 * (rejectCount M k s : ℚ)) / (2 : ℚ) ^ (k + 1) by
          rw [pow_succ']; field_simp]
      exact div_le_div_of_nonneg_right hcnt (le_of_lt hpos)

/-- Harmonic boundary condition for exact absorbing acceptance probabilities on `M`:
`h accept = 1`, `h reject = 0`, and `h i = (h (next0 i) + h (next1 i)) / 2` on transient states. -/
def IsAbsorbingProb {m : ℕ} (M : ProbLogSpaceMachine m) (h : Fin m → ℚ) : Prop :=
  h M.accept = 1 ∧ h M.reject = 0 ∧
    ∀ i : Fin m, i ≠ M.accept → i ≠ M.reject → h i = (h (M.next0 i) + h (M.next1 i)) / 2

/-- Rational linear system matrix `A` encoding absorbing boundary rows (`e_accept`, `e_reject`)
and transient rows (`e_i - P_i`). -/
def absorbingSystemMat {m : ℕ} (M : ProbLogSpaceMachine m) : Matrix (Fin m) (Fin m) ℚ :=
  fun i j =>
    if i = M.accept ∨ i = M.reject then
      if i = j then 1 else 0
    else
      (if i = j then 1 else 0) - ratTransMat M i j

/-- Integer-scaled linear system matrix `A_ℤ` (`e_i` on absorbing rows, `2 e_i - 2 P_i` on
transient rows), whose entries all lie in `{-2, -1, 0, 1, 2}`. -/
def intAbsorbingSystemMat {m : ℕ} (M : ProbLogSpaceMachine m) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j =>
    if i = M.accept ∨ i = M.reject then
      if i = j then 1 else 0
    else
      (if i = j then 2 else 0) - intTransMat M i j

/-- Rational right-hand side vector `b` (`1` at `M.accept`, `0` elsewhere). -/
def absorbingRhs {m : ℕ} (M : ProbLogSpaceMachine m) : Fin m → ℚ :=
  fun i => if i = M.accept then 1 else 0

/-- Integer right-hand side vector `b_ℤ` (`1` at `M.accept`, `0` elsewhere). -/
def intAbsorbingRhs {m : ℕ} (M : ProbLogSpaceMachine m) : Fin m → ℤ :=
  fun i => if i = M.accept then 1 else 0

/-- Helper: multiplying a row of `ratTransMat M` by a vector `h` averages `h (next0 i)` and
`h (next1 i)`. -/
theorem ratTransMat_mulVec_apply {m : ℕ} (M : ProbLogSpaceMachine m) (h : Fin m → ℚ) (i : Fin m) :
    (ratTransMat M *ᵥ h) i = (h (M.next0 i) + h (M.next1 i)) / 2 := by
  simp only [mulVec, dotProduct, ratTransMat, natTransMat, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, add_div, add_mul, Finset.sum_add_distrib]
  have hsum : ∀ s : Fin m,
      ∑ j : Fin m, ((if s = j then (1 : ℚ) else 0) / 2) * h j = h s / 2 := by
    intro s
    have hrew : ∀ j : Fin m,
        ((if s = j then (1 : ℚ) else 0) / 2) * h j = if s = j then h j / 2 else 0 := by
      intro j; split_ifs <;> ring
    simp [hrew]
  rw [hsum (M.next0 i), hsum (M.next1 i)]

/-- `h` satisfies the absorbing harmonic system iff `absorbingSystemMat M *ᵥ h = absorbingRhs M`. -/
theorem isAbsorbingProb_iff_mulVec {m : ℕ} (M : ProbLogSpaceMachine m) (h : Fin m → ℚ) :
    IsAbsorbingProb M h ↔ absorbingSystemMat M *ᵥ h = absorbingRhs M := by
  constructor
  · rintro ⟨ha, hr, ht⟩
    ext i
    simp only [mulVec, dotProduct, absorbingSystemMat, absorbingRhs]
    by_cases hi : i = M.accept ∨ i = M.reject
    · simp only [hi, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
      rcases hi with rfl | rfl
      · simp [ha]
      · simp [M.accept_ne_reject.symm, hr]
    · push Not at hi
      simp only [hi.1, hi.2, or_self, ↓reduceIte, sub_mul, Finset.sum_sub_distrib, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
      have hm := ratTransMat_mulVec_apply M h i
      simp only [mulVec, dotProduct] at hm
      rw [hm, ht i hi.1 hi.2, sub_self]
  · intro heq
    have hrow : ∀ i, (absorbingSystemMat M *ᵥ h) i = absorbingRhs M i := fun i => congrFun heq i
    refine ⟨?_, ?_, ?_⟩
    · have := hrow M.accept
      simp [mulVec, dotProduct, absorbingSystemMat, absorbingRhs] at this
      exact this
    · have := hrow M.reject
      simp [mulVec, dotProduct, absorbingSystemMat, absorbingRhs, M.accept_ne_reject.symm] at this
      exact this
    · intro i hia hir
      have h1 := hrow i
      simp only [mulVec, dotProduct, absorbingSystemMat, absorbingRhs, hia, hir, or_self,
        ↓reduceIte, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ] at h1
      have hm := ratTransMat_mulVec_apply M h i
      simp only [mulVec, dotProduct] at hm
      rw [hm] at h1
      linarith

/-- Same equivalence for the integer-scaled linear system over `ℚ`. -/
theorem isAbsorbingProb_iff_intMulVec {m : ℕ} (M : ProbLogSpaceMachine m) (h : Fin m → ℚ) :
    IsAbsorbingProb M h ↔
      (intAbsorbingSystemMat M).map (Int.cast : ℤ → ℚ) *ᵥ h =
        (fun i => (intAbsorbingRhs M i : ℚ)) := by
  rw [isAbsorbingProb_iff_mulVec]
  constructor <;> intro heq <;> ext i
  · have hi := congrFun heq i
    simp only [mulVec, dotProduct, absorbingSystemMat, absorbingRhs, intAbsorbingSystemMat,
      intAbsorbingRhs, Matrix.map_apply] at hi ⊢
    by_cases hbr : i = M.accept ∨ i = M.reject
    · simp only [hbr, ↓reduceIte] at hi ⊢
      have hrew : ∀ j : Fin m,
          (((if i = j then (1 : ℤ) else 0) : ℤ) : ℚ) * h j = (if i = j then (1 : ℚ) else 0) * h j := by
        intro j; split_ifs <;> simp
      simp only [hrew, hi]
      split_ifs <;> simp
    · simp only [hbr, ↓reduceIte] at hi ⊢
      have hrew : ∀ j : Fin m,
          (((if i = j then (2 : ℤ) else 0) - intTransMat M i j : ℤ) : ℚ) * h j =
            2 * (((if i = j then (1 : ℚ) else 0) - ratTransMat M i j) * h j) := by
        intro j
        simp only [intTransMat, ratTransMat, Int.cast_sub, Int.cast_natCast]
        split_ifs <;> ring
      simp only [hrew, ← Finset.mul_sum, hi]
      have hna : i ≠ M.accept := fun h => hbr (Or.inl h)
      simp [hna]
  · have hi := congrFun heq i
    simp only [mulVec, dotProduct, absorbingSystemMat, absorbingRhs, intAbsorbingSystemMat,
      intAbsorbingRhs, Matrix.map_apply] at hi ⊢
    by_cases hbr : i = M.accept ∨ i = M.reject
    · simp only [hbr, ↓reduceIte] at hi ⊢
      have hrew : ∀ j : Fin m,
          (((if i = j then (1 : ℤ) else 0) : ℤ) : ℚ) * h j = (if i = j then (1 : ℚ) else 0) * h j := by
        intro j; split_ifs <;> simp
      simp only [hrew] at hi
      rw [hi]
      split_ifs <;> simp
    · simp only [hbr, ↓reduceIte] at hi ⊢
      have hrew : ∀ j : Fin m,
          (((if i = j then (2 : ℤ) else 0) - intTransMat M i j : ℤ) : ℚ) * h j =
            2 * (((if i = j then (1 : ℚ) else 0) - ratTransMat M i j) * h j) := by
        intro j
        simp only [intTransMat, ratTransMat, Int.cast_sub, Int.cast_natCast]
        split_ifs <;> ring
      simp only [hrew, ← Finset.mul_sum] at hi
      have hna : i ≠ M.accept := fun h => hbr (Or.inl h)
      simp only [hna, ↓reduceIte, Int.cast_zero] at hi ⊢
      linarith

/-- **Cramer's Rule / Exact Rational Absorbing Solution:** Whenever `absorbingSystemMat M` is
nonsingular, the absorbing probability vector is uniquely determined as
`(absorbingSystemMat M)⁻¹ *ᵥ absorbingRhs M = det⁻¹ • (adjugate *ᵥ absorbingRhs M)`. -/
theorem absorbingSystem_unique_cramer {m : ℕ} (M : ProbLogSpaceMachine m)
    (hdet : (absorbingSystemMat M).det ≠ 0) :
    let A := absorbingSystemMat M
    let hStar := A⁻¹ *ᵥ absorbingRhs M
    IsAbsorbingProb M hStar ∧
      hStar = A.det⁻¹ • (A.adjugate *ᵥ absorbingRhs M) ∧
      ∀ h : Fin m → ℚ, IsAbsorbingProb M h → h = hStar := by
  intro A hStar
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hu
  have hmulL : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hu
  have hinv_eq : A⁻¹ = A.det⁻¹ • A.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  refine ⟨?_, ?_, ?_⟩
  · rw [isAbsorbingProb_iff_mulVec]
    change A *ᵥ (A⁻¹ *ᵥ absorbingRhs M) = absorbingRhs M
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  · change A⁻¹ *ᵥ absorbingRhs M = A.det⁻¹ • (A.adjugate *ᵥ absorbingRhs M)
    rw [hinv_eq, Matrix.smul_mulVec]
  · intro h hh
    rw [isAbsorbingProb_iff_mulVec] at hh
    calc h = (1 : Matrix (Fin m) (Fin m) ℚ) *ᵥ h := (Matrix.one_mulVec h).symm
      _ = (A⁻¹ * A) *ᵥ h := by rw [hmulL]
      _ = A⁻¹ *ᵥ (A *ᵥ h) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = A⁻¹ *ᵥ absorbingRhs M := by rw [hh]

/-- Elementary determinant-magnitude bound for any integer matrix:
`|det A| ≤ ∏ i, ∑ j, |A i j|` (derived directly from the Leibniz expansion). -/
theorem intDet_abs_le_prod_rowL1 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) :
    |A.det| ≤ ∏ i : Fin m, ∑ j : Fin m, |A i j| := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, Aᵀ (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin m), |Equiv.Perm.sign σ • ∏ i : Fin m, A i (σ i)| := by
        simpa [Matrix.transpose_apply] using
          (Finset.abs_sum_le_sum_abs
            (fun σ : Equiv.Perm (Fin m) => Equiv.Perm.sign σ • ∏ i : Fin m, A i (σ i))
            Finset.univ)
    _ = ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, |A i (σ i)| := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
          simp [h, Finset.abs_prod]
    _ ≤ ∑ f : Fin m → Fin m, ∏ i : Fin m, |A i (f i)| := by
        have hinj : Function.Injective (fun σ : Equiv.Perm (Fin m) => (σ : Fin m → Fin m)) :=
          fun _ _ h => Equiv.ext (congrFun h)
        rw [← Finset.sum_image (f := fun f : Fin m → Fin m => ∏ i : Fin m, |A i (f i)|)
          (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
          (g := fun σ => (σ : Fin m → Fin m)) (fun a _ b _ h => hinj h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun f _ _ => Finset.prod_nonneg fun i _ => abs_nonneg _)
    _ = ∏ i : Fin m, ∑ j : Fin m, |A i j| := by
        symm
        simpa [Fintype.piFinset_univ] using
          (Fintype.prod_sum (fun i j => |A i j|))

/-- Every row of `intAbsorbingSystemMat M` has `L¹` norm at most `4`. -/
theorem intAbsorbingSystemMat_rowL1_le_four {m : ℕ} (M : ProbLogSpaceMachine m) (i : Fin m) :
    ∑ j : Fin m, |intAbsorbingSystemMat M i j| ≤ 4 := by
  by_cases hbr : i = M.accept ∨ i = M.reject
  · have hrew : ∀ j : Fin m, |intAbsorbingSystemMat M i j| = if i = j then 1 else 0 := by
      intro j
      simp only [intAbsorbingSystemMat, hbr, ↓reduceIte]
      split_ifs <;> norm_num
    simp only [hrew, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    norm_num
  · calc ∑ j : Fin m, |intAbsorbingSystemMat M i j|
        ≤ ∑ j : Fin m, ((if i = j then (2 : ℤ) else 0) + intTransMat M i j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          simp only [intAbsorbingSystemMat, hbr, ↓reduceIte]
          have h1 : |if i = j then (2 : ℤ) else 0| = if i = j then 2 else 0 := by
            split_ifs <;> norm_num
          have h2 : |intTransMat M i j| = intTransMat M i j :=
            abs_of_nonneg (by unfold intTransMat; positivity)
          calc |(if i = j then (2 : ℤ) else 0) - intTransMat M i j|
              ≤ |if i = j then (2 : ℤ) else 0| + |intTransMat M i j| := abs_sub _ _
            _ = (if i = j then 2 else 0) + intTransMat M i j := by rw [h1, h2]
      _ = 2 + ∑ j : Fin m, intTransMat M i j := by
          rw [Finset.sum_add_distrib]
          simp
      _ = 4 := by
          have hsum : ∑ j : Fin m, intTransMat M i j = 2 := by
            unfold intTransMat
            exact_mod_cast natTransMat_rowSum M i
          linarith

private theorem prod_le_pow_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (c : ℤ) (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ c) :
    ∏ i ∈ s, f i ≤ c ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hle a (Finset.mem_insert_self a s))
        (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
            (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (le_trans (h0 a (Finset.mem_insert_self a s)) (hle a (Finset.mem_insert_self a s)))

/-- **Exact Integer Determinant Bound (`|D| ≤ 4 ^ m`):** The determinant of
`intAbsorbingSystemMat M` has magnitude at most `4 ^ m` (and hence at most `(2 * m) ^ m`
for every `2 ≤ m`). -/
theorem intAbsorbingSystemMat_det_abs_le {m : ℕ} (M : ProbLogSpaceMachine m) :
    |(intAbsorbingSystemMat M).det| ≤ (4 : ℤ) ^ m := by
  calc |(intAbsorbingSystemMat M).det|
      ≤ ∏ i : Fin m, ∑ j : Fin m, |intAbsorbingSystemMat M i j| :=
        intDet_abs_le_prod_rowL1 _
    _ ≤ (4 : ℤ) ^ (Finset.univ : Finset (Fin m)).card :=
        prod_le_pow_of_nonneg Finset.univ _ 4
          (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
          (fun i _ => intAbsorbingSystemMat_rowL1_le_four M i)
    _ = (4 : ℤ) ^ m := by simp

/-- Corollary for `2 ≤ m`: `|(intAbsorbingSystemMat M).det| ≤ (2 * m) ^ m`. -/
theorem intAbsorbingSystemMat_det_abs_le_two_mul_pow {m : ℕ} (M : ProbLogSpaceMachine m)
    (hm : 2 ≤ m) : |(intAbsorbingSystemMat M).det| ≤ (2 * (m : ℤ)) ^ m := by
  refine le_trans (intAbsorbingSystemMat_det_abs_le M) ?_
  have h4 : (4 : ℤ) ≤ 2 * (m : ℤ) := by omega
  exact pow_le_pow_left₀ (by norm_num) h4 m

/-- **Exact Rational Denominator Theorem:** Whenever `D = (intAbsorbingSystemMat M).det ≠ 0`,
the unique absorbing probability vector `h` has exact rational representation
`h s = N s / D` with integer numerators `N = adjugate(A_ℤ) *ᵥ b_ℤ` and common denominator
`|D| ≤ 4 ^ m`. -/
theorem absorbingProb_rational_denom_bound {m : ℕ} (M : ProbLogSpaceMachine m)
    (hD : (intAbsorbingSystemMat M).det ≠ 0) :
    let D : ℤ := (intAbsorbingSystemMat M).det
    let N : Fin m → ℤ := (intAbsorbingSystemMat M).adjugate *ᵥ intAbsorbingRhs M
    let hStar : Fin m → ℚ := fun s => (N s : ℚ) / (D : ℚ)
    |D| ≤ (4 : ℤ) ^ m ∧
      IsAbsorbingProb M hStar ∧
      ∀ h : Fin m → ℚ, IsAbsorbingProb M h → h = hStar := by
  intro D N hStar
  let Aℚ : Matrix (Fin m) (Fin m) ℚ := (intAbsorbingSystemMat M).map (Int.cast : ℤ → ℚ)
  let bℚ : Fin m → ℚ := fun i => (intAbsorbingRhs M i : ℚ)
  have hDℚ : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hdetA : Aℚ.det = (D : ℚ) := by
    simpa [Aℚ, D, RingHom.mapMatrix_apply] using
      (RingHom.map_det (Int.castRingHom ℚ) (intAbsorbingSystemMat M)).symm
  have hadj : ∀ s : Fin m, (Aℚ.adjugate *ᵥ bℚ) s = (N s : ℚ) := by
    intro s
    have hmap : Aℚ.adjugate = (intAbsorbingSystemMat M).adjugate.map (Int.castRingHom ℚ) := by
      simpa [Aℚ, RingHom.mapMatrix_apply] using
        (RingHom.map_adjugate (Int.castRingHom ℚ) (intAbsorbingSystemMat M)).symm
    rw [hmap]
    simp only [mulVec, dotProduct, Matrix.map_apply, eq_intCast, bℚ, N, Int.cast_sum, Int.cast_mul]
  have hhStar : hStar = (Aℚ.det)⁻¹ • (Aℚ.adjugate *ᵥ bℚ) := by
    ext s
    simp only [hStar, Pi.smul_apply, smul_eq_mul, hdetA, hadj s, div_eq_inv_mul]
  have hu : IsUnit Aℚ.det := isUnit_iff_ne_zero.mpr (by rw [hdetA]; exact hDℚ)
  have hinv_eq : Aℚ⁻¹ = Aℚ.det⁻¹ • Aℚ.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hsol : Aℚ *ᵥ hStar = bℚ := by
    rw [hhStar, ← Matrix.smul_mulVec, ← hinv_eq, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Aℚ hu, Matrix.one_mulVec]
  refine ⟨intAbsorbingSystemMat_det_abs_le M, (isAbsorbingProb_iff_intMulVec M hStar).mpr hsol, ?_⟩
  intro h hh
  have hmul : Aℚ *ᵥ h = bℚ := (isAbsorbingProb_iff_intMulVec M h).mp hh
  calc h = (1 : Matrix (Fin m) (Fin m) ℚ) *ᵥ h := (Matrix.one_mulVec h).symm
    _ = (Aℚ⁻¹ * Aℚ) *ᵥ h := by rw [Matrix.nonsing_inv_mul Aℚ hu]
    _ = Aℚ⁻¹ *ᵥ (Aℚ *ᵥ h) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = Aℚ⁻¹ *ᵥ bℚ := by rw [hmul]
    _ = hStar := by rw [hhStar, ← Matrix.smul_mulVec, ← hinv_eq]

/-- If `M` halts with probability `1` from every state within `T` steps, then `acceptProbFrom M T`
satisfies the exact absorbing harmonic system `IsAbsorbingProb M`. -/
theorem halting_acceptProb_isAbsorbingProb {m : ℕ} (M : ProbLogSpaceMachine m) (T : ℕ)
    (hhalt : ∀ s : Fin m, haltProbFrom M T s = 1) :
    IsAbsorbingProb M (acceptProbFrom M T) := by
  have hconst : ∀ s : Fin m, acceptProbFrom M (T + 1) s = acceptProbFrom M T s := by
    intro s
    have h1 := acceptProbFrom_mono M (Nat.le_succ T) s
    have h2 := rejectProbFrom_mono M (Nat.le_succ T) s
    have h3 : acceptProbFrom M (T + 1) s + rejectProbFrom M (T + 1) s ≤ 1 :=
      haltProbFrom_le_one M (T + 1) s
    have h4 : acceptProbFrom M T s + rejectProbFrom M T s = 1 := hhalt s
    linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold acceptProbFrom
    rw [acceptCount_accept]
    have h2 : (2 : ℚ) ^ T ≠ 0 := by positivity
    simp [h2]
  · unfold acceptProbFrom
    rw [acceptCount_reject]
    simp
  · intro i _ _
    rw [← hconst i]
    unfold acceptProbFrom acceptCount
    rw [reachCount, Nat.cast_add, pow_succ']
    ring

/-! ## Section 4: Read-Only-Input Probabilistic Log-Space Machines & Classes -/

/-- A concrete read-only-input probabilistic log-space machine on `n`-bit inputs with `m`
configurations. Each configuration reads at most one input bit `headPos s : Option (Fin n)`
and transitions under a fair coin flip. -/
structure InputProbLogSpaceMachine (n m : ℕ) where
  -- Initial configuration.
  start : Fin m
  -- Accepting absorbing configuration.
  accept : Fin m
  -- Rejecting absorbing configuration.
  reject : Fin m
  -- Accepting and rejecting configurations are distinct.
  accept_ne_reject : accept ≠ reject
  -- Input bit index inspected by configuration `s`, or `none` if input-independent.
  headPos : Fin m → Option (Fin n)
  -- Transition on coin `0` given the inspected input bit.
  step0 : Fin m → Bool → Fin m
  -- Transition on coin `1` given the inspected input bit.
  step1 : Fin m → Bool → Fin m
  -- When `headPos s = none`, `step0 s` ignores the bit argument.
  step0_none : ∀ s, headPos s = none → step0 s false = step0 s true
  -- When `headPos s = none`, `step1 s` ignores the bit argument.
  step1_none : ∀ s, headPos s = none → step1 s false = step1 s true
  -- `accept` is absorbing on coin `0`.
  accept_absorbing0 : ∀ b, step0 accept b = accept
  -- `accept` is absorbing on coin `1`.
  accept_absorbing1 : ∀ b, step1 accept b = accept
  -- `reject` is absorbing on coin `0`.
  reject_absorbing0 : ∀ b, step0 reject b = reject
  -- `reject` is absorbing on coin `1`.
  reject_absorbing1 : ∀ b, step1 reject b = reject

/-- Reads the bit inspected by configuration `s` on concrete input `x : Fin n → Bool`. -/
def InputProbLogSpaceMachine.readBit {n m : ℕ} (M : InputProbLogSpaceMachine n m)
    (x : Fin n → Bool) (s : Fin m) : Bool :=
  match M.headPos s with
  | none => false
  | some p => x p

/-- Instantiates `M` on concrete input `x : Fin n → Bool` into a `ProbLogSpaceMachine m`. -/
def InputProbLogSpaceMachine.instantiate {n m : ℕ} (M : InputProbLogSpaceMachine n m)
    (x : Fin n → Bool) : ProbLogSpaceMachine m where
  start := M.start
  accept := M.accept
  reject := M.reject
  accept_ne_reject := M.accept_ne_reject
  next0 s := M.step0 s (M.readBit x s)
  next1 s := M.step1 s (M.readBit x s)
  accept_absorbing0 := M.accept_absorbing0 _
  accept_absorbing1 := M.accept_absorbing1 _
  reject_absorbing0 := M.reject_absorbing0 _
  reject_absorbing1 := M.reject_absorbing1 _

/-- Predicate asserting that `M` is deterministic (`step0 = step1`). -/
def InputProbLogSpaceMachine.IsDeterministic {n m : ℕ}
    (M : InputProbLogSpaceMachine n m) : Prop :=
  ∀ s b, M.step0 s b = M.step1 s b

/-- Converts a `List Bool` of length `n` into an input vector `Fin n → Bool`. -/
def wordToVec (x : List Bool) : Fin x.length → Bool :=
  fun i => x[i.1]'i.2

/-! ### Section 4.1: Exact Time-Freezing Machine (`freezeAtTime`) -/

/-- State encoding helper for `freezeAtTime M T`:
indices `0 .. (T+1)*m - 1` encode `(t, s)` as `t * m + s`, index `(T+1)*m` is `accept'`,
and index `(T+1)*m + 1` is `reject'`. -/
def freezeIdx (m T : ℕ) (t : ℕ) (ht : t ≤ T) (s : Fin m) : Fin ((T + 1) * m + 2) :=
  ⟨t * m + s.1, by
    have h1 : t * m + s.1 < (t + 1) * m := by
      rw [Nat.add_mul, one_mul]; omega
    have h2 : (t + 1) * m ≤ (T + 1) * m := Nat.mul_le_mul_right m (Nat.succ_le_succ ht)
    omega⟩

/-- Accepting state index of `freezeAtTime M T`. -/
def freezeAccIdx (m T : ℕ) : Fin ((T + 1) * m + 2) :=
  ⟨(T + 1) * m, by omega⟩

/-- Rejecting state index of `freezeAtTime M T`. -/
def freezeRejIdx (m T : ℕ) : Fin ((T + 1) * m + 2) :=
  ⟨(T + 1) * m + 1, by omega⟩

/-- One-step transition helper for `freezeAtTime M T` (when `0 < m`). -/
def freezeStep {n m : ℕ} (M : InputProbLogSpaceMachine n m) (hm : 0 < m) (T : ℕ)
    (stepFn : Fin m → Bool → Fin m) (idx : Fin ((T + 1) * m + 2)) (b : Bool) :
    Fin ((T + 1) * m + 2) :=
  if idx.1 < (T + 1) * m then
    let t := idx.1 / m
    let s : Fin m := ⟨idx.1 % m, Nat.mod_lt _ hm⟩
    if ht : t < T then
      freezeIdx m T (t + 1) (Nat.succ_le_of_lt ht) (stepFn s b)
    else
      if s = M.accept then freezeAccIdx m T else freezeRejIdx m T
  else
    idx

/-- Wraps `M` with an explicit step clock `0 .. T` that transitions deterministically at `t = T`
into absorbing `accept'` or `reject'`, freezing the acceptance probability identically at
`acceptProb M T` for every horizon `T' ≥ T + 1`. -/
def freezeAtTime {n m : ℕ} (M : InputProbLogSpaceMachine n m) (hm : 0 < m) (T : ℕ) :
    InputProbLogSpaceMachine n ((T + 1) * m + 2) where
  start := freezeIdx m T 0 (Nat.zero_le T) M.start
  accept := freezeAccIdx m T
  reject := freezeRejIdx m T
  accept_ne_reject := by
    intro h
    have := congrArg Fin.val h
    simp [freezeAccIdx, freezeRejIdx] at this
  headPos idx :=
    if idx.1 < (T + 1) * m then
      let t := idx.1 / m
      let s : Fin m := ⟨idx.1 % m, Nat.mod_lt _ hm⟩
      if t < T then M.headPos s else none
    else
      none
  step0 := freezeStep M hm T M.step0
  step1 := freezeStep M hm T M.step1
  step0_none := by
    intro idx hnone
    dsimp only at hnone
    unfold freezeStep
    by_cases hlt : idx.1 < (T + 1) * m
    · simp only [hlt, ↓reduceIte] at hnone ⊢
      by_cases ht : idx.1 / m < T
      · simp only [ht, ↓reduceIte, ↓reduceDIte] at hnone ⊢
        rw [M.step0_none _ hnone]
      · simp only [ht, ↓reduceDIte]
    · simp only [hlt, ↓reduceIte]
  step1_none := by
    intro idx hnone
    dsimp only at hnone
    unfold freezeStep
    by_cases hlt : idx.1 < (T + 1) * m
    · simp only [hlt, ↓reduceIte] at hnone ⊢
      by_cases ht : idx.1 / m < T
      · simp only [ht, ↓reduceIte, ↓reduceDIte] at hnone ⊢
        rw [M.step1_none _ hnone]
      · simp only [ht, ↓reduceDIte]
    · simp only [hlt, ↓reduceIte]
  accept_absorbing0 := by
    intro b; simp [freezeStep, freezeAccIdx]
  accept_absorbing1 := by
    intro b; simp [freezeStep, freezeAccIdx]
  reject_absorbing0 := by
    intro b; simp [freezeStep, freezeRejIdx]
  reject_absorbing1 := by
    intro b; simp [freezeStep, freezeRejIdx]

private theorem freezeStep_at_idx {n m : ℕ} (M : InputProbLogSpaceMachine n m) (hm : 0 < m)
    (T : ℕ) (stepFn : Fin m → Bool → Fin m) (t : ℕ) (ht : t ≤ T) (s : Fin m) (b : Bool) :
    freezeStep M hm T stepFn (freezeIdx m T t ht s) b =
      if hlt : t < T then
        freezeIdx m T (t + 1) (Nat.succ_le_of_lt hlt) (stepFn s b)
      else
        if s = M.accept then freezeAccIdx m T else freezeRejIdx m T := by
  have hval : (freezeIdx m T t ht s).1 = t * m + s.1 := rfl
  have hltM : (freezeIdx m T t ht s).1 < (T + 1) * m := by
    rw [hval]
    have h1 : t * m + s.1 < (t + 1) * m := by rw [Nat.add_mul, one_mul]; omega
    have h2 : (t + 1) * m ≤ (T + 1) * m := Nat.mul_le_mul_right m (Nat.succ_le_succ ht)
    omega
  have hdiv : (t * m + s.1) / m = t := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt s.2, Nat.add_zero]
  have hmod : (t * m + s.1) % m = s.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]
  unfold freezeStep
  simp only [hltM, ↓reduceIte]
  simp only [hval, hdiv, hmod, Fin.eta]

private theorem freeze_readBit_at_idx {n m : ℕ} (M : InputProbLogSpaceMachine n m) (hm : 0 < m)
    (T : ℕ) (x : Fin n → Bool) (t : ℕ) (ht : t < T) (s : Fin m) :
    (freezeAtTime M hm T).readBit x (freezeIdx m T t (le_of_lt ht) s) = M.readBit x s := by
  have hval : (freezeIdx m T t (le_of_lt ht) s).1 = t * m + s.1 := rfl
  have hltM : (freezeIdx m T t (le_of_lt ht) s).1 < (T + 1) * m := by
    rw [hval]
    have h1 : t * m + s.1 < (t + 1) * m := by rw [Nat.add_mul, one_mul]; omega
    have h2 : (t + 1) * m ≤ (T + 1) * m := Nat.mul_le_mul_right m (Nat.succ_le_succ (le_of_lt ht))
    omega
  have hdiv : (t * m + s.1) / m = t := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt s.2, Nat.add_zero]
  have hmod : (t * m + s.1) % m = s.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]
  simp only [InputProbLogSpaceMachine.readBit, freezeAtTime]
  simp only [hltM, ↓reduceIte]
  simp only [hval, hdiv, hmod, Fin.eta, ht, ↓reduceIte]

private theorem freeze_acceptCount_aux {n m : ℕ} (M : InputProbLogSpaceMachine n m) (hm : 0 < m)
    (T : ℕ) (x : Fin n → Bool) :
    ∀ (rem : ℕ) (t : ℕ) (ht : t + rem = T) (extra : ℕ) (s : Fin m),
      acceptCount ((freezeAtTime M hm T).instantiate x) (rem + 1 + extra)
        (freezeIdx m T t (by omega) s) =
          2 ^ (1 + extra) * acceptCount (M.instantiate x) rem s
  | 0, t, ht, extra, s => by
      have htEq : t = T := by omega
      cases htEq
      rw [show 0 + 1 + extra = extra + 1 by omega]
      simp only [acceptCount, reachCount]
      have h0 : ((freezeAtTime M hm T).instantiate x).next0 (freezeIdx m T T (le_refl T) s) =
          if s = M.accept then freezeAccIdx m T else freezeRejIdx m T := by
        change freezeStep M hm T M.step0 (freezeIdx m T T (le_refl T) s) _ = _
        rw [freezeStep_at_idx]
        simp
      have h1 : ((freezeAtTime M hm T).instantiate x).next1 (freezeIdx m T T (le_refl T) s) =
          if s = M.accept then freezeAccIdx m T else freezeRejIdx m T := by
        change freezeStep M hm T M.step1 (freezeIdx m T T (le_refl T) s) _ = _
        rw [freezeStep_at_idx]
        simp
      rw [h0, h1]
      change acceptCount ((freezeAtTime M hm T).instantiate x) extra
        (if s = M.accept then freezeAccIdx m T else freezeRejIdx m T) +
        acceptCount ((freezeAtTime M hm T).instantiate x) extra
        (if s = M.accept then freezeAccIdx m T else freezeRejIdx m T) =
          2 ^ (extra + 1) * (if s = M.accept then 1 else 0)
      by_cases hs : s = M.accept
      · simp only [hs, ↓reduceIte]
        have ha : acceptCount ((freezeAtTime M hm T).instantiate x) extra (freezeAccIdx m T) =
            2 ^ extra := acceptCount_accept ((freezeAtTime M hm T).instantiate x) extra
        rw [ha, pow_succ]; ring
      · simp only [hs, ↓reduceIte]
        have hr : acceptCount ((freezeAtTime M hm T).instantiate x) extra (freezeRejIdx m T) = 0 :=
          acceptCount_reject ((freezeAtTime M hm T).instantiate x) extra
        rw [hr]; ring
  | rem + 1, t, ht, extra, s => by
      have hlt : t < T := by omega
      have h0 : ((freezeAtTime M hm T).instantiate x).next0 (freezeIdx m T t (by omega) s) =
          freezeIdx m T (t + 1) (by omega) ((M.instantiate x).next0 s) := by
        change freezeStep M hm T M.step0 (freezeIdx m T t (by omega) s)
          ((freezeAtTime M hm T).readBit x (freezeIdx m T t (by omega) s)) = _
        rw [freeze_readBit_at_idx M hm T x t hlt s, freezeStep_at_idx]
        simp [hlt, InputProbLogSpaceMachine.instantiate]
      have h1 : ((freezeAtTime M hm T).instantiate x).next1 (freezeIdx m T t (by omega) s) =
          freezeIdx m T (t + 1) (by omega) ((M.instantiate x).next1 s) := by
        change freezeStep M hm T M.step1 (freezeIdx m T t (by omega) s)
          ((freezeAtTime M hm T).readBit x (freezeIdx m T t (by omega) s)) = _
        rw [freeze_readBit_at_idx M hm T x t hlt s, freezeStep_at_idx]
        simp [hlt, InputProbLogSpaceMachine.instantiate]
      have hstep : rem + 1 + 1 + extra = (rem + 1 + extra) + 1 := by omega
      rw [hstep]
      simp only [acceptCount, reachCount, h0, h1]
      change acceptCount ((freezeAtTime M hm T).instantiate x) (rem + 1 + extra)
          (freezeIdx m T (t + 1) (by omega) ((M.instantiate x).next0 s)) +
        acceptCount ((freezeAtTime M hm T).instantiate x) (rem + 1 + extra)
          (freezeIdx m T (t + 1) (by omega) ((M.instantiate x).next1 s)) =
        2 ^ (1 + extra) * (acceptCount (M.instantiate x) rem ((M.instantiate x).next0 s) +
          acceptCount (M.instantiate x) rem ((M.instantiate x).next1 s))
      rw [freeze_acceptCount_aux M hm T x rem (t + 1) (by omega) extra ((M.instantiate x).next0 s),
        freeze_acceptCount_aux M hm T x rem (t + 1) (by omega) extra ((M.instantiate x).next1 s)]
      ring

/-- **Exact Time-Freezing Identity:** For every horizon `T' ≥ T + 1`, the acceptance probability
of `freezeAtTime M hm T` at step `T'` equals `acceptProb (M.instantiate x) T` identically. -/
theorem freezeAtTime_acceptProb_eq {n m : ℕ} (M : InputProbLogSpaceMachine n m) (hm : 0 < m)
    (T T' : ℕ) (hT : T + 1 ≤ T') (x : Fin n → Bool) :
    acceptProb ((freezeAtTime M hm T).instantiate x) T' =
      acceptProb (M.instantiate x) T := by
  obtain ⟨extra, rfl⟩ : ∃ extra, T' = T + 1 + extra := ⟨T' - (T + 1), by omega⟩
  unfold acceptProb acceptProbFrom
  have hcnt := freeze_acceptCount_aux M hm T x T 0 (by omega) extra M.start
  change (acceptCount ((freezeAtTime M hm T).instantiate x) (T + 1 + extra)
    (freezeIdx m T 0 (Nat.zero_le T) M.start) : ℚ) / (2 : ℚ) ^ (T + 1 + extra) =
      (acceptCount (M.instantiate x) T M.start : ℚ) / (2 : ℚ) ^ T
  rw [hcnt, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show T + 1 + extra = T + (1 + extra) by omega, pow_add]
  have h2 : (2 : ℚ) ^ (1 + extra) ≠ 0 := by positivity
  field_simp [h2]
  rw [pow_add, pow_add, pow_one]
  ring

/-! ### Section 4.2: Two-Trial Sequential OR-Amplification (`orAmplifyTwo`, proving `RL ⊆ BPL`) -/

/-- State index encoding for `orAmplifyTwo M hm T`:
phase `p ∈ {0, 1}`, step `t ∈ {0..T}`, state `s : Fin m` mapped to `(p * (T + 1) + t) * m + s`,
followed by global `accept'` and `reject'`. -/
def ampIdx (m T : ℕ) (p : Fin 2) (t : ℕ) (ht : t ≤ T) (s : Fin m) :
    Fin (2 * (T + 1) * m + 2) :=
  ⟨(p.1 * (T + 1) + t) * m + s.1, by
    have hp : p.1 ≤ 1 := Nat.lt_succ_iff.mp p.2
    have h1 : (p.1 * (T + 1) + t) * m + s.1 < (p.1 * (T + 1) + t + 1) * m := by
      calc (p.1 * (T + 1) + t) * m + s.1 < (p.1 * (T + 1) + t) * m + m := Nat.add_lt_add_left s.2 _
        _ = (p.1 * (T + 1) + t + 1) * m := by ring
    have h2 : p.1 * (T + 1) + t + 1 ≤ 2 * (T + 1) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with h0 | h1
      · rw [h0]; omega
      · rw [h1]; omega
    have h3 : (p.1 * (T + 1) + t + 1) * m ≤ 2 * (T + 1) * m := Nat.mul_le_mul_right m h2
    omega⟩

/-- Accepting state index of `orAmplifyTwo M hm T`. -/
def ampAccIdx (m T : ℕ) : Fin (2 * (T + 1) * m + 2) :=
  ⟨2 * (T + 1) * m, by omega⟩

/-- Rejecting state index of `orAmplifyTwo M hm T`. -/
def ampRejIdx (m T : ℕ) : Fin (2 * (T + 1) * m + 2) :=
  ⟨2 * (T + 1) * m + 1, by omega⟩

/-- One-step transition helper for `orAmplifyTwo M hm T`. -/
def ampStep {n m : ℕ} (M : InputProbLogSpaceMachine n m) (hm : 0 < m) (T : ℕ)
    (stepFn : Fin m → Bool → Fin m) (idx : Fin (2 * (T + 1) * m + 2)) (b : Bool) :
    Fin (2 * (T + 1) * m + 2) :=
  if idx.1 < 2 * (T + 1) * m then
    let q := idx.1 / m
    let s : Fin m := ⟨idx.1 % m, Nat.mod_lt _ hm⟩
    let p := q / (T + 1)
    let t := q % (T + 1)
    if hp : p < 2 then
      if ht : t < T then
        ampIdx m T ⟨p, hp⟩ (t + 1) (Nat.succ_le_of_lt ht) (stepFn s b)
      else
        if s = M.accept then
          ampAccIdx m T
        else if p = 0 then
          ampIdx m T 1 0 (Nat.zero_le T) M.start
        else
          ampRejIdx m T
    else
      idx
  else
    idx

/-- Sequential two-trial OR-amplification machine: runs `M` for `T` steps; if it accepts,
moves to `accept'`, otherwise resets to `M.start` and runs `M` a second independent time for
`T` steps. Uses `2 * (T + 1) * m + 2` states and `2 * T + 2` steps. -/
def orAmplifyTwo {n m : ℕ} (M : InputProbLogSpaceMachine n m) (hm : 0 < m) (T : ℕ) :
    InputProbLogSpaceMachine n (2 * (T + 1) * m + 2) where
  start := ampIdx m T 0 0 (Nat.zero_le T) M.start
  accept := ampAccIdx m T
  reject := ampRejIdx m T
  accept_ne_reject := by
    intro h; have := congrArg Fin.val h; simp [ampAccIdx, ampRejIdx] at this
  headPos idx :=
    if idx.1 < 2 * (T + 1) * m then
      let q := idx.1 / m
      let s : Fin m := ⟨idx.1 % m, Nat.mod_lt _ hm⟩
      let t := q % (T + 1)
      if t < T then M.headPos s else none
    else
      none
  step0 := ampStep M hm T M.step0
  step1 := ampStep M hm T M.step1
  step0_none := by
    intro idx hnone
    dsimp only at hnone
    unfold ampStep
    by_cases hlt : idx.1 < 2 * (T + 1) * m
    · simp only [hlt, ↓reduceIte] at hnone ⊢
      by_cases hp : idx.1 / m / (T + 1) < 2
      · simp only [hp, ↓reduceDIte]
        by_cases ht : idx.1 / m % (T + 1) < T
        · simp only [ht, ↓reduceIte, ↓reduceDIte] at hnone ⊢
          rw [M.step0_none _ hnone]
        · simp only [ht, ↓reduceDIte]
      · simp only [hp, ↓reduceDIte]
    · simp only [hlt, ↓reduceIte]
  step1_none := by
    intro idx hnone
    dsimp only at hnone
    unfold ampStep
    by_cases hlt : idx.1 < 2 * (T + 1) * m
    · simp only [hlt, ↓reduceIte] at hnone ⊢
      by_cases hp : idx.1 / m / (T + 1) < 2
      · simp only [hp, ↓reduceDIte]
        by_cases ht : idx.1 / m % (T + 1) < T
        · simp only [ht, ↓reduceIte, ↓reduceDIte] at hnone ⊢
          rw [M.step1_none _ hnone]
        · simp only [ht, ↓reduceDIte]
      · simp only [hp, ↓reduceDIte]
    · simp only [hlt, ↓reduceIte]
  accept_absorbing0 := by intro b; simp [ampStep, ampAccIdx]
  accept_absorbing1 := by intro b; simp [ampStep, ampAccIdx]
  reject_absorbing0 := by intro b; simp [ampStep, ampRejIdx]
  reject_absorbing1 := by intro b; simp [ampStep, ampRejIdx]

private theorem ampIdx_coords {m T : ℕ} (hm : 0 < m) (p : Fin 2) (t : ℕ) (ht : t ≤ T) (s : Fin m) :
    (ampIdx m T p t ht s).1 < 2 * (T + 1) * m ∧
    (ampIdx m T p t ht s).1 / m = p.1 * (T + 1) + t ∧
    (ampIdx m T p t ht s).1 % m = s.1 ∧
    (p.1 * (T + 1) + t) / (T + 1) = p.1 ∧
    (p.1 * (T + 1) + t) % (T + 1) = t := by
  have hp : p.1 ≤ 1 := Nat.lt_succ_iff.mp p.2
  have h1 : (p.1 * (T + 1) + t) * m + s.1 < (p.1 * (T + 1) + t + 1) * m := by
    calc (p.1 * (T + 1) + t) * m + s.1 < (p.1 * (T + 1) + t) * m + m := Nat.add_lt_add_left s.2 _
      _ = (p.1 * (T + 1) + t + 1) * m := by ring
  have h2 : p.1 * (T + 1) + t + 1 ≤ 2 * (T + 1) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega
  have h3 : (p.1 * (T + 1) + t + 1) * m ≤ 2 * (T + 1) * m := Nat.mul_le_mul_right m h2
  refine ⟨by change (p.1 * (T + 1) + t) * m + s.1 < _; omega, ?_, ?_, ?_, ?_⟩
  · change ((p.1 * (T + 1) + t) * m + s.1) / m = p.1 * (T + 1) + t
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt s.2, Nat.add_zero]
  · change ((p.1 * (T + 1) + t) * m + s.1) % m = s.1
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]
  · rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos T), Nat.div_eq_of_lt (Nat.lt_succ_of_le ht),
      Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_le ht)]

private theorem ampStep_at_idx {n m : ℕ} (M : InputProbLogSpaceMachine n m) (hm : 0 < m)
    (T : ℕ) (stepFn : Fin m → Bool → Fin m) (p : Fin 2) (t : ℕ) (ht : t ≤ T) (s : Fin m)
    (b : Bool) :
    ampStep M hm T stepFn (ampIdx m T p t ht s) b =
      if hlt : t < T then
        ampIdx m T p (t + 1) (Nat.succ_le_of_lt hlt) (stepFn s b)
      else
        if s = M.accept then
          ampAccIdx m T
        else if p.1 = 0 then
          ampIdx m T 1 0 (Nat.zero_le T) M.start
        else
          ampRejIdx m T := by
  obtain ⟨hltM, hdivM, hmodM, hdivT, hmodT⟩ := ampIdx_coords hm p t ht s
  unfold ampStep
  simp only [hltM, ↓reduceIte, hdivM, hmodM, Fin.eta, hdivT, hmodT, p.2, ↓reduceDIte]

private theorem amp_readBit_at_idx {n m : ℕ} (M : InputProbLogSpaceMachine n m) (hm : 0 < m)
    (T : ℕ) (x : Fin n → Bool) (p : Fin 2) (t : ℕ) (ht : t < T) (s : Fin m) :
    (orAmplifyTwo M hm T).readBit x (ampIdx m T p t (le_of_lt ht) s) = M.readBit x s := by
  obtain ⟨hltM, hdivM, hmodM, _, hmodT⟩ := ampIdx_coords hm p t (le_of_lt ht) s
  simp only [InputProbLogSpaceMachine.readBit, orAmplifyTwo, hltM, ↓reduceIte, hdivM, hmodM,
    Fin.eta, hmodT, ht]

private theorem amp_phase1_acceptCount {n m : ℕ} (M : InputProbLogSpaceMachine n m) (hm : 0 < m)
    (T : ℕ) (x : Fin n → Bool) :
    ∀ (rem t : ℕ) (ht : t + rem = T) (s : Fin m),
      acceptCount ((orAmplifyTwo M hm T).instantiate x) (rem + 1)
        (ampIdx m T 1 t (by omega) s) = 2 * acceptCount (M.instantiate x) rem s
  | 0, t, ht, s => by
      have htEq : t = T := by omega
      cases htEq
      have h0 : ((orAmplifyTwo M hm T).instantiate x).next0 (ampIdx m T 1 T (le_refl T) s) =
          if s = M.accept then ampAccIdx m T else ampRejIdx m T := by
        change ampStep M hm T M.step0 (ampIdx m T 1 T (le_refl T) s) _ = _
        rw [ampStep_at_idx]; simp
      have h1 : ((orAmplifyTwo M hm T).instantiate x).next1 (ampIdx m T 1 T (le_refl T) s) =
          if s = M.accept then ampAccIdx m T else ampRejIdx m T := by
        change ampStep M hm T M.step1 (ampIdx m T 1 T (le_refl T) s) _ = _
        rw [ampStep_at_idx]; simp
      simp only [acceptCount, reachCount, h0, h1]
      by_cases hs : s = M.accept
      · simp [hs, InputProbLogSpaceMachine.instantiate, orAmplifyTwo]
      · have hne : ampRejIdx m T ≠ ampAccIdx m T := by
          intro h; have := congrArg Fin.val h; simp [ampAccIdx, ampRejIdx] at this
        simp [hs, InputProbLogSpaceMachine.instantiate, orAmplifyTwo, hne]
  | rem + 1, t, ht, s => by
      have hlt : t < T := by omega
      have h0 : ((orAmplifyTwo M hm T).instantiate x).next0 (ampIdx m T 1 t (by omega) s) =
          ampIdx m T 1 (t + 1) (by omega) ((M.instantiate x).next0 s) := by
        change ampStep M hm T M.step0 (ampIdx m T 1 t (by omega) s)
          ((orAmplifyTwo M hm T).readBit x (ampIdx m T 1 t (by omega) s)) = _
        rw [amp_readBit_at_idx M hm T x 1 t hlt s, ampStep_at_idx]
        simp [hlt, InputProbLogSpaceMachine.instantiate]
      have h1 : ((orAmplifyTwo M hm T).instantiate x).next1 (ampIdx m T 1 t (by omega) s) =
          ampIdx m T 1 (t + 1) (by omega) ((M.instantiate x).next1 s) := by
        change ampStep M hm T M.step1 (ampIdx m T 1 t (by omega) s)
          ((orAmplifyTwo M hm T).readBit x (ampIdx m T 1 t (by omega) s)) = _
        rw [amp_readBit_at_idx M hm T x 1 t hlt s, ampStep_at_idx]
        simp [hlt, InputProbLogSpaceMachine.instantiate]
      simp only [acceptCount, reachCount, h0, h1]
      change acceptCount ((orAmplifyTwo M hm T).instantiate x) (rem + 1)
          (ampIdx m T 1 (t + 1) (by omega) ((M.instantiate x).next0 s)) +
        acceptCount ((orAmplifyTwo M hm T).instantiate x) (rem + 1)
          (ampIdx m T 1 (t + 1) (by omega) ((M.instantiate x).next1 s)) =
        2 * (acceptCount (M.instantiate x) rem ((M.instantiate x).next0 s) +
          acceptCount (M.instantiate x) rem ((M.instantiate x).next1 s))
      rw [amp_phase1_acceptCount M hm T x rem (t + 1) (by omega),
        amp_phase1_acceptCount M hm T x rem (t + 1) (by omega)]
      ring

private theorem amp_phase0_acceptCount {n m : ℕ} (M : InputProbLogSpaceMachine n m) (hm : 0 < m)
    (T : ℕ) (x : Fin n → Bool) :
    ∀ (rem t : ℕ) (ht : t + rem = T) (s : Fin m),
      acceptCount ((orAmplifyTwo M hm T).instantiate x) (rem + 1 + (T + 1))
        (ampIdx m T 0 t (by omega) s) =
          acceptCount (M.instantiate x) rem s * 2 ^ (T + 2) +
            (2 ^ rem - acceptCount (M.instantiate x) rem s) *
              (4 * acceptCount (M.instantiate x) T M.start)
  | 0, t, ht, s => by
      have htEq : t = T := by omega
      cases htEq
      have h0 : ((orAmplifyTwo M hm T).instantiate x).next0 (ampIdx m T 0 T (le_refl T) s) =
          if s = M.accept then ampAccIdx m T else ampIdx m T 1 0 (Nat.zero_le T) M.start := by
        change ampStep M hm T M.step0 (ampIdx m T 0 T (le_refl T) s) _ = _
        rw [ampStep_at_idx]; simp
      have h1 : ((orAmplifyTwo M hm T).instantiate x).next1 (ampIdx m T 0 T (le_refl T) s) =
          if s = M.accept then ampAccIdx m T else ampIdx m T 1 0 (Nat.zero_le T) M.start := by
        change ampStep M hm T M.step1 (ampIdx m T 0 T (le_refl T) s) _ = _
        rw [ampStep_at_idx]; simp
      rw [show 0 + 1 + (T + 1) = (T + 1) + 1 by omega]
      simp only [acceptCount, reachCount, h0, h1]
      change acceptCount ((orAmplifyTwo M hm T).instantiate x) (T + 1)
          (if s = M.accept then ampAccIdx m T else ampIdx m T 1 0 (Nat.zero_le T) M.start) +
        acceptCount ((orAmplifyTwo M hm T).instantiate x) (T + 1)
          (if s = M.accept then ampAccIdx m T else ampIdx m T 1 0 (Nat.zero_le T) M.start) =
        (if s = M.accept then 1 else 0) * 2 ^ (T + 2) +
          (2 ^ 0 - (if s = M.accept then 1 else 0)) * (4 * acceptCount (M.instantiate x) T M.start)
      by_cases hs : s = M.accept
      · simp only [hs, ↓reduceIte]
        have ha : acceptCount ((orAmplifyTwo M hm T).instantiate x) (T + 1) (ampAccIdx m T) =
            2 ^ (T + 1) := acceptCount_accept ((orAmplifyTwo M hm T).instantiate x) (T + 1)
        rw [ha, show T + 2 = (T + 1) + 1 by omega, pow_succ]; ring
      · simp only [hs, ↓reduceIte]
        have hp1 := amp_phase1_acceptCount M hm T x T 0 (by omega) M.start
        rw [hp1]; ring
  | rem + 1, t, ht, s => by
      have hlt : t < T := by omega
      have h0 : ((orAmplifyTwo M hm T).instantiate x).next0 (ampIdx m T 0 t (by omega) s) =
          ampIdx m T 0 (t + 1) (by omega) ((M.instantiate x).next0 s) := by
        change ampStep M hm T M.step0 (ampIdx m T 0 t (by omega) s)
          ((orAmplifyTwo M hm T).readBit x (ampIdx m T 0 t (by omega) s)) = _
        rw [amp_readBit_at_idx M hm T x 0 t hlt s, ampStep_at_idx]
        simp [hlt, InputProbLogSpaceMachine.instantiate]
      have h1 : ((orAmplifyTwo M hm T).instantiate x).next1 (ampIdx m T 0 t (by omega) s) =
          ampIdx m T 0 (t + 1) (by omega) ((M.instantiate x).next1 s) := by
        change ampStep M hm T M.step1 (ampIdx m T 0 t (by omega) s)
          ((orAmplifyTwo M hm T).readBit x (ampIdx m T 0 t (by omega) s)) = _
        rw [amp_readBit_at_idx M hm T x 0 t hlt s, ampStep_at_idx]
        simp [hlt, InputProbLogSpaceMachine.instantiate]
      rw [show rem + 1 + 1 + (T + 1) = (rem + 1 + (T + 1)) + 1 by omega]
      simp only [acceptCount, reachCount, h0, h1]
      change acceptCount ((orAmplifyTwo M hm T).instantiate x) (rem + 1 + (T + 1))
          (ampIdx m T 0 (t + 1) (by omega) ((M.instantiate x).next0 s)) +
        acceptCount ((orAmplifyTwo M hm T).instantiate x) (rem + 1 + (T + 1))
          (ampIdx m T 0 (t + 1) (by omega) ((M.instantiate x).next1 s)) = _
      rw [amp_phase0_acceptCount M hm T x rem (t + 1) (by omega),
        amp_phase0_acceptCount M hm T x rem (t + 1) (by omega)]
      have hle0 := acceptCount_le_two_pow (M.instantiate x) rem ((M.instantiate x).next0 s)
      have hle1 := acceptCount_le_two_pow (M.instantiate x) rem ((M.instantiate x).next1 s)
      set a0 := acceptCount (M.instantiate x) rem ((M.instantiate x).next0 s)
      set a1 := acceptCount (M.instantiate x) rem ((M.instantiate x).next1 s)
      set c := 4 * acceptCount (M.instantiate x) T M.start
      have hsum : (2 ^ rem - a0) + (2 ^ rem - a1) = 2 ^ (rem + 1) - (a0 + a1) := by
        rw [pow_succ]; omega
      calc a0 * 2 ^ (T + 2) + (2 ^ rem - a0) * c + (a1 * 2 ^ (T + 2) + (2 ^ rem - a1) * c)
          = (a0 + a1) * 2 ^ (T + 2) + ((2 ^ rem - a0) + (2 ^ rem - a1)) * c := by ring
        _ = (a0 + a1) * 2 ^ (T + 2) + (2 ^ (rem + 1) - (a0 + a1)) * c := by rw [hsum]

/-- **Exact Two-Trial OR-Amplification Identity:**
`acceptProb (orAmplifyTwo M hm T) (2 * T + 2) = 2 * p - p ^ 2` where `p = acceptProb M T`. -/
theorem orAmplifyTwo_acceptProb {n m : ℕ} (M : InputProbLogSpaceMachine n m) (hm : 0 < m)
    (T : ℕ) (x : Fin n → Bool) :
    let p := acceptProb (M.instantiate x) T
    acceptProb ((orAmplifyTwo M hm T).instantiate x) (2 * T + 2) = 2 * p - p ^ 2 := by
  intro p
  unfold acceptProb acceptProbFrom at *
  have hcnt := amp_phase0_acceptCount M hm T x T 0 (by omega) M.start
  have hle := acceptCount_le_two_pow (M.instantiate x) T M.start
  rw [show 2 * T + 2 = T + 1 + (T + 1) by omega]
  change (acceptCount ((orAmplifyTwo M hm T).instantiate x) (T + 1 + (T + 1))
    (ampIdx m T 0 0 (Nat.zero_le T) M.start) : ℚ) / (2 : ℚ) ^ (T + 1 + (T + 1)) = _
  rw [hcnt]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
  dsimp only [p]
  unfold acceptProb acceptProbFrom
  simp only [InputProbLogSpaceMachine.instantiate]
  have h2T : (2 : ℚ) ^ T ≠ 0 := by positivity
  rw [show T + 1 + (T + 1) = T + T + 2 by omega, pow_add, pow_add, pow_add]
  field_simp [h2T]
  ring

/-! ## Section 5: Probabilistic Log-Space Classes (`InL`, `InRL`, `InBPL`, `InPL`) & Inclusion Chain -/

/-- A polynomial-state, polynomial-time family of read-only-input probabilistic log-space
machines indexed by input length `n`. -/
structure LogSpaceProbFamily where
  -- Number of configurations at input length `n`.
  numStates : ℕ → ℕ
  -- Positive state count at every input length.
  numStates_pos : ∀ n, 0 < numStates n
  -- Step horizon at input length `n`.
  timeBound : ℕ → ℕ
  -- Concrete read-only-input machine at input length `n`.
  machine : ∀ n, InputProbLogSpaceMachine n (numStates n)
  -- Polynomial upper bound on configuration count `numStates n ≤ poly(n)`.
  poly_states : ∃ c d : ℕ, ∀ n, numStates n ≤ c * (n + 1) ^ d
  -- Polynomial upper bound on step horizon `timeBound n ≤ poly(n)`.
  poly_time : ∃ c d : ℕ, ∀ n, timeBound n ≤ c * (n + 1) ^ d

/-- Deterministic log-space (`L`): decided with exact probability `1` vs `0` by a deterministic
`LogSpaceProbFamily`. -/
def InL (L : List Bool → Bool) : Prop :=
  ∃ F : LogSpaceProbFamily,
    (∀ n, (F.machine n).IsDeterministic) ∧
    ∀ x : List Bool,
      let p := acceptProb ((F.machine x.length).instantiate (wordToVec x)) (F.timeBound x.length)
      (L x = true → p = 1) ∧ (L x = false → p = 0)

/-- One-sided-error randomized log-space (`RL`): acceptance probability `≥ 1/2` on `yes`
instances and `0` on `no` instances. -/
def InRL (L : List Bool → Bool) : Prop :=
  ∃ F : LogSpaceProbFamily,
    ∀ x : List Bool,
      let p := acceptProb ((F.machine x.length).instantiate (wordToVec x)) (F.timeBound x.length)
      (L x = true → (1 : ℚ) / 2 ≤ p) ∧ (L x = false → p = 0)

/-- Bounded-error probabilistic log-space (`BPL`): acceptance probability `≥ 2/3` on `yes`
instances and `≤ 1/3` on `no` instances. -/
def InBPL (L : List Bool → Bool) : Prop :=
  ∃ F : LogSpaceProbFamily,
    ∀ x : List Bool,
      let p := acceptProb ((F.machine x.length).instantiate (wordToVec x)) (F.timeBound x.length)
      (L x = true → (2 : ℚ) / 3 ≤ p) ∧ (L x = false → p ≤ (1 : ℚ) / 3)

/-- Unbounded-error polynomial-time probabilistic log-space (`PL`, Gill 1977 / Jung 1981 /
Borodin–Cook–Pippenger 1983): strict threshold `> 1/2` on `yes` instances and `< 1/2` on `no`
instances. -/
def InPL (L : List Bool → Bool) : Prop :=
  ∃ F : LogSpaceProbFamily,
    ∀ x : List Bool,
      let p := acceptProb ((F.machine x.length).instantiate (wordToVec x)) (F.timeBound x.length)
      (L x = true → (1 : ℚ) / 2 < p) ∧ (L x = false → p < (1 : ℚ) / 2)

/-- `L ⊆ RL`: every deterministic log-space language lies in `RL`. -/
theorem inL_subset_inRL {L : List Bool → Bool} (hL : InL L) : InRL L := by
  obtain ⟨F, _, hF⟩ := hL
  refine ⟨F, fun x => ?_⟩
  obtain ⟨ht, hf⟩ := hF x
  exact ⟨fun hx => by rw [ht hx]; norm_num, hf⟩

/-- `RL ⊆ BPL`: two-trial sequential OR-amplification boosts error from `1/2` to `1/4 ≤ 1/3`
while preserving polynomial state count and polynomial time. -/
theorem inRL_subset_inBPL {L : List Bool → Bool} (hRL : InRL L) : InBPL L := by
  obtain ⟨F, hF⟩ := hRL
  obtain ⟨cs, ds, hcs⟩ := F.poly_states
  obtain ⟨ct, dt, hct⟩ := F.poly_time
  let F' : LogSpaceProbFamily := {
    numStates := fun n => 2 * (F.timeBound n + 1) * F.numStates n + 2
    numStates_pos := fun n => by omega
    timeBound := fun n => 2 * F.timeBound n + 2
    machine := fun n => orAmplifyTwo (F.machine n) (F.numStates_pos n) (F.timeBound n)
    poly_states := by
      refine ⟨2 * (ct + 1) * cs + 2, dt + ds, fun n => ?_⟩
      have h1 : F.timeBound n + 1 ≤ (ct + 1) * (n + 1) ^ dt := by
        have hp : 1 ≤ (n + 1) ^ dt := Nat.one_le_pow _ _ (Nat.succ_pos n)
        have := hct n
        calc F.timeBound n + 1 ≤ ct * (n + 1) ^ dt + (n + 1) ^ dt := by omega
          _ = (ct + 1) * (n + 1) ^ dt := by ring
      have h2 := hcs n
      have hpow : 1 ≤ (n + 1) ^ (dt + ds) := Nat.one_le_pow _ _ (Nat.succ_pos n)
      calc 2 * (F.timeBound n + 1) * F.numStates n + 2
          ≤ 2 * ((ct + 1) * (n + 1) ^ dt) * (cs * (n + 1) ^ ds) + 2 * (n + 1) ^ (dt + ds) := by
            have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
            omega
        _ = (2 * (ct + 1) * cs + 2) * (n + 1) ^ (dt + ds) := by rw [pow_add]; ring
    poly_time := by
      refine ⟨2 * ct + 2, dt, fun n => ?_⟩
      have hp : 1 ≤ (n + 1) ^ dt := Nat.one_le_pow _ _ (Nat.succ_pos n)
      have := hct n
      calc 2 * F.timeBound n + 2 ≤ 2 * (ct * (n + 1) ^ dt) + 2 * (n + 1) ^ dt := by omega
        _ = (2 * ct + 2) * (n + 1) ^ dt := by ring
  }
  refine ⟨F', fun x => ?_⟩
  obtain ⟨ht, hf⟩ := hF x
  have hamp := orAmplifyTwo_acceptProb (F.machine x.length) (F.numStates_pos x.length)
    (F.timeBound x.length) (wordToVec x)
  set p := acceptProb ((F.machine x.length).instantiate (wordToVec x)) (F.timeBound x.length)
  have hp_le : p ≤ 1 := acceptProbFrom_le_one _ _ _
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · change (2 : ℚ) / 3 ≤ acceptProb ((orAmplifyTwo _ _ _).instantiate _) _
    rw [hamp]
    have hp : (1 : ℚ) / 2 ≤ p := ht hx
    nlinarith
  · change acceptProb ((orAmplifyTwo _ _ _).instantiate _) _ ≤ (1 : ℚ) / 3
    rw [hamp, hf hx]
    norm_num

/-- `BPL ⊆ PL`: strict separation `2/3 > 1/2 > 1/3` embeds `BPL` directly into `PL`. -/
theorem inBPL_subset_inPL {L : List Bool → Bool} (hBPL : InBPL L) : InPL L := by
  obtain ⟨F, hF⟩ := hBPL
  refine ⟨F, fun x => ?_⟩
  obtain ⟨ht, hf⟩ := hF x
  exact ⟨fun hx => by linarith [ht hx], fun hx => by linarith [hf hx]⟩

/-- **Unconditional Log-Space Probabilistic Hierarchy (`InL ⊆ InRL ⊆ InBPL ⊆ InPL`).** -/
theorem logspace_prob_inclusion_chain (L : List Bool → Bool) :
    (InL L → InRL L) ∧ (InRL L → InBPL L) ∧ (InBPL L → InPL L) :=
  ⟨inL_subset_inRL, inRL_subset_inBPL, inBPL_subset_inPL⟩

end PNP.BCP83MarkovLogSpaceCore
