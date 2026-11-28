import Foundation.Vorspiel.Computability.Primrec
import Mathlib.Tactic.Ring

/-! An executable square-shell inverse of the existing `Nat.pair` numbering.
The loop uses comparison, successor and zeroing, rather than square root.
These are numerical correctness and work-space bounds; no physical machine
runtime or tape-layout implementation is asserted here. -/
namespace PNP.SquareShell

/-- The next point in the square-shell order used by `Nat.pair`. -/
def nextPair (p : Nat × Nat) : Nat × Nat :=
  if p.1 + 1 < p.2 then (p.1 + 1, p.2)
  else if p.1 < p.2 then (p.2, 0)
  else if p.2 < p.1 then (p.1, p.2 + 1)
  else (0, p.2 + 1)

/-- Every branch advances the *actual pinned pairing* by exactly one. -/
theorem pair_nextPair (a b : Nat) :
    Nat.pair (nextPair (a,b)).1 (nextPair (a,b)).2 = Nat.pair a b + 1 := by
  by_cases h₁ : a + 1 < b
  · have h : a < b := by omega
    simp [nextPair, h₁, Nat.pair, h, Nat.add_assoc]
  · by_cases h₂ : a < b
    · have hb : b = a + 1 := by omega
      subst b
      simp [nextPair, Nat.pair]
      ring
    · by_cases h₃ : b < a
      · have h : ¬a < b + 1 := by omega
        simp [nextPair, h₁, h₂, h₃, Nat.pair, h]
        ring
      · have hb : b = a := by omega
        subst b
        simp [nextPair, Nat.pair]
        ring

/-- Apply exactly `n` square-shell successors, starting at the origin. -/
def walk : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 => nextPair (walk n)

@[simp] theorem walk_zero : walk 0 = (0,0) := rfl
@[simp] theorem walk_succ (n : Nat) : walk (n+1) = nextPair (walk n) := rfl

@[simp] theorem pair_walk (n : Nat) : Nat.pair (walk n).1 (walk n).2 = n := by
  induction n with
  | zero => simp [Nat.pair]
  | succ n ih =>
    rw [walk_succ]
    simpa only [Prod.mk.eta, ih] using pair_nextPair (walk n).1 (walk n).2

/-- The iterative algorithm agrees with `Nat.unpair` on every natural input. -/
theorem walk_eq_unpair (n : Nat) : walk n = Nat.unpair n := by
  calc
    walk n = Nat.unpair (Nat.pair (walk n).1 (walk n).2) :=
      (Nat.unpair_pair (walk n).1 (walk n).2).symm
    _ = Nat.unpair n := congrArg Nat.unpair (pair_walk n)

/-- The inverse also recovers arbitrary coordinates, without a square root
appearing in the implementation of `walk`. -/
@[simp] theorem walk_pair (a b : Nat) : walk (Nat.pair a b) = (a,b) := by
  rw [walk_eq_unpair, Nat.unpair_pair]

/-- Starting from any shell point, `k` iterations add `k` to its pair number. -/
theorem pair_iterate (p : Nat × Nat) (k : Nat) :
    Nat.pair (nextPair^[k] p).1 (nextPair^[k] p).2 = Nat.pair p.1 p.2 + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := pair_nextPair (nextPair^[k] p).1 (nextPair^[k] p).2
    simpa only [Prod.mk.eta, ih, Nat.add_assoc] using h

theorem walk_eq_iterate (n : Nat) : walk n = nextPair^[n] (0,0) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [walk_succ, Function.iterate_succ_apply', ih]

/-- Both counters together are at most the number of completed iterations. -/
theorem coordinate_sum_le (n : Nat) : (walk n).1 + (walk n).2 ≤ n := by
  simpa only [pair_walk] using Nat.add_le_pair (walk n).1 (walk n).2

theorem first_le (n : Nat) : (walk n).1 ≤ n := by
  have h := coordinate_sum_le n
  omega

theorem second_le (n : Nat) : (walk n).2 ≤ n := by
  have h := coordinate_sum_le n
  omega

/-- Every loop boundary up to `n` stays within the unary workspace bound `n`.
The temporarily incremented counters require only the extra cell `n+1`. -/
theorem intermediate_bounds {i n : Nat} (h : i ≤ n) :
    (walk i).1 ≤ n ∧ (walk i).2 ≤ n ∧
    (walk i).1 + 1 ≤ n + 1 ∧ (walk i).2 + 1 ≤ n + 1 := by
  have ha := first_le i
  have hb := second_le i
  omega

/-- A more precise numerical radius bound for the current square shell. -/
theorem shell_bounds (n : Nat) :
    (max (walk n).1 (walk n).2)^2 ≤ n ∧
    n < (max (walk n).1 (walk n).2+1)^2 := by
  constructor
  · have h := Nat.max_sq_add_min_le_pair (walk n).1 (walk n).2
    rw [pair_walk] at h
    omega
  · simpa only [pair_walk] using Nat.pair_lt_max_add_one_sq (walk n).1 (walk n).2

/-- Iteration from a nonzero seed remains bounded by its initial pair code
plus the number of iterations. -/
theorem iterate_coordinate_bounds (p : Nat × Nat) (k : Nat) :
    (nextPair^[k] p).1 ≤ Nat.pair p.1 p.2 + k ∧
    (nextPair^[k] p).2 ≤ Nat.pair p.1 p.2 + k := by
  constructor
  · simpa only [pair_iterate] using Nat.left_le_pair (nextPair^[k] p).1 (nextPair^[k] p).2
  · simpa only [pair_iterate] using Nat.right_le_pair (nextPair^[k] p).1 (nextPair^[k] p).2

@[primrec] theorem nextPair_primrec : Primrec nextPair := by
  unfold nextPair
  repeat' first | apply Primrec.ite | primrec

/-- Primitive recursiveness follows from the explicit bounded iteration. -/
@[primrec] theorem walk_primrec : Primrec walk := by
  have h : Primrec (fun n : Nat => nextPair^[n] (0,0)) := by
    apply Primrec.nat_iterate <;> primrec
  exact h.of_eq fun n => (walk_eq_iterate n).symm

end PNP.SquareShell
