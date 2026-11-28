import Foundation.Vorspiel.Computability.Primrec
import Mathlib.Tactic.Ring

/-!
# Iterative Square-Shell Inverse of `Nat.pair`

Defines an executable, primitive-recursive inverse (`walk`) to Mathlib's
`Nat.pair` pairing function by iterating the elementary coordinate successor
`nextPair`, using only comparison, successor, and zeroing rather than integer
square root.

## Scope and modeling boundaries
- Proves exact agreement with `Nat.unpair` (`walk_eq_unpair`), coordinate and
  shell-radius workspace bounds (`coordinate_sum_le`, `intermediate_bounds`,
  `shell_bounds`), and primitive recursiveness (`walk_primrec`).
- These are numerical correctness and workspace bounds; the physical unary
  Turing-machine implementation of this loop lives in `PNP.BinarySquareShell`
  and `PNP.BinaryUnaryUnpair`.
-/
namespace PNP.SquareShell

/-- Single successor step along the square-shell enumeration order of
`Nat.pair`. -/
def nextPair (p : Nat × Nat) : Nat × Nat :=
  if p.1 + 1 < p.2 then (p.1 + 1, p.2)
  else if p.1 < p.2 then (p.2, 0)
  else if p.2 < p.1 then (p.1, p.2 + 1)
  else (0, p.2 + 1)

/-- Every branch of `nextPair` increments `Nat.pair a b` by exactly `1`. -/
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

/-- Applies `nextPair` exactly `n` times starting from `(0, 0)`. -/
def walk : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 => nextPair (walk n)

/-- Base case `walk 0 = (0, 0)`. -/
@[simp] theorem walk_zero : walk 0 = (0,0) := rfl
/-- Recursive unfolding `walk (n + 1) = nextPair (walk n)`. -/
@[simp] theorem walk_succ (n : Nat) : walk (n+1) = nextPair (walk n) := rfl

/-- Pairing the coordinates of `walk n` recovers `n` identically. -/
@[simp] theorem pair_walk (n : Nat) : Nat.pair (walk n).1 (walk n).2 = n := by
  induction n with
  | zero => simp [Nat.pair]
  | succ n ih =>
    rw [walk_succ]
    simpa only [Prod.mk.eta, ih] using pair_nextPair (walk n).1 (walk n).2

/-- `walk n` equals `Nat.unpair n` on every natural number `n`. -/
theorem walk_eq_unpair (n : Nat) : walk n = Nat.unpair n := by
  calc
    walk n = Nat.unpair (Nat.pair (walk n).1 (walk n).2) :=
      (Nat.unpair_pair (walk n).1 (walk n).2).symm
    _ = Nat.unpair n := congrArg Nat.unpair (pair_walk n)

/-- `walk (Nat.pair a b)` recovers `(a, b)` without invoking `Nat.sqrt`. -/
@[simp] theorem walk_pair (a b : Nat) : walk (Nat.pair a b) = (a,b) := by
  rw [walk_eq_unpair, Nat.unpair_pair]

/-- Iterating `nextPair` `k` times from an arbitrary seed `p` adds `k` to its
pair code `Nat.pair p.1 p.2`. -/
theorem pair_iterate (p : Nat × Nat) (k : Nat) :
    Nat.pair (nextPair^[k] p).1 (nextPair^[k] p).2 = Nat.pair p.1 p.2 + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := pair_nextPair (nextPair^[k] p).1 (nextPair^[k] p).2
    simpa only [Prod.mk.eta, ih, Nat.add_assoc] using h

/-- Expresses `walk n` as explicit `n`-fold function iteration `nextPair^[n] (0, 0)`. -/
theorem walk_eq_iterate (n : Nat) : walk n = nextPair^[n] (0,0) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [walk_succ, Function.iterate_succ_apply', ih]

/-- The sum of both coordinates `(walk n).1 + (walk n).2` never exceeds `n`. -/
theorem coordinate_sum_le (n : Nat) : (walk n).1 + (walk n).2 ≤ n := by
  simpa only [pair_walk] using Nat.add_le_pair (walk n).1 (walk n).2

/-- The first coordinate `(walk n).1` never exceeds `n`. -/
theorem first_le (n : Nat) : (walk n).1 ≤ n := by
  have h := coordinate_sum_le n
  omega

/-- The second coordinate `(walk n).2` never exceeds `n`. -/
theorem second_le (n : Nat) : (walk n).2 ≤ n := by
  have h := coordinate_sum_le n
  omega

/-- Workspace bound for every intermediate iteration `i ≤ n`: both coordinates
stay `≤ n`, and temporary increments fit inside `n + 1`. -/
theorem intermediate_bounds {i n : Nat} (h : i ≤ n) :
    (walk i).1 ≤ n ∧ (walk i).2 ≤ n ∧
    (walk i).1 + 1 ≤ n + 1 ∧ (walk i).2 + 1 ≤ n + 1 := by
  have ha := first_le i
  have hb := second_le i
  omega

/-- Exact square-shell radius bracket: `(max a b)^2 ≤ n < (max a b + 1)^2`
where `(a, b) = walk n`. -/
theorem shell_bounds (n : Nat) :
    (max (walk n).1 (walk n).2)^2 ≤ n ∧
    n < (max (walk n).1 (walk n).2+1)^2 := by
  constructor
  · have h := Nat.max_sq_add_min_le_pair (walk n).1 (walk n).2
    rw [pair_walk] at h
    omega
  · simpa only [pair_walk] using Nat.pair_lt_max_add_one_sq (walk n).1 (walk n).2

/-- Coordinate bounds when iterating `nextPair` `k` times from an arbitrary
seed `p`: both coordinates remain `≤ Nat.pair p.1 p.2 + k`. -/
theorem iterate_coordinate_bounds (p : Nat × Nat) (k : Nat) :
    (nextPair^[k] p).1 ≤ Nat.pair p.1 p.2 + k ∧
    (nextPair^[k] p).2 ≤ Nat.pair p.1 p.2 + k := by
  constructor
  · simpa only [pair_iterate] using Nat.left_le_pair (nextPair^[k] p).1 (nextPair^[k] p).2
  · simpa only [pair_iterate] using Nat.right_le_pair (nextPair^[k] p).1 (nextPair^[k] p).2

/-- `nextPair` is primitive recursive. -/
@[primrec] theorem nextPair_primrec : Primrec nextPair := by
  unfold nextPair
  repeat' first | apply Primrec.ite | primrec

/-- `walk` is primitive recursive, via its explicit bounded iteration form. -/
@[primrec] theorem walk_primrec : Primrec walk := by
  have h : Primrec (fun n : Nat => nextPair^[n] (0,0)) := by
    apply Primrec.nat_iterate <;> primrec
  exact h.of_eq fun n => (walk_eq_iterate n).symm

end PNP.SquareShell
