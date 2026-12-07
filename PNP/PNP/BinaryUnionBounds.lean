import PNP.ExternalInitializerBounds

/-!
# Clock and arithmetic ledger bounds for the fixed-table union

This module records elementary exponential inequalities used to size the shared
clock `2^(5*n + 19)` in `PNP.BinaryUnionDecider`, together with `circuit_ledger`,
an arithmetic upper bound on a proposed product of polynomial, exponential, and
quadratic-guard factors.

`circuit_ledger` bounds only the numerical expression itself; it does not build
or assume a physical circuit evaluator.
-/
namespace PNP.BinaryUnionBounds
set_option maxHeartbeats 1000000

/-- Elementary exponential domination `n + 1 ≤ 2^n` for every natural number `n`. -/
theorem linear_le_power (n : Nat) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have hp := Nat.two_pow_pos n
    omega

/-- Adding the single prefix-dispatch transition to the baseline clock
`2^(5*n + 18)` fits inside `2^(5*n + 19)`. -/
theorem baseline_clock (n : Nat) : 1+2^(5*n+18)≤2^(5*n+19) := by
  have hp := Nat.two_pow_pos (5*n+18)
  calc
    _ ≤2^(5*n+18)*2 := by omega
    _ =2^(5*n+19) := (Nat.pow_succ 2 (5*n+18)).symm

/-- Adding the single prefix-dispatch transition to the finite-table clock
`n + 1` also fits inside the shared union clock `2^(5*n + 19)`. -/
theorem table_clock (n : Nat) : 1+(n+1)≤2^(5*n+19) := by
  have hl := linear_le_power (n+1)
  have hp : 2^(n+1)≤2^(5*n+19) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Purely arithmetic ledger bound: a leading constant `A ≤ 2^K`, a polynomial
factor `(n + 1)^(d + 1)`, `2^n` assignments, and a quadratic guard factor
`(2^(5*n + 19) + 1)^2` multiply to at most `2^((d + 12)*n + K + 40)`. No
physical evaluator is assumed or constructed here. -/
theorem circuit_ledger (A d K n : Nat) (hA : A≤2^K) :
    A*(n+1)^(d+1)*2^n*(2^(5*n+19)+1)^2≤2^((d+12)*n+K+40) := by
  have hg : 2^(5*n+19)+1≤2^(5*n+20) := by
    have hp := Nat.two_pow_pos (5*n+19)
    calc
      _ ≤2^(5*n+19)*2 := by omega
      _ =2^(5*n+20) := (Nat.pow_succ 2 (5*n+19)).symm
  have hp := Nat.pow_le_pow_left (linear_le_power n) (d+1)
  have hh := Nat.pow_le_pow_left hg 2
  calc
    _ ≤2^K*(2^n)^(d+1)*2^n*(2^(5*n+20))^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hA hp)) hh
    _ =2^((d+12)*n+K+40) := by
      rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
      congr 1
      ring

end PNP.BinaryUnionBounds
