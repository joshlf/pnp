import PNP.ExternalInitializerBounds

/-! Explicit arithmetic ledgers for the fixed-table union and the future
counted circuit evaluator. The latter theorem is only a bound on a ledger. -/
namespace PNP.BinaryUnionBounds
set_option maxHeartbeats 1000000

theorem linear_le_power (n : Nat) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have hp := Nat.two_pow_pos n
    omega

theorem baseline_clock (n : Nat) : 1+2^(5*n+18)≤2^(5*n+19) := by
  have hp := Nat.two_pow_pos (5*n+18)
  calc
    _ ≤2^(5*n+18)*2 := by omega
    _ =2^(5*n+19) := (Nat.pow_succ 2 (5*n+18)).symm

theorem table_clock (n : Nat) : 1+(n+1)≤2^(5*n+19) := by
  have hl := linear_le_power (n+1)
  have hp : 2^(n+1)≤2^(5*n+19) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- A polynomial factor, all assignments, and quadratic guard preparation
fit the proposed linear exponent. No physical evaluator is assumed or built. -/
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
