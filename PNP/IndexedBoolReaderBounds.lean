import PNP.IndexedBoolReaderCandidate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds count physical unary-index length. Preparing that field or moving to
its anchor is not charged by these formulas. -/
namespace PNP.IndexedBoolReaderBounds
open PNP.IndexedBoolReaderCandidate

/-- The exact phase counts sum to the proposed runtime. -/
theorem phase_sum (i k : Nat) :
    (1+2*i*k+k*k+12*k)+(i+k+3)+(k*(2*i+10)+i+3)=
      4*i*k+k*k+23*k+2*i+7 := by ring

/-- Upper-bounds the exact reader step count `cost i n` by the quadratic polynomial `5 * i ^ 2 + 25 * i + 7`. -/
theorem quadratic (i n : Nat) : cost i n≤5*i^2+25*i+7 := by
  have hk : min i n≤i := Nat.min_le_left _ _
  have h₁ := Nat.mul_le_mul_left (4*i) hk
  have h₂ := Nat.mul_self_le_mul_self hk
  have h₃ := Nat.mul_le_mul_left 23 hk
  unfold cost
  nlinarith

/-- Proves `IntendedBound`, showing `cost i xs.length` satisfies the caller's target quadratic complexity bound for all `i` and `xs`. -/
theorem intended_bound : IntendedBound := by
  intro i xs
  have h := quadratic i xs.length
  nlinarith

end PNP.IndexedBoolReaderBounds
