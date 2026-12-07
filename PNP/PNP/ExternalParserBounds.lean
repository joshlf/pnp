import PNP.ExternalInitializerBounds

/-!
Arithmetic upper bounds for the external parser's malformed-input rejection
branches. These inequalities become physical runtime bounds only when paired
with the concrete malformed-input execution traces.
-/
namespace PNP.ExternalParserBounds

/-- Quadratic bound covering rejection of a word whose data body has length
`h < n` (underlength data after two valid unary headers `e` and `n`). -/
theorem underlength (e n h : Nat) :
    e+3*n+h*h+2*n*h+16*h+19≤256*(e+n+h+4)^2 := by
  nlinarith [Nat.zero_le (e*e),Nat.zero_le (n*n),Nat.zero_le (h*h),
    Nat.zero_le (e*n),Nat.zero_le (e*h),Nat.zero_le (n*h)]

/-- Quadratic bound covering rejection of a word whose trailing unary fuel
field lacks a terminating `false` bit. -/
theorem suffix_unterminated (e n h : Nat) :
    3*n*n+13*n+e+6*h+18≤256*(e+n+h+4)^2 := by
  nlinarith [Nat.zero_le (e*e),Nat.zero_le (n*n),Nat.zero_le (h*h),
    Nat.zero_le (e*n),Nat.zero_le (e*h),Nat.zero_le (n*h)]

/-- Quadratic bound covering rejection of a word with extra trailing bits after
a terminated unary fuel field of length `s ≤ h`. -/
theorem suffix_trailing (e n h s : Nat) (hs : s≤h) :
    3*n*n+14*n+e+5*h+s+19≤256*(e+n+h+4)^2 := by
  nlinarith [Nat.zero_le (e*e),Nat.zero_le (n*n),Nat.zero_le (h*h),
    Nat.zero_le (e*n),Nat.zero_le (e*h),Nat.zero_le (n*h)]

end PNP.ExternalParserBounds
