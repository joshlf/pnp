import PNP.FiniteDiagonal
import Mathlib.Tactic.Linarith

/-!
Elementary natural-number exponential domination with an explicit closed-form
witness `witness c k N = 2 ^ (2 * (c + k + N + 2))`, plus its specialization to
`FiniteDiagonal` channel encodings.

These are external Lean theorems on `Nat`. No internal PA proof, machine
enumeration, or simulation-cost theorem is asserted here.
-/

namespace PNP.ExponentialDomination

/-- Elementary square bound `m ^ 2 ≤ 2 ^ m` starting at its sharp positive
threshold `m = 4`. -/
theorem square_le_two_pow (m : Nat) (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      calc
        (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by rw [pow_succ]; omega

/-- Intermediate exponent `m = 2 * (c + k + N + 2)` chosen so that `m ≥ 4`,
`m ≥ N`, and `c + (m + 1) * k < m ^ 2`. -/
def exponent (c k N : Nat) : Nat := 2 * (c + k + N + 2)

/-- Explicit domination witness `2 ^ exponent c k N` exceeding both `N` and the
crossover where `c * (n + 1) ^ k < 2 ^ n`. -/
def witness (c k N : Nat) : Nat := 2 ^ exponent c k N

/-- The explicit witness `witness c k N` satisfies `N ≤ witness c k N` and
`c * (witness c k N + 1) ^ k < 2 ^ witness c k N` for every coefficient `c`,
degree `k`, and lower bound `N` (including zero coefficients and degrees). -/
theorem explicit_domination (c k N : Nat) :
    N ≤ witness c k N ∧ c * (witness c k N + 1) ^ k < 2 ^ witness c k N := by
  let m := exponent c k N
  have hm : 4 ≤ m := by dsimp [m, exponent]; omega
  have hc : 2 * c + 4 ≤ m := by dsimp [m, exponent]; omega
  have hk : 2 * k + 4 ≤ m := by dsimp [m, exponent]; omega
  have hN : N ≤ m := by dsimp [m, exponent]; omega
  have hpoly : c + (m + 1) * k < m ^ 2 := by
    have hmul := Nat.mul_le_mul_right (m + 1) hk
    nlinarith
  have hsmall : c + (m + 1) * k < 2 ^ m :=
    lt_of_lt_of_le hpoly (square_le_two_pow m hm)
  have hn : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by
    rw [pow_succ]
    have hp := Nat.two_pow_pos m
    omega
  change N ≤ 2 ^ m ∧ c * (2 ^ m + 1) ^ k < 2 ^ (2 ^ m)
  constructor
  · exact hN.trans (show m ≤ 2 ^ m from Nat.le_of_lt Nat.lt_two_pow_self)
  · calc
      c * (2 ^ m + 1) ^ k ≤ 2 ^ c * (2 ^ (m + 1)) ^ k :=
        Nat.mul_le_mul (show c ≤ 2 ^ c from Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hn k)
      _ = 2 ^ (c + (m + 1) * k) := by rw [← pow_mul, ← pow_add]
      _ < 2 ^ (2 ^ m) := Nat.pow_lt_pow_right (by decide) hsmall

/-- Existential form of arbitrarily late exponential domination on `Nat`. -/
theorem exists_domination (c k N : Nat) :
    ∃ n, N ≤ n ∧ c * (n + 1) ^ k < 2 ^ n :=
  ⟨witness c k N, explicit_domination c k N⟩

/-- Exact bit-length `e + n + 1` of the concrete binary pair encoding
`FiniteDiagonal.encode (e, n)`. -/
theorem channel_length (e n : Nat) :
    (FiniteDiagonal.encode (e, n)).length = e + n + 1 := by
  simp [FiniteDiagonal.encode, Nat.add_assoc]

/-- On any channel `e < p`, every sufficiently late index `p ≤ n` has binary
encoding length at most `2 * n + 1`. -/
theorem channel_length_le {e p n : Nat} (he : e < p) (hn : p ≤ n) :
    (FiniteDiagonal.encode (e, n)).length ≤ 2 * n + 1 := by
  rw [channel_length]
  omega

/-- Explicit domination for a polynomial measured in the binary input length
`(FiniteDiagonal.encode (e, n)).length`, absorbing the linear length factor
into coefficient `c * 2 ^ k`. -/
theorem explicit_channel_domination (c k p e : Nat) (he : e < p) :
    p ≤ witness (c * 2 ^ k) k p ∧
      c * (FiniteDiagonal.encode (e, witness (c * 2 ^ k) k p)).length ^ k <
        2 ^ witness (c * 2 ^ k) k p := by
  obtain ⟨hn, hdom⟩ := explicit_domination (c * 2 ^ k) k p
  refine ⟨hn, lt_of_le_of_lt ?_ hdom⟩
  have hlen : (FiniteDiagonal.encode (e, witness (c * 2 ^ k) k p)).length ≤
      2 * (witness (c * 2 ^ k) k p + 1) := by
    have := channel_length_le he hn
    omega
  calc
    c * (FiniteDiagonal.encode (e, witness (c * 2 ^ k) k p)).length ^ k ≤
        c * (2 * (witness (c * 2 ^ k) k p + 1)) ^ k :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen k)
    _ = (c * 2 ^ k) * (witness (c * 2 ^ k) k p + 1) ^ k := by
      rw [mul_pow, Nat.mul_assoc]

/-- Any function `time : Nat → Nat` bounded polynomially in channel input
length falls below `2 ^ n` at some `n ≥ p`. This is purely arithmetic and does
not identify `time` with a machine interpreter's step count. -/
theorem numeric_runtime_fast (time : Nat → Nat) (c k p e : Nat) (he : e < p)
    (hbound : ∀ n, p ≤ n → time n ≤ c * (FiniteDiagonal.encode (e, n)).length ^ k) :
    ∃ n, p ≤ n ∧ time n < 2 ^ n := by
  obtain ⟨hn, hdom⟩ := explicit_channel_domination c k p e he
  exact ⟨witness (c * 2 ^ k) k p, hn, (hbound _ hn).trans_lt hdom⟩

/-- Connects `numeric_runtime_fast` to `FiniteDiagonal.defeats_fast_channel`.
The clock-simulation contract `hclock` is explicit: runs with `time n < 2 ^ n`
must produce `some b` in `run e n`; instantiating it with a machine interpreter
remains separate. -/
theorem defeats_polynomial_channel (run : FiniteDiagonal.Runs) (time : Nat → Nat)
    (c k p e : Nat) (he : e < p)
    (hbound : ∀ n, p ≤ n → time n ≤ c * (FiniteDiagonal.encode (e, n)).length ^ k)
    (hclock : ∀ n, time n < 2 ^ n → (run e n).isSome = true) :
    ∃ n b, p ≤ n ∧ run e n = some b ∧ FiniteDiagonal.member run p (e, n) ≠ b := by
  obtain ⟨n, hn, hfast⟩ := numeric_runtime_fast time c k p e he hbound
  exact FiniteDiagonal.defeats_fast_channel run p e he ⟨n, hn, hclock n hfast⟩

end PNP.ExponentialDomination
