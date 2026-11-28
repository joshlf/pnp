import PNP.ExternalInitializerCandidate
import Mathlib.Tactic.GCongr

/-!
Arithmetic cost and clock bounds for the external initializer candidate
(`ExternalInitializerCandidate`).

This module bounds `validCost` quadratically in the encoded input length and
shows that the combined initialization, prepared-simulation, and final-write
ledger fits inside `2 ^ (5 * m + 18)`. These are arithmetic bounds only;
machine-runtime claims depend on the separate initialization and composition
execution proofs.
-/
namespace PNP.ExternalInitializerBounds
open PNP.BinaryMachine PNP.ExternalInitializerCandidate
set_option maxHeartbeats 3000000

/-- Quadratic upper bound `32 * (e + 2 * n + s + 5) ^ 2` on the exact
successful-initialization step specification `validCost e n s`. -/
theorem valid_cost_bound (e n s : Nat) : validCost e n s≤32*(e+2*n+s+5)^2 := by
  unfold validCost
  split_ifs <;> nlinarith [Nat.zero_le (e*e),Nat.zero_le (e*n),Nat.zero_le (e*s),
    Nat.zero_le (n*n),Nat.zero_le (n*s),Nat.zero_le (s*s)]

/-- Express `valid_cost_bound` in terms of the encoded input word length
`(BoundedAcceptance.encode e x s).length`. -/
theorem valid_encoded_bound (e : Nat) (x : Word) (s : Nat) :
    validCost e x.length s≤32*((PNP.BoundedAcceptance.encode e x s).length+1)^2 := by
  rw [PNP.BoundedAcceptance.encode_length]
  simpa only [Nat.add_assoc] using valid_cost_bound e x.length s

/-- Any input word `y` parsing to `(e, x, s)` satisfies
`validCost e x.length s ≤ 32 * (y.length + 1) ^ 2`. -/
theorem valid_parsed_bound (y : Word) (e : Nat) (x : Word) (s : Nat)
    (h : PNP.BoundedAcceptance.parse y=some (e,x,s)) :
    validCost e x.length s≤32*(y.length+1)^2 := by
  rw [PNP.BoundedAcceptance.parse_sound y e x s h]
  exact valid_encoded_bound e x s

/-- Elementary exponential lower bound `m + 2 ≤ 2 ^ m` for `m ≥ 2`. -/
theorem plus_two_le_pow (m : Nat) (hm : 2≤m) : m+2≤2^m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2+(k+1)=2+k+1 by omega,Nat.pow_succ]
    omega

/-- Combined arithmetic ledger summing initialization (`256 * (m + 1) ^ 2`),
entry transfer (`+ 1`), prepared simulation for `2 ^ s` steps, and the final
Boolean write (`+ 1`). -/
def clock (e s m : Nat) :=
  256*(m+1)^2+1+(2^s+1)*(256*(2*e+4)^4+35*e+9*s+96)+1

/-- Exponential upper bound `clock e s m ≤ 2 ^ (5 * m + 18)` for `e ≤ m`,
`s ≤ m`, and `2 ≤ m`. -/
theorem clock_bound_large (e s m : Nat) (he : e≤m) (hs : s≤m) (hm : 2≤m) :
    clock e s m≤2^(5*m+18) := by
  let p := 2^m
  have hp : m+2≤p := plus_two_le_pow m hm
  have hpos : 0<p := Nat.two_pow_pos m
  have he' : 2*e+4≤2*p := by omega
  have hpow : (2*e+4)^4≤(2*p)^4 := Nat.pow_le_pow_left he' 4
  have hp1 : 1≤p^4 := Nat.one_le_pow _ _ (by omega)
  have hp4 : p≤p^4 := by
    calc p = p^1 := by simp
         _ ≤p^4 := Nat.pow_le_pow_right hpos (by decide)
  have hk : 256*(2*e+4)^4+35*e+9*s+96≤8192*p^4 := by
    nlinarith
  have hsp : 2^s≤p := Nat.pow_le_pow_right (by decide) hs
  have hi : (m+1)^2≤p^2 := Nat.pow_le_pow_left (by omega) 2
  have hp25 : p^2≤p^5 := Nat.pow_le_pow_right hpos (by decide)
  have hp15 : 1≤p^5 := Nat.one_le_pow _ _ (by omega)
  have hb : clock e s m≤256*p^2+2+2*p*(8192*p^4) := by
    have hx := Nat.mul_le_mul (show 2^s+1≤2*p by omega) hk
    unfold clock
    omega
  calc
    _ ≤256*p^2+2+2*p*(8192*p^4) := hb
    _ ≤262144*p^5 := by nlinarith
    _ =2^(5*m+18) := by
      dsimp [p]
      rw [show 5*m+18=m*5+18 by omega,Nat.pow_add,Nat.pow_mul]
      norm_num
      ring

/-- Uniform exponential upper bound `clock e s m ≤ 2 ^ (5 * m + 18)` for all
`e ≤ m` and `s ≤ m`, covering `m < 2` by finite case analysis. -/
theorem clock_bound (e s m : Nat) (he : e≤m) (hs : s≤m) : clock e s m≤2^(5*m+18) := by
  by_cases hm : 2≤m
  · exact clock_bound_large e s m he hs hm
  · interval_cases m <;> interval_cases e <;> interval_cases s <;> decide

/-- The initialized binary fuel word `fuel s` has length `s + 1`. -/
@[simp] theorem fuel_length (s : Nat) : (fuel s).length=s+1 := by simp [fuel]

/-- The binary counter value represented by `fuel s` is `2 ^ s`. -/
@[simp] theorem fuel_value (s : Nat) : PNP.BinaryCounter.value (fuel s)=2^s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simpa [fuel,List.replicate_succ,PNP.BinaryCounter.value,Nat.pow_succ,Nat.mul_comm] using
      ih

/-- Unfolds `MovingPacketCandidate.budget` at the initializer's prepared
parameters `(e, 4 * e + 2, s + 1, 2 ^ s)` to match the simulation term in
`clock`. -/
theorem prepared_budget (e s : Nat) :
    PNP.MovingPacketCandidate.budget e (4*e+2) (s+1) (2^s)=
      (2^s+1)*(256*(2*e+4)^4+35*e+9*s+96) := by
  unfold PNP.MovingPacketCandidate.budget
  ring

/-- Complete valid-input arithmetic ledger: initialization, entry transfer,
prepared simulation budget, and final Boolean write all fit within
`2 ^ (5 * m + 18)` whenever `e ≤ m` and `s ≤ m`. Arithmetic only. -/
theorem complete_clock (e s m : Nat) (he : e≤m) (hs : s≤m) :
    256*(m+1)^2+1+
      PNP.MovingPacketCandidate.budget e (4*e+2) (s+1) (2^s)+1≤2^(5*m+18) := by
  rw [prepared_budget]
  exact clock_bound e s m he hs

/-- The same `2 ^ (5 * m + 18)` clock also dominates the malformed-input
rejection budget `256 * (m + 1) ^ 2`. -/
theorem rejection_clock (m : Nat) : 256*(m+1)^2≤2^(5*m+18) := by
  have h := clock_bound 0 0 m (Nat.zero_le _) (Nat.zero_le _)
  unfold clock at h
  omega

end PNP.ExternalInitializerBounds
