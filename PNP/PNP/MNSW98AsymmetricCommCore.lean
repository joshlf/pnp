/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Asymmetric Communication Complexity, Cell-Probe Simulation, and the MNSW Richness Lemma

This module formalizes the foundational communication and data-structure models together with the
Richness Lemma from Peter Bro Miltersen, Noam Nisan, Shmuel Safra, and Avi Wigderson,
*"On Data Structures and Asymmetric Communication Complexity"* (*Journal of Computer and System
Sciences* **57**(1):37–49, 1998, `doi:10.1006/jcss.1998.1577`; preliminary version *STOC 1995*,
pp. 103–111):

1. **Asymmetric `r`-Round Communication Protocols (`AsymDetProto`, `AsymRandProto`):**
   - Exact alternating `r`-round deterministic protocols `[a, b]^A_r` and `[a, b]^B_r` where Alice
     sends `a` bits (`Fin (2 ^ a)`) in each Alice-round and Bob sends `b` bits (`Fin (2 ^ b)`) in
     each Bob-round, terminating with the receiving player outputting a function of their private
     input and the transcript.
   - Public-coin randomized protocols `AsymRandProto` over a finite coin space `Fin R`, together
     with player-swapping (`swapPlayers`), input precomposition (`mapInputs`), and dummy-round
     padding (`padRound`, `padEvenRounds`).
2. **Total-Bit-Budget Asymmetric Protocols (`AsymTotalDetProto`, `AsymTotalRandProto`):**
   - Bit-by-bit deterministic protocols where Alice sends at most `a` bits total and Bob sends at
     most `b` bits total, together with faithful round-to-total compilation
     (`AsymDetProto.toTotalDet`) and public-coin randomized extensions.
3. **Static Cell-Probe Data Structures (`CellProbeDS`, `RandCellProbeDS`) & Reduction:**
   - Adaptive `t`-probe cell-probe data structures with `s` memory cells of `w` bits each.
   - Proves `cellProbe_to_asymComm_det` and `cellProbe_to_asymComm_rand`: every `t`-probe data
     structure with `s ≤ 2 ^ a` cells of `w` bits yields a `2 * t`-round `[a, w]^A_{2t}`
     asymmetric communication protocol with identical outputs on every query–database pair.
   - Proves `cellProbe_to_asymTotalDet` and `cellProbe_to_asymTotalRand` compiling directly into
     total-bit-budget `[t * a + 1, t * w]` protocols.
4. **The MNSW Richness Lemma (Deterministic, One-Sided Randomized, & Two-Sided Randomized):**
   - Defines `(u, v)`-rich Boolean matrices (`IsRich`).
   - Proves `mnsw_richness_lemma_det`: any deterministic `[a, b]` protocol for a `(u, v)`-rich
     matrix yields a strictly `1`-monochromatic rectangle `A × B` with `u ≤ |A| * 2 ^ a` and
     `v ≤ |B| * 2 ^ (a + b)`.
   - Proves `mnsw_richness_lemma_one_sided`: any one-sided error (`≤ 1/4`) randomized `[a, b]`
     protocol yields a strictly `1`-monochromatic rectangle `A × B` with `u ≤ |A| * 2 ^ (a + 1)`
     and `v ≤ |B| * 2 ^ (a + b + 1)`.
   - Proves `mnsw_richness_lemma_two_sided`: any two-sided error (`≤ p / q`) randomized `[a, b]`
     protocol with `4 * p ≤ q` and `4 * p * d * |X| ≤ q * n * u` yields a nearly `1`-monochromatic
     rectangle `A × B` with `u ≤ |A| * 2 ^ (a + 2)`, `v ≤ |B| * 2 ^ (a + b + 2)`, and `0`-to-`1`
     entry ratio at most `n / d`.

## References

- Peter Bro Miltersen, Noam Nisan, Shmuel Safra, and Avi Wigderson (1998), *On Data Structures
  and Asymmetric Communication Complexity*, *Journal of Computer and System Sciences*
  **57**(1):37–49, `doi:10.1006/jcss.1998.1577` (STOC 1995, pp. 103–111).
- Andrew Chi-Chih Yao (1981), *Should tables be sorted?*, *Journal of the ACM* 28(3):615–628.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MNSW98AsymmetricCommCore

open scoped BigOperators

/-! ## Section 1: Turn Indexing & Asymmetric `r`-Round Communication Protocols -/

/-- Which player speaks next (or produces the output at round `0`) in an alternating two-party
communication protocol. -/
inductive Turn : Type where
  -- Alice speaks next (or outputs at round `0`).
  | alice
  -- Bob speaks next (or outputs at round `0`).
  | bob
  deriving DecidableEq, Repr

/-- Toggle the active player between Alice and Bob. -/
def Turn.other : Turn → Turn
  | .alice => .bob
  | .bob => .alice

/-- Involution law for `Turn.other`. -/
@[simp]
theorem Turn.other_other (t : Turn) : t.other.other = t := by
  cases t <;> rfl

/-- The player who holds the turn after `r` alternating rounds starting from `t`. -/
def Turn.afterRounds : Turn → Nat → Turn
  | t, 0 => t
  | t, r + 1 => t.other.afterRounds r

/-- Number of rounds in which Alice sends a message during an `r`-round protocol starting at `t`. -/
def aliceRounds : Nat → Turn → Nat
  | 0, _ => 0
  | r + 1, .alice => aliceRounds r .bob + 1
  | r + 1, .bob => aliceRounds r .alice

/-- Number of rounds in which Bob sends a message during an `r`-round protocol starting at `t`. -/
def bobRounds : Nat → Turn → Nat
  | 0, _ => 0
  | r + 1, .alice => bobRounds r .bob
  | r + 1, .bob => bobRounds r .alice + 1

/-- Alice-round and Bob-round counts sum to the total number of rounds `r`. -/
theorem aliceRounds_add_bobRounds : ∀ (r : Nat) (t : Turn),
    aliceRounds r t + bobRounds r t = r
  | 0, _ => rfl
  | r + 1, .alice => by
      have ih := aliceRounds_add_bobRounds r .bob
      dsimp only [aliceRounds, bobRounds]
      omega
  | r + 1, .bob => by
      have ih := aliceRounds_add_bobRounds r .alice
      dsimp only [aliceRounds, bobRounds]
      omega

/-- Swapping the starting turn exchanges `aliceRounds` and `bobRounds`. -/
theorem aliceRounds_other : ∀ (r : Nat) (t : Turn),
    aliceRounds r t.other = bobRounds r t
  | 0, _ => rfl
  | r + 1, .alice => by
      dsimp only [Turn.other, aliceRounds, bobRounds]
      exact aliceRounds_other r .bob
  | r + 1, .bob => by
      have ih := aliceRounds_other r .alice
      dsimp only [Turn.other, aliceRounds, bobRounds] at ih ⊢
      omega

/-- For an even `2 * t`-round protocol starting with Alice, Alice speaks exactly `t` times. -/
theorem aliceRounds_two_mul_alice : ∀ t : Nat, aliceRounds (2 * t) .alice = t
  | 0 => rfl
  | t + 1 => by
      have h : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
      rw [h]
      dsimp only [aliceRounds]
      rw [aliceRounds_two_mul_alice t]

/-- For an even `2 * t`-round protocol starting with Alice, Bob speaks exactly `t` times. -/
theorem bobRounds_two_mul_alice : ∀ t : Nat, bobRounds (2 * t) .alice = t
  | 0 => rfl
  | t + 1 => by
      have h : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
      rw [h]
      dsimp only [bobRounds]
      rw [bobRounds_two_mul_alice t]

/-- Deterministic alternating `r`-round asymmetric communication protocol `[a, b]^t_r`:
in each Alice-round Alice sends `a` bits (`Fin (2 ^ a)`), in each Bob-round Bob sends `b` bits
(`Fin (2 ^ b)`), and after `r` rounds the player whose turn it is produces the output from their
private input and the transcript. -/
inductive AsymDetProto (X Y α : Type) (a b : Nat) : Nat → Turn → Type where
  -- Round `0` at Alice: Alice outputs `out x`.
  | leafA (out : X → α) : AsymDetProto X Y α a b 0 .alice
  -- Round `0` at Bob: Bob outputs `out y`.
  | leafB (out : Y → α) : AsymDetProto X Y α a b 0 .bob
  -- Alice sends an `a`-bit message and hands the turn to Bob for the remaining `r` rounds.
  | aliceSend {r : Nat} (msg : X → Fin (2 ^ a))
      (next : Fin (2 ^ a) → AsymDetProto X Y α a b r .bob) :
      AsymDetProto X Y α a b (r + 1) .alice
  -- Bob sends a `b`-bit message and hands the turn to Alice for the remaining `r` rounds.
  | bobSend {r : Nat} (msg : Y → Fin (2 ^ b))
      (next : Fin (2 ^ b) → AsymDetProto X Y α a b r .alice) :
      AsymDetProto X Y α a b (r + 1) .bob

/-- Evaluate an `AsymDetProto` on an input pair `(x, y)`. -/
def AsymDetProto.eval {X Y α : Type} {a b r : Nat} {t : Turn} :
    AsymDetProto X Y α a b r t → X → Y → α
  | .leafA out, x, _ => out x
  | .leafB out, _, y => out y
  | .aliceSend msg next, x, y => (next (msg x)).eval x y
  | .bobSend msg next, x, y => (next (msg y)).eval x y

/-- Predicate asserting that `P` computes `f : X → Y → α` on every input pair `(x, y)`. -/
def AsymDetProto.ComputesFn {X Y α : Type} {a b r : Nat} {t : Turn}
    (P : AsymDetProto X Y α a b r t) (f : X → Y → α) : Prop :=
  ∀ x y, P.eval x y = f x y

/-- Precompose Alice's input by `f : X' → X` and Bob's input by `g : Y' → Y`. -/
def AsymDetProto.mapInputs {X X' Y Y' α : Type} {a b r : Nat} {t : Turn}
    (f : X' → X) (g : Y' → Y) :
    AsymDetProto X Y α a b r t → AsymDetProto X' Y' α a b r t
  | .leafA out => .leafA (fun x' => out (f x'))
  | .leafB out => .leafB (fun y' => out (g y'))
  | .aliceSend msg next =>
      .aliceSend (fun x' => msg (f x')) (fun m => (next m).mapInputs f g)
  | .bobSend msg next =>
      .bobSend (fun y' => msg (g y')) (fun m => (next m).mapInputs f g)

/-- Evaluation of `mapInputs f g P` equals evaluation of `P` at `(f x', g y')`. -/
@[simp]
theorem AsymDetProto.mapInputs_eval {X X' Y Y' α : Type} {a b r : Nat} {t : Turn}
    (f : X' → X) (g : Y' → Y) (P : AsymDetProto X Y α a b r t) (x' : X') (y' : Y') :
    (P.mapInputs f g).eval x' y' = P.eval (f x') (g y') := by
  induction P with
  | leafA _ => rfl
  | leafB _ => rfl
  | aliceSend msg next ih => exact ih (msg (f x'))
  | bobSend msg next ih => exact ih (msg (g y'))

/-- Postcompose the output of an `AsymDetProto` by `h : α → β`. -/
def AsymDetProto.mapOut {X Y α β : Type} {a b r : Nat} {t : Turn}
    (h : α → β) : AsymDetProto X Y α a b r t → AsymDetProto X Y β a b r t
  | .leafA out => .leafA (fun x => h (out x))
  | .leafB out => .leafB (fun y => h (out y))
  | .aliceSend msg next => .aliceSend msg (fun m => (next m).mapOut h)
  | .bobSend msg next => .bobSend msg (fun m => (next m).mapOut h)

/-- Evaluation of `mapOut h P` equals `h (P.eval x y)`. -/
@[simp]
theorem AsymDetProto.mapOut_eval {X Y α β : Type} {a b r : Nat} {t : Turn}
    (h : α → β) (P : AsymDetProto X Y α a b r t) (x : X) (y : Y) :
    (P.mapOut h).eval x y = h (P.eval x y) := by
  induction P with
  | leafA _ => rfl
  | leafB _ => rfl
  | aliceSend msg next ih => exact ih (msg x)
  | bobSend msg next ih => exact ih (msg y)

/-- Swap the roles of Alice and Bob (exchanging `X ↔ Y`, `a ↔ b`, and `t ↔ t.other`). -/
def AsymDetProto.swapPlayers {X Y α : Type} {a b r : Nat} {t : Turn} :
    AsymDetProto X Y α a b r t → AsymDetProto Y X α b a r t.other
  | .leafA out => .leafB out
  | .leafB out => .leafA out
  | .aliceSend msg next => .bobSend msg (fun m => (next m).swapPlayers)
  | .bobSend msg next => .aliceSend msg (fun m => (next m).swapPlayers)

/-- Swapping players evaluates identically with swapped arguments `(y, x)`. -/
@[simp]
theorem AsymDetProto.swapPlayers_eval {X Y α : Type} {a b r : Nat} {t : Turn}
    (P : AsymDetProto X Y α a b r t) (x : X) (y : Y) :
    P.swapPlayers.eval y x = P.eval x y := by
  induction P with
  | leafA _ => rfl
  | leafB _ => rfl
  | aliceSend msg next ih => exact ih (msg x)
  | bobSend msg next ih => exact ih (msg y)

/-- Embed an `r`-round protocol starting at `t.other` into an `(r + 1)`-round protocol starting at
`t` by prepending a dummy zero message from `t`. -/
def AsymDetProto.padRound {X Y α : Type} {a b r : Nat} :
    ∀ {t : Turn}, AsymDetProto X Y α a b r t.other → AsymDetProto X Y α a b (r + 1) t
  | .alice, P => .aliceSend (fun _ => ⟨0, Nat.two_pow_pos a⟩) (fun _ => P)
  | .bob, P => .bobSend (fun _ => ⟨0, Nat.two_pow_pos b⟩) (fun _ => P)

/-- Prepending a dummy round preserves evaluation identically. -/
@[simp]
theorem AsymDetProto.padRound_eval {X Y α : Type} {a b r : Nat} {t : Turn}
    (P : AsymDetProto X Y α a b r t.other) (x : X) (y : Y) :
    P.padRound.eval x y = P.eval x y := by
  cases t <;> rfl

/-- Embed an `r`-round protocol starting at `t` into an `(r + 2 * k)`-round protocol starting at
`t` by prepending `2 * k` dummy zero-message rounds. -/
def AsymDetProto.padEvenRounds {X Y α : Type} {a b r : Nat} {t : Turn} :
    ∀ k : Nat, AsymDetProto X Y α a b r t → AsymDetProto X Y α a b (r + 2 * k) t
  | 0, P => P
  | k + 1, P => by
      have h : r + 2 * (k + 1) = (r + 2 * k + 1) + 1 := by omega
      rw [h]
      exact AsymDetProto.padRound (AsymDetProto.padRound (by
        simpa [Turn.other_other] using P.padEvenRounds k))

/-- Prepending `2 * k` dummy rounds preserves evaluation identically. -/
theorem AsymDetProto.padEvenRounds_eval {X Y α : Type} {a b r : Nat} {t : Turn}
    (k : Nat) (P : AsymDetProto X Y α a b r t) (x : X) (y : Y) :
    (P.padEvenRounds k).eval x y = P.eval x y := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [padEvenRounds]
      have h : r + 2 * (k + 1) = (r + 2 * k + 1) + 1 := by omega
      cases t with
      | alice =>
          have hcast : ∀ (n m : Nat) (heq : n = m)
              (Q : AsymDetProto X Y α a b m .alice),
              (heq ▸ Q : AsymDetProto X Y α a b n .alice).eval x y = Q.eval x y := by
            intro n m heq Q; subst heq; rfl
          rw [hcast _ _ h]
          exact ih
      | bob =>
          have hcast : ∀ (n m : Nat) (heq : n = m)
              (Q : AsymDetProto X Y α a b m .bob),
              (heq ▸ Q : AsymDetProto X Y α a b n .bob).eval x y = Q.eval x y := by
            intro n m heq Q; subst heq; rfl
          rw [hcast _ _ h]
          exact ih

/-- Public-coin randomized `r`-round asymmetric communication protocol `[a, b]^t_r` over a
nonempty finite coin space `Fin R`. -/
structure AsymRandProto (X Y α : Type) (a b r : Nat) (t : Turn) (R : Nat) where
  -- The coin space `Fin R` is nonempty.
  hR : 0 < R
  -- Deterministic `r`-round protocol executed for each public coin string `c : Fin R`.
  proto : Fin R → AsymDetProto X Y α a b r t

/-- Number of coins `c : Fin R` on which `P` disagrees with `f x y`. -/
def AsymRandProto.errCount {X Y α : Type} [DecidableEq α] {a b r : Nat} {t : Turn} {R : Nat}
    (P : AsymRandProto X Y α a b r t R) (f : X → Y → α) (x : X) (y : Y) : Nat :=
  (Finset.univ.filter fun c : Fin R => (P.proto c).eval x y ≠ f x y).card

/-- Predicate asserting that `P` has worst-case error at most `p / q` on every input `(x, y)`. -/
def AsymRandProto.HasErrorLe {X Y α : Type} [DecidableEq α] {a b r : Nat} {t : Turn} {R : Nat}
    (P : AsymRandProto X Y α a b r t R) (f : X → Y → α) (p q : Nat) : Prop :=
  ∀ x y, P.errCount f x y * q ≤ p * R

/-- Lift a deterministic `AsymDetProto` to a `1`-coin randomized protocol with zero error. -/
def AsymDetProto.toRand {X Y α : Type} {a b r : Nat} {t : Turn}
    (P : AsymDetProto X Y α a b r t) : AsymRandProto X Y α a b r t 1 :=
  ⟨Nat.zero_lt_one, fun _ => P⟩

/-- Precompose Alice and Bob inputs of a randomized `r`-round protocol. -/
def AsymRandProto.mapInputs {X X' Y Y' α : Type} {a b r : Nat} {t : Turn} {R : Nat}
    (f : X' → X) (g : Y' → Y) (P : AsymRandProto X Y α a b r t R) :
    AsymRandProto X' Y' α a b r t R :=
  ⟨P.hR, fun c => (P.proto c).mapInputs f g⟩

/-- Postcompose the output of a randomized `r`-round protocol. -/
def AsymRandProto.mapOut {X Y α β : Type} {a b r : Nat} {t : Turn} {R : Nat}
    (h : α → β) (P : AsymRandProto X Y α a b r t R) :
    AsymRandProto X Y β a b r t R :=
  ⟨P.hR, fun c => (P.proto c).mapOut h⟩

/-! ## Section 2: Total-Bit-Budget Asymmetric Protocols & Round-to-Total Compilation -/

/-- Deterministic bit-by-bit asymmetric communication protocol where Alice sends at most `a` bits
total and Bob sends at most `b` bits total, regardless of round count. -/
inductive AsymTotalDetProto (X Y α : Type) : Nat → Nat → Type where
  -- Leaf outputting a constant value `out : α`.
  | leaf {a b : Nat} (out : α) : AsymTotalDetProto X Y α a b
  -- Alice sends `1` bit `send x` and continues with remaining budget `(a, b)`.
  | aliceBit {a b : Nat} (send : X → Bool) (next : Bool → AsymTotalDetProto X Y α a b) :
      AsymTotalDetProto X Y α (a + 1) b
  -- Bob sends `1` bit `send y` and continues with remaining budget `(a, b)`.
  | bobBit {a b : Nat} (send : Y → Bool) (next : Bool → AsymTotalDetProto X Y α a b) :
      AsymTotalDetProto X Y α a (b + 1)

/-- Evaluate an `AsymTotalDetProto` on an input pair `(x, y)`. -/
def AsymTotalDetProto.eval {X Y α : Type} {a b : Nat} :
    AsymTotalDetProto X Y α a b → X → Y → α
  | .leaf out, _, _ => out
  | .aliceBit send next, x, y => (next (send x)).eval x y
  | .bobBit send next, x, y => (next (send y)).eval x y

/-- Predicate asserting that `P : AsymTotalDetProto X Y α a b` computes `f`. -/
def AsymTotalDetProto.ComputesFn {X Y α : Type} {a b : Nat}
    (P : AsymTotalDetProto X Y α a b) (f : X → Y → α) : Prop :=
  ∀ x y, P.eval x y = f x y

/-- Weaken the total bit budgets `(a, b)` of an `AsymTotalDetProto` to `(a', b')`. -/
def AsymTotalDetProto.weaken {X Y α : Type} {a b a' b' : Nat}
    (ha : a ≤ a') (hb : b ≤ b') :
    AsymTotalDetProto X Y α a b → AsymTotalDetProto X Y α a' b'
  | .leaf out => .leaf out
  | .aliceBit (a := a0) send next =>
      have hpos : 0 < a' := Nat.lt_of_lt_of_le (Nat.succ_pos a0) ha
      have heq : a' = (a' - 1) + 1 := (Nat.sub_add_cancel hpos).symm
      heq ▸ .aliceBit send (fun c => (next c).weaken (Nat.le_sub_one_of_lt ha) hb)
  | .bobBit (b := b0) send next =>
      have hpos : 0 < b' := Nat.lt_of_lt_of_le (Nat.succ_pos b0) hb
      have heq : b' = (b' - 1) + 1 := (Nat.sub_add_cancel hpos).symm
      heq ▸ .bobBit send (fun c => (next c).weaken ha (Nat.le_sub_one_of_lt hb))

/-- Weakening bit budgets preserves protocol evaluation identically. -/
theorem AsymTotalDetProto.weaken_eval {X Y α : Type} {a b a' b' : Nat}
    (ha : a ≤ a') (hb : b ≤ b') (P : AsymTotalDetProto X Y α a b) (x : X) (y : Y) :
    (P.weaken ha hb).eval x y = P.eval x y := by
  induction P generalizing a' b' with
  | leaf _ => rfl
  | aliceBit send next ih =>
      rename_i a0 b0
      dsimp only [weaken]
      have hpos : 0 < a' := Nat.lt_of_lt_of_le (Nat.succ_pos a0) ha
      have heq : a' = (a' - 1) + 1 := (Nat.sub_add_cancel hpos).symm
      have hcast : ∀ (n m : Nat) (h : n = m) (Q : AsymTotalDetProto X Y α m b'),
          (h ▸ Q : AsymTotalDetProto X Y α n b').eval x y = Q.eval x y := by
        intro n m h Q; subst h; rfl
      rw [hcast _ _ heq]
      exact ih (send x) (Nat.le_sub_one_of_lt ha) hb
  | bobBit send next ih =>
      rename_i a0 b0
      dsimp only [weaken]
      have hpos : 0 < b' := Nat.lt_of_lt_of_le (Nat.succ_pos b0) hb
      have heq : b' = (b' - 1) + 1 := (Nat.sub_add_cancel hpos).symm
      have hcast : ∀ (n m : Nat) (h : n = m) (Q : AsymTotalDetProto X Y α a' m),
          (h ▸ Q : AsymTotalDetProto X Y α a' n).eval x y = Q.eval x y := by
        intro n m h Q; subst h; rfl
      rw [hcast _ _ heq]
      exact ih (send y) ha (Nat.le_sub_one_of_lt hb)

/-- Cast the total bit budgets `(a, b)` of an `AsymTotalDetProto` along equalities `a = a'`, `b = b'`. -/
def AsymTotalDetProto.castBudgets {X Y α : Type} {a b a' b' : Nat}
    (ha : a = a') (hb : b = b') (P : AsymTotalDetProto X Y α a b) :
    AsymTotalDetProto X Y α a' b' :=
  ha ▸ hb ▸ P

/-- Casting bit budgets preserves protocol evaluation identically. -/
@[simp]
theorem AsymTotalDetProto.castBudgets_eval {X Y α : Type} {a b a' b' : Nat}
    (ha : a = a') (hb : b = b') (P : AsymTotalDetProto X Y α a b) (x : X) (y : Y) :
    (P.castBudgets ha hb).eval x y = P.eval x y := by
  subst ha; subst hb; rfl

/-- Public-coin randomized total-bit-budget asymmetric protocol over `Fin R`. -/
structure AsymTotalRandProto (X Y α : Type) (a b R : Nat) where
  -- The coin space `Fin R` is nonempty.
  hR : 0 < R
  -- Deterministic `[a, b]` protocol executed for each public coin string `c : Fin R`.
  proto : Fin R → AsymTotalDetProto X Y α a b

/-- Number of coins `c : Fin R` on which a total-bit randomized protocol disagrees with `f x y`. -/
def AsymTotalRandProto.errCount {X Y α : Type} [DecidableEq α] {a b R : Nat}
    (P : AsymTotalRandProto X Y α a b R) (f : X → Y → α) (x : X) (y : Y) : Nat :=
  (Finset.univ.filter fun c : Fin R => (P.proto c).eval x y ≠ f x y).card

/-- Predicate asserting that `P` has two-sided worst-case error at most `p / q`. -/
def AsymTotalRandProto.HasErrorLe {X Y α : Type} [DecidableEq α] {a b R : Nat}
    (P : AsymTotalRandProto X Y α a b R) (f : X → Y → α) (p q : Nat) : Prop :=
  ∀ x y, P.errCount f x y * q ≤ p * R

/-- Predicate asserting that `P` has one-sided error at most `p / q` (zero false positives on
`false` inputs, and false-negative rate at most `p / q` on `true` inputs). -/
def AsymTotalRandProto.HasOneSidedErrorLe {X Y : Type} {a b R : Nat}
    (P : AsymTotalRandProto X Y Bool a b R) (f : X → Y → Bool) (p q : Nat) : Prop :=
  (∀ x y, f x y = false → ∀ c : Fin R, (P.proto c).eval x y = false) ∧
  (∀ x y, f x y = true → P.errCount f x y * q ≤ p * R)

private def sendAliceBits {X Y α : Type} {a b : Nat} :
    ∀ k : Nat, (X → Fin (2 ^ k)) → (Fin (2 ^ k) → AsymTotalDetProto X Y α a b) →
      AsymTotalDetProto X Y α (a + k) b
  | 0, _, cont => cont ⟨0, Nat.zero_lt_one⟩
  | k + 1, msg, cont =>
      .aliceBit (fun x => (msg x).val % 2 == 1) fun bit =>
        sendAliceBits k
          (fun x => ⟨(msg x).val / 2, by
            have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
            have hlt : (msg x).val < 2 * 2 ^ k := hpow ▸ (msg x).isLt
            omega⟩)
          (fun q => cont ⟨2 * q.val + (if bit then 1 else 0), by
            have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
            have hlt : q.val < 2 ^ k := q.isLt
            rw [hpow]
            cases bit
            · simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [↓reduceIte]; omega⟩)

private theorem sendAliceBits_eval {X Y α : Type} {a b : Nat} :
    ∀ (k : Nat) (msg : X → Fin (2 ^ k)) (cont : Fin (2 ^ k) → AsymTotalDetProto X Y α a b)
      (x : X) (y : Y),
      (sendAliceBits k msg cont).eval x y = (cont (msg x)).eval x y
  | 0, msg, cont, x, y => by
      have h0 : msg x = ⟨0, Nat.zero_lt_one⟩ := by
        apply Fin.ext
        have hlt : (msg x).val < 1 := (msg x).isLt
        omega
      rw [h0]
      rfl
  | k + 1, msg, cont, x, y => by
      dsimp only [sendAliceBits, AsymTotalDetProto.eval]
      rw [sendAliceBits_eval k]
      congr 1
      apply congrArg cont
      apply Fin.ext
      dsimp only
      have hmod : (msg x).val % 2 = 0 ∨ (msg x).val % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

private def sendBobBits {X Y α : Type} {a b : Nat} :
    ∀ k : Nat, (Y → Fin (2 ^ k)) → (Fin (2 ^ k) → AsymTotalDetProto X Y α a b) →
      AsymTotalDetProto X Y α a (b + k)
  | 0, _, cont => cont ⟨0, Nat.zero_lt_one⟩
  | k + 1, msg, cont =>
      .bobBit (fun y => (msg y).val % 2 == 1) fun bit =>
        sendBobBits k
          (fun y => ⟨(msg y).val / 2, by
            have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
            have hlt : (msg y).val < 2 * 2 ^ k := hpow ▸ (msg y).isLt
            omega⟩)
          (fun q => cont ⟨2 * q.val + (if bit then 1 else 0), by
            have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
            have hlt : q.val < 2 ^ k := q.isLt
            rw [hpow]
            cases bit
            · simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [↓reduceIte]; omega⟩)

private theorem sendBobBits_eval {X Y α : Type} {a b : Nat} :
    ∀ (k : Nat) (msg : Y → Fin (2 ^ k)) (cont : Fin (2 ^ k) → AsymTotalDetProto X Y α a b)
      (x : X) (y : Y),
      (sendBobBits k msg cont).eval x y = (cont (msg y)).eval x y
  | 0, msg, cont, x, y => by
      have h0 : msg y = ⟨0, Nat.zero_lt_one⟩ := by
        apply Fin.ext
        have hlt : (msg y).val < 1 := (msg y).isLt
        omega
      rw [h0]
      rfl
  | k + 1, msg, cont, x, y => by
      dsimp only [sendBobBits, AsymTotalDetProto.eval]
      rw [sendBobBits_eval k]
      congr 1
      apply congrArg cont
      apply Fin.ext
      dsimp only
      have hmod : (msg y).val % 2 = 0 ∨ (msg y).val % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

/-- Compile an `r`-round Boolean `AsymDetProto` into a total-bit-budget `AsymTotalDetProto` using
at most `aliceRounds r t * a + 1` Alice bits and `bobRounds r t * b + 1` Bob bits (the final `+1`
emits the receiver's Boolean answer). -/
def AsymDetProto.toTotalDet {X Y : Type} {a b r : Nat} {t : Turn} :
    AsymDetProto X Y Bool a b r t →
      AsymTotalDetProto X Y Bool (aliceRounds r t * a + 1) (bobRounds r t * b + 1)
  | .leafA out =>
      .aliceBit out (fun ans => .leaf ans)
  | .leafB out =>
      .bobBit out (fun ans => .leaf ans)
  | .aliceSend (r := r') msg next =>
      (sendAliceBits a msg (fun m => (next m).toTotalDet)).castBudgets
        (by dsimp only [aliceRounds]; ring)
        (show bobRounds r' .bob * b + 1 = bobRounds (r' + 1) .alice * b + 1 from rfl)
  | .bobSend (r := r') msg next =>
      (sendBobBits b msg (fun m => (next m).toTotalDet)).castBudgets
        (show aliceRounds r' .alice * a + 1 = aliceRounds (r' + 1) .bob * a + 1 from rfl)
        (by dsimp only [bobRounds]; ring)

/-- Compiling an `r`-round Boolean protocol to a total-bit-budget protocol preserves evaluation
identically on every input pair `(x, y)`. -/
theorem AsymDetProto.toTotalDet_eval {X Y : Type} {a b r : Nat} {t : Turn}
    (P : AsymDetProto X Y Bool a b r t) (x : X) (y : Y) :
    P.toTotalDet.eval x y = P.eval x y := by
  induction P with
  | leafA out => rfl
  | leafB out => rfl
  | aliceSend msg next ih =>
      dsimp only [toTotalDet, AsymDetProto.eval]
      rw [AsymTotalDetProto.castBudgets_eval, sendAliceBits_eval]
      exact ih (msg x)
  | bobSend msg next ih =>
      dsimp only [toTotalDet, AsymDetProto.eval]
      rw [AsymTotalDetProto.castBudgets_eval, sendBobBits_eval]
      exact ih (msg y)

/-! ## Section 3: Static Cell-Probe Data Structures & Asymmetric Communication Simulation -/

/-- Adaptive `t`-probe query algorithm for a static cell-probe data structure with `s` memory
cells of `w` bits each. Each probe address may depend on the query `x : X` and all previously
observed cell contents. -/
inductive CellProbeQuery (X α : Type) (s w : Nat) : Nat → Type where
  -- Terminate and return `out x` without making further probes.
  | answer {t : Nat} (out : X → α) : CellProbeQuery X α s w t
  -- Probe memory cell `addr x : Fin s` and branch on its `w`-bit contents.
  | probe {t : Nat} (addr : X → Fin s) (next : Fin (2 ^ w) → CellProbeQuery X α s w t) :
      CellProbeQuery X α s w (t + 1)

/-- Evaluate a `CellProbeQuery` against a memory table `mem : Fin s → Fin (2 ^ w)`. -/
def CellProbeQuery.eval {X α : Type} {s w t : Nat} :
    CellProbeQuery X α s w t → X → (Fin s → Fin (2 ^ w)) → α
  | .answer out, x, _ => out x
  | .probe addr next, x, mem => (next (mem (addr x))).eval x mem

/-- Deterministic static cell-probe data structure solving a query problem `X × Y → α` using `s`
memory cells of `w` bits and at most `t` adaptive probes. -/
structure CellProbeDS (X Y α : Type) (s w t : Nat) where
  -- Preprocessing map encoding database `y : Y` into a table of `s` cells of `w` bits.
  table : Y → (Fin s → Fin (2 ^ w))
  -- Adaptive `t`-probe query decision tree.
  query : CellProbeQuery X α s w t

/-- Evaluate a deterministic `CellProbeDS` on query `x` and database `y`. -/
def CellProbeDS.eval {X Y α : Type} {s w t : Nat}
    (D : CellProbeDS X Y α s w t) (x : X) (y : Y) : α :=
  D.query.eval x (D.table y)

/-- Predicate asserting that `D` computes `f : X → Y → α` on all query–database pairs. -/
def CellProbeDS.ComputesFn {X Y α : Type} {s w t : Nat}
    (D : CellProbeDS X Y α s w t) (f : X → Y → α) : Prop :=
  ∀ x y, D.eval x y = f x y

/-- Public-coin randomized static cell-probe data structure over a nonempty finite coin space
`Fin R`. -/
structure RandCellProbeDS (X Y α : Type) (s w t R : Nat) where
  -- The coin space `Fin R` is nonempty.
  hR : 0 < R
  -- Deterministic `t`-probe data structure for each public coin string `c : Fin R`.
  ds : Fin R → CellProbeDS X Y α s w t

/-- Number of coins on which a randomized cell-probe data structure disagrees with `f x y`. -/
def RandCellProbeDS.errCount {X Y α : Type} [DecidableEq α] {s w t R : Nat}
    (D : RandCellProbeDS X Y α s w t R) (f : X → Y → α) (x : X) (y : Y) : Nat :=
  (Finset.univ.filter fun c : Fin R => (D.ds c).eval x y ≠ f x y).card

/-- Predicate asserting that `D` has two-sided worst-case error at most `p / q`. -/
def RandCellProbeDS.HasErrorLe {X Y α : Type} [DecidableEq α] {s w t R : Nat}
    (D : RandCellProbeDS X Y α s w t R) (f : X → Y → α) (p q : Nat) : Prop :=
  ∀ x y, D.errCount f x y * q ≤ p * R

/-- Predicate asserting that `D` has one-sided error at most `p / q` (zero false positives). -/
def RandCellProbeDS.HasOneSidedErrorLe {X Y : Type} {s w t R : Nat}
    (D : RandCellProbeDS X Y Bool s w t R) (f : X → Y → Bool) (p q : Nat) : Prop :=
  (∀ x y, f x y = false → ∀ c : Fin R, (D.ds c).eval x y = false) ∧
  (∀ x y, f x y = true → D.errCount f x y * q ≤ p * R)

private def simCellProbeQuery {X Y α : Type} {s w a : Nat} (hs : s ≤ 2 ^ a)
    (table : Y → Fin s → Fin (2 ^ w)) :
    ∀ {t : Nat}, CellProbeQuery X α s w t → AsymDetProto X Y α a w (2 * t) .alice
  | t, .answer out =>
      have h0 : 0 + 2 * t = 2 * t := Nat.zero_add _
      h0 ▸ AsymDetProto.padEvenRounds t (.leafA out)
  | t + 1, .probe addr next =>
      have h2 : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
      h2 ▸ .aliceSend
        (fun x => ⟨(addr x).val, Nat.lt_of_lt_of_le (addr x).isLt hs⟩)
        (fun idx => .bobSend
          (fun y =>
            if h : idx.val < s then table y ⟨idx.val, h⟩
            else ⟨0, Nat.two_pow_pos w⟩)
          (fun val => simCellProbeQuery hs table (next val)))

private theorem simCellProbeQuery_eval {X Y α : Type} {s w a : Nat} (hs : s ≤ 2 ^ a)
    (table : Y → Fin s → Fin (2 ^ w)) {t : Nat} (q : CellProbeQuery X α s w t)
    (x : X) (y : Y) :
    (simCellProbeQuery hs table q).eval x y = q.eval x (table y) := by
  induction q with
  | answer out =>
      rename_i t0
      dsimp only [simCellProbeQuery, CellProbeQuery.eval]
      have h0 : 0 + 2 * t0 = 2 * t0 := Nat.zero_add _
      have htr : ∀ (n m : Nat) (h : n = m) (Q : AsymDetProto X Y α a w n .alice),
          (h ▸ Q : AsymDetProto X Y α a w m .alice).eval x y = Q.eval x y := by
        intro n m h Q; subst h; rfl
      rw [htr _ _ h0, AsymDetProto.padEvenRounds_eval]
      rfl
  | probe addr next ih =>
      rename_i t0
      dsimp only [simCellProbeQuery, CellProbeQuery.eval]
      have h2 : 2 * (t0 + 1) = (2 * t0 + 1) + 1 := by omega
      have htr : ∀ (n m : Nat) (h : n = m) (Q : AsymDetProto X Y α a w m .alice),
          (h ▸ Q : AsymDetProto X Y α a w n .alice).eval x y = Q.eval x y := by
        intro n m h Q; subst h; rfl
      rw [htr _ _ h2]
      dsimp only [AsymDetProto.eval]
      have hlt : (addr x).val < s := (addr x).isLt
      simp only [hlt, ↓reduceDIte, Fin.eta]
      exact ih (table y (addr x))

/-- **Cell-Probe-to-Asymmetric-Communication Simulation (Deterministic):**
Any deterministic `t`-probe data structure with `s ≤ 2 ^ a` cells of `w` bits yields a `2 * t`-round
`[a, w]^A_{2t}` asymmetric communication protocol with identical outputs on every `(x, y)`. -/
def cellProbe_to_asymComm_det {X Y α : Type} {s w t a : Nat} (hs : s ≤ 2 ^ a)
    (D : CellProbeDS X Y α s w t) : AsymDetProto X Y α a w (2 * t) .alice :=
  simCellProbeQuery hs D.table D.query

/-- Exact evaluation equivalence for `cellProbe_to_asymComm_det`. -/
theorem cellProbe_to_asymComm_det_eval {X Y α : Type} {s w t a : Nat} (hs : s ≤ 2 ^ a)
    (D : CellProbeDS X Y α s w t) (x : X) (y : Y) :
    (cellProbe_to_asymComm_det hs D).eval x y = D.eval x y :=
  simCellProbeQuery_eval hs D.table D.query x y

/-- Canonical `⌈log₂ s⌉`-bit instantiation of `cellProbe_to_asymComm_det`. -/
def cellProbe_to_asymComm_clog {X Y α : Type} {s w t : Nat}
    (D : CellProbeDS X Y α s w t) :
    AsymDetProto X Y α (Nat.clog 2 s) w (2 * t) .alice :=
  cellProbe_to_asymComm_det (Nat.le_pow_clog (by decide : 1 < 2) s) D

/-- Exact evaluation equivalence for `cellProbe_to_asymComm_clog`. -/
theorem cellProbe_to_asymComm_clog_eval {X Y α : Type} {s w t : Nat}
    (D : CellProbeDS X Y α s w t) (x : X) (y : Y) :
    (cellProbe_to_asymComm_clog D).eval x y = D.eval x y :=
  cellProbe_to_asymComm_det_eval (Nat.le_pow_clog (by decide : 1 < 2) s) D x y

/-- **Cell-Probe-to-Asymmetric-Communication Simulation (Randomized):**
Any public-coin randomized `t`-probe data structure with `s ≤ 2 ^ a` cells of `w` bits yields a
randomized `2 * t`-round `[a, w]^A_{2t}` asymmetric communication protocol with identical outputs
for every coin `c : Fin R` and every `(x, y)`. -/
def cellProbe_to_asymComm_rand {X Y α : Type} {s w t a R : Nat} (hs : s ≤ 2 ^ a)
    (D : RandCellProbeDS X Y α s w t R) : AsymRandProto X Y α a w (2 * t) .alice R :=
  ⟨D.hR, fun c => cellProbe_to_asymComm_det hs (D.ds c)⟩

/-- Exact error-count preservation for `cellProbe_to_asymComm_rand`. -/
theorem cellProbe_to_asymComm_rand_errCount {X Y α : Type} [DecidableEq α] {s w t a R : Nat}
    (hs : s ≤ 2 ^ a) (D : RandCellProbeDS X Y α s w t R) (f : X → Y → α) (x : X) (y : Y) :
    (cellProbe_to_asymComm_rand hs D).errCount f x y = D.errCount f x y := by
  unfold AsymRandProto.errCount RandCellProbeDS.errCount cellProbe_to_asymComm_rand
  congr 1
  ext c
  simp [cellProbe_to_asymComm_det_eval]

private def simCellProbeTotal {X Y : Type} {s w a : Nat} (hs : s ≤ 2 ^ a)
    (table : Y → Fin s → Fin (2 ^ w)) :
    ∀ {t : Nat}, CellProbeQuery X Bool s w t →
      AsymTotalDetProto X Y Bool (t * a + 1) (t * w)
  | _, .answer out =>
      (AsymTotalDetProto.aliceBit out (fun ans => @AsymTotalDetProto.leaf X Y Bool 0 0 ans)).weaken
        (by omega) (Nat.zero_le _)
  | t + 1, .probe addr next =>
      (sendAliceBits a
        (fun x => ⟨(addr x).val, Nat.lt_of_lt_of_le (addr x).isLt hs⟩)
        (fun idx => (sendBobBits w
          (fun y =>
            if h : idx.val < s then table y ⟨idx.val, h⟩
            else ⟨0, Nat.two_pow_pos w⟩)
          (fun val => simCellProbeTotal hs table (next val))).castBudgets
            rfl (by ring))).castBudgets (by ring) rfl

private theorem simCellProbeTotal_eval {X Y : Type} {s w a : Nat} (hs : s ≤ 2 ^ a)
    (table : Y → Fin s → Fin (2 ^ w)) {t : Nat} (q : CellProbeQuery X Bool s w t)
    (x : X) (y : Y) :
    (simCellProbeTotal hs table q).eval x y = q.eval x (table y) := by
  induction q with
  | answer out =>
      dsimp only [simCellProbeTotal, CellProbeQuery.eval]
      rw [AsymTotalDetProto.weaken_eval]
      rfl
  | probe addr next ih =>
      dsimp only [simCellProbeTotal, CellProbeQuery.eval]
      rw [AsymTotalDetProto.castBudgets_eval, sendAliceBits_eval,
        AsymTotalDetProto.castBudgets_eval, sendBobBits_eval]
      have hlt : (addr x).val < s := (addr x).isLt
      simp only [hlt, ↓reduceDIte, Fin.eta]
      exact ih (table y (addr x))

/-- Compile a Boolean `t`-probe deterministic data structure (`s ≤ 2 ^ a` cells of `w` bits) into a
total-bit-budget `[t * a + 1, t * w]` protocol with identical evaluation. -/
def cellProbe_to_asymTotalDet {X Y : Type} {s w t a : Nat} (hs : s ≤ 2 ^ a)
    (D : CellProbeDS X Y Bool s w t) :
    AsymTotalDetProto X Y Bool (t * a + 1) (t * w) :=
  simCellProbeTotal hs D.table D.query

/-- Exact evaluation equivalence for `cellProbe_to_asymTotalDet`. -/
theorem cellProbe_to_asymTotalDet_eval {X Y : Type} {s w t a : Nat} (hs : s ≤ 2 ^ a)
    (D : CellProbeDS X Y Bool s w t) (x : X) (y : Y) :
    (cellProbe_to_asymTotalDet hs D).eval x y = D.eval x y :=
  simCellProbeTotal_eval hs D.table D.query x y

/-- Compile a Boolean `t`-probe randomized data structure (`s ≤ 2 ^ a` cells of `w` bits) into a
total-bit-budget `[t * a + 1, t * w]` randomized protocol with identical per-coin evaluation. -/
def cellProbe_to_asymTotalRand {X Y : Type} {s w t a R : Nat} (hs : s ≤ 2 ^ a)
    (D : RandCellProbeDS X Y Bool s w t R) :
    AsymTotalRandProto X Y Bool (t * a + 1) (t * w) R :=
  ⟨D.hR, fun c => cellProbe_to_asymTotalDet hs (D.ds c)⟩

/-- Exact error-count preservation for `cellProbe_to_asymTotalRand`. -/
theorem cellProbe_to_asymTotalRand_errCount {X Y : Type} {s w t a R : Nat} (hs : s ≤ 2 ^ a)
    (D : RandCellProbeDS X Y Bool s w t R) (f : X → Y → Bool) (x : X) (y : Y) :
    (cellProbe_to_asymTotalRand hs D).errCount f x y = D.errCount f x y := by
  unfold AsymTotalRandProto.errCount RandCellProbeDS.errCount cellProbe_to_asymTotalRand
  congr 1
  ext c
  simp [cellProbe_to_asymTotalDet_eval]

/-! ## Section 4: The MNSW Richness Lemma (Deterministic, One-Sided, & Two-Sided Randomized) -/

/-- A Boolean matrix `M : X → Y → Bool` is `(u, v)`-rich if at least `v` columns `y : Y` each
contain at least `u` ones (`M x y = true`). -/
def IsRich {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (u v : Nat) : Prop :=
  v ≤ (Finset.univ.filter fun y : Y =>
    u ≤ (Finset.univ.filter fun x : X => M x y = true).card).card

/-- Leaf rectangle decomposition of a total-bit-budget Boolean protocol `P` restricted to `A × B`,
producing a list of `(A_ℓ, B_ℓ, out_ℓ)` triples. -/
def protoRects {X Y : Type} [DecidableEq X] [DecidableEq Y] :
    ∀ {a b : Nat}, AsymTotalDetProto X Y Bool a b →
      Finset X → Finset Y → List (Finset X × Finset Y × Bool)
  | _, _, .leaf out, A, B => [(A, B, out)]
  | _, _, .aliceBit send next, A, B =>
      protoRects (next false) (A.filter fun x => !send x) B ++
      protoRects (next true) (A.filter fun x => send x) B
  | _, _, .bobBit send next, A, B =>
      protoRects (next false) A (B.filter fun y => !send y) ++
      protoRects (next true) A (B.filter fun y => send y)

private theorem protoRects_length_le {X Y : Type} [DecidableEq X] [DecidableEq Y] :
    ∀ {a b : Nat} (P : AsymTotalDetProto X Y Bool a b) (A : Finset X) (B : Finset Y),
      (protoRects P A B).length ≤ 2 ^ (a + b)
  | a, b, .leaf _, _, _ => by
      simp [protoRects, Nat.one_le_two_pow]
  | a + 1, b, .aliceBit send next, A, B => by
      have hF := protoRects_length_le (next false) (A.filter fun x => !send x) B
      have hT := protoRects_length_le (next true) (A.filter fun x => send x) B
      dsimp only [protoRects]
      rw [List.length_append]
      have hpow : 2 ^ (a + 1 + b) = 2 ^ (a + b) + 2 ^ (a + b) := by
        have : a + 1 + b = (a + b) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_two]
      omega
  | a, b + 1, .bobBit send next, A, B => by
      have hF := protoRects_length_le (next false) A (B.filter fun y => !send y)
      have hT := protoRects_length_le (next true) A (B.filter fun y => send y)
      dsimp only [protoRects]
      rw [List.length_append]
      have hpow : 2 ^ (a + (b + 1)) = 2 ^ (a + b) + 2 ^ (a + b) := by
        have : a + (b + 1) = (a + b) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_two]
      omega

private theorem protoRects_sub {X Y : Type} [DecidableEq X] [DecidableEq Y] :
    ∀ {a b : Nat} (P : AsymTotalDetProto X Y Bool a b) (A : Finset X) (B : Finset Y)
      (r : Finset X × Finset Y × Bool),
      r ∈ protoRects P A B → r.1 ⊆ A ∧ r.2.1 ⊆ B
  | _, _, .leaf _, A, B, r, hr => by
      simp only [protoRects, List.mem_singleton] at hr
      subst hr
      exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  | _, _, .aliceBit send next, A, B, r, hr => by
      dsimp only [protoRects] at hr
      rcases List.mem_append.mp hr with hF | hT
      · obtain ⟨h1, h2⟩ := protoRects_sub (next false) _ B r hF
        exact ⟨Finset.Subset.trans h1 (Finset.filter_subset _ _), h2⟩
      · obtain ⟨h1, h2⟩ := protoRects_sub (next true) _ B r hT
        exact ⟨Finset.Subset.trans h1 (Finset.filter_subset _ _), h2⟩
  | _, _, .bobBit send next, A, B, r, hr => by
      dsimp only [protoRects] at hr
      rcases List.mem_append.mp hr with hF | hT
      · obtain ⟨h1, h2⟩ := protoRects_sub (next false) A _ r hF
        exact ⟨h1, Finset.Subset.trans h2 (Finset.filter_subset _ _)⟩
      · obtain ⟨h1, h2⟩ := protoRects_sub (next true) A _ r hT
        exact ⟨h1, Finset.Subset.trans h2 (Finset.filter_subset _ _)⟩

private theorem protoRects_y_filter_length_le {X Y : Type} [DecidableEq X] [DecidableEq Y] :
    ∀ {a b : Nat} (P : AsymTotalDetProto X Y Bool a b) (A : Finset X) (B : Finset Y) (y : Y),
      ((protoRects P A B).filter fun r => decide (y ∈ r.2.1)).length ≤ 2 ^ a
  | a, _, .leaf _, _, _, _ => by
      dsimp only [protoRects]
      exact Nat.le_trans (List.length_filter_le _ _) (Nat.one_le_two_pow)
  | a + 1, _, .aliceBit send next, A, B, y => by
      have hF := protoRects_y_filter_length_le (next false) (A.filter fun x => !send x) B y
      have hT := protoRects_y_filter_length_le (next true) (A.filter fun x => send x) B y
      dsimp only [protoRects]
      rw [List.filter_append, List.length_append, Nat.pow_succ, Nat.mul_two]
      omega
  | a, _, .bobBit send next, A, B, y => by
      dsimp only [protoRects]
      rw [List.filter_append, List.length_append]
      cases hy : send y with
      | false =>
          have hT0 : ((protoRects (next true) A (B.filter fun y' => send y')).filter
              fun r => decide (y ∈ r.2.1)) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro r hr
            have hsub := (protoRects_sub (next true) A _ r hr).2
            simp only [decide_eq_true_eq]
            intro hmem
            have hfilt := hsub hmem
            simp only [Finset.mem_filter] at hfilt
            rw [hy] at hfilt
            exact Bool.false_ne_true hfilt.2
          rw [hT0, List.length_nil, Nat.add_zero]
          exact protoRects_y_filter_length_le (next false) A _ y
      | true =>
          have hF0 : ((protoRects (next false) A (B.filter fun y' => !send y')).filter
              fun r => decide (y ∈ r.2.1)) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro r hr
            have hsub := (protoRects_sub (next false) A _ r hr).2
            simp only [decide_eq_true_eq]
            intro hmem
            have hfilt := hsub hmem
            simp only [Finset.mem_filter] at hfilt
            rw [hy] at hfilt
            simp at hfilt
          rw [hF0, List.length_nil, Nat.zero_add]
          exact protoRects_y_filter_length_le (next true) A _ y

private theorem protoRects_eval_agree {X Y : Type} [DecidableEq X] [DecidableEq Y] :
    ∀ {a b : Nat} (P : AsymTotalDetProto X Y Bool a b) (A : Finset X) (B : Finset Y)
      (r : Finset X × Finset Y × Bool),
      r ∈ protoRects P A B → ∀ x ∈ r.1, ∀ y ∈ r.2.1, P.eval x y = r.2.2
  | _, _, .leaf out, _, _, r, hr, x, _, y, _ => by
      simp only [protoRects, List.mem_singleton] at hr
      subst hr
      rfl
  | _, _, .aliceBit send next, A, B, r, hr, x, hx, y, hy => by
      dsimp only [protoRects] at hr
      rcases List.mem_append.mp hr with hF | hT
      · have hxF := (protoRects_sub (next false) _ B r hF).1 hx
        simp only [Finset.mem_filter, Bool.not_eq_true'] at hxF
        dsimp only [AsymTotalDetProto.eval]
        rw [hxF.2]
        exact protoRects_eval_agree (next false) _ B r hF x hx y hy
      · have hxT := (protoRects_sub (next true) _ B r hT).1 hx
        simp only [Finset.mem_filter] at hxT
        dsimp only [AsymTotalDetProto.eval]
        rw [hxT.2]
        exact protoRects_eval_agree (next true) _ B r hT x hx y hy
  | _, _, .bobBit send next, A, B, r, hr, x, hx, y, hy => by
      dsimp only [protoRects] at hr
      rcases List.mem_append.mp hr with hF | hT
      · have hyF := (protoRects_sub (next false) A _ r hF).2 hy
        simp only [Finset.mem_filter, Bool.not_eq_true'] at hyF
        dsimp only [AsymTotalDetProto.eval]
        rw [hyF.2]
        exact protoRects_eval_agree (next false) A _ r hF x hx y hy
      · have hyT := (protoRects_sub (next true) A _ r hT).2 hy
        simp only [Finset.mem_filter] at hyT
        dsimp only [AsymTotalDetProto.eval]
        rw [hyT.2]
        exact protoRects_eval_agree (next true) A _ r hT x hx y hy

private theorem protoRects_covers {X Y : Type} [DecidableEq X] [DecidableEq Y] :
    ∀ {a b : Nat} (P : AsymTotalDetProto X Y Bool a b) (A : Finset X) (B : Finset Y)
      (x : X) (y : Y), x ∈ A → y ∈ B →
      ∃ r ∈ protoRects P A B, x ∈ r.1 ∧ y ∈ r.2.1 ∧ r.2.2 = P.eval x y
  | _, _, .leaf out, A, B, x, y, hx, hy =>
      ⟨(A, B, out), List.mem_singleton_self _, hx, hy, rfl⟩
  | _, _, .aliceBit send next, A, B, x, y, hx, hy => by
      dsimp only [protoRects, AsymTotalDetProto.eval]
      cases h : send x with
      | false =>
          have hx' : x ∈ A.filter (fun x' => !send x') :=
            Finset.mem_filter.mpr ⟨hx, by simp [h]⟩
          obtain ⟨r, hr, h1, h2, h3⟩ := protoRects_covers (next false) _ B x y hx' hy
          exact ⟨r, List.mem_append_left _ hr, h1, h2, h3⟩
      | true =>
          have hx' : x ∈ A.filter (fun x' => send x') :=
            Finset.mem_filter.mpr ⟨hx, h⟩
          obtain ⟨r, hr, h1, h2, h3⟩ := protoRects_covers (next true) _ B x y hx' hy
          exact ⟨r, List.mem_append_right _ hr, h1, h2, h3⟩
  | _, _, .bobBit send next, A, B, x, y, hx, hy => by
      dsimp only [protoRects, AsymTotalDetProto.eval]
      cases h : send y with
      | false =>
          have hy' : y ∈ B.filter (fun y' => !send y') :=
            Finset.mem_filter.mpr ⟨hy, by simp [h]⟩
          obtain ⟨r, hr, h1, h2, h3⟩ := protoRects_covers (next false) A _ x y hx hy'
          exact ⟨r, List.mem_append_left _ hr, h1, h2, h3⟩
      | true =>
          have hy' : y ∈ B.filter (fun y' => send y') :=
            Finset.mem_filter.mpr ⟨hy, h⟩
          obtain ⟨r, hr, h1, h2, h3⟩ := protoRects_covers (next true) A _ x y hx hy'
          exact ⟨r, List.mem_append_right _ hr, h1, h2, h3⟩

private theorem protoRects_sum_filter {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (pred : X × Y → Prop) [DecidablePred pred] :
    ∀ {a b : Nat} (P : AsymTotalDetProto X Y Bool a b) (A : Finset X) (B : Finset Y),
      ((protoRects P A B).map fun r =>
        ((r.1 ×ˢ r.2.1).filter pred).card).sum = ((A ×ˢ B).filter pred).card
  | _, _, .leaf _, A, B => by
      simp [protoRects]
  | _, _, .aliceBit send next, A, B => by
      dsimp only [protoRects]
      rw [List.map_append, List.sum_append,
        protoRects_sum_filter pred (next false), protoRects_sum_filter pred (next true)]
      have hdisj : Disjoint
          (((A.filter fun x => !send x) ×ˢ B).filter pred)
          (((A.filter fun x => send x) ×ˢ B).filter pred) := by
        rw [Finset.disjoint_left]
        intro xy h1 h2
        simp only [Finset.mem_filter, Finset.mem_product, Bool.not_eq_true'] at h1 h2
        rw [h1.1.1.2] at h2
        exact Bool.false_ne_true h2.1.1.2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext ⟨x, y⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Bool.not_eq_true']
      cases send x <;> simp
  | _, _, .bobBit send next, A, B => by
      dsimp only [protoRects]
      rw [List.map_append, List.sum_append,
        protoRects_sum_filter pred (next false), protoRects_sum_filter pred (next true)]
      have hdisj : Disjoint
          ((A ×ˢ (B.filter fun y => !send y)).filter pred)
          ((A ×ˢ (B.filter fun y => send y)).filter pred) := by
        rw [Finset.disjoint_left]
        intro xy h1 h2
        simp only [Finset.mem_filter, Finset.mem_product, Bool.not_eq_true'] at h1 h2
        rw [h1.1.2.2] at h2
        exact Bool.false_ne_true h2.1.2.2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext ⟨x, y⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Bool.not_eq_true']
      cases send y <;> simp

private theorem exists_elem_mul_len_ge_sum {α : Type} (L : List α) (f : α → Nat)
    (hpos : 0 < (L.map f).sum) :
    ∃ r ∈ L, (L.map f).sum ≤ f r * L.length := by
  induction L with
  | nil => simp at hpos
  | cons x xs ih =>
      by_cases hxs : (xs.map f).sum = 0
      · refine ⟨x, List.mem_cons_self, ?_⟩
        simp only [List.map_cons, List.sum_cons, List.length_cons, hxs, Nat.add_zero]
        exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      · obtain ⟨r, hr, hrm⟩ := ih (Nat.pos_of_ne_zero hxs)
        by_cases hcmp : f x ≤ f r
        · refine ⟨r, List.mem_cons_of_mem x hr, ?_⟩
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
          omega
        · refine ⟨x, List.mem_cons_self, ?_⟩
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
          have h1 : f r * xs.length ≤ f x * xs.length :=
            Nat.mul_le_mul_right xs.length (by omega)
          omega

private theorem card_le_sum_map_of_covers {X : Type} [DecidableEq X]
    (S : Finset X) (L : List (Finset X)) (hcov : ∀ x ∈ S, ∃ A ∈ L, x ∈ A) :
    S.card ≤ (L.map Finset.card).sum := by
  induction L generalizing S with
  | nil =>
      have hE : S = ∅ := by
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        obtain ⟨_, hmem, _⟩ := hcov x hx
        exact List.not_mem_nil hmem
      simp [hE]
  | cons A As ih =>
      have hcov' : ∀ x ∈ S \ A, ∃ B ∈ As, x ∈ B := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        obtain ⟨B, hB, hxB⟩ := hcov x hx.1
        rcases List.mem_cons.mp hB with rfl | hB'
        · exact False.elim (hx.2 hxB)
        · exact ⟨B, hB', hxB⟩
      have h1 := ih (S \ A) hcov'
      have h2 : S.card ≤ (S ∩ A).card + (S \ A).card := by
        rw [Finset.card_inter_add_card_sdiff]
      have h3 : (S ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem exists_rect_from_good_cols {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {a b u' v' : Nat} (P : AsymTotalDetProto X Y Bool a b) (A0 : Finset X) (B0 : Finset Y)
    (goodRect : Finset X × Finset Y × Bool → Prop) [DecidablePred goodRect]
    (GCols : Finset Y) (_hGB : GCols ⊆ B0) (hv' : v' ≤ GCols.card) (hu' : 0 < u') (hv'p : 0 < v')
    (hcol : ∀ y ∈ GCols,
      u' ≤ (A0.filter fun x =>
        ∃ r ∈ protoRects P A0 B0, goodRect r ∧ x ∈ r.1 ∧ y ∈ r.2.1).card) :
    ∃ r ∈ protoRects P A0 B0, goodRect r ∧ u' ≤ r.1.card * 2 ^ a ∧ v' ≤ r.2.1.card * 2 ^ (a + b) := by
  classical
  let L := protoRects P A0 B0
  -- For each `y ∈ GCols`, select a good rectangle `r ∈ L` with `y ∈ r.2.1` and `u' ≤ r.1.card * 2 ^ a`.
  have hpick : ∀ y ∈ GCols,
      ∃ r ∈ L, goodRect r ∧ y ∈ r.2.1 ∧ u' ≤ r.1.card * 2 ^ a := by
    intro y hy
    let Ly := L.filter (fun r => decide (y ∈ r.2.1) && decide (goodRect r))
    let Sy := A0.filter (fun x => ∃ r ∈ L, goodRect r ∧ x ∈ r.1 ∧ y ∈ r.2.1)
    have hcov : ∀ x ∈ Sy, ∃ A ∈ Ly.map Prod.fst, x ∈ A := by
      intro x hx
      simp only [Sy, Finset.mem_filter] at hx
      obtain ⟨r, hrL, hgr, hxr, hyr⟩ := hx.2
      refine ⟨r.1, List.mem_map.mpr ⟨r, ?_, rfl⟩, hxr⟩
      exact List.mem_filter.mpr ⟨hrL, by simp [hyr, hgr]⟩
    have hcard_le : Sy.card ≤ (Ly.map (fun r => r.1.card)).sum := by
      have h := card_le_sum_map_of_covers Sy (Ly.map Prod.fst) hcov
      rw [List.map_map] at h
      exact h
    have hsum_pos : 0 < (Ly.map (fun r => r.1.card)).sum :=
      Nat.lt_of_lt_of_le hu' (Nat.le_trans (hcol y hy) hcard_le)
    obtain ⟨r, hrLy, hmax⟩ := exists_elem_mul_len_ge_sum Ly (fun r => r.1.card) hsum_pos
    have hfilt := List.mem_filter.mp hrLy
    have hlen_le : Ly.length ≤ 2 ^ a := by
      have hsub : Ly.length ≤ (L.filter fun r => decide (y ∈ r.2.1)).length := by
        have : ∀ (M : List (Finset X × Finset Y × Bool)),
            (M.filter fun r => decide (y ∈ r.2.1) && decide (goodRect r)).length ≤
            (M.filter fun r => decide (y ∈ r.2.1)).length := by
          intro M
          induction M with
          | nil => simp
          | cons hd tl iht =>
              simp only [List.filter_cons]
              cases decide (y ∈ hd.2.1) <;> cases decide (goodRect hd) <;> simp <;> omega
        exact this L
      exact Nat.le_trans hsub (protoRects_y_filter_length_le P A0 B0 y)
    have hmul : r.1.card * Ly.length ≤ r.1.card * 2 ^ a := Nat.mul_le_mul_left _ hlen_le
    refine ⟨r, hfilt.1, ?_, ?_, Nat.le_trans (hcol y hy) (Nat.le_trans hcard_le (Nat.le_trans hmax hmul))⟩
    · have hb := Bool.and_eq_true_iff.mp hfilt.2
      exact of_decide_eq_true hb.2
    · have hb := Bool.and_eq_true_iff.mp hfilt.2
      exact of_decide_eq_true hb.1
  -- Now cover `GCols` by the good rectangles `r ∈ L` satisfying `u' ≤ r.1.card * 2 ^ a`.
  let Lbig := L.filter (fun r => decide (goodRect r) && decide (u' ≤ r.1.card * 2 ^ a))
  have hcovB : ∀ y ∈ GCols, ∃ B ∈ Lbig.map (fun r => r.2.1), y ∈ B := by
    intro y hy
    obtain ⟨r, hrL, hgr, hyr, hu_r⟩ := hpick y hy
    refine ⟨r.2.1, List.mem_map.mpr ⟨r, ?_, rfl⟩, hyr⟩
    exact List.mem_filter.mpr ⟨hrL, by simp [hgr, hu_r]⟩
  have hcardB : GCols.card ≤ (Lbig.map (fun r => r.2.1.card)).sum := by
    have h := card_le_sum_map_of_covers GCols (Lbig.map (fun r => r.2.1)) hcovB
    rw [List.map_map] at h
    exact h
  have hsumB_pos : 0 < (Lbig.map (fun r => r.2.1.card)).sum :=
    Nat.lt_of_lt_of_le hv'p (Nat.le_trans hv' hcardB)
  obtain ⟨r, hrBig, hmaxB⟩ := exists_elem_mul_len_ge_sum Lbig (fun r => r.2.1.card) hsumB_pos
  have hfiltB := List.mem_filter.mp hrBig
  have hlenB : Lbig.length ≤ 2 ^ (a + b) :=
    Nat.le_trans (List.length_filter_le _ _) (protoRects_length_le P A0 B0)
  have hmulB : r.2.1.card * Lbig.length ≤ r.2.1.card * 2 ^ (a + b) :=
    Nat.mul_le_mul_left _ hlenB
  have hb := Bool.and_eq_true_iff.mp hfiltB.2
  exact ⟨r, hfiltB.1, of_decide_eq_true hb.1, of_decide_eq_true hb.2,
    Nat.le_trans hv' (Nat.le_trans hcardB (Nat.le_trans hmaxB hmulB))⟩

/-- **MNSW Richness Lemma (Deterministic):**
If a Boolean matrix `M : X → Y → Bool` is `(u, v)`-rich (`0 < u`, `0 < v`) and admits a
deterministic `[a, b]` protocol `P`, then `M` contains a strictly `1`-monochromatic rectangle
`A × B` with `u ≤ A.card * 2 ^ a` and `v ≤ B.card * 2 ^ (a + b)`. -/
theorem mnsw_richness_lemma_det {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {M : X → Y → Bool} {u v a b : Nat} (hRich : IsRich M u v) (hu : 0 < u) (hv : 0 < v)
    (P : AsymTotalDetProto X Y Bool a b) (hP : P.ComputesFn M) :
    ∃ (A : Finset X) (B : Finset Y),
      (∀ x ∈ A, ∀ y ∈ B, M x y = true) ∧
      u ≤ A.card * 2 ^ a ∧
      v ≤ B.card * 2 ^ (a + b) := by
  classical
  let GCols := Finset.univ.filter fun y : Y =>
    u ≤ (Finset.univ.filter fun x : X => M x y = true).card
  have hcol : ∀ y ∈ GCols,
      u ≤ (Finset.univ.filter fun x : X =>
        ∃ r ∈ protoRects P Finset.univ Finset.univ, r.2.2 = true ∧ x ∈ r.1 ∧ y ∈ r.2.1).card := by
    intro y hy
    have hyu : u ≤ (Finset.univ.filter fun x : X => M x y = true).card :=
      (Finset.mem_filter.mp hy).2
    refine Nat.le_trans hyu (Finset.card_le_card ?_)
    intro x hx
    have hMxy : M x y = true := (Finset.mem_filter.mp hx).2
    obtain ⟨r, hr, hxr, hyr, hout⟩ :=
      protoRects_covers P Finset.univ Finset.univ x y (Finset.mem_univ x) (Finset.mem_univ y)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨r, hr, ?_, hxr, hyr⟩⟩
    rw [hout, hP x y, hMxy]
  obtain ⟨r, hr, hout, huA, hvB⟩ :=
    exists_rect_from_good_cols P Finset.univ Finset.univ (fun r => r.2.2 = true)
      GCols (Finset.subset_univ _) hRich hu hv hcol
  refine ⟨r.1, r.2.1, ?_, huA, hvB⟩
  intro x hx y hy
  rw [← hP x y, protoRects_eval_agree P Finset.univ Finset.univ r hr x hx y hy, hout]

/-- Standard `2 ^ (a + 2)` / `2 ^ (a + b + 2)` form of `mnsw_richness_lemma_det`. -/
theorem mnsw_richness_lemma_det_relaxed {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {M : X → Y → Bool} {u v a b : Nat}
    (hRich : IsRich M u v) (hu : 0 < u) (hv : 0 < v)
    (P : AsymTotalDetProto X Y Bool a b) (hP : P.ComputesFn M) :
    ∃ (A : Finset X) (B : Finset Y),
      (∀ x ∈ A, ∀ y ∈ B, M x y = true) ∧
      u ≤ A.card * 2 ^ (a + 2) ∧
      v ≤ B.card * 2 ^ (a + b + 2) := by
  obtain ⟨A, B, hmono, huA, hvB⟩ := mnsw_richness_lemma_det hRich hu hv P hP
  refine ⟨A, B, hmono,
    Nat.le_trans huA (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))),
    Nat.le_trans hvB (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))⟩

private theorem exists_le_of_sum_le_mul {ι : Type} [Fintype ι] (f : ι → Nat) (B : Nat)
    (hpos : 0 < Fintype.card ι) (hsum : ∑ i : ι, f i ≤ Fintype.card ι * B) :
    ∃ i : ι, f i ≤ B := by
  by_contra h
  push Not at h
  have hgt : Fintype.card ι * (B + 1) ≤ ∑ i : ι, f i := by
    calc
      Fintype.card ι * (B + 1) = ∑ _i : ι, (B + 1) := by simp
      _ ≤ ∑ i : ι, f i := Finset.sum_le_sum (fun i _ => h i)
  have : Fintype.card ι * B + Fintype.card ι ≤ Fintype.card ι * B := by
    have hmul : Fintype.card ι * (B + 1) = Fintype.card ι * B + Fintype.card ι := by ring
    omega
  omega

/-- **MNSW Richness Lemma (One-Sided Randomized / `RP`):**
If `M : X → Y → Bool` is `(u, v)`-rich (`0 < u`, `0 < v`) and admits a public-coin randomized
`[a, b]` protocol `P` with one-sided error at most `1 / 4` (zero false positives on `false`
entries, false-negative rate `≤ 1 / 4` on `true` entries), then `M` contains a strictly
`1`-monochromatic rectangle `A × B` with `u ≤ A.card * 2 ^ (a + 1)` and
`v ≤ B.card * 2 ^ (a + b + 1)`. -/
theorem mnsw_richness_lemma_one_sided {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {M : X → Y → Bool} {u v a b R : Nat}
    (hRich : IsRich M u v) (hu : 0 < u) (hv : 0 < v)
    (P : AsymTotalRandProto X Y Bool a b R) (hP : P.HasOneSidedErrorLe M 1 4) :
    ∃ (A : Finset X) (B : Finset Y),
      (∀ x ∈ A, ∀ y ∈ B, M x y = true) ∧
      u ≤ A.card * 2 ^ (a + 1) ∧
      v ≤ B.card * 2 ^ (a + b + 1) := by
  classical
  -- Choose `v` rich columns `V` and `u` ones `U y` in each column `y ∈ V`.
  let RichY := Finset.univ.filter fun y : Y =>
    u ≤ (Finset.univ.filter fun x : X => M x y = true).card
  obtain ⟨V, hVsub, hVcard⟩ := Finset.exists_subset_card_eq hRich
  have hUex : ∀ y : Y, ∃ U : Finset X,
      (y ∈ V → U ⊆ Finset.univ.filter (fun x : X => M x y = true) ∧ U.card = u) := by
    intro y
    by_cases hy : y ∈ V
    · have hyu : u ≤ (Finset.univ.filter fun x : X => M x y = true).card :=
        (Finset.mem_filter.mp (hVsub hy)).2
      obtain ⟨U, hUs, hUc⟩ := Finset.exists_subset_card_eq hyu
      exact ⟨U, fun _ => ⟨hUs, hUc⟩⟩
    · exact ⟨∅, fun h => False.elim (hy h)⟩
  choose U hU using hUex
  let S : Finset (X × Y) := (Finset.univ ×ˢ V).filter fun xy => xy.1 ∈ U xy.2
  have hScard : S.card = u * v := by
    have hbij : S.card = ∑ y ∈ V, (U y).card := by
      have hpart : S.card = ∑ y ∈ V, (S.filter fun xy => xy.2 = y).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext ⟨x, y⟩
          simp only [Finset.mem_biUnion, Finset.mem_filter, S, Finset.mem_product,
            Finset.mem_univ, true_and]
          constructor
          · intro h; exact ⟨y, h.1, ⟨h, rfl⟩⟩
          · rintro ⟨_, _, h, _⟩; exact h
        · intro y1 _ y2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro xy h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
      rw [hpart]
      apply Finset.sum_congr rfl
      intro y hy
      refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
      · intro xy hxy
        simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, true_and] at hxy
        rw [← hxy.2]; exact hxy.1.2
      · intro xy1 hxy1 xy2 hxy2 heq
        simp only [Finset.mem_filter] at hxy1 hxy2
        exact Prod.ext heq (hxy1.2.trans hxy2.2.symm)
      · intro x hx
        exact ⟨(x, y), by simp [S, hy, hx], rfl⟩
    rw [hbij]
    calc
      ∑ y ∈ V, (U y).card = ∑ _y ∈ V, u := Finset.sum_congr rfl (fun y hy => (hU y hy).2)
      _ = V.card * u := by simp
      _ = u * v := by rw [hVcard, Nat.mul_comm]
  -- Count false negatives on `S` across all coins `c : Fin R`.
  let fn (c : Fin R) : Nat :=
    (S.filter fun xy => (P.proto c).eval xy.1 xy.2 = false).card
  have hsum_fn : (∑ c : Fin R, fn c) * 4 ≤ R * (u * v) := by
    have hswap : ∑ c : Fin R, fn c =
        ∑ xy ∈ S, P.errCount M xy.1 xy.2 := by
      simp only [fn, AsymTotalRandProto.errCount, Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro xy hxy
      have hM : M xy.1 xy.2 = true := by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hxy
        exact (Finset.mem_filter.mp ((hU xy.2 hxy.1).1 hxy.2)).2
      apply Finset.sum_congr rfl
      intro c _
      rw [hM]
      cases (P.proto c).eval xy.1 xy.2 <;> simp
    rw [hswap, Finset.sum_mul]
    calc
      ∑ xy ∈ S, P.errCount M xy.1 xy.2 * 4
          ≤ ∑ _xy ∈ S, 1 * R := by
            apply Finset.sum_le_sum
            intro xy hxy
            have hM : M xy.1 xy.2 = true := by
              simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hxy
              exact (Finset.mem_filter.mp ((hU xy.2 hxy.1).1 hxy.2)).2
            exact hP.2 xy.1 xy.2 hM
      _ = S.card * R := by simp
      _ = R * (u * v) := by rw [hScard, Nat.mul_comm]
  have hsum_fn_le : ∑ c : Fin R, 4 * fn c ≤ Fintype.card (Fin R) * (u * v) := by
    rw [Fintype.card_fin, ← Finset.mul_sum, Nat.mul_comm]
    exact hsum_fn
  obtain ⟨cStar, hcStar⟩ :=
    exists_le_of_sum_le_mul (fun c : Fin R => 4 * fn c) (u * v)
      (by rw [Fintype.card_fin]; exact P.hR) hsum_fn_le
  -- Now `P.proto cStar` has at most `u * v / 4` false negatives on `S` and zero false positives.
  let Q := P.proto cStar
  let GCols := V.filter fun y =>
    u ≤ 2 * ((U y).filter fun x => Q.eval x y = true).card
  have hGCols_card : v ≤ 2 * GCols.card := by
    by_contra hlt
    have hlt' : 2 * GCols.card < v := by omega
    have htp : ∑ y ∈ V, ((U y).filter fun x => Q.eval x y = true).card + fn cStar = u * v := by
      have htp_direct : ∑ y ∈ V, ((U y).filter fun x => Q.eval x y = true).card =
          (S.filter fun xy => Q.eval xy.1 xy.2 = true).card := by
        have hpart : (S.filter fun xy => Q.eval xy.1 xy.2 = true).card =
            ∑ y ∈ V, ((S.filter fun xy => Q.eval xy.1 xy.2 = true).filter
              fun xy => xy.2 = y).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext ⟨x, y⟩
            simp only [Finset.mem_biUnion, Finset.mem_filter, S, Finset.mem_product,
              Finset.mem_univ, true_and]
            constructor
            · intro h; exact ⟨y, h.1.1, ⟨h, rfl⟩⟩
            · rintro ⟨_, _, h, _⟩; exact h
          · intro y1 _ y2 _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro xy h1 h2
            simp only [Finset.mem_filter] at h1 h2
            exact hne (h1.2.symm.trans h2.2)
        rw [hpart]
        apply Finset.sum_congr rfl
        intro y hy
        refine Finset.card_bij (fun x _ => (x, y)) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨⟨⟨hy, hx.1⟩, hx.2⟩, trivial⟩
        · intro x1 _ x2 _ heq; exact (Prod.mk.inj heq).1
        · intro xy hxy
          simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, true_and] at hxy
          refine ⟨xy.1, ?_, Prod.ext rfl hxy.2.symm⟩
          rw [← hxy.2]
          exact Finset.mem_filter.mpr ⟨hxy.1.1.2, hxy.1.2⟩
      rw [htp_direct]
      have hcompl : (S.filter fun xy => Q.eval xy.1 xy.2 = true).card +
          (S.filter fun xy => Q.eval xy.1 xy.2 = false).card = S.card := by
        have hdisj : Disjoint (S.filter fun xy => Q.eval xy.1 xy.2 = true)
            (S.filter fun xy => Q.eval xy.1 xy.2 = false) := by
          rw [Finset.disjoint_left]
          intro xy h1 h2
          simp only [Finset.mem_filter] at h1 h2
          rw [h1.2] at h2; exact Bool.noConfusion h2.2
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext xy; simp only [Finset.mem_union, Finset.mem_filter]
        cases Q.eval xy.1 xy.2 <;> simp
      rw [hcompl, hScard]
    -- Split `V` into `GCols` and `V \ GCols`.
    have hsplit : ∑ y ∈ V, 2 * ((U y).filter fun x => Q.eval x y = true).card =
        ∑ y ∈ GCols, 2 * ((U y).filter fun x => Q.eval x y = true).card +
        ∑ y ∈ V \ GCols, 2 * ((U y).filter fun x => Q.eval x y = true).card := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have h1 : ∑ y ∈ GCols, 2 * ((U y).filter fun x => Q.eval x y = true).card ≤
        GCols.card * (2 * u) := by
      calc
        _ ≤ ∑ _y ∈ GCols, 2 * u := by
            apply Finset.sum_le_sum
            intro y hy
            have hyV : y ∈ V := (Finset.mem_filter.mp hy).1
            have hle : ((U y).filter fun x => Q.eval x y = true).card ≤ (U y).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            rw [(hU y hyV).2] at hle
            omega
        _ = GCols.card * (2 * u) := by simp
    have h2 : ∑ y ∈ V \ GCols, 2 * ((U y).filter fun x => Q.eval x y = true).card ≤
        (V \ GCols).card * (u - 1) := by
      calc
        _ ≤ ∑ _y ∈ V \ GCols, (u - 1) := by
            apply Finset.sum_le_sum
            intro y hy
            rw [Finset.mem_sdiff] at hy
            have hnot : ¬ (u ≤ 2 * ((U y).filter fun x => Q.eval x y = true).card) := by
              intro h; exact hy.2 (Finset.mem_filter.mpr ⟨hy.1, h⟩)
            omega
        _ = (V \ GCols).card * (u - 1) := by simp
    have hsdiff_card : (V \ GCols).card + GCols.card = v := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _), hVcard]
    have hsum_tp : 2 * (∑ y ∈ V, ((U y).filter fun x => Q.eval x y = true).card) ≤
        GCols.card * (2 * u) + (V \ GCols).card * (u - 1) := by
      rw [Finset.mul_sum, hsplit]
      omega
    -- On the other hand `4 * fn cStar ≤ u * v`, so `4 * tp ≥ 3 * u * v`, giving `2 * tp ≥ 3/2 * u * v`.
    have h4tp : 3 * (u * v) ≤ 4 * (∑ y ∈ V, ((U y).filter fun x => Q.eval x y = true).card) := by
      omega
    have hbound : 2 * (GCols.card * (2 * u) + (V \ GCols).card * (u - 1)) < 3 * (u * v) := by
      have h3 : (V \ GCols).card * (u - 1) ≤ (V \ GCols).card * u :=
        Nat.mul_le_mul_left _ (Nat.sub_le u 1)
      have h4 : 2 * (GCols.card * (2 * u) + (V \ GCols).card * u) =
          (2 * GCols.card + 2 * v) * u := by
        have hvc : GCols.card + (V \ GCols).card = v := by omega
        calc
          2 * (GCols.card * (2 * u) + (V \ GCols).card * u)
              = (2 * GCols.card + 2 * (GCols.card + (V \ GCols).card)) * u := by ring
          _ = (2 * GCols.card + 2 * v) * u := by rw [hvc]
      have h5 : (2 * GCols.card + 2 * v) * u < (v + 2 * v) * u :=
        Nat.mul_lt_mul_of_pos_right (by omega) hu
      have h6 : (v + 2 * v) * u = 3 * (u * v) := by ring
      omega
    omega
  -- Apply `exists_rect_from_good_cols` with `u' = (u + 1) / 2`, `v' = (v + 1) / 2`.
  let u' := (u + 1) / 2
  let v' := (v + 1) / 2
  have hu'p : 0 < u' := by omega
  have hv'p : 0 < v' := by omega
  have hv'_le : v' ≤ GCols.card := by omega
  have hcol : ∀ y ∈ GCols,
      u' ≤ (Finset.univ.filter fun x : X =>
        ∃ r ∈ protoRects Q Finset.univ Finset.univ, r.2.2 = true ∧ x ∈ r.1 ∧ y ∈ r.2.1).card := by
    intro y hy
    have hyu : u ≤ 2 * ((U y).filter fun x => Q.eval x y = true).card :=
      (Finset.mem_filter.mp hy).2
    have hle : u' ≤ ((U y).filter fun x => Q.eval x y = true).card := by omega
    refine Nat.le_trans hle (Finset.card_le_card ?_)
    intro x hx
    have hQ : Q.eval x y = true := (Finset.mem_filter.mp hx).2
    obtain ⟨r, hr, hxr, hyr, hout⟩ :=
      protoRects_covers Q Finset.univ Finset.univ x y (Finset.mem_univ x) (Finset.mem_univ y)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨r, hr, ?_, hxr, hyr⟩⟩
    rw [hout, hQ]
  obtain ⟨r, hr, hout, huA, hvB⟩ :=
    exists_rect_from_good_cols Q Finset.univ Finset.univ (fun r => r.2.2 = true)
      GCols (Finset.subset_univ _) hv'_le hu'p hv'p hcol
  refine ⟨r.1, r.2.1, ?_, ?_, ?_⟩
  · intro x hx y hy
    have hQ : Q.eval x y = true := by
      rw [protoRects_eval_agree Q Finset.univ Finset.univ r hr x hx y hy, hout]
    cases hM : M x y with
    | true => rfl
    | false =>
        have hfp := hP.1 x y hM cStar
        rw [hfp] at hQ
        exact False.elim (Bool.false_ne_true hQ)
  · rw [Nat.pow_succ, ← Nat.mul_assoc]
    have : 2 * u' ≥ u := by omega
    calc
      u ≤ 2 * u' := this
      _ ≤ 2 * (r.1.card * 2 ^ a) := Nat.mul_le_mul_left 2 huA
      _ = r.1.card * 2 ^ a * 2 := by ring
  · rw [Nat.pow_succ, ← Nat.mul_assoc]
    have : 2 * v' ≥ v := by omega
    calc
      v ≤ 2 * v' := this
      _ ≤ 2 * (r.2.1.card * 2 ^ (a + b)) := Nat.mul_le_mul_left 2 hvB
      _ = r.2.1.card * 2 ^ (a + b) * 2 := by ring

/-- **MNSW Richness Lemma (Two-Sided Randomized / `BPP`):**
If `M : X → Y → Bool` is `(u, v)`-rich (`0 < u`, `0 < v`) and admits a public-coin randomized
`[a, b]` protocol `P` with two-sided error `≤ p / q` satisfying `4 * p ≤ q` and
`4 * p * d * Fintype.card X ≤ q * n * u` (with `0 < q`, `0 < n`), then there exists a nearly
`1`-monochromatic rectangle `A × B` with:
- `u ≤ A.card * 2 ^ (a + 2)`,
- `v ≤ B.card * 2 ^ (a + b + 2)`, and
- `d * |{(x, y) ∈ A × B : M x y = false}| ≤ n * |{(x, y) ∈ A × B : M x y = true}|`. -/
theorem mnsw_richness_lemma_two_sided {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {M : X → Y → Bool} {u v a b R p q n d : Nat}
    (hRich : IsRich M u v) (hu : 0 < u) (hv : 0 < v) (hq : 0 < q) (hn : 0 < n)
    (hErr : 4 * p ≤ q) (hDens : 4 * p * d * Fintype.card X ≤ q * n * u)
    (P : AsymTotalRandProto X Y Bool a b R) (hP : P.HasErrorLe M p q) :
    ∃ (A : Finset X) (B : Finset Y),
      d * ((A ×ˢ B).filter fun xy => M xy.1 xy.2 = false).card ≤
        n * ((A ×ˢ B).filter fun xy => M xy.1 xy.2 = true).card ∧
      u ≤ A.card * 2 ^ (a + 2) ∧
      v ≤ B.card * 2 ^ (a + b + 2) := by
  classical
  -- Select `v` rich columns `V` and `u` ones `U y` per column `y ∈ V`.
  obtain ⟨V, hVsub, hVcard⟩ := Finset.exists_subset_card_eq hRich
  have hUex : ∀ y : Y, ∃ U : Finset X,
      (y ∈ V → U ⊆ Finset.univ.filter (fun x : X => M x y = true) ∧ U.card = u) := by
    intro y
    by_cases hy : y ∈ V
    · have hyu : u ≤ (Finset.univ.filter fun x : X => M x y = true).card :=
        (Finset.mem_filter.mp (hVsub hy)).2
      obtain ⟨U, hUs, hUc⟩ := Finset.exists_subset_card_eq hyu
      exact ⟨U, fun _ => ⟨hUs, hUc⟩⟩
    · exact ⟨∅, fun h => False.elim (hy h)⟩
  choose U hU using hUex
  let S : Finset (X × Y) := (Finset.univ ×ˢ V).filter fun xy => xy.1 ∈ U xy.2
  have hScard : S.card = u * v := by
    have hpart : S.card = ∑ y ∈ V, (S.filter fun xy => xy.2 = y).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨x, y⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, S, Finset.mem_product,
          Finset.mem_univ, true_and]
        constructor
        · intro h; exact ⟨y, h.1, ⟨h, rfl⟩⟩
        · rintro ⟨_, _, h, _⟩; exact h
      · intro y1 _ y2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro xy h1 h2
        simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    rw [hpart]
    have heq : ∑ y ∈ V, (S.filter fun xy => xy.2 = y).card = ∑ y ∈ V, (U y).card := by
      apply Finset.sum_congr rfl; intro y hy
      refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
      · intro xy hxy
        simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, true_and] at hxy
        rw [← hxy.2]; exact hxy.1.2
      · intro xy1 h1 xy2 h2 h
        simp only [Finset.mem_filter] at h1 h2; exact Prod.ext h (h1.2.trans h2.2.symm)
      · intro x hx; exact ⟨(x, y), by simp [S, hy, hx], rfl⟩
    rw [heq]
    calc
      ∑ y ∈ V, (U y).card = ∑ _y ∈ V, u := Finset.sum_congr rfl (fun y hy => (hU y hy).2)
      _ = V.card * u := by simp
      _ = u * v := by rw [hVcard, Nat.mul_comm]
  -- Bound combined weighted false negatives on `S` and false positives on `univ ×ˢ V`.
  let fn (c : Fin R) : Nat := (S.filter fun xy => (P.proto c).eval xy.1 xy.2 = false).card
  let fp (c : Fin R) : Nat :=
    ((Finset.univ ×ˢ V).filter fun xy =>
      M xy.1 xy.2 = false ∧ (P.proto c).eval xy.1 xy.2 = true).card
  have hsum_fn : (∑ c : Fin R, fn c) * q ≤ p * R * (u * v) := by
    have hswap : ∑ c : Fin R, fn c = ∑ xy ∈ S, P.errCount M xy.1 xy.2 := by
      simp only [fn, AsymTotalRandProto.errCount, Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro xy hxy
      have hM : M xy.1 xy.2 = true := by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hxy
        exact (Finset.mem_filter.mp ((hU xy.2 hxy.1).1 hxy.2)).2
      apply Finset.sum_congr rfl; intro c _
      rw [hM]; cases (P.proto c).eval xy.1 xy.2 <;> simp
    rw [hswap, Finset.sum_mul]
    calc
      ∑ xy ∈ S, P.errCount M xy.1 xy.2 * q
          ≤ ∑ _xy ∈ S, p * R := Finset.sum_le_sum (fun xy _ => hP xy.1 xy.2)
      _ = S.card * (p * R) := by simp
      _ = p * R * (u * v) := by rw [hScard, Nat.mul_comm]
  have hsum_fp : (∑ c : Fin R, fp c) * q ≤ p * R * (Fintype.card X * v) := by
    have hswap : ∑ c : Fin R, fp c ≤ ∑ xy ∈ Finset.univ ×ˢ V, P.errCount M xy.1 xy.2 := by
      simp only [fp, AsymTotalRandProto.errCount, Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum; intro xy _
      apply Finset.sum_le_sum; intro c _
      cases hM : M xy.1 xy.2 <;> cases (P.proto c).eval xy.1 xy.2 <;> simp
    calc
      (∑ c : Fin R, fp c) * q
          ≤ (∑ xy ∈ Finset.univ ×ˢ V, P.errCount M xy.1 xy.2) * q :=
            Nat.mul_le_mul_right q hswap
      _ = ∑ xy ∈ Finset.univ ×ˢ V, P.errCount M xy.1 xy.2 * q := Finset.sum_mul _ _ _
      _ ≤ ∑ _xy ∈ Finset.univ ×ˢ V, p * R := Finset.sum_le_sum (fun xy _ => hP xy.1 xy.2)
      _ = ((Finset.univ : Finset X) ×ˢ V).card * (p * R) := by simp
      _ = p * R * (Fintype.card X * v) := by
          rw [Finset.card_product, Finset.card_univ, hVcard, Nat.mul_comm]
  -- Pick a single coin `cStar` with `2 * (n * fn cStar + d * fp cStar) ≤ n * u * v`.
  have hcomb : 2 * (∑ c : Fin R, (n * fn c + d * fp c)) * q ≤ R * (n * u * v) * q := by
    have hlin : ∑ c : Fin R, (n * fn c + d * fp c) =
        n * (∑ c : Fin R, fn c) + d * (∑ c : Fin R, fp c) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hlin]
    have h1 : 2 * n * ((∑ c : Fin R, fn c) * q) ≤ 2 * n * (p * R * (u * v)) :=
      Nat.mul_le_mul_left _ hsum_fn
    have h2 : 2 * d * ((∑ c : Fin R, fp c) * q) ≤ 2 * d * (p * R * (Fintype.card X * v)) :=
      Nat.mul_le_mul_left _ hsum_fp
    have h3 : 4 * p * (n * u * v) ≤ q * (n * u * v) := Nat.mul_le_mul_right _ hErr
    have h4 : 4 * p * d * Fintype.card X * v ≤ q * n * u * v := Nat.mul_le_mul_right v hDens
    have h5 : 2 * (2 * n * (p * R * (u * v)) + 2 * d * (p * R * (Fintype.card X * v))) ≤
        2 * (R * (n * u * v) * q) := by
      calc
        2 * (2 * n * (p * R * (u * v)) + 2 * d * (p * R * (Fintype.card X * v)))
            = R * (4 * p * (n * u * v)) + R * (4 * p * d * Fintype.card X * v) := by ring
        _ ≤ R * (q * (n * u * v)) + R * (q * n * u * v) :=
            Nat.add_le_add (Nat.mul_le_mul_left R h3) (Nat.mul_le_mul_left R h4)
        _ = 2 * (R * (n * u * v) * q) := by ring
    have h6 : 2 * (n * (∑ c : Fin R, fn c) + d * (∑ c : Fin R, fp c)) * q =
        2 * n * ((∑ c : Fin R, fn c) * q) + 2 * d * ((∑ c : Fin R, fp c) * q) := by ring
    omega
  have hcomb' : ∑ c : Fin R, (2 * (n * fn c + d * fp c)) ≤ Fintype.card (Fin R) * (n * u * v) := by
    rw [Fintype.card_fin, ← Finset.mul_sum]
    exact Nat.le_of_mul_le_mul_right hcomb hq
  obtain ⟨cStar, hcStar⟩ :=
    exists_le_of_sum_le_mul (fun c : Fin R => 2 * (n * fn c + d * fp c)) (n * u * v)
      (by rw [Fintype.card_fin]; exact P.hR) hcomb'
  -- Work with the deterministic protocol `Q := P.proto cStar` restricted to `Finset.univ × V`.
  let Q := P.proto cStar
  let L := protoRects Q Finset.univ V
  let goodRect (r : Finset X × Finset Y × Bool) : Prop :=
    r.2.2 = true ∧
    d * ((r.1 ×ˢ r.2.1).filter fun xy => M xy.1 xy.2 = false).card ≤
      n * ((r.1 ×ˢ r.2.1).filter fun xy => M xy.1 xy.2 = true).card
  -- Bound `S`-entries landing in corrupted `1`-leaves of `L`.
  let badRect (r : Finset X × Finset Y × Bool) : Bool :=
    r.2.2 && !decide (d * ((r.1 ×ˢ r.2.1).filter fun xy => M xy.1 xy.2 = false).card ≤
      n * ((r.1 ×ˢ r.2.1).filter fun xy => M xy.1 xy.2 = true).card)
  let badS : Nat := (L.map fun r =>
    if badRect r then ((r.1 ×ˢ r.2.1).filter fun xy => xy ∈ S).card else 0).sum
  let goodS : Nat := (L.map fun r =>
    if decide (goodRect r) then ((r.1 ×ˢ r.2.1).filter fun xy => xy ∈ S).card else 0).sum
  have hnbad : n * badS ≤ d * fp cStar := by
    have hfp_eq : fp cStar = (L.map fun r =>
        ((r.1 ×ˢ r.2.1).filter fun xy =>
          M xy.1 xy.2 = false ∧ Q.eval xy.1 xy.2 = true).card).sum := by
      exact (protoRects_sum_filter
        (fun xy : X × Y => M xy.1 xy.2 = false ∧ Q.eval xy.1 xy.2 = true)
        Q Finset.univ V).symm
    rw [hfp_eq]
    have hmul_sum : ∀ (M' : List (Finset X × Finset Y × Bool)) (k : Nat)
        (g : Finset X × Finset Y × Bool → Nat),
        k * (M'.map g).sum = (M'.map fun r => k * g r).sum := by
      intro M' k g; induction M' with
      | nil => simp
      | cons hd tl ih => simp [Nat.mul_add, ih]
    rw [hmul_sum, hmul_sum]
    have hterm : ∀ r ∈ L,
        n * (if badRect r then ((r.1 ×ˢ r.2.1).filter fun xy => xy ∈ S).card else 0) ≤
        d * ((r.1 ×ˢ r.2.1).filter fun xy =>
          M xy.1 xy.2 = false ∧ Q.eval xy.1 xy.2 = true).card := by
      intro r hr
      by_cases hb : badRect r = true
      · simp only [hb, ↓reduceIte]
        have hbr := Bool.and_eq_true_iff.mp hb
        have hgt : n * ((r.1 ×ˢ r.2.1).filter fun xy => M xy.1 xy.2 = true).card <
            d * ((r.1 ×ˢ r.2.1).filter fun xy => M xy.1 xy.2 = false).card := by
          have hnot := hbr.2
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hnot
          exact hnot
        have hSsub : ((r.1 ×ˢ r.2.1).filter fun xy => xy ∈ S).card ≤
            ((r.1 ×ˢ r.2.1).filter fun xy => M xy.1 xy.2 = true).card := by
          apply Finset.card_le_card; intro xy hxy
          simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, true_and] at hxy ⊢
          exact ⟨hxy.1, (Finset.mem_filter.mp ((hU xy.2 hxy.2.1).1 hxy.2.2)).2⟩
        have hFPe : ((r.1 ×ˢ r.2.1).filter fun xy => M xy.1 xy.2 = false).card =
            ((r.1 ×ˢ r.2.1).filter fun xy =>
              M xy.1 xy.2 = false ∧ Q.eval xy.1 xy.2 = true).card := by
          congr 1; ext xy
          simp only [Finset.mem_filter]
          constructor
          · intro h
            have hQ := protoRects_eval_agree Q Finset.univ V r hr xy.1 (Finset.mem_product.mp h.1).1
              xy.2 (Finset.mem_product.mp h.1).2
            exact ⟨h.1, h.2, by rw [hQ, hbr.1]⟩
          · intro h; exact ⟨h.1, h.2.1⟩
        rw [← hFPe]
        exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left n hSsub) hgt)
      · simp [hb]
    have hlist_le : ∀ {α : Type} (M' : List α) (f g : α → Nat),
        (∀ x ∈ M', f x ≤ g x) → (M'.map f).sum ≤ (M'.map g).sum := by
      intro α M' f g hle
      induction M' with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hle hd List.mem_cons_self)
            (ih fun x hx => hle x (List.mem_cons_of_mem hd hx))
    exact hlist_le L _ _ hterm
  -- Every `S`-entry is either a false negative (`Q = false`), in a bad `1`-leaf, or in a good `1`-leaf.
  have hScov : u * v ≤ goodS + badS + fn cStar := by
    have hSsum : ((L.map fun r => ((r.1 ×ˢ r.2.1).filter fun xy => xy ∈ S).card).sum) = u * v := by
      have htot := protoRects_sum_filter (fun xy : X × Y => xy ∈ S) Q Finset.univ V
      have hfilt : ((Finset.univ ×ˢ V).filter fun xy : X × Y => xy ∈ S) = S := by
        ext xy
        simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, true_and]
        tauto
      rw [hfilt, hScard] at htot
      exact htot
    have hFNsum : fn cStar = (L.map fun r =>
        if r.2.2 = false then ((r.1 ×ˢ r.2.1).filter fun xy => xy ∈ S).card else 0).sum := by
      have htot := protoRects_sum_filter
        (fun xy : X × Y => xy ∈ S ∧ Q.eval xy.1 xy.2 = false) Q Finset.univ V
      have hfn_eq : ((Finset.univ ×ˢ V).filter fun xy : X × Y =>
          xy ∈ S ∧ Q.eval xy.1 xy.2 = false) =
          S.filter fun xy => Q.eval xy.1 xy.2 = false := by
        ext xy
        simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, true_and]
        tauto
      rw [hfn_eq] at htot
      dsimp only [fn]
      rw [← htot]
      have hmap_eq : ∀ r ∈ L,
          ((r.1 ×ˢ r.2.1).filter fun xy : X × Y =>
            xy ∈ S ∧ Q.eval xy.1 xy.2 = false).card =
          if r.2.2 = false then ((r.1 ×ˢ r.2.1).filter fun xy => xy ∈ S).card else 0 := by
        intro r hr
        cases hout : r.2.2 with
        | false =>
            simp only [↓reduceIte]
            congr 1; ext xy
            simp only [Finset.mem_filter]
            constructor
            · intro h; exact ⟨h.1, h.2.1⟩
            · intro h
              have hQ := protoRects_eval_agree Q Finset.univ V r hr xy.1
                (Finset.mem_product.mp h.1).1 xy.2 (Finset.mem_product.mp h.1).2
              exact ⟨h.1, h.2, by rw [hQ, hout]⟩
        | true =>
            simp only [Bool.true_eq_false, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro xy hxy
            have hQ := protoRects_eval_agree Q Finset.univ V r hr xy.1
              (Finset.mem_product.mp hxy).1 xy.2 (Finset.mem_product.mp hxy).2
            simp [hQ, hout]
      have hlist_eq : ∀ {α : Type} (M' : List α) (f g : α → Nat),
          (∀ x ∈ M', f x = g x) → (M'.map f).sum = (M'.map g).sum := by
        intro α M' f g heq; induction M' with
        | nil => simp
        | cons hd tl ih =>
            simp only [List.map_cons, List.sum_cons]
            rw [heq hd List.mem_cons_self, ih fun x hx => heq x (List.mem_cons_of_mem hd hx)]
      exact hlist_eq L _ _ hmap_eq
    rw [← hSsum, hFNsum]
    have hadd : ∀ {α : Type} (M' : List α) (f g h : α → Nat),
        (∀ x ∈ M', f x ≤ g x + h x) → (M'.map f).sum ≤ (M'.map g).sum + (M'.map h).sum := by
      intro α M' f g h hle; induction M' with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 := hle hd List.mem_cons_self
          have h2 := ih fun x hx => hle x (List.mem_cons_of_mem hd hx)
          omega
    have h1 := hadd L
      (fun r => ((r.1 ×ˢ r.2.1).filter fun xy => xy ∈ S).card)
      (fun r =>
        (if decide (goodRect r) then ((r.1 ×ˢ r.2.1).filter fun xy => xy ∈ S).card else 0) +
        (if badRect r then ((r.1 ×ˢ r.2.1).filter fun xy => xy ∈ S).card else 0))
      (fun r => if r.2.2 = false then ((r.1 ×ˢ r.2.1).filter fun xy => xy ∈ S).card else 0)
      (fun r _ => by
        rcases r with ⟨A, B, out⟩
        cases out with
        | false => simp [goodRect, badRect]
        | true =>
            by_cases hgd : d * ((A ×ˢ B).filter fun xy => M xy.1 xy.2 = false).card ≤
                n * ((A ×ˢ B).filter fun xy => M xy.1 xy.2 = true).card
            · simp [goodRect, badRect, hgd]
            · simp [goodRect, badRect, hgd])
    have h2 : (L.map fun r =>
        (if decide (goodRect r) then ((r.1 ×ˢ r.2.1).filter fun xy => xy ∈ S).card else 0) +
        (if badRect r then ((r.1 ×ˢ r.2.1).filter fun xy => xy ∈ S).card else 0)).sum =
        goodS + badS := by
      have hsplit_sum : ∀ {α : Type} (M' : List α) (f g : α → Nat),
          (M'.map fun x => f x + g x).sum = (M'.map f).sum + (M'.map g).sum := by
        intro α M' f g; induction M' with
        | nil => simp
        | cons hd tl ih => simp [ih]; omega
      exact hsplit_sum L _ _
    omega
  -- From `2 * (n * fn cStar + d * fp cStar) ≤ n * u * v` and `n * badS ≤ d * fp cStar`, get `2 * goodS ≥ u * v`.
  have hgoodS_ge : u * v ≤ 2 * goodS := by
    have hmul : 2 * n * (fn cStar + badS) ≤ n * (u * v) := by
      have hlin : 2 * n * (fn cStar + badS) = 2 * (n * fn cStar + n * badS) := by ring
      have hrhs : n * (u * v) = n * u * v := by ring
      omega
    have hfb : 2 * (fn cStar + badS) ≤ u * v := by
      have : n * (2 * (fn cStar + badS)) ≤ n * (u * v) := by
        have hcom : n * (2 * (fn cStar + badS)) = 2 * n * (fn cStar + badS) := by ring
        omega
      exact Nat.le_of_mul_le_mul_left this hn
    omega
  -- Translate `goodS` into a per-column count of `x ∈ U y` covered by a good rectangle.
  let goodX (y : Y) : Finset X :=
    (U y).filter fun x => ∃ r ∈ L, goodRect r ∧ x ∈ r.1 ∧ y ∈ r.2.1
  have hgoodS_le_cols : goodS ≤ ∑ y ∈ V, (goodX y).card := by
    have hsub : goodS ≤ ((Finset.univ ×ˢ V).filter fun xy =>
        xy ∈ S ∧ ∃ r ∈ L, goodRect r ∧ xy.1 ∈ r.1 ∧ xy.2 ∈ r.2.1).card := by
      have htot := protoRects_sum_filter
        (fun xy : X × Y => xy ∈ S ∧ ∃ r ∈ L, goodRect r ∧ xy.1 ∈ r.1 ∧ xy.2 ∈ r.2.1)
        Q Finset.univ V
      rw [← htot]
      have hlist_le : ∀ {α : Type} (M' : List α) (f g : α → Nat),
          (∀ x ∈ M', f x ≤ g x) → (M'.map f).sum ≤ (M'.map g).sum := by
        intro α M' f g hle; induction M' with
        | nil => simp
        | cons hd tl ih =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (hle hd List.mem_cons_self)
              (ih fun x hx => hle x (List.mem_cons_of_mem hd hx))
      apply hlist_le L; intro r hr
      by_cases hgr : goodRect r
      · simp only [decide_eq_true hgr, ↓reduceIte]
        apply Finset.card_le_card; intro xy hxy
        simp only [Finset.mem_filter] at hxy ⊢
        exact ⟨hxy.1, hxy.2, r, hr, hgr, (Finset.mem_product.mp hxy.1).1,
          (Finset.mem_product.mp hxy.1).2⟩
      · simp [hgr]
    have hpart : ((Finset.univ ×ˢ V).filter fun xy =>
        xy ∈ S ∧ ∃ r ∈ L, goodRect r ∧ xy.1 ∈ r.1 ∧ xy.2 ∈ r.2.1).card =
        ∑ y ∈ V, (goodX y).card := by
      let T := (Finset.univ ×ˢ V).filter fun xy =>
        xy ∈ S ∧ ∃ r ∈ L, goodRect r ∧ xy.1 ∈ r.1 ∧ xy.2 ∈ r.2.1
      have hp : T.card = ∑ y ∈ V, (T.filter fun xy => xy.2 = y).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext ⟨x, y⟩
          simp only [Finset.mem_biUnion, Finset.mem_filter, T, Finset.mem_product,
            Finset.mem_univ, true_and]
          constructor
          · intro h; exact ⟨y, h.1, ⟨h, rfl⟩⟩
          · rintro ⟨_, _, h, _⟩; exact h
        · intro y1 _ y2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro xy h1 h2
          simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
      rw [hp]
      apply Finset.sum_congr rfl; intro y hy
      refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
      · intro xy hxy
        simp only [Finset.mem_filter, T, S, goodX, Finset.mem_product, Finset.mem_univ,
          true_and] at hxy ⊢
        rw [← hxy.2]; exact ⟨hxy.1.2.1.2, hxy.1.2.2⟩
      · intro xy1 h1 xy2 h2 h
        simp only [Finset.mem_filter] at h1 h2; exact Prod.ext h (h1.2.trans h2.2.symm)
      · intro x hx
        simp only [goodX, Finset.mem_filter] at hx
        refine ⟨(x, y), ?_, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ x, hy⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ x, hy⟩, hx.1⟩,
              hx.2⟩,
            rfl⟩
    omega
  -- At least `v / 4` columns `y ∈ V` satisfy `u ≤ 4 * (goodX y).card`.
  let GCols := V.filter fun y => u ≤ 4 * (goodX y).card
  have hGCols_card : v ≤ 4 * GCols.card := by
    by_contra hlt
    have hlt' : 4 * GCols.card < v := by omega
    have hsplit : ∑ y ∈ V, 4 * (goodX y).card =
        ∑ y ∈ GCols, 4 * (goodX y).card + ∑ y ∈ V \ GCols, 4 * (goodX y).card := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have h1 : ∑ y ∈ GCols, 4 * (goodX y).card ≤ GCols.card * (4 * u) := by
      calc
        _ ≤ ∑ _y ∈ GCols, 4 * u := by
            apply Finset.sum_le_sum; intro y hy
            have hyV : y ∈ V := (Finset.mem_filter.mp hy).1
            have hle : (goodX y).card ≤ (U y).card := Finset.card_le_card (Finset.filter_subset _ _)
            rw [(hU y hyV).2] at hle; omega
        _ = GCols.card * (4 * u) := by simp
    have h2 : ∑ y ∈ V \ GCols, 4 * (goodX y).card ≤ (V \ GCols).card * (u - 1) := by
      calc
        _ ≤ ∑ _y ∈ V \ GCols, (u - 1) := by
            apply Finset.sum_le_sum; intro y hy
            rw [Finset.mem_sdiff] at hy
            have hnot : ¬ (u ≤ 4 * (goodX y).card) := fun h =>
              hy.2 (Finset.mem_filter.mpr ⟨hy.1, h⟩)
            omega
        _ = (V \ GCols).card * (u - 1) := by simp
    have hle_tot : 4 * (∑ y ∈ V, (goodX y).card) ≤
        GCols.card * (4 * u) + (V \ GCols).card * (u - 1) := by
      rw [Finset.mul_sum, hsplit]; omega
    have hsdiff_le : (V \ GCols).card ≤ v := by
      rw [← hVcard]; exact Finset.card_le_card Finset.sdiff_subset
    have h3 : (V \ GCols).card * (u - 1) ≤ v * u :=
      Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le u 1)) (Nat.mul_le_mul_right u hsdiff_le)
    have h4 : GCols.card * (4 * u) < v * u := by
      have : GCols.card * (4 * u) = (4 * GCols.card) * u := by ring
      rw [this]; exact Nat.mul_lt_mul_of_pos_right hlt' hu
    have h5 : 2 * (u * v) ≤ 4 * (∑ y ∈ V, (goodX y).card) := by omega
    have h6 : v * u = u * v := Nat.mul_comm v u
    omega
  -- Apply `exists_rect_from_good_cols` with `u' = (u + 3) / 4`, `v' = (v + 3) / 4`.
  let u' := (u + 3) / 4
  let v' := (v + 3) / 4
  have hu'p : 0 < u' := by omega
  have hv'p : 0 < v' := by omega
  have hv'_le : v' ≤ GCols.card := by omega
  have hcol : ∀ y ∈ GCols,
      u' ≤ (Finset.univ.filter fun x : X =>
        ∃ r ∈ L, goodRect r ∧ x ∈ r.1 ∧ y ∈ r.2.1).card := by
    intro y hy
    have hyu : u ≤ 4 * (goodX y).card := (Finset.mem_filter.mp hy).2
    have hle : u' ≤ (goodX y).card := by omega
    refine Nat.le_trans hle (Finset.card_le_card ?_)
    intro x hx
    simp only [goodX, Finset.mem_filter] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.2⟩
  obtain ⟨r, _hr, hgr, huA, hvB⟩ :=
    exists_rect_from_good_cols Q Finset.univ V goodRect GCols (Finset.filter_subset _ _)
      hv'_le hu'p hv'p hcol
  refine ⟨r.1, r.2.1, hgr.2, ?_, ?_⟩
  · have hpow : 2 ^ (a + 2) = 4 * 2 ^ a := by rw [Nat.pow_add]; ring
    rw [hpow]
    have : 4 * u' ≥ u := by omega
    calc
      u ≤ 4 * u' := this
      _ ≤ 4 * (r.1.card * 2 ^ a) := Nat.mul_le_mul_left 4 huA
      _ = r.1.card * (4 * 2 ^ a) := by ring
  · have hpow : 2 ^ (a + b + 2) = 4 * 2 ^ (a + b) := by rw [Nat.pow_add]; ring
    rw [hpow]
    have : 4 * v' ≥ v := by omega
    calc
      v ≤ 4 * v' := this
      _ ≤ 4 * (r.2.1.card * 2 ^ (a + b)) := Nat.mul_le_mul_left 4 hvB
      _ = r.2.1.card * (4 * 2 ^ (a + b)) := by ring

end PNP.MNSW98AsymmetricCommCore
