/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MYZ25DensityRestoringCore
import PNP.DeterministicQueryLiftingCore
import PNP.MNSW98AsymmetricCommCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointer Chasing `PC_k`, Exact-Round Padding, & `DS(Π)` Protocol Decomposition (`MYZ '25`)

This module formalizes the `k`-step pointer chasing problem `PC_k`, bounded-round deterministic
communication trees with exact-round padding, and the Decomposition and Sampling Markov tree
`DS(Π)` (`Algorithm 1` and `Lemma 11`) from Xinyu Mao, Guangxu Yang, and Jiapeng Zhang
(*Gadgetless Lifting Beats Round Elimination: Improved Lower Bounds for Pointer Chasing*, *16th ITCS*,
LIPIcs Vol. 325, pp. 75:1–75:14, 2025, `https://doi.org/10.4230/LIPIcs.ITCS.2025.75`):

1. **`k`-Step Pointer Chasing (`pcPtr`, `pcFn`, `Definition 1`):**
   - Defines `pcPtr start r fA fB` on `XDom n n = Fin n → Fin n` and the Boolean parity function
     `pcFn hn k fA fB := decide ((pcPtr ⟨0, hn⟩ k fA fB).val % 2 = 1)`.
2. **Round Complexity, Exact-Round Padding, & `[P2-MYZ25-CATCH-2]` Witness (`Section 2`):**
   - Defines `roundsUsed`, `ExactCont`, and `HasExactRounds` on `DetCommProtocol`, proves
     `hasExactRounds_ccCost_ge` (`r ≤ π.ccCost`), and constructs `padToExactRounds` padding any
     `(≤ r)`-round protocol to exact `r` rounds (`CC' ≤ CC + r`, and `≤ 2 · CC` when `r ≤ CC`).
   - Proves `pc20_n3_oneRound_fiveBit_counterexample`: at `n = 3, k = 20`, a 1-round `5`-bit
     `AsymDetProto` (and `6`-bit `DetCommProtocol`) computes `PC_{20}` with `100%` accuracy and
     `< 19 = k - 1` communication bits, confirming why `+ Ω(k)` requires exact `(k - 1)` rounds.
3. **`DS(Π)` Decomposition & Sampling Tree (`Algorithm 1`, `[MYZ25-E2]`, `[P2-MYZ25-CATCH-1]`):**
   - Maintains explicit `aliveA, aliveB` vs. `fixedA, fixedB` coordinate lists (`[P2-MYZ25-CATCH-1]`)
     inside `DSState n` and triggers the parity-fixing split whenever the active player either
     switches owner OR arrives at a leaf (`[MYZ25-E2]`).
   - Builds the finite weighted decomposition tree `DSTree n` (`dsBuild`, `runDS`) and proves
     exact partition-of-unity conservation (`dsLeaves_partition_count`, `dsLeaves_weight_sum`).
4. **Loop Invariants `(♦, ♣, ♥, ♠)` (`myz25_lemma11_loop_invariant`, `Section 4`):**
   - Proves all four `Lemma 11` invariants across `dsBuild` for `n ≥ 2` (`[MYZ25-E3]`):
     `(♦)` leaf rectangle agreement with `π.eval`, `(♣)` `MYZDense` on `aliveA, aliveB`,
     `(♥)` constant values on `fixedA, fixedB` complementary to `aliveA, aliveB`, and
     `(♠)` constant pointer `pcPtr ⟨0, hn⟩ (st.r - 1) fA fB = st.z`, together with the exact
     round-`k` leaf parity orientation (`z_{k-1} ∈ aliveA` for odd `k`, `z_{k-1} ∈ aliveB` for
     even `k`) when `bad = false`.

## References

- Xinyu Mao, Guangxu Yang, and Jiapeng Zhang (2025), *Gadgetless Lifting Beats Round Elimination:
  Improved Lower Bounds for Pointer Chasing*, *16th ITCS*, LIPIcs Vol. 325, pp. 75:1–75:14,
  `https://doi.org/10.4230/LIPIcs.ITCS.2025.75`.
- Noam Nisan and Avi Wigderson (1991), *Rounds in communication complexity revisited*, *23rd ACM STOC*,
  pp. 419–429, `doi:10.1145/103418.103463`.
- Amir Yehudayoff (2020), *Pointer chasing via triangular discrimination*, *Combinatorics, Probability
  and Computing* 29(4):485–494, `doi:10.1017/S0963548320000085`.
-/

set_option autoImplicit false

namespace PNP.MYZ25PointerChasingProtocolCore

open PNP.TreeCPDensityCore
open PNP.DeterministicQueryLiftingCore
open PNP.MNSW98AsymmetricCommCore
open PNP.MYZ25DensityRestoringCore

/-! ## Section 1: `k`-Step Pointer Chasing `PC_k` (`Definition 1`) -/

/-- Recursive `r`-step pointer `pt_r(fA, fB)` starting at `start : Fin n`:
`pt_0 = start`, `pt_{2m+1} = fA(pt_{2m})`, `pt_{2m+2} = fB(pt_{2m+1})`. -/
def pcPtr {n : Nat} (start : Fin n) : Nat → XDom n n → XDom n n → Fin n
  | 0, _, _ => start
  | r + 1, fA, fB =>
      if r % 2 = 0 then fA (pcPtr start r fA fB) else fB (pcPtr start r fA fB)

/-- Base case `pcPtr start 0 fA fB = start`. -/
@[simp] theorem pcPtr_zero {n : Nat} (start : Fin n) (fA fB : XDom n n) :
    pcPtr start 0 fA fB = start := rfl

/-- Odd-step unfolding (`r` even, so `r + 1` odd): Alice evaluates `fA (pcPtr start r fA fB)`. -/
theorem pcPtr_succ_even {n : Nat} (start : Fin n) {r : Nat} (hr : r % 2 = 0)
    (fA fB : XDom n n) :
    pcPtr start (r + 1) fA fB = fA (pcPtr start r fA fB) := by
  simp [pcPtr, hr]

/-- Even-step unfolding (`r` odd, so `r + 1` even): Bob evaluates `fB (pcPtr start r fA fB)`. -/
theorem pcPtr_succ_odd {n : Nat} (start : Fin n) {r : Nat} (hr : r % 2 = 1)
    (fA fB : XDom n n) :
    pcPtr start (r + 1) fA fB = fB (pcPtr start r fA fB) := by
  have hne : r % 2 ≠ 0 := by omega
  simp [pcPtr, hne]

/-- The `k`-step pointer chasing Boolean function `PC_k(fA, fB) := pt_k(fA, fB) mod 2`
(`true` iff odd). -/
def pcFn {n : Nat} (hn : 0 < n) (k : Nat) (fA fB : XDom n n) : Bool :=
  decide ((pcPtr ⟨0, hn⟩ k fA fB).val % 2 = 1)

/-- Parity evaluation of `pcFn` in terms of `pcPtr`. -/
theorem pcFn_eq_decide {n : Nat} (hn : 0 < n) (k : Nat) (fA fB : XDom n n) :
    pcFn hn k fA fB = decide ((pcPtr ⟨0, hn⟩ k fA fB).val % 2 = 1) := rfl

/-! ## Section 2: Protocol Rounds, Exact-Round Padding, & `[P2-MYZ25-CATCH-2]` -/

/-- Number of alternating rounds used by a `DetCommProtocol` starting from turn `turn`
(a leaf uses `0` rounds; an initial wrong-owner node counts an implicit empty first round). -/
def roundsUsed {X Y α : Type} : Turn → DetCommProtocol X Y α → Nat
  | _, .leaf _ => 0
  | .alice, .alice _ l r => max 1 (max (roundsUsed .alice l) (roundsUsed .alice r))
  | .alice, .bob _ l r => 1 + max 1 (max (roundsUsed .bob l) (roundsUsed .bob r))
  | .bob, .bob _ l r => max 1 (max (roundsUsed .bob l) (roundsUsed .bob r))
  | .bob, .alice _ l r => 1 + max 1 (max (roundsUsed .alice l) (roundsUsed .alice r))

/-- Continuation invariant inside an exact-round protocol: currently inside `turn`'s round with
`s` future round switches remaining before reaching a leaf. -/
def ExactCont {X Y α : Type} : Turn → Nat → DetCommProtocol X Y α → Prop
  | _, 0, .leaf _ => True
  | _, _ + 1, .leaf _ => False
  | .alice, s, .alice _ l r => ExactCont .alice s l ∧ ExactCont .alice s r
  | .alice, 0, .bob _ _ _ => False
  | .alice, s + 1, .bob _ l r => ExactCont .bob s l ∧ ExactCont .bob s r
  | .bob, s, .bob _ l r => ExactCont .bob s l ∧ ExactCont .bob s r
  | .bob, 0, .alice _ _ _ => False
  | .bob, s + 1, .alice _ l r => ExactCont .alice s l ∧ ExactCont .alice s r

/-- `HasExactRounds turn r π` asserts that every root-to-leaf path in `π` executes exact `r`
alternating communication rounds starting with player `turn` (with `≥ 1` bit per round). -/
def HasExactRounds {X Y α : Type} : Turn → Nat → DetCommProtocol X Y α → Prop
  | _, 0, .leaf _ => True
  | _, 0, .alice _ _ _ => False
  | _, 0, .bob _ _ _ => False
  | _, _ + 1, .leaf _ => False
  | .alice, s + 1, .alice _ l r => ExactCont .alice s l ∧ ExactCont .alice s r
  | .alice, _ + 1, .bob _ _ _ => False
  | .bob, s + 1, .bob _ l r => ExactCont .bob s l ∧ ExactCont .bob s r
  | .bob, _ + 1, .alice _ _ _ => False

private theorem exactCont_alice_alice {X Y α : Type} (s : Nat) (f : X → Bool)
    (l r : DetCommProtocol X Y α) :
    ExactCont .alice s (.alice f l r) ↔ ExactCont .alice s l ∧ ExactCont .alice s r := by
  cases s <;> rfl

private theorem exactCont_bob_bob {X Y α : Type} (s : Nat) (g : Y → Bool)
    (l r : DetCommProtocol X Y α) :
    ExactCont .bob s (.bob g l r) ↔ ExactCont .bob s l ∧ ExactCont .bob s r := by
  cases s <;> rfl

/-- Any continuation with `s` future round switches has communication cost at least `s`. -/
theorem exactCont_ccCost_ge {X Y α : Type} :
    ∀ (turn : Turn) (s : Nat) (π : DetCommProtocol X Y α),
      ExactCont turn s π → s ≤ π.ccCost
  | _, 0, .leaf _, _ => Nat.zero_le _
  | _, _ + 1, .leaf _, h => False.elim h
  | .alice, s, .alice f l r, h => by
      rw [exactCont_alice_alice] at h
      have hl := exactCont_ccCost_ge .alice s l h.1
      dsimp only [DetCommProtocol.ccCost]
      omega
  | .alice, 0, .bob _ _ _, h => False.elim h
  | .alice, s + 1, .bob _ l _, h => by
      dsimp only [ExactCont] at h
      have hl := exactCont_ccCost_ge .bob s l h.1
      dsimp only [DetCommProtocol.ccCost]
      omega
  | .bob, s, .bob g l r, h => by
      rw [exactCont_bob_bob] at h
      have hl := exactCont_ccCost_ge .bob s l h.1
      dsimp only [DetCommProtocol.ccCost]
      omega
  | .bob, 0, .alice _ _ _, h => False.elim h
  | .bob, s + 1, .alice _ l _, h => by
      dsimp only [ExactCont] at h
      have hl := exactCont_ccCost_ge .alice s l h.1
      dsimp only [DetCommProtocol.ccCost]
      omega

/-- Every exact `r`-round protocol has communication cost at least `r` (`[P2-MYZ25-CATCH-2]`). -/
theorem hasExactRounds_ccCost_ge {X Y α : Type} :
    ∀ (turn : Turn) (r : Nat) (π : DetCommProtocol X Y α),
      HasExactRounds turn r π → r ≤ π.ccCost
  | _, 0, .leaf _, _ => Nat.zero_le _
  | _, 0, .alice _ _ _, h => False.elim h
  | _, 0, .bob _ _ _, h => False.elim h
  | _, _ + 1, .leaf _, h => False.elim h
  | .alice, s + 1, .alice _ l _, h => by
      dsimp only [HasExactRounds] at h
      have hl := exactCont_ccCost_ge .alice s l h.1
      dsimp only [DetCommProtocol.ccCost]
      omega
  | .alice, _ + 1, .bob _ _ _, h => False.elim h
  | .bob, s + 1, .bob _ l _, h => by
      dsimp only [HasExactRounds] at h
      have hl := exactCont_ccCost_ge .bob s l h.1
      dsimp only [DetCommProtocol.ccCost]
      omega
  | .bob, _ + 1, .alice _ _ _, h => False.elim h

/-- General bound `roundsUsed turn π ≤ π.ccCost + 1`, tightened to `≤ π.ccCost` when the root
node belongs to `turn`. -/
theorem roundsUsed_le_ccCost {X Y α : Type} :
    ∀ (turn : Turn) (π : DetCommProtocol X Y α),
      roundsUsed turn π ≤ π.ccCost + 1 ∧
      ((∀ a, π ≠ .leaf a) →
        ((turn = .alice → ∀ g l r, π ≠ .bob g l r) ∧
         (turn = .bob → ∀ f l r, π ≠ .alice f l r)) →
        roundsUsed turn π ≤ π.ccCost)
  | _, .leaf a => by
      refine ⟨Nat.zero_le _, fun hne _ => False.elim (hne a rfl)⟩
  | .alice, .alice _ l r => by
      have ihl := roundsUsed_le_ccCost .alice l
      have ihr := roundsUsed_le_ccCost .alice r
      dsimp only [roundsUsed, DetCommProtocol.ccCost]
      refine ⟨by omega, fun _ _ => by omega⟩
  | .alice, .bob g l r => by
      have ihl := roundsUsed_le_ccCost .bob l
      have ihr := roundsUsed_le_ccCost .bob r
      dsimp only [roundsUsed, DetCommProtocol.ccCost]
      refine ⟨by omega, fun _ hroot => False.elim (hroot.1 rfl g l r rfl)⟩
  | .bob, .bob _ l r => by
      have ihl := roundsUsed_le_ccCost .bob l
      have ihr := roundsUsed_le_ccCost .bob r
      dsimp only [roundsUsed, DetCommProtocol.ccCost]
      refine ⟨by omega, fun _ _ => by omega⟩
  | .bob, .alice f l r => by
      have ihl := roundsUsed_le_ccCost .alice l
      have ihr := roundsUsed_le_ccCost .alice r
      dsimp only [roundsUsed, DetCommProtocol.ccCost]
      refine ⟨by omega, fun _ hroot => False.elim (hroot.2 rfl f l r rfl)⟩

/-- Helper chain of `m` dummy `1`-bit alternating rounds starting with `turn` outputting `out`. -/
def dummyRounds {X Y α : Type} : Turn → Nat → α → DetCommProtocol X Y α
  | _, 0, out => .leaf out
  | .alice, m + 1, out =>
      .alice (fun _ => false) (dummyRounds .bob m out) (dummyRounds .bob m out)
  | .bob, m + 1, out =>
      .bob (fun _ => false) (dummyRounds .alice m out) (dummyRounds .alice m out)

/-- `dummyRounds` preserves constant evaluation `out`. -/
theorem dummyRounds_eval {X Y α : Type} :
    ∀ (turn : Turn) (m : Nat) (out : α) (x : X) (y : Y),
      (dummyRounds turn m out).eval x y = out
  | _, 0, _, _, _ => rfl
  | .alice, m + 1, out, x, y => by
      dsimp only [dummyRounds, DetCommProtocol.eval]
      exact dummyRounds_eval .bob m out x y
  | .bob, m + 1, out, x, y => by
      dsimp only [dummyRounds, DetCommProtocol.eval]
      exact dummyRounds_eval .alice m out x y

/-- `dummyRounds turn m out` has communication cost `m`. -/
theorem dummyRounds_ccCost {X Y α : Type} :
    ∀ (turn : Turn) (m : Nat) (out : α),
      (dummyRounds (X := X) (Y := Y) turn m out).ccCost = m
  | _, 0, _ => rfl
  | .alice, m + 1, out => by
      simp [dummyRounds, DetCommProtocol.ccCost, dummyRounds_ccCost (X := X) (Y := Y) .bob m out]
  | .bob, m + 1, out => by
      simp [dummyRounds, DetCommProtocol.ccCost, dummyRounds_ccCost (X := X) (Y := Y) .alice m out]

/-- `dummyRounds turn (s + 1) out` satisfies `HasExactRounds turn (s + 1)`. -/
theorem dummyRounds_exactRounds {X Y α : Type} :
    ∀ (turn : Turn) (m : Nat) (out : α),
      ExactCont turn.other m (dummyRounds (X := X) (Y := Y) turn m out) ∧
      HasExactRounds turn m (dummyRounds (X := X) (Y := Y) turn m out)
  | .alice, 0, _ => ⟨trivial, trivial⟩
  | .bob, 0, _ => ⟨trivial, trivial⟩
  | .alice, m + 1, out => by
      have ih := dummyRounds_exactRounds (X := X) (Y := Y) .bob m out
      dsimp only [Turn.other, dummyRounds, ExactCont, HasExactRounds] at ih ⊢
      exact ⟨⟨ih.1, ih.1⟩, ⟨ih.1, ih.1⟩⟩
  | .bob, m + 1, out => by
      have ih := dummyRounds_exactRounds (X := X) (Y := Y) .alice m out
      dsimp only [Turn.other, dummyRounds, ExactCont, HasExactRounds] at ih ⊢
      exact ⟨⟨ih.1, ih.1⟩, ⟨ih.1, ih.1⟩⟩

/-- Pad a continuation subtree `π` inside `turn`'s round to have `s` future round switches. -/
def padCont {X Y α : Type} : Turn → Nat → DetCommProtocol X Y α → DetCommProtocol X Y α
  | turn, s, .leaf out => dummyRounds turn.other s out
  | .alice, s, .alice f l r => .alice f (padCont .alice s l) (padCont .alice s r)
  | .alice, 0, .bob g l r => .bob g l r
  | .alice, s + 1, .bob g l r => .bob g (padCont .bob s l) (padCont .bob s r)
  | .bob, s, .bob g l r => .bob g (padCont .bob s l) (padCont .bob s r)
  | .bob, 0, .alice f l r => .alice f l r
  | .bob, s + 1, .alice f l r => .alice f (padCont .alice s l) (padCont .alice s r)

/-- Pad a protocol `π` with `roundsUsed turn π ≤ r` to an exact `r`-round protocol starting at `turn`. -/
def padToExactRounds {X Y α : Type} :
    Turn → Nat → DetCommProtocol X Y α → DetCommProtocol X Y α
  | _, 0, π => π
  | turn, s + 1, .leaf out => dummyRounds turn (s + 1) out
  | .alice, s + 1, .alice f l r => .alice f (padCont .alice s l) (padCont .alice s r)
  | .alice, s + 1, .bob g l r =>
      .alice (fun _ => false) (padCont .alice s (.bob g l r)) (padCont .alice s (.bob g l r))
  | .bob, s + 1, .bob g l r => .bob g (padCont .bob s l) (padCont .bob s r)
  | .bob, s + 1, .alice f l r =>
      .bob (fun _ => false) (padCont .bob s (.alice f l r)) (padCont .bob s (.alice f l r))

/-- `padCont` preserves evaluation identically on all inputs. -/
theorem padCont_eval {X Y α : Type} :
    ∀ (turn : Turn) (s : Nat) (π : DetCommProtocol X Y α) (x : X) (y : Y),
      (padCont turn s π).eval x y = π.eval x y
  | turn, s, .leaf out, x, y => dummyRounds_eval turn.other s out x y
  | .alice, s, .alice f l r, x, y => by
      dsimp only [padCont, DetCommProtocol.eval]
      cases hfx : f x <;> simp [padCont_eval .alice s]
  | .alice, 0, .bob _ _ _, _, _ => rfl
  | .alice, s + 1, .bob g l r, x, y => by
      dsimp only [padCont, DetCommProtocol.eval]
      cases hgy : g y <;> simp [padCont_eval .bob s]
  | .bob, s, .bob g l r, x, y => by
      dsimp only [padCont, DetCommProtocol.eval]
      cases hgy : g y <;> simp [padCont_eval .bob s]
  | .bob, 0, .alice _ _ _, _, _ => rfl
  | .bob, s + 1, .alice f l r, x, y => by
      dsimp only [padCont, DetCommProtocol.eval]
      cases hfx : f x <;> simp [padCont_eval .alice s]

/-- `padToExactRounds` preserves evaluation identically on all inputs. -/
theorem padToExactRounds_eval {X Y α : Type} :
    ∀ (turn : Turn) (r : Nat) (π : DetCommProtocol X Y α) (x : X) (y : Y),
      (padToExactRounds turn r π).eval x y = π.eval x y
  | _, 0, _, _, _ => rfl
  | turn, s + 1, .leaf out, x, y => dummyRounds_eval turn (s + 1) out x y
  | .alice, s + 1, .alice f l r, x, y => by
      dsimp only [padToExactRounds, DetCommProtocol.eval]
      cases hfx : f x <;> simp [padCont_eval .alice s]
  | .alice, s + 1, .bob g l r, x, y => by
      dsimp only [padToExactRounds, DetCommProtocol.eval]
      exact padCont_eval .alice s (.bob g l r) x y
  | .bob, s + 1, .bob g l r, x, y => by
      dsimp only [padToExactRounds, DetCommProtocol.eval]
      cases hgy : g y <;> simp [padCont_eval .bob s]
  | .bob, s + 1, .alice f l r, x, y => by
      dsimp only [padToExactRounds, DetCommProtocol.eval]
      exact padCont_eval .bob s (.alice f l r) x y

/-- `padCont` enforces `ExactCont` whenever `roundsUsed turn π ≤ s + 1`. -/
theorem padCont_exact {X Y α : Type} :
    ∀ (turn : Turn) (s : Nat) (π : DetCommProtocol X Y α),
      roundsUsed turn π ≤ s + 1 → ExactCont turn s (padCont turn s π)
  | turn, s, .leaf out, _ => by
      dsimp only [padCont]
      have h := (dummyRounds_exactRounds (X := X) (Y := Y) turn.other s out).1
      cases turn <;> simpa [Turn.other] using h
  | .alice, s, .alice f l r, hr => by
      dsimp only [roundsUsed] at hr
      dsimp only [padCont]
      rw [exactCont_alice_alice]
      exact ⟨padCont_exact .alice s l (by omega), padCont_exact .alice s r (by omega)⟩
  | .alice, 0, .bob _ _ _, hr => by
      dsimp only [roundsUsed] at hr
      omega
  | .alice, s + 1, .bob _ l r, hr => by
      dsimp only [roundsUsed] at hr
      have hl := padCont_exact .bob s l (by omega)
      have hrr := padCont_exact .bob s r (by omega)
      exact ⟨hl, hrr⟩
  | .bob, s, .bob g l r, hr => by
      dsimp only [roundsUsed] at hr
      dsimp only [padCont]
      rw [exactCont_bob_bob]
      exact ⟨padCont_exact .bob s l (by omega), padCont_exact .bob s r (by omega)⟩
  | .bob, 0, .alice _ _ _, hr => by
      dsimp only [roundsUsed] at hr
      omega
  | .bob, s + 1, .alice _ l r, hr => by
      dsimp only [roundsUsed] at hr
      have hl := padCont_exact .alice s l (by omega)
      have hrr := padCont_exact .alice s r (by omega)
      exact ⟨hl, hrr⟩

/-- `padToExactRounds turn r π` satisfies `HasExactRounds turn r` whenever `roundsUsed turn π ≤ r`. -/
theorem padToExactRounds_exactRounds {X Y α : Type} :
    ∀ (turn : Turn) (r : Nat) (π : DetCommProtocol X Y α),
      roundsUsed turn π ≤ r → HasExactRounds turn r (padToExactRounds turn r π)
  | _, 0, .leaf _, _ => trivial
  | .alice, 0, .alice _ _ _, hr => by dsimp only [roundsUsed] at hr; omega
  | .alice, 0, .bob _ _ _, hr => by dsimp only [roundsUsed] at hr; omega
  | .bob, 0, .alice _ _ _, hr => by dsimp only [roundsUsed] at hr; omega
  | .bob, 0, .bob _ _ _, hr => by dsimp only [roundsUsed] at hr; omega
  | turn, s + 1, .leaf out, _ => (dummyRounds_exactRounds (X := X) (Y := Y) turn (s + 1) out).2
  | .alice, s + 1, .alice _ l r, hr => by
      dsimp only [roundsUsed] at hr
      exact ⟨padCont_exact .alice s l (by omega), padCont_exact .alice s r (by omega)⟩
  | .alice, s + 1, .bob g l r, hr => by
      dsimp only [roundsUsed] at hr
      have h := padCont_exact .alice s (.bob g l r) (by dsimp only [roundsUsed]; omega)
      exact ⟨h, h⟩
  | .bob, s + 1, .bob _ l r, hr => by
      dsimp only [roundsUsed] at hr
      exact ⟨padCont_exact .bob s l (by omega), padCont_exact .bob s r (by omega)⟩
  | .bob, s + 1, .alice f l r, hr => by
      dsimp only [roundsUsed] at hr
      have h := padCont_exact .bob s (.alice f l r) (by dsimp only [roundsUsed]; omega)
      exact ⟨h, h⟩

/-- Communication cost of `padCont` increases by at most `s`. -/
theorem padCont_ccCost_le {X Y α : Type} :
    ∀ (turn : Turn) (s : Nat) (π : DetCommProtocol X Y α),
      (padCont turn s π).ccCost ≤ π.ccCost + s
  | turn, s, .leaf out => by
      dsimp only [padCont, DetCommProtocol.ccCost]
      rw [dummyRounds_ccCost (X := X) (Y := Y)]
      omega
  | .alice, s, .alice _ l r => by
      have hl := padCont_ccCost_le .alice s l
      have hrr := padCont_ccCost_le .alice s r
      dsimp only [padCont, DetCommProtocol.ccCost]
      omega
  | .alice, 0, .bob _ _ _ => Nat.le_refl _
  | .alice, s + 1, .bob _ l r => by
      have hl := padCont_ccCost_le .bob s l
      have hrr := padCont_ccCost_le .bob s r
      dsimp only [padCont, DetCommProtocol.ccCost]
      omega
  | .bob, s, .bob _ l r => by
      have hl := padCont_ccCost_le .bob s l
      have hrr := padCont_ccCost_le .bob s r
      dsimp only [padCont, DetCommProtocol.ccCost]
      omega
  | .bob, 0, .alice _ _ _ => Nat.le_refl _
  | .bob, s + 1, .alice _ l r => by
      have hl := padCont_ccCost_le .alice s l
      have hrr := padCont_ccCost_le .alice s r
      dsimp only [padCont, DetCommProtocol.ccCost]
      omega

/-- Communication cost of `padToExactRounds turn r π` is at most `π.ccCost + r`. -/
theorem padToExactRounds_ccCost_le {X Y α : Type} :
    ∀ (turn : Turn) (r : Nat) (π : DetCommProtocol X Y α),
      (padToExactRounds turn r π).ccCost ≤ π.ccCost + r
  | _, 0, _ => Nat.le_refl _
  | turn, s + 1, .leaf out => by
      dsimp only [padToExactRounds, DetCommProtocol.ccCost]
      rw [dummyRounds_ccCost (X := X) (Y := Y)]
      omega
  | .alice, s + 1, .alice _ l r => by
      have hl := padCont_ccCost_le .alice s l
      have hrr := padCont_ccCost_le .alice s r
      dsimp only [padToExactRounds, DetCommProtocol.ccCost]
      omega
  | .alice, s + 1, .bob g l r => by
      have h := padCont_ccCost_le .alice s (.bob g l r)
      dsimp only [padToExactRounds]
      have hcc : (DetCommProtocol.alice (fun _ => false)
          (padCont .alice s (DetCommProtocol.bob g l r))
          (padCont .alice s (DetCommProtocol.bob g l r))).ccCost =
          1 + (padCont .alice s (DetCommProtocol.bob g l r)).ccCost := by
        dsimp only [DetCommProtocol.ccCost]
        rw [Nat.max_self, Nat.add_comm]
      rw [hcc]
      omega
  | .bob, s + 1, .bob _ l r => by
      have hl := padCont_ccCost_le .bob s l
      have hrr := padCont_ccCost_le .bob s r
      dsimp only [padToExactRounds, DetCommProtocol.ccCost]
      omega
  | .bob, s + 1, .alice f l r => by
      have h := padCont_ccCost_le .bob s (.alice f l r)
      dsimp only [padToExactRounds]
      have hcc : (DetCommProtocol.bob (fun _ => false)
          (padCont .bob s (DetCommProtocol.alice f l r))
          (padCont .bob s (DetCommProtocol.alice f l r))).ccCost =
          1 + (padCont .bob s (DetCommProtocol.alice f l r)).ccCost := by
        dsimp only [DetCommProtocol.ccCost]
        rw [Nat.max_self, Nat.add_comm]
      rw [hcc]
      omega

private def encodeX3 (fA : XDom 3 3) : Fin 32 :=
  ⟨(fA ⟨0, by decide⟩).val + 3 * (fA ⟨1, by decide⟩).val + 9 * (fA ⟨2, by decide⟩).val, by
    have h0 := (fA ⟨0, by decide⟩).isLt
    have h1 := (fA ⟨1, by decide⟩).isLt
    have h2 := (fA ⟨2, by decide⟩).isLt
    omega⟩

private def decodeX3 (m : Fin 32) : XDom 3 3 := fun i =>
  match i.val with
  | 0 => ⟨m.val % 3, by omega⟩
  | 1 => ⟨(m.val / 3) % 3, by omega⟩
  | _ => ⟨(m.val / 9) % 3, by omega⟩

private theorem decodeX3_encodeX3 (fA : XDom 3 3) : decodeX3 (encodeX3 fA) = fA := by
  funext i
  have h0 := (fA ⟨0, by decide⟩).isLt
  have h1 := (fA ⟨1, by decide⟩).isLt
  have h2 := (fA ⟨2, by decide⟩).isLt
  apply Fin.ext
  rcases i with ⟨iv, hiv⟩
  rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 by omega) with rfl | rfl | rfl
  · simp [decodeX3, encodeX3]; omega
  · simp [decodeX3, encodeX3]; omega
  · simp [decodeX3, encodeX3]; omega

private def sendFinBitsAlice {X Y α : Type} :
    ∀ (b : Nat), (X → Fin (2 ^ b)) → (Fin (2 ^ b) → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, _, cont => cont ⟨0, by decide⟩
  | b + 1, idxOf, cont =>
      .alice
        (fun x => decide (2 ^ b ≤ (idxOf x).val))
        (sendFinBitsAlice b
          (fun x => ⟨if (idxOf x).val < 2 ^ b then (idxOf x).val else 0, by
            split_ifs with h <;> [exact h; exact Nat.one_le_two_pow]⟩)
          (fun lo => cont ⟨lo.val, Nat.lt_of_lt_of_le lo.isLt
            (Nat.pow_le_pow_right (by decide) (Nat.le_succ b))⟩))
        (sendFinBitsAlice b
          (fun x => ⟨if 2 ^ b ≤ (idxOf x).val then (idxOf x).val - 2 ^ b else 0, by
            have hlt := (idxOf x).isLt
            have h2p : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
            split_ifs with h <;> [omega; exact Nat.one_le_two_pow]⟩)
          (fun hi => cont ⟨2 ^ b + hi.val, by
            have h2p : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
            have := hi.isLt; omega⟩))

private theorem sendFinBitsAlice_eval {X Y α : Type} :
    ∀ (b : Nat) (idxOf : X → Fin (2 ^ b)) (cont : Fin (2 ^ b) → DetCommProtocol X Y α)
      (x : X) (y : Y),
      (sendFinBitsAlice b idxOf cont).eval x y = (cont (idxOf x)).eval x y
  | 0, idxOf, cont, x, y => by
      dsimp only [sendFinBitsAlice]
      have h0 : idxOf x = ⟨0, by decide⟩ := Fin.ext (by have := (idxOf x).isLt; omega)
      rw [h0]
  | b + 1, idxOf, cont, x, y => by
      dsimp only [sendFinBitsAlice, DetCommProtocol.eval]
      by_cases h : 2 ^ b ≤ (idxOf x).val
      · simp only [h, decide_true, ↓reduceIte, sendFinBitsAlice_eval]
        congr 2
        apply Fin.ext
        dsimp only
        omega
      · have hf : decide (2 ^ b ≤ (idxOf x).val) = false := decide_eq_false h
        simp only [hf, Bool.false_eq_true, ↓reduceIte, sendFinBitsAlice_eval]
        congr 2
        apply Fin.ext
        dsimp only
        have hlt : (idxOf x).val < 2 ^ b := Nat.lt_of_not_ge h
        simp [hlt]

private theorem sendFinBitsAlice_ccCost_le {X Y α : Type} :
    ∀ (b c : Nat) (idxOf : X → Fin (2 ^ b)) (cont : Fin (2 ^ b) → DetCommProtocol X Y α),
      (∀ v, (cont v).ccCost ≤ c) → (sendFinBitsAlice b idxOf cont).ccCost ≤ b + c
  | 0, c, idxOf, cont, hc => by simpa [sendFinBitsAlice] using hc ⟨0, by decide⟩
  | b + 1, c, idxOf, cont, hc => by
      dsimp only [sendFinBitsAlice, DetCommProtocol.ccCost]
      have h1 := sendFinBitsAlice_ccCost_le b c
        (fun x => ⟨if (idxOf x).val < 2 ^ b then (idxOf x).val else 0, by
          split_ifs with h <;> [exact h; exact Nat.one_le_two_pow]⟩)
        (fun lo => cont ⟨lo.val, Nat.lt_of_lt_of_le lo.isLt
          (Nat.pow_le_pow_right (by decide) (Nat.le_succ b))⟩)
        fun _ => hc _
      have h2 := sendFinBitsAlice_ccCost_le b c
        (fun x => ⟨if 2 ^ b ≤ (idxOf x).val then (idxOf x).val - 2 ^ b else 0, by
          have hlt := (idxOf x).isLt
          have h2p : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
          split_ifs with h <;> [omega; exact Nat.one_le_two_pow]⟩)
        (fun hi => cont ⟨2 ^ b + hi.val, by
          have h2p : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
          have := hi.isLt; omega⟩)
        fun _ => hc _
      omega

/-- **Cold-P2 Catch `[P2-MYZ25-CATCH-2]` Witness (`pc20_n3_oneRound_fiveBit_counterexample`):**
At `n = 3, k = 20`, a `1`-round `5`-bit asymmetric protocol `AsymDetProto ... 5 0 1 .alice`
(and a `6`-bit `DetCommProtocol` with `roundsUsed .alice = 2 ≤ 19`) computes `PC_{20}` with
`100%` accuracy on every input pair `(fA, fB)` using strictly fewer than `k - 1 = 19` bits,
refuting `CC ≥ k - 1` under the weaker "at most `k - 1` rounds" hypothesis. -/
theorem pc20_n3_oneRound_fiveBit_counterexample :
    (∃ P : AsymDetProto (XDom 3 3) (XDom 3 3) Bool 5 0 1 .alice,
      5 < 20 - 1 ∧
      ∀ fA fB, P.eval fA fB = pcFn (by decide : 0 < 3) 20 fA fB) ∧
    (∃ π : DetCommProtocol (XDom 3 3) (XDom 3 3) Bool,
      roundsUsed .alice π ≤ 20 - 1 ∧
      π.ccCost = 6 ∧
      π.ccCost < 20 - 1 ∧
      ∀ fA fB, π.eval fA fB = pcFn (by decide : 0 < 3) 20 fA fB) := by
  refine ⟨⟨.aliceSend encodeX3 (fun m => .leafB (fun fB => pcFn (by decide : 0 < 3) 20 (decodeX3 m) fB)),
    by decide, fun fA fB => ?_⟩, ?_⟩
  · dsimp only [AsymDetProto.eval]
    rw [decodeX3_encodeX3]
  · let π : DetCommProtocol (XDom 3 3) (XDom 3 3) Bool :=
      sendFinBitsAlice 5 encodeX3 fun m =>
        .bob (fun fB => pcFn (by decide : 0 < 3) 20 (decodeX3 m) fB) (.leaf false) (.leaf true)
    have hcc : π.ccCost ≤ 6 := by
      refine sendFinBitsAlice_ccCost_le 5 1 encodeX3 _ fun m => ?_
      simp [DetCommProtocol.ccCost]
    have hge6 : 6 ≤ π.ccCost := by
      have hcost : ∀ (b : Nat) (idxOf : XDom 3 3 → Fin (2 ^ b))
          (cont : Fin (2 ^ b) → DetCommProtocol (XDom 3 3) (XDom 3 3) Bool),
          (∀ v, 1 ≤ (cont v).ccCost) → b + 1 ≤ (sendFinBitsAlice b idxOf cont).ccCost := by
        intro b
        induction b with
        | zero => intro _ cont hc; simpa [sendFinBitsAlice] using hc ⟨0, by decide⟩
        | succ b ih =>
            intro idxOf cont hc
            dsimp only [sendFinBitsAlice, DetCommProtocol.ccCost]
            have h1 := ih
              (fun x => ⟨if (idxOf x).val < 2 ^ b then (idxOf x).val else 0, by
                split_ifs with h <;> [exact h; exact Nat.one_le_two_pow]⟩)
              (fun lo => cont ⟨lo.val, Nat.lt_of_lt_of_le lo.isLt
                (Nat.pow_le_pow_right (by decide) (Nat.le_succ b))⟩)
              fun _ => hc _
            omega
      exact hcost 5 encodeX3 _ fun _ => by simp [DetCommProtocol.ccCost]
    have hrnd : roundsUsed .alice π ≤ 19 := by
      have hrc : ∀ (b : Nat) (idxOf : XDom 3 3 → Fin (2 ^ b))
          (cont : Fin (2 ^ b) → DetCommProtocol (XDom 3 3) (XDom 3 3) Bool),
          (∀ v, roundsUsed .alice (cont v) ≤ 2) → roundsUsed .alice (sendFinBitsAlice b idxOf cont) ≤ 2 := by
        intro b
        induction b with
        | zero => intro _ cont hc; simpa [sendFinBitsAlice] using hc ⟨0, by decide⟩
        | succ b ih =>
            intro idxOf cont hc
            dsimp only [sendFinBitsAlice, roundsUsed]
            have h1 := ih
              (fun x => ⟨if (idxOf x).val < 2 ^ b then (idxOf x).val else 0, by
                split_ifs with h <;> [exact h; exact Nat.one_le_two_pow]⟩)
              (fun lo => cont ⟨lo.val, Nat.lt_of_lt_of_le lo.isLt
                (Nat.pow_le_pow_right (by decide) (Nat.le_succ b))⟩)
              fun _ => hc _
            have h2 := ih
              (fun x => ⟨if 2 ^ b ≤ (idxOf x).val then (idxOf x).val - 2 ^ b else 0, by
                have hlt := (idxOf x).isLt
                have h2p : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
                split_ifs with h <;> [omega; exact Nat.one_le_two_pow]⟩)
              (fun lo => cont ⟨2 ^ b + lo.val, by
                have h2p : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
                have := lo.isLt; omega⟩)
              fun _ => hc _
            omega
      have h2 : roundsUsed .alice π ≤ 2 :=
        hrc 5 encodeX3
          (fun m => .bob (fun fB => pcFn (by decide : 0 < 3) 20 (decodeX3 m) fB)
            (.leaf false) (.leaf true))
          (fun _ => by dsimp only [roundsUsed]; decide)
      omega
    refine ⟨π, hrnd, by omega, by omega, fun fA fB => ?_⟩
    dsimp only [π]
    rw [sendFinBitsAlice_eval]
    dsimp only [DetCommProtocol.eval]
    rw [decodeX3_encodeX3]
    by_cases hp : pcFn (by decide : 0 < 3) 20 fA fB = true <;> simp [hp]

/-! ## Section 3: Decomposition & Sampling Process `DS(Π)` (`Algorithm 1`) -/

/-- State carried by the Decomposition and Sampling process `DS(Π)`, explicitly separating
`aliveA, aliveB` (`MYZDense` active coordinates) from `fixedA, fixedB` (constant coordinates,
repairing `[P2-MYZ25-CATCH-1]`). -/
structure DSState (n : Nat) where
  -- Current pointer-chasing round counter (`1 ≤ r ≤ k`).
  r : Nat
  -- Current nonempty `Nodup` Alice subset `X ⊆ [n]^n`.
  X : List (XDom n n)
  -- Current nonempty `Nodup` Bob subset `Y ⊆ [n]^n`.
  Y : List (XDom n n)
  -- Active (`γ`-dense) Alice coordinates `alive_J_A ⊆ [n]`.
  aliveA : List (Fin n)
  -- Fixed (constant) Alice coordinates `fixed_J_A = [n] \ alive_J_A`.
  fixedA : List (Fin n)
  -- Active (`γ`-dense) Bob coordinates `alive_J_B ⊆ [n]`.
  aliveB : List (Fin n)
  -- Fixed (constant) Bob coordinates `fixed_J_B = [n] \ alive_J_B`.
  fixedB : List (Fin n)
  -- Constant pointer `z_{r-1} = pt_{r-1}(fA, fB)` across `X × Y`.
  z : Fin n
  -- Failure flag raised if a newly fixed pointer falls outside the opponent's alive coordinates.
  bad : Bool

/-- Initial state of `DS(Π)` on `[n]^n × [n]^n` (`r = 1`, `aliveA = aliveB = [n]`, `z = 0`). -/
def dsInitState {n : Nat} (hn : 0 < n) : DSState n :=
  { r := 1
    X := allXDom n n
    Y := allXDom n n
    aliveA := List.finRange n
    fixedA := []
    aliveB := List.finRange n
    fixedB := []
    z := ⟨0, hn⟩
    bad := false }

/-- Finite weighted decomposition tree generated by running `DS(Π)`. -/
inductive DSTree (n : Nat) : Type
  -- Terminal leaf holding final `DSState` and protocol output bit `out`.
  | leaf (st : DSState n) (out : Bool)
  -- Internal node storing parent `st`, round-end indicator `η`, and nonempty child trees.
  | node (st : DSState n) (eta : Bool) (children : List (DSTree n))

/-- Extract the root `DSState` of any `DSTree`. -/
def DSTree.rootState {n : Nat} : DSTree n → DSState n
  | .leaf st _ => st
  | .node st _ _ => st

/-- Flatten all `(st, out)` pairs at leaves of a `DSTree`. -/
def DSTree.leaves {n : Nat} : DSTree n → List (DSState n × Bool)
  | .leaf st out => [(st, out)]
  | .node _ _ cs => cs.flatMap DSTree.leaves

/-- Predicate indicating whether stepping to child protocol `u` terminates player `turn`'s
current alternating round (`[MYZ25-E2]` leaf-arrival trigger included). -/
def isRoundEndChild {X Y α : Type} (turn : Turn) : DetCommProtocol X Y α → Bool
  | .leaf _ => true
  | .alice _ _ _ => match turn with | .alice => false | .bob => true
  | .bob _ _ _ => match turn with | .alice => true | .bob => false

/-- One Alice-step child `DSState n` carved from piece `p`. -/
def dsStepAlice {n : Nat} (st : DSState n) (isEnd : Bool) (p : MYZCarvedPiece n n) : DSState n :=
  { r := if isEnd then st.r + 1 else st.r
    X := p.elems
    Y := st.Y
    aliveA := st.aliveA.filter fun v => decide (v ∉ p.I)
    fixedA := st.fixedA ++ p.I
    aliveB := st.aliveB
    fixedB := st.fixedB
    z := if isEnd then (p.elems.headD p.β) st.z else st.z
    bad := st.bad || (isEnd && decide ((p.elems.headD p.β) st.z ∉ st.aliveB)) }

/-- One Bob-step child `DSState n` carved from piece `p`. -/
def dsStepBob {n : Nat} (st : DSState n) (isEnd : Bool) (p : MYZCarvedPiece n n) : DSState n :=
  { r := if isEnd then st.r + 1 else st.r
    X := st.X
    Y := p.elems
    aliveA := st.aliveA
    fixedA := st.fixedA
    aliveB := st.aliveB.filter fun v => decide (v ∉ p.I)
    fixedB := st.fixedB ++ p.I
    z := if isEnd then (p.elems.headD p.β) st.z else st.z
    bad := st.bad || (isEnd && decide ((p.elems.headD p.β) st.z ∉ st.aliveA)) }

/-- Build `DSTree` children across Alice's density-restoring pieces. -/
def dsPieceChildrenAlice {n : Nat} (st : DSState n) (isEnd : Bool)
    (pieces : List (MYZCarvedPiece n n))
    (buildChild : DSState n → DSTree n) : List (DSTree n) :=
  pieces.map fun p => buildChild (dsStepAlice st isEnd p)

/-- Build `DSTree` children across Bob's density-restoring pieces. -/
def dsPieceChildrenBob {n : Nat} (st : DSState n) (isEnd : Bool)
    (pieces : List (MYZCarvedPiece n n))
    (buildChild : DSState n → DSTree n) : List (DSTree n) :=
  pieces.map fun p => buildChild (dsStepBob st isEnd p)

/-- Expand one Alice protocol branch in `DS(Π)` with round-end parity splitting. -/
def dsBranchAlice {n : Nat} (st : DSState n)
    (Xb : List (XDom n n)) (isEnd : Bool)
    (buildU : DSState n → DSTree n) :
    List (DSTree n) :=
  if Xb.isEmpty then []
  else if isEnd then
    let X0 := Xb.filter fun x => decide ((x st.z).val % 2 = 1) == false
    let X1 := Xb.filter fun x => decide ((x st.z).val % 2 = 1) == true
    let c0 := if X0.isEmpty then [] else
      dsPieceChildrenAlice st true (myzDensityPartition X0 st.aliveA) buildU
    let c1 := if X1.isEmpty then [] else
      dsPieceChildrenAlice st true (myzDensityPartition X1 st.aliveA) buildU
    c0 ++ c1
  else
    dsPieceChildrenAlice st false (myzDensityPartition Xb st.aliveA) buildU

/-- Expand one Bob protocol branch in `DS(Π)` with round-end parity splitting. -/
def dsBranchBob {n : Nat} (st : DSState n)
    (Yb : List (XDom n n)) (isEnd : Bool)
    (buildU : DSState n → DSTree n) :
    List (DSTree n) :=
  if Yb.isEmpty then []
  else if isEnd then
    let Y0 := Yb.filter fun y => decide ((y st.z).val % 2 = 1) == false
    let Y1 := Yb.filter fun y => decide ((y st.z).val % 2 = 1) == true
    let c0 := if Y0.isEmpty then [] else
      dsPieceChildrenBob st true (myzDensityPartition Y0 st.aliveB) buildU
    let c1 := if Y1.isEmpty then [] else
      dsPieceChildrenBob st true (myzDensityPartition Y1 st.aliveB) buildU
    c0 ++ c1
  else
    dsPieceChildrenBob st false (myzDensityPartition Yb st.aliveB) buildU

/-- Build the complete `DSTree n` tracing `DS(Π)` from state `st` on protocol subtree `π`
(`[MYZ25-E2]` leaf-arrival parity trigger included via `isRoundEndChild`). -/
def dsBuild {n : Nat} (st : DSState n) :
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool) → DSTree n
  | .leaf out => .leaf st out
  | .alice part l r =>
      let X0 := st.X.filter fun x => !part x
      let X1 := st.X.filter part
      let eta := isRoundEndChild .alice l || isRoundEndChild .alice r
      .node st eta
        (dsBranchAlice st X0 (isRoundEndChild .alice l) (fun st' => dsBuild st' l) ++
          dsBranchAlice st X1 (isRoundEndChild .alice r) (fun st' => dsBuild st' r))
  | .bob part l r =>
      let Y0 := st.Y.filter fun y => !part y
      let Y1 := st.Y.filter part
      let eta := isRoundEndChild .bob l || isRoundEndChild .bob r
      .node st eta
        (dsBranchBob st Y0 (isRoundEndChild .bob l) (fun st' => dsBuild st' l) ++
          dsBranchBob st Y1 (isRoundEndChild .bob r) (fun st' => dsBuild st' r))
termination_by π => sizeOf π

/-- Run `DS(Π)` from the uniform initial state `dsInitState hn` on `[n]^n × [n]^n`. -/
def runDS {n : Nat} (hn : 0 < n)
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool) : DSTree n :=
  dsBuild (dsInitState hn) π

/-- Count pairs `(x, y) ∈ X × Y` satisfying a Boolean predicate `P`. -/
def rectCount {n : Nat} (P : XDom n n → XDom n n → Bool)
    (X Y : List (XDom n n)) : Nat :=
  (X.map fun x => (Y.filter (P x)).length).sum

/-- `rectCount (fun _ _ => true) X Y = X.length * Y.length`. -/
theorem rectCount_true {n : Nat} (X Y : List (XDom n n)) :
    rectCount (fun _ _ => true) X Y = X.length * Y.length := by
  induction X with
  | nil => simp [rectCount]
  | cons x xs ih =>
      simp only [rectCount, List.map_cons, List.sum_cons, List.filter_true] at ih ⊢
      rw [ih, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem rectCount_filter_split_X {n : Nat} (P : XDom n n → XDom n n → Bool)
    (q : XDom n n → Bool) (X Y : List (XDom n n)) :
    rectCount P (X.filter fun x => !q x) Y + rectCount P (X.filter q) Y = rectCount P X Y := by
  induction X with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [rectCount]
      cases hqx : q x
      · simp only [List.filter_cons, hqx, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons]
        dsimp only [rectCount] at ih
        omega
      · simp only [List.filter_cons, hqx, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons]
        dsimp only [rectCount] at ih
        omega

private theorem rectCount_filter_split_Y {n : Nat} (P : XDom n n → XDom n n → Bool)
    (q : XDom n n → Bool) (X Y : List (XDom n n)) :
    rectCount P X (Y.filter fun y => !q y) + rectCount P X (Y.filter q) = rectCount P X Y := by
  induction X with
  | nil => rfl
  | cons x xs ih =>
      have hY : (Y.filter fun a => P x a && !q a).length + (Y.filter fun a => P x a && q a).length =
          (Y.filter (P x)).length := by
        clear ih
        induction Y with
        | nil => rfl
        | cons y ys ihy =>
            simp only [List.filter_cons]
            cases P x y <;> cases q y <;> simp <;> omega
      dsimp only [rectCount] at ih ⊢
      simp only [List.map_cons, List.sum_cons, List.filter_filter] at ih ⊢
      omega

private theorem rectCount_perm_X {n : Nat} (P : XDom n n → XDom n n → Bool)
    {X₁ X₂ Y : List (XDom n n)} (hperm : X₁.Perm X₂) :
    rectCount P X₁ Y = rectCount P X₂ Y := by
  dsimp only [rectCount]
  exact (hperm.map _).sum_eq

private theorem rectCount_perm_Y {n : Nat} (P : XDom n n → XDom n n → Bool)
    (X : List (XDom n n)) {Y₁ Y₂ : List (XDom n n)} (hperm : Y₁.Perm Y₂) :
    rectCount P X Y₁ = rectCount P X Y₂ := by
  dsimp only [rectCount]
  congr 1
  exact List.map_congr_left fun x _ => (hperm.filter _).length_eq

private theorem rectCount_flatMap_X {n : Nat} (P : XDom n n → XDom n n → Bool)
    (pieces : List (MYZCarvedPiece n n)) (Y : List (XDom n n)) :
    (pieces.map fun p => rectCount P p.elems Y).sum =
      rectCount P (pieces.flatMap MYZCarvedPiece.elems) Y := by
  induction pieces with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, ih]
      clear ih
      induction p.elems with
      | nil => simp [rectCount]
      | cons x xs ihx =>
          simp only [List.cons_append, rectCount, List.map_cons, List.sum_cons] at ihx ⊢
          omega

private theorem rectCount_flatMap_Y {n : Nat} (P : XDom n n → XDom n n → Bool)
    (X : List (XDom n n)) (pieces : List (MYZCarvedPiece n n)) :
    (pieces.map fun p => rectCount P X p.elems).sum =
      rectCount P X (pieces.flatMap MYZCarvedPiece.elems) := by
  induction pieces with
  | nil =>
      induction X with
      | nil => rfl
      | cons x xs ih => simp [rectCount] at ih ⊢
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, ih]
      clear ih
      induction X with
      | nil => simp [rectCount]
      | cons x xs ihx =>
          simp only [rectCount, List.map_cons, List.sum_cons, List.filter_append,
            List.length_append] at ihx ⊢
          omega

private theorem dsPieceChildrenAlice_leaves_count {n : Nat} (P : XDom n n → XDom n n → Bool)
    (st : DSState n) (isEnd : Bool) (Xh : List (XDom n n))
    (hXhnd : Xh.Nodup) (hYnd : st.Y.Nodup) (hAnd : st.aliveA.Nodup) (hBnd : st.aliveB.Nodup)
    (buildU : DSState n → DSTree n)
    (ihu : ∀ st' : DSState n, st'.X.Nodup → st'.Y.Nodup → st'.aliveA.Nodup → st'.aliveB.Nodup →
      ((buildU st').leaves.map fun lo => rectCount P lo.1.X lo.1.Y).sum = rectCount P st'.X st'.Y) :
    ((dsPieceChildrenAlice st isEnd (myzDensityPartition Xh st.aliveA) buildU).flatMap
      DSTree.leaves |>.map fun lo => rectCount P lo.1.X lo.1.Y).sum = rectCount P Xh st.Y := by
  have hpart := myz25_lemma8_density_restoring_partition Xh st.aliveA hXhnd hAnd
  have hperm : List.Perm ((myzDensityPartition Xh st.aliveA).flatMap MYZCarvedPiece.elems) Xh :=
    (List.perm_ext_iff_of_nodup hpart.1 hXhnd).mpr hpart.2.1
  have hrec : ∀ ps : List (MYZCarvedPiece n n), (∀ p ∈ ps, p.elems.Nodup) →
      ((dsPieceChildrenAlice st isEnd ps buildU).flatMap DSTree.leaves |>.map
        fun lo => rectCount P lo.1.X lo.1.Y).sum =
      (ps.map fun p => rectCount P p.elems st.Y).sum := by
    intro ps hps
    induction ps with
    | nil => simp [dsPieceChildrenAlice]
    | cons p ps ihps =>
        simp only [dsPieceChildrenAlice, List.map_cons, List.flatMap_cons, List.map_append,
          List.sum_append, List.sum_cons]
        have hpnd := hps p List.mem_cons_self
        have hc := ihu (dsStepAlice st isEnd p) hpnd hYnd (hAnd.filter _) hBnd
        change ((buildU (dsStepAlice st isEnd p)).leaves.map fun lo =>
          rectCount P lo.1.X lo.1.Y).sum = rectCount P p.elems st.Y at hc
        have hr := ihps fun q hq => hps q (List.mem_cons_of_mem p hq)
        dsimp only [dsPieceChildrenAlice] at hr
        omega
  rw [hrec _ fun p hp => (hpart.2.2.2.1 p hp).2.1, rectCount_flatMap_X]
  exact rectCount_perm_X P hperm

private theorem dsPieceChildrenBob_leaves_count {n : Nat} (P : XDom n n → XDom n n → Bool)
    (st : DSState n) (isEnd : Bool) (Yh : List (XDom n n))
    (hYhnd : Yh.Nodup) (hXnd : st.X.Nodup) (hAnd : st.aliveA.Nodup) (hBnd : st.aliveB.Nodup)
    (buildU : DSState n → DSTree n)
    (ihu : ∀ st' : DSState n, st'.X.Nodup → st'.Y.Nodup → st'.aliveA.Nodup → st'.aliveB.Nodup →
      ((buildU st').leaves.map fun lo => rectCount P lo.1.X lo.1.Y).sum = rectCount P st'.X st'.Y) :
    ((dsPieceChildrenBob st isEnd (myzDensityPartition Yh st.aliveB) buildU).flatMap
      DSTree.leaves |>.map fun lo => rectCount P lo.1.X lo.1.Y).sum = rectCount P st.X Yh := by
  have hpart := myz25_lemma8_density_restoring_partition Yh st.aliveB hYhnd hBnd
  have hperm : List.Perm ((myzDensityPartition Yh st.aliveB).flatMap MYZCarvedPiece.elems) Yh :=
    (List.perm_ext_iff_of_nodup hpart.1 hYhnd).mpr hpart.2.1
  have hrec : ∀ ps : List (MYZCarvedPiece n n), (∀ p ∈ ps, p.elems.Nodup) →
      ((dsPieceChildrenBob st isEnd ps buildU).flatMap DSTree.leaves |>.map
        fun lo => rectCount P lo.1.X lo.1.Y).sum =
      (ps.map fun p => rectCount P st.X p.elems).sum := by
    intro ps hps
    induction ps with
    | nil => simp [dsPieceChildrenBob]
    | cons p ps ihps =>
        simp only [dsPieceChildrenBob, List.map_cons, List.flatMap_cons, List.map_append,
          List.sum_append, List.sum_cons]
        have hpnd := hps p List.mem_cons_self
        have hc := ihu (dsStepBob st isEnd p) hXnd hpnd hAnd (hBnd.filter _)
        change ((buildU (dsStepBob st isEnd p)).leaves.map fun lo =>
          rectCount P lo.1.X lo.1.Y).sum = rectCount P st.X p.elems at hc
        have hr := ihps fun q hq => hps q (List.mem_cons_of_mem p hq)
        dsimp only [dsPieceChildrenBob] at hr
        omega
  rw [hrec _ fun p hp => (hpart.2.2.2.1 p hp).2.1, rectCount_flatMap_Y]
  exact rectCount_perm_Y P st.X hperm

/-- **Partition-of-Unity Conservation for `dsBuild` (`dsBuild_leaves_partition_count`):**
For any Boolean predicate `P` on `XDom n n × XDom n n`, summing `rectCount P L.X L.Y` over all
leaves `(L, out) ∈ (dsBuild st π).leaves` equals `rectCount P st.X st.Y`. -/
theorem dsBuild_leaves_partition_count {n : Nat} (P : XDom n n → XDom n n → Bool) :
    ∀ (π : DetCommProtocol (XDom n n) (XDom n n) Bool) (st : DSState n),
      st.X.Nodup → st.Y.Nodup → st.aliveA.Nodup → st.aliveB.Nodup →
      ((dsBuild st π).leaves.map fun lo => rectCount P lo.1.X lo.1.Y).sum =
        rectCount P st.X st.Y
  | .leaf out, st, _, _, _, _ => by
      simp [dsBuild, DSTree.leaves]
  | .alice part l r, st, hXnd, hYnd, hAnd, hBnd => by
      have hbranch : ∀ (Xb : List (XDom n n)) (isEnd : Bool) (buildU : DSState n → DSTree n),
          Xb.Nodup →
          (∀ st', st'.X.Nodup → st'.Y.Nodup → st'.aliveA.Nodup → st'.aliveB.Nodup →
            ((buildU st').leaves.map fun lo => rectCount P lo.1.X lo.1.Y).sum =
              rectCount P st'.X st'.Y) →
          ((dsBranchAlice st Xb isEnd buildU).flatMap DSTree.leaves |>.map
            fun lo => rectCount P lo.1.X lo.1.Y).sum = rectCount P Xb st.Y := by
        intro Xb isEnd buildU hXbnd ihu
        dsimp only [dsBranchAlice]
        by_cases hEmp : Xb.isEmpty = true
        · have h0 : Xb = [] := List.isEmpty_iff.mp hEmp
          subst h0; simp [rectCount]
        · have hEmpF : Xb.isEmpty = false := Bool.eq_false_iff.mpr hEmp
          simp only [hEmpF, Bool.false_eq_true, ↓reduceIte]
          cases isEnd with
          | false => exact dsPieceChildrenAlice_leaves_count P st false Xb hXbnd hYnd hAnd hBnd buildU ihu
          | true =>
              simp only [↓reduceIte, List.flatMap_append, List.map_append, List.sum_append]
              let X0' := Xb.filter fun x => decide ((x st.z).val % 2 = 1) == false
              let X1' := Xb.filter fun x => decide ((x st.z).val % 2 = 1) == true
              have hc0 : ((if X0'.isEmpty then [] else dsPieceChildrenAlice st true
                  (myzDensityPartition X0' st.aliveA) buildU).flatMap DSTree.leaves |>.map
                    fun lo => rectCount P lo.1.X lo.1.Y).sum = rectCount P X0' st.Y := by
                split_ifs with hE
                · have h0 : X0' = [] := List.isEmpty_iff.mp hE
                  rw [h0]; simp [rectCount]
                · exact dsPieceChildrenAlice_leaves_count P st true X0'
                    (hXbnd.filter _) hYnd hAnd hBnd buildU ihu
              have hc1 : ((if X1'.isEmpty then [] else dsPieceChildrenAlice st true
                  (myzDensityPartition X1' st.aliveA) buildU).flatMap DSTree.leaves |>.map
                    fun lo => rectCount P lo.1.X lo.1.Y).sum = rectCount P X1' st.Y := by
                split_ifs with hE
                · have h0 : X1' = [] := List.isEmpty_iff.mp hE
                  rw [h0]; simp [rectCount]
                · exact dsPieceChildrenAlice_leaves_count P st true X1'
                    (hXbnd.filter _) hYnd hAnd hBnd buildU ihu
              change _ + _ = rectCount P Xb st.Y
              rw [hc0, hc1]
              have hinv : X0' = Xb.filter fun x => !(decide ((x st.z).val % 2 = 1)) := by
                dsimp only [X0']; congr 1; funext x; cases decide ((x st.z).val % 2 = 1) <;> rfl
              have hpos : X1' = Xb.filter fun x => decide ((x st.z).val % 2 = 1) := by
                dsimp only [X1']; congr 1; funext x; cases decide ((x st.z).val % 2 = 1) <;> rfl
              rw [hinv, hpos]
              exact rectCount_filter_split_X P (fun x => decide ((x st.z).val % 2 = 1)) Xb st.Y
      simp only [dsBuild, DSTree.leaves, List.flatMap_append, List.map_append, List.sum_append]
      rw [hbranch _ _ _ (hXnd.filter _) (fun st' h1 h2 h3 h4 =>
        dsBuild_leaves_partition_count P l st' h1 h2 h3 h4)]
      rw [hbranch _ _ _ (hXnd.filter _) (fun st' h1 h2 h3 h4 =>
        dsBuild_leaves_partition_count P r st' h1 h2 h3 h4)]
      exact rectCount_filter_split_X P part st.X st.Y
  | .bob part l r, st, hXnd, hYnd, hAnd, hBnd => by
      have hbranch : ∀ (Yb : List (XDom n n)) (isEnd : Bool) (buildU : DSState n → DSTree n),
          Yb.Nodup →
          (∀ st', st'.X.Nodup → st'.Y.Nodup → st'.aliveA.Nodup → st'.aliveB.Nodup →
            ((buildU st').leaves.map fun lo => rectCount P lo.1.X lo.1.Y).sum =
              rectCount P st'.X st'.Y) →
          ((dsBranchBob st Yb isEnd buildU).flatMap DSTree.leaves |>.map
            fun lo => rectCount P lo.1.X lo.1.Y).sum = rectCount P st.X Yb := by
        intro Yb isEnd buildU hYbnd ihu
        dsimp only [dsBranchBob]
        by_cases hEmp : Yb.isEmpty = true
        · have h0 : Yb = [] := List.isEmpty_iff.mp hEmp
          subst h0
          clear ihu hEmp hYbnd hXnd hYnd hAnd hBnd
          induction st.X with
          | nil => simp [rectCount]
          | cons _ _ ihx => simp [rectCount] at ihx ⊢
        · have hEmpF : Yb.isEmpty = false := Bool.eq_false_iff.mpr hEmp
          simp only [hEmpF, Bool.false_eq_true, ↓reduceIte]
          cases isEnd with
          | false => exact dsPieceChildrenBob_leaves_count P st false Yb hYbnd hXnd hAnd hBnd buildU ihu
          | true =>
              simp only [↓reduceIte, List.flatMap_append, List.map_append, List.sum_append]
              let Y0' := Yb.filter fun y => decide ((y st.z).val % 2 = 1) == false
              let Y1' := Yb.filter fun y => decide ((y st.z).val % 2 = 1) == true
              have hc0 : ((if Y0'.isEmpty then [] else dsPieceChildrenBob st true
                  (myzDensityPartition Y0' st.aliveB) buildU).flatMap DSTree.leaves |>.map
                    fun lo => rectCount P lo.1.X lo.1.Y).sum = rectCount P st.X Y0' := by
                split_ifs with hE
                · have h0 : Y0' = [] := List.isEmpty_iff.mp hE
                  rw [h0]
                  clear ihu hE hEmp hEmpF hYbnd hYnd hAnd hBnd
                  induction st.X with
                  | nil => rfl
                  | cons _ _ ihx => simp [rectCount] at ihx ⊢
                · exact dsPieceChildrenBob_leaves_count P st true Y0'
                    (hYbnd.filter _) hXnd hAnd hBnd buildU ihu
              have hc1 : ((if Y1'.isEmpty then [] else dsPieceChildrenBob st true
                  (myzDensityPartition Y1' st.aliveB) buildU).flatMap DSTree.leaves |>.map
                    fun lo => rectCount P lo.1.X lo.1.Y).sum = rectCount P st.X Y1' := by
                split_ifs with hE
                · have h0 : Y1' = [] := List.isEmpty_iff.mp hE
                  rw [h0]
                  clear ihu hE hEmp hEmpF hYbnd hYnd hAnd hBnd
                  induction st.X with
                  | nil => rfl
                  | cons _ _ ihx => simp [rectCount] at ihx ⊢
                · exact dsPieceChildrenBob_leaves_count P st true Y1'
                    (hYbnd.filter _) hXnd hAnd hBnd buildU ihu
              change _ + _ = rectCount P st.X Yb
              rw [hc0, hc1]
              have hinv : Y0' = Yb.filter fun y => !(decide ((y st.z).val % 2 = 1)) := by
                dsimp only [Y0']; congr 1; funext y; cases decide ((y st.z).val % 2 = 1) <;> rfl
              have hpos : Y1' = Yb.filter fun y => decide ((y st.z).val % 2 = 1) := by
                dsimp only [Y1']; congr 1; funext y; cases decide ((y st.z).val % 2 = 1) <;> rfl
              rw [hinv, hpos]
              exact rectCount_filter_split_Y P (fun y => decide ((y st.z).val % 2 = 1)) st.X Yb
      simp only [dsBuild, DSTree.leaves, List.flatMap_append, List.map_append, List.sum_append]
      rw [hbranch _ _ _ (hYnd.filter _) (fun st' h1 h2 h3 h4 =>
        dsBuild_leaves_partition_count P l st' h1 h2 h3 h4)]
      rw [hbranch _ _ _ (hYnd.filter _) (fun st' h1 h2 h3 h4 =>
        dsBuild_leaves_partition_count P r st' h1 h2 h3 h4)]
      exact rectCount_filter_split_Y P part st.X st.Y

/-- **Top-level Partition Conservation for `runDS` (`dsLeaves_partition_count` & `dsLeaves_weight_sum`):**
Summing `rectCount P L.X L.Y` over all leaves `(L, out)` of `runDS hn π` equals `rectCount P` over
the entire product space `[n]^n × [n]^n`, and leaf weights `L.X.length * L.Y.length` sum to `n ^ (2 * n)`. -/
theorem dsLeaves_partition_count {n : Nat} (hn : 0 < n)
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool)
    (P : XDom n n → XDom n n → Bool) :
    ((runDS hn π).leaves.map fun lo => rectCount P lo.1.X lo.1.Y).sum =
      rectCount P (allXDom n n) (allXDom n n) :=
  dsBuild_leaves_partition_count P π (dsInitState hn)
    (allXDom_nodup n n) (allXDom_nodup n n) (List.nodup_finRange n) (List.nodup_finRange n)

/-- Total leaf weight conservation: `∑_{(L, _) ∈ (runDS hn π).leaves} |L.X| * |L.Y| = n ^ (2 * n)`. -/
theorem dsLeaves_weight_sum {n : Nat} (hn : 0 < n)
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool) :
    ((runDS hn π).leaves.map fun lo => lo.1.X.length * lo.1.Y.length).sum = n ^ (2 * n) := by
  have h := dsLeaves_partition_count hn π (fun _ _ => true)
  have hL : ((runDS hn π).leaves.map fun lo => lo.1.X.length * lo.1.Y.length).sum =
      ((runDS hn π).leaves.map fun lo => rectCount (fun _ _ => true) lo.1.X lo.1.Y).sum := by
    congr 1; apply List.map_congr_left; intro lo _; exact (rectCount_true lo.1.X lo.1.Y).symm
  rw [hL, h, rectCount_true, allXDom_length, ← Nat.pow_add, Nat.two_mul]

/-! ## Section 4: Loop Invariant (`♦, ♣, ♥, ♠`) `myz25_lemma11_loop_invariant` -/

/-- Well-formedness and structural invariants of `DSState n` along `dsBuild`. -/
structure DSStateInv {n : Nat} (hn : 2 ≤ n) (st : DSState n) : Prop where
  -- Nonempty `Nodup` Alice and Bob sets.
  X_ne : st.X ≠ []
  Y_ne : st.Y ≠ []
  X_nd : st.X.Nodup
  Y_nd : st.Y.Nodup
  -- `(♣)` `MYZDense` on active coordinates.
  X_dense : MYZDense st.X st.aliveA
  Y_dense : MYZDense st.Y st.aliveB
  -- `Nodup` and complementarity of `aliveA`/`fixedA` and `aliveB`/`fixedB`.
  aliveA_nd : st.aliveA.Nodup
  fixedA_nd : st.fixedA.Nodup
  aliveB_nd : st.aliveB.Nodup
  fixedB_nd : st.fixedB.Nodup
  compA : ∀ v : Fin n, v ∈ st.aliveA ↔ v ∉ st.fixedA
  compB : ∀ v : Fin n, v ∈ st.aliveB ↔ v ∉ st.fixedB
  -- `(♥)` Coordinates outside `aliveA` (i.e. in `fixedA`) are constant on `st.X` (resp. `st.Y`).
  fixedA_const : ∀ v ∈ st.fixedA, ∃ α : Fin n, ∀ x ∈ st.X, x v = α
  fixedB_const : ∀ v ∈ st.fixedB, ∃ β : Fin n, ∀ y ∈ st.Y, y v = β
  -- `(♠)` Round counter (`st.r ≥ 1`) and constant `(st.r - 1)`-th pointer `st.z`.
  r_pos : 1 ≤ st.r
  ptr_const : ∀ x ∈ st.X, ∀ y ∈ st.Y, pcPtr ⟨0, by omega⟩ (st.r - 1) x y = st.z

/-- Initial state `dsInitState` satisfies `DSStateInv` whenever `2 ≤ n`. -/
theorem dsInitState_inv {n : Nat} (hn : 2 ≤ n) :
    DSStateInv hn (dsInitState (by omega)) := by
  have hXne : allXDom n n ≠ [] := by
    intro h
    have hlen := allXDom_length n n
    rw [h, List.length_nil] at hlen
    have hpos : 0 < n ^ n := Nat.pow_pos (by omega)
    omega
  refine
    { X_ne := hXne
      Y_ne := hXne
      X_nd := allXDom_nodup n n
      Y_nd := allXDom_nodup n n
      X_dense := myzDense_allXDom n n (List.finRange n)
      Y_dense := myzDense_allXDom n n (List.finRange n)
      aliveA_nd := List.nodup_finRange n
      fixedA_nd := List.nodup_nil
      aliveB_nd := List.nodup_finRange n
      fixedB_nd := List.nodup_nil
      compA := fun v => by simp [dsInitState]
      compB := fun v => by simp [dsInitState]
      fixedA_const := fun _ hv => False.elim (List.not_mem_nil hv)
      fixedB_const := fun _ hv => False.elim (List.not_mem_nil hv)
      r_pos := Nat.le_refl 1
      ptr_const := fun _ _ _ _ => rfl }

/-- Predicate on every leaf `(L, out)` of `runDS` capturing all four `Lemma 11` invariants
`(♦, ♣, ♥, ♠)` plus the `[MYZ25-E2]` round-`k` parity orientation for `Claim 13`. -/
def DSLeafInv {n : Nat} (hn : 2 ≤ n) (k : Nat)
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool)
    (L : DSState n) (out : Bool) : Prop :=
  -- `(♦)` Rectangle containment inside leaf `out`.
  (∀ x ∈ L.X, ∀ y ∈ L.Y, π.eval x y = out) ∧
  L.X ≠ [] ∧ L.Y ≠ [] ∧ L.X.Nodup ∧ L.Y.Nodup ∧
  -- `(♣)` Both active coordinate projections are `γ`-dense.
  MYZDense L.X L.aliveA ∧ MYZDense L.Y L.aliveB ∧
  -- `(♥)` Complementary `Nodup` alive/fixed coordinate splits with constant values on `fixedA, fixedB`.
  L.aliveA.Nodup ∧ L.fixedA.Nodup ∧ L.aliveB.Nodup ∧ L.fixedB.Nodup ∧
  (∀ v : Fin n, v ∈ L.aliveA ↔ v ∉ L.fixedA) ∧
  (∀ v : Fin n, v ∈ L.aliveB ↔ v ∉ L.fixedB) ∧
  (∀ v ∈ L.fixedA, ∃ α : Fin n, ∀ x ∈ L.X, x v = α) ∧
  (∀ v ∈ L.fixedB, ∃ β : Fin n, ∀ y ∈ L.Y, y v = β) ∧
  -- `(♠)` `L.r = k` and `pt_{k-1}(fA, fB) = L.z` across `L.X × L.Y`.
  L.r = k ∧
  (∀ x ∈ L.X, ∀ y ∈ L.Y, pcPtr ⟨0, by omega⟩ (k - 1) x y = L.z) ∧
  -- `[MYZ25-E2]` / `[P2-MYZ25-CATCH-1]`: when `L.bad = false`, `L.z` is alive on the round-`k` speaker.
  (L.bad = false → (if k % 2 = 1 then L.z ∈ L.aliveA else L.z ∈ L.aliveB))

private theorem headD_mem_of_ne_nil {α : Type} {l : List α} (d : α) (hne : l ≠ []) :
    l.headD d ∈ l := by
  cases l with
  | nil => contradiction
  | cons _ _ => exact List.mem_cons_self

private theorem dsAliceChild_inv_props {n : Nat} (hn : 2 ≤ n) {st : DSState n}
    (hinv : DSStateInv hn st) {Xh : List (XDom n n)}
    (hXhnd : Xh.Nodup) (hXhsub : ∀ x ∈ Xh, x ∈ st.X)
    {p : MYZCarvedPiece n n} (hp : p ∈ myzDensityPartition Xh st.aliveA)
    (isEnd : Bool)
    (hpar : isEnd = true → ∃ parb : Bool, ∀ x ∈ Xh, decide ((x st.z).val % 2 = 1) = parb)
    (hodd : isEnd = true → st.r % 2 = 1) :
    DSStateInv hn (dsStepAlice st isEnd p) ∧
    (isEnd = true → ∀ x ∈ p.elems, x st.z = (p.elems.headD p.β) st.z) ∧
    (isEnd = true → (dsStepAlice st isEnd p).bad = false →
      (dsStepAlice st isEnd p).z ∈ (dsStepAlice st isEnd p).aliveB) := by
  have hpart := myz25_lemma8_density_restoring_partition Xh st.aliveA hXhnd hinv.aliveA_nd
  obtain ⟨hp_pos, hp_nd, hp_Ind, hp_Isub, hp_Xsub, hp_fix, hp_dense, _, _, _⟩ :=
    hpart.2.2.2.1 p hp
  have hp_ne : p.elems ≠ [] := List.ne_nil_of_length_pos hp_pos
  have hfixA_nd : (st.fixedA ++ p.I).Nodup := by
    rw [List.nodup_append]
    refine ⟨hinv.fixedA_nd, hp_Ind, fun a ha b hb hab => ?_⟩
    subst hab
    exact (hinv.compA a).mp (hp_Isub a hb) ha
  have hcompA : ∀ v : Fin n,
      v ∈ (st.aliveA.filter fun v => decide (v ∉ p.I)) ↔ v ∉ st.fixedA ++ p.I := by
    intro v
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_append, not_or]
    constructor
    · intro ⟨ha, hnotI⟩
      exact ⟨fun hfa => (hinv.compA v).mp ha hfa, hnotI⟩
    · intro ⟨hnfa, hnotI⟩
      exact ⟨(hinv.compA v).mpr hnfa, hnotI⟩
  have hfixA_const : ∀ v ∈ st.fixedA ++ p.I, ∃ α : Fin n, ∀ x ∈ p.elems, x v = α := by
    intro v hv
    rcases List.mem_append.mp hv with hv_old | hv_new
    · obtain ⟨α, hα⟩ := hinv.fixedA_const v hv_old
      exact ⟨α, fun x hx => hα x (hXhsub x (hp_Xsub x hx))⟩
    · exact ⟨p.β v, fun x hx => hp_fix x hx v hv_new⟩
  have hz_const : isEnd = true → ∀ x ∈ p.elems, x st.z = (p.elems.headD p.β) st.z := by
    intro hisEnd
    obtain ⟨parb, hXhpar⟩ := hpar hisEnd
    have hhead_mem : p.elems.headD p.β ∈ p.elems := headD_mem_of_ne_nil p.β hp_ne
    have hz_not_alive : st.z ∉ st.aliveA.filter (fun v => decide (v ∉ p.I)) := by
      intro hzmem
      exact myzDense_parity_impossible hn hp_ne hp_dense hzmem parb
        (fun x hx => hXhpar x (hp_Xsub x hx))
    have hz_fixed_p : st.z ∈ p.I ∨ st.z ∈ st.fixedA := by
      by_cases hza : st.z ∈ st.aliveA
      · left
        by_contra hznotI
        exact hz_not_alive (List.mem_filter.mpr ⟨hza, decide_eq_true hznotI⟩)
      · right
        exact Classical.byContradiction fun hnf => hza ((hinv.compA st.z).mpr hnf)
    rcases hz_fixed_p with hzI | hzFix
    · intro x hx
      rw [hp_fix x hx st.z hzI, hp_fix _ hhead_mem st.z hzI]
    · obtain ⟨α, hα⟩ := hinv.fixedA_const st.z hzFix
      intro x hx
      rw [hα x (hXhsub x (hp_Xsub x hx)), hα _ (hXhsub _ (hp_Xsub _ hhead_mem))]
  refine ⟨{
    X_ne := hp_ne
    Y_ne := hinv.Y_ne
    X_nd := hp_nd
    Y_nd := hinv.Y_nd
    X_dense := hp_dense
    Y_dense := hinv.Y_dense
    aliveA_nd := hinv.aliveA_nd.filter _
    fixedA_nd := hfixA_nd
    aliveB_nd := hinv.aliveB_nd
    fixedB_nd := hinv.fixedB_nd
    compA := hcompA
    compB := hinv.compB
    fixedA_const := hfixA_const
    fixedB_const := hinv.fixedB_const
    r_pos := by
      dsimp only [dsStepAlice]
      cases isEnd
      · exact hinv.r_pos
      · simp only [↓reduceIte]; have := hinv.r_pos; omega
    ptr_const := by
      intro x hx y hy
      dsimp only [dsStepAlice] at hx hy ⊢
      cases isEnd with
      | false => exact hinv.ptr_const x (hXhsub x (hp_Xsub x hx)) y hy
      | true =>
          simp only [↓reduceIte] at hx hy ⊢
          have hr1 : st.r ≥ 1 := hinv.r_pos
          have hr_eq : st.r + 1 - 1 = (st.r - 1) + 1 := by omega
          have heven : (st.r - 1) % 2 = 0 := by have := hodd rfl; omega
          rw [hr_eq, pcPtr_succ_even _ heven]
          rw [hinv.ptr_const x (hXhsub x (hp_Xsub x hx)) y hy]
          exact hz_const rfl x hx }, hz_const, ?_⟩
  intro hisEnd hbadF
  dsimp only [dsStepAlice] at hbadF ⊢
  subst hisEnd
  simp only [↓reduceIte, Bool.true_and, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not] at hbadF ⊢
  exact hbadF.2

private theorem dsBobChild_inv_props {n : Nat} (hn : 2 ≤ n) {st : DSState n}
    (hinv : DSStateInv hn st) {Yh : List (XDom n n)}
    (hYhnd : Yh.Nodup) (hYhsub : ∀ y ∈ Yh, y ∈ st.Y)
    {p : MYZCarvedPiece n n} (hp : p ∈ myzDensityPartition Yh st.aliveB)
    (isEnd : Bool)
    (hpar : isEnd = true → ∃ parb : Bool, ∀ y ∈ Yh, decide ((y st.z).val % 2 = 1) = parb)
    (heven : isEnd = true → st.r % 2 = 0) :
    DSStateInv hn (dsStepBob st isEnd p) ∧
    (isEnd = true → ∀ y ∈ p.elems, y st.z = (p.elems.headD p.β) st.z) ∧
    (isEnd = true → (dsStepBob st isEnd p).bad = false →
      (dsStepBob st isEnd p).z ∈ (dsStepBob st isEnd p).aliveA) := by
  have hpart := myz25_lemma8_density_restoring_partition Yh st.aliveB hYhnd hinv.aliveB_nd
  obtain ⟨hp_pos, hp_nd, hp_Ind, hp_Isub, hp_Ysub, hp_fix, hp_dense, _, _, _⟩ :=
    hpart.2.2.2.1 p hp
  have hp_ne : p.elems ≠ [] := List.ne_nil_of_length_pos hp_pos
  have hfixB_nd : (st.fixedB ++ p.I).Nodup := by
    rw [List.nodup_append]
    refine ⟨hinv.fixedB_nd, hp_Ind, fun a ha b hb hab => ?_⟩
    subst hab
    exact (hinv.compB a).mp (hp_Isub a hb) ha
  have hcompB : ∀ v : Fin n,
      v ∈ (st.aliveB.filter fun v => decide (v ∉ p.I)) ↔ v ∉ st.fixedB ++ p.I := by
    intro v
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_append, not_or]
    constructor
    · intro ⟨hb, hnotI⟩
      exact ⟨fun hfb => (hinv.compB v).mp hb hfb, hnotI⟩
    · intro ⟨hnfb, hnotI⟩
      exact ⟨(hinv.compB v).mpr hnfb, hnotI⟩
  have hfixB_const : ∀ v ∈ st.fixedB ++ p.I, ∃ β : Fin n, ∀ y ∈ p.elems, y v = β := by
    intro v hv
    rcases List.mem_append.mp hv with hv_old | hv_new
    · obtain ⟨β, hβ⟩ := hinv.fixedB_const v hv_old
      exact ⟨β, fun y hy => hβ y (hYhsub y (hp_Ysub y hy))⟩
    · exact ⟨p.β v, fun y hy => hp_fix y hy v hv_new⟩
  have hz_const : isEnd = true → ∀ y ∈ p.elems, y st.z = (p.elems.headD p.β) st.z := by
    intro hisEnd
    obtain ⟨parb, hYhpar⟩ := hpar hisEnd
    have hhead_mem : p.elems.headD p.β ∈ p.elems := headD_mem_of_ne_nil p.β hp_ne
    have hz_not_alive : st.z ∉ st.aliveB.filter (fun v => decide (v ∉ p.I)) := by
      intro hzmem
      exact myzDense_parity_impossible hn hp_ne hp_dense hzmem parb
        (fun y hy => hYhpar y (hp_Ysub y hy))
    have hz_fixed_p : st.z ∈ p.I ∨ st.z ∈ st.fixedB := by
      by_cases hzb : st.z ∈ st.aliveB
      · left
        by_contra hznotI
        exact hz_not_alive (List.mem_filter.mpr ⟨hzb, decide_eq_true hznotI⟩)
      · right
        exact Classical.byContradiction fun hnf => hzb ((hinv.compB st.z).mpr hnf)
    rcases hz_fixed_p with hzI | hzFix
    · intro y hy
      rw [hp_fix y hy st.z hzI, hp_fix _ hhead_mem st.z hzI]
    · obtain ⟨β, hβ⟩ := hinv.fixedB_const st.z hzFix
      intro y hy
      rw [hβ y (hYhsub y (hp_Ysub y hy)), hβ _ (hYhsub _ (hp_Ysub _ hhead_mem))]
  refine ⟨{
    X_ne := hinv.X_ne
    Y_ne := hp_ne
    X_nd := hinv.X_nd
    Y_nd := hp_nd
    X_dense := hinv.X_dense
    Y_dense := hp_dense
    aliveA_nd := hinv.aliveA_nd
    fixedA_nd := hinv.fixedA_nd
    aliveB_nd := hinv.aliveB_nd.filter _
    fixedB_nd := hfixB_nd
    compA := hinv.compA
    compB := hcompB
    fixedA_const := hinv.fixedA_const
    fixedB_const := hfixB_const
    r_pos := by
      dsimp only [dsStepBob]
      cases isEnd
      · exact hinv.r_pos
      · simp only [↓reduceIte]; have := hinv.r_pos; omega
    ptr_const := by
      intro x hx y hy
      dsimp only [dsStepBob] at hx hy ⊢
      cases isEnd with
      | false => exact hinv.ptr_const x hx y (hYhsub y (hp_Ysub y hy))
      | true =>
          simp only [↓reduceIte] at hx hy ⊢
          have hr1 : st.r ≥ 1 := hinv.r_pos
          have hr_eq : st.r + 1 - 1 = (st.r - 1) + 1 := by omega
          have hodd_step : (st.r - 1) % 2 = 1 := by have := heven rfl; omega
          rw [hr_eq, pcPtr_succ_odd _ hodd_step]
          rw [hinv.ptr_const x hx y (hYhsub y (hp_Ysub y hy))]
          exact hz_const rfl y hy }, hz_const, ?_⟩
  intro hisEnd hbadF
  dsimp only [dsStepBob] at hbadF ⊢
  subst hisEnd
  simp only [↓reduceIte, Bool.true_and, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not] at hbadF ⊢
  exact hbadF.2

private theorem dsPieceChildrenAlice_leaves_mono {n : Nat} (st : DSState n) (isEnd : Bool)
    (Xh : List (XDom n n)) (buildU : DSState n → DSTree n)
    (hXhnd : Xh.Nodup) (hXhsub : ∀ x ∈ Xh, x ∈ st.X)
    (hYnd : st.Y.Nodup) (hAnd : st.aliveA.Nodup) (hBnd : st.aliveB.Nodup)
    (ihu : ∀ (st' : DSState n), st'.X.Nodup → st'.Y.Nodup → st'.aliveA.Nodup → st'.aliveB.Nodup →
      ∀ lo ∈ (buildU st').leaves,
        (∀ x ∈ lo.1.X, x ∈ st'.X) ∧ (∀ y ∈ lo.1.Y, y ∈ st'.Y) ∧
        st'.fixedA.length ≤ lo.1.fixedA.length ∧ st'.fixedB.length ≤ lo.1.fixedB.length ∧
        (st'.bad = true → lo.1.bad = true)) :
    ∀ lo ∈ (dsPieceChildrenAlice st isEnd (myzDensityPartition Xh st.aliveA)
      buildU).flatMap DSTree.leaves,
      (∀ x ∈ lo.1.X, x ∈ st.X) ∧ (∀ y ∈ lo.1.Y, y ∈ st.Y) ∧
      st.fixedA.length ≤ lo.1.fixedA.length ∧ st.fixedB.length ≤ lo.1.fixedB.length ∧
      (st.bad = true → lo.1.bad = true) := by
  intro lo hlo
  simp only [List.mem_flatMap, dsPieceChildrenAlice, List.mem_map] at hlo
  rcases hlo with ⟨t', ⟨p, hp, rfl⟩, hlot'⟩
  have hpart := myz25_lemma8_density_restoring_partition Xh st.aliveA hXhnd hAnd
  obtain ⟨_, hp_nd, _, _, hp_Xsub, _, _, _, _, _⟩ := hpart.2.2.2.1 p hp
  have ih := ihu (dsStepAlice st isEnd p) hp_nd hYnd (hAnd.filter _) hBnd lo hlot'
  dsimp only [dsStepAlice] at ih
  refine ⟨fun x hx => hXhsub x (hp_Xsub x (ih.1 x hx)), ih.2.1, ?_, ih.2.2.2.1, ?_⟩
  · have hfa : st.fixedA.length ≤ (st.fixedA ++ p.I).length := by simp
    exact Nat.le_trans hfa ih.2.2.1
  · intro hsb
    apply ih.2.2.2.2
    simp [hsb]

private theorem dsPieceChildrenBob_leaves_mono {n : Nat} (st : DSState n) (isEnd : Bool)
    (Yh : List (XDom n n)) (buildU : DSState n → DSTree n)
    (hYhnd : Yh.Nodup) (hYhsub : ∀ y ∈ Yh, y ∈ st.Y)
    (hXnd : st.X.Nodup) (hAnd : st.aliveA.Nodup) (hBnd : st.aliveB.Nodup)
    (ihu : ∀ (st' : DSState n), st'.X.Nodup → st'.Y.Nodup → st'.aliveA.Nodup → st'.aliveB.Nodup →
      ∀ lo ∈ (buildU st').leaves,
        (∀ x ∈ lo.1.X, x ∈ st'.X) ∧ (∀ y ∈ lo.1.Y, y ∈ st'.Y) ∧
        st'.fixedA.length ≤ lo.1.fixedA.length ∧ st'.fixedB.length ≤ lo.1.fixedB.length ∧
        (st'.bad = true → lo.1.bad = true)) :
    ∀ lo ∈ (dsPieceChildrenBob st isEnd (myzDensityPartition Yh st.aliveB)
      buildU).flatMap DSTree.leaves,
      (∀ x ∈ lo.1.X, x ∈ st.X) ∧ (∀ y ∈ lo.1.Y, y ∈ st.Y) ∧
      st.fixedA.length ≤ lo.1.fixedA.length ∧ st.fixedB.length ≤ lo.1.fixedB.length ∧
      (st.bad = true → lo.1.bad = true) := by
  intro lo hlo
  simp only [List.mem_flatMap, dsPieceChildrenBob, List.mem_map] at hlo
  rcases hlo with ⟨t', ⟨p, hp, rfl⟩, hlot'⟩
  have hpart := myz25_lemma8_density_restoring_partition Yh st.aliveB hYhnd hBnd
  obtain ⟨_, hp_nd, _, _, hp_Ysub, _, _, _, _, _⟩ := hpart.2.2.2.1 p hp
  have ih := ihu (dsStepBob st isEnd p) hXnd hp_nd hAnd (hBnd.filter _) lo hlot'
  dsimp only [dsStepBob] at ih
  refine ⟨ih.1, fun y hy => hYhsub y (hp_Ysub y (ih.2.1 y hy)), ih.2.2.1, ?_, ?_⟩
  · have hfb : st.fixedB.length ≤ (st.fixedB ++ p.I).length := by simp
    exact Nat.le_trans hfb ih.2.2.2.1
  · intro hsb
    apply ih.2.2.2.2
    simp [hsb]

/-- Monotonicity of rectangle inclusion, fixed-coordinate counts, and `bad` flags from any
node `st` to every leaf `(L, out)` of `dsBuild st π`. -/
theorem dsBuild_leaves_mono {n : Nat} :
    ∀ (π : DetCommProtocol (XDom n n) (XDom n n) Bool) (st : DSState n),
      st.X.Nodup → st.Y.Nodup → st.aliveA.Nodup → st.aliveB.Nodup →
      ∀ lo ∈ (dsBuild st π).leaves,
        (∀ x ∈ lo.1.X, x ∈ st.X) ∧
        (∀ y ∈ lo.1.Y, y ∈ st.Y) ∧
        st.fixedA.length ≤ lo.1.fixedA.length ∧
        st.fixedB.length ≤ lo.1.fixedB.length ∧
        (st.bad = true → lo.1.bad = true)
  | .leaf out, st, _, _, _, _, lo, hlo => by
      simp only [dsBuild, DSTree.leaves, List.mem_singleton] at hlo
      subst hlo
      exact ⟨fun _ hx => hx, fun _ hy => hy, Nat.le_refl _, Nat.le_refl _, fun hb => hb⟩
  | .alice part l r, st, hXnd, hYnd, hAnd, hBnd, lo, hlo => by
      have hbranch : ∀ (Xb : List (XDom n n)) (isEnd : Bool) (buildU : DSState n → DSTree n),
          Xb.Nodup → (∀ x ∈ Xb, x ∈ st.X) →
          (∀ (st' : DSState n), st'.X.Nodup → st'.Y.Nodup → st'.aliveA.Nodup → st'.aliveB.Nodup →
            ∀ lo' ∈ (buildU st').leaves,
              (∀ x ∈ lo'.1.X, x ∈ st'.X) ∧ (∀ y ∈ lo'.1.Y, y ∈ st'.Y) ∧
              st'.fixedA.length ≤ lo'.1.fixedA.length ∧ st'.fixedB.length ≤ lo'.1.fixedB.length ∧
              (st'.bad = true → lo'.1.bad = true)) →
          ∀ lo' ∈ (dsBranchAlice st Xb isEnd buildU).flatMap DSTree.leaves,
            (∀ x ∈ lo'.1.X, x ∈ st.X) ∧ (∀ y ∈ lo'.1.Y, y ∈ st.Y) ∧
            st.fixedA.length ≤ lo'.1.fixedA.length ∧ st.fixedB.length ≤ lo'.1.fixedB.length ∧
            (st.bad = true → lo'.1.bad = true) := by
        intro Xb isEnd buildU hXbnd hXbsub ihu lo' hlo'
        dsimp only [dsBranchAlice] at hlo'
        by_cases hEmp : Xb.isEmpty = true
        · simp [hEmp] at hlo'
        · have hEmpF : Xb.isEmpty = false := Bool.eq_false_iff.mpr hEmp
          simp only [hEmpF, Bool.false_eq_true, ↓reduceIte] at hlo'
          cases isEnd with
          | false =>
              exact dsPieceChildrenAlice_leaves_mono st false Xb buildU hXbnd hXbsub hYnd hAnd hBnd ihu lo' hlo'
          | true =>
              simp only [↓reduceIte, List.flatMap_append, List.mem_append] at hlo'
              rcases hlo' with h0 | h1
              · split_ifs at h0 with hE0
                · cases h0
                · exact dsPieceChildrenAlice_leaves_mono st true _ buildU
                    (hXbnd.filter _) (fun x hx => hXbsub x (List.mem_filter.mp hx).1)
                    hYnd hAnd hBnd ihu lo' h0
              · split_ifs at h1 with hE1
                · cases h1
                · exact dsPieceChildrenAlice_leaves_mono st true _ buildU
                    (hXbnd.filter _) (fun x hx => hXbsub x (List.mem_filter.mp hx).1)
                    hYnd hAnd hBnd ihu lo' h1
      rw [dsBuild, DSTree.leaves, List.flatMap_append, List.mem_append] at hlo
      rcases hlo with hl | hr
      · exact hbranch _ _ _ (hXnd.filter _)
          (fun x hx => (List.mem_filter.mp hx).1) (dsBuild_leaves_mono l) lo hl
      · exact hbranch _ _ _ (hXnd.filter _)
          (fun x hx => (List.mem_filter.mp hx).1) (dsBuild_leaves_mono r) lo hr
  | .bob part l r, st, hXnd, hYnd, hAnd, hBnd, lo, hlo => by
      have hbranch : ∀ (Yb : List (XDom n n)) (isEnd : Bool) (buildU : DSState n → DSTree n),
          Yb.Nodup → (∀ y ∈ Yb, y ∈ st.Y) →
          (∀ (st' : DSState n), st'.X.Nodup → st'.Y.Nodup → st'.aliveA.Nodup → st'.aliveB.Nodup →
            ∀ lo' ∈ (buildU st').leaves,
              (∀ x ∈ lo'.1.X, x ∈ st'.X) ∧ (∀ y ∈ lo'.1.Y, y ∈ st'.Y) ∧
              st'.fixedA.length ≤ lo'.1.fixedA.length ∧ st'.fixedB.length ≤ lo'.1.fixedB.length ∧
              (st'.bad = true → lo'.1.bad = true)) →
          ∀ lo' ∈ (dsBranchBob st Yb isEnd buildU).flatMap DSTree.leaves,
            (∀ x ∈ lo'.1.X, x ∈ st.X) ∧ (∀ y ∈ lo'.1.Y, y ∈ st.Y) ∧
            st.fixedA.length ≤ lo'.1.fixedA.length ∧ st.fixedB.length ≤ lo'.1.fixedB.length ∧
            (st.bad = true → lo'.1.bad = true) := by
        intro Yb isEnd buildU hYbnd hYbsub ihu lo' hlo'
        dsimp only [dsBranchBob] at hlo'
        by_cases hEmp : Yb.isEmpty = true
        · simp [hEmp] at hlo'
        · have hEmpF : Yb.isEmpty = false := Bool.eq_false_iff.mpr hEmp
          simp only [hEmpF, Bool.false_eq_true, ↓reduceIte] at hlo'
          cases isEnd with
          | false =>
              exact dsPieceChildrenBob_leaves_mono st false Yb buildU hYbnd hYbsub hXnd hAnd hBnd ihu lo' hlo'
          | true =>
              simp only [↓reduceIte, List.flatMap_append, List.mem_append] at hlo'
              rcases hlo' with h0 | h1
              · split_ifs at h0 with hE0
                · cases h0
                · exact dsPieceChildrenBob_leaves_mono st true _ buildU
                    (hYbnd.filter _) (fun y hy => hYbsub y (List.mem_filter.mp hy).1)
                    hXnd hAnd hBnd ihu lo' h0
              · split_ifs at h1 with hE1
                · cases h1
                · exact dsPieceChildrenBob_leaves_mono st true _ buildU
                    (hYbnd.filter _) (fun y hy => hYbsub y (List.mem_filter.mp hy).1)
                    hXnd hAnd hBnd ihu lo' h1
      rw [dsBuild, DSTree.leaves, List.flatMap_append, List.mem_append] at hlo
      rcases hlo with hl | hr
      · exact hbranch _ _ _ (hYnd.filter _)
          (fun y hy => (List.mem_filter.mp hy).1) (dsBuild_leaves_mono l) lo hl
      · exact hbranch _ _ _ (hYnd.filter _)
          (fun y hy => (List.mem_filter.mp hy).1) (dsBuild_leaves_mono r) lo hr

private theorem dsBuild_leaf_inv_aux {n : Nat} (hn : 2 ≤ n) (k : Nat) :
    ∀ (π : DetCommProtocol (XDom n n) (XDom n n) Bool) (s : Nat) (st : DSState n)
      (atBoundary : Bool),
      DSStateInv hn st →
      (match π with
       | .leaf _ => st.r = k ∧ s = 0 ∧ atBoundary = true
       | .alice _ _ _ => st.r % 2 = 1 ∧ st.r + s + 1 = k ∧ ExactCont .alice s π
       | .bob _ _ _ => st.r % 2 = 0 ∧ st.r + s + 1 = k ∧ ExactCont .bob s π) →
      (atBoundary = true → st.bad = false →
        if st.r % 2 = 1 then st.z ∈ st.aliveA else st.z ∈ st.aliveB) →
      ∀ lo ∈ (dsBuild st π).leaves,
        DSLeafInv hn k π lo.1 lo.2
  | .leaf out, s, st, atBoundary, hinv, hpos, hbound, lo, hlo => by
      rcases hpos with ⟨hrk, _, hatb⟩
      simp only [dsBuild, DSTree.leaves, List.mem_singleton] at hlo
      subst hlo
      refine ⟨fun _ _ _ _ => rfl, hinv.X_ne, hinv.Y_ne, hinv.X_nd, hinv.Y_nd,
        hinv.X_dense, hinv.Y_dense, hinv.aliveA_nd, hinv.fixedA_nd, hinv.aliveB_nd, hinv.fixedB_nd,
        hinv.compA, hinv.compB, hinv.fixedA_const, hinv.fixedB_const, hrk, ?_, ?_⟩
      · intro x hx y hy
        simpa [hrk] using hinv.ptr_const x hx y hy
      · intro hbadF
        have hb := hbound hatb hbadF
        simpa [hrk] using hb
  | .alice part l r, s, st, _, hinv, hpos, _, lo, hlo => by
      rcases hpos with ⟨hodd, hreq, hex⟩
      rw [exactCont_alice_alice] at hex
      have hbranch : ∀ (u : DetCommProtocol (XDom n n) (XDom n n) Bool)
          (Xb : List (XDom n n)),
          ExactCont .alice s u →
          Xb.Nodup → (∀ x ∈ Xb, x ∈ st.X) →
          (∀ (s' : Nat) (st' : DSState n) (atB' : Bool),
            DSStateInv hn st' →
            (match u with
             | .leaf _ => st'.r = k ∧ s' = 0 ∧ atB' = true
             | .alice _ _ _ => st'.r % 2 = 1 ∧ st'.r + s' + 1 = k ∧ ExactCont .alice s' u
             | .bob _ _ _ => st'.r % 2 = 0 ∧ st'.r + s' + 1 = k ∧ ExactCont .bob s' u) →
            (atB' = true → st'.bad = false →
              if st'.r % 2 = 1 then st'.z ∈ st'.aliveA else st'.z ∈ st'.aliveB) →
            ∀ lo' ∈ (dsBuild st' u).leaves, DSLeafInv hn k u lo'.1 lo'.2) →
          ∀ lo' ∈ (dsBranchAlice st Xb (isRoundEndChild .alice u)
            (fun st' => dsBuild st' u)).flatMap DSTree.leaves,
            DSLeafInv hn k u lo'.1 lo'.2 ∧ (∀ x ∈ lo'.1.X, x ∈ Xb) := by
        intro u Xb hexu hXbnd hXbsub ihu lo' hlo'
        dsimp only [dsBranchAlice] at hlo'
        by_cases hEmp : Xb.isEmpty = true
        · simp [hEmp] at hlo'
        · have hEmpF : Xb.isEmpty = false := Bool.eq_false_iff.mpr hEmp
          simp only [hEmpF, Bool.false_eq_true, ↓reduceIte] at hlo'
          by_cases hEnd : isRoundEndChild .alice u = true
          · simp only [hEnd, ↓reduceIte, List.flatMap_append, List.mem_append] at hlo'
            have hhalf : ∀ (Xh : List (XDom n n)) (parb : Bool),
                Xh.Nodup → (∀ x ∈ Xh, x ∈ Xb) →
                (∀ x ∈ Xh, decide ((x st.z).val % 2 = 1) = parb) →
                ∀ lo'' ∈ (if Xh.isEmpty then [] else dsPieceChildrenAlice st true
                    (myzDensityPartition Xh st.aliveA) (fun st' => dsBuild st' u)).flatMap
                    DSTree.leaves,
                  DSLeafInv hn k u lo''.1 lo''.2 ∧ (∀ x ∈ lo''.1.X, x ∈ Xb) := by
              intro Xh parb hXhnd hXhXb hXhpar lo'' hlo''
              by_cases hEh : Xh.isEmpty = true
              · simp [hEh] at hlo''
              · have hEhF : Xh.isEmpty = false := Bool.eq_false_iff.mpr hEh
                simp only [hEhF, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
                  dsPieceChildrenAlice, List.mem_map] at hlo''
                rcases hlo'' with ⟨t', ⟨p, hp, rfl⟩, hlot'⟩
                have hpart := myz25_lemma8_density_restoring_partition Xh st.aliveA hXhnd hinv.aliveA_nd
                obtain ⟨_, _, _, _, hp_Xsub, _, _, _, _, _⟩ := hpart.2.2.2.1 p hp
                have hchild := dsAliceChild_inv_props hn hinv hXhnd
                  (fun x hx => hXbsub x (hXhXb x hx)) hp true (fun _ => ⟨parb, hXhpar⟩) (fun _ => hodd)
                obtain ⟨hinv', _, hbadB'⟩ := hchild
                have hmono := dsBuild_leaves_mono u (dsStepAlice st true p)
                  hinv'.X_nd hinv'.Y_nd hinv'.aliveA_nd hinv'.aliveB_nd lo'' hlot'
                dsimp only [dsStepAlice] at hmono
                refine ⟨?_, fun x hx => hXhXb x (hp_Xsub x (hmono.1 x hx))⟩
                cases u with
                | leaf out =>
                    have hs0 : s = 0 := by cases s <;> simp [ExactCont] at hexu ⊢
                    have hr1 : (dsStepAlice st true p).r = st.r + 1 := rfl
                    refine ihu 0 (dsStepAlice st true p) true hinv' ⟨by rw [hr1]; omega, rfl, rfl⟩ ?_ lo'' hlot'
                    intro _ hbadF
                    have hev : (dsStepAlice st true p).r % 2 = 0 := by omega
                    have hne1 : (dsStepAlice st true p).r % 2 ≠ 1 := by omega
                    simp only [hne1, ↓reduceIte]
                    exact hbadB' rfl hbadF
                | alice _ _ _ => simp [isRoundEndChild] at hEnd
                | bob _ _ _ =>
                    cases s with
                    | zero => simp [ExactCont] at hexu
                    | succ s' =>
                        dsimp only [ExactCont] at hexu
                        have hr1 : (dsStepAlice st true p).r = st.r + 1 := rfl
                        refine ihu s' (dsStepAlice st true p) true hinv'
                          ⟨by rw [hr1]; omega, by rw [hr1]; omega, (exactCont_bob_bob _ _ _ _).mpr hexu⟩ ?_ lo'' hlot'
                        intro _ hbadF
                        have hne1 : (dsStepAlice st true p).r % 2 ≠ 1 := by omega
                        simp only [hne1, ↓reduceIte]
                        exact hbadB' rfl hbadF
            rcases hlo' with h0 | h1
            · exact hhalf _ false (hXbnd.filter _)
                (fun x hx => (List.mem_filter.mp hx).1)
                (fun x hx => by
                  have hfx := (List.mem_filter.mp hx).2
                  simpa using hfx) lo' h0
            · exact hhalf _ true (hXbnd.filter _)
                (fun x hx => (List.mem_filter.mp hx).1)
                (fun x hx => by
                  have hfx := (List.mem_filter.mp hx).2
                  simpa using hfx) lo' h1
          · have hEndF : isRoundEndChild .alice u = false := Bool.eq_false_iff.mpr hEnd
            simp only [hEndF, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
              dsPieceChildrenAlice, List.mem_map] at hlo'
            rcases hlo' with ⟨t', ⟨p, hp, rfl⟩, hlot'⟩
            have hpart := myz25_lemma8_density_restoring_partition Xb st.aliveA hXbnd hinv.aliveA_nd
            obtain ⟨_, _, _, _, hp_Xsub, _, _, _, _, _⟩ := hpart.2.2.2.1 p hp
            have hchild := dsAliceChild_inv_props hn hinv hXbnd hXbsub hp false
              (fun h => by cases h) (fun h => by cases h)
            obtain ⟨hinv', _, _⟩ := hchild
            have hmono := dsBuild_leaves_mono u (dsStepAlice st false p)
              hinv'.X_nd hinv'.Y_nd hinv'.aliveA_nd hinv'.aliveB_nd lo' hlot'
            dsimp only [dsStepAlice] at hmono
            refine ⟨?_, fun x hx => hp_Xsub x (hmono.1 x hx)⟩
            cases u with
            | leaf _ => simp [isRoundEndChild] at hEndF
            | bob _ _ _ => simp [isRoundEndChild] at hEndF
            | alice _ _ _ =>
                refine ihu s (dsStepAlice st false p) false hinv' ?_ (fun hf => by cases hf) lo' hlot'
                dsimp only [dsStepAlice]
                exact ⟨hodd, hreq, hexu⟩
      rw [dsBuild, DSTree.leaves, List.flatMap_append, List.mem_append] at hlo
      rcases hlo with hl | hr
      · obtain ⟨⟨hl_eval, hrest⟩, hxsub⟩ := hbranch l (st.X.filter fun x => !part x) hex.1
          (hinv.X_nd.filter _) (fun x hx => (List.mem_filter.mp hx).1)
          (dsBuild_leaf_inv_aux hn k l) lo hl
        refine ⟨fun x hx y hy => ?_, hrest⟩
        have hfx := (List.mem_filter.mp (hxsub x hx)).2
        have hpx : part x = false := by
          cases hq : part x
          · rfl
          · rw [hq] at hfx; cases hfx
        dsimp only [DetCommProtocol.eval]
        rw [hpx]
        exact hl_eval x hx y hy
      · obtain ⟨⟨hr_eval, hrest⟩, hxsub⟩ := hbranch r (st.X.filter part) hex.2
          (hinv.X_nd.filter _) (fun x hx => (List.mem_filter.mp hx).1)
          (dsBuild_leaf_inv_aux hn k r) lo hr
        refine ⟨fun x hx y hy => ?_, hrest⟩
        have hpx : part x = true := (List.mem_filter.mp (hxsub x hx)).2
        dsimp only [DetCommProtocol.eval]
        rw [hpx]
        exact hr_eval x hx y hy
  | .bob part l r, s, st, _, hinv, hpos, _, lo, hlo => by
      rcases hpos with ⟨heven, hreq, hex⟩
      rw [exactCont_bob_bob] at hex
      have hbranch : ∀ (u : DetCommProtocol (XDom n n) (XDom n n) Bool)
          (Yb : List (XDom n n)),
          ExactCont .bob s u →
          Yb.Nodup → (∀ y ∈ Yb, y ∈ st.Y) →
          (∀ (s' : Nat) (st' : DSState n) (atB' : Bool),
            DSStateInv hn st' →
            (match u with
             | .leaf _ => st'.r = k ∧ s' = 0 ∧ atB' = true
             | .alice _ _ _ => st'.r % 2 = 1 ∧ st'.r + s' + 1 = k ∧ ExactCont .alice s' u
             | .bob _ _ _ => st'.r % 2 = 0 ∧ st'.r + s' + 1 = k ∧ ExactCont .bob s' u) →
            (atB' = true → st'.bad = false →
              if st'.r % 2 = 1 then st'.z ∈ st'.aliveA else st'.z ∈ st'.aliveB) →
            ∀ lo' ∈ (dsBuild st' u).leaves, DSLeafInv hn k u lo'.1 lo'.2) →
          ∀ lo' ∈ (dsBranchBob st Yb (isRoundEndChild .bob u)
            (fun st' => dsBuild st' u)).flatMap DSTree.leaves,
            DSLeafInv hn k u lo'.1 lo'.2 ∧ (∀ y ∈ lo'.1.Y, y ∈ Yb) := by
        intro u Yb hexu hYbnd hYbsub ihu lo' hlo'
        dsimp only [dsBranchBob] at hlo'
        by_cases hEmp : Yb.isEmpty = true
        · simp [hEmp] at hlo'
        · have hEmpF : Yb.isEmpty = false := Bool.eq_false_iff.mpr hEmp
          simp only [hEmpF, Bool.false_eq_true, ↓reduceIte] at hlo'
          by_cases hEnd : isRoundEndChild .bob u = true
          · simp only [hEnd, ↓reduceIte, List.flatMap_append, List.mem_append] at hlo'
            have hhalf : ∀ (Yh : List (XDom n n)) (parb : Bool),
                Yh.Nodup → (∀ y ∈ Yh, y ∈ Yb) →
                (∀ y ∈ Yh, decide ((y st.z).val % 2 = 1) = parb) →
                ∀ lo'' ∈ (if Yh.isEmpty then [] else dsPieceChildrenBob st true
                    (myzDensityPartition Yh st.aliveB) (fun st' => dsBuild st' u)).flatMap
                    DSTree.leaves,
                  DSLeafInv hn k u lo''.1 lo''.2 ∧ (∀ y ∈ lo''.1.Y, y ∈ Yb) := by
              intro Yh parb hYhnd hYhYb hYhpar lo'' hlo''
              by_cases hEh : Yh.isEmpty = true
              · simp [hEh] at hlo''
              · have hEhF : Yh.isEmpty = false := Bool.eq_false_iff.mpr hEh
                simp only [hEhF, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
                  dsPieceChildrenBob, List.mem_map] at hlo''
                rcases hlo'' with ⟨t', ⟨p, hp, rfl⟩, hlot'⟩
                have hpart := myz25_lemma8_density_restoring_partition Yh st.aliveB hYhnd hinv.aliveB_nd
                obtain ⟨_, _, _, _, hp_Ysub, _, _, _, _, _⟩ := hpart.2.2.2.1 p hp
                have hchild := dsBobChild_inv_props hn hinv hYhnd
                  (fun y hy => hYbsub y (hYhYb y hy)) hp true (fun _ => ⟨parb, hYhpar⟩) (fun _ => heven)
                obtain ⟨hinv', _, hbadA'⟩ := hchild
                have hmono := dsBuild_leaves_mono u (dsStepBob st true p)
                  hinv'.X_nd hinv'.Y_nd hinv'.aliveA_nd hinv'.aliveB_nd lo'' hlot'
                dsimp only [dsStepBob] at hmono
                refine ⟨?_, fun y hy => hYhYb y (hp_Ysub y (hmono.2.1 y hy))⟩
                cases u with
                | leaf out =>
                    have hs0 : s = 0 := by cases s <;> simp [ExactCont] at hexu ⊢
                    have hr1 : (dsStepBob st true p).r = st.r + 1 := rfl
                    refine ihu 0 (dsStepBob st true p) true hinv' ⟨by rw [hr1]; omega, rfl, rfl⟩ ?_ lo'' hlot'
                    intro _ hbadF
                    have hodd' : (dsStepBob st true p).r % 2 = 1 := by omega
                    simp only [hodd', ↓reduceIte]
                    exact hbadA' rfl hbadF
                | bob _ _ _ => simp [isRoundEndChild] at hEnd
                | alice _ _ _ =>
                    cases s with
                    | zero => simp [ExactCont] at hexu
                    | succ s' =>
                        dsimp only [ExactCont] at hexu
                        have hr1 : (dsStepBob st true p).r = st.r + 1 := rfl
                        refine ihu s' (dsStepBob st true p) true hinv'
                          ⟨by rw [hr1]; omega, by rw [hr1]; omega,
                            (exactCont_alice_alice _ _ _ _).mpr hexu⟩ ?_ lo'' hlot'
                        intro _ hbadF
                        have hodd' : (dsStepBob st true p).r % 2 = 1 := by omega
                        simp only [hodd', ↓reduceIte]
                        exact hbadA' rfl hbadF
            rcases hlo' with h0 | h1
            · exact hhalf _ false (hYbnd.filter _)
                (fun y hy => (List.mem_filter.mp hy).1)
                (fun y hy => by
                  have hfy := (List.mem_filter.mp hy).2
                  simpa using hfy) lo' h0
            · exact hhalf _ true (hYbnd.filter _)
                (fun y hy => (List.mem_filter.mp hy).1)
                (fun y hy => by
                  have hfy := (List.mem_filter.mp hy).2
                  simpa using hfy) lo' h1
          · have hEndF : isRoundEndChild .bob u = false := Bool.eq_false_iff.mpr hEnd
            simp only [hEndF, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
              dsPieceChildrenBob, List.mem_map] at hlo'
            rcases hlo' with ⟨t', ⟨p, hp, rfl⟩, hlot'⟩
            have hpart := myz25_lemma8_density_restoring_partition Yb st.aliveB hYbnd hinv.aliveB_nd
            obtain ⟨_, _, _, _, hp_Ysub, _, _, _, _, _⟩ := hpart.2.2.2.1 p hp
            have hchild := dsBobChild_inv_props hn hinv hYbnd hYbsub hp false
              (fun h => by cases h) (fun h => by cases h)
            obtain ⟨hinv', _, _⟩ := hchild
            have hmono := dsBuild_leaves_mono u (dsStepBob st false p)
              hinv'.X_nd hinv'.Y_nd hinv'.aliveA_nd hinv'.aliveB_nd lo' hlot'
            dsimp only [dsStepBob] at hmono
            refine ⟨?_, fun y hy => hp_Ysub y (hmono.2.1 y hy)⟩
            cases u with
            | leaf _ => simp [isRoundEndChild] at hEndF
            | alice _ _ _ => simp [isRoundEndChild] at hEndF
            | bob _ _ _ =>
                refine ihu s (dsStepBob st false p) false hinv' ?_ (fun hf => by cases hf) lo' hlot'
                dsimp only [dsStepBob]
                exact ⟨heven, hreq, hexu⟩
      rw [dsBuild, DSTree.leaves, List.flatMap_append, List.mem_append] at hlo
      rcases hlo with hl | hr
      · obtain ⟨⟨hl_eval, hrest⟩, hysub⟩ := hbranch l (st.Y.filter fun y => !part y) hex.1
          (hinv.Y_nd.filter _) (fun y hy => (List.mem_filter.mp hy).1)
          (dsBuild_leaf_inv_aux hn k l) lo hl
        refine ⟨fun x hx y hy => ?_, hrest⟩
        have hfy := (List.mem_filter.mp (hysub y hy)).2
        have hpy : part y = false := by
          cases hq : part y
          · rfl
          · rw [hq] at hfy; cases hfy
        dsimp only [DetCommProtocol.eval]
        rw [hpy]
        exact hl_eval x hx y hy
      · obtain ⟨⟨hr_eval, hrest⟩, hysub⟩ := hbranch r (st.Y.filter part) hex.2
          (hinv.Y_nd.filter _) (fun y hy => (List.mem_filter.mp hy).1)
          (dsBuild_leaf_inv_aux hn k r) lo hr
        refine ⟨fun x hx y hy => ?_, hrest⟩
        have hpy : part y = true := (List.mem_filter.mp (hysub y hy)).2
        dsimp only [DetCommProtocol.eval]
        rw [hpy]
        exact hr_eval x hx y hy

/-- **Lemma 11 (Loop Invariant `(♦, ♣, ♥, ♠)` for `DS(Π)`):**
For `n ≥ 2`, `k ≥ 2`, and any exact `(k - 1)`-round deterministic protocol `π` where Alice speaks
first (`HasExactRounds .alice (k - 1) π`), every leaf `(L, out)` of `runDS` satisfies `DSLeafInv`:
`(♦)` rectangle agreement, `(♣)` `MYZDense` active projections, `(♥)` complementary `Nodup`
alive/fixed coordinates with constants on `fixedA, fixedB`, `(♠)` `L.r = k` and constant pointer
`pt_{k-1} = L.z`, and `[MYZ25-E2]` round-`k` alive parity (`L.z ∈ aliveA` for odd `k`,
`L.z ∈ aliveB` for even `k`) whenever `L.bad = false`. -/
theorem myz25_lemma11_loop_invariant {n k : Nat} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool)
    (hπ : HasExactRounds .alice (k - 1) π) :
    ∀ lo ∈ (runDS (by omega) π).leaves, DSLeafInv hn k π lo.1 lo.2 := by
  have hk_eq : k - 1 = (k - 2) + 1 := by omega
  rw [hk_eq] at hπ
  cases π with
  | leaf _ => cases hπ
  | bob _ _ _ => cases hπ
  | alice part l r =>
      dsimp only [HasExactRounds] at hπ
      refine dsBuild_leaf_inv_aux hn k (.alice part l r) (k - 2) (dsInitState (by omega)) true
        (dsInitState_inv hn) ⟨by rfl, by dsimp only [dsInitState]; omega,
          (exactCont_alice_alice _ _ _ _).mpr hπ⟩ ?_
      intro _ _
      simp [dsInitState]

/-! ## Section 5: Bad-Leaf Weights & Round-Boundary Exits (`Claim 14` Helpers) -/

/-- Total leaf weight `|L.X| * |L.Y|` over leaves `(L, _)` of `dsBuild st π` with `L.bad = true`. -/
def dsBadLeafWeight {n : Nat} (st : DSState n)
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool) : Nat :=
  (((dsBuild st π).leaves.filter fun lo => lo.1.bad).map
    fun lo => lo.1.X.length * lo.1.Y.length).sum

/-- Total leaf weight `(L.fixedA.length + L.fixedB.length) * (|L.X| * |L.Y|)` over all leaves of
`dsBuild st π`. -/
def dsLeafFixedWeightSum {n : Nat} (st : DSState n)
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool) : Nat :=
  ((dsBuild st π).leaves.map fun lo =>
    (lo.1.fixedA.length + lo.1.fixedB.length) * (lo.1.X.length * lo.1.Y.length)).sum

/-- Total leaf weight `|L.X| * |L.Y|` over all leaves of `dsBuild st π`. -/
theorem dsBuild_weight_sum {n : Nat} (st : DSState n)
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool)
    (hXnd : st.X.Nodup) (hYnd : st.Y.Nodup)
    (hAnd : st.aliveA.Nodup) (hBnd : st.aliveB.Nodup) :
    ((dsBuild st π).leaves.map fun lo => lo.1.X.length * lo.1.Y.length).sum =
      st.X.length * st.Y.length := by
  have h := dsBuild_leaves_partition_count (fun _ _ => true) π st hXnd hYnd hAnd hBnd
  have hL : ((dsBuild st π).leaves.map fun lo => lo.1.X.length * lo.1.Y.length).sum =
      ((dsBuild st π).leaves.map fun lo => rectCount (fun _ _ => true) lo.1.X lo.1.Y).sum := by
    congr 1
    apply List.map_congr_left
    intro lo _
    exact (rectCount_true lo.1.X lo.1.Y).symm
  rw [hL, h, rectCount_true]

/-- When `st.bad = true`, every leaf under `dsBuild st π` is bad, so `dsBadLeafWeight st π`
equals `st.X.length * st.Y.length`. -/
theorem dsBadLeafWeight_of_bad {n : Nat} (st : DSState n)
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool)
    (hXnd : st.X.Nodup) (hYnd : st.Y.Nodup)
    (hAnd : st.aliveA.Nodup) (hBnd : st.aliveB.Nodup)
    (hbad : st.bad = true) :
    dsBadLeafWeight st π = st.X.length * st.Y.length := by
  have hall : (dsBuild st π).leaves.filter (fun lo => lo.1.bad) = (dsBuild st π).leaves := by
    rw [List.filter_eq_self]
    intro lo hlo
    exact (dsBuild_leaves_mono π st hXnd hYnd hAnd hBnd lo hlo).2.2.2.2 hbad
  dsimp only [dsBadLeafWeight]
  rw [hall, dsBuild_weight_sum st π hXnd hYnd hAnd hBnd]

/-- At any leaf protocol `.leaf out` with `st.bad = false`, `dsBadLeafWeight st (.leaf out) = 0`. -/
theorem dsBadLeafWeight_leaf_false {n : Nat} (st : DSState n) (out : Bool)
    (hbad : st.bad = false) :
    dsBadLeafWeight st (.leaf out) = 0 := by
  dsimp only [dsBadLeafWeight]
  rw [dsBuild]
  simp [DSTree.leaves, hbad]

private def dsBranchAliceExits {n : Nat} (st : DSState n)
    (Xb : List (XDom n n)) (isEnd : Bool)
    (recU : DSState n → List (DSState n × DetCommProtocol (XDom n n) (XDom n n) Bool)) :
    List (DSState n × DetCommProtocol (XDom n n) (XDom n n) Bool) :=
  if Xb.isEmpty then []
  else if isEnd then
    let X0 := Xb.filter fun x => decide ((x st.z).val % 2 = 1) == false
    let X1 := Xb.filter fun x => decide ((x st.z).val % 2 = 1) == true
    let c0 := if X0.isEmpty then [] else
      (myzDensityPartition X0 st.aliveA).flatMap fun p => recU (dsStepAlice st true p)
    let c1 := if X1.isEmpty then [] else
      (myzDensityPartition X1 st.aliveA).flatMap fun p => recU (dsStepAlice st true p)
    c0 ++ c1
  else
    (myzDensityPartition Xb st.aliveA).flatMap fun p => recU (dsStepAlice st false p)

private def dsBranchBobExits {n : Nat} (st : DSState n)
    (Yb : List (XDom n n)) (isEnd : Bool)
    (recU : DSState n → List (DSState n × DetCommProtocol (XDom n n) (XDom n n) Bool)) :
    List (DSState n × DetCommProtocol (XDom n n) (XDom n n) Bool) :=
  if Yb.isEmpty then []
  else if isEnd then
    let Y0 := Yb.filter fun y => decide ((y st.z).val % 2 = 1) == false
    let Y1 := Yb.filter fun y => decide ((y st.z).val % 2 = 1) == true
    let c0 := if Y0.isEmpty then [] else
      (myzDensityPartition Y0 st.aliveB).flatMap fun p => recU (dsStepBob st true p)
    let c1 := if Y1.isEmpty then [] else
      (myzDensityPartition Y1 st.aliveB).flatMap fun p => recU (dsStepBob st true p)
    c0 ++ c1
  else
    (myzDensityPartition Yb st.aliveB).flatMap fun p => recU (dsStepBob st false p)

/-- Round-boundary exits `(st', u)` obtained by expanding `dsBuild st π` through `Alice`'s
current speaking round (`[Claim 14]` round-decomposition helper). -/
def dsRoundExitsAlice {n : Nat} (st : DSState n) :
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool) →
    List (DSState n × DetCommProtocol (XDom n n) (XDom n n) Bool)
  | .leaf out => [(st, .leaf out)]
  | .bob part l r => [(st, .bob part l r)]
  | .alice part l r =>
      let X0 := st.X.filter fun x => !part x
      let X1 := st.X.filter part
      dsBranchAliceExits st X0 (isRoundEndChild .alice l) (fun st' => dsRoundExitsAlice st' l) ++
        dsBranchAliceExits st X1 (isRoundEndChild .alice r) (fun st' => dsRoundExitsAlice st' r)
termination_by π => sizeOf π

/-- Round-boundary exits `(st', u)` obtained by expanding `dsBuild st π` through `Bob`'s
current speaking round (`[Claim 14]` round-decomposition helper). -/
def dsRoundExitsBob {n : Nat} (st : DSState n) :
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool) →
    List (DSState n × DetCommProtocol (XDom n n) (XDom n n) Bool)
  | .leaf out => [(st, .leaf out)]
  | .alice part l r => [(st, .alice part l r)]
  | .bob part l r =>
      let Y0 := st.Y.filter fun y => !part y
      let Y1 := st.Y.filter part
      dsBranchBobExits st Y0 (isRoundEndChild .bob l) (fun st' => dsRoundExitsBob st' l) ++
        dsBranchBobExits st Y1 (isRoundEndChild .bob r) (fun st' => dsRoundExitsBob st' r)
termination_by π => sizeOf π

private theorem sum_map_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → Nat) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem dsPieceChildrenAlice_leaves_eq_exits {n : Nat} (st : DSState n) (isEnd : Bool)
    (ps : List (MYZCarvedPiece n n))
    (buildU : DSState n → DSTree n)
    (recU : DSState n → List (DSState n × DetCommProtocol (XDom n n) (XDom n n) Bool))
    (ihu : ∀ st' : DSState n,
      (buildU st').leaves = (recU st').flatMap fun q => (dsBuild q.1 q.2).leaves) :
    (dsPieceChildrenAlice st isEnd ps buildU).flatMap DSTree.leaves =
      (ps.flatMap fun p => recU (dsStepAlice st isEnd p)).flatMap
        fun q => (dsBuild q.1 q.2).leaves := by
  induction ps with
  | nil => simp [dsPieceChildrenAlice]
  | cons p ps ih =>
      simp only [dsPieceChildrenAlice, List.map_cons, List.flatMap_cons, List.flatMap_append]
      dsimp only [dsPieceChildrenAlice] at ih
      rw [ihu (dsStepAlice st isEnd p), ih]

private theorem dsPieceChildrenBob_leaves_eq_exits {n : Nat} (st : DSState n) (isEnd : Bool)
    (ps : List (MYZCarvedPiece n n))
    (buildU : DSState n → DSTree n)
    (recU : DSState n → List (DSState n × DetCommProtocol (XDom n n) (XDom n n) Bool))
    (ihu : ∀ st' : DSState n,
      (buildU st').leaves = (recU st').flatMap fun q => (dsBuild q.1 q.2).leaves) :
    (dsPieceChildrenBob st isEnd ps buildU).flatMap DSTree.leaves =
      (ps.flatMap fun p => recU (dsStepBob st isEnd p)).flatMap
        fun q => (dsBuild q.1 q.2).leaves := by
  induction ps with
  | nil => simp [dsPieceChildrenBob]
  | cons p ps ih =>
      simp only [dsPieceChildrenBob, List.map_cons, List.flatMap_cons, List.flatMap_append]
      dsimp only [dsPieceChildrenBob] at ih
      rw [ihu (dsStepBob st isEnd p), ih]

/-- Leaf-list factorization of `dsBuild st π` through Alice's round exits `dsRoundExitsAlice st π`. -/
theorem dsBuild_leaves_eq_exitsAlice {n : Nat} :
    ∀ (π : DetCommProtocol (XDom n n) (XDom n n) Bool) (st : DSState n),
      (dsBuild st π).leaves = (dsRoundExitsAlice st π).flatMap fun q => (dsBuild q.1 q.2).leaves
  | .leaf out, st => by simp [dsRoundExitsAlice, dsBuild, DSTree.leaves]
  | .bob part l r, st => by simp [dsRoundExitsAlice]
  | .alice part l r, st => by
      have hbranch : ∀ (Xb : List (XDom n n)) (isEnd : Bool)
          (buildU : DSState n → DSTree n)
          (recU : DSState n → List (DSState n × DetCommProtocol (XDom n n) (XDom n n) Bool)),
          (∀ st', (buildU st').leaves =
            (recU st').flatMap fun q => (dsBuild q.1 q.2).leaves) →
          (dsBranchAlice st Xb isEnd buildU).flatMap DSTree.leaves =
            (dsBranchAliceExits st Xb isEnd recU).flatMap
              fun q => (dsBuild q.1 q.2).leaves := by
        intro Xb isEnd buildU recU ihu
        dsimp only [dsBranchAlice, dsBranchAliceExits]
        by_cases hEmp : Xb.isEmpty = true
        · simp [hEmp]
        · have hEmpF : Xb.isEmpty = false := Bool.eq_false_iff.mpr hEmp
          simp only [hEmpF, Bool.false_eq_true, ↓reduceIte]
          cases isEnd with
          | false => exact dsPieceChildrenAlice_leaves_eq_exits st false _ buildU recU ihu
          | true =>
              simp only [↓reduceIte, List.flatMap_append]
              congr 1
              · split_ifs
                · rfl
                · exact dsPieceChildrenAlice_leaves_eq_exits st true _ buildU recU ihu
              · split_ifs
                · rfl
                · exact dsPieceChildrenAlice_leaves_eq_exits st true _ buildU recU ihu
      rw [dsBuild, dsRoundExitsAlice]
      simp only [DSTree.leaves, List.flatMap_append]
      congr 1
      · exact hbranch _ _ _ _ (dsBuild_leaves_eq_exitsAlice l)
      · exact hbranch _ _ _ _ (dsBuild_leaves_eq_exitsAlice r)

/-- Leaf-list factorization of `dsBuild st π` through Bob's round exits `dsRoundExitsBob st π`. -/
theorem dsBuild_leaves_eq_exitsBob {n : Nat} :
    ∀ (π : DetCommProtocol (XDom n n) (XDom n n) Bool) (st : DSState n),
      (dsBuild st π).leaves = (dsRoundExitsBob st π).flatMap fun q => (dsBuild q.1 q.2).leaves
  | .leaf out, st => by simp [dsRoundExitsBob, dsBuild, DSTree.leaves]
  | .alice part l r, st => by simp [dsRoundExitsBob]
  | .bob part l r, st => by
      have hbranch : ∀ (Yb : List (XDom n n)) (isEnd : Bool)
          (buildU : DSState n → DSTree n)
          (recU : DSState n → List (DSState n × DetCommProtocol (XDom n n) (XDom n n) Bool)),
          (∀ st', (buildU st').leaves =
            (recU st').flatMap fun q => (dsBuild q.1 q.2).leaves) →
          (dsBranchBob st Yb isEnd buildU).flatMap DSTree.leaves =
            (dsBranchBobExits st Yb isEnd recU).flatMap
              fun q => (dsBuild q.1 q.2).leaves := by
        intro Yb isEnd buildU recU ihu
        dsimp only [dsBranchBob, dsBranchBobExits]
        by_cases hEmp : Yb.isEmpty = true
        · simp [hEmp]
        · have hEmpF : Yb.isEmpty = false := Bool.eq_false_iff.mpr hEmp
          simp only [hEmpF, Bool.false_eq_true, ↓reduceIte]
          cases isEnd with
          | false => exact dsPieceChildrenBob_leaves_eq_exits st false _ buildU recU ihu
          | true =>
              simp only [↓reduceIte, List.flatMap_append]
              congr 1
              · split_ifs
                · rfl
                · exact dsPieceChildrenBob_leaves_eq_exits st true _ buildU recU ihu
              · split_ifs
                · rfl
                · exact dsPieceChildrenBob_leaves_eq_exits st true _ buildU recU ihu
      rw [dsBuild, dsRoundExitsBob]
      simp only [DSTree.leaves, List.flatMap_append]
      congr 1
      · exact hbranch _ _ _ _ (dsBuild_leaves_eq_exitsBob l)
      · exact hbranch _ _ _ _ (dsBuild_leaves_eq_exitsBob r)

/-- Factorization of `dsBadLeafWeight` through `dsRoundExitsAlice`. -/
theorem dsBadLeafWeight_eq_sum_exitsAlice {n : Nat} (st : DSState n)
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool) :
    dsBadLeafWeight st π =
      ((dsRoundExitsAlice st π).map fun q => dsBadLeafWeight q.1 q.2).sum := by
  dsimp only [dsBadLeafWeight]
  rw [dsBuild_leaves_eq_exitsAlice π st, List.filter_flatMap, sum_map_flatMap]

/-- Factorization of `dsBadLeafWeight` through `dsRoundExitsBob`. -/
theorem dsBadLeafWeight_eq_sum_exitsBob {n : Nat} (st : DSState n)
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool) :
    dsBadLeafWeight st π =
      ((dsRoundExitsBob st π).map fun q => dsBadLeafWeight q.1 q.2).sum := by
  dsimp only [dsBadLeafWeight]
  rw [dsBuild_leaves_eq_exitsBob π st, List.filter_flatMap, sum_map_flatMap]

/-- Factorization of `dsLeafFixedWeightSum` through `dsRoundExitsAlice`. -/
theorem dsLeafFixedWeightSum_eq_sum_exitsAlice {n : Nat} (st : DSState n)
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool) :
    dsLeafFixedWeightSum st π =
      ((dsRoundExitsAlice st π).map fun q => dsLeafFixedWeightSum q.1 q.2).sum := by
  dsimp only [dsLeafFixedWeightSum]
  rw [dsBuild_leaves_eq_exitsAlice π st, sum_map_flatMap]

/-- Factorization of `dsLeafFixedWeightSum` through `dsRoundExitsBob`. -/
theorem dsLeafFixedWeightSum_eq_sum_exitsBob {n : Nat} (st : DSState n)
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool) :
    dsLeafFixedWeightSum st π =
      ((dsRoundExitsBob st π).map fun q => dsLeafFixedWeightSum q.1 q.2).sum := by
  dsimp only [dsLeafFixedWeightSum]
  rw [dsBuild_leaves_eq_exitsBob π st, sum_map_flatMap]

/-- Every exit `(st', u)` produced by `dsRoundExitsAlice st (.alice part l r)` preserves
`DSStateInv`, increments `st.r` by `1`, and matches `ExactCont .bob` or `.leaf` with `s = 0`. -/
theorem dsRoundExitsAlice_invs {n : Nat} (hn : 2 ≤ n) (k : Nat) :
    ∀ (π : DetCommProtocol (XDom n n) (XDom n n) Bool) (s : Nat) (st : DSState n),
      DSStateInv hn st →
      (match π with
       | .alice _ _ _ => st.r % 2 = 1 ∧ st.r + s + 1 = k ∧ ExactCont .alice s π
       | _ => False) →
      ∀ q ∈ dsRoundExitsAlice st π,
        DSStateInv hn q.1 ∧
        q.1.r = st.r + 1 ∧
        (q.1.bad = false → q.1.z ∈ q.1.aliveB) ∧
        (match q.2 with
         | .leaf _ => s = 0 ∧ q.1.r = k
         | .bob _ _ _ => ∃ s', s = s' + 1 ∧ ExactCont .bob s' q.2 ∧ q.1.r + s' + 1 = k ∧ q.1.r % 2 = 0
         | .alice _ _ _ => False)
  | .leaf _, _, _, _, h, _, _ => False.elim h
  | .bob _ _ _, _, _, _, h, _, _ => False.elim h
  | .alice part l r, s, st, hinv, ⟨hodd, hreq, hex⟩, q, hq => by
      rw [exactCont_alice_alice] at hex
      have hbranch : ∀ (u : DetCommProtocol (XDom n n) (XDom n n) Bool)
          (Xb : List (XDom n n)),
          ExactCont .alice s u →
          Xb.Nodup → (∀ x ∈ Xb, x ∈ st.X) →
          (∀ st', DSStateInv hn st' →
            (match u with
             | .alice _ _ _ => st'.r % 2 = 1 ∧ st'.r + s + 1 = k ∧ ExactCont .alice s u
             | _ => False) →
            ∀ q' ∈ dsRoundExitsAlice st' u,
              DSStateInv hn q'.1 ∧ q'.1.r = st'.r + 1 ∧ (q'.1.bad = false → q'.1.z ∈ q'.1.aliveB) ∧
              (match q'.2 with
               | .leaf _ => s = 0 ∧ q'.1.r = k
               | .bob _ _ _ =>
                   ∃ s', s = s' + 1 ∧ ExactCont .bob s' q'.2 ∧ q'.1.r + s' + 1 = k ∧ q'.1.r % 2 = 0
               | .alice _ _ _ => False)) →
          ∀ q' ∈ dsBranchAliceExits st Xb (isRoundEndChild .alice u)
            (fun st' => dsRoundExitsAlice st' u),
            DSStateInv hn q'.1 ∧ q'.1.r = st.r + 1 ∧ (q'.1.bad = false → q'.1.z ∈ q'.1.aliveB) ∧
            (match q'.2 with
             | .leaf _ => s = 0 ∧ q'.1.r = k
             | .bob _ _ _ =>
                 ∃ s', s = s' + 1 ∧ ExactCont .bob s' q'.2 ∧ q'.1.r + s' + 1 = k ∧ q'.1.r % 2 = 0
             | .alice _ _ _ => False) := by
        intro u Xb hexu hXbnd hXbsub ihu q' hq'
        dsimp only [dsBranchAliceExits] at hq'
        by_cases hEmp : Xb.isEmpty = true
        · simp [hEmp] at hq'
        · have hEmpF : Xb.isEmpty = false := Bool.eq_false_iff.mpr hEmp
          simp only [hEmpF, Bool.false_eq_true, ↓reduceIte] at hq'
          by_cases hEnd : isRoundEndChild .alice u = true
          · simp only [hEnd, ↓reduceIte, List.mem_append] at hq'
            have hhalf : ∀ (Xh : List (XDom n n)) (parb : Bool),
                Xh.Nodup → (∀ x ∈ Xh, x ∈ st.X) →
                (∀ x ∈ Xh, decide ((x st.z).val % 2 = 1) = parb) →
                ∀ q'' ∈ (if Xh.isEmpty then [] else
                  (myzDensityPartition Xh st.aliveA).flatMap fun p =>
                    dsRoundExitsAlice (dsStepAlice st true p) u),
                  DSStateInv hn q''.1 ∧ q''.1.r = st.r + 1 ∧
                  (q''.1.bad = false → q''.1.z ∈ q''.1.aliveB) ∧
                  (match q''.2 with
                   | .leaf _ => s = 0 ∧ q''.1.r = k
                   | .bob _ _ _ =>
                       ∃ s', s = s' + 1 ∧ ExactCont .bob s' q''.2 ∧ q''.1.r + s' + 1 = k ∧ q''.1.r % 2 = 0
                   | .alice _ _ _ => False) := by
              intro Xh parb hXhnd hXhsub hXhpar q'' hq''
              split_ifs at hq'' with hEh
              · cases hq''
              · rw [List.mem_flatMap] at hq''
                rcases hq'' with ⟨p, hp, hmem⟩
                have hchild := dsAliceChild_inv_props hn hinv hXhnd hXhsub hp true
                  (fun _ => ⟨parb, hXhpar⟩) (fun _ => hodd)
                obtain ⟨hinv', _, hbadB'⟩ := hchild
                cases u with
                | leaf out =>
                    simp only [dsRoundExitsAlice, List.mem_singleton] at hmem
                    subst hmem
                    have hs0 : s = 0 := by cases s <;> simp [ExactCont] at hexu ⊢
                    have hr1 : (dsStepAlice st true p).r = st.r + 1 := rfl
                    refine ⟨hinv', rfl, hbadB' rfl, hs0, by rw [hr1]; omega⟩
                | alice _ _ _ => simp [isRoundEndChild] at hEnd
                | bob p2 l2 r2 =>
                    simp only [dsRoundExitsAlice, List.mem_singleton] at hmem
                    subst hmem
                    cases s with
                    | zero => simp [ExactCont] at hexu
                    | succ s' =>
                        dsimp only [ExactCont] at hexu
                        have hr1 : (dsStepAlice st true p).r = st.r + 1 := rfl
                        refine ⟨hinv', rfl, hbadB' rfl, s', rfl, (exactCont_bob_bob _ _ _ _).mpr hexu,
                          by rw [hr1]; omega, by rw [hr1]; omega⟩
            rcases hq' with h0 | h1
            · exact hhalf _ false (hXbnd.filter _) (fun x hx => hXbsub x (List.mem_filter.mp hx).1)
                (fun x hx => by have := (List.mem_filter.mp hx).2; simpa using this) q' h0
            · exact hhalf _ true (hXbnd.filter _) (fun x hx => hXbsub x (List.mem_filter.mp hx).1)
                (fun x hx => by have := (List.mem_filter.mp hx).2; simpa using this) q' h1
          · have hEndF : isRoundEndChild .alice u = false := Bool.eq_false_iff.mpr hEnd
            simp only [hEndF, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap] at hq'
            rcases hq' with ⟨p, hp, hmem⟩
            have hchild := dsAliceChild_inv_props hn hinv hXbnd hXbsub hp false
              (fun h => by cases h) (fun h => by cases h)
            obtain ⟨hinv', _, _⟩ := hchild
            cases u with
            | leaf _ => simp [isRoundEndChild] at hEndF
            | bob _ _ _ => simp [isRoundEndChild] at hEndF
            | alice _ _ _ =>
                exact ihu (dsStepAlice st false p) hinv'
                  ⟨by dsimp only [dsStepAlice]; exact hodd, by dsimp only [dsStepAlice]; exact hreq, hexu⟩
                  q' hmem
      rw [dsRoundExitsAlice] at hq
      rw [List.mem_append] at hq
      rcases hq with hl | hr
      · exact hbranch l _ hex.1 (hinv.X_nd.filter _) (fun x hx => (List.mem_filter.mp hx).1)
          (dsRoundExitsAlice_invs hn k l s) q hl
      · exact hbranch r _ hex.2 (hinv.X_nd.filter _) (fun x hx => (List.mem_filter.mp hx).1)
          (dsRoundExitsAlice_invs hn k r s) q hr

/-- Every exit `(st', u)` produced by `dsRoundExitsBob st (.bob part l r)` preserves
`DSStateInv`, increments `st.r` by `1`, and matches `ExactCont .alice` or `.leaf` with `s = 0`. -/
theorem dsRoundExitsBob_invs {n : Nat} (hn : 2 ≤ n) (k : Nat) :
    ∀ (π : DetCommProtocol (XDom n n) (XDom n n) Bool) (s : Nat) (st : DSState n),
      DSStateInv hn st →
      (match π with
       | .bob _ _ _ => st.r % 2 = 0 ∧ st.r + s + 1 = k ∧ ExactCont .bob s π
       | _ => False) →
      ∀ q ∈ dsRoundExitsBob st π,
        DSStateInv hn q.1 ∧
        q.1.r = st.r + 1 ∧
        (q.1.bad = false → q.1.z ∈ q.1.aliveA) ∧
        (match q.2 with
         | .leaf _ => s = 0 ∧ q.1.r = k
         | .alice _ _ _ => ∃ s', s = s' + 1 ∧ ExactCont .alice s' q.2 ∧ q.1.r + s' + 1 = k ∧ q.1.r % 2 = 1
         | .bob _ _ _ => False)
  | .leaf _, _, _, _, h, _, _ => False.elim h
  | .alice _ _ _, _, _, _, h, _, _ => False.elim h
  | .bob part l r, s, st, hinv, ⟨heven, hreq, hex⟩, q, hq => by
      rw [exactCont_bob_bob] at hex
      have hbranch : ∀ (u : DetCommProtocol (XDom n n) (XDom n n) Bool)
          (Yb : List (XDom n n)),
          ExactCont .bob s u →
          Yb.Nodup → (∀ y ∈ Yb, y ∈ st.Y) →
          (∀ st', DSStateInv hn st' →
            (match u with
             | .bob _ _ _ => st'.r % 2 = 0 ∧ st'.r + s + 1 = k ∧ ExactCont .bob s u
             | _ => False) →
            ∀ q' ∈ dsRoundExitsBob st' u,
              DSStateInv hn q'.1 ∧ q'.1.r = st'.r + 1 ∧ (q'.1.bad = false → q'.1.z ∈ q'.1.aliveA) ∧
              (match q'.2 with
               | .leaf _ => s = 0 ∧ q'.1.r = k
               | .alice _ _ _ =>
                   ∃ s', s = s' + 1 ∧ ExactCont .alice s' q'.2 ∧ q'.1.r + s' + 1 = k ∧ q'.1.r % 2 = 1
               | .bob _ _ _ => False)) →
          ∀ q' ∈ dsBranchBobExits st Yb (isRoundEndChild .bob u)
            (fun st' => dsRoundExitsBob st' u),
            DSStateInv hn q'.1 ∧ q'.1.r = st.r + 1 ∧ (q'.1.bad = false → q'.1.z ∈ q'.1.aliveA) ∧
            (match q'.2 with
             | .leaf _ => s = 0 ∧ q'.1.r = k
             | .alice _ _ _ =>
                 ∃ s', s = s' + 1 ∧ ExactCont .alice s' q'.2 ∧ q'.1.r + s' + 1 = k ∧ q'.1.r % 2 = 1
             | .bob _ _ _ => False) := by
        intro u Yb hexu hYbnd hYbsub ihu q' hq'
        dsimp only [dsBranchBobExits] at hq'
        by_cases hEmp : Yb.isEmpty = true
        · simp [hEmp] at hq'
        · have hEmpF : Yb.isEmpty = false := Bool.eq_false_iff.mpr hEmp
          simp only [hEmpF, Bool.false_eq_true, ↓reduceIte] at hq'
          by_cases hEnd : isRoundEndChild .bob u = true
          · simp only [hEnd, ↓reduceIte, List.mem_append] at hq'
            have hhalf : ∀ (Yh : List (XDom n n)) (parb : Bool),
                Yh.Nodup → (∀ y ∈ Yh, y ∈ st.Y) →
                (∀ y ∈ Yh, decide ((y st.z).val % 2 = 1) = parb) →
                ∀ q'' ∈ (if Yh.isEmpty then [] else
                  (myzDensityPartition Yh st.aliveB).flatMap fun p =>
                    dsRoundExitsBob (dsStepBob st true p) u),
                  DSStateInv hn q''.1 ∧ q''.1.r = st.r + 1 ∧
                  (q''.1.bad = false → q''.1.z ∈ q''.1.aliveA) ∧
                  (match q''.2 with
                   | .leaf _ => s = 0 ∧ q''.1.r = k
                   | .alice _ _ _ =>
                       ∃ s', s = s' + 1 ∧ ExactCont .alice s' q''.2 ∧ q''.1.r + s' + 1 = k ∧ q''.1.r % 2 = 1
                   | .bob _ _ _ => False) := by
              intro Yh parb hYhnd hYhsub hYhpar q'' hq''
              split_ifs at hq'' with hEh
              · cases hq''
              · rw [List.mem_flatMap] at hq''
                rcases hq'' with ⟨p, hp, hmem⟩
                have hchild := dsBobChild_inv_props hn hinv hYhnd hYhsub hp true
                  (fun _ => ⟨parb, hYhpar⟩) (fun _ => heven)
                obtain ⟨hinv', _, hbadA'⟩ := hchild
                cases u with
                | leaf out =>
                    simp only [dsRoundExitsBob, List.mem_singleton] at hmem
                    subst hmem
                    have hs0 : s = 0 := by cases s <;> simp [ExactCont] at hexu ⊢
                    have hr1 : (dsStepBob st true p).r = st.r + 1 := rfl
                    refine ⟨hinv', rfl, hbadA' rfl, hs0, by rw [hr1]; omega⟩
                | bob _ _ _ => simp [isRoundEndChild] at hEnd
                | alice p2 l2 r2 =>
                    simp only [dsRoundExitsBob, List.mem_singleton] at hmem
                    subst hmem
                    cases s with
                    | zero => simp [ExactCont] at hexu
                    | succ s' =>
                        dsimp only [ExactCont] at hexu
                        have hr1 : (dsStepBob st true p).r = st.r + 1 := rfl
                        refine ⟨hinv', rfl, hbadA' rfl, s', rfl, (exactCont_alice_alice _ _ _ _).mpr hexu,
                          by rw [hr1]; omega, by rw [hr1]; omega⟩
            rcases hq' with h0 | h1
            · exact hhalf _ false (hYbnd.filter _) (fun y hy => hYbsub y (List.mem_filter.mp hy).1)
                (fun y hy => by have := (List.mem_filter.mp hy).2; simpa using this) q' h0
            · exact hhalf _ true (hYbnd.filter _) (fun y hy => hYbsub y (List.mem_filter.mp hy).1)
                (fun y hy => by have := (List.mem_filter.mp hy).2; simpa using this) q' h1
          · have hEndF : isRoundEndChild .bob u = false := Bool.eq_false_iff.mpr hEnd
            simp only [hEndF, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap] at hq'
            rcases hq' with ⟨p, hp, hmem⟩
            have hchild := dsBobChild_inv_props hn hinv hYbnd hYbsub hp false
              (fun h => by cases h) (fun h => by cases h)
            obtain ⟨hinv', _, _⟩ := hchild
            cases u with
            | leaf _ => simp [isRoundEndChild] at hEndF
            | alice _ _ _ => simp [isRoundEndChild] at hEndF
            | bob _ _ _ =>
                exact ihu (dsStepBob st false p) hinv'
                  ⟨by dsimp only [dsStepBob]; exact heven, by dsimp only [dsStepBob]; exact hreq, hexu⟩
                  q' hmem
      rw [dsRoundExitsBob] at hq
      rw [List.mem_append] at hq
      rcases hq with hl | hr
      · exact hbranch l _ hex.1 (hinv.Y_nd.filter _) (fun y hy => (List.mem_filter.mp hy).1)
          (dsRoundExitsBob_invs hn k l s) q hl
      · exact hbranch r _ hex.2 (hinv.Y_nd.filter _) (fun y hy => (List.mem_filter.mp hy).1)
          (dsRoundExitsBob_invs hn k r s) q hr

private theorem filter_length_split_eq {α : Type} (l : List α) (p : α → Bool) :
    (l.filter fun x => !p x).length + (l.filter p).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.filter_cons]
      cases p a <;> simp [List.length_cons] <;> omega

private theorem filter_length_perm_eq {α : Type} {l₁ l₂ : List α} (h : l₁.Perm l₂) (p : α → Bool) :
    (l₁.filter p).length = (l₂.filter p).length :=
  (h.filter p).length_eq

private theorem filter_length_flatMap {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    ((l.flatMap f).filter p).length = (l.map fun x => ((f x).filter p).length).sum := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, List.filter_append, List.length_append, ih]

private theorem sum_map_filter_pieces_X {n : Nat} (Xh : List (XDom n n)) (aliveA : List (Fin n))
    (hXhnd : Xh.Nodup) (hAnd : aliveA.Nodup) (q : XDom n n → Bool) (Ylen : Nat) :
    ((myzDensityPartition Xh aliveA).map fun p => (p.elems.filter q).length * Ylen).sum =
      (Xh.filter q).length * Ylen := by
  have hpart := myz25_lemma8_density_restoring_partition Xh aliveA hXhnd hAnd
  have hperm : List.Perm ((myzDensityPartition Xh aliveA).flatMap MYZCarvedPiece.elems) Xh :=
    (List.perm_ext_iff_of_nodup hpart.1 hXhnd).mpr hpart.2.1
  have hsum_mul : ((myzDensityPartition Xh aliveA).map fun p => (p.elems.filter q).length * Ylen).sum =
      ((myzDensityPartition Xh aliveA).map fun p => (p.elems.filter q).length).sum * Ylen := by
    induction myzDensityPartition Xh aliveA with
    | nil => simp
    | cons p ps ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]
  rw [hsum_mul, ← filter_length_flatMap, filter_length_perm_eq hperm q]

private theorem sum_singleton_bad {n : Nat} (st' : DSState n)
    (u : DetCommProtocol (XDom n n) (XDom n n) Bool) :
    (([(st', u)].filter fun q => q.1.bad).map fun q => q.1.X.length * q.1.Y.length).sum =
      if st'.bad then st'.X.length * st'.Y.length else 0 := by
  cases hb : st'.bad <;> simp [hb]

private theorem sum_singleton_bad_ite {n : Nat} (st' : DSState n)
    (u : DetCommProtocol (XDom n n) (XDom n n) Bool) (b : Bool) (hb : st'.bad = b) :
    (([(st', u)].filter fun q => q.1.bad).map fun q => q.1.X.length * q.1.Y.length).sum =
      if b then st'.X.length * st'.Y.length else 0 := by
  cases b <;> simp [hb]

/-- Exact bad-transition weight across Alice's current speaking round when `st.bad = false`:
the sum of `st'.X.length * st'.Y.length` over bad exits `(st', _) ∈ dsRoundExitsAlice st (.alice ...)`
equals `(st.X.filter fun x => decide (x st.z ∉ st.aliveB)).length * st.Y.length`. -/
theorem dsRoundExitsAlice_bad_sum {n : Nat} (hn : 2 ≤ n) :
    ∀ (π : DetCommProtocol (XDom n n) (XDom n n) Bool) (st : DSState n),
      DSStateInv hn st →
      st.bad = false →
      st.r % 2 = 1 →
      (match π with | .alice _ _ _ => True | _ => False) →
      (((dsRoundExitsAlice st π).filter fun q => q.1.bad).map
        fun q => q.1.X.length * q.1.Y.length).sum =
        (st.X.filter fun x => decide (x st.z ∉ st.aliveB)).length * st.Y.length
  | .leaf _, _, _, _, _, h => False.elim h
  | .bob _ _ _, _, _, _, _, h => False.elim h
  | .alice part l r, st, hinv, hbadF, hodd, _ => by
      let pred : XDom n n → Bool := fun x => decide (x st.z ∉ st.aliveB)
      have hbranch : ∀ (u : DetCommProtocol (XDom n n) (XDom n n) Bool) (Xb : List (XDom n n)),
          Xb.Nodup → (∀ x ∈ Xb, x ∈ st.X) →
          (∀ st', DSStateInv hn st' → st'.bad = false → st'.r % 2 = 1 →
            (match u with | .alice _ _ _ => True | _ => False) →
            (((dsRoundExitsAlice st' u).filter fun q => q.1.bad).map
              fun q => q.1.X.length * q.1.Y.length).sum =
              (st'.X.filter fun x => decide (x st'.z ∉ st'.aliveB)).length * st'.Y.length) →
          (((dsBranchAliceExits st Xb (isRoundEndChild .alice u)
            (fun st' => dsRoundExitsAlice st' u)).filter fun q => q.1.bad).map
            fun q => q.1.X.length * q.1.Y.length).sum =
            (Xb.filter pred).length * st.Y.length := by
        intro u Xb hXbnd hXbsub ihu
        dsimp only [dsBranchAliceExits]
        by_cases hEmp : Xb.isEmpty = true
        · have hnil : Xb = [] := List.isEmpty_iff.mp hEmp
          subst hnil; simp [hEmp]
        · have hEmpF : Xb.isEmpty = false := Bool.eq_false_iff.mpr hEmp
          simp only [hEmpF, Bool.false_eq_true, ↓reduceIte]
          by_cases hEnd : isRoundEndChild .alice u = true
          · simp only [hEnd, ↓reduceIte, List.filter_append, List.map_append, List.sum_append]
            have hhalf : ∀ (Xh : List (XDom n n)) (parb : Bool),
                Xh.Nodup → (∀ x ∈ Xh, x ∈ st.X) →
                (∀ x ∈ Xh, decide ((x st.z).val % 2 = 1) = parb) →
                (((if Xh.isEmpty then [] else
                  (myzDensityPartition Xh st.aliveA).flatMap fun p =>
                    dsRoundExitsAlice (dsStepAlice st true p) u).filter
                    fun q => q.1.bad).map fun q => q.1.X.length * q.1.Y.length).sum =
                  (Xh.filter pred).length * st.Y.length := by
              intro Xh parb hXhnd hXhsub hXhpar
              by_cases hEh : Xh.isEmpty = true
              · have hnil : Xh = [] := List.isEmpty_iff.mp hEh
                subst hnil; simp [hEh]
              · have hEhF : Xh.isEmpty = false := Bool.eq_false_iff.mpr hEh
                simp only [hEhF, Bool.false_eq_true, ↓reduceIte, List.filter_flatMap, sum_map_flatMap]
                have hpiece : ∀ p ∈ myzDensityPartition Xh st.aliveA,
                    (((dsRoundExitsAlice (dsStepAlice st true p) u).filter
                        fun q => q.1.bad).map fun q => q.1.X.length * q.1.Y.length).sum =
                      (p.elems.filter pred).length * st.Y.length := by
                  intro p hp
                  have hchild := dsAliceChild_inv_props hn hinv hXhnd hXhsub hp true
                    (fun _ => ⟨parb, hXhpar⟩) (fun _ => hodd)
                  have hz_const := hchild.2.1 rfl
                  have hfil_len : (p.elems.filter pred).length =
                      if decide ((p.elems.headD p.β) st.z ∉ st.aliveB) then p.elems.length else 0 := by
                    by_cases hnb : decide ((p.elems.headD p.β) st.z ∉ st.aliveB) = true
                    · simp only [hnb, ↓reduceIte]
                      congr 1
                      rw [List.filter_eq_self]
                      intro x hx
                      simp only [pred, hz_const x hx]
                      exact hnb
                    · have hnbF : decide ((p.elems.headD p.β) st.z ∉ st.aliveB) = false :=
                        Bool.eq_false_iff.mpr hnb
                      simp only [hnbF, Bool.false_eq_true, ↓reduceIte, List.length_eq_zero_iff,
                        List.filter_eq_nil_iff]
                      intro x hx
                      simp only [pred, hz_const x hx, hnbF]
                      decide
                  have hbad_eq : (dsStepAlice st true p).bad =
                      decide ((p.elems.headD p.β) st.z ∉ st.aliveB) := by
                    dsimp only [dsStepAlice]; simp [hbadF]
                  cases u with
                  | leaf out =>
                      rw [dsRoundExitsAlice, sum_singleton_bad_ite _ _ _ hbad_eq]
                      dsimp only [dsStepAlice]
                      rw [hfil_len]
                      split_ifs <;> simp
                  | alice _ _ _ => simp [isRoundEndChild] at hEnd
                  | bob p2 l2 r2 =>
                      rw [dsRoundExitsAlice, sum_singleton_bad_ite _ _ _ hbad_eq]
                      dsimp only [dsStepAlice]
                      rw [hfil_len]
                      split_ifs <;> simp
                have hcongr := List.map_congr_left hpiece
                rw [hcongr]
                exact sum_map_filter_pieces_X Xh st.aliveA hXhnd hinv.aliveA_nd pred st.Y.length
            have h0 := hhalf (Xb.filter fun x => decide ((x st.z).val % 2 = 1) == false) false
              (hXbnd.filter _) (fun x hx => hXbsub x (List.mem_filter.mp hx).1)
              (fun x hx => by have := (List.mem_filter.mp hx).2; simpa using this)
            have h1 := hhalf (Xb.filter fun x => decide ((x st.z).val % 2 = 1) == true) true
              (hXbnd.filter _) (fun x hx => hXbsub x (List.mem_filter.mp hx).1)
              (fun x hx => by have := (List.mem_filter.mp hx).2; simpa using this)
            rw [h0, h1, ← Nat.add_mul]
            congr 1
            have hpar_split : ((Xb.filter fun x => decide ((x st.z).val % 2 = 1) == false).filter pred).length +
                ((Xb.filter fun x => decide ((x st.z).val % 2 = 1) == true).filter pred).length =
                (Xb.filter pred).length := by
              have hinv' : (Xb.filter fun x => decide ((x st.z).val % 2 = 1) == false).filter pred =
                  (Xb.filter pred).filter fun x => !(decide ((x st.z).val % 2 = 1)) := by
                rw [List.filter_filter, List.filter_filter]
                congr 1; funext x; cases pred x <;> cases decide ((x st.z).val % 2 = 1) <;> rfl
              have hpos' : (Xb.filter fun x => decide ((x st.z).val % 2 = 1) == true).filter pred =
                  (Xb.filter pred).filter fun x => decide ((x st.z).val % 2 = 1) := by
                rw [List.filter_filter, List.filter_filter]
                congr 1; funext x; cases pred x <;> cases decide ((x st.z).val % 2 = 1) <;> rfl
              rw [hinv', hpos']
              exact filter_length_split_eq (Xb.filter pred) _
            exact hpar_split
          · have hEndF : isRoundEndChild .alice u = false := Bool.eq_false_iff.mpr hEnd
            simp only [hEndF, Bool.false_eq_true, ↓reduceIte, List.filter_flatMap, sum_map_flatMap]
            have hpiece : ∀ p ∈ myzDensityPartition Xb st.aliveA,
                (((dsRoundExitsAlice (dsStepAlice st false p) u).filter fun q => q.1.bad).map
                    fun q => q.1.X.length * q.1.Y.length).sum =
                  (p.elems.filter pred).length * st.Y.length := by
              intro p hp
              have hchild := dsAliceChild_inv_props hn hinv hXbnd hXbsub hp false
                (fun h => by cases h) (fun h => by cases h)
              cases u with
              | leaf _ => simp [isRoundEndChild] at hEndF
              | bob _ _ _ => simp [isRoundEndChild] at hEndF
              | alice _ _ _ =>
                  have hres := ihu (dsStepAlice st false p) hchild.1
                    (by dsimp only [dsStepAlice]; exact by simp [hbadF])
                    (by dsimp only [dsStepAlice]; exact hodd) trivial
                  simpa [dsStepAlice, pred] using hres
            rw [List.map_congr_left hpiece]
            exact sum_map_filter_pieces_X Xb st.aliveA hXbnd hinv.aliveA_nd pred st.Y.length
      rw [dsRoundExitsAlice]
      rw [List.filter_append, List.map_append, List.sum_append]
      rw [hbranch l _ (hinv.X_nd.filter _) (fun x hx => (List.mem_filter.mp hx).1)
        (dsRoundExitsAlice_bad_sum hn l)]
      rw [hbranch r _ (hinv.X_nd.filter _) (fun x hx => (List.mem_filter.mp hx).1)
        (dsRoundExitsAlice_bad_sum hn r)]
      rw [← Nat.add_mul]
      congr 1
      have h0 : ((st.X.filter fun x => !part x).filter pred).length =
          ((st.X.filter pred).filter fun x => !part x).length := by
        rw [List.filter_filter, List.filter_filter]
        congr 1
        exact List.filter_congr fun x _ => Bool.and_comm _ _
      have h1 : ((st.X.filter part).filter pred).length =
          ((st.X.filter pred).filter part).length := by
        rw [List.filter_filter, List.filter_filter]
        congr 1
        exact List.filter_congr fun x _ => Bool.and_comm _ _
      rw [h0, h1]
      exact filter_length_split_eq (st.X.filter pred) part

private theorem sum_map_filter_pieces_Y {n : Nat} (Yh : List (XDom n n)) (aliveB : List (Fin n))
    (hYhnd : Yh.Nodup) (hBnd : aliveB.Nodup) (q : XDom n n → Bool) (Xlen : Nat) :
    ((myzDensityPartition Yh aliveB).map fun p => Xlen * (p.elems.filter q).length).sum =
      Xlen * (Yh.filter q).length := by
  have hpart := myz25_lemma8_density_restoring_partition Yh aliveB hYhnd hBnd
  have hperm : List.Perm ((myzDensityPartition Yh aliveB).flatMap MYZCarvedPiece.elems) Yh :=
    (List.perm_ext_iff_of_nodup hpart.1 hYhnd).mpr hpart.2.1
  have hsum_mul : ((myzDensityPartition Yh aliveB).map fun p => Xlen * (p.elems.filter q).length).sum =
      Xlen * ((myzDensityPartition Yh aliveB).map fun p => (p.elems.filter q).length).sum := by
    induction myzDensityPartition Yh aliveB with
    | nil => simp
    | cons p ps ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
  rw [hsum_mul, ← filter_length_flatMap, filter_length_perm_eq hperm q]

/-- Exact bad-transition weight across Bob's current speaking round when `st.bad = false`. -/
theorem dsRoundExitsBob_bad_sum {n : Nat} (hn : 2 ≤ n) :
    ∀ (π : DetCommProtocol (XDom n n) (XDom n n) Bool) (st : DSState n),
      DSStateInv hn st →
      st.bad = false →
      st.r % 2 = 0 →
      (match π with | .bob _ _ _ => True | _ => False) →
      (((dsRoundExitsBob st π).filter fun q => q.1.bad).map
        fun q => q.1.X.length * q.1.Y.length).sum =
        st.X.length * (st.Y.filter fun y => decide (y st.z ∉ st.aliveA)).length
  | .leaf _, _, _, _, _, h => False.elim h
  | .alice _ _ _, _, _, _, _, h => False.elim h
  | .bob part l r, st, hinv, hbadF, heven, _ => by
      let pred : XDom n n → Bool := fun y => decide (y st.z ∉ st.aliveA)
      have hbranch : ∀ (u : DetCommProtocol (XDom n n) (XDom n n) Bool) (Yb : List (XDom n n)),
          Yb.Nodup → (∀ y ∈ Yb, y ∈ st.Y) →
          (∀ st', DSStateInv hn st' → st'.bad = false → st'.r % 2 = 0 →
            (match u with | .bob _ _ _ => True | _ => False) →
            (((dsRoundExitsBob st' u).filter fun q => q.1.bad).map
              fun q => q.1.X.length * q.1.Y.length).sum =
              st'.X.length * (st'.Y.filter fun y => decide (y st'.z ∉ st'.aliveA)).length) →
          (((dsBranchBobExits st Yb (isRoundEndChild .bob u)
            (fun st' => dsRoundExitsBob st' u)).filter fun q => q.1.bad).map
            fun q => q.1.X.length * q.1.Y.length).sum =
            st.X.length * (Yb.filter pred).length := by
        intro u Yb hYbnd hYbsub ihu
        dsimp only [dsBranchBobExits]
        by_cases hEmp : Yb.isEmpty = true
        · have hnil : Yb = [] := List.isEmpty_iff.mp hEmp
          subst hnil; simp [hEmp]
        · have hEmpF : Yb.isEmpty = false := Bool.eq_false_iff.mpr hEmp
          simp only [hEmpF, Bool.false_eq_true, ↓reduceIte]
          by_cases hEnd : isRoundEndChild .bob u = true
          · simp only [hEnd, ↓reduceIte, List.filter_append, List.map_append, List.sum_append]
            have hhalf : ∀ (Yh : List (XDom n n)) (parb : Bool),
                Yh.Nodup → (∀ y ∈ Yh, y ∈ st.Y) →
                (∀ y ∈ Yh, decide ((y st.z).val % 2 = 1) = parb) →
                (((if Yh.isEmpty then [] else
                  (myzDensityPartition Yh st.aliveB).flatMap fun p =>
                    dsRoundExitsBob (dsStepBob st true p) u).filter
                    fun q => q.1.bad).map fun q => q.1.X.length * q.1.Y.length).sum =
                  st.X.length * (Yh.filter pred).length := by
              intro Yh parb hYhnd hYhsub hYhpar
              by_cases hEh : Yh.isEmpty = true
              · have hnil : Yh = [] := List.isEmpty_iff.mp hEh
                subst hnil; simp [hEh]
              · have hEhF : Yh.isEmpty = false := Bool.eq_false_iff.mpr hEh
                simp only [hEhF, Bool.false_eq_true, ↓reduceIte, List.filter_flatMap, sum_map_flatMap]
                have hpiece : ∀ p ∈ myzDensityPartition Yh st.aliveB,
                    (((dsRoundExitsBob (dsStepBob st true p) u).filter
                        fun q => q.1.bad).map fun q => q.1.X.length * q.1.Y.length).sum =
                      st.X.length * (p.elems.filter pred).length := by
                  intro p hp
                  have hchild := dsBobChild_inv_props hn hinv hYhnd hYhsub hp true
                    (fun _ => ⟨parb, hYhpar⟩) (fun _ => heven)
                  have hz_const := hchild.2.1 rfl
                  have hfil_len : (p.elems.filter pred).length =
                      if decide ((p.elems.headD p.β) st.z ∉ st.aliveA) then p.elems.length else 0 := by
                    by_cases hna : decide ((p.elems.headD p.β) st.z ∉ st.aliveA) = true
                    · simp only [hna, ↓reduceIte]
                      congr 1
                      rw [List.filter_eq_self]
                      intro y hy
                      simp only [pred, hz_const y hy]
                      exact hna
                    · have hnaF : decide ((p.elems.headD p.β) st.z ∉ st.aliveA) = false :=
                        Bool.eq_false_iff.mpr hna
                      simp only [hnaF, Bool.false_eq_true, ↓reduceIte, List.length_eq_zero_iff,
                        List.filter_eq_nil_iff]
                      intro y hy
                      simp only [pred, hz_const y hy, hnaF]
                      decide
                  have hbad_eq : (dsStepBob st true p).bad =
                      decide ((p.elems.headD p.β) st.z ∉ st.aliveA) := by
                    dsimp only [dsStepBob]; simp [hbadF]
                  cases u with
                  | leaf out =>
                      rw [dsRoundExitsBob, sum_singleton_bad_ite _ _ _ hbad_eq]
                      dsimp only [dsStepBob]
                      rw [hfil_len]
                      split_ifs <;> simp
                  | bob _ _ _ => simp [isRoundEndChild] at hEnd
                  | alice p2 l2 r2 =>
                      rw [dsRoundExitsBob, sum_singleton_bad_ite _ _ _ hbad_eq]
                      dsimp only [dsStepBob]
                      rw [hfil_len]
                      split_ifs <;> simp
                rw [List.map_congr_left hpiece]
                exact sum_map_filter_pieces_Y Yh st.aliveB hYhnd hinv.aliveB_nd pred st.X.length
            have h0 := hhalf (Yb.filter fun y => decide ((y st.z).val % 2 = 1) == false) false
              (hYbnd.filter _) (fun y hy => hYbsub y (List.mem_filter.mp hy).1)
              (fun y hy => by have := (List.mem_filter.mp hy).2; simpa using this)
            have h1 := hhalf (Yb.filter fun y => decide ((y st.z).val % 2 = 1) == true) true
              (hYbnd.filter _) (fun y hy => hYbsub y (List.mem_filter.mp hy).1)
              (fun y hy => by have := (List.mem_filter.mp hy).2; simpa using this)
            rw [h0, h1, ← Nat.mul_add]
            congr 1
            have hpar_split : ((Yb.filter fun y => decide ((y st.z).val % 2 = 1) == false).filter pred).length +
                ((Yb.filter fun y => decide ((y st.z).val % 2 = 1) == true).filter pred).length =
                (Yb.filter pred).length := by
              have hinv' : (Yb.filter fun y => decide ((y st.z).val % 2 = 1) == false).filter pred =
                  (Yb.filter pred).filter fun y => !(decide ((y st.z).val % 2 = 1)) := by
                rw [List.filter_filter, List.filter_filter]
                congr 1; funext y; cases pred y <;> cases decide ((y st.z).val % 2 = 1) <;> rfl
              have hpos' : (Yb.filter fun y => decide ((y st.z).val % 2 = 1) == true).filter pred =
                  (Yb.filter pred).filter fun y => decide ((y st.z).val % 2 = 1) := by
                rw [List.filter_filter, List.filter_filter]
                congr 1; funext y; cases pred y <;> cases decide ((y st.z).val % 2 = 1) <;> rfl
              rw [hinv', hpos']
              exact filter_length_split_eq (Yb.filter pred) _
            exact hpar_split
          · have hEndF : isRoundEndChild .bob u = false := Bool.eq_false_iff.mpr hEnd
            simp only [hEndF, Bool.false_eq_true, ↓reduceIte, List.filter_flatMap, sum_map_flatMap]
            have hpiece : ∀ p ∈ myzDensityPartition Yb st.aliveB,
                (((dsRoundExitsBob (dsStepBob st false p) u).filter fun q => q.1.bad).map
                    fun q => q.1.X.length * q.1.Y.length).sum =
                  st.X.length * (p.elems.filter pred).length := by
              intro p hp
              have hchild := dsBobChild_inv_props hn hinv hYbnd hYbsub hp false
                (fun h => by cases h) (fun h => by cases h)
              cases u with
              | leaf _ => simp [isRoundEndChild] at hEndF
              | alice _ _ _ => simp [isRoundEndChild] at hEndF
              | bob _ _ _ =>
                  have hres := ihu (dsStepBob st false p) hchild.1
                    (by dsimp only [dsStepBob]; exact by simp [hbadF])
                    (by dsimp only [dsStepBob]; exact heven) trivial
                  simpa [dsStepBob, pred] using hres
            rw [List.map_congr_left hpiece]
            exact sum_map_filter_pieces_Y Yb st.aliveB hYbnd hinv.aliveB_nd pred st.X.length
      rw [dsRoundExitsBob]
      rw [List.filter_append, List.map_append, List.sum_append]
      rw [hbranch l _ (hinv.Y_nd.filter _) (fun y hy => (List.mem_filter.mp hy).1)
        (dsRoundExitsBob_bad_sum hn l)]
      rw [hbranch r _ (hinv.Y_nd.filter _) (fun y hy => (List.mem_filter.mp hy).1)
        (dsRoundExitsBob_bad_sum hn r)]
      rw [← Nat.mul_add]
      congr 1
      have h0 : ((st.Y.filter fun y => !part y).filter pred).length =
          ((st.Y.filter pred).filter fun y => !part y).length := by
        rw [List.filter_filter, List.filter_filter]
        congr 1
        exact List.filter_congr fun y _ => Bool.and_comm _ _
      have h1 : ((st.Y.filter part).filter pred).length =
          ((st.Y.filter pred).filter part).length := by
        rw [List.filter_filter, List.filter_filter]
        congr 1
        exact List.filter_congr fun y _ => Bool.and_comm _ _
      rw [h0, h1]
      exact filter_length_split_eq (st.Y.filter pred) part

end PNP.MYZ25PointerChasingProtocolCore
